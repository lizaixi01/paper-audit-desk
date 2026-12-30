"""离线初筛原文凭据。核心函数只处理内存数据，命令行用法见 --help。

build(row, source_id, source, quotes) 接受一条已核对身份的肯定初筛记录、
带版本的 arXiv 编号（如 2501.01234v2 或 math.GT/0605740v1）、该版原文和有序的摘录列表。
原文和摘录用 UTF-8 解码，保留原始换行。verify 用相同输入重建凭据。
定位时将行内空白或一次换行（LF、CRLF、CR）折为一个空格，不跨空行或换页符。
摘录须唯一，不能截断 ASCII 单词、数字或简单小数。原文和摘录摘要保留排版差异。

一致只说明摘录能在给定文本中唯一定位。调用方须独立确认稿件、版本来源和
原答身份，保管可信凭据。摘要不是签名，无法发现整套输入与凭据同时被替换。
审阅者仍须回看上下文，核对前提、量词、结论对象和 Mathlib 适用性。
"""
import argparse
from bisect import bisect_right
import hashlib
import json
from pathlib import Path
import re
import sys

if __name__ == '__main__' and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import desk_screen


_SCREEN_FIELDS = {'kind', 'issue', 'paper', 'key', 'provider', 'model', 'reply'}
_PAPER = re.compile(r'([0-9]{2}(?:0[1-9]|1[0-2])\.[0-9]{4,5}'
                    r'|[a-z][a-z-]*(?:\.[A-Z]{2})?/[0-9]{7})(v[1-9][0-9]*)?')
_NEWLINE = re.compile(r'\r\n?|\n')
_CONTROL = re.compile(r'[\x00-\x08\x0b-\x0c\x0e-\x1f\x7f-\x9f\u2028\u2029]')
# 只限制 ASCII 词内及两位数字之间的小数点两侧，中文和句末句号不受影响。
_INSIDE_TOKEN = re.compile(r'(?<=\w)(?=\w)|(?<=\d)(?=\.\d)|(?<=\d\.)(?=\d)', re.ASCII)


def _canonical(value):
    """沿用 desk_screen.digest 的编码，拒绝非 JSON 值及隐式类型转换。"""
    try:
        data = json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False,
                          separators=(',', ':')).encode('utf-8')
        if json.loads(data) == value:
            return data
    except (ValueError, TypeError, OverflowError, RecursionError):
        pass
    raise ValueError('需要可无损编码的 UTF-8 JSON 数据')


def loads(text: str):
    """从 JSON 文本读记录、摘录列表或凭据。在转为字典前拒绝重复字段。"""
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('JSON 中有重复字段')
            result[key] = value
        return result

    if type(text) is not str:
        raise ValueError('需要 JSON 文本')
    try:
        value = json.loads(text, object_pairs_hook=unique)
    except (json.JSONDecodeError, RecursionError):
        raise ValueError('JSON 格式错误') from None
    _canonical(value)
    return value


def _is_text(value):
    return type(value) is str and not _CONTROL.search(value)


def _nonempty(value):
    return _is_text(value) and bool(value.strip())


def _check_screen(row):
    # 对应 desk_screen.encode 的外层格式。没有推荐与提示词，不能重算原 key。
    if type(row) is not dict or row.keys() != _SCREEN_FIELDS or row['kind'] != 'screen':
        raise ValueError('初筛记录字段或类型错误')
    if type(row['issue']) is not int or row['issue'] <= 0:
        raise ValueError('初筛 issue 必须是正整数')
    if not _nonempty(row['key']) or not re.fullmatch('[0-9a-f]{64}', row['key']):
        raise ValueError('初筛 key 格式错误')
    if (not _nonempty(row['provider']) or row['provider'] not in desk_screen.SCREENERS
            or row['model'] != desk_screen.SCREENERS[row['provider']]):
        raise ValueError('初筛渠道或模型与当前格式不符')
    reply = row['reply']
    if type(reply) is not dict or reply.get('formalisable') is not True:
        raise ValueError('需要肯定的初筛原答')
    desk_screen.validate_reply(reply)
    if (any(not _is_text(reply.get(k, '')) for k in ('claim', 'why', 'topic', 'model'))
            or not all(map(_is_text, reply['mathlib']))):
        raise ValueError('初筛文字含无效控制字符')


def _check_version(paper, source_id):
    screen = _PAPER.fullmatch(paper) if type(paper) is str else None
    source = _PAPER.fullmatch(source_id) if type(source_id) is str else None
    if not screen or not source or not source[2]:
        raise ValueError('论文编号无效或原文缺少合法的 v 版本号')
    if screen[1] != source[1] or (screen[2] and screen[2] != source[2]):
        raise ValueError('初筛与原文的论文编号或版本冲突')


def _text_hash(text, label, *, allow_pages=False):
    checked = text.replace('\f', ' ') if allow_pages and type(text) is str else text
    if not _nonempty(checked):
        raise ValueError(f'{label}须为非空文本，不能含非法控制符或特殊分隔符')
    try:
        return hashlib.sha256(text.encode('utf-8')).hexdigest()
    except UnicodeEncodeError:
        raise ValueError(f'{label}无法编码为 UTF-8') from None


def _layout(text):
    # 空行和页符均留下不可匹配的段界。页符不增加原文行数。
    lines = []
    starts = []
    offset = 0
    for raw in _NEWLINE.split(text):
        line = '\n'.join(' '.join(part.split()) for part in raw.split('\f')) or '\n'
        starts.append(offset)
        lines.append(line)
        offset += len(line) + 1
    return ' '.join(lines), starts


def _unique_start(body, needle, label):
    found = None
    pos = body.find(needle)
    while pos >= 0:
        if not (_INSIDE_TOKEN.match(body, pos) or _INSIDE_TOKEN.match(body, pos + len(needle))):
            if found is not None:
                raise ValueError(f'{label}在原文中有多处匹配')
            found = pos
        pos = body.find(needle, pos + 1)  # 也检查重叠匹配
    if found is None:
        raise ValueError(f'{label}在原文中找不到完整匹配')
    return found


# 仅用于新送审的摘录，不改变历史凭据的摘要或坐标。
_TEX_MARKER = re.compile(r'\\(?:begin|end)\s*\{(?:document|comment)\}|\\(?:iffalse|iftrue|endinput)\b'
                         r'|^%%%%% file: ', re.M)
_TEX_TOKEN = re.compile(r'^%%%%% file: [^\n]*|\\(?:begin|end)[ \t]*\{(?:document|comment)\}'
                        r'|\\(?:if[a-zA-Z@]*|else|fi|endinput)\b|\\[%\\]|%[^\n]*|[^%\\\n]+|.', re.M)


def _tex_body(source):
    """只识别明确的隐藏区间，保留空白和坐标。宏、条件与实际排版仍需对照成稿。"""
    if not _TEX_MARKER.search(source):
        return source
    comment = ended = False
    branches = []
    skipped = 0

    def mask(m):
        nonlocal comment, ended, skipped
        token = m[0]
        if token.startswith('%%%%% file: '):
            # 每个归档成员单独处理。通过 input 引入的章节可能没有 document 环境。
            comment = ended = False
            branches.clear()
            skipped = 0
        elif comment:
            if token.startswith(r'\end') and token.endswith('{comment}'):
                comment = False
        elif token.startswith(r'\if') and token not in (r'\iff', r'\ifthenelse'):
            condition = {r'\iffalse': False, r'\iftrue': True}.get(token)
            branches.append(condition)
            skipped += condition is False
            if condition is None and not skipped and not ended:
                return token
        elif token == r'\fi' and branches:
            condition = branches.pop()
            skipped -= condition is False
            if condition is None and not skipped and not ended:
                return token
        elif token == r'\else' and branches and branches[-1] is not None:
            skipped += 1 if branches[-1] else -1
            branches[-1] = not branches[-1]
        elif not skipped and not ended and (not token.startswith('%') or token == '%'):
            if token.startswith(r'\begin') and token.endswith('{comment}'):
                comment = True
            elif token == r'\endinput' or (token.startswith(r'\end') and token.endswith('{document}')):
                ended = True
            else:
                return token
        return re.sub(r'\S', '\x00', token)

    return _TEX_TOKEN.sub(mask, _NEWLINE.sub('\n', source))


def _locate(source, quotes, *, check_body=False):
    if type(quotes) is not list or not quotes:
        raise ValueError('需要非空的原文片段列表')
    body, starts = _layout(source)
    active = _layout(_tex_body(source))[0] if check_body else None
    seen = set()
    spans = []
    for index, quote in enumerate(quotes, 1):
        label = f'片段 {index}'
        digest = _text_hash(quote, label)
        needle, _ = _layout(quote.strip())
        if '\n' in needle:
            raise ValueError(f'{label}跨越空行，请分段摘录')
        if needle in seen:
            raise ValueError(f'{label}重复')
        seen.add(needle)
        pos = _unique_start(body, needle, label)
        if active is not None and not active.startswith(needle, pos):
            raise ValueError(f'{label}含 TeX 注释或非正文内容，请核对成稿后重新摘录')
        spans.append(dict(quote_sha256=digest, start_line=bisect_right(starts, pos),
                          end_line=bisect_right(starts, pos + len(needle) - 1)))
    return spans


def locate(paper, source_id, source, quotes, *, check_body=False):
    """核对编号、版本和摘录。新复查可额外排除常见 TeX 非正文区间。"""
    _check_version(paper, source_id)
    return dict(source_id=source_id, source_sha256=_text_hash(source, '原文', allow_pages=True),
                spans=_locate(source, quotes, check_body=check_body))


def build(row: dict, source_id: str, source: str, quotes: list[str]) -> dict:
    """生成独立的 JSON 凭据。行号从 1 起，两端均包含。无效输入抛 ValueError。"""
    _check_screen(row)
    receipt = dict(kind='screen_evidence', schema=1, issue=row['issue'], paper=row['paper'],
                   screen_key=row['key'],
                   screen_sha256=hashlib.sha256(_canonical(row)).hexdigest(),
                   **locate(row['paper'], source_id, source, quotes))
    receipt['digest'] = hashlib.sha256(_canonical(receipt)).hexdigest()
    return receipt


def verify(receipt: dict, row: dict, source_id: str, source: str, quotes: list[str]) -> None:
    """独立重建并逐字段严格比较。成功返回 None，任何不一致抛 ValueError。"""
    expected = build(row, source_id, source, quotes)
    if type(receipt) is not dict or receipt.keys() != expected.keys():
        raise ValueError('凭据字段缺失或多余')
    for key, value in expected.items():
        # 普通字典比较会把 True、1 和 1.0 当成相等，包括嵌套行号。
        if _canonical(receipt[key]) != _canonical(value):
            raise ValueError(f'凭据字段不一致：{key}')


def verify_batch(items) -> None:
    """接受依次给出 verify 参数组的可迭代对象。同一 issue 或原 key 只能出现一次。"""
    try:
        entries = iter(items)
    except TypeError:
        raise ValueError('需要可迭代的待核对记录') from None
    issues, keys = set(), set()
    for index, item in enumerate(entries, 1):
        if not isinstance(item, (tuple, list)) or len(item) != 5:
            raise ValueError(f'第 {index} 条记录格式错误')
        try:
            verify(*item)
        except ValueError as exc:
            raise ValueError(f'第 {index} 条核对失败：{exc}') from exc
        row = item[1]
        if row['issue'] in issues or row['key'] in keys:
            raise ValueError(f'第 {index} 条初筛 issue 或 key 重复')
        issues.add(row['issue'])
        keys.add(row['key'])
    if not issues:
        raise ValueError('没有待核对记录')


_USAGE = ('screen_evidence.py {build|check} --screen SCREEN.json --source-id ARXIVvN '
          '--source SOURCE.txt --quotes QUOTES.json --receipt RECEIPT.json')


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        # argparse 默认会在 stderr 回显未识别的参数（可能含路径和私密内容）。
        raise ValueError('命令参数错误，用法为 ' + _USAGE)


def _read(path, label):
    try:
        # 保留 CRLF、CR 和换页符，确保原文摘要对应文件字节。
        return path.read_bytes().decode('utf-8')
    except UnicodeDecodeError:
        raise ValueError(f'{label}文件不是有效的 UTF-8') from None
    except (OSError, ValueError):
        raise ValueError(f'无法读取{label}文件') from None


def _run(argv):
    parser = _Parser(prog='screen_evidence.py', add_help=False, allow_abbrev=False)
    parser.add_argument('action', choices=('build', 'check'))
    parser.add_argument('--source-id', required=True)
    for option in ('--screen', '--source', '--quotes', '--receipt'):
        parser.add_argument(option, required=True, type=Path)
    args = parser.parse_args(argv)

    inputs = (loads(_read(args.screen, '初筛')), args.source_id,
              _read(args.source, '原文'), loads(_read(args.quotes, '摘录')))
    if args.action == 'build':
        receipt = build(*inputs)
        data = _canonical(receipt) + b'\n'
        try:
            with args.receipt.open('xb') as stream:
                stream.write(data)
        except FileExistsError:
            raise ValueError('凭据文件已存在，拒绝覆盖') from None
        except (OSError, ValueError):
            raise ValueError('无法新建或写入凭据文件') from None
    else:
        receipt = loads(_read(args.receipt, '凭据'))
        verify(receipt, *inputs)
    spans = [dict(start_line=s['start_line'], end_line=s['end_line']) for s in receipt['spans']]
    return dict(status='built' if args.action == 'build' else 'matched',
                issue=receipt['issue'], source_id=receipt['source_id'], spans=spans,
                manual_review_required=True, next='仅供定位，请人工核对定理前提、量词和结论对象。')


def main(argv=None):
    """只输出一行 JSON。退出码 0 表示操作完成，2 表示输入、核对或文件错误。"""
    argv = sys.argv[1:] if argv is None else argv
    try:
        if '-h' in argv or '--help' in argv:
            result = dict(status='usage', usage=_USAGE, next='build 仅新建凭据，check 只读核对。')
        else:
            result = _run(argv)
    except ValueError as exc:
        result = dict(status='error', reason=str(exc), next='核对参数、原始版本、摘录及凭据文件，再执行核对')
    print(json.dumps(result, ensure_ascii=False, separators=(',', ':')))
    return 2 if result['status'] == 'error' else 0


if __name__ == '__main__':
    raise SystemExit(main())
