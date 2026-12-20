"""Lean 状态的磁盘格式。调用方仍读写含全部历史、证据的 forms / claims。"""
import hashlib
import json
import os
import shutil
import tempfile
from pathlib import Path

import desk

ARCHIVE = 'lean_archive.json'
BLOB_DIR = 'lean_blobs'
BUCKETS = 16


def _dump(value):
    return (json.dumps(value, ensure_ascii=False, indent=1) + '\n').encode('utf-8')


def _without(value, keys):
    if isinstance(value, dict):
        return {k: v for k, v in value.items() if k not in keys}
    if isinstance(value, list):
        return [_without(item, keys) for item in value]
    return value


def _summary(key, value):
    # 占位保留字段及顺序，完整值存到分片。状态、编号、时间、标签和判词类别仍在主表。
    if key in ('original', 'plain', 'second_hint'):
        return '' if isinstance(value, str) else value
    if key == 'attached':
        return True if value else value
    if key == 'reviews':
        return _without(value, {'note', 'readback'})
    if key == 'skipped':
        return _without(value, {'why', 'reason', 'note', 'original', 'plain'})
    if key == 'publication_reviews' and isinstance(value, list):
        return [{k: v for k, v in item.items() if k in ('at', 'kind', 'previous_display_severity')}
                if isinstance(item, dict) else item for item in value]
    if key == 'judge' and isinstance(value, dict):
        result = _without(value, {'reasons', 'two_level'})
        if 'recompute' in result:
            result['recompute'] = _without(result['recompute'], {'script', 'output'})
        return result
    if key == 'differ' and isinstance(value, dict):
        result = dict(value)
        if 'verdicts' in result:
            result['verdicts'] = _without(result['verdicts'], {'why', 'difference', 'reason', 'readback'})
        return result
    if key.startswith('ai_'):
        return _without(value, {'errors', 'held'})
    if key == 'result':
        return _without(value, {'agent'})
    return value


def split(state):
    """返回主表及分片的原始字节；无损且确定，没改动的分片 Git 不会重复提交。"""
    if isinstance(state, dict) and '_storage' in state:
        raise ValueError('save expects the restored Lean state')
    if not isinstance(state, dict) or not all(isinstance(state.get(kind), dict) for kind in ('forms', 'claims')):
        return _dump(state), {}
    active = dict(state)
    archive = {'forms': {}, 'claims': {}, 'order': {}}
    blobs = {}
    superseded = desk.superseded_forms(state['forms'], state['claims'])
    for kind in ('forms', 'claims'):
        active[kind] = {}
        archive['order'][kind] = list(state[kind])
        for identifier, row in state[kind].items():
            row_summary = {key: _summary(key, value) for key, value in row.items()}
            cold = {key: value for key, value in row.items()
                    if value != row_summary[key] or type(value) is not type(row_summary[key])}
            if cold:
                bucket = hashlib.sha256(identifier.encode('utf-8')).digest()[0] % BUCKETS
                blob = blobs.setdefault(f'{BLOB_DIR}/{bucket:02x}.json', {'forms': {}, 'claims': {}})
                blob[kind][identifier] = cold
            archived = identifier in superseded if kind == 'forms' else row.get('form') in superseded
            (archive[kind] if archived else active[kind])[identifier] = row_summary
    parts = {ARCHIVE: _dump(archive), **{name: _dump(blob) for name, blob in sorted(blobs.items())}}
    active['_storage'] = {'version': 1, 'parts': {name: hashlib.sha256(raw).hexdigest() for name, raw in parts.items()}}
    return _dump(active), parts


def load(path, default=None):
    path = Path(path)
    if not path.parent.exists():
        return default
    with desk.lean_storage_lock(path.parent):
        if not path.exists():
            return default
        state = json.loads(path.read_bytes())
        return desk.restore_lean(state, lambda name: (path.parent / name).read_bytes())


def _write(path, root, parts, old_parts):
    """先准备所有文件，再替换；主表最后发布，写入失败回滚已替换的文件。"""
    directory = path.parent
    (directory / BLOB_DIR).mkdir(exist_ok=True)
    desired = {**parts, path.name: root}
    changes = {name: raw for name, raw in desired.items()
               if not (directory / name).exists() or (directory / name).read_bytes() != raw}
    if changes:
        with tempfile.TemporaryDirectory(prefix='.lean-store-', dir=directory) as tmp:
            stage = Path(tmp)
            for name, raw in changes.items():
                dest = stage / 'new' / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(raw)
                current = directory / name
                if current.exists():
                    backup = stage / 'old' / name
                    backup.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(current, backup)
            replaced = []
            try:
                for name in changes:
                    os.replace(stage / 'new' / name, directory / name)
                    replaced.append(name)
            except BaseException:
                for name in reversed(replaced):
                    backup = stage / 'old' / name
                    if backup.exists():
                        os.replace(backup, directory / name)
                    else:
                        (directory / name).unlink()
                raise
    # 清单不再引用的分片可以删除；提交时 git add -A data 会一起记录。
    for name in old_parts.keys() - parts.keys():
        (directory / name).unlink(missing_ok=True)


def save(path, state):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    root, parts = split(state)
    with desk.lean_storage_lock(path.parent, exclusive=True):
        old_parts = desk.lean_parts(json.loads(path.read_bytes())) if path.exists() else {}
        _write(path, root, parts, old_parts)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description='将 Lean 状态无损拆分，或输出完整状态')
    parser.add_argument('action', choices=('split', 'dump'))
    parser.add_argument('path', type=Path)
    args = parser.parse_args()
    state = load(args.path)
    if state is None:
        parser.error('Lean state not found')
    if args.action == 'split':
        save(args.path, state)
    else:
        print(json.dumps(state, ensure_ascii=False, separators=(',', ':')))
