"""从已下载的同一份 PDF 重现旧盲稿的输入，只在明确指定的批次启用。"""
from functools import cache
import hashlib
import http.client
import os
from pathlib import Path
import subprocess
import urllib.request

READER = 'pypdf-6.21.4'
_WHEEL = ('https://files.pythonhosted.org/packages/3f/4b/77e8ad4ac42c9d93600f40541a50e9feb3a61d2bbee2d76f659346072051/'
          'pypdf-6.21.4-py3-none-any.whl')
_DIGEST = '33e4fb41ca352810eb4e9838aa0d82d6888a5f8bf682f43e99cce5faa666255c'

# 和 pdftotext 共用临时目录与断网用户。主进程不导入解析器，不执行下载的代码。
_EXTRACT = r"""
import resource
import sys
resource.setrlimit(resource.RLIMIT_CPU, (40, 40))
if sys.platform == 'linux':
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
sys.path.insert(0, 'reader.whl')
from pypdf import PdfReader
remaining = int(sys.argv[1])
for i, page in enumerate(PdfReader('paper.pdf').pages):
    part = ('\n\f\n' if i else '') + page.extract_text()
    remaining -= len(part)
    if remaining < 0:
        sys.exit(2)
    sys.stdout.buffer.write(part.encode('utf-8'))
"""


@cache
def _wheel():
    with urllib.request.urlopen(_WHEEL, timeout=15) as response:
        data = response.read(500_000)
    if hashlib.sha256(data).hexdigest() != _DIGEST:
        raise ValueError('旧版 PDF 阅读器校验失败')
    return data


class PDFText(str):
    """普通审核始终用 pdftotext。备用文本只用于重算那份盲稿的输入。"""

    def __new__(cls, text, digest, alternate):
        result = super().__new__(cls, text)
        result.digest = digest
        result.alternate = alternate
        return result


def attach(text, data, folder, sandbox, limit, drafts):
    if not drafts:
        return text
    digest = hashlib.sha256(data).hexdigest()
    spec = dict(format=READER, sha256=digest)
    if not any(row.get('provider') == 'agy' and row.get('input_reader') == spec for row in drafts):
        return text
    if os.environ.get('GITHUB_ACTIONS') and not sandbox:
        return text
    try:
        path = Path(folder) / 'reader.whl'
        with path.open('xb') as f:
            f.write(_wheel())
        path.chmod(0o644)
        r = subprocess.run(sandbox + ['timeout', '50', 'python3', '-I', '-S', '-c', _EXTRACT, str(limit)],
                           cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                           env={'PATH': os.environ.get('PATH', os.defpath)}, timeout=60)
        if not r.returncode:
            alternate = r.stdout.decode('utf-8')
            if 0 < len(alternate) <= limit:
                return PDFText(text, digest, alternate)
    except (ValueError, OSError, subprocess.SubprocessError, http.client.HTTPException):
        pass
    return text
