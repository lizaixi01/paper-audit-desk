#!/usr/bin/env python3
"""把已发布的站点同步到国内对象存储（阿里云 OSS / 腾讯云 COS，走 S3 兼容接口），前面接国内 CDN。

只用标准库，上传和删除调用 aws CLI（GitHub 的 ubuntu runner 自带）。
同步的是 gh-pages 分支上的已发布内容：用 --root 指向 gh-pages 的 worktree，脚本从该工作区的
git ls-files 取文件，跳过以 . 开头的路径（.nojekyll、.github 等）。

增量同步：存储桶里的 .mirror-manifest.json 记录每个文件的 sha256；
每次只上传内容变了的文件，删除工作区里已经没有的文件，最后写回清单。中途失败时清单不更新，下次重做差异部分。

环境变量（GitHub secrets，见 docs/CN_MIRROR.md）：
    CN_S3_ENDPOINT   如 https://oss-cn-hangzhou.aliyuncs.com 或 https://cos.ap-guangzhou.myqcloud.com
    CN_S3_BUCKET     存储桶名
    CN_S3_REGION     如 oss-cn-hangzhou 或 ap-guangzhou
    AWS_ACCESS_KEY_ID / AWS_SECRET_ACCESS_KEY  对应云账号的访问密钥（只给这个存储桶的读写权限）

用法：
    python3 tools/cn_mirror.py --plan               只打印要上传和删除的文件，不改动存储桶
    python3 tools/cn_mirror.py                      同步仓库根（旧行为，等价发布 main）
    python3 tools/cn_mirror.py --root <dir>         同步指定工作区，例如 gh-pages 的 worktree
    python3 tools/cn_mirror.py --root <dir> --list  只列出该工作区的文件（离线，不连存储桶）
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ".mirror-manifest.json"

USAGE = __doc__.split("用法：", 1)[1].strip()

TYPES = {
    ".html": "text/html; charset=utf-8",
    ".js": "application/javascript; charset=utf-8",
    ".mjs": "application/javascript; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".json": "application/json; charset=utf-8",
    ".svg": "image/svg+xml",
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".ico": "image/x-icon",
    ".txt": "text/plain; charset=utf-8",
    ".md": "text/markdown; charset=utf-8",
    ".lean": "text/plain; charset=utf-8",
    ".py": "text/plain; charset=utf-8",
    ".yaml": "text/plain; charset=utf-8",
    ".yml": "text/plain; charset=utf-8",
    ".pdf": "application/pdf",
}


def content_type(path):
    return TYPES.get(Path(path).suffix.lower(), "application/octet-stream")


def cache_control(path):
    """带构建哈希的资源可复用，版本索引每次核对，页面与普通数据短缓存。"""
    if path in ("sw.js", "data/views.json"):
        return "no-cache"
    if re.fullmatch(r"assets/[^/]+-[\w-]{8,}\.\w+", path):
        return "public, max-age=31536000, immutable"
    if path.startswith("data/views/"):
        return "no-cache"
    if path.endswith(".html") or path.startswith(("data/", "reports/", "badges/")) or path.endswith((".txt", ".md")):
        return "public, max-age=60"
    return "public, max-age=600"


def site_files(root):
    """root 工作区里受版本控制的文件；跳过以 . 开头的路径（.nojekyll、.github 等）。"""
    try:
        out = subprocess.run(["git", "ls-files", "-z"], cwd=root, check=True, capture_output=True).stdout
    except FileNotFoundError:
        sys.exit("找不到 git，无法枚举待同步文件")
    except subprocess.CalledProcessError as e:
        detail = (e.stderr or b"").decode(errors="replace").strip()
        sys.exit(f"{root} 不是 git 工作区：{detail or e.returncode}")
    files = [p for p in out.decode().split("\0") if p]
    return sorted(p for p in files if not any(seg.startswith(".") for seg in p.split("/")) and (root / p).is_file())


def digest(root, path):
    return hashlib.sha256((root / path).read_bytes()).hexdigest()


def env(name):
    v = os.environ.get(name, "").strip()
    if not v:
        sys.exit(f"缺少环境变量 {name}（见 docs/CN_MIRROR.md）")
    return v


def parse_args(argv):
    root = ROOT
    plan_only = False
    list_only = False
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg in ("-h", "--help"):
            print(USAGE)
            raise SystemExit(0)
        if arg == "--plan":
            plan_only = True
        elif arg == "--list":
            list_only = True
        elif arg == "--root":
            i += 1
            if i >= len(argv):
                sys.exit("--root 需要一个目录参数")
            root = Path(argv[i])
        elif arg.startswith("--root="):
            root = Path(arg.split("=", 1)[1])
        else:
            sys.exit(f"未知参数 {arg}\n\n{USAGE}")
        i += 1
    root = root.expanduser().resolve()
    if not root.is_dir():
        sys.exit(f"--root 指向的目录不存在：{root}")
    return root, plan_only, list_only


class Bucket:
    def __init__(self):
        self.bucket = env("CN_S3_BUCKET")
        self.base = ["aws", "--endpoint-url", env("CN_S3_ENDPOINT"), "--region", env("CN_S3_REGION"), "s3"]
        # 新版 aws CLI 默认附加的校验头 OSS/COS 不认，只在必须时计算
        self.env = dict(os.environ, AWS_REQUEST_CHECKSUM_CALCULATION="when_required",
                        AWS_RESPONSE_CHECKSUM_VALIDATION="when_required", AWS_PAGER="")

    def url(self, key):
        return f"s3://{self.bucket}/{key}"

    def run(self, *args, check=True):
        r = subprocess.run(self.base + list(args), env=self.env, capture_output=True, text=True)
        if check and r.returncode != 0:
            raise RuntimeError(f"aws {' '.join(args[:2])} 失败：{r.stderr.strip()[-500:]}")
        return r

    def manifest(self):
        with tempfile.TemporaryDirectory() as d:
            dst = os.path.join(d, "m.json")
            r = self.run("cp", self.url(MANIFEST), dst, "--only-show-errors", check=False)
            if r.returncode != 0:
                if "404" in r.stderr or "Not Found" in r.stderr or "NoSuchKey" in r.stderr:
                    return {}
                raise RuntimeError(f"读取 {MANIFEST} 失败：{r.stderr.strip()[-500:]}")
            return json.loads(Path(dst).read_text(encoding="utf-8"))

    def put(self, path, src):
        self.run("cp", str(src), self.url(path), "--only-show-errors",
                 "--content-type", content_type(path), "--cache-control", cache_control(path))

    def delete(self, path):
        self.run("rm", self.url(path), "--only-show-errors")


def main(argv):
    root, plan_only, list_only = parse_args(argv)
    files = site_files(root)
    if list_only:
        for p in files:
            print(p)
        return 0
    if not files:
        sys.exit(f"{root} 没有可发布的文件，检查 --root 是否指对了工作区")

    local = {p: digest(root, p) for p in files}
    bucket = Bucket()
    remote = bucket.manifest()
    upload = [p for p in files if remote.get(p) != local[p]]
    remove = sorted(set(remote) - set(local))
    print(f"站点文件 {len(files)} 个；需要上传 {len(upload)} 个，删除 {len(remove)} 个")
    for p in upload[:30]:
        print("  +", p)
    for p in remove[:30]:
        print("  -", p)
    if plan_only or (not upload and not remove):
        return 0
    # 页面最后传：先让新版本引用的脚本、样式、数据就位，再换页面
    first = [p for p in upload if not p.endswith(".html") and p not in ("sw.js", "data/views.json")]
    last = [p for p in upload if p not in first]
    with ThreadPoolExecutor(8) as pool:
        list(pool.map(lambda p: bucket.put(p, root / p), first))
        list(pool.map(lambda p: bucket.put(p, root / p), last))
        list(pool.map(bucket.delete, remove))
    with tempfile.TemporaryDirectory() as d:
        m = Path(d) / MANIFEST
        m.write_text(json.dumps(local, indent=0, sort_keys=True), encoding="utf-8")
        bucket.run("cp", str(m), bucket.url(MANIFEST), "--only-show-errors",
                   "--content-type", "application/json", "--cache-control", "no-store")
    print("同步完成")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
