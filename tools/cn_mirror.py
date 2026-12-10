#!/usr/bin/env python3
"""把站点同步到国内对象存储（阿里云 OSS / 腾讯云 COS，走 S3 兼容接口），前面接国内 CDN。

只用标准库，上传和删除调用 aws CLI（GitHub 的 ubuntu runner 自带）。
发布的文件和 GitHub Pages 一致：仓库里所有受版本控制的文件，跳过以 . 开头的路径（.github 等）。

增量同步：存储桶里的 .mirror-manifest.json 记录每个文件的 sha256；
每次只上传内容变了的文件，删除仓库里已经没有的文件，最后写回清单。中途失败时清单不更新，下次重做差异部分。

环境变量（GitHub secrets，见 docs/CN_MIRROR.md）：
    CN_S3_ENDPOINT   如 https://oss-cn-hangzhou.aliyuncs.com 或 https://cos.ap-guangzhou.myqcloud.com
    CN_S3_BUCKET     存储桶名
    CN_S3_REGION     如 oss-cn-hangzhou 或 ap-guangzhou
    AWS_ACCESS_KEY_ID / AWS_SECRET_ACCESS_KEY  对应云账号的访问密钥（只给这个存储桶的读写权限）

用法：
    python3 tools/cn_mirror.py --plan     只打印要上传和删除的文件，不改动存储桶
    python3 tools/cn_mirror.py            同步
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ".mirror-manifest.json"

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
    """和 GitHub Pages 的 max-age=600 对齐；会频繁变的页面和数据缩短到 60 秒，service worker 每次都核对。"""
    if path == "sw.js":
        return "no-cache"
    if path.endswith(".html") or path.startswith(("data/", "reports/", "badges/")) or path.endswith((".txt", ".md")):
        return "public, max-age=60"
    return "public, max-age=600"


def site_files():
    out = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, check=True, capture_output=True).stdout
    files = [p for p in out.decode().split("\0") if p]
    return sorted(p for p in files if not any(seg.startswith(".") for seg in p.split("/")) and (ROOT / p).is_file())


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def env(name):
    v = os.environ.get(name, "").strip()
    if not v:
        sys.exit(f"缺少环境变量 {name}（见 docs/CN_MIRROR.md）")
    return v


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

    def put(self, path, src=None):
        self.run("cp", str(src or ROOT / path), self.url(path), "--only-show-errors",
                 "--content-type", content_type(path), "--cache-control", cache_control(path))

    def delete(self, path):
        self.run("rm", self.url(path), "--only-show-errors")


def main(argv):
    plan_only = "--plan" in argv
    files = site_files()
    local = {p: digest(p) for p in files}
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
    first = [p for p in upload if not p.endswith(".html") and p != "sw.js"]
    last = [p for p in upload if p not in first]
    with ThreadPoolExecutor(8) as pool:
        list(pool.map(bucket.put, first))
        list(pool.map(bucket.put, last))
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
