#!/usr/bin/env python3
"""统一更新静态站点的资源版本号（只用标准库）。

用法：
    python tools/bump_version.py        # 不带参数：打印当前版本
    python tools/bump_version.py 28     # 把 6 个 HTML 的 ?v=NN 和 check_site.py 的 VERSION 改成 28

规则：
- 当前版本以 tools/check_site.py 的 VERSION 常量为准。
- 6 个 HTML（index/join/findings/results/community/user）里所有 `?v=NN` 一起替换；
  已经是目标版本时不写文件（幂等，no-op）。
- 先检查所有目标文件存在且含 `?v=`、VERSION 唯一，再逐个文件写同目录临时文件 + os.replace；
  校验阶段失败时整体不动；rename 阶段若中途失败会打印已改文件，便于回滚。保留原有换行符。
- 版本号变化后 tools/check_site.py 会校验 HTML 与 VERSION 是否一致。
"""
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGES = ["index.html", "join.html", "findings.html", "results.html", "community.html", "user.html"]
CHECKER = ROOT / "tools" / "check_site.py"

ASSET_RE = re.compile(r'((?:href|src)="[^"]*\?v=)(\d+)')
VERSION_RE = re.compile(r'(?m)^(VERSION\s*=\s*")(\d+)(")')


def read_text(path):
    with open(path, "r", encoding="utf-8", newline="") as fh:
        return fh.read()


def write_atomic(path, text):
    tmp = path.with_name(path.name + ".bump-tmp")
    try:
        with open(tmp, "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp, path)
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except OSError:
                pass


def current_version():
    if not CHECKER.exists():
        return None
    match = VERSION_RE.search(read_text(CHECKER))
    return match.group(2) if match else None


def main(argv):
    if argv and argv[0] in ("-h", "--help"):
        print(__doc__.strip())
        return 0
    if len(argv) > 1:
        print("usage: python tools/bump_version.py [new-version]", file=sys.stderr)
        return 2

    current = current_version()
    if current is None:
        print("error: VERSION constant not found in tools/check_site.py", file=sys.stderr)
        return 1

    if not argv:
        print("current version: " + current)
        print("usage: python tools/bump_version.py <new-version>")
        return 0

    target = argv[0].strip()
    if not re.fullmatch(r"[1-9][0-9]*", target):
        print("error: version must be a positive ASCII integer, got " + repr(argv[0]), file=sys.stderr)
        return 2

    # 先全部算好再落盘：任一文件不合法就整体不动，避免只改一半。
    errors, plan = [], []
    for name in PAGES:
        path = ROOT / name
        if not path.exists():
            errors.append("missing " + name)
            continue
        old = read_text(path)
        new, count = ASSET_RE.subn(lambda m: m.group(1) + target, old)
        if count == 0:
            errors.append(name + ": no ?v=NN asset version found")
            continue
        if new != old:
            plan.append((path, name, new, count))

    checker_old = read_text(CHECKER)
    checker_new, count = VERSION_RE.subn(lambda m: m.group(1) + target + m.group(3), checker_old)
    if count != 1:
        errors.append("tools/check_site.py: expected exactly 1 VERSION constant, found " + str(count))
    elif checker_new != checker_old:
        plan.append((CHECKER, "tools/check_site.py", checker_new, 1))

    if errors:
        for err in errors:
            print("ERR  " + err, file=sys.stderr)
        print("aborted: no file was changed.", file=sys.stderr)
        return 1

    written = []
    try:
        for path, name, new, _count in plan:
            write_atomic(path, new)
            written.append(name)
    except OSError as err:
        print("error: write failed after " + (", ".join(written) or "none") + ": " + str(err), file=sys.stderr)
        return 1
    changed = [(name, count) for _path, name, _new, count in plan]

    if changed:
        print("bumped " + current + " -> " + target + ":")
        for name, count in changed:
            print("  " + name + ": " + str(count) + " ref(s)")
    else:
        print("already at " + target + "; nothing changed (5 HTML + tools/check_site.py).")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
