"""单篇观察前离线比对官网的掩码，避免选错编程密钥。全程只输出检查结果。"""
import hmac
import json
import os
import re


def matches(key, mask):
    # 只核对平台显示的前 6 位和后 4 位。掩码是防误选检查，不能替代账号授权。
    if not re.fullmatch(r'[!-~]{16,512}', key) or '...' in key:
        return False
    if not re.fullmatch(r'[a-zA-Z0-9_-]{6}\.\.\.[a-zA-Z0-9_-]{4}', mask):
        return False
    return hmac.compare_digest(key[:6] + '...' + key[-4:], mask)


if __name__ == '__main__':
    ok = matches(os.environ.get('PIRTEN_CODING_KEY', ''), os.environ.get('PIRTEN_CODING_CHECK', ''))
    print(json.dumps(dict(ok=ok,
                          reason='编程密钥掩码一致' if ok else '编程密钥或掩码缺失、格式错误或不匹配',
                          next='继续单篇观察' if ok else '已停止。请核对授权账号的密钥页和仓库设置。'),
                     ensure_ascii=False))
    raise SystemExit(0 if ok else 1)
