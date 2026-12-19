"""Download only publicly catalogued PDF candidates. No cookies or ambient credentials."""
import http.client
import ipaddress
import re
import socket
import ssl
import time
from urllib.parse import urljoin, urlsplit


def address(url):
    if not isinstance(url, str) or len(url) > 2048 or re.search(r'[\s\\\x00-\x1f\x7f]', url):
        return None
    try:
        u = urlsplit(url)
        if (u.scheme == 'https' and u.hostname and u.username is None and
                u.port in (None, 443) and not u.fragment and '%' not in u.netloc):
            return u
    except ValueError:
        pass
    return None


def public_ip(host):
    # Pin the validated address on the socket. TLS still authenticates the DNS name.
    ips = [ipaddress.ip_address(a[4][0]) for a in socket.getaddrinfo(host, 443, type=socket.SOCK_STREAM)]
    if not ips or any(not ip.is_global or ip.is_multicast or ip.is_reserved or
                      getattr(ip, 'ipv4_mapped', None) for ip in ips):
        raise ValueError('non-public host')
    return str(ips[0])


def download(url, headers, limit, timeout):
    deadline = time.monotonic() + timeout

    def remaining():
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError
        return left

    try:
        for _ in range(5):
            u = address(url)
            if not u:
                return 0, b''
            ip = public_ip(u.hostname)
            conn = http.client.HTTPSConnection(u.hostname, timeout=remaining())
            try:
                with socket.create_connection((ip, 443), timeout=remaining()) as raw:
                    raw.settimeout(remaining())
                    conn.sock = ssl.create_default_context().wrap_socket(raw, server_hostname=u.hostname)
                    conn.request('GET', (u.path or '/') + ('?' + u.query if u.query else ''), headers=headers)
                    with conn.getresponse() as res:
                        if res.status in (301, 302, 303, 307, 308) and res.getheader('Location'):
                            url = urljoin(url, res.getheader('Location'))
                            continue
                        if res.status != 200:
                            return res.status, b''
                        size = res.length
                        if size is not None and size > limit:
                            return 413, b''
                        data = bytearray()
                        while len(data) <= limit:
                            remaining()
                            block = res.read1(min(65536, limit + 1 - len(data)))
                            if not block:
                                break
                            data.extend(block)
                        if len(data) > limit:
                            return 413, b''
                        if (size is not None and len(data) != size) or not data.startswith(b'%PDF-') or not data.rstrip().endswith(b'%%EOF'):
                            return 422, b''
                        return 200, bytes(data)
            finally:
                conn.close()
    except (OSError, ValueError, http.client.HTTPException):
        pass
    return 0, b''
