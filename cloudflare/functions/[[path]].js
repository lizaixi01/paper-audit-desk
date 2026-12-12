// Cloudflare Pages 上的审计台镜像：把每个请求原样转给 github.io，再把结果交回访客。
// 国内访问 github.io 常随机卡 10 秒以上，访问 Cloudflare 稳定；Cloudflare 到 github.io 走海外线路不卡。
// 镜像不存任何内容，github.io 一更新这里就是新的；不需要随数据提交重新部署。
const ORIGIN = 'https://lizaixi01.github.io';
const BASE = '/paper-audit-desk';

// 在 Cloudflare 边缘缓存的秒数。github.io 自己的 CDN 已缓存 600 秒，这里再短一些，基本不增加延迟。
const ttl = path => (/^\/(?:data|reports)\//.test(path) ? 30 : 120);

// 访客可能用两种地址形态：镜像根（/join、/assets/…）或带项目前缀（/paper-audit-desk/join）；
// 构建产物里的资源是绝对路径 /paper-audit-desk/assets/…，两种形态都会打到镜像。
const prefixed = path => path === BASE || path.startsWith(BASE + '/');

// 上游只认带前缀的路径：已经带前缀的原样用，其余补一次 BASE
// （绝不能无条件拼 BASE，否则 /paper-audit-desk/assets/x.js 会变成 /paper-audit-desk/paper-audit-desk/assets/x.js）。
const originPath = path => (prefixed(path) ? path : BASE + path);

// 上游视角的路径（去掉项目前缀）：给缓存分档和 Location 改写用。
const barePath = path => (prefixed(path) ? path.slice(BASE.length) || '/' : path);

export async function onRequest({ request }) {
  if (request.method !== 'GET' && request.method !== 'HEAD') {
    return new Response('只读镜像', { status: 405, headers: { allow: 'GET, HEAD' } });
  }
  const url = new URL(request.url);
  const target = ORIGIN + originPath(url.pathname) + url.search;
  const r = await fetch(target, {
    method: request.method,
    redirect: 'manual',
    cf: { cacheEverything: true, cacheTtl: ttl(barePath(url.pathname)) },
  });
  const headers = new Headers(r.headers);
  // github.io 的跳转（如目录补斜杠）指向它自己的地址，改回镜像地址，访客不会被带回 github.io。
  // 改写按访客进来时的形态：用 /paper-audit-desk/join 进来的保留前缀，用 /join 进来的回到 /join。
  const loc = headers.get('location');
  if (loc) {
    const to = new URL(loc, target);
    if (to.origin === ORIGIN && prefixed(to.pathname)) {
      const rest = barePath(to.pathname);
      headers.set('location', url.origin + (prefixed(url.pathname) ? BASE + rest : rest) + to.search);
    }
  }
  headers.set('x-mirror-of', ORIGIN + BASE + '/');
  return new Response(r.body, { status: r.status, statusText: r.statusText, headers });
}
