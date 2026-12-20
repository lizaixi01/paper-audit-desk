// Cloudflare Pages 上的审计台镜像：把每个请求原样转给 github.io，再把结果交回访客。
// 国内访问 github.io 常随机卡 10 秒以上，访问 Cloudflare 稳定；Cloudflare 到 github.io 走海外线路不卡。
// 只在边缘短暂缓存页面。首屏数据变动由版本索引通知，不需要随数据提交重新部署。
const ORIGIN = 'https://lizaixi01.github.io';
const BASE = '/paper-audit-desk';

// 账户、搜索、论文编号只在浏览器中解析。共享入口缓存，避免每位访客单独回源。
// 版本索引时间桶和数据摘要必须保留，不能把两个版本并在一起。
const page = /^\/(?:index\.html|(?:dashboard|join|results|community|user|findings)(?:\.html)?)?$/;
const hashed = /^\/assets\/[^/]+-[\w-]{8,}\.(?:js|css|woff2?|png|webp|svg)$/;
function policy(path) {
  if (hashed.test(path)) return [31536000, 'public, max-age=31536000, immutable'];
  if (path === '/sw.js' || path === '/data/views.json') return [5, 'no-cache'];
  if (page.test(path)) return [30, 'public, max-age=0, must-revalidate'];
  return [30, 'public, max-age=30'];
}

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
  const path = barePath(url.pathname);
  const [seconds, control] = policy(path);
  const target = ORIGIN + originPath(url.pathname) + (page.test(path) ? '' : url.search);
  const r = await fetch(target, {
    method: request.method,
    redirect: 'manual',
    cf: { cacheEverything: true, cacheTtlByStatus: { '200': seconds, '201-599': -1 } },
  });
  const headers = new Headers(r.headers);
  headers.set('cache-control', r.status === 200 ? control : 'no-store');
  // github.io 的跳转（如目录补斜杠）指向它自己的地址，改回镜像地址，访客不会被带回 github.io。
  // 改写按访客进来时的形态：用 /paper-audit-desk/join 进来的保留前缀，用 /join 进来的回到 /join。
  const loc = headers.get('location');
  if (loc) {
    const to = new URL(loc, target);
    if (to.origin === ORIGIN && prefixed(to.pathname)) {
      const rest = barePath(to.pathname);
      headers.set('location', url.origin + (prefixed(url.pathname) ? BASE + rest : rest) + (to.search || url.search));
    }
  }
  headers.set('x-mirror-of', ORIGIN + BASE + '/');
  return new Response(r.body, { status: r.status, statusText: r.statusText, headers });
}
