// 镜像只缓存公开的整页。数据版本索引和明细走独立请求，不随页面一起延长缓存。
const ORIGIN = 'https://lizaixi01.github.io';
const BASE = '/paper-audit-desk';

// 账户、搜索、论文编号只在浏览器中解析。共享入口缓存，避免每位访客单独回源。
// 版本索引时间桶和数据摘要必须保留，不能把两个版本并在一起。
const page = /^\/(?:index\.html|(?:dashboard|join|results|community|user|findings)(?:\.html)?)?$/;
const hashed = /^\/assets\/[^/]+-[\w-]{8,}\.(?:js|css|woff2?|png|webp|svg)$/;
const pageTTL = 30;
const refreshAfter = 10;
// 旧正文只为条件请求保留。超过 pageTTL 必须得到源站确认才能再用。
const retainForValidation = 30 * 60;
function policy(path) {
  if (hashed.test(path)) return [31536000, 'public, max-age=31536000, immutable'];
  if (path === '/sw.js' || path === '/data/views.json') return [5, 'no-cache'];
  if (page.test(path)) return [pageTTL, 'public, max-age=0, must-revalidate'];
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

// 同一节点的访客共用一个页面。10 秒后由下一次访问顺便更新，最长只用 30 秒。
// 回源不再叠加 fetch 的缓存，后台更新失败也不能延长旧版寿命。
async function publicPage(context, path, target) {
  const cache = globalThis.caches?.default;
  const key = new Request(new URL(BASE + path, context.request.url));
  const hit = await cache?.match(key).catch(() => undefined);
  const tag = hit?.headers.get('etag');
  const refresh = async (background = false) => {
    // 后台请求期间访客会读走 hit 的正文，提前留下用于 304 的副本。
    const previous = tag && background ? hit.clone() : hit;
    const origin = await fetch(target, {
      redirect: 'manual', cache: 'no-store', headers: tag ? { 'If-None-Match': tag } : {},
    });
    const response = origin.status === 304 && tag ? previous : origin;
    if (cache && response.status === 200 && response.headers.get('content-type')?.includes('text/html')
        && !response.headers.has('set-cookie')) {
      const saved = new Response(background ? response.body : response.clone().body, response);
      // Workers 读到的是解码后的正文。缓存里保留上游压缩头会让命中时再压一次。
      saved.headers.delete('content-encoding');
      saved.headers.delete('content-length');
      saved.headers.delete('age');
      saved.headers.set('date', new Date().toUTCString());
      saved.headers.set('cache-control', 'public, max-age=' + (saved.headers.has('etag') ? retainForValidation : pageTTL));
      saved.headers.set('x-desk-stored', String(Date.now()));
      if (background) return cache.put(key, saved);
      context.waitUntil(cache.put(key, saved).catch(() => {}));
    }
    if (background) return response.body?.cancel();
    return response;
  };
  if (hit) {
    const age = Date.now() - Number(hit.headers.get('x-desk-stored'));
    if (age >= 0 && age < pageTTL * 1000) {
      if (age >= refreshAfter * 1000) context.waitUntil(refresh(true).catch(() => {}));
      return hit;
    }
  }
  return refresh();
}

export async function onRequest(context) {
  const { request } = context;
  if (request.method !== 'GET' && request.method !== 'HEAD') {
    return new Response('只读镜像', { status: 405, headers: { allow: 'GET, HEAD' } });
  }
  const url = new URL(request.url);
  const path = barePath(url.pathname);
  const [seconds, control] = policy(path);
  const target = ORIGIN + originPath(url.pathname) + (page.test(path) ? '' : url.search);
  const r = page.test(path) && request.method === 'GET' ? await publicPage(context, path, target) : await fetch(target, {
    method: request.method,
    redirect: 'manual',
    cf: { cacheEverything: true, cacheTtlByStatus: { '200': seconds, '201-599': -1 } },
  });
  const headers = new Headers(r.headers);
  headers.delete('x-desk-stored');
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
