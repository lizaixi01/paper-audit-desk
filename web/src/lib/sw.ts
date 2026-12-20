// 回访秒开（网页本身）：生产构建里注册本站的 service worker（web/scripts/sw-template.js），
// 页面 HTML 和 JS/CSS 从本机读，不等服务器。数据不走它（见 store.ts）。
// 开发服务器、离线快照（file://）不注册。web/sw.json 关掉时（急刹车）注销已有的。
import { routerBasename } from './router'
import { snapshot } from './content'
import swConfig from '../../sw.json'

export function setupServiceWorker(): void {
  if (!import.meta.env.PROD || snapshot || typeof navigator === 'undefined' || !('serviceWorker' in navigator)) return
  if (location.protocol !== 'https:' && location.hostname !== 'localhost' && location.hostname !== '127.0.0.1') return
  const sw = navigator.serviceWorker
  if (!swConfig.enabled) {
    void sw.getRegistrations().then(list => list.forEach(r => void r.unregister())).catch(() => {})
    return
  }
  // 等页面加载完再注册：安装时取的文件不和首屏抢带宽。
  const register = () => {
    // 镜像可以挂在根路径，注册到构建期子目录将接管不到 /dashboard 等页面。
    const scope = routerBasename(location.pathname) + '/'
    void sw.register(scope + 'sw.js', { scope, updateViaCache: 'none' })
      .catch(() => { /* 隐私模式等不支持：照常联网 */ })
  }
  if (document.readyState === 'complete') register()
  else addEventListener('load', register, { once: true })
}
