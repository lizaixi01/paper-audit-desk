import { defineConfig, type Plugin } from 'vite'
import react from '@vitejs/plugin-react'
import tailwindcss from '@tailwindcss/vite'
import { execFile } from 'node:child_process'
import { promisify } from 'node:util'
import { createReadStream, existsSync, statSync } from 'node:fs'
import type { IncomingMessage, ServerResponse } from 'node:http'
import { extname, join, normalize, resolve } from 'node:path'

const ROOT = resolve(import.meta.dirname, '..')
const BASE = '/paper-audit-desk/'

// 本地 dev/preview 从仓库根提供运行时数据与静态内容；构建产物不带 data/，
// 发布分支上的 data/ 由 sync-pages.yml 单独维护。
const CONTENT = ['data', 'reports', 'badges', 'prompt', 'tools', 'join-zh.txt']
const TYPES: Record<string, string> = {
  '.json': 'application/json; charset=utf-8',
  '.md': 'text/markdown; charset=utf-8',
  '.txt': 'text/plain; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.py': 'text/plain; charset=utf-8',
}

// 发布时生成的文件，本地按源数据的修改时间异步生成。多个页面共享同一次计算。
const DERIVED: Record<string, string> = {
  'data/lean_index.json': 'index', 'data/lean_detail.json': 'detail', 'data/lean_list.json': 'list',
  'data/bulletin.json': 'bulletin', 'data/dashboard.json': 'dashboard', 'data/profiles.json': 'profiles',
}
const SOURCES: Record<string, string[]> = {
  bulletin: ['overview', 'tasks', 'lean_credits', 'findings', 'activity'],
  profiles: ['progress', 'tasks', 'claims', 'proposals'],
  dashboard: ['lean', 'overview', 'ai_usage', 'proposals', 'duties', 'owners'],
}
const derived = new Map<string, { version: string; pending: Promise<Buffer | null> }>()
function derivedBody(kind: string) {
  const files = (SOURCES[kind] || ['lean']).map(n => join(ROOT, 'data', n + '.json'))
  const version = files.map(path => existsSync(path) ? statSync(path).mtimeMs : 0).join(',')
  const hit = derived.get(kind)
  if (hit?.version === version) return hit.pending
  const pending = promisify(execFile)('python3', [join(ROOT, 'tools', 'web_data.py'), '-', kind],
    { encoding: 'buffer', maxBuffer: 1 << 30 }).then(({ stdout }) => stdout, () => {
    derived.delete(kind)
    return null
  })
  derived.set(kind, { version, pending })
  return pending
}

async function serveContent(req: IncomingMessage, res: ServerResponse, next: () => void) {
  const url = decodeURIComponent((req.url || '').split('?')[0])
  if (!url.startsWith(BASE)) return next()
  const rel = url.slice(BASE.length)
  if (!CONTENT.some((p) => rel === p || rel.startsWith(p + '/'))) return next()
  if (DERIVED[rel]) {
    const body = await derivedBody(DERIVED[rel])
    res.statusCode = body ? 200 : 404
    res.setHeader('content-type', TYPES['.json'])
    res.setHeader('cache-control', 'no-store')
    res.end(body ?? 'not found')
    return
  }
  const file = normalize(join(ROOT, rel))
  if (!file.startsWith(ROOT) || !existsSync(file) || !statSync(file).isFile()) {
    res.statusCode = 404
    res.end('not found')
    return
  }
  res.setHeader('content-type', TYPES[extname(file)] || 'application/octet-stream')
  res.setHeader('cache-control', 'no-store')
  createReadStream(file).pipe(res)
}

function staticContent(): Plugin {
  return {
    name: 'desk-static-content',
    configureServer(server) { server.middlewares.use(serveContent) },
    configurePreviewServer(server) { server.middlewares.use(serveContent) },
  }
}

export default defineConfig({
  base: BASE,
  plugins: [react(), tailwindcss(), staticContent()],
  build: {
    outDir: 'dist',
    sourcemap: false,
    // 首屏要的 JS 合成一个文件（国内每个请求都要等 GitHub 好几秒，文件越多越容易碰上最慢的那个）；
    // 报告的 Markdown 渲染只在打开论文抽屉时才下（PaperDrawer 动态 import）。
    rollupOptions: {
      output: {
        // 入口和 HTML 同级，构建后内嵌时 import('./assets/…') 的相对地址不变。
        entryFileNames: '[name]-[hash].js',
        manualChunks(id: string) {
          if (id.includes('node_modules/marked') || id.includes('node_modules/dompurify')) return 'markdown'
          return undefined
        },
      },
    },
  },
})
