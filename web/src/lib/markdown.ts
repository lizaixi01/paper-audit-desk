import DOMPurify from 'dompurify'
import katex from './math'
import { Marked } from 'marked'

const marked = new Marked({
  gfm: true,
  breaks: false,
})

function escapeHtml(s: string): string {
  return s.replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c] as string))
}

function tex(tex: string, displayMode: boolean): string {
  try {
    return katex.renderToString(tex, { displayMode, throwOnError: false, strict: 'ignore' })
  } catch {
    return escapeHtml(displayMode ? '$$' + tex + '$$' : '$' + tex + '$')
  }
}

// 用 marked 扩展在 Markdown 阶段渲染公式，避免整页 auto-render 扫 DOM。
marked.use({
  extensions: [
    {
      name: 'blockMath',
      level: 'block',
      start(src) { return src.indexOf('$$') },
      tokenizer(src) {
        const m = /^\$\$([\s\S]+?)\$\$\s*(?:\n|$)/.exec(src)
        if (m) return { type: 'blockMath', raw: m[0], text: m[1].trim() }
        return undefined
      },
      renderer(token) { return '<div class="math-display">' + tex(String(token.text), true) + '</div>' },
    },
    {
      name: 'inlineMath',
      level: 'inline',
      start(src) { return src.indexOf('$') },
      tokenizer(src) {
        const m = /^\$([^$\n]+?)\$/.exec(src)
        if (m) return { type: 'inlineMath', raw: m[0], text: m[1].trim() }
        return undefined
      },
      renderer(token) { return tex(String(token.text), false) },
    },
  ],
})

/** 报告 Markdown → 安全 HTML（KaTeX 已在 Markdown 阶段渲染）。 */
export function renderMarkdown(md: string): string {
  const escaped = escapeHtml(md)
  const html = marked.parse(escaped) as string
  const clean = DOMPurify.sanitize(html, {
    USE_PROFILES: { html: true, mathMl: true },
    ADD_ATTR: ['target', 'rel'],
  })
  // 报告里的对照表可能比手机屏宽：包一层横向滚动容器，让表格自己滚（而不是把抽屉撑宽）。
  return clean.replace(/<table>/g, '<div class="table-scroll"><table>').replace(/<\/table>/g, '</table></div>')
}
