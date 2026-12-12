import { str } from '../lib/format'

// 模型开发方的 Logo（tools/agents.py 的 PROVIDERS），来源和许可见 assets/providers/README.md。
// 构建时内联成字符串：单色的跟随文字颜色（fill="currentColor"），深浅主题都能看清。
const SVGS = import.meta.glob<string>('../assets/providers/*.svg', { query: '?raw', import: 'default', eager: true })

const LOGOS: Record<string, string> = {}
for (const [path, svg] of Object.entries(SVGS)) {
  LOGOS[path.slice(path.lastIndexOf('/') + 1, -'.svg'.length)] = svg
}

export const providerSlug = (p?: string): string =>
  str(p).toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '')

export const hasProviderLogo = (p?: string): boolean => Boolean(LOGOS[providerSlug(p)])

/** 开发方 Logo；没有对应文件时什么也不画，调用方照常显示文字。 */
export default function ProviderLogo({ provider, size = 16 }: { provider?: string; size?: number }) {
  const svg = LOGOS[providerSlug(provider)]
  if (!svg) return null
  return (
    <span
      className="inline-flex shrink-0 items-center justify-center [&>svg]:h-full [&>svg]:w-full"
      style={{ width: size, height: size }}
      role="img"
      aria-label={str(provider)}
      title={str(provider)}
      dangerouslySetInnerHTML={{ __html: svg }}
    />
  )
}
