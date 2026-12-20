import { useEffect, useState } from 'react'
import { str } from '../lib/format'

/** 图标未加载或缺失时沿用通用图标。原 SVG 的 currentColor 跟随深浅主题。 */
export default function ProviderLogo({ provider, size = 16, fallback = null }: {
  provider?: string; size?: number; fallback?: React.ReactNode
}) {
  const [logos, setLogos] = useState<typeof import('../lib/providerLogos')>()
  useEffect(() => {
    if (provider && !logos) void import('../lib/providerLogos').then(setLogos).catch(() => {})
  }, [provider, logos])
  const svg = logos?.providerLogo(str(provider))
  if (!svg) return fallback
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
