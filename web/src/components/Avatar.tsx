import { useEffect, useRef, useState } from 'react'

/**
 * GitHub 头像：两条源并发竞速，谁先成功用谁。
 *  1. github.com/<user>.png（官方头像，正常网络下最快）；
 *  2. wsrv.nl 图片代理（国内网络常阻断 github.com，代理仍可达）。
 * 两条源都用 new Image() 预载、不进 DOM，避免两份解码；命中后才把赢家交给唯一的 <img>。
 * 被阻断的 github.com 往往是长时间挂起而不是立刻报错，所以 8s 内都没成功才退回首字母。
 * 预载由 IntersectionObserver 在接近视口（rootMargin 400px）时才启动：保留懒加载，390px 下不会一次请求过多。
 *
 * 隐私取舍：只把 GitHub 用户名交给图片代理（不传 referrer / cookie，见 referrerPolicy="no-referrer"），
 * 代理仍会看到访客 IP 和这次查询的用户名。不接受这个取舍的访客看到的是首字母占位，功能不受影响。
 * 尺寸固定（width/height + style），加载前后不改变布局，避免 CLS。
 */
const RACE_TIMEOUT = 8000

export default function Avatar({ user, size = 26 }: { user: string; size?: number }) {
  const [src, setSrc] = useState('')
  const [failed, setFailed] = useState(false)
  const [visible, setVisible] = useState(false)
  const holder = useRef<HTMLSpanElement | null>(null)

  const px = Math.max(16, Math.round(size * 2))
  const name = encodeURIComponent(user)
  const githubSrc = `https://github.com/${name}.png?size=${px}`
  const proxySrc = `https://wsrv.nl/?url=github.com/${name}.png&w=${px}&h=${px}&fit=cover&mask=circle`

  // 换人时重置竞速状态，而不是沿用上一个人的结果。
  useEffect(() => {
    setSrc('')
    setFailed(false)
    setVisible(false)
  }, [user])

  // 接近视口才开始预载；没有 IntersectionObserver 时直接开始。
  useEffect(() => {
    if (!user) return
    const el = holder.current
    if (!el || typeof IntersectionObserver === 'undefined') {
      setVisible(true)
      return
    }
    const io = new IntersectionObserver(
      (entries) => {
        if (entries.some((entry) => entry.isIntersecting)) {
          setVisible(true)
          io.disconnect()
        }
      },
      { rootMargin: '400px 0px' },
    )
    io.observe(el)
    return () => io.disconnect()
  }, [user])

  // 两条 URL 同时起步，先 load 的胜出；都失败或 8s 超时退首字母。
  useEffect(() => {
    if (!user || !visible || src || failed) return
    const preloads = [githubSrc, proxySrc].map((url) => {
      const img = new Image()
      img.referrerPolicy = 'no-referrer'
      return { url, img }
    })
    let settled = false
    let misses = 0
    let timer: ReturnType<typeof setTimeout> | undefined
    const stop = () => {
      if (timer) clearTimeout(timer)
      for (const { img } of preloads) {
        img.onload = null
        img.onerror = null
        img.src = '' // 落败方的请求立即撤销，只有赢家会进入 DOM
      }
    }
    const win = (url: string) => {
      if (settled) return
      settled = true
      stop()
      setSrc(url)
    }
    const miss = () => {
      if (settled) return
      misses += 1
      if (misses === preloads.length) {
        settled = true
        stop()
        setFailed(true)
      }
    }
    for (const { url, img } of preloads) {
      img.onload = () => win(url)
      img.onerror = miss
      img.src = url
    }
    timer = setTimeout(() => {
      if (settled) return
      settled = true
      stop()
      setFailed(true)
    }, RACE_TIMEOUT)
    return () => {
      settled = true
      stop()
    }
  }, [user, visible, src, failed, githubSrc, proxySrc])

  if (!user || failed) {
    return (
      <span
        className="inline-flex shrink-0 items-center justify-center rounded-full border border-line bg-surface-2 text-[11px] uppercase text-dim"
        style={{ width: size, height: size }}
        aria-hidden="true"
      >
        {user.slice(0, 1)}
      </span>
    )
  }

  // 竞速期间用同尺寸的首字母占位：不产生布局跳动，也不提前发起第三条请求，
  // 国内网络下 wsrv 要几秒，先看到人比看到空圆更有「已经在了」的感觉。
  if (!src) {
    return (
      <span
        ref={holder}
        aria-hidden="true"
        className="inline-flex shrink-0 items-center justify-center rounded-full border border-line bg-surface-2 text-[11px] uppercase leading-none text-dim"
        style={{ width: size, height: size }}
      >
        {user.slice(0, 1)}
      </span>
    )
  }

  return (
    <img
      key={user}
      src={src}
      alt=""
      title={'@' + user}
      width={size}
      height={size}
      loading="lazy"
      decoding="async"
      referrerPolicy="no-referrer"
      onError={() => {
        // 赢家在 DOM 里意外失败时，还有另一条源可用就换过去，再失败才退首字母。
        if (src === githubSrc) setSrc(proxySrc)
        else setFailed(true)
      }}
      className="shrink-0 rounded-full border border-line bg-surface-2 object-cover"
      style={{ width: size, height: size }}
    />
  )
}
