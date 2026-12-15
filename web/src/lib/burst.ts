/**
 * 公告栏弹出时的粒子烟花：中心大爆炸 → 两侧礼炮 → 几发后续烟花，画在全屏 canvas 上。
 * 纯装饰：不读数据，约 4 秒后自己停；返回的函数可以提前取消。
 */

interface Particle {
  x: number
  y: number
  px: number
  py: number
  vx: number
  vy: number
  size: number
  rot: number
  spin: number
  color: string
  age: number
  life: number
  /** confetti 纸片（会翻转、飘落）；spark 火星（发光、带拖尾）。 */
  kind: 'confetti' | 'spark'
}

/** 发射计划里的一发：at 毫秒后在 (x, y)（占视口的比例）朝 angle 方向、spread 张角内发 count 颗。 */
export interface Shot {
  at: number
  x: number
  y: number
  count: number
  speed: number
  angle: number
  spread: number
  kind: Particle['kind']
}

/** 固定的发射计划：坐标是视口比例，角度是弧度（-π/2 朝上）。 */
export function shots(random: () => number = Math.random): Shot[] {
  const up = -Math.PI / 2
  const plan: Shot[] = [
    { at: 0, x: .5, y: .5, count: 150, speed: 22, angle: 0, spread: Math.PI * 2, kind: 'confetti' },
    { at: 0, x: .5, y: .5, count: 90, speed: 30, angle: 0, spread: Math.PI * 2, kind: 'spark' },
    { at: 260, x: 0, y: 1, count: 80, speed: 27, angle: up + .55, spread: .7, kind: 'confetti' },
    { at: 260, x: 1, y: 1, count: 80, speed: 27, angle: up - .55, spread: .7, kind: 'confetti' },
  ]
  for (const at of [620, 900, 1200, 1550]) {
    plan.push({ at, x: .12 + random() * .76, y: .1 + random() * .34, count: 70, speed: 13, angle: 0, spread: Math.PI * 2, kind: 'spark' })
  }
  return plan
}

export function burst(canvas: HTMLCanvasElement, colors: readonly string[]): () => void {
  const ctx = canvas.getContext('2d')
  if (!ctx || !colors.length) return () => {}
  const dpr = Math.min(2, window.devicePixelRatio || 1)
  let width = 0
  let height = 0
  const fit = () => {
    width = window.innerWidth
    height = window.innerHeight
    canvas.width = Math.round(width * dpr)
    canvas.height = Math.round(height * dpr)
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0)
  }
  fit()
  window.addEventListener('resize', fit)

  // 小屏少发一些：粒子数和速度按视口宽度缩。
  const scale = Math.max(.55, Math.min(1, width / 1100))
  const queue = shots().sort((a, b) => a.at - b.at)
  const parts: Particle[] = []
  const fire = (shot: Shot) => {
    const n = Math.round(shot.count * scale)
    for (let i = 0; i < n; i++) {
      const angle = shot.angle + (Math.random() - .5) * shot.spread
      const speed = shot.speed * scale * (.25 + Math.random() * .75)
      const x = shot.x * width
      const y = shot.y * height
      parts.push({
        x, y, px: x, py: y,
        vx: Math.cos(angle) * speed,
        vy: Math.sin(angle) * speed,
        size: shot.kind === 'confetti' ? 5 + Math.random() * 6 : 1.5 + Math.random() * 2.5,
        rot: Math.random() * Math.PI * 2,
        spin: (Math.random() - .5) * .5,
        color: colors[(Math.random() * colors.length) | 0],
        age: 0,
        life: shot.kind === 'confetti' ? 110 + Math.random() * 90 : 45 + Math.random() * 40,
        kind: shot.kind,
      })
    }
  }

  let frame = 0
  let last = 0
  let start = 0
  const tick = (now: number) => {
    if (!start) { start = now; last = now }
    // 以 60 帧为 1 个步长，掉帧时最多补 3 步，免得粒子瞬移。
    const step = Math.min(3, (now - last) / 16.67)
    last = now
    while (queue.length && now - start >= queue[0].at) fire(queue.shift() as Shot)

    ctx.clearRect(0, 0, width, height)
    for (let i = parts.length - 1; i >= 0; i--) {
      const p = parts[i]
      p.age += step
      if (p.age >= p.life || p.y > height + 40) { parts.splice(i, 1); continue }
      const confetti = p.kind === 'confetti'
      const drag = Math.pow(confetti ? .955 : .94, step)
      p.px = p.x
      p.py = p.y
      p.vx *= drag
      p.vy = p.vy * drag + (confetti ? .34 : .16) * step
      p.x += p.vx * step + (confetti ? Math.sin(p.age * .11 + p.rot) * .9 * step : 0)
      p.y += p.vy * step
      p.rot += p.spin * step
      const fade = Math.min(1, (p.life - p.age) / (confetti ? 30 : 22))
      ctx.globalAlpha = fade
      if (confetti) {
        ctx.globalCompositeOperation = 'source-over'
        ctx.save()
        ctx.translate(p.x, p.y)
        ctx.rotate(p.rot)
        // 纸片绕自己的轴翻转：高度按余弦压扁。
        ctx.scale(1, Math.cos(p.age * .19 + p.rot))
        ctx.fillStyle = p.color
        // 纸片是小方块：Q.E.D. 的 ■。
        ctx.fillRect(-p.size / 2, -p.size / 2, p.size, p.size)
        ctx.restore()
      } else {
        ctx.globalCompositeOperation = 'lighter'
        ctx.strokeStyle = p.color
        ctx.lineWidth = p.size
        ctx.lineCap = 'round'
        ctx.beginPath()
        ctx.moveTo(p.px - p.vx * 1.6, p.py - p.vy * 1.6)
        ctx.lineTo(p.x, p.y)
        ctx.stroke()
      }
    }
    ctx.globalAlpha = 1
    ctx.globalCompositeOperation = 'source-over'
    if (queue.length || parts.length) frame = requestAnimationFrame(tick)
    else stop()
  }
  const stop = () => {
    cancelAnimationFrame(frame)
    window.removeEventListener('resize', fit)
    ctx.clearRect(0, 0, width, height)
  }
  frame = requestAnimationFrame(tick)
  return stop
}
