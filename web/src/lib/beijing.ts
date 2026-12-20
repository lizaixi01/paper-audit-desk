// 带时区的时间表示一个瞬间。看板已有的北京时间和纯日期不用再加八小时。
export function beijingTime(value?: string | null): string {
  if (!value) return '—'
  const iso = value.trim().replace(' ', 'T')
  const time = Date.parse(iso.length === 10 || /(?:Z|[+-]\d\d:?\d\d)$/i.test(iso) ? iso : iso + '+08:00')
  if (!Number.isFinite(time)) return '—'
  return new Date(time + 8 * 3600_000).toISOString().slice(0, 16).replace('T', ' ')
}

export function remaining(end: number, now: number) {
  if (!Number.isFinite(end)) return '截止时间待确认'
  if (end <= now) return '已到期'
  const seconds = Math.ceil((end - now) / 1000)
  const hours = Math.floor(seconds / 3600)
  const minutes = Math.floor(seconds / 60) % 60
  return '剩余 ' + (hours ? hours + ' 小时 ' : '') + (hours || minutes ? minutes + ' 分 ' : '') + seconds % 60 + ' 秒'
}
