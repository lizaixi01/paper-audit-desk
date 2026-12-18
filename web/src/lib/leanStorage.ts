// The repository stores long audit evidence and superseded submissions in
// separate files. Legacy full lean.json files still need no additional reads.
type Row = Record<string, unknown>
type Rows = Record<string, Row>
const object = (value: unknown): value is Row =>
  !!value && typeof value === 'object' && !Array.isArray(value)

export function isLeanPart(path: string) {
  return path === 'data/lean_archive.json' || /^data\/lean_blobs\/[0-9a-f]{2}\.json$/.test(path)
}

export function leanParts(value: unknown): Record<string, string> {
  if (!object(value) || !Object.hasOwn(value, '_storage')) return {}
  const storage = value._storage
  if (!object(storage) || storage.version !== 1 || !object(storage.parts)
      || !Object.hasOwn(storage.parts, 'lean_archive.json')) throw Error('Invalid Lean storage manifest')
  const parts: Record<string, string> = {}
  for (const [name, hash] of Object.entries(storage.parts)) {
    if (!isLeanPart('data/' + name) || typeof hash !== 'string' || !/^[0-9a-f]{64}$/.test(hash)) {
      throw Error('Invalid Lean storage part: ' + name)
    }
    parts[name] = hash
  }
  return parts
}

export function restoreLean(value: unknown, parts: Record<string, unknown>): unknown {
  const manifest = leanParts(value)
  if (!Object.keys(manifest).length) return value
  const root = value as Row
  const archive = parts['lean_archive.json']
  if (!object(archive) || !object(archive.order)) throw Error('Invalid Lean archive')
  const { _storage, ...restored } = root
  for (const kind of ['forms', 'claims']) {
    const active = root[kind]
    const older = archive[kind]
    if (!object(active) || !object(older) || Object.keys(older).some(id => Object.hasOwn(active, id))) {
      throw Error('Invalid Lean archive: ' + kind)
    }
    const rows = { ...active, ...older } as Rows
    for (const name of Object.keys(manifest)) {
      if (name === 'lean_archive.json') continue
      const part = parts[name]
      if (!object(part) || !object(part[kind])) throw Error('Missing Lean part: ' + name)
      for (const [id, fields] of Object.entries(part[kind])) {
        if (!Object.hasOwn(rows, id) || !object(fields) || !object(rows[id])
            || Object.keys(fields).some(field => !Object.hasOwn(rows[id], field))) {
          throw Error('Invalid Lean fields: ' + id)
        }
        rows[id] = { ...rows[id], ...fields }
      }
    }
    const order = archive.order[kind]
    if (!Array.isArray(order) || order.length !== Object.keys(rows).length
        || new Set(order).size !== order.length || order.some(id => typeof id !== 'string' || !Object.hasOwn(rows, id))) {
      throw Error('Invalid Lean order: ' + kind)
    }
    restored[kind] = Object.fromEntries(order.map(id => [id, rows[id]]))
  }
  return restored
}

export async function storageHash(raw: string) {
  const hash = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(raw))
  return Array.from(new Uint8Array(hash), b => b.toString(16).padStart(2, '0')).join('')
}

export async function loadStoredLean(value: unknown, read: (name: string) => Promise<string>) {
  const manifest = leanParts(value)
  const pending = Object.entries(manifest)
  const parts: Record<string, unknown> = {}
  async function download() {
    while (pending.length) {
      const [name, expected] = pending.pop()!
      const raw = await read(name)
      if (await storageHash(raw) !== expected) throw Error('Mismatched Lean storage part: ' + name)
      parts[name] = JSON.parse(raw)
    }
  }
  await Promise.all(Array.from({ length: Math.min(4, pending.length) }, download))
  return restoreLean(value, parts)
}
