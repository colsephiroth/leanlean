// The chat log's storage: a Cloudflare Worker called leanlean-log, next to the site. README.md in site/ says how it fits together.
// Every ten minutes it looks for a new sealed file on the branch `log-data`, opens it and keeps what's inside. Visitors can only read.
//
// The file: 4 bytes n, n bytes of a wrapped key (RSA-OAEP, SHA-256), 12 bytes iv, and then, under AES-GCM:
// 4 bytes h, h bytes of JSON {"at", "files": {name: {"sha", "size"}}}, and the files one after the other. The two JSON files are gzipped, and the pictures are WebP as they are.
// Only this Worker has the key that opens it. So nothing from the chat can be read on that branch, not even in an old commit.
const FROM = 'https://raw.githubusercontent.com/colsephiroth/leanlean/log-data/log.bin'
const NAMES = ['chat.json', 'tasks.json'], PICTURE = /^pictures\/[\w-]+\.webp$/

export async function open(sealed, jwk) {
  const S = crypto.subtle, size = at => new DataView(at.buffer, at.byteOffset, 4).getUint32(0, true), n = size(sealed)
  const mine = await S.importKey('jwk', JSON.parse(jwk), { name: 'RSA-OAEP', hash: 'SHA-256' }, false, ['decrypt'])
  const key = await S.importKey('raw', await S.decrypt({ name: 'RSA-OAEP' }, mine, sealed.subarray(4, 4 + n)), 'AES-GCM', false, ['decrypt'])
  const all = new Uint8Array(await S.decrypt({ name: 'AES-GCM', iv: sealed.subarray(4 + n, 16 + n) }, key, sealed.subarray(16 + n)))
  const h = size(all), head = JSON.parse(new TextDecoder().decode(all.subarray(4, 4 + h))), files = {}
  let at = 4 + h
  for (const [name, f] of Object.entries(head.files)) files[name] = all.subarray(at, at += f.size)
  if (at !== all.length) throw Error('the sizes are wrong')
  return { head, files }
}

export async function look(env) {
  const { value: had, metadata } = await env.LOG.getWithMetadata('head', 'json')
  const r = await fetch(FROM, { headers: metadata?.etag ? { 'If-None-Match': metadata.etag } : {} })
  if (r.status === 304 || r.status === 404) return 'nothing new'
  if (!r.ok) throw Error('GitHub answered ' + r.status)
  const { head, files } = await open(new Uint8Array(await r.arrayBuffer()), env.KEY)
  // An older file never takes the place of a newer one: something may have been taken down in between.
  if (had && head.at <= had.at) return 'not newer'
  // The pictures go first, so the chat never names one that isn't there yet.
  for (const name of Object.keys(files).reverse()) if ((NAMES.includes(name) || PICTURE.test(name)) && head.files[name].sha !== had?.files[name]?.sha) await env.LOG.put(name, files[name], { metadata: { sha: head.files[name].sha } })
  // A picture that isn't in the newest file any more was taken down.
  for (const name of Object.keys(had?.files ?? {})) if (PICTURE.test(name) && !files[name]) await env.LOG.delete(name)
  await env.LOG.put('head', JSON.stringify(head), { metadata: { etag: r.headers.get('etag') } })
  return 'new: ' + head.at
}

export default {
  async scheduled(event, env) { console.log(await look(env)) },
  async fetch(request, env) {
    if (request.method !== 'GET' && request.method !== 'HEAD') return new Response('Only reading here.\n', { status: 405, headers: { allow: 'GET, HEAD' } })
    const name = new URL(request.url).pathname.replace(/^\/log\//, '')
    const picture = PICTURE.test(name), { value, metadata } = picture || NAMES.includes(name) ? await env.LOG.getWithMetadata(name, 'stream') : {}
    if (!value) return new Response('Not here.\n', { status: 404 })
    const headers = { ...(picture ? { 'content-type': 'image/webp' } : { 'content-type': 'application/json; charset=utf-8', 'content-encoding': 'gzip' }), 'cache-control': `public, max-age=${picture ? 600 : 60}`, etag: `W/"${metadata.sha}"`, 'x-content-type-options': 'nosniff' }
    if ((request.headers.get('if-none-match') || '').includes(metadata.sha)) { await value.cancel(); return new Response(null, { status: 304, headers }) }
    return new Response(request.method === 'HEAD' ? null : value, { headers, ...(picture ? {} : { encodeBody: 'manual' }) })
  },
}
