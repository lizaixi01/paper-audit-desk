// 只由社区页按需加载。整个图标表打成一个独立模块，不能反向引用已内嵌的入口。
// 模型开发方列表见 tools/agents.py，来源和许可见 assets/providers/README.md。
const icons = import.meta.glob<string>('../assets/providers/*.svg', { query: '?raw', import: 'default', eager: true })

export const providerSlug = (p?: string): string =>
  (p ?? '').toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '')

export const providerLogo = (p?: string) => icons['../assets/providers/' + providerSlug(p) + '.svg']
