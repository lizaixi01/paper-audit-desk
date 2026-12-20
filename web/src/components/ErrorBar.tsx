import { beijingTime } from '../lib/beijing'
export const fmtTime = (iso: string): string => {
  const time = beijingTime(iso)
  return time === '—' ? '之前' : time.slice(5) + '（北京时间）'
}
/** 加载失败提示。savedAt：网络没连上但页面在显示本机存的旧数据时，那份数据存下的时间。 */
export default function ErrorBar({ message = '数据加载失败', onRetry, savedAt }: {
  message?: string; onRetry?: () => void; savedAt?: string
}) {
  return (
    <div className="mb-6 flex flex-wrap items-center justify-between gap-3 border border-vermilion px-4 py-3 text-sm" role="alert">
      <span className="text-vermilion">
        {savedAt ? '网络没连上，下面是 ' + fmtTime(savedAt) + ' 存在本机的数据，可能不是最新' : message + '，请检查网络后重试'}。
      </span>
      {onRetry && (
        <button type="button" onClick={onRetry} className="border border-line px-3 py-1.5 text-xs hover:border-dim">
          重试
        </button>
      )}
    </div>
  )
}
