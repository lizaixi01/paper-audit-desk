export default function BrandMark({ className = '' }: { className?: string }) {
  return (
    <svg viewBox="0 0 64 64" className={className} role="img" aria-label="Paper Audit Desk 标志">
      <rect width="64" height="64" fill="var(--surface)" stroke="var(--ink)" strokeWidth="2" />
      <path d="M12 32h40M32 12v40" stroke="var(--ink)" strokeWidth="0.8" opacity="0.45" />
      <rect x="14" y="14" width="36" height="36" fill="none" stroke="var(--vermilion)" strokeWidth="2" />
      <circle cx="32" cy="32" r="9.5" fill="none" stroke="var(--vermilion)" strokeWidth="2" />
      <path d="M27.4 32.2l3.4 3.4 6.2-7.4" fill="none" stroke="var(--vermilion)" strokeWidth="2.4" strokeLinecap="square" />
    </svg>
  )
}
