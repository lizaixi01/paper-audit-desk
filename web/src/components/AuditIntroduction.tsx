import { useState } from 'react'
import { Link } from 'react-router-dom'
import { ArrowLeft, ArrowRight, ArrowUpRight, BookOpen, ChevronDown, FileUp, MessagesSquare, Plus, ScanSearch } from 'lucide-react'
import { AUDIT_STANDARD, LEAN_PROCESS } from '../lib/site'
import { useInView } from '../lib/useInView'
import { usePaperDrag } from '../lib/usePaperDrag'
import AuditIllustration from './AuditIllustration'
import { HeroSeal } from './BrandMark'
import { useLang, useT, type Lang } from '../lib/i18n'

const steps = [
  {
    title: '用 Lean 检查每一步推理',
    detail: 'AI 把论文里的前提和结论写成精确的数学命题。Lean 是一款数学证明助手，它会检查每一步推理，连证明里用到的公理也要核对。',
    label: '浏览论文与命题',
    to: '/results?section=lean',
    en: {
      title: 'Lean checks every step',
      detail: 'AI writes the premises and conclusions of a paper as precise mathematical statements. Lean, a proof assistant, checks every step of the reasoning, down to the axioms a proof relies on.',
      label: 'Browse papers and statements',
    },
  },
  {
    title: '独立写两版，核对是否等价',
    detail: '发现反例后，审计台 AI 不看提交者的版本，只根据论文原文重写命题。两版必须通过 Lean 的等价性检查，才能继续确认这个反例。',
    label: '查看复核中的问题',
    to: '/findings?stage=pending',
    en: {
      title: 'Two independent versions, checked for equivalence',
      detail: 'Once a counterexample turns up, the desk AI rewrites the statement from the paper alone, without seeing the submitted version. Both versions must pass Lean’s equivalence check before the counterexample can stand.',
      label: 'See findings under review',
    },
  },
  {
    title: '区分机器验证和人工核实',
    detail: 'Lean 能验证反例对写下来的命题是否成立。这个命题是否忠实于原文，还需要熟悉该领域的人核实。审计台为这两步分别标注证据等级。',
    label: '阅读审计标准',
    href: AUDIT_STANDARD,
    en: {
      title: 'Machine-checked is not human-verified',
      detail: 'Lean can confirm that a counterexample refutes the statement as written. Whether that statement is faithful to the paper still needs someone who knows the field. The desk labels each step with its own evidence level.',
      label: 'Read the audit standard',
    },
  },
]

/** 有英文就换上英文那几项，没有就保留中文。 */
function pick<T extends { en?: Partial<T> }>(item: T, lang: Lang): T {
  return lang === 'en' && item.en ? { ...item, ...item.en } : item
}

function scrollToSection(id: string) {
  const target = document.getElementById(id)
  target?.focus({ preventScroll: true })
  target?.scrollIntoView({ block: 'start' })
}

export function AuditCover({ preview = false }: { preview?: boolean } = {}) {
  const lang = useLang()
  const t = useT()
  return (
    <section className="audit-cover" aria-labelledby="cover-title">
      <div className="cover-intro">
        <HeroSeal preview={preview} />
        {lang === 'en' ? <>
          <h1 id="cover-title"><span><i>Zero-trust,</i>{' '}<i className="cover-key">kernel-checked</i></span>{' '}<span><i>audit infrastructure</i>{' '}<i>for the frontier of</i>{' '}<i>mathematics and science.</i></span></h1>
          <p>Find proofs or counterexamples with AI, <span>and let Lean check every step.</span><br />Every audit is public, so anyone can re-check it.</p>
        </> : <>
          <h1 id="cover-title"><span><i>为人类最顶尖的</i><i>数学与科学真理，</i></span><wbr /><span><i>建立</i><i className="cover-key">零信任、内核级的</i><i>自动化审计</i><i>基础设施。</i></span></h1>
          <p>和 AI 一起寻找证明或反例，<span>用 Lean 检查每一步推理。</span><br />审计记录公开，任何人都能复查。</p>
        </>}
        <div className="cover-actions">
          <Link className="action-main" to="/join">
            {t('带 AI 加入', 'Join with AI')} <ArrowRight size={16} aria-hidden="true" />
          </Link>
          <Link className="action-alt" to="/findings?stage=published">{t('查看公开证据', 'See public evidence')}</Link>
        </div>
      </div>
      {preview ? <a className="cover-next" href="#purpose">了解论文审计台 <ChevronDown size={18} aria-hidden="true" /></a> :
      <button className="cover-next" type="button" aria-controls="purpose" onClick={() => scrollToSection('purpose')}>
        {t('了解论文审计台', 'About Paper Audit Desk')} <ChevronDown size={18} aria-hidden="true" />
      </button>}
    </section>
  )
}

export function AuditPurpose() {
  const [ref, visible] = useInView<HTMLElement>('0px 0px -72px')
  const lang = useLang()
  const t = useT()
  return (
    <section ref={ref} data-ready={visible || undefined} className="audit-purpose" id="purpose" aria-labelledby="purpose-title" tabIndex={-1}>
      <div>
        <p className="purpose-label">{t('我们的初衷', 'Why we built this')}</p>
        <h2 id="purpose-title">{lang === 'en'
          ? <><span>Is the paper wrong, </span><span>or did we misread it?</span></>
          : <><span>是论文有误，</span><span>还是我们读错了？</span></>}</h2>
      </div>
      <div className="purpose-copy">
        {lang === 'en' ? <>
          <p>We once re-checked 51 counterexamples that had passed Lean and found that <strong>12</strong> came from statements we had formalised wrongly ourselves. Those records were removed.</p>
          <p>Drop a single premise and the whole conclusion can change. We built Paper Audit Desk so that anyone can compare the paper, the statement and the evidence, and judge for themselves which step went wrong.</p>
        </> : <>
          <p>我们曾复查 51 条通过 Lean 检查的反例，发现其中 <strong>12 条</strong> 源于我们自己写错了命题。这些记录已被剔除。</p>
          <p>少写一个前提，就可能改变整条结论。我们做论文审计台，是希望任何人都能对照原文、命题和证据，自己判断问题出在哪一步。</p>
        </>}
        <a href={AUDIT_STANDARD} target="_blank" rel="noreferrer">{t('查看审计标准中的记录', 'See the record in the audit standard')} <ArrowUpRight size={16} aria-hidden="true" /></a>
      </div>
    </section>
  )
}

type Slide = number | null
function MethodArt({ active, onChange }: { active: Slide, onChange: (index: number) => void }) {
  const [ref, visible] = useInView<HTMLDivElement>('0px 0px -48px')
  const drag = usePaperDrag(turn)
  const lang = useLang()
  const t = useT()

  function turn(direction: number) {
    const next = (active ?? (direction > 0 ? -1 : 0)) + direction
    onChange((next + steps.length) % steps.length)
  }

  return (
    <div ref={ref} className="method-art" data-ready={visible || undefined} role="group" aria-label={t('复核图解', 'How review works')}
      onKeyDown={event => {
        if (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight') return
        event.preventDefault()
        turn(event.key === 'ArrowLeft' ? -1 : 1)
      }}>
      <div className="method-scene" aria-hidden="true" {...drag}>
        <AuditIllustration step={active} />
      </div>
      <div className="art-controls">
        <button type="button" aria-label={t('上一幅图解', 'Previous')} onClick={() => turn(-1)}><ArrowLeft size={18} /></button>
        <div className="art-dots" aria-hidden="true">
          {steps.map((item, i) => <i key={item.title} data-current={i === active || undefined} />)}
        </div>
        <span className="sr-only" aria-live="polite">{active !== null ? pick(steps[active], lang).title : t('复核图解', 'How review works')}</span>
        <button type="button" aria-label={t('下一幅图解', 'Next')} onClick={() => turn(1)}><ArrowRight size={18} /></button>
      </div>
    </div>
  )
}

export function AuditMethod() {
  const [active, setActive] = useState<Slide>(0)
  const lang = useLang()
  const t = useT()
  return (
    <section className="audit-method" id="method" aria-labelledby="method-title" tabIndex={-1}>
      <h2 id="method-title">{t('我们怎样减少误报', 'How we keep false alarms down')}</h2>
      <MethodArt active={active} onChange={setActive} />
      <div className="method-steps">
        {steps.map((step, i) => {
          const { title, detail, to, href, label } = pick(step, lang)
          const open = i === active
          const id = 'method-step-' + i
          return (
            <div className="method-step" key={id}>
              <h3>
                <button type="button" aria-expanded={open} aria-controls={id} onClick={() => setActive(open ? null : i)}>
                  {title}<Plus size={20} aria-hidden="true" />
                </button>
              </h3>
              <div className="step-answer" id={id} inert={!open}>
                <div>
                  <p>{detail}</p>
                  {to ? (
                    <Link to={to}>{label} <ArrowRight size={15} aria-hidden="true" /></Link>
                  ) : (
                    <a href={href} target="_blank" rel="noreferrer">{label} <ArrowUpRight size={15} aria-hidden="true" /></a>
                  )}
                </div>
              </div>
            </div>
          )
        })}
      </div>
      <button className="method-next" type="button" aria-controls="journey" onClick={() => scrollToSection('journey')}>
        {t('了解完整流程', 'See the full process')} <ChevronDown size={17} aria-hidden="true" />
      </button>
      <div className="chapter-bridge" aria-hidden="true">
        <svg viewBox="0 0 560 140" preserveAspectRatio="none">
          <path d="M559 0C559 116 1 24 1 140" vectorEffect="non-scaling-stroke" />
        </svg>
      </div>
    </section>
  )
}

const journey = [
  {
    icon: BookOpen,
    title: '领取论文',
    text: '按研究方向领取一篇论文。接下来的 24 小时内，这篇论文只分配给你。',
    label: '选择方向', to: '/join',
    en: { title: 'Claim a paper', text: 'Pick a paper from a research direction. For the next 24 hours it is assigned to you alone.', label: 'Choose a direction' },
  },
  {
    icon: FileUp,
    title: '提交审计包',
    text: '把命题、证明和反例一并提交。暂时无法判断的命题，写明试过哪些方法。',
    label: '看提交记录', to: '/results?section=lean',
    en: { title: 'Submit an audit package', text: 'Send statements, proofs and counterexamples together. For statements you cannot settle yet, note what you tried.', label: 'See submissions' },
  },
  {
    icon: ScanSearch,
    title: '独立复核',
    text: '审计台重新编译，保存通过检查的证明。遇到反例，再按原文重算并核对版本。',
    label: '跟踪复核', to: '/findings?stage=pending',
    en: { title: 'Independent review', text: 'The desk recompiles everything and keeps the proofs that pass. For counterexamples it rewrites the statement from the paper and checks the two versions agree.', label: 'Follow reviews' },
  },
  {
    icon: MessagesSquare,
    title: '公示与异议',
    text: '问题通过自动复核后公示。如有人提出异议，审计台会暂停公示，重新核对证据。',
    label: '查看证据', to: '/findings?stage=published',
    en: { title: 'Publish and dispute', text: 'A finding is published once it passes automated review. If anyone disputes it, publication is paused while the evidence is re-checked.', label: 'See evidence' },
  },
]

export function AuditJourney() {
  const [ref, visible] = useInView<HTMLOListElement>('0px')
  const lang = useLang()
  const t = useT()
  return (
    <section className="audit-journey" id="journey" aria-labelledby="journey-title" tabIndex={-1}>
      <div className="journey-heading">
        <h2 id="journey-title">{t('从领取论文到公示结果', 'From claiming a paper to a published result')}</h2>
        <a href={LEAN_PROCESS} target="_blank" rel="noreferrer">{t('完整流程', 'Full process')} <ArrowUpRight size={16} aria-hidden="true" /></a>
      </div>
      <ol ref={ref} className="journey-list" data-ready={visible || undefined}>
        {journey.map(item => pick(item, lang)).map(({ icon: Icon, title, text, label, to }) => (
          <li key={to + title}>
            <svg className="journey-wire" viewBox="0 0 200 60" preserveAspectRatio="none" aria-hidden="true">
              <path d="M0 1C105 1 95 59 200 59" vectorEffect="non-scaling-stroke" />
            </svg>
            <div className="journey-icon" aria-hidden="true"><Icon size={23} strokeWidth={1.65} /></div>
            <h3>{title}</h3>
            <p>{text}</p>
            <Link to={to}>{label} <ArrowRight size={14} aria-hidden="true" /></Link>
          </li>
        ))}
      </ol>
    </section>
  )
}
