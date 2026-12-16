import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5448

open Set Filter Topology

abbrev U := ↥unitInterval

noncomputable def negU (x : U) : U :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

noncomputable def halfU : U := ⟨1/2, by norm_num, by norm_num⟩

theorem half_lt : halfU < ⊤ := show (1:ℝ)/2 < 1 by norm_num

theorem half_pos : ⊥ < halfU := show (0:ℝ) < 1/2 by norm_num

theorem nInv (x : U) : negU (negU x) = x := Subtype.ext (by change 1-(1-x.val)=x.val; ring)

theorem nTop : negU ⊤ = ⊥ := Subtype.ext (by change (1:ℝ)-1=0; norm_num)

theorem nBot : negU ⊥ = ⊤ := Subtype.ext (by change (1:ℝ)-0=1; norm_num)

theorem nHalf : negU halfU = halfU := Subtype.ext (by norm_num [halfU,negU])

theorem nle {x y : U} : negU x ≤ y ↔ negU y ≤ x := by
  change 1-x.val ≤ y.val ↔ 1-y.val ≤ x.val
  constructor <;> intro h <;> linarith

theorem nlt {x y : U} : negU x < y ↔ negU y < x := by
  change 1-x.val < y.val ↔ 1-y.val < x.val
  constructor <;> intro h <;> linarith

theorem len {x y : U} : x ≤ negU y ↔ y ≤ negU x := by
  rw [← not_lt, nlt, not_lt]

theorem ltn {x y : U} : x < negU y ↔ y < negU x := by
  rw [← not_le, nle, not_le]

theorem nrev {x y : U} : negU x ≤ negU y ↔ y ≤ x := by rw [nle, nInv]
theorem nrev_lt {x y : U} : negU x < negU y ↔ y < x := by rw [nlt, nInv]
theorem npos {x : U} : ⊥ < negU x ↔ x < ⊤ := by rw [ltn, nBot]
theorem nsmall {x : U} : negU x < ⊤ ↔ ⊥ < x := by rw [nlt,nTop]

noncomputable def leftV {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y]
    (f : X → Y) (x : X) : Y := ⨅ t, ⨅ (_ : t < x), f t

noncomputable def rightV {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y]
    (f : X → Y) (x : X) : Y := ⨆ t, ⨆ (_ : x < t), f t

def ClosedDown {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y] (f : X → Y) : Prop :=
  ∀ x, f x = leftV f x

theorem leftAnti {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y] (f : X → Y) :
    Antitone (leftV f) :=
  fun _ _ h => le_iInf fun a => le_iInf fun p => iInf₂_le_of_le a (p.trans_le h) le_rfl

theorem rightAnti {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y] (f : X → Y) :
    Antitone (rightV f) :=
  fun _ _ h => iSup_le fun a => iSup_le fun p => le_iSup₂_of_le a (h.trans_lt p) le_rfl

theorem ClosedDown.anti {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y]
    {f : X → Y} (h : ClosedDown f) : Antitone f := fun x y p =>
  (h y).le.trans ((leftAnti _ p).trans_eq (h x).symm)

theorem ClosedDown.first {X Y : Type} [LinearOrder X] [OrderBot X] [CompleteLinearOrder Y]
    {f : X → Y} (h : ClosedDown f) : f ⊥ = ⊤ := by
  rw [h ⊥]; simp [leftV]

theorem leftClosed {X Y : Type} [LinearOrder X] [DenselyOrdered X] [CompleteLinearOrder Y]
    (f : X → Y) : ClosedDown (leftV f) := by
  intro x
  refine le_antisymm (le_iInf fun _ => le_iInf fun p => leftAnti f p.le) ?_
  refine le_iInf fun a => le_iInf fun p => ?_
  obtain ⟨b,ab,bx⟩ := exists_between p
  exact iInf₂_le_of_le b bx (iInf₂_le_of_le a ab le_rfl)

noncomputable def invCut {X Y : Type} [CompleteLinearOrder X] [CompleteLinearOrder Y]
    (f : X → Y) (a : Y) := sSup {r | a ≤ f r}

theorem invGC {X Y : Type} [CompleteLinearOrder X] [CompleteLinearOrder Y]
    {f : X → Y} (h : ClosedDown f) (a : Y) (r : X) : r ≤ invCut f a ↔ a ≤ f r := by
  refine ⟨fun q => ?_, fun p => le_sSup (s:={t | a ≤ f t}) p⟩
  rw [h r]
  refine le_iInf fun t => le_iInf fun p => ?_
  obtain ⟨s,hs,st⟩ := lt_sSup_iff.mp (p.trans_le q)
  exact le_trans hs (h.anti st.le)

theorem invClosed {X Y : Type} [CompleteLinearOrder X] [CompleteLinearOrder Y] [DenselyOrdered Y]
    {f : X → Y} (h : ClosedDown f) : ClosedDown (invCut f) := by
  intro a
  refine eq_of_forall_le_iff fun r => ?_
  simp only [invGC h, leftV, le_iInf_iff]
  refine ⟨fun p _ q => q.le.trans p, fun p => ?_⟩
  by_contra! q
  obtain ⟨u,l,k⟩ := exists_between q
  exact l.not_ge (p u k)

theorem invInv {X Y : Type} [CompleteLinearOrder X] [CompleteLinearOrder Y] [DenselyOrdered Y]
    {f : X → Y} (h : ClosedDown f) : invCut (invCut f) = f := by
  funext x
  exact eq_of_forall_le_iff fun a => (invGC (invClosed h) x a).trans (invGC h a x)

noncomputable def secEnd {X : Type} [CompleteLinearOrder X] (E : U → X) (a : U) :=
  rightV E (negU a)

theorem secMono {X : Type} [CompleteLinearOrder X] (E : U → X) : Monotone (secEnd E) :=
  fun _ _ h => rightAnti E (nrev.mpr h)

theorem secZero {X : Type} [CompleteLinearOrder X] (E : U → X) : secEnd E ⊥ = ⊥ := by
  simp [secEnd, nBot, rightV]

theorem secLeft {X : Type} [CompleteLinearOrder X] (E : U → X) (a : U) :
    secEnd E a = ⨆ b, ⨆ (_ : b < a), secEnd E b := by
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun h => secMono E h.le)
  refine iSup_le fun t => iSup_le fun p => ?_
  obtain ⟨b,h,k⟩ := exists_between (nlt.mp p)
  exact le_iSup₂_of_le b k (le_iSup₂_of_le t (nlt.mpr h) le_rfl)

theorem backSec {X : Type} [CompleteLinearOrder X] {E : U → X} (h : ClosedDown E) (a : U) :
    E a = ⨅ t, ⨅ (_ : negU a < t), secEnd E t := by
  refine le_antisymm (le_iInf fun _ => le_iInf fun p => le_iSup₂_of_le a (nlt.mp p) le_rfl) ?_
  rw [h a]
  refine le_iInf fun t => le_iInf fun p => ?_
  exact iInf₂_le_of_le (negU t) (nrev_lt.mpr p) (iSup_le fun _ => iSup_le fun l =>
    h.anti (show t < _ by rwa [nInv] at l).le)

theorem secGC {X : Type} [CompleteLinearOrder X] {f : X → U} (h : ClosedDown f)
    (a : U) (r : X) :
    secEnd (invCut f) a ≤ r ↔ a ≤ negU (rightV f r) := by
  rw [len]
  constructor
  · intro p
    refine iSup_le fun t => iSup_le fun rt => ?_
    by_contra! q
    exact rt.not_ge (((invGC h _ _).mpr le_rfl).trans
      ((le_iSup₂_of_le (f t) q le_rfl).trans p))
  · intro p
    refine iSup_le fun b => iSup_le fun q => ?_
    by_contra! l
    obtain ⟨x,hx,xr⟩ := lt_sSup_iff.mp l
    exact q.not_ge ((show b ≤ f x from hx).trans ((le_iSup₂_of_le x xr le_rfl).trans p))

theorem invOrd {X Y : Type} [CompleteLinearOrder X] [CompleteLinearOrder Y]
    {f g : X → Y} (p : f ≤ g) : invCut f ≤ invCut g :=
  fun _ => sSup_le_sSup fun x h => (show _ ≤ f x from h).trans (p x)

theorem secOrd {X : Type} [CompleteLinearOrder X] {E H : U → X} (p : E ≤ H) :
    secEnd E ≤ secEnd H := fun _ => iSup₂_mono fun t _ => p t

theorem secOrd_iff {X : Type} [CompleteLinearOrder X] {E H : U → X}
    (e : ClosedDown E) (h : ClosedDown H) : secEnd E ≤ secEnd H ↔ E ≤ H := by
  refine ⟨fun p a => ?_, fun p => secOrd p⟩
  rw [backSec e a, backSec h a]
  exact iInf₂_mono fun t _ => p t

def FReal := {f : EReal → U // ClosedDown f ∧ f ⊤ = ⊥ ∧ rightV f ⊥ = ⊤}

instance : CoeFun FReal (fun _ => EReal → U) := ⟨fun x => x.val⟩
instance : PartialOrder FReal := PartialOrder.lift (fun x : FReal => x.val) Subtype.val_injective

theorem FReal.left (x : FReal) : ClosedDown x := x.property.1

noncomputable def eps (x : FReal) : U → EReal := invCut x
noncomputable def sig (x : FReal) : U → EReal := secEnd (eps x)

def InUnit (x : FReal) : Prop := (∀ r ≤ 0, x r = ⊤) ∧ (∀ r > 1, x r = ⊥)

theorem epsGC (x : FReal) (a : U) (r : EReal) : r ≤ eps x a ↔ a ≤ leftV x r := by
  rw [← x.left r]
  exact invGC x.left a r

theorem sigGC (x : FReal) (a : U) (r : EReal) : sig x a ≤ r ↔ a ≤ negU (rightV x r) :=
  secGC x.left a r

theorem epsClosed (x : FReal) : ClosedDown (eps x) := invClosed x.left

theorem eps_ord {x y : FReal} : x ≤ y ↔ ∀ a, ⊥ < a → eps x a ≤ eps y a := by
  refine ⟨fun h a _ => invOrd (f:=x.val) (g:=y.val) h a, fun h => ?_⟩
  have p : eps x ≤ eps y := by
    intro a
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q | q
    · rw [← q, (epsClosed x).first]; exact (epsClosed y).first.ge
    · exact h _ q
  have k := invOrd p
  unfold eps at k
  rw [invInv x.left, invInv y.left] at k
  exact k

theorem sig_ord {x y : FReal} : x ≤ y ↔ ∀ a, ⊥ < a → sig x a ≤ sig y a := by
  have k : x ≤ y ↔ eps x ≤ eps y := by
    refine ⟨fun h => invOrd (f:=x.val) (g:=y.val) h, fun h => eps_ord.mpr fun a _ => h a⟩
  rw [k, ← secOrd_iff (epsClosed x) (epsClosed y)]
  refine ⟨fun h a _ => h a, fun h a => ?_⟩
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q | q
  · rw [← q, secZero, secZero]
  · exact h _ q

theorem unit_eps {x : FReal} (h : InUnit x) {a : U} (p : ⊥ < a) :
    0 ≤ eps x a ∧ eps x a ≤ 1 := by
  constructor
  · exact (invGC x.left _ _).mpr (by rw [h.1 _ le_rfl]; exact le_top)
  · refine sSup_le fun r l => ?_
    by_contra! q
    exact p.not_ge ((show a ≤ x r from l).trans_eq (h.2 _ q))

theorem unit_sig {x : FReal} (h : InUnit x) {a : U} (p : ⊥ < a) :
    0 ≤ sig x a ∧ sig x a ≤ 1 := by
  exact ⟨le_iSup₂_of_le ⊤ (nsmall.mpr p) (unit_eps h bot_lt_top).1,
    iSup_le fun _ => iSup_le fun q => (unit_eps h (bot_lt_of_lt q)).2⟩

theorem inv_pos_repr {X : Type} [CompleteLinearOrder X] {f : X → U} (h : ClosedDown f)
    (r : X) : f r = sSup ({a | ⊥ < a ∧ r ≤ invCut f a} ∪ {⊥}) := by
  apply le_antisymm
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ f r) with e | p
    · exact le_sSup (Or.inr (mem_singleton_iff.mpr e.symm))
    exact le_sSup (Or.inl ⟨p, (invGC h _ _).mpr le_rfl⟩)
  · apply sSup_le
    rintro a (⟨_,ha⟩ | l)
    · exact (invGC h _ _).mp ha
    · exact (mem_singleton_iff.mp l).le.trans bot_le

theorem posLeft {Y : Type} [CompleteLinearOrder Y] {E : U → Y}
    (h : ClosedDown E) (a : U) :
    E a = ⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), E b := by
  refine le_antisymm (le_iInf fun _ => le_iInf fun _ => le_iInf fun p => h.anti p.le) ?_
  rw [h a]
  refine le_iInf fun b => le_iInf fun p => ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ b) with q | q
  · rw [← q, h.first]; exact le_top
  exact iInf₂_le_of_le b q (iInf_le_of_le p le_rfl)

theorem secPosLeft {Y : Type} [CompleteLinearOrder Y] (E : U → Y) (a : U) :
    secEnd E a = ⨆ b, ⨆ (_ : ⊥ < b), ⨆ (_ : b < a), secEnd E b := by
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun _ => iSup_le fun p => secMono E p.le)
  rw [secLeft E a]
  refine iSup_le fun b => iSup_le fun p => ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ b) with q | q
  · rw [← q, secZero]; exact bot_le
  exact le_iSup₂_of_le b q (le_iSup_of_le p le_rfl)

def claim_1 : Prop :=
    (∀ (x : FReal) (a : U), ⊥ < a →
      eps x a = (⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), eps x b) ∧
      sig x a = (⨆ b, ⨆ (_ : ⊥ < b), ⨆ (_ : b < a), sig x b) ∧
      sig x a = (⨆ b, ⨆ (_ : negU a < b), eps x b) ∧
      eps x a = (⨅ b, ⨅ (_ : negU a < b), sig x b) ∧
      Antitone (eps x) ∧ Monotone (sig x) ∧
      (InUnit x → eps x a ∈ Icc 0 1 ∧ sig x a ∈ Icc 0 1) ∧
      ∀ r : EReal, (r ≤ eps x a ↔ a ≤ leftV x r) ∧ (sig x a ≤ r ↔ a ≤ negU (rightV x r))) ∧
    (∀ (x : FReal) (r : ℝ), x r = sSup ({a | ⊥ < a ∧ (r : EReal) ≤ eps x a} ∪ {⊥})) ∧
    ∀ x y : FReal, ((∀ a, ⊥ < a → eps x a = eps y a) → x = y) ∧
      ((∀ a, ⊥ < a → sig x a = sig y a) → x = y) ∧
      (x ≤ y ↔ ∀ a, ⊥ < a → eps x a ≤ eps y a) ∧ (x ≤ y ↔ ∀ a, ⊥ < a → sig x a ≤ sig y a)

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun x a p => ⟨posLeft (epsClosed x) a, secPosLeft (eps x) a, rfl,
    backSec (epsClosed x) a, (epsClosed x).anti, secMono (eps x),
    fun h => ⟨unit_eps h p,unit_sig h p⟩, fun r => ⟨epsGC x a r,sigGC x a r⟩⟩,
    fun x r => inv_pos_repr x.left r, fun x y => ⟨?_,?_,eps_ord,sig_ord⟩⟩
  · exact fun p => le_antisymm (eps_ord.mpr fun a h => (p a h).le)
      (eps_ord.mpr fun a h => (p a h).ge)
  · exact fun p => le_antisymm (sig_ord.mpr fun a h => (p a h).le)
      (sig_ord.mpr fun a h => (p a h).ge)

theorem epsFin (x : FReal) {a : U} (p : ⊥ < a) : eps x a ≠ ⊤ := by
  intro e
  have h := (invGC x.left a ⊤).mp e.ge
  rw [x.property.2.1] at h
  exact p.not_ge h

theorem epsLow (x : FReal) {a : U} (p : a < ⊤) : eps x a ≠ ⊥ := by
  have h : a < rightV x ⊥ := p.trans_eq x.property.2.2.symm
  obtain ⟨r,k⟩ := lt_iSup_iff.mp h
  obtain ⟨l,w⟩ := lt_iSup_iff.mp k
  exact (l.trans_le ((invGC x.left a r).mpr w.le)).ne'

theorem sigLow (x : FReal) {a : U} (p : ⊥ < a) : sig x a ≠ ⊥ := by
  obtain ⟨b,h,k⟩ := exists_between (nsmall.mpr p)
  exact ((bot_lt_iff_ne_bot.mpr (epsLow x k)).trans_le
    (le_iSup₂_of_le b h le_rfl : eps x b ≤ sig x a)).ne'

theorem sigFin (x : FReal) {a : U} (p : a < ⊤) : sig x a ≠ ⊤ := by
  have l : sig x a ≤ eps x (negU a) :=
    iSup_le fun _ => iSup_le fun h => (epsClosed x).anti h.le
  exact (l.trans_lt (lt_top_iff_ne_top.mpr (epsFin x (npos.mpr p)))).ne

structure Valid (E : U → EReal) : Prop where
  closed : ClosedDown E
  finite : ∀ ⦃a⦄, ⊥ < a → E a ≠ ⊤
  lower : ∀ ⦃a⦄, a < ⊤ → E a ≠ ⊥

theorem epsValid (x : FReal) : Valid (eps x) := ⟨epsClosed x, fun _ p => epsFin x p, fun _ p => epsLow x p⟩

noncomputable def realizeR (E : U → EReal) (h : Valid E) : FReal :=
  ⟨invCut E, invClosed h.closed, by
    apply bot_unique
    by_contra! p
    have k := (invGC h.closed ⊤ (invCut E ⊤)).mp le_rfl
    exact h.finite p (top_unique k), by
    apply top_unique
    by_contra! p
    obtain ⟨a,ha,at'⟩ := exists_between p
    exact ha.not_ge (le_iSup₂_of_le (E a) (bot_lt_iff_ne_bot.mpr (h.lower at'))
      ((invGC h.closed (E a) a).mpr le_rfl))⟩

theorem realize_eps {E : U → EReal} (h : Valid E) : eps (realizeR E h) = E :=
  invInv h.closed

theorem epsExt {x y : FReal} (h : ∀ a, ⊥ < a → eps x a = eps y a) : x = y :=
  (prove_claim_1.2.2 x y).1 h

theorem cutL {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (h : ClosedDown f) (a : U) : Tendsto f (𝓝[<] a) (𝓝 (f a)) := by
  refine tendsto_order.mpr ⟨fun t p => ?_, fun t p => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact p.trans_le (h.anti (mem_Iio.mp hb).le)
  · rw [h a] at p
    obtain ⟨b,k⟩ := iInf_lt_iff.mp p
    obtain ⟨ba,k⟩ := iInf_lt_iff.mp k
    filter_upwards [Ioo_mem_nhdsLT ba] with z hz
    exact (h.anti hz.1.le).trans_lt k

theorem cutR {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (h : Antitone f) (a : U) : Tendsto f (𝓝[>] a) (𝓝 (rightV f a)) := by
  refine tendsto_order.mpr ⟨fun t p => ?_, fun t p => ?_⟩
  · obtain ⟨b,k⟩ := lt_iSup_iff.mp p
    obtain ⟨ab,k⟩ := lt_iSup_iff.mp k
    filter_upwards [Ioo_mem_nhdsGT ab] with z hz
    exact (k.trans_le (h hz.2.le))
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact lt_of_le_of_lt (le_iSup₂_of_le b (mem_Ioi.mp hb) le_rfl) p

theorem rightToSec {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (h : ClosedDown f) (a : U) :
    Tendsto f (𝓝[>] negU a) (𝓝 (secEnd f a)) := cutR h.anti _

theorem secToLeft {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    (f : U → Y) (a : U) : Tendsto (secEnd f) (𝓝[<] a) (𝓝 (secEnd f a)) := by
  refine tendsto_order.mpr ⟨fun t p => ?_, fun t p => ?_⟩
  · rw [secLeft f a] at p
    obtain ⟨b,k⟩ := lt_iSup_iff.mp p
    obtain ⟨ab,k⟩ := lt_iSup_iff.mp k
    filter_upwards [Ioo_mem_nhdsLT ab] with z hz
    exact k.trans_le (secMono f hz.1.le)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (secMono f (mem_Iio.mp hb).le).trans_lt p

theorem secToRight {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (h : ClosedDown f) (a : U) :
    Tendsto (secEnd f) (𝓝[>] negU a) (𝓝 (f a)) := by
  refine tendsto_order.mpr ⟨fun t p => ?_, fun t p => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact p.trans_le (le_iSup₂_of_le a (nlt.mp (mem_Ioi.mp hb)) le_rfl)
  · rw [backSec h a] at p
    obtain ⟨b,k⟩ := iInf_lt_iff.mp p
    obtain ⟨ab,k⟩ := iInf_lt_iff.mp k
    filter_upwards [Ioo_mem_nhdsGT ab] with z hz
    exact (secMono f hz.2.le).trans_lt k

theorem closedOfLimits {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (m : Antitone f) (z : f ⊥ = ⊤)
    (h : ∀ a, ⊥ < a → Tendsto f (𝓝[<] a) (𝓝 (f a))) : ClosedDown f := by
  intro a
  refine le_antisymm (le_iInf fun _ => le_iInf fun p => m p.le) ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
  · rw [← e,z]; exact le_top
  have := nhdsLT_neBot_of_exists_lt ⟨_,p⟩
  apply ge_of_tendsto (h a p)
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact iInf₂_le_of_le b (mem_Iio.mp hb) le_rfl

noncomputable def pad {Y : Type} [Top Y] (f : U → Y) (a : U) :=
  if a = ⊥ then ⊤ else f a

theorem pad_pos {Y : Type} [Top Y] (f : U → Y) {a : U} (p : ⊥ < a) :
    pad f a = f a := ite_eq_right p.ne'

theorem pad_closed {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (m : ∀ a b, ⊥ < a → a ≤ b → f b ≤ f a)
    (h : ∀ a, ⊥ < a → Tendsto f (𝓝[<] a) (𝓝 (f a))) : ClosedDown (pad f) := by
  refine closedOfLimits ?_ (by simp [pad]) ?_
  · intro x y xy
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with e|p
    · simp [pad,← e]
    rw [pad_pos _ p, pad_pos _ (p.trans_le xy)]
    exact m _ _ p xy
  · intro a p
    rw [pad_pos _ p]
    apply (h a p).congr'
    filter_upwards [Ioo_mem_nhdsLT p] with b hb
    exact (pad_pos _ hb.1).symm

theorem sec_limit {x : FReal} {k : EReal} {a : U} (p : ⊥ < a)
    (h : Tendsto (eps x) (𝓝[>] negU a) (𝓝 k)) : sig x a = k := by
  have := nhdsGT_neBot_of_exists_gt ⟨_,nsmall.mpr p⟩
  exact tendsto_nhds_unique (rightToSec (epsClosed x) a) h

theorem ofE_limit {f : U → EReal} {x : FReal} {a : U}
    (e : ∀ b, ⊥ < b → eps x b = f b) {k : EReal}
    (h : Tendsto f (𝓝[>] negU a) (𝓝 k)) (p : ⊥ < a) : sig x a = k := by
  apply sec_limit p
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (e b (bot_lt_of_lt (mem_Ioi.mp hb))).symm

noncomputable def constE (r : ℝ) : FReal :=
  realizeR (pad fun _ => (r : EReal)) (by
    refine ⟨pad_closed (fun _ _ _ _ => le_rfl) (fun _ _ => tendsto_const_nhds), ?_, ?_⟩
    · intro a ha
      rw [pad_pos _ ha]
      exact (EReal.coe_lt_top r).ne
    · intro a _
      unfold pad
      split <;> simp)

theorem epsConst (r : ℝ) (a : U) (p : ⊥ < a) : eps (constE r) a = (r : EReal) := by
  rw [constE, realize_eps, pad_pos _ p]

theorem sigConst (r : ℝ) (a : U) (p : ⊥ < a) : sig (constE r) a = (r : EReal) :=
  ofE_limit (f:=fun _ => (r : EReal)) (epsConst r) tendsto_const_nhds p

theorem add_lim {ι : Type} {l : Filter ι} {f g : ι → EReal} {a b : EReal}
    (h : Tendsto f l (𝓝 a)) (k : Tendsto g l (𝓝 b)) (p : a ≠ ⊤ ∨ b ≠ ⊥)
    (q : a ≠ ⊥ ∨ b ≠ ⊤) : Tendsto (fun i => f i + g i) l (𝓝 (a+b)) :=
  (EReal.continuousAt_add (p := (a,b)) p q).tendsto.comp (h.prodMk_nhds k)

noncomputable def differenceCut (y x : FReal) : FReal :=
  realizeR (pad fun a => eps y a - sig x a) (by
    refine ⟨pad_closed ?_ ?_, ?_, ?_⟩
    · intro a b _ ab
      exact EReal.sub_le_sub ((epsClosed y).anti ab) (secMono _ ab)
    · intro a p
      exact add_lim (cutL (epsClosed y) a) (secToLeft (eps x) a).neg
        (Or.inl (epsFin y p)) (Or.inr (mt EReal.neg_eq_top_iff.mp (sigLow x p)))
    · intro a p
      rw [pad_pos _ p]
      exact EReal.add_ne_top (epsFin y p) (mt EReal.neg_eq_top_iff.mp (sigLow x p))
    · intro a h
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
      · simp [← e,pad]
      rw [pad_pos _ p]
      exact mt EReal.add_eq_bot_iff.mp (not_or.mpr ⟨epsLow y h,mt EReal.neg_eq_bot_iff.mp (sigFin x h)⟩))

theorem diff_cut_eps (y x : FReal) (a : U) (p : ⊥ < a) :
    eps (differenceCut y x) a = eps y a - sig x a := by
  rw [differenceCut,realize_eps,pad_pos _ p]

noncomputable def diffRep (y x : FReal) (r : EReal) :=
  ⨆ u : EReal, ⨆ v : EReal, ⨆ (_ : r ≤ u - v), min (y u) (negU (rightV x v))

theorem diff_as_cut (y x : FReal) : diffRep y x = (differenceCut y x).val := by
  funext r
  let z := differenceCut y x
  refine le_antisymm (iSup_le fun u => iSup_le fun v => iSup_le fun h => ?_) ?_
  · let a := min (y u) (negU (rightV x v))
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
    · exact e.ge.trans bot_le
    apply (invGC z.left a r).mp
    change r ≤ eps (differenceCut y x) a
    rw [diff_cut_eps _ _ _ p]
    exact h.trans (EReal.sub_le_sub ((invGC y.left _ _).mpr (min_le_left _ _))
      ((sigGC x _ _).mpr (min_le_right _ _)))
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ z r) with e|p
    · exact e.ge.trans bot_le
    have h : r ≤ eps (differenceCut y x) (z r) := (invGC z.left _ _).mpr le_rfl
    rw [diff_cut_eps _ _ _ p] at h
    exact le_iSup₂_of_le (eps y (z r)) (sig x (z r)) (le_iSup_of_le h
      (le_min ((invGC y.left _ _).mp le_rfl) ((sigGC x _ _).mp le_rfl)))

noncomputable def minusR (y x : FReal) : FReal :=
  ⟨diffRep y x,by rw [diff_as_cut];exact (differenceCut y x).property⟩

theorem minus_eps (y x : FReal) (a : U) (p : ⊥ < a) :
    eps (minusR y x) a = eps y a - sig x a := by
  rw [show minusR y x = differenceCut y x from Subtype.ext (diff_as_cut y x),diff_cut_eps _ _ _ p]

theorem minus_sig (y x : FReal) (a : U) (p : ⊥ < a) :
    sig (minusR y x) a = sig y a - eps x a := by
  refine ofE_limit (f:=fun b => eps y b - sig x b) (minus_eps y x) ?_ p
  exact add_lim (rightToSec (epsClosed y) a) (secToRight (epsClosed x) a).neg
    (Or.inr (mt EReal.neg_eq_bot_iff.mp (epsFin x p))) (Or.inl (sigLow y p))

noncomputable def plusR (x y : FReal) := minusR x (minusR (constE 0) y)

theorem plus_eps (x y : FReal) (a : U) (p : ⊥ < a) :
    eps (plusR x y) a = eps x a + eps y a := by
  rw [plusR,minus_eps _ _ _ p,minus_sig _ _ _ p,sigConst _ _ p]
  change eps x a + -((0:ℝ) + -(eps y a)) = _
  simp

theorem plus_sig (x y : FReal) (a : U) (p : ⊥ < a) :
    sig (plusR x y) a = sig x a + sig y a := by
  rw [plusR,minus_sig _ _ _ p,minus_eps _ _ _ p,epsConst _ _ p]
  change sig x a + -((0:ℝ) + -(sig y a)) = _
  simp

def NonnegR (x : FReal) : Prop := ∀ a, ⊥ < a → 0 ≤ eps x a

theorem unit_nonneg {x : FReal} (p : InUnit x) : NonnegR x := fun _ h => (unit_eps p h).1

theorem unit_iff (x : FReal) :
    InUnit x ↔ ∀ a, ⊥ < a → eps x a ∈ Icc 0 1 := by
  refine ⟨fun p _ h => unit_eps p h, fun h => ⟨?_,?_⟩⟩
  · intro r p
    exact top_unique ((invGC x.left ⊤ r).mp (p.trans (h ⊤ bot_lt_top).1))
  · intro r p
    apply bot_unique
    by_contra! k
    exact p.not_ge (((invGC x.left _ _).mpr le_rfl).trans (h _ k).2)

theorem const_unit {r : ℝ} (hr : r ∈ unitInterval) : InUnit (constE r) := by
  apply (unit_iff _).mpr
  intro a p
  rw [epsConst _ _ p]
  exact ⟨by rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr hr.1,
    by rw [← EReal.coe_one]; exact EReal.coe_le_coe_iff.mpr hr.2⟩

theorem finite_mul_lim {ι : Type} {l : Filter ι} {f g : ι → EReal} {a b : EReal}
    (h : Tendsto f l (𝓝 a)) (k : Tendsto g l (𝓝 b)) (p : a ≠ ⊥) (q : a ≠ ⊤)
    (r : b ≠ ⊥) (s : b ≠ ⊤) : Tendsto (fun i => f i * g i) l (𝓝 (a*b)) :=
  (EReal.continuousAt_mul (p := (a,b)) (Or.inr r) (Or.inr s) (Or.inl p) (Or.inl q)).tendsto.comp
    (h.prodMk_nhds k)

noncomputable def productCut (x y : FReal) (p : NonnegR x) (q : NonnegR y) : FReal :=
  realizeR (pad fun a => eps x a * eps y a) (by
    refine ⟨pad_closed ?_ ?_, ?_, ?_⟩
    · intro a b h k
      exact mul_le_mul ((epsClosed x).anti k) ((epsClosed y).anti k) (q _ (h.trans_le k)) (p _ h)
    · intro a h
      exact finite_mul_lim (cutL (epsClosed x) a) (cutL (epsClosed y) a)
        (EReal.bot_lt_zero.trans_le (p _ h)).ne' (epsFin x h)
        (EReal.bot_lt_zero.trans_le (q _ h)).ne' (epsFin y h)
    · intro a h
      rw [pad_pos _ h]
      exact (EReal.mul_ne_top _ _).mpr ⟨Or.inr (q _ h),Or.inl (p _ h),
        Or.inl (epsFin x h),Or.inr (epsFin y h)⟩
    · intro a _
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|h
      · simp [← e,pad]
      rw [pad_pos _ h]
      exact (EReal.bot_lt_zero.trans_le (EReal.mul_nonneg (p _ h) (q _ h))).ne')

theorem mul_cut_eps {x y : FReal} (p : NonnegR x) (q : NonnegR y) (a : U) (h : ⊥ < a) :
    eps (productCut x y p q) a = eps x a * eps y a := by
  rw [productCut,realize_eps,pad_pos _ h]

noncomputable def mulRep (x y : FReal) (r : EReal) :=
  ⨆ u : EReal, ⨆ v : EReal, ⨆ (_ : 0 ≤ u ∧ 0 ≤ v ∧ r ≤ u * v), min (x u) (y v)

theorem mul_as_cut {x y : FReal} (p : NonnegR x) (q : NonnegR y) :
    mulRep x y = (productCut x y p q).val := by
  funext r
  let z := productCut x y p q
  refine le_antisymm (iSup_le fun u => iSup_le fun v => iSup_le fun h => ?_) ?_
  · let a := min (x u) (y v)
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|k
    · exact e.ge.trans bot_le
    apply (invGC z.left a r).mp
    change r ≤ eps (productCut x y p q) a
    rw [mul_cut_eps _ _ _ k]
    exact h.2.2.trans (mul_le_mul ((invGC x.left _ _).mpr (min_le_left _ _))
      ((invGC y.left _ _).mpr (min_le_right _ _)) h.2.1 (p a k))
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ z r) with e|k
    · exact e.ge.trans bot_le
    have h : r ≤ eps (productCut x y p q) (z r) := (invGC z.left _ _).mpr le_rfl
    rw [mul_cut_eps _ _ _ k] at h
    exact le_iSup₂_of_le (eps x (z r)) (eps y (z r)) (le_iSup_of_le ⟨p _ k,q _ k,h⟩
      (le_min ((invGC x.left _ _).mp le_rfl) ((invGC y.left _ _).mp le_rfl)))

noncomputable def timesR (x y : FReal) (p : NonnegR x) (q : NonnegR y) : FReal :=
  ⟨mulRep x y,by rw [mul_as_cut p q];exact (productCut x y p q).property⟩

theorem times_eps {x y : FReal} (p : NonnegR x) (q : NonnegR y) (a : U) (h : ⊥ < a) :
    eps (timesR x y p q) a = eps x a * eps y a := by
  rw [show timesR x y p q = productCut x y p q from Subtype.ext (mul_as_cut p q),
    mul_cut_eps _ _ _ h]

theorem times_nonneg {x y : FReal} (p : NonnegR x) (q : NonnegR y) :
    NonnegR (timesR x y p q) := by
  intro a h
  rw [times_eps _ _ _ h]; exact EReal.mul_nonneg (p _ h) (q _ h)

theorem times_unit {x y : FReal} (p : InUnit x) (q : InUnit y) :
    InUnit (timesR x y (unit_nonneg p) (unit_nonneg q)) := by
  apply (unit_iff _).mpr
  intro a h
  rw [times_eps _ _ _ h]
  exact ⟨EReal.mul_nonneg (unit_nonneg p _ h) (unit_nonneg q _ h),
    (mul_le_mul (unit_eps p h).2 (unit_eps q h).2 (unit_nonneg q _ h)
      (show (0:EReal) ≤ 1 from zero_le_one)).trans_eq (mul_one _)⟩

theorem sig_nonneg {x : FReal} (p : NonnegR x) {a : U} (h : ⊥ < a) : 0 ≤ sig x a :=
  le_iSup₂_of_le ⊤ (nsmall.mpr h) (p _ bot_lt_top)

theorem times_sig {x y : FReal} (p : NonnegR x) (q : NonnegR y) (a : U) (h : ⊥ < a) :
    sig (timesR x y p q) a = sig x a * sig y a := by
  have sp := sig_nonneg p h
  have sq := sig_nonneg q h
  have ep (b : U) (l : negU a < b) : eps x b ≤ sig x a := le_iSup₂_of_le b l le_rfl
  have eq (b : U) (l : negU a < b) : eps y b ≤ sig y a := le_iSup₂_of_le b l le_rfl
  rcases eq_or_lt_of_le sp with k|k
  · rw [← k,zero_mul]
    refine le_antisymm (iSup_le fun b => iSup_le fun l => ?_)
      (sig_nonneg (times_nonneg p q) h)
    have hb := bot_lt_of_lt l
    rw [times_eps _ _ _ hb, le_antisymm ((ep b l).trans_eq k.symm) (p _ hb), zero_mul]
  rcases eq_or_lt_of_le sq with m|m
  · rw [← m,mul_zero]
    refine le_antisymm (iSup_le fun b => iSup_le fun l => ?_)
      (sig_nonneg (times_nonneg p q) h)
    have hb := bot_lt_of_lt l
    rw [times_eps _ _ _ hb, le_antisymm ((eq b l).trans_eq m.symm) (q _ hb), mul_zero]
  refine ofE_limit (f:=fun b => eps x b * eps y b) (times_eps p q) ?_ h
  exact (EReal.continuousAt_mul (p:=(sig x a,sig y a)) (Or.inl k.ne') (Or.inl k.ne')
    (Or.inr m.ne') (Or.inr m.ne')).tendsto.comp
      ((rightToSec (epsClosed x) a).prodMk_nhds (rightToSec (epsClosed y) a))

theorem unit0 : InUnit (constE 0) := const_unit (r := 0) ⟨le_rfl,zero_le_one⟩
theorem unit1 : InUnit (constE 1) := const_unit (r := 1) ⟨zero_le_one,le_rfl⟩

theorem nn0 : NonnegR (constE 0) := unit_nonneg unit0
theorem nn1 : NonnegR (constE 1) := unit_nonneg unit1

def claim_2 : Prop :=
    (∀ (x y : FReal) (a : U), ⊥ < a →
      eps (minusR y x) a = eps y a - sig x a ∧ sig (minusR y x) a = sig y a - eps x a ∧
      eps (plusR x y) a = eps x a + eps y a ∧ sig (plusR x y) a = sig x a + sig y a) ∧
    (∃ x y, InUnit x ∧ InUnit y ∧ ¬ InUnit (plusR x y)) ∧
    (∀ (x y : FReal) (p : NonnegR x) (q : NonnegR y) (a : U), ⊥ < a →
      eps (timesR x y p q) a = eps x a * eps y a ∧ sig (timesR x y p q) a = sig x a * sig y a) ∧
    (∀ (x : FReal) (p : NonnegR x),
      timesR x (constE 0) p nn0 = constE 0 ∧ timesR (constE 0) x nn0 p = constE 0 ∧
      timesR x (constE 1) p nn1 = x ∧ timesR (constE 1) x nn1 p = x) ∧
    (∀ (x y : FReal) (p : InUnit x) (q : InUnit y),
      InUnit (timesR x y (unit_nonneg p) (unit_nonneg q))) ∧
    ∀ (x y z : FReal) (p : NonnegR x) (q : NonnegR y) (r : NonnegR z),
      timesR x y p q = timesR y x q p ∧
      timesR (timesR x y p q) z (times_nonneg p q) r =
        timesR x (timesR y z q r) p (times_nonneg q r)

theorem prove_claim_2 : claim_2 := by
  refine ⟨fun x y a h => ⟨minus_eps y x a h,minus_sig y x a h,plus_eps x y a h,plus_sig x y a h⟩,
    ⟨constE 1,constE 1,unit1,unit1,?_⟩, fun _ _ p q a h => ⟨times_eps p q a h,times_sig p q a h⟩,
    ?_,fun _ _ p q => times_unit p q,?_⟩
  · intro h
    have k := (unit_eps h (a:=⊤) bot_lt_top).2
    rw [plus_eps _ _ _ bot_lt_top,epsConst _ _ bot_lt_top,← EReal.coe_add,← EReal.coe_one,
      EReal.coe_le_coe_iff] at k
    norm_num at k
  · intro x p
    refine ⟨epsExt ?_,epsExt ?_,epsExt ?_,epsExt ?_⟩ <;>
      intro a h <;> rw [times_eps _ _ _ h,epsConst _ _ h] <;> simp
  · intro x y z p q r
    refine ⟨epsExt ?_,epsExt ?_⟩
    · intro a h
      rw [times_eps _ _ _ h,times_eps _ _ _ h,mul_comm]
    · intro a h
      simp only [times_eps _ _ _ h,mul_assoc]

structure H where
  E : U → U
  closed : ClosedDown E

noncomputable def H.S (x : H) := secEnd x.E

theorem H.anti (x : H) : Antitone x.E := x.closed.anti
theorem H.mono (x : H) : Monotone x.S := secMono x.E
theorem H.zeroE (x : H) : x.E ⊥ = ⊤ := x.closed.first
theorem H.zeroS (x : H) : x.S ⊥ = ⊥ := secZero x.E

theorem extH {x y : H} (h : ∀ a, ⊥ < a → x.E a = y.E a) : x = y := by
  have e : x.E = y.E := by
    funext a
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with p|p
    · rw [← p, H.zeroE,H.zeroE]
    exact h a p
  cases x; cases y; congr

instance : PartialOrder H := PartialOrder.lift H.E (fun _ _ h => extH fun a _ => congrFun h a)

theorem hle {x y : H} : x ≤ y ↔ ∀ a, ⊥ < a → x.E a ≤ y.E a := by
  refine ⟨fun h a _ => h a, fun p a => ?_⟩
  change x.E a ≤ y.E a
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
  · rw [← q, H.zeroE, H.zeroE]
  exact p _ q

theorem hsle {x y : H} : x ≤ y ↔ ∀ a, ⊥ < a → x.S a ≤ y.S a := by
  refine ⟨fun h a _ => secOrd (E:=x.E) (H:=y.E) h a, fun p => ?_⟩
  apply (secOrd_iff x.closed y.closed).mp
  intro a
  change x.S a ≤ y.S a
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
  · rw [← q, H.zeroS, H.zeroS]
  exact p _ q

noncomputable def castU (r : U) : EReal := r.val

theorem cast_le {x y : U} : castU x ≤ castU y ↔ x ≤ y := EReal.coe_le_coe_iff
theorem cast_lt {x y : U} : castU x < castU y ↔ x < y := EReal.coe_lt_coe_iff
theorem cast_inj : Function.Injective castU := fun _ _ e => Subtype.ext (EReal.coe_eq_coe_iff.mp e)
theorem cast_cont : Continuous castU := continuous_coe_real_ereal.comp continuous_subtype_val
theorem cast_zero : castU ⊥ = 0 := EReal.coe_zero
theorem cast_one : castU ⊤ = 1 := EReal.coe_one

noncomputable def asReal (x : H) : FReal :=
  realizeR (pad fun a => castU (x.E a)) (by
    refine ⟨pad_closed (fun _ _ _ p => cast_le.mpr (x.anti p))
      (fun a _ => cast_cont.continuousAt.tendsto.comp (cutL x.closed a)),?_,?_⟩
    · intro a p
      rw [pad_pos _ p]
      exact (EReal.coe_lt_top _).ne
    · intro a _
      unfold pad
      split
      · exact top_ne_bot
      · exact (EReal.bot_lt_coe _).ne')

theorem real_E (x : H) (a : U) (p : ⊥ < a) : eps (asReal x) a = castU (x.E a) := by
  rw [asReal,realize_eps,pad_pos _ p]

theorem real_S (x : H) (a : U) (p : ⊥ < a) : sig (asReal x) a = castU (x.S a) :=
  ofE_limit (f:=fun b => castU (x.E b)) (real_E x)
    (cast_cont.continuousAt.tendsto.comp (rightToSec x.closed a)) p

theorem real_unit (x : H) : InUnit (asReal x) := by
  apply (unit_iff _).mpr
  intro a p
  rw [real_E x a p]
  exact ⟨cast_zero.ge.trans (cast_le.mpr bot_le), (cast_le.mpr le_top).trans_eq cast_one⟩

theorem real_order (x y : H) : asReal x ≤ asReal y ↔ x ≤ y := by
  rw [eps_ord,hle]
  constructor
  · intro h a p
    have l := h a p
    rwa [real_E _ _ p,real_E _ _ p,cast_le] at l
  · intro h a p
    rw [real_E _ _ p,real_E _ _ p,cast_le]
    exact h a p

noncomputable def representU (x : H) : U → U := invCut x.E

theorem repGC (x : H) (u a : U) : a ≤ representU x u ↔ u ≤ x.E a := invGC x.closed u a

theorem rep_real (x : H) (u : U) : asReal x (castU u) = representU x u := by
  apply eq_of_forall_le_iff
  intro a
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
  · simp [← q]
  rw [← invGC (asReal x).left]
  change castU u ≤ eps (asReal x) a ↔ _
  rw [real_E _ _ q, cast_le, repGC]

theorem from_closed (x : FReal) (p : InUnit x) : ClosedDown (fun u => x (castU u)) := by
    intro u
    apply le_antisymm
    · exact le_iInf fun _ => le_iInf fun h => x.left.anti (cast_le.mpr h.le)
    change leftV (fun u => x (castU u)) u ≤ x (castU u)
    rw [x.left (castU u)]
    refine le_iInf fun t => le_iInf fun l => ?_
    by_cases q : t ≤ 0
    · rw [p.1 _ q]; exact le_top
    have t0 := lt_of_not_ge q
    have t1 := l.trans_le ((cast_le.mpr le_top).trans_eq cast_one)
    have ne := (t1.trans (EReal.coe_one.ge.trans_lt (EReal.coe_lt_top _))).ne
    have nb := (EReal.bot_lt_zero.trans t0).ne'
    let v : U := ⟨t.toReal,EReal.toReal_nonneg t0.le, by
      simpa using EReal.toReal_le_toReal t1.le nb (EReal.coe_one.ge.trans_lt (EReal.coe_lt_top _)).ne⟩
    have cv : castU v = t := EReal.coe_toReal ne nb
    exact iInf₂_le_of_le v (cast_lt.mp (cv.trans_lt l)) (by change x (castU v) ≤ x t; rw [cv])

noncomputable def fromReal (x : FReal) (p : InUnit x) : H :=
  ⟨invCut (fun u => x (castU u)), invClosed (from_closed x p)⟩

theorem as_from (x : FReal) (p : InUnit x) : asReal (fromReal x p) = x := by
  apply Subtype.ext
  funext r
  change asReal (fromReal x p) r = x r
  by_cases h : r ≤ 0
  · rw [(real_unit _).1 r h,p.1 _ h]
  by_cases k : 1 < r
  · rw [(real_unit _).2 r k,p.2 _ k]
  have r0 := lt_of_not_ge h
  have r1 := le_of_not_gt k
  have fin : (1:EReal) ≠ ⊤ := (EReal.coe_one.ge.trans_lt (EReal.coe_lt_top _)).ne
  have ne := ne_top_of_le_ne_top fin r1
  have nb := (EReal.bot_lt_zero.trans r0).ne'
  let v : U := ⟨r.toReal,EReal.toReal_nonneg r0.le, by
    simpa using EReal.toReal_le_toReal r1 nb fin⟩
  have cv : castU v = r := EReal.coe_toReal ne nb
  rw [← cv,rep_real]
  exact congrFun (invInv (from_closed x p)) v

theorem as_inj : Function.Injective asReal :=
  fun _ _ e => le_antisymm ((real_order _ _).mp e.le) ((real_order _ _).mp e.ge)

noncomputable def model : H ≃o {x : FReal // InUnit x} :=
  ⟨⟨fun x => ⟨asReal x,real_unit x⟩, fun x => fromReal x.val x.property,
    fun _ => as_inj (as_from _ _), fun _ => Subtype.ext (as_from _ _)⟩,real_order _ _⟩

def Admissible (E : U → U) : Prop :=
  (∀ a b, ⊥ < a → a ≤ b → E b ≤ E a) ∧
    ∀ a, ⊥ < a → E a = ⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), E b

theorem make_end {E : U → U} (h : Admissible E) : ClosedDown (pad E) := by
  intro a
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with l|l
  · rw [← l, show pad E ⊥ = ⊤ by simp [pad]]
    exact le_antisymm (le_iInf fun _ => le_iInf fun h => (not_lt_bot h).elim) le_top
  rw [pad_pos _ l,h.2 _ l]
  apply le_antisymm
  · refine le_iInf fun b => le_iInf fun ba => ?_
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ b) with q|q
    · simp [← q,pad]
    rw [pad_pos _ q]
    exact iInf₂_le_of_le b q (iInf_le_of_le ba le_rfl)
  · refine le_iInf fun b => le_iInf fun p => le_iInf fun q => ?_
    exact iInf₂_le_of_le b q (pad_pos E p).le

def claim_3 : Prop := ∀ E : U → U, Admissible E →
    (∃! x : FReal, InUnit x ∧ ∀ a, ⊥ < a → eps x a = castU (E a)) ∧
    (∃! x : H, ∀ a, ⊥ < a → x.E a = E a) ∧
    ∀ x : H, (∀ a, ⊥ < a → x.E a = E a) →
      ∀ a, ⊥ < a → x.S a = ⨆ b, ⨆ (_ : negU a < b), E b

theorem prove_claim_3 : claim_3 := by
  intro E h
  let v : H := ⟨pad E,make_end h⟩
  have e : ∀ a, ⊥ < a → v.E a = E a := fun _ p => pad_pos _ p
  have q : ∀ a, ⊥ < a → eps (asReal v) a = castU (E a) :=
    fun a p => (real_E _ _ p).trans (congrArg castU (e a p))
  refine ⟨⟨asReal v,⟨real_unit _,q⟩,fun y k => epsExt fun a p => (k.2 a p).trans (q a p).symm⟩,
    ⟨v,e,fun y k => extH fun a p => (k a p).trans (e a p).symm⟩, fun x l _ _ => ?_⟩
  exact iSup_congr fun b => iSup_congr fun p => l b (bot_lt_of_lt p)

noncomputable def sharp (r : U) : H :=
  ⟨pad (fun _ => r), pad_closed (fun _ _ _ _ => le_rfl) (fun _ _ => tendsto_const_nhds)⟩

theorem sharpE (r : U) {a : U} (p : ⊥ < a) : (sharp r).E a = r := pad_pos (fun _ => r) p

theorem sharpS (r : U) {a : U} (p : ⊥ < a) : (sharp r).S a = r := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun h => (sharpE _ (bot_lt_of_lt h)).le)
    (le_iSup₂_of_le ⊤ (nsmall.mpr p) (sharpE r bot_lt_top).ge)

theorem sharp_le {r s : U} : sharp r ≤ sharp s ↔ r ≤ s := by
  rw [hle]
  exact ⟨fun h => (sharpE _ bot_lt_top).ge.trans ((h _ bot_lt_top).trans_eq (sharpE _ bot_lt_top)),
    fun h _ p => by rwa [sharpE _ p,sharpE _ p]⟩

theorem sharp_inj : Function.Injective sharp :=
  fun _ _ e => le_antisymm (sharp_le.mp e.le) (sharp_le.mp e.ge)

theorem as_sharp (r : U) : asReal (sharp r) = constE r.val := by
  refine epsExt fun a p => ?_
  rw [real_E _ _ p,sharpE _ p,epsConst _ _ p]; rfl

noncomputable def box (q : U) : H :=
  ⟨fun a => if a ≤ q then ⊤ else ⊥, by
    intro a
    change (if a ≤ q then (⊤ : U) else ⊥) = _
    by_cases h : a ≤ q
    · rw [ite_eq_left h]
      exact top_unique (le_iInf fun _ => le_iInf fun l => (ite_eq_left (l.le.trans h)).ge) |>.symm
    · rw [ite_eq_right h]
      obtain ⟨b,qb,ba⟩ := exists_between (lt_of_not_ge h)
      exact (bot_unique (iInf₂_le_of_le b ba (ite_eq_right qb.not_ge).le)).symm⟩

theorem boxE (q a : U) : (box q).E a = if a ≤ q then ⊤ else ⊥ := rfl

theorem boxS (q a : U) : (box q).S a = if a ≤ negU q then ⊥ else ⊤ := by
  by_cases h : a ≤ negU q
  · rw [ite_eq_left h]
    exact bot_unique (iSup_le fun b => iSup_le fun p => by
      rw [boxE,ite_eq_right ((len.mp h).trans_lt p).not_ge])
  · rw [ite_eq_right h]
    exact top_unique (le_iSup₂_of_le q (nlt.mp (lt_of_not_ge h)) (by rw [boxE,ite_eq_left le_rfl]))

theorem box_le {r s : U} : box r ≤ box s ↔ r ≤ s := by
  constructor
  · intro h
    by_contra! k
    have e : (box r).E r ≤ (box s).E r := h r
    rw [boxE,boxE,ite_eq_left le_rfl,ite_eq_right k.not_ge] at e
    exact top_ne_bot (top_unique e).symm
  · intro h a
    change (box r).E a ≤ (box s).E a
    by_cases p : a ≤ r
    · simp [boxE,p.trans h]
    · simp [boxE,p]

theorem box_inj : Function.Injective box :=
  fun _ _ e => le_antisymm (box_le.mp e.le) (box_le.mp e.ge)

noncomputable instance : InfSet H where
  sInf A := ⟨fun a => ⨅ x ∈ A, x.E a, by
    intro a
    refine le_antisymm (le_iInf fun b => le_iInf fun p => iInf₂_mono fun x _ => x.anti p.le) ?_
    refine le_iInf fun x => le_iInf fun hx => ?_
    rw [x.closed a]
    exact iInf₂_mono fun _ _ => iInf₂_le_of_le x hx le_rfl⟩

noncomputable instance : CompleteLattice H := completeLatticeOfInf H fun _ =>
  ⟨fun x hx _ => iInf₂_le_of_le x hx le_rfl, fun _ h a => le_iInf fun _ => le_iInf fun hx => h hx a⟩

theorem inf_E (A : Set H) (a : U) : (sInf A).E a = ⨅ x ∈ A, x.E a := rfl
theorem iinf_E {ι : Sort*} (p : ι → H) (a : U) : (⨅ i, p i).E a = ⨅ i, (p i).E a := by
  rw [← sInf_range, inf_E, iInf_range]

theorem sharp_top : sharp ⊤ = ⊤ := by
  apply top_unique
  exact hle.mpr fun _ p => by rw [sharpE _ p]; exact le_top

theorem sharp_bot : sharp ⊥ = ⊥ := by
  apply bot_unique
  exact hle.mpr fun _ p => by rw [sharpE _ p]; exact bot_le

theorem box_top : box ⊤ = ⊤ := by
  exact top_unique (hle.mpr fun a _ => by simp [boxE])

theorem box_bot : box ⊥ = ⊥ := by
  exact bot_unique (hle.mpr fun a p => by simp [boxE,p.not_ge])

theorem bot_E {a : U} (p : ⊥ < a) : (⊥ : H).E a = ⊥ := sharp_bot ▸ sharpE ⊥ p

theorem top_E (a : U) : (⊤ : H).E a = ⊤ := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
  · rw [← q,H.zeroE]
  rw [← sharp_top,sharpE _ q]

theorem upperH {ι : Sort*} (p : ι → H) (a : U) :
    (⨆ i, p i).E a = ⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), ⨆ i, (p i).E b := by
  let f := fun b => ⨆ i, (p i).E b
  let y : H := ⟨leftV (pad f),leftClosed _⟩
  have hy : (⨆ i, p i) ≤ y := by
    refine iSup_le fun i => hle.mpr fun b _ => le_iInf fun c => le_iInf fun q => ?_
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ c) with r|r
    · simp [← r,pad]
    rw [pad_pos _ r]
    exact le_iSup_of_le i ((p i).anti q.le)
  apply le_antisymm
  · refine (show (⨆ i, p i).E a ≤ y.E a from hy a).trans ?_
    exact le_iInf fun b => le_iInf fun q => le_iInf fun k => iInf₂_le_of_le b k (pad_pos _ q).le
  · rw [posLeft (⨆ i, p i).closed a]
    exact iInf_mono fun b => iInf_mono fun _ => iInf_mono fun _ => iSup_le fun i => (le_iSup p i) b

structure PreT {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop where
  one : ∀ x, T x ⊤ = x
  comm : ∀ x y, T x y = T y x
  mono : ∀ {x y z w}, x ≤ z → y ≤ w → T x y ≤ T z w

structure Tri {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop
    extends PreT T where
  assoc : ∀ x y z, T (T x y) z = T x (T y z)

theorem PreT.unit {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊤ x = x := (h.comm _ _).trans (h.one _)

theorem PreT.fst {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ x := (h.mono le_rfl le_top).trans (h.one _).le

theorem PreT.snd {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ y := (h.comm _ _).le.trans (h.fst _ _)

theorem PreT.zero {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊥ x = ⊥ := bot_unique (h.fst _ _)

theorem PreT.zero' {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T x ⊥ = ⊥ := bot_unique (h.snd _ _)

abbrev Op := U → U → U

def LC (T : Op) : Prop := ∀ x y, ContinuousWithinAt (fun r => T r y) (Iic x) x

def Cont (T : Op) : Prop := Continuous (Function.uncurry T)

theorem Cont.left {T : Op} (h : Cont T) : LC T := by
  intro x y
  exact (h.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousWithinAt

theorem down {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a < u, x < T a v := by
  have up : ⊥ < u := bot_lt_of_lt (h.trans_le (t.fst _ _))
  have := nhdsLT_neBot_of_exists_lt ⟨_, up⟩
  have hy := (continuousWithinAt_Iio_iff_Iic.mpr (c u v)).tendsto.eventually (eventually_gt_nhds h)
  exact (eventually_mem_nhdsWithin.and hy).exists

theorem down_both {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a b, a < u ∧ b < v ∧ x < T a b := by
  obtain ⟨a, au, xa⟩ := down t c h
  rw [t.comm] at xa
  obtain ⟨b, bv, xb⟩ := down t c xa
  exact ⟨a, b, au, bv, by rwa [t.comm]⟩

theorem lc_of_down {T : Op} (t : Tri T)
    (d : ∀ {x u v : U}, x < T u v → ∃ a < u, x < T a v) : LC T := by
  intro u v
  refine tendsto_order.mpr ⟨fun x h => ?_, fun x h => ?_⟩
  · obtain ⟨a, au, xa⟩ := d h
    filter_upwards [Ioc_mem_nhdsLE au] with z hz
    exact xa.trans_le (t.mono hz.1.le le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (t.mono hz le_rfl).trans_lt h

theorem lc_sup {T : Op} (t : Tri T) (c : LC T) {ι : Sort*} (p : ι → U) (v : U) :
    T (⨆ i, p i) v = ⨆ i, T (p i) v := by
  refine le_antisymm ?_ (iSup_le fun i => t.mono (le_iSup p i) le_rfl)
  by_contra! h
  obtain ⟨a, ha, xa⟩ := down t c h
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
  exact xa.not_ge (le_iSup_of_le i (t.mono hi.le le_rfl))

theorem lc_sup' {S : Op} (s : Tri S) (c : LC S) {ι : Sort*} (p : ι → U) (y : U) :
    S y (⨆ i, p i) = ⨆ i, S y (p i) := by
  rw [s.comm, lc_sup s c]
  exact iSup_congr fun _ => s.comm _ _

theorem min_tri : Tri (min : Op) := by
  refine ⟨⟨fun x => min_eq_left le_top, min_comm, min_le_min⟩, min_assoc⟩

theorem min_cont : Cont (min : Op) := continuous_fst.min continuous_snd

noncomputable def prodU : Op := fun x y => x * y

theorem prod_tri : Tri prodU := by
  refine ⟨⟨mul_one, mul_comm, ?_⟩, mul_assoc⟩
  intro x y u v h k
  exact mul_le_mul (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)
    y.property.1 u.property.1

theorem prod_cont : Cont prodU := by
  change Continuous (fun p : U × U => p.1 * p.2)
  exact continuous_fst.mul continuous_snd

noncomputable def luka : Op := fun x y => ⟨max 0 (x.val + y.val - 1), le_max_left _ _,
  max_le zero_le_one (by linarith [x.property.2, y.property.2])⟩

theorem luka_val (x y : U) : (luka x y).val = max 0 (x.val + y.val - 1) := rfl

theorem luka_tri : Tri luka := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change max 0 (x.val + 1 - 1) = x.val
    rw [add_sub_cancel_right, max_eq_right x.property.1]
  · intro x y
    apply Subtype.ext
    rw [luka_val, luka_val, add_comm]
  · intro x y u v h k
    change (luka x y).val ≤ (luka u v).val
    rw [luka_val, luka_val]
    exact max_le_max le_rfl (sub_le_sub_right (add_le_add
      (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)) _)
  intro x y z
  apply Subtype.ext
  simp only [luka_val, max_def]
  split_ifs <;> linarith [x.property.2, z.property.2]

theorem luka_cont : Cont luka := by
  unfold Cont Function.uncurry luka
  exact Continuous.subtype_mk (by fun_prop) _

noncomputable def drastic (x y : U) : U :=
  if x = ⊤ then y else if y = ⊤ then x else ⊥

theorem dr_pair (x y : U) : drastic x y = if max x y = ⊤ then min x y else ⊥ := by
  by_cases h : x = ⊤
  · simp [drastic, h]
  by_cases k : y = ⊤
  · simp [drastic, k, h]
  · simp [drastic, h, k, (max_lt (lt_top_iff_ne_top.mpr h) (lt_top_iff_ne_top.mpr k)).ne]

theorem dr_one (x : U) : drastic x ⊤ = x := by
  by_cases h : x = ⊤ <;> simp [drastic, h]

theorem dr_tri : Tri drastic := by
  refine ⟨⟨dr_one, fun x y => ?_, ?_⟩, fun x y z => ?_⟩
  · rw [dr_pair, dr_pair y, max_comm, min_comm]
  · intro x y z w p q
    by_cases a : x = ⊤
    · have b := top_unique (a.ge.trans p)
      simpa [drastic,a,b] using q
    by_cases a' : y = ⊤
    · have b := top_unique (a'.ge.trans q)
      rwa [a',b,dr_one,dr_one]
    · simp [drastic,a,a']
  · by_cases a : x = ⊤
    · simp [drastic, a]
    by_cases b : y = ⊤
    · simp [drastic, b, a]
    by_cases c : z = ⊤ <;> simp [drastic, a, b, c]

theorem dr_no_lc : ¬ LC drastic := by
  intro c
  obtain ⟨a,ha,p⟩ := down dr_tri c (show ⊥ < drastic ⊤ halfU by rw [dr_tri.unit]; exact half_pos)
  simp [drastic, ha.ne, half_lt.ne] at p

noncomputable def nilmin (x y : U) : U :=
  if 1 < x.val + y.val then min x y else ⊥

theorem nm_hi {x y : U} (h : 1 < x.val + y.val) : nilmin x y = min x y := ite_eq_left h

theorem nm_lo {x y : U} (h : x.val + y.val ≤ 1) : nilmin x y = ⊥ := ite_eq_right (not_lt.mpr h)

theorem nm_comm (x y : U) : nilmin x y = nilmin y x := by
  simp only [nilmin, add_comm x.val, min_comm x]

theorem nm_three (x y z : U) :
    nilmin (nilmin x y) z = if 1 < x.val+y.val ∧ 1 < x.val+z.val ∧ 1 < y.val+z.val
      then min (min x y) z else ⊥ := by
  by_cases h : 1 < x.val+y.val
  · rw [nm_hi h]
    rcases le_total x y with q | q
    · rw [min_eq_left q]
      have k : 1 < x.val+z.val → 1 < y.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show x.val ≤ y.val from q) _)
      by_cases l : 1 < x.val + z.val
      · simp [nilmin, h, l, k l]
      · simp [nilmin, h, l]
    · rw [min_eq_right q]
      have k : 1 < y.val+z.val → 1 < x.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show y.val ≤ x.val from q) _)
      by_cases l : 1 < y.val + z.val
      · simp [nilmin, h, l, k l]
      · simp [nilmin, h, l]
  · rw [nm_lo (le_of_not_gt h), nm_lo (show (0:ℝ) + z.val ≤ 1 by simpa using z.property.2)]
    simp [h]

theorem nm_tri : Tri nilmin := by
  refine ⟨⟨?_, nm_comm, ?_⟩, ?_⟩
  · intro x
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with p | p
    · rw [← p]; exact nm_lo (by change (0:ℝ)+1 ≤ 1; norm_num)
    · have xp : 0 < x.val := p
      rw [nm_hi (show 1 < x.val + (⊤ : U).val by change 1 < x.val + 1; linarith), min_eq_left le_top]
  · intro x y z w h k
    by_cases p : 1 < x.val+y.val
    · have q := p.trans_le (add_le_add (show x.val ≤ z.val from h) (show y.val ≤ w.val from k))
      rw [nm_hi p, nm_hi q]; exact min_le_min h k
    · rw [nm_lo (le_of_not_gt p)]; exact bot_le
  · intro x y z
    rw [nm_comm x (nilmin y z), nm_three, nm_three, min_assoc, min_comm x (min y z),
      add_comm y.val x.val, add_comm z.val x.val]
    exact if_congr (by tauto) rfl rfl

theorem nm_lc : LC nilmin := by
  apply lc_of_down nm_tri
  intro x u v h
  by_cases k : 1 < u.val + v.val
  · have n : negU v < u := show 1 - v.val < u.val by linarith
    rw [nm_hi k, lt_min_iff] at h
    obtain ⟨a, p, au⟩ := exists_between (max_lt h.1 n)
    obtain ⟨xa,na⟩ := max_lt_iff.mp p
    have k' : 1-v.val < a.val := na
    exact ⟨a,au,by rw [nm_hi (show 1 < a.val+v.val by linarith)]; exact lt_min xa h.2⟩
  · rw [nm_lo (le_of_not_gt k)] at h
    exact (not_lt_bot h).elim

theorem nm_no_cont : ¬ Cont nilmin := by
  intro c
  have ct : Continuous (fun x => nilmin x halfU) := c.comp (continuous_id.prodMk continuous_const)
  have := nhdsGT_neBot_of_exists_gt ⟨_,half_lt⟩
  have h : halfU ≤ nilmin halfU halfU := by
    apply ge_of_tendsto (ct.continuousWithinAt (x := halfU) (s := Ioi halfU))
    filter_upwards [self_mem_nhdsWithin] with x p
    have hx : (1:ℝ)/2 < x.val := p
    rw [nm_hi (show 1 < x.val + halfU.val by change 1 < x.val + 1/2; linarith)]
    exact le_min (mem_Ioi.mp p).le le_rfl
  rw [nm_lo (show halfU.val + halfU.val ≤ 1 by norm_num [halfU])] at h
  exact half_pos.not_ge h

abbrev HOp := H → H → H

def Compatible (W : HOp) (T : Op) := ∀ r s, W (sharp r) (sharp s) = sharp (T r s)

def FirstLaw (W : HOp) (T : Op) := ∀ (x y : H) a, ⊥ < a → (W x y).E a = T (x.E a) (y.E a)
def SecondLaw (W : HOp) (T : Op) := ∀ (x y : H) a, ⊥ < a → (W x y).S a = T (x.S a) (y.S a)

structure Weak (W : HOp) (T : Op) : Prop where
  tri : Tri W
  compat : Compatible W T
  first : FirstLaw W T

structure Strong (W : HOp) (T : Op) : Prop extends Weak W T where
  second : SecondLaw W T

theorem weak_of_law {W : HOp} {T : Op} (t : Tri T) (e : FirstLaw W T) : Weak W T := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,e⟩
  · intro x
    apply extH
    intro a p
    rw [e _ _ _ p,top_E,t.one]
  · intro x y
    apply extH
    intro a p
    rw [e _ _ _ p,e _ _ _ p,t.comm]
  · intro x y z w h k
    refine hle.mpr fun a p => ?_
    rw [e _ _ _ p,e _ _ _ p]
    exact t.mono (h a) (k a)
  · intro x y z
    refine extH fun a p => ?_
    simp only [e _ _ _ p, t.assoc]
  · intro r s
    refine extH fun a p => ?_
    rw [e _ _ _ p,sharpE _ p,sharpE _ p,sharpE _ p]

theorem first_unique {W V : HOp} {T : Op} (e : FirstLaw W T) (d : FirstLaw V T) : W = V := by
  funext x y
  exact extH fun a p => (e x y a p).trans (d x y a p).symm

noncomputable def prodH (x y : H) :=
  fromReal _ (times_unit (real_unit x) (real_unit y))

theorem prod_real (x y : H) : asReal (prodH x y) =
    timesR (asReal x) (asReal y) (unit_nonneg (real_unit x)) (unit_nonneg (real_unit y)) :=
  as_from _ _

theorem cast_mul (r s : U) : castU (prodU r s) = castU r * castU s := EReal.coe_mul _ _

theorem prod_first : FirstLaw prodH prodU := by
  intro x y a p
  apply cast_inj
  rw [← real_E _ _ p,prod_real,times_eps _ _ _ p,real_E _ _ p,real_E _ _ p,cast_mul]

theorem prod_second : SecondLaw prodH prodU := by
  intro x y a p
  apply cast_inj
  rw [← real_S _ _ p,prod_real,times_sig _ _ _ p,real_S _ _ p,real_S _ _ p,cast_mul]

def claim_4 : Prop := Tri prodH ∧ Compatible prodH prodU ∧
    ∀ x y : H, asReal (prodH x y) =
      timesR (asReal x) (asReal y) (unit_nonneg (real_unit x)) (unit_nonneg (real_unit y))

theorem prove_claim_4 : claim_4 :=
  ⟨(weak_of_law prod_tri prod_first).tri,(weak_of_law prod_tri prod_first).compat,prod_real⟩

theorem prod_strong : Strong prodH prodU := ⟨weak_of_law prod_tri prod_first,prod_second⟩

def Realizable (T : Op) : Prop :=
  ∀ x y : H, ∃ z : H, ∀ a, ⊥ < a → z.E a = T (x.E a) (y.E a)

def IsEndpoints (T : Op) : Prop :=
  ∀ x y : H, ClosedDown (fun a => T (x.E a) (y.E a))

noncomputable def hat (T : Op) (x y : H) : H :=
  ⟨leftV (fun a => T (x.E a) (y.E a)),leftClosed _⟩

theorem hat_E {T : Op} (h : IsEndpoints T) (x y : H) (a : U) :
    (hat T x y).E a = T (x.E a) (y.E a) := (h x y a).symm

theorem real_iff {T : Op} (t : Tri T) : Realizable T ↔ IsEndpoints T := by
  constructor
  · intro h x y
    obtain ⟨z,hz⟩ := h x y
    have e : (fun a => T (x.E a) (y.E a)) = z.E := by
      funext a
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with k|k
      · rw [← k,H.zeroE,H.zeroE,H.zeroE,t.one]
      exact (hz a k).symm
    rw [e]
    exact z.closed
  exact fun h x y => ⟨hat T x y,fun a _ => hat_E h _ _ a⟩

theorem weak_hat {T : Op} (t : Tri T) (h : IsEndpoints T) : Weak (hat T) T :=
  weak_of_law t (fun x y a _ => hat_E h x y a)

theorem by_first {W : HOp} {T : Op} (e : FirstLaw W T) : Realizable T :=
  fun x y => ⟨W x y,e x y⟩

theorem cont_ends {T : Op} (t : Tri T) (c : Cont T) : IsEndpoints T := by
  intro x y
  refine closedOfLimits (fun _ _ h => t.mono (x.anti h) (y.anti h))
    (by rw [H.zeroE,H.zeroE,t.one]) ?_
  intro a _
  exact c.continuousAt.tendsto.comp ((cutL x.closed a).prodMk_nhds (cutL y.closed a))

theorem strong_hat {T : Op} (t : Tri T) (c : Cont T) : Strong (hat T) T := by
  have e := cont_ends t c
  refine ⟨weak_hat t e, fun x y a p => ?_⟩
  have := nhdsGT_neBot_of_exists_gt ⟨_, nsmall.mpr p⟩
  apply tendsto_nhds_unique (rightToSec (hat T x y).closed a)
  have he : (hat T x y).E = fun b => T (x.E b) (y.E b) := funext (hat_E e x y)
  rw [he]
  exact c.continuousAt.tendsto.comp ((rightToSec x.closed a).prodMk_nhds (rightToSec y.closed a))

def claim_5 : Prop := ∀ T : Op, Tri T → Cont T → ∀ (x y : H) (a : U), ⊥ < a →
    T (x.E a) (y.E a) = (⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), T (x.E b) (y.E b)) ∧
    T (x.S a) (y.S a) = (⨆ b, ⨆ (_ : ⊥ < b), ⨆ (_ : b < a), T (x.S b) (y.S b)) ∧
    (⨆ b, ⨆ (_ : negU a < b), T (x.E b) (y.E b)) = T (x.S a) (y.S a)

theorem prove_claim_5 : claim_5 := by
  intro T t c x y a p
  have m := strong_hat t c
  refine ⟨posLeft (cont_ends t c x y) _,?_,?_⟩
  · rw [← m.second _ _ _ p]
    exact (secPosLeft _ _).trans (iSup_congr fun b => iSup_congr fun h =>
      iSup_congr fun _ => m.second _ _ b h)
  · rw [← m.second _ _ _ p]
    exact iSup_congr fun b => iSup_congr fun h => (m.first _ _ b (bot_lt_of_lt h)).symm

theorem rep_formula {W : HOp} {T : Op} (e : FirstLaw W T) (x y : H) (r : EReal) :
    asReal (W x y) r = ⨆ a, ⨆ (_ : ⊥ < a), ⨆ (_ : r ≤ castU (T (x.E a) (y.E a))), a := by
  apply le_antisymm
  · let z := asReal (W x y)
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ z r) with l|l
    · exact l.ge.trans bot_le
    refine le_iSup₂_of_le (z r) l (le_iSup_of_le ?_ le_rfl)
    rw [← e _ _ _ l, ← real_E _ _ l]
    exact (invGC z.left _ _).mpr le_rfl
  · refine iSup_le fun a => iSup_le fun h => iSup_le fun k => ?_
    rw [← e _ _ _ h, ← real_E _ _ h] at k
    exact (invGC (asReal _).left _ _).mp k

def claim_6 : Prop := ∀ T : Op, Tri T → Cont T →
    Strong (hat T) T ∧ (∀ W, Strong W T → W = hat T) ∧
      ∀ (x y : H) (r : EReal), asReal (hat T x y) r =
        ⨆ a, ⨆ (_ : ⊥ < a), ⨆ (_ : r ≤ castU (T (x.E a) (y.E a))), a

theorem prove_claim_6 : claim_6 := by
  intro T t c
  have p := strong_hat t c
  exact ⟨p,fun _ h => first_unique h.first p.first,rep_formula p.first⟩

def MinImage (T : Op) (x y : H) (r : U) (rel : U → U → Prop) : Set U :=
  {b | ∃ u v, rel r (T u v) ∧ min (representU x u) (representU y v) = b}

theorem max_min {T : Op} (t : Tri T) (c : Cont T) (x y : H) (r : U) :
    IsGreatest (MinImage T x y r (· ≤ ·)) (representU (hat T x y) r) ∧
    IsGreatest (MinImage T x y r (· = ·)) (representU (hat T x y) r) := by
  let a := representU (hat T x y) r
  have bnd : ∀ u v, r ≤ T u v → min (representU x u) (representU y v) ≤ a := by
    intro u v h
    apply (repGC _ _ _).mpr
    rw [hat_E (cont_ends t c)]
    exact h.trans (t.mono ((repGC _ _ _).mp (min_le_left _ _))
      ((repGC _ _ _).mp (min_le_right _ _)))
  have p : r ≤ T (x.E a) (y.E a) :=
    ((repGC _ _ _).mp le_rfl).trans_eq (hat_E (cont_ends t c) x y a)
  have ct : Continuous (fun u => T u (y.E a)) := c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨u,hu,ue⟩ := intermediate_value_Icc (show (⊥:U) ≤ x.E a from bot_le) ct.continuousOn
    (show r ∈ Icc (T ⊥ (y.E a)) (T (x.E a) (y.E a)) from ⟨(t.zero _).le.trans bot_le,p⟩)
  have e : min (representU x u) (representU y (y.E a)) = a :=
    le_antisymm (bnd _ _ ue.ge) (le_min ((repGC x u a).mpr hu.2) ((repGC y _ _).mpr le_rfl))
  refine ⟨⟨⟨u,_,ue.ge,e⟩,?_⟩,⟨⟨u,_,ue.symm,e⟩,?_⟩⟩
  · rintro _ ⟨v,w,h,rfl⟩; exact bnd _ _ h
  · rintro _ ⟨v,w,h,rfl⟩; exact bnd _ _ h.le

def claim_7 : Prop := ∀ T : Op, Tri T → Cont T → ∀ (x y : H) (r : U),
    IsGreatest (MinImage T x y r (· ≤ ·)) (representU (hat T x y) r) ∧
    IsGreatest (MinImage T x y r (· = ·)) (representU (hat T x y) r)

theorem prove_claim_7 : claim_7 := fun _ t c => max_min t c

theorem drClosed : IsEndpoints drastic := by
  intro x y a
  change drastic (x.E a) (y.E a) = _
  refine le_antisymm (le_iInf fun _ => le_iInf fun p =>
    dr_tri.mono (x.anti p.le) (y.anti p.le)) ?_
  by_cases h : x.E a = ⊤
  · rw [h, dr_tri.unit, y.closed a]
    exact iInf₂_mono fun _ _ => dr_tri.snd _ _
  by_cases k : y.E a = ⊤
  · rw [k, dr_tri.one, x.closed a]
    exact iInf₂_mono fun _ _ => dr_tri.fst _ _
  have fx := lt_top_iff_ne_top.mpr h
  have fy := lt_top_iff_ne_top.mpr k
  rw [x.closed a] at fx
  rw [y.closed a] at fy
  obtain ⟨b,bh⟩ := iInf_lt_iff.mp fx
  obtain ⟨d,dh⟩ := iInf_lt_iff.mp fy
  obtain ⟨ba,bl⟩ := iInf_lt_iff.mp bh
  obtain ⟨da,dl⟩ := iInf_lt_iff.mp dh
  have px := ((x.anti (le_max_left b d)).trans_lt bl).ne
  have py := ((y.anti (le_max_right b d)).trans_lt dl).ne
  exact iInf₂_le_of_le (max b d) (max_lt ba da) (by simp [drastic,px,py])

theorem neg_cont : Continuous negU := by
  unfold negU
  exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

noncomputable def triangle : H :=
  ⟨negU, closedOfLimits (fun _ _ h => nrev.mpr h) nBot
    (fun _ _ => neg_cont.continuousWithinAt)⟩

theorem tri_S (a : U) : triangle.S a = a := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
  · rw [← q,H.zeroS]
  have := nhdsGT_neBot_of_exists_gt ⟨_,nsmall.mpr q⟩
  have e := rightToSec triangle.closed a
  exact (tendsto_nhds_unique e (neg_cont.continuousWithinAt
    (x:=negU a) (s:=Ioi (negU a)))).trans (nInv a)

theorem dr_tri_zero : hat drastic triangle triangle = sharp ⊥ := by
  refine extH fun a h => ?_
  rw [hat_E drClosed,sharpE _ h]
  change drastic (negU a) (negU a) = ⊥
  simp [drastic,(nsmall.mpr h).ne]

def claim_8 : Prop := IsEndpoints drastic ∧ Weak (hat drastic) drastic ∧
    (∀ a, triangle.E a = negU a ∧ triangle.S a = a) ∧
    hat drastic triangle triangle = sharp ⊥ ∧
    (hat drastic triangle triangle).S ⊤ = ⊥ ∧ drastic (triangle.S ⊤) (triangle.S ⊤) = ⊤ ∧
    ¬ SecondLaw (hat drastic) drastic

theorem prove_claim_8 : claim_8 := by
  have p : (hat drastic triangle triangle).S ⊤ = ⊥ := by rw [dr_tri_zero,sharpS _ bot_lt_top]
  have q : drastic (triangle.S ⊤) (triangle.S ⊤) = ⊤ := by rw [tri_S,dr_tri.one]
  exact ⟨drClosed,weak_hat dr_tri drClosed,fun a => ⟨rfl,tri_S a⟩,dr_tri_zero,p,q,
    fun h => bot_ne_top (p.symm.trans ((h triangle triangle ⊤ bot_lt_top).trans q))⟩

def DownSeq (T : Op) := ∀ (u v : ℕ → U) (r s : U), Antitone u → Antitone v →
    Tendsto u atTop (𝓝 r) → Tendsto v atTop (𝓝 s) → T r s = ⨅ n, T (u n) (v n)

def UpSeq (T : Op) := ∀ (u v : ℕ → U) (r s : U), Monotone u → Monotone v →
    Tendsto u atTop (𝓝 r) → Tendsto v atTop (𝓝 s) → T r s = ⨆ n, T (u n) (v n)

structure Scale (p : ℕ → U) : Prop where
  pos : ∀ n, ⊥ < p n
  low : ∀ n, p n < ⊤
  inc : StrictMono p
  lim : Tendsto p atTop (𝓝 ⊤)

theorem getScale : ∃ p : ℕ → U, Scale p := by
  obtain ⟨p,h,k,l⟩ := exists_seq_strictMono_tendsto' (bot_lt_top : (⊥:U) < ⊤)
  exact ⟨p,fun n => (k n).1,fun n => (k n).2,h,l⟩

theorem toward {p : ℕ → U} (h : Scale p) :
    Tendsto p atTop (𝓝[<] ⊤) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.lim, Eventually.of_forall h.low⟩

def mark (p : ℕ → U) : ℕ → U
  | 0 => ⊥
  | n+1 => p n

theorem mark_lt {p : ℕ → U} (h : Scale p) (i j : ℕ) : mark p i < p j ↔ i ≤ j := by
  cases i with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => h.pos _⟩
  | succ i => exact h.inc.lt_iff_lt

noncomputable def stairs (p u : ℕ → U) : H :=
  ⟨fun a => ⨅ n, ⨅ (_ : mark p n < a), u n, by
    intro a
    refine le_antisymm (le_iInf fun b => le_iInf fun ba => le_iInf fun n => le_iInf fun h =>
      iInf₂_le_of_le n (h.trans ba) le_rfl) ?_
    refine le_iInf fun n => le_iInf fun k => ?_
    obtain ⟨b,l,m⟩ := exists_between k
    exact iInf₂_le_of_le b m (iInf₂_le_of_le n l le_rfl)⟩

theorem stairs_hit {p u : ℕ → U} (h : Scale p) (q : Antitone u) (n : ℕ) :
    (stairs p u).E (p n) = u n :=
  le_antisymm (iInf₂_le_of_le n ((mark_lt h n n).mpr le_rfl) le_rfl)
    (le_iInf fun i => le_iInf fun k => q ((mark_lt h i n).mp k))

theorem stairs_last {p u : ℕ → U} (h : Scale p) (q : Antitone u) {r : U}
    (l : Tendsto u atTop (𝓝 r)) : (stairs p u).E ⊤ = r := by
  have v := (cutL (stairs p u).closed ⊤).comp (toward h)
  exact tendsto_nhds_unique v (l.congr' (Eventually.of_forall fun n => (stairs_hit h q n).symm))

theorem seq_weak {W : HOp} {T : Op} (t : Tri T) (e : FirstLaw W T) : DownSeq T := by
  intro u v r s m k l d
  obtain ⟨p,h⟩ := getScale
  let x := stairs p u
  let y := stairs p v
  have co := (cutL (W x y).closed ⊤).comp (toward h)
  have mono : Antitone (fun i => T (u i) (v i)) := fun _ _ i => t.mono (m i) (k i)
  have e' := e x y ⊤ bot_lt_top
  rw [show x.E ⊤ = r from stairs_last h m l,show y.E ⊤ = s from stairs_last h k d] at e'
  rw [← e']
  exact tendsto_nhds_unique co ((tendsto_atTop_iInf mono).congr' (Eventually.of_forall fun n => by
    change T (u n) (v n) = (W x y).E (p n)
    rw [e x y _ (h.pos n),show x.E _ = _ from stairs_hit h m n,show y.E _ = _ from stairs_hit h k n]))

theorem ends_of_seq {T : Op} (t : Tri T) (h : DownSeq T) : IsEndpoints T := by
  intro x y a
  change T (x.E a) (y.E a) = _
  refine le_antisymm (le_iInf fun _ => le_iInf fun p => t.mono (x.anti p.le) (y.anti p.le)) ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
  · rw [← q,H.zeroE,H.zeroE,t.one]
    exact le_top
  obtain ⟨p,m,k,l⟩ := exists_seq_strictMono_tendsto' q
  have v : Tendsto p atTop (𝓝[<] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨l, Eventually.of_forall fun n => (k n).2⟩
  rw [h (x.E ∘ p) (y.E ∘ p) (x.E a) (y.E a) (x.anti.comp_monotone m.monotone)
    (y.anti.comp_monotone m.monotone) ((cutL x.closed a).comp v) ((cutL y.closed a).comp v)]
  exact le_iInf fun n => iInf₂_le_of_le (p n) (k n).2 le_rfl

def claim_9 : Prop := ∀ T : Op, Tri T → (Realizable T ↔ DownSeq T) ∧
    (Realizable T → Weak (hat T) T) ∧ (DownSeq T → Weak (hat T) T)

theorem prove_claim_9 : claim_9 := by
  intro T t
  have h := fun p => weak_hat t ((real_iff t).mp p)
  exact ⟨⟨fun p => seq_weak t (h p).first,fun d => (real_iff t).mpr (ends_of_seq t d)⟩,
    h,fun d => weak_hat t (ends_of_seq t d)⟩

noncomputable def eMap (x : H) : UniformFun U U := UniformFun.ofFun x.E

noncomputable instance : MetricSpace H :=
  MetricSpace.induced eMap (fun _ _ h => extH fun a _ =>
    congrFun (congrArg (fun p : UniformFun U U => UniformFun.toFun p) h) a) inferInstance

theorem hdist_le {x y : H} {d : ℝ} (hd : 0 ≤ d) :
    dist x y ≤ d ↔ ∀ a, dist (x.E a) (y.E a) ≤ d :=
  UniformFun.dist_le hd

theorem evalE_le (x y : H) (a : U) : dist (x.E a) (y.E a) ≤ dist x y :=
  (hdist_le dist_nonneg).mp le_rfl a

theorem distU (x y : U) : dist x y = |x.val - y.val| := Real.dist_eq _ _

theorem sup_gap {ι : Sort*} {f g : ι → U} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, (f i).val - (g i).val ≤ d) :
    (⨆ i, f i).val - (⨆ i, g i).val ≤ d := by
  by_contra! p
  let a : U := ⟨(⨆ i,g i).val + d, add_nonneg (⨆ i,g i).property.1 hd,
    by linarith [(⨆ i,f i).property.2]⟩
  have k : a < ⨆ i,f i := show (⨆ i,g i).val+d < (⨆ i,f i).val by linarith
  obtain ⟨i,hi⟩ := lt_iSup_iff.mp k
  have l : (⨆ i,g i).val+d < (f i).val := hi
  have r : (g i).val ≤ (⨆ i,g i).val := le_iSup g i
  linarith [h i]

theorem dist_supU {ι : Sort*} {f g : ι → U} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, dist (f i) (g i) ≤ d) : dist (⨆ i,f i) (⨆ i,g i) ≤ d := by
  simp only [distU, abs_sub_le_iff] at h ⊢
  exact ⟨sup_gap hd (fun i => (h i).1),sup_gap hd (fun i => (h i).2)⟩

theorem inf_gap {ι : Sort*} {f g : ι → U} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, (f i).val - (g i).val ≤ d) :
    (⨅ i, f i).val - (⨅ i, g i).val ≤ d := by
  by_contra! p
  let a : U := ⟨(⨅ i,f i).val - d, by linarith [(⨅ i,g i).property.1],
    by linarith [(⨅ i,f i).property.2]⟩
  have k : (⨅ i,g i) < a := show (⨅ i,g i).val < (⨅ i,f i).val-d by linarith
  obtain ⟨i,hi⟩ := iInf_lt_iff.mp k
  have l : (g i).val < (⨅ i,f i).val-d := hi
  have r : (⨅ i,f i).val ≤ (f i).val := iInf_le f i
  linarith [h i]

theorem dist_infU {ι : Sort*} {f g : ι → U} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, dist (f i) (g i) ≤ d) : dist (⨅ i,f i) (⨅ i,g i) ≤ d := by
  simp only [distU, abs_sub_le_iff] at h ⊢
  exact ⟨inf_gap hd (fun i => (h i).1),inf_gap hd (fun i => (h i).2)⟩

theorem evalS_le (x y : H) (a : U) : dist (x.S a) (y.S a) ≤ dist x y :=
  dist_supU dist_nonneg fun b => dist_supU dist_nonneg fun _ => evalE_le x y b

theorem hdist_S {x y : H} {d : ℝ} (hd : 0 ≤ d) :
    dist x y ≤ d ↔ ∀ a, dist (x.S a) (y.S a) ≤ d := by
  refine ⟨fun h a => (evalS_le _ _ a).trans h,fun h => (hdist_le hd).mpr fun a => ?_⟩
  rw [backSec x.closed a,backSec y.closed a]
  exact dist_infU hd fun b => dist_infU hd fun _ => h b

noncomputable def epMap (x : H) := (x.E,x.S)

noncomputable abbrev tauEp : TopologicalSpace H := TopologicalSpace.induced epMap inferInstance

theorem ep_coord {ι : Type} {u : ι → H} {l : Filter ι} {x : H} :
    Tendsto u l (@nhds H tauEp x) ↔
      (∀ a, Tendsto (fun i => (u i).E a) l (𝓝 (x.E a))) ∧
      (∀ a, Tendsto (fun i => (u i).S a) l (𝓝 (x.S a))) := by
  rw [show @nhds H tauEp x = comap epMap (𝓝 (epMap x)) from nhds_induced _ _,
    tendsto_comap_iff,epMap,nhds_prod_eq,tendsto_prod_iff',tendsto_pi_nhds,tendsto_pi_nhds]
  rfl

theorem test_height (x : H) (k : U) :
    k ≤ x.E (representU x k) ∧ x.S (negU (representU x k)) ≤ k := by
  refine ⟨(repGC x k _).mp le_rfl, iSup_le fun b => iSup_le fun l => ?_⟩
  rw [nInv] at l
  exact le_of_not_gt (fun e => l.not_ge ((repGC x k b).mpr e.le))

def Seen (x y : H) (k : U) (d : ℝ) :=
  dist (y.E (representU x k)) (x.E (representU x k)) < d ∧
    dist (y.S (negU (representU x k))) (x.S (negU (representU x k))) < d

theorem near_test {x y : H} {k a : U} {d : ℝ} (h : Seen x y k d) :
    (k ≤ x.E a → k.val - (y.E a).val ≤ d) ∧
    (x.E a < k → (y.E a).val - k.val ≤ d) := by
  have q := test_height x k
  obtain ⟨p,r⟩ := h
  rw [distU, abs_lt] at p r
  constructor
  · intro l
    have h₁ : k.val ≤ (x.E (representU x k)).val := q.1
    have h₂ : (y.E (representU x k)).val ≤ (y.E a).val := y.anti ((repGC x k _).mpr l)
    linarith
  · intro l
    have u : representU x k < a := lt_of_not_ge fun e => l.not_ge ((repGC x k a).mp e)
    have h₁ : (x.S (negU (representU x k))).val ≤ k.val := q.2
    have h₂ : y.E a ≤ y.S (negU (representU x k)) :=
      le_iSup₂_of_le a (by rwa [nInv]) le_rfl
    have h₃ : (y.E a).val ≤ (y.S (negU (representU x k))).val := h₂
    linarith

theorem finite_control (x : H) (ε : ℝ) (hp : 0 < ε) :
    ∃ A : Set U, A.Finite ∧ ∀ y : H, (∀ k ∈ A, Seen x y k (ε/5)) → dist y x < ε := by
  have dp : 0 < ε / 5 := by linarith
  obtain ⟨A,_,hf,hc⟩ := (isCompact_univ (X := U)).finite_cover_balls dp
  refine ⟨A,hf,fun y h => lt_of_le_of_lt ((hdist_le (show 0 ≤ 4*(ε/5) by linarith)).mpr ?_)
    (by linarith)⟩
  intro a
  let m : U := ⟨((x.E a).val + (y.E a).val)/2,by
    constructor <;> linarith [(x.E a).property.1,(y.E a).property.1,(x.E a).property.2,(y.E a).property.2]⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hc (mem_univ m))
  obtain ⟨ka,l⟩ := mem_iUnion.mp hk
  rw [Metric.mem_ball,distU,abs_lt] at l
  have w := near_test (a:=a) (h k ka)
  have l' := l
  change -(ε/5) < ((x.E a).val+(y.E a).val)/2-k.val ∧
    ((x.E a).val+(y.E a).val)/2-k.val < ε/5 at l'
  rw [distU,abs_le]
  rcases le_or_gt k (x.E a) with q|q
  · have w' := w.1 q
    have k' : k.val ≤ (x.E a).val := q
    constructor <;> linarith
  · have w' := w.2 q
    have k' : (x.E a).val < k.val := q
    constructor <;> linarith

theorem tend_ep {ι : Type} {u : ι → H} {l : Filter ι} {x : H} :
    Tendsto u l (𝓝 x) ↔ Tendsto u l (@nhds H tauEp x) := by
  rw [ep_coord]
  constructor
  · intro h
    constructor
    · intro a
      apply Metric.tendsto_nhds.mpr
      intro ε p
      filter_upwards [Metric.tendsto_nhds.mp h ε p] with i hi
      exact (evalE_le _ _ a).trans_lt hi
    · intro a
      apply Metric.tendsto_nhds.mpr
      intro ε p
      filter_upwards [Metric.tendsto_nhds.mp h ε p] with i hi
      exact (evalS_le _ _ a).trans_lt hi
  · rintro ⟨e,s⟩
    apply Metric.tendsto_nhds.mpr
    intro ε p
    obtain ⟨A,q,v⟩ := finite_control x ε p
    have d : 0 < ε/5 := by linarith
    have h : ∀ᶠ i in l, ∀ k ∈ A, Seen x (u i) k (ε/5) := by
      rw [eventually_all_finite q]
      intro k _
      exact (Metric.tendsto_nhds.mp (e _) _ d).and (Metric.tendsto_nhds.mp (s _) _ d)
    exact h.mono fun i z => v (u i) z

theorem ep_eq : tauEp = (inferInstance : TopologicalSpace H) := by
  apply TopologicalSpace.ext_nhds
  intro x
  exact le_antisymm ((tend_ep (x:=x) (u:=id)).mpr tendsto_id)
    ((tend_ep (x:=x) (u:=id)).mp tendsto_id)

theorem metric_complete : CompleteSpace H := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u h
  have k : CauchySeq (eMap ∘ u) := by
    rw [Metric.cauchySeq_iff]
    intro ε p
    obtain ⟨N,q⟩ := Metric.cauchySeq_iff.mp h ε p
    exact ⟨N, fun m hm n hn => q m hm n hn⟩
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete k
  let x : H := ⟨leftV (UniformFun.toFun f),leftClosed _⟩
  refine ⟨x,Metric.tendsto_nhds.mpr fun ε hp => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hf ε hp] with n hn
  refine lt_of_le_of_lt ((hdist_le dist_nonneg).mpr ?_) hn
  intro a
  rw [(u n).closed a]
  exact dist_infU dist_nonneg fun b => dist_infU dist_nonneg fun _ =>
    (UniformFun.dist_le dist_nonneg).mp le_rfl b

theorem real_dist_box {p q : U} (h : p < q) : dist (box p) (box q) = 1 := by
  apply le_antisymm
  · refine (hdist_le zero_le_one).mpr fun a => ?_
    rw [distU,abs_le]
    constructor <;> linarith [((box p).E a).property.1,((box p).E a).property.2,
      ((box q).E a).property.1,((box q).E a).property.2]
  · have e := evalE_le (box p) (box q) q
    rw [boxE,boxE,ite_eq_right h.not_ge,ite_eq_left le_rfl,distU] at e
    change |(0:ℝ)-1| ≤ _ at e
    simpa using e

theorem box_sep {p q : U} (h : p ≠ q) : dist (box p) (box q) = 1 := by
  rcases lt_or_gt_of_ne h with l|l
  · exact real_dist_box l
  rw [dist_comm]; exact real_dist_box l

def Segment := {p : U × U // p.1 < p.2}

theorem avoid (p : Segment) (u : U) :
    ∃ q : Segment, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧ u ∉ Icc q.val.1 q.val.2 := by
  obtain ⟨a,h,k⟩ := exists_between p.property
  rcases lt_or_ge u a with ua|au
  · exact ⟨⟨(a,p.val.2),k⟩,h.le,le_rfl,fun q => ua.not_ge q.1⟩
  obtain ⟨b,l,m⟩ := exists_between h
  exact ⟨⟨(p.val.1,b),l⟩,le_rfl,m.le.trans k.le,fun q => (m.trans_le au).not_ge q.2⟩

theorem unit_uncount : ¬ Countable U := by
  intro h
  obtain ⟨u,hu⟩ := exists_surjective_nat U
  choose f hf using avoid
  let p : ℕ → Segment := Nat.rec ⟨(⊥,⊤),bot_lt_top⟩ (fun n q => f q (u n))
  have left : Monotone (fun n => (p n).val.1) :=
    monotone_nat_of_le_succ fun n => (hf (p n) (u n)).1
  have right : Antitone (fun n => (p n).val.2) :=
    antitone_nat_of_succ_le fun n => (hf (p n) (u n)).2.1
  let x := ⨆ n, (p n).val.1
  have mem : ∀ i, x ∈ Icc (p i).val.1 (p i).val.2 := by
    intro i
    refine ⟨le_iSup (fun n => (p n).val.1) i, iSup_le fun j => ?_⟩
    rcases le_total i j with k|k
    · exact (p j).property.le.trans (right k)
    · exact (left k).trans (p i).property.le
  obtain ⟨n,hn⟩ := hu x
  have e : u n ∉ Icc (p (n+1)).val.1 (p (n+1)).val.2 := (hf _ _).2.2
  exact e (hn.symm ▸ mem (n+1))

theorem metric_nonsep : ¬ TopologicalSpace.SeparableSpace H := by
  intro h
  obtain ⟨s,hs,k⟩ := TopologicalSpace.exists_countable_dense H
  have ex (q : U) : ∃ y : s, dist (box q) y.val < 1/3 := by
    obtain ⟨y,hy,l⟩ := k.exists_dist_lt (box q) (show (0:ℝ) < 1/3 by norm_num)
    exact ⟨⟨y,hy⟩,l⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y e
    by_contra ne
    have a := hf x
    have b := hf y
    rw [e] at a
    rw [dist_comm] at b
    have r := dist_triangle (box x) (f y).val (box y)
    rw [box_sep ne] at r
    linarith
  have : Countable s := hs.to_subtype
  exact unit_uncount inj.countable

abbrev Grade := Ioi (⊥ : U)
instance : Nonempty Grade := ⟨⟨⊤,(bot_lt_top : (⊥:U) < ⊤)⟩⟩

noncomputable def eD (x y : H) : ℝ := ⨆ a : Grade, dist (x.E a.val) (y.E a.val)
noncomputable def sD (x y : H) : ℝ := ⨆ a : Grade, dist (x.S a.val) (y.S a.val)
noncomputable def dE (x y : H) : ℝ := ⨆ a : Grade,
  max (dist (x.E a.val) (y.E a.val)) (dist (x.S a.val) (y.S a.val))

theorem coord_sup (x y : H) : eD x y = dist x y ∧ sD x y = dist x y ∧ dE x y = dist x y := by
  have be : BddAbove (range (fun a : Grade => dist (x.E a.val) (y.E a.val))) := by
    refine ⟨dist x y, ?_⟩
    rintro _ ⟨a,rfl⟩; exact evalE_le x y a.val
  have bs : BddAbove (range (fun a : Grade => dist (x.S a.val) (y.S a.val))) := by
    refine ⟨dist x y, ?_⟩
    rintro _ ⟨a,rfl⟩; exact evalS_le x y a.val
  have bd : BddAbove (range (fun a : Grade =>
      max (dist (x.E a.val) (y.E a.val)) (dist (x.S a.val) (y.S a.val)))) := by
    refine ⟨dist x y, ?_⟩
    rintro _ ⟨a,rfl⟩; exact max_le (evalE_le _ _ _) (evalS_le _ _ _)
  have pe := dist_nonneg.trans (le_ciSup be (⟨⊤,(bot_lt_top : (⊥:U) < ⊤)⟩ : Grade))
  have ps := dist_nonneg.trans (le_ciSup bs (⟨⊤,(bot_lt_top : (⊥:U) < ⊤)⟩ : Grade))
  have e : eD x y = dist x y := by
    refine le_antisymm (ciSup_le fun a => evalE_le x y a.val) ((hdist_le pe).mpr fun a => ?_)
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
    · rw [← q,H.zeroE,H.zeroE,dist_self];exact pe
    · exact le_ciSup be ⟨a,q⟩
  refine ⟨e,le_antisymm (ciSup_le fun a => evalS_le x y a.val) ((hdist_S ps).mpr fun a => ?_),
    le_antisymm (ciSup_le fun a => max_le (evalE_le _ _ _) (evalS_le _ _ _)) ?_⟩
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with q|q
    · rw [← q,H.zeroS,H.zeroS,dist_self]; exact ps
    · exact le_ciSup bs ⟨a,q⟩
  · rw [← e]
    exact ciSup_le fun a => (le_max_left _ _).trans (le_ciSup bd a)

theorem hd_formula (x y : H) : dE x y = dist x y := (coord_sup x y).2.2

def EpContinuous (W : HOp) : Prop :=
  letI : TopologicalSpace H := tauEp
  Continuous (Function.uncurry W)

noncomputable def motions (T : Op) (d : ℝ) : Set ℝ :=
  {w | ∃ p q : U × U, dist p q ≤ d ∧ dist (T p.1 p.2) (T q.1 q.2) = w}

noncomputable def modulus (T : Op) (d : ℝ) := sSup (motions T d)

theorem mod_bound {T : Op} {d : ℝ} (p q : U × U) (h : dist p q ≤ d) :
    dist (T p.1 p.2) (T q.1 q.2) ≤ modulus T d := by
  refine le_csSup ⟨1,?_⟩ ⟨p,q,h,rfl⟩
  rintro _ ⟨u,v,_,rfl⟩
  rw [distU, abs_le]
  constructor <;> linarith [(T u.1 u.2).property.1,(T u.1 u.2).property.2,
    (T v.1 v.2).property.1,(T v.1 v.2).property.2]

theorem mod_pos (T : Op) (d : ℝ) : 0 ≤ modulus T d := by
  apply Real.sSup_nonneg
  rintro _ ⟨_,_,_,rfl⟩; exact dist_nonneg

theorem mod_small {T : Op} (h : Cont T) (ε : ℝ) (p : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ d < δ, modulus T d < ε := by
  obtain ⟨δ,q,v⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h) _ (show 0 < ε/2 by linarith)
  refine ⟨δ,q,fun d hd => lt_of_le_of_lt ?_ (half_lt_self p)⟩
  by_cases e : (motions T d).Nonempty
  · refine csSup_le e ?_
    rintro _ ⟨x,y,l,rfl⟩
    exact (v (l.trans_lt hd)).le
  · rw [modulus,not_nonempty_iff_eq_empty.mp e,Real.sSup_empty]
    exact (show 0 < ε/2 by linarith).le

theorem lifted_est {W : HOp} {T : Op} (h : FirstLaw W T) (x y z w : H) :
    dist (W x y) (W z w) ≤ modulus T (max (dist x z) (dist y w)) := by
  refine (hdist_le (mod_pos _ _)).mpr fun a => ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
  · rw [← e,H.zeroE,H.zeroE,dist_self]; exact mod_pos _ _
  rw [h _ _ _ p,h _ _ _ p]
  exact mod_bound (x.E a,y.E a) (z.E a,w.E a) (by
    rw [Prod.dist_eq]; exact max_le_max (evalE_le _ _ _) (evalE_le _ _ _))

theorem lifted_uniform {W : HOp} {T : Op} (c : Cont T) (h : FirstLaw W T) :
    UniformContinuous (Function.uncurry W) := by
  refine Metric.uniformContinuous_iff.mpr fun ε p => ?_
  obtain ⟨δ,q,v⟩ := mod_small c ε p
  refine ⟨δ,q,?_⟩
  intro x y l
  exact (lifted_est h x.1 x.2 y.1 y.2).trans_lt (v _ (by rwa [Prod.dist_eq] at l))

def claim_10 : Prop := ∀ T : Op, Tri T → Cont T → EpContinuous (hat T)

theorem prove_claim_10 : claim_10 := by
  intro T t c
  unfold EpContinuous
  rw [ep_eq]
  exact (lifted_uniform c (strong_hat t c).first).continuous

def claim_11 : Prop := (∀ x y : H, dE x y = eD x y ∧ dE x y = sD x y ∧ dE x y = dist x y) ∧
    tauEp = (inferInstance : TopologicalSpace H) ∧ CompleteSpace H ∧ ¬ TopologicalSpace.SeparableSpace H

theorem prove_claim_11 : claim_11 := by
  refine ⟨fun x y => ?_,ep_eq,metric_complete,metric_nonsep⟩
  obtain ⟨e,s,d⟩ := coord_sup x y
  exact ⟨d.trans e.symm,d.trans s.symm,d⟩

def claim_12 : Prop := ∀ T : Op, Tri T → Cont T →
    (∀ x y z w : H, dE (hat T x y) (hat T z w) ≤ modulus T (max (dE x z) (dE y w))) ∧
    UniformContinuous (Function.uncurry (hat T))

theorem prove_claim_12 : claim_12 := by
  intro T t c
  have h := (strong_hat t c).first
  simp only [hd_formula]
  exact ⟨lifted_est h,lifted_uniform c h⟩

noncomputable def maxR (x y : FReal) : FReal :=
  realizeR (fun a => max (eps x a) (eps y a)) (by
    refine ⟨closedOfLimits (fun _ _ h => max_le_max ((epsClosed x).anti h)
      ((epsClosed y).anti h)) ?_ ?_, ?_,?_⟩
    · rw [(epsClosed x).first, max_eq_left le_top]
    · intro a _
      exact (cutL (epsClosed x) a).max (cutL (epsClosed y) a)
    · intro a h
      exact (max_lt (lt_top_iff_ne_top.mpr (epsFin x h)) (lt_top_iff_ne_top.mpr (epsFin y h))).ne
    · intro a h
      exact ((bot_lt_iff_ne_bot.mpr (epsLow x h)).trans_le (le_max_left _ _)).ne')

theorem maxR_eps (x y : FReal) (a : U) : eps (maxR x y) a = max (eps x a) (eps y a) := by
  rw [maxR,realize_eps]

theorem maxR_lub (x y : FReal) : IsLUB {x,y} (maxR x y) := by
  refine ⟨?_,fun z h => eps_ord.mpr fun a p => ?_⟩
  · rintro _ (rfl|e)
    · exact eps_ord.mpr fun a _ => by rw [maxR_eps];exact le_max_left _ _
    · rw [mem_singleton_iff] at e
      subst e
      exact eps_ord.mpr fun a _ => by rw [maxR_eps];exact le_max_right _ _
  rw [maxR_eps]
  exact max_le (eps_ord.mp (h (show x ∈ ({x,y} : Set FReal) by simp)) a p)
    (eps_ord.mp (h (show y ∈ ({x,y} : Set FReal) by simp)) a p)

noncomputable def delta (x y : H) (a : U) : ℝ :=
  max (max ((y.E a).val-(x.S a).val) ((x.E a).val-(y.S a).val)) 0

noncomputable def Dnum (x y : H) : FReal :=
  maxR (maxR (minusR (asReal y) (asReal x)) (minusR (asReal x) (asReal y))) (constE 0)

theorem d_eps (x y : H) {a : U} (p : ⊥ < a) : eps (Dnum x y) a = (delta x y a : EReal) := by
  rw [Dnum,maxR_eps,maxR_eps,minus_eps _ _ _ p,minus_eps _ _ _ p,real_E _ _ p,real_E _ _ p,
    real_S _ _ p,real_S _ _ p,epsConst _ _ p,delta]
  have m : Monotone ((↑) : ℝ → EReal) := fun _ _ h => EReal.coe_le_coe_iff.mpr h
  simp only [castU,m.map_max,EReal.coe_sub]

noncomputable def D (x y : H) (r : ℝ) := Dnum x y (r:EReal)
noncomputable def Q (x y : H) : U := ⨆ r : ℝ, ⨆ (_ : 0 < r), D x y r

theorem d_cut (x y : H) {a : U} (p : ⊥ < a) (r : ℝ) :
    a ≤ D x y r ↔ r ≤ delta x y a := by
  rw [D,← invGC (Dnum x y).left]
  change (r:EReal) ≤ eps (Dnum x y) a ↔ _
  rw [d_eps _ _ p,EReal.coe_le_coe_iff]

theorem d_formula (x y : H) (r : ℝ) :
    D x y r = ⨆ a, ⨆ (_ : ⊥ < a), ⨆ (_ : r ≤ delta x y a), a := by
  apply le_antisymm
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ D x y r) with e | p
    · exact e.ge.trans bot_le
    exact le_iSup₂_of_le _ p (le_iSup_of_le ((d_cut _ _ p _).mp le_rfl) le_rfl)
  · exact iSup_le fun _ => iSup_le fun p => iSup_le fun k => (d_cut _ _ p _).mpr k

theorem q_formula (x y : H) :
    Q x y = ⨆ a, ⨆ (_ : ⊥ < a), ⨆ (_ : 0 < delta x y a), a := by
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun p => ?_
    rw [d_formula]
    exact iSup_le fun a => iSup_le fun l => iSup_le fun h =>
      le_iSup₂_of_le a l (le_iSup_of_le (p.trans_le h) le_rfl)
  · exact iSup_le fun a => iSup_le fun p => iSup_le fun h =>
      le_iSup₂_of_le (delta x y a) h ((d_cut _ _ p _).mpr le_rfl)

noncomputable def deg (A : Set H) : U :=
  ⨅ x ∈ A, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨅ y, ⨅ (_ : y ∉ A), D x y r

def YingCont (f : H → H) := ∀ A : Set H, deg A ≤ deg (f ⁻¹' A)

theorem small_above {a : U} (p : a < halfU) : a < negU a := by
  have q : a.val < 1/2 := p
  change a.val < 1-a.val
  linarith

theorem small_order (x : H) {a : U} (p : a < halfU) : x.S a ≤ x.E a :=
  iSup_le fun _ => iSup_le fun h => x.anti ((small_above p).trans h).le

theorem gap_lower (v w : H) {a : U} (p : a < halfU) :
    ((v.E a).val-(v.S a).val)/2 ≤ delta w v a := by
  have h : (w.S a).val ≤ (w.E a).val := small_order w p
  exact le_trans (by
    apply le_max_iff.mpr
    by_cases q : (v.E a).val-(w.S a).val ≤ (w.E a).val-(v.S a).val
    · right; linarith
    · left; linarith) (le_max_left _ 0 : max ((v.E a).val-(w.S a).val)
      ((w.E a).val-(v.S a).val) ≤ delta w v a)

theorem open_gap {v : H} {a : U} (p : ⊥ < a) (l : a < halfU) (h : v.S a < v.E a) :
    a ≤ deg {v}ᶜ := by
  let r := ((v.E a).val-(v.S a).val)/2
  have rp : 0 < r := div_pos (sub_pos.mpr (show (v.S a).val < (v.E a).val from h)) (by norm_num)
  refine le_iInf fun w => le_iInf fun _ => le_iSup₂_of_le r rp (le_iInf fun y => le_iInf fun hy => ?_)
  simp only [mem_compl_iff, mem_singleton_iff,not_not] at hy
  rw [hy]
  exact (d_cut w v p r).mpr (gap_lower v w l)

theorem deg_point {x y : H} {A : Set H} (p : x ∈ A) (q : y ∉ A) : deg A ≤ Q x y :=
  iInf₂_le_of_le x p (iSup₂_mono fun _ _ => iInf₂_le_of_le y q le_rfl)

theorem no_ying {f : H → H} {x y : H} {a : U} (p : ⊥ < a) (l : a < halfU)
    (ne : f x ≠ f y) (k : Q x y < a) (g : (f y).S a < (f y).E a) : ¬ YingCont f := by
  intro c
  let A : Set H := {f y}ᶜ
  have xp : x ∈ f ⁻¹' A := ne
  have yp : y ∉ f ⁻¹' A := fun h => h (mem_singleton _)
  exact k.not_ge ((open_gap p l g).trans ((c A).trans (deg_point xp yp)))

def claim_13 : Prop := ∀ a : U, ⊥ < a → a < halfU →
    (∀ v : H, v.S a < v.E a → a ≤ deg {v}ᶜ) ∧
    ∀ (f : H → H) (x y : H), f x ≠ f y → Q x y < a → (f y).S a < (f y).E a → ¬ YingCont f

theorem prove_claim_13 : claim_13 := fun _ p l => ⟨fun _ => open_gap p l,fun _ _ _ => no_ying p l⟩

def IsSharp (x : H) := ∃ r, x = sharp r

theorem small_constant {x : H} (h : ∀ a, ⊥ < a → a < halfU → x.E a = x.S a)
    {u v : U} (hu : ⊥ < u) (hv : v < ⊤) : x.E u ≤ x.E v := by
  have m : ⊥ < min (min u (negU v)) halfU := lt_min (lt_min hu (npos.mpr hv)) half_pos
  obtain ⟨a,p,q⟩ := exists_between m
  obtain ⟨l,a'⟩ := lt_min_iff.mp q
  obtain ⟨b,c⟩ := lt_min_iff.mp l
  have va := ltn.mp c
  exact (x.anti b.le).trans ((h a p a').le.trans (iSup_le fun _ => iSup_le fun t =>
    x.anti (va.trans t).le))

theorem sharp_gap (x : H) : IsSharp x ↔ ∀ a, ⊥ < a → a < halfU → x.E a = x.S a := by
  constructor
  · rintro ⟨r,rfl⟩ a p _
    rw [sharpE _ p,sharpS _ p]
  · intro h
    refine ⟨x.E ⊤, extH fun a p => ?_⟩
    rw [sharpE _ p]
    refine le_antisymm ?_ (x.anti le_top)
    conv_rhs => rw [x.closed ⊤]
    exact le_iInf fun _ => le_iInf fun k => small_constant h p k

theorem has_width {x : H} (h : ¬ IsSharp x) : ∃ a, ⊥ < a ∧ a < halfU ∧ x.S a < x.E a := by
  rw [sharp_gap] at h
  push Not at h
  obtain ⟨a,p,q,k⟩ := h
  exact ⟨a,p,q,lt_of_le_of_ne (small_order x q) (Ne.symm k)⟩

def claim_14 : Prop := ∀ x : H, (IsSharp x ↔ ∀ a, ⊥ < a → a < halfU → x.E a = x.S a) ∧
    (¬ IsSharp x → ∃ a, ⊥ < a ∧ a < halfU ∧ x.S a < x.E a)

theorem prove_claim_14 : claim_14 := fun x => ⟨sharp_gap x,has_width⟩

noncomputable def transH (z x : H) := prodH x z

theorem scale_E (x : H) (c : U) {a : U} (p : ⊥ < a) :
    ((transH (sharp c) x).E a).val = c.val * (x.E a).val := by
  rw [transH,prod_first _ _ _ p,sharpE _ p]; exact mul_comm _ _

theorem scale_S (x : H) (c : U) {a : U} (p : ⊥ < a) :
    ((transH (sharp c) x).S a).val = c.val * (x.S a).val := by
  rw [transH,prod_second _ _ _ p,sharpS _ p]; exact mul_comm _ _

theorem scale_delta (x y : H) (c : U) {a : U} (p : ⊥ < a) :
    delta (transH (sharp c) x) (transH (sharp c) y) a = c.val * delta x y a := by
  rw [delta,delta,scale_E _ _ p,scale_E _ _ p,scale_S _ _ p,scale_S _ _ p,
    ← mul_sub,← mul_sub, mul_max_of_nonneg _ _ c.property.1,mul_zero,
    mul_max_of_nonneg _ _ c.property.1]

theorem scale_D (x y : H) {c : U} (h : ⊥ < c) (r : ℝ) :
    D (transH (sharp c) x) (transH (sharp c) y) r = D x y (r/c.val) := by
  apply eq_of_forall_le_iff
  intro a
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
  · simp [← e]
  rw [d_cut _ _ p,d_cut _ _ p,scale_delta _ _ _ p,div_le_iff₀ (show 0 < c.val from h),mul_comm]

theorem ying_sharp (c : U) : YingCont (transH (sharp c)) := by
  intro A
  refine le_iInf fun x => le_iInf fun hx => ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ c) with l|p
  · refine le_iSup₂_of_le 1 zero_lt_one (le_iInf fun y => le_iInf fun hy => ?_)
    have eq (w : H) : transH (sharp c) w = ⊥ := by
      rw [transH,← l,sharp_bot,prove_claim_4.1.zero']
    exact False.elim (hy (show transH (sharp c) y ∈ A by
      rw [eq,← eq x];exact hx))
  have h : 0 < c.val := p
  refine iInf₂_le_of_le (transH (sharp c) x) hx (iSup_le fun r => iSup_le fun hr =>
    le_iSup₂_of_le (r/c.val) (div_pos hr h) ?_)
  refine le_iInf fun y => le_iInf fun hy => iInf₂_le_of_le (transH (sharp c) y) hy ?_
  rw [scale_D x y p]

noncomputable def twoLevel (q r s : U) (h : s ≤ r) : H :=
  ⟨pad (fun a => if a ≤ q then r else s), by
    apply make_end
    constructor
    · intro a b _ k
      by_cases l : a ≤ q
      · simp only [l,↓reduceIte]
        split <;> first | exact h | exact le_rfl
      · have k' : ¬ b ≤ q := fun e => l (k.trans e)
        simp [l,k']
    · intro a p
      by_cases l : a ≤ q
      · simp only [l,↓reduceIte]
        obtain ⟨b,hb,ba⟩ := exists_between p
        exact le_antisymm (le_iInf fun _ => le_iInf fun _ => le_iInf fun z =>
          (ite_eq_left (z.le.trans l)).ge) (iInf₂_le_of_le b hb
            (iInf_le_of_le ba (ite_eq_left (ba.le.trans l)).le))
      · have k := lt_of_not_ge l
        obtain ⟨b,hb,ba⟩ := exists_between k
        simp only [l,↓reduceIte]
        refine le_antisymm (le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => ?_)
          (iInf₂_le_of_le b (bot_lt_of_lt hb) (iInf_le_of_le ba (ite_eq_right hb.not_ge).le))
        split <;> first | exact h | exact le_rfl⟩

theorem twoE {q r s a : U} {h : s ≤ r} (p : ⊥ < a) :
    (twoLevel q r s h).E a = if a ≤ q then r else s :=
  pad_pos (fun b => if b ≤ q then r else s) p

theorem twoS {q r s a : U} {h : s ≤ r} (p : ⊥ < a) :
    (twoLevel q r s h).S a = if a ≤ negU q then s else r := by
  by_cases k : a ≤ negU q
  · rw [ite_eq_left k]
    refine le_antisymm (iSup_le fun b => iSup_le fun l => ?_)
      (le_iSup₂_of_le ⊤ (nsmall.mpr p) ?_)
    · rw [twoE (bot_lt_of_lt l),ite_eq_right ((len.mp k).trans_lt l).not_ge]
    · rw [twoE bot_lt_top];split <;> first | exact h | exact le_rfl
  · have qa := nlt.mp (lt_of_not_ge k)
    rw [ite_eq_right k]
    refine le_antisymm (iSup_le fun b => iSup_le fun l => ?_)
      (le_iSup₂_of_le q qa ?_)
    · rw [twoE (bot_lt_of_lt l)];split <;> first | exact h | exact le_rfl
    · rw [twoE (bot_lt_of_lt qa),ite_eq_left le_rfl]

theorem two_delta {q c d r a : U} (hq : q < halfU) (h : c < d) (k : d < r) (p : ⊥ < a) :
    0 < delta (twoLevel q r c (h.trans k).le) (twoLevel q d c h.le) a ↔ a ≤ q := by
  rw [delta,twoE p,twoE p,twoS p,twoS p]
  have dc : c.val < d.val := h
  have rd : d.val < r.val := k
  by_cases l : a ≤ q
  · have v := l.trans (small_above hq).le
    simp only [l,v,↓reduceIte]
    exact ⟨fun _ => trivial,fun _ => lt_max_of_lt_left (lt_max_of_lt_left (sub_pos.mpr dc))⟩
  · simp only [l,↓reduceIte]
    split <;> simp only [lt_max_iff] <;> constructor <;> intro e <;> first | contradiction | grind

theorem two_Q {q c d r : U} (qp : ⊥ < q) (hq : q < halfU) (h : c < d) (k : d < r) :
    Q (twoLevel q r c (h.trans k).le) (twoLevel q d c h.le) = q := by
  rw [q_formula]
  exact le_antisymm (iSup_le fun _ => iSup_le fun p => iSup_le fun l => (two_delta hq h k p).mp l)
    (le_iSup₂_of_le q qp (le_iSup_of_le ((two_delta hq h k qp).mpr le_rfl) le_rfl))

theorem disrupt {z : H} {a q c d r : U} (p : ⊥ < q) (l : q < a) (m : a < halfU)
    (w : z.S a < z.E a) (pc : ⊥ < c) (cd : c < d) (dr : d < r) :
    let x := twoLevel q r c (cd.trans dr).le
    let y := twoLevel q d c cd.le
    transH z x ≠ transH z y ∧
    (transH z y).S a < (transH z y).E a ∧
    delta (transH z x) (transH z y) a = c.val * ((z.E a).val-(z.S a).val) ∧
    a ≤ Q (transH z x) (transH z y) := by
  dsimp only
  have qa := p.trans l
  have an : a ≤ negU q := (small_above m).le.trans (nrev.mpr l.le)
  have k : c.val*(z.S a).val < c.val*(z.E a).val :=
    mul_lt_mul_of_pos_left (show (z.S a).val < (z.E a).val from w) (show 0 < c.val from pc)
  have v := sub_pos.mpr k
  have w' : ∀ {b : U} {h : c ≤ b}, ((transH z (twoLevel q b c h)).E a).val = c.val * (z.E a).val ∧
      ((transH z (twoLevel q b c h)).S a).val = c.val * (z.S a).val := by
    intro b h
    rw [transH,prod_first _ _ _ qa,prod_second _ _ _ qa,twoE qa,twoS qa,
      ite_eq_right l.not_ge,ite_eq_left an]
    exact ⟨rfl,rfl⟩
  have dlt : delta (transH z (twoLevel q r c (cd.trans dr).le))
        (transH z (twoLevel q d c cd.le)) a = c.val * ((z.E a).val-(z.S a).val) := by
    rw [delta,(w' (h:=cd.le)).1,(w' (h:=cd.le)).2,(w' (h:=(cd.trans dr).le)).1,
      (w' (h:=(cd.trans dr).le)).2,max_self,max_eq_left v.le,mul_sub]
  refine ⟨?_,?_,dlt,?_⟩
  · intro e
    have f := congrArg (fun x => (H.E x q).val) e
    change ((prodH _ z).E q).val = ((prodH _ z).E q).val at f
    rw [prod_first _ _ _ p,prod_first _ _ _ p,twoE p,twoE p,ite_eq_left le_rfl,ite_eq_left le_rfl] at f
    have pos : 0 < (z.E q).val := (bot_lt_of_lt w).trans_le (z.anti l.le)
    exact (mul_lt_mul_of_pos_right (show d.val < r.val from dr) pos).ne' f
  · change ((transH z _).S a).val < ((transH z _).E a).val
    rw [(w' (h:=cd.le)).1,(w' (h:=cd.le)).2];exact k
  · rw [q_formula]
    refine le_iSup₂_of_le a qa (le_iSup_of_le ?_ le_rfl)
    rw [dlt,mul_sub]
    exact v

def claim_15 : Prop := ∀ z, YingCont (transH z) ↔ IsSharp z

theorem prove_claim_15 : claim_15 := by
  intro z
  constructor
  · intro h
    by_contra k
    obtain ⟨a,pa,l,w⟩ := has_width k
    obtain ⟨q,pq,qa⟩ := exists_between pa
    obtain ⟨c,pc,cd⟩ := exists_between half_pos
    obtain ⟨ne,wd,_,_⟩ := disrupt pq qa l w pc cd half_lt
    exact no_ying pa l ne ((two_Q pq (qa.trans l) cd half_lt).trans_lt qa) wd h
  · rintro ⟨c,rfl⟩
    exact ying_sharp c

noncomputable def negH (x : H) : H :=
  ⟨fun a => negU (x.S a), closedOfLimits (fun _ _ h => nrev.mpr (x.mono h))
    (by rw [x.zeroS,nBot]) (fun a _ => neg_cont.continuousAt.tendsto.comp (secToLeft x.E a))⟩

theorem neg_E (x : H) (a : U) : (negH x).E a = negU (x.S a) := rfl

theorem neg_S (x : H) (a : U) : (negH x).S a = negU (x.E a) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with h|h
  · rw [← h, H.zeroE, H.zeroS, nTop]
  have := nhdsGT_neBot_of_exists_gt ⟨_,nsmall.mpr h⟩
  exact tendsto_nhds_unique (rightToSec (negH x).closed a)
    (neg_cont.continuousAt.tendsto.comp (secToRight x.closed a))

theorem neg_inv (x : H) : negH (negH x) = x :=
  extH fun a _ => by rw [neg_E,neg_S,nInv]

theorem neg_anti {x y : H} (h : x ≤ y) : negH y ≤ negH x :=
  hle.mpr fun a p => by rw [neg_E,neg_E,nrev]; exact hsle.mp h a p

theorem neg_sharp (r : U) : negH (sharp r) = sharp (negU r) :=
  extH fun _ p => by rw [neg_E,sharpS _ p,sharpE _ p]

theorem seq_second {W : HOp} {T : Op} (t : Tri T) (e : SecondLaw W T) : UpSeq T := by
  intro u v r s m k l d
  obtain ⟨p,h⟩ := getScale
  let x := negH (stairs p (negU ∘ u))
  let y := negH (stairs p (negU ∘ v))
  have su : Antitone (negU ∘ u) := fun _ _ j => nrev.mpr (m j)
  have sv : Antitone (negU ∘ v) := fun _ _ j => nrev.mpr (k j)
  have le : x.S ⊤ = r := by
    rw [show x = negH (stairs p (negU ∘ u)) by rfl, neg_S,stairs_last h su
      (neg_cont.continuousAt.tendsto.comp l),nInv]
  have ri : y.S ⊤ = s := by
    rw [show y = negH (stairs p (negU ∘ v)) by rfl, neg_S,stairs_last h sv
      (neg_cont.continuousAt.tendsto.comp d),nInv]
  have co := (secToLeft (W x y).E ⊤).comp (toward h)
  have mono : Monotone (fun i => T (u i) (v i)) := fun _ _ i => t.mono (m i) (k i)
  have e' := e x y ⊤ bot_lt_top
  rw [le,ri] at e'
  rw [← e']
  exact tendsto_nhds_unique co ((tendsto_atTop_iSup mono).congr' (Eventually.of_forall fun n => by
    change T (u n) (v n) = (W x y).S (p n)
    rw [e x y _ (h.pos n)]
    simp only [x,y,neg_S,stairs_hit h su,stairs_hit h sv,Function.comp_apply,nInv]))

noncomputable def lowTail (u : ℕ → U) (n : ℕ) := ⨅ i, ⨅ (_ : n ≤ i), u i
noncomputable def highTail (u : ℕ → U) (n : ℕ) := ⨆ i, ⨆ (_ : n ≤ i), u i

theorem low_mono (u : ℕ → U) : Monotone (lowTail u) :=
  fun _ _ h => le_iInf fun i => le_iInf fun q => iInf₂_le_of_le i (h.trans q) le_rfl

theorem high_anti (u : ℕ → U) : Antitone (highTail u) :=
  fun _ _ h => iSup_le fun i => iSup_le fun q => le_iSup₂_of_le i (h.trans q) le_rfl

theorem low_lim {u : ℕ → U} {a : U} (l : Tendsto u atTop (𝓝 a)) :
    Tendsto (lowTail u) atTop (𝓝 a) := by
  have e := l.liminf_eq
  rw [liminf_eq_iSup_iInf_of_nat] at e
  rw [← e]
  exact tendsto_atTop_iSup (low_mono u)

theorem high_lim {u : ℕ → U} {a : U} (l : Tendsto u atTop (𝓝 a)) :
    Tendsto (highTail u) atTop (𝓝 a) := by
  have e := l.limsup_eq
  rw [limsup_eq_iInf_iSup_of_nat] at e
  rw [← e]
  exact tendsto_atTop_iInf (high_anti u)

theorem seq_cont {T : Op} (t : Tri T) (d : DownSeq T) (a : UpSeq T) : Cont T := by
  apply continuous_iff_seqContinuous.mpr
  intro w z e
  let u : ℕ → U := fun n => (w n).1
  let v : ℕ → U := fun n => (w n).2
  have eu : Tendsto u atTop (𝓝 z.1) := continuous_fst.continuousAt.tendsto.comp e
  have ev : Tendsto v atTop (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp e
  have lower : Tendsto (fun n => T (lowTail u n) (lowTail v n)) atTop (𝓝 (T z.1 z.2)) := by
    rw [a _ _ _ _ (low_mono u) (low_mono v) (low_lim eu) (low_lim ev)]
    exact tendsto_atTop_iSup (fun _ _ h => t.mono (low_mono _ h) (low_mono _ h))
  have upper : Tendsto (fun n => T (highTail u n) (highTail v n)) atTop (𝓝 (T z.1 z.2)) := by
    rw [d _ _ _ _ (high_anti u) (high_anti v) (high_lim eu) (high_lim ev)]
    exact tendsto_atTop_iInf (fun _ _ h => t.mono (high_anti _ h) (high_anti _ h))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
    (fun i => t.mono (iInf₂_le_of_le i le_rfl le_rfl) (iInf₂_le_of_le i le_rfl le_rfl))
    (fun i => t.mono (le_iSup₂_of_le i le_rfl le_rfl) (le_iSup₂_of_le i le_rfl le_rfl))

theorem strong_cont {W : HOp} {T : Op} (t : Tri T) (h : Strong W T) : Cont T :=
  seq_cont t (seq_weak t h.first) (seq_second t h.second)

def LocalAt (W : HOp) (F G : U → Op) : Prop :=
  ∀ x y a, ⊥ < a →
    (W x y).E a = F a (x.E a) (y.E a) ∧ (W x y).S a = G a (x.S a) (y.S a)

def LocalEnds (W : HOp) := ∃ F G, LocalAt W F G
def FixSharp (W : HOp) := ∀ r s, IsSharp (W (sharp r) (sharp s))

def claim_16 : Prop := ∀ (W : HOp) (F G : U → Op) (T : Op), Tri W → LocalAt W F G →
    Tri T → Compatible W T →
    (∀ a, ⊥ < a → ∀ r s, F a r s = T r s ∧ G a r s = T r s) ∧ FirstLaw W T ∧ SecondLaw W T

theorem prove_claim_16 : claim_16 := by
  intro W F G T _ h _ k
  have p : ∀ a, ⊥ < a → ∀ r s, F a r s = T r s ∧ G a r s = T r s := by
    intro a ha r s
    have q := h (sharp r) (sharp s) a ha
    rw [k,sharpE _ ha,sharpE _ ha,sharpE _ ha,sharpS _ ha,sharpS _ ha,sharpS _ ha] at q
    exact ⟨q.1.symm,q.2.symm⟩
  exact ⟨p,fun x y a ha => (h x y a ha).1.trans (p _ ha _ _).1,
    fun x y a ha => (h x y a ha).2.trans (p _ ha _ _).2⟩

theorem restrict_tri {W : HOp} {T : Op} (h : Tri W) (k : Compatible W T) : Tri T := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro r
    apply sharp_inj; rw [← k,sharp_top,h.one]
  · intro r s
    apply sharp_inj; rw [← k,← k,h.comm]
  · intro r s p q l m
    rw [← sharp_le,← k,← k];exact h.mono (sharp_le.mpr l) (sharp_le.mpr m)
  · intro r s u
    apply sharp_inj;rw [← k,← k,← k,← k,h.assoc]

theorem compat_unique {W : HOp} {T R : Op} (p : Compatible W T) (q : Compatible W R) : T = R :=
  funext fun r => funext fun s => sharp_inj ((p r s).symm.trans (q r s))

theorem local_of_strong {W : HOp} {T : Op} (h : Strong W T) : LocalEnds W ∧ FixSharp W :=
  ⟨⟨fun _ => T,fun _ => T,fun x y a p => ⟨h.first x y a p,h.second x y a p⟩⟩,
    fun r s => ⟨_,h.compat r s⟩⟩

theorem classify {W : HOp} (h : Tri W) (l : LocalEnds W) (q : FixSharp W) :
    ∃! T : Op, Tri T ∧ Cont T ∧ W = hat T := by
  obtain ⟨F,G,k⟩ := l
  choose T ht using q
  have comp : Compatible W T := ht
  have t := restrict_tri h comp
  obtain ⟨_,p,r⟩ := prove_claim_16 W F G T h k t comp
  have c := strong_cont t (show Strong W T from ⟨⟨h,comp,p⟩,r⟩)
  refine ⟨T,⟨t,c,first_unique p (strong_hat t c).first⟩,?_⟩
  rintro R ⟨u,d,e⟩
  exact compat_unique (T:=R) (by rw [e]; exact (strong_hat u d).compat) comp

def ScalarClass (T : Op) := Tri T ∧ Cont T
def LiftClass (W : HOp) := Tri W ∧ LocalEnds W ∧ FixSharp W

theorem hat_class {T : Op} (t : ScalarClass T) : LiftClass (hat T) :=
  ⟨(strong_hat t.1 t.2).tri,local_of_strong (strong_hat t.1 t.2)⟩

noncomputable def classes (T : {T : Op // ScalarClass T}) : {W : HOp // LiftClass W} :=
  ⟨hat T.val,hat_class T.property⟩

def claim_17 : Prop :=
    (∀ W, Tri W → LocalEnds W → FixSharp W → ∃! T : Op, Tri T ∧ Cont T ∧ W = hat T) ∧
    (∀ T : Op, Tri T → Cont T → Strong (hat T) T ∧ LiftClass (hat T)) ∧
    Function.Bijective classes

theorem prove_claim_17 : claim_17 := by
  refine ⟨fun _ => classify, fun _ t c => ⟨strong_hat t c,hat_class ⟨t,c⟩⟩,?_,?_⟩
  · rintro ⟨T,t,c⟩ ⟨R,r,d⟩ e
    have he : hat T = hat R := congrArg Subtype.val e
    apply Subtype.ext
    exact compat_unique (strong_hat t c).compat (by rw [he]; exact (strong_hat r d).compat)
  · rintro ⟨W,h,l,q⟩
    obtain ⟨T,⟨t,c,e⟩,_⟩ := classify h l q
    exact ⟨⟨T,t,c⟩,Subtype.ext e.symm⟩

def claim_18 : Prop := Nonempty (CompleteLattice H) ∧
    (∀ (ι : Type) [Nonempty ι] (p : ι → H) (a : U), ⊥ < a →
      (⨅ i, p i).E a = (⨅ i, (p i).E a) ∧ (⨆ i, p i).E a =
        ⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), ⨆ i, (p i).E b) ∧
    sInf (∅ : Set H) = sharp ⊤ ∧ sSup (∅ : Set H) = sharp ⊥

theorem prove_claim_18 : claim_18 :=
  ⟨⟨inferInstance⟩, fun _ _ p a _ => ⟨iinf_E p a,upperH p a⟩,
    sInf_empty.trans sharp_top.symm, sSup_empty.trans sharp_bot.symm⟩

def Joins {X : Type} [CompleteLattice X] (W : X → X → X) :=
  ∀ (x : X) (ι : Type) (f : ι → X), W x (⨆ i, f i) = ⨆ i, W x (f i)

def Residual {X : Type} [Preorder X] (W R : X → X → X) :=
  ∀ x, GaloisConnection (W x) (R x)

noncomputable def adjVal {X : Type} [CompleteLattice X] (W : X → X → X) (x z : X) :=
  sSup {y | W x y ≤ z}

theorem residual_joins {X : Type} [CompleteLattice X] {W R : X → X → X}
    (h : Residual W R) : Joins W :=
  fun x _ _ => (h x).l_iSup

theorem residual_sup {X : Type} [CompleteLattice X] {W R : X → X → X} (h : Residual W R) :
    R = adjVal W := by
  funext x z
  exact le_antisymm (le_sSup (show R x z ∈ {y | W x y ≤ z} from (h x _ _).mpr le_rfl))
    (sSup_le fun _ k => (h x _ _).mp k)

theorem joins_res {X : Type} [CompleteLattice X] {W : X → X → X} (t : Tri W) (h : Joins W) :
    Residual W (adjVal W) := by
  intro x y z
  let A := {u | W x u ≤ z}
  refine ⟨fun p => le_sSup (s:=A) p,fun p => (t.mono le_rfl p).trans ?_⟩
  change W x (sSup A) ≤ z
  rw [sSup_eq_iSup',h]
  exact iSup_le fun i => i.property

theorem sharp_sup {ι : Type} (p : ι → U) : (⨆ i, sharp (p i)) = sharp (⨆ i,p i) := by
  refine le_antisymm (iSup_le fun i => sharp_le.mpr (le_iSup p i)) (hle.mpr fun a h => ?_)
  rw [sharpE _ h]
  exact iSup_le fun i => (sharpE (p i) h).ge.trans (hle.mp (le_iSup (fun j => sharp (p j)) i) a h)

theorem joins_scalar {W : HOp} {T : Op} (k : Compatible W T) (h : Joins W) : Joins T := by
  intro r ι p
  apply sharp_inj
  rw [← k,← sharp_sup, h, ← sharp_sup]
  exact iSup_congr fun _ => k _ _

theorem seq_of_joins {T : Op} (t : Tri T) (h : Joins T) : UpSeq T := by
  intro u v r s m k p q
  have e := tendsto_nhds_unique p (tendsto_atTop_iSup m)
  have d := tendsto_nhds_unique q (tendsto_atTop_iSup k)
  rw [e,d,h]
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · rw [t.comm,h]
    refine iSup_le fun j => le_iSup_of_le (max i j) ?_
    rw [t.comm]
    exact t.mono (m (le_max_right i j)) (k (le_max_left i j))
  · exact iSup_mono fun i => t.mono (le_iSup u i) le_rfl

theorem scalar_res {T : Op} (t : Tri T) (c : LC T) : Residual T (adjVal T) :=
  joins_res t fun x _ p => lc_sup' t c p x

theorem scalar_max {T : Op} (t : Tri T) (c : LC T) (u v : U) :
    IsGreatest {w | T u w ≤ v} (adjVal T u v) :=
  ⟨(scalar_res t c u _ v).mpr le_rfl,fun _ h => (scalar_res t c u _ v).mp h⟩

noncomputable def envelope (T : Op) (x z : H) : H :=
  ⟨leftV (pad (fun a => adjVal T (x.E a) (z.E a))), leftClosed _⟩

theorem envelope_E (T : Op) (x z : H) (a : U) :
    (envelope T x z).E a = ⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), adjVal T (x.E b) (z.E b) := by
  refine le_antisymm (le_iInf fun b => le_iInf fun p => le_iInf fun l =>
    iInf₂_le_of_le b l (pad_pos _ p).le) (le_iInf fun b => le_iInf fun l => ?_)
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ b) with q|q
  · simp [← q,pad]
  rw [pad_pos _ q]
  exact iInf₂_le_of_le b q (iInf_le_of_le l le_rfl)

theorem feasible {T : Op} (t : Tri T) (c : Cont T) (x z : H) {a : U} (p : ⊥ < a) :
    T (x.E a) ((envelope T x z).E a) ≤ z.E a := by
  have := nhdsLT_neBot_of_exists_lt ⟨_,p⟩
  have v : Tendsto (fun b => T (x.E b) ((envelope T x z).E a)) (𝓝[<] a)
      (𝓝 (T (x.E a) ((envelope T x z).E a))) :=
    c.continuousAt.tendsto.comp ((cutL x.closed a).prodMk_nhds tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto v (cutL z.closed a)
  filter_upwards [Ioo_mem_nhdsLT p] with b hb
  apply (scalar_res t c.left _ _ _).mpr
  rw [envelope_E]
  exact iInf₂_le_of_le b hb.1 (iInf_le_of_le hb.2 le_rfl)

theorem lifted_res {T : Op} {W : HOp} (t : Tri T) (c : Cont T) (e : FirstLaw W T) :
    Residual W (envelope T) := by
  intro x y z
  constructor
  · intro h
    refine hle.mpr fun a _ => ?_
    rw [envelope_E]
    refine le_iInf fun b => le_iInf fun p => le_iInf fun l => (y.anti l.le).trans ?_
    exact (scalar_res t c.left _ _ _).mp ((e x y b p).ge.trans (hle.mp h b p))
  · intro h
    refine hle.mpr fun a p => ?_
    rw [e _ _ _ p]
    exact (t.mono le_rfl (hle.mp h a p)).trans (feasible t c x z p)

def claim_19 : Prop := ∀ (T : Op) (W : HOp), Tri T → Weak W T →
    (Cont T ↔ Joins W) ∧ (Joins W ↔ ∃ R, Residual W R) ∧
    (Cont T → (∀ u v, IsGreatest {w | T u w ≤ v} (adjVal T u v)) ∧
      Residual W (adjVal W) ∧ ∀ (x z : H) (a : U), ⊥ < a →
        (adjVal W x z).E a = ⨅ b, ⨅ (_ : ⊥ < b), ⨅ (_ : b < a), adjVal T (x.E b) (z.E b)) ∧
    (Strong W T → Tri W ∧ Residual W (adjVal W))

theorem prove_claim_19 : claim_19 := by
  intro T W t h
  have a : Cont T → Joins W := fun c => residual_joins (lifted_res t c h.first)
  have b : Joins W → Cont T := fun k => seq_cont t (seq_weak t h.first)
    (seq_of_joins t (joins_scalar h.compat k))
  refine ⟨⟨a,b⟩,⟨fun k => ⟨_,joins_res h.tri k⟩,fun ⟨_,k⟩ => residual_joins k⟩,
    fun c => ⟨scalar_max t c.left,joins_res h.tri (a c),?_⟩,
    fun k => ⟨h.tri,joins_res h.tri (a (strong_cont t k))⟩⟩
  intro x z u _
  rw [← residual_sup (lifted_res t c h.first),envelope_E]

theorem join_E (x y : H) (a : U) : (x ⊔ y).E a = max (x.E a) (y.E a) := by
  let v : H := ⟨fun b => max (x.E b) (y.E b),closedOfLimits
    (fun _ _ k => max_le_max (x.anti k) (y.anti k)) (by simp [H.zeroE])
    (fun b _ => (cutL x.closed b).max (cutL y.closed b))⟩
  have k : x ⊔ y ≤ v := sup_le (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)
  exact le_antisymm (k a) (max_le ((show x ≤ x ⊔ y from le_sup_left) a)
    ((show y ≤ x ⊔ y from le_sup_right) a))

theorem box_adj {W : HOp} {T : Op} (t : Tri T) (e : FirstLaw W T) (p : U) (z : H) :
    adjVal W (box p) z = z ⊔ sharp (z.E p) := by
  refine le_antisymm (sSup_le fun y h => hle.mpr fun a ha => ?_) (le_sSup ?_)
  · change W (box p) y ≤ z at h
    rw [join_E,sharpE _ ha]
    by_cases l : a ≤ p
    · have k := hle.mp h a ha
      rw [e _ _ _ ha,boxE,ite_eq_left l,t.unit] at k
      exact le_max_of_le_left k
    · apply le_max_of_le_right
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ p) with b|b
      · rw [← b,H.zeroE];exact le_top
      have k := hle.mp h p b
      rw [e _ _ _ b,boxE,ite_eq_left le_rfl,t.unit] at k
      exact (y.anti (le_of_not_ge l)).trans k
  · change W (box p) (z ⊔ sharp (z.E p)) ≤ z
    refine hle.mpr fun a ha => ?_
    rw [e _ _ _ ha, boxE, join_E, sharpE _ ha]
    split
    · rename_i l
      rw [t.unit,max_eq_left (z.anti l)]
    · rw [t.zero];exact bot_le

def claim_20 : Prop := ∀ (T : Op), Tri T → Cont T → ∀ p q,
    adjVal (hat T) (box p) (box q) = if p ≤ q then ⊤ else box q

theorem prove_claim_20 : claim_20 := by
  intro T t c p q
  rw [box_adj t (strong_hat t c).first,boxE]
  split <;> simp [sharp_top,sharp_bot]

theorem box_mul {W : HOp} {T : Op} (t : Tri T) (e : FirstLaw W T) (p q : U) :
    W (box p) (box q) = box (min p q) := by
  refine extH fun a h => ?_
  rw [e _ _ _ h,boxE,boxE,boxE]
  simp only [le_min_iff]
  by_cases l : a ≤ p
  · simp [l,t.unit]
  · simp [l,t.zero]

def claim_21 : Prop := ∀ (T : Op) (W : HOp), Tri T → Cont T → Strong W T →
    ∀ p q, W (box p) (box q) = box (min p q)

theorem prove_claim_21 : claim_21 := fun _ _ t _ h => box_mul t h.first

theorem neg_bound {T : Op} (t : Tri T) (c : LC T) {r : U} (h : ⊥ < r) :
    adjVal T r ⊥ < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro e
  have l : T r (adjVal T r ⊥) ≤ ⊥ := (scalar_max t c r ⊥).1
  rw [e,t.one] at l
  exact h.not_ge l

theorem sharp_box_adj {W : HOp} {T : Op} (t : Tri T) (c : LC T) (e : FirstLaw W T) (r q : U) :
    adjVal W (sharp r) (box q) = twoLevel q ⊤ (adjVal T r ⊥) le_top := by
  refine le_antisymm (sSup_le fun y h => hle.mpr fun a ha => ?_) (le_sSup ?_)
  · rw [twoE ha]
    split
    · exact le_top
    · rename_i l
      have k := hle.mp (show W (sharp r) y ≤ box q from h) a ha
      rw [e _ _ _ ha,sharpE _ ha,boxE,ite_eq_right l] at k
      exact (scalar_res t c _ _ _).mp k
  · change W (sharp r) (twoLevel q ⊤ (adjVal T r ⊥) le_top) ≤ box q
    refine hle.mpr fun a ha => ?_
    rw [e _ _ _ ha,sharpE _ ha,boxE,twoE ha]
    split
    · exact le_top
    · exact (scalar_max t c r ⊥).1

theorem box_sharp_adj {W : HOp} {T : Op} (t : Tri T) (e : FirstLaw W T)
    (r : U) {q : U} (hq : ⊥ < q) : adjVal W (box q) (sharp r) = sharp r := by
  rw [box_adj t e,sharpE _ hq,sup_idem]

def Prelinear (W : HOp) := ∀ x z, adjVal W x z ⊔ adjVal W z x = ⊤

def claim_22 : Prop := ∀ (T : Op), Tri T → Cont T →
    (∃ x z, adjVal (hat T) x z ⊔ adjVal (hat T) z x ≠ ⊤) ∧ ¬ Prelinear (hat T) ∧
    ∀ (r q : U), ⊥ < r → r < ⊤ → ⊥ < q → q < ⊤ →
      adjVal (hat T) (sharp r) (box q) ⊔ adjVal (hat T) (box q) (sharp r) ≠ ⊤

theorem prove_claim_22 : claim_22 := by
  intro T t c
  have v : ∀ (r q : U), ⊥ < r → r < ⊤ → ⊥ < q → q < ⊤ →
      adjVal (hat T) (sharp r) (box q) ⊔ adjVal (hat T) (box q) (sharp r) ≠ ⊤ := by
    intro r q hr hr' hq hq' f
    have e := (strong_hat t c).first
    have h := congrArg (fun x : H => x.E ⊤) f
    rw [join_E,sharp_box_adj t c.left e,box_sharp_adj t e _ hq,twoE bot_lt_top,
      ite_eq_right hq'.not_ge,sharpE _ bot_lt_top,top_E] at h
    exact (max_lt (neg_bound t c.left hr) hr').ne h
  have u := v halfU halfU half_pos half_lt half_pos half_lt
  exact ⟨⟨_,_,u⟩,fun h => u (h _ _),v⟩

def Idems {X : Type} (W : X → X → X) := {x | W x x = x}

theorem idem_iff {W : HOp} {T : Op} (e : FirstLaw W T) (x : H) :
    W x x = x ↔ ∀ a, ⊥ < a → T (x.E a) (x.E a) = x.E a := by
  exact ⟨fun k a p => (e x x a p).symm.trans (congrArg (fun z : H => z.E a) k),
    fun k => extH fun a p => (e x x a p).trans (k a p)⟩

def claim_23 : Prop := ∀ (T : Op), Tri T → Cont T → ∀ x : H,
    hat T x x = x ↔ x.E '' Ioi ⊥ ⊆ Idems T

theorem prove_claim_23 : claim_23 := by
  intro T t c x
  rw [idem_iff (strong_hat t c).first]
  exact ⟨fun h _ ⟨a,k,e⟩ => e ▸ h a k, fun h a p => h ⟨a,p,rfl⟩⟩

noncomputable def capH (x : H) := sSup {a | ⊥ < a ∧ x.E a = ⊤}

theorem cap_rep (x : H) : capH x = representU x ⊤ := by
  apply le_antisymm
  · exact sSup_le fun a h => (repGC x ⊤ a).mpr h.2.ge
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ representU x ⊤) with h|h
  · exact h ▸ (show ⊥ ≤ capH x from bot_le)
  exact le_sSup (s:={a | ⊥ < a ∧ x.E a = ⊤})
    ⟨h,top_unique ((repGC x ⊤ _).mp le_rfl)⟩

theorem cap_iff (x : H) {a : U} : a ≤ capH x ↔ x.E a = ⊤ := by
  rw [cap_rep, repGC,top_le_iff]

theorem cap_lt (x : H) {a : U} : capH x < a ↔ x.E a < ⊤ := by
  rw [lt_iff_not_ge,cap_iff,lt_top_iff_ne_top]

theorem bool_box (x : H) (e : ∀ a, ⊥ < a → x.E a = ⊥ ∨ x.E a = ⊤) :
    x = box (capH x) := by
  refine extH fun a ha => ?_
  rw [boxE]
  split
  · exact (cap_iff x).mp ‹_›
  · exact (e a ha).resolve_right (fun v => ‹¬ a ≤ capH x› ((cap_iff x).mpr v))

theorem prod_id (r : U) : prodU r r = r ↔ r = ⊥ ∨ r = ⊤ := by
  constructor
  · intro e
    have p : r.val * r.val = r.val := congrArg Subtype.val e
    by_cases z : r.val = 0
    · exact Or.inl (Subtype.ext z)
    exact Or.inr (Subtype.ext ((mul_eq_left₀ z).mp p))
  rintro (rfl|rfl)
  · exact prod_tri.zero _
  · exact prod_tri.one _

theorem luka_id (r : U) : luka r r = r ↔ r = ⊥ ∨ r = ⊤ := by
  constructor
  · intro e
    have p : max 0 (r.val + r.val - 1) = r.val := congrArg Subtype.val e
    rcases max_choice (0:ℝ) (r.val + r.val - 1) with k|k
    · exact Or.inl (Subtype.ext (show r.val = 0 from p.symm.trans k))
    exact Or.inr (Subtype.ext (show r.val = 1 by linarith))
  rintro (rfl|rfl)
  · exact luka_tri.zero _
  · exact luka_tri.one _

theorem id_rect {T : Op} {W : HOp} (t : Tri T) (e : FirstLaw W T)
    (h : ∀ r, T r r = r ↔ r = ⊥ ∨ r = ⊤) : Idems W = range box := by
  ext x
  constructor
  · intro f
    exact ⟨capH x,(bool_box x fun a p => (h _).mp ((idem_iff e x).mp f a p)).symm⟩
  rintro ⟨r,rfl⟩
  exact (box_mul t e r r).trans (congrArg box (min_self r))

def claim_24 : Prop := Idems (hat prodU) = range box ∧ Idems (hat luka) = range box ∧
    Idems prodH = range box

theorem prove_claim_24 : claim_24 :=
  ⟨id_rect prod_tri (strong_hat prod_tri prod_cont).first prod_id,
    id_rect luka_tri (strong_hat luka_tri luka_cont).first luka_id,
    id_rect prod_tri prod_first prod_id⟩

noncomputable def powH (x : H) : ℕ → H
  | 0 => ⊤
  | n+1 => prodH (powH x n) x

theorem pow_E (x : H) (n : ℕ) (a : U) : (powH x n).E a = x.E a ^ n := by
  induction n with
  | zero => rw [powH,top_E,pow_zero];rfl
  | succ n ih =>
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with h|h
    · rw [← h,H.zeroE,H.zeroE]
      exact (one_pow (M:=U) (n+1)).symm
    rw [powH,prod_first _ _ _ h,ih,prodU,pow_succ]

theorem pow_S (x : H) (n : ℕ) {a : U} (p : ⊥ < a) : (powH x n).S a = x.S a ^ n := by
  induction n with
  | zero => rw [powH,← sharp_top,sharpS _ p,pow_zero];rfl
  | succ n ih => rw [powH,prod_second _ _ _ p,ih,prodU,pow_succ]

theorem pow_lim {r : U} (p : r < ⊤) : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 (⊥ : U)) := by
  rw [tendsto_subtype_rng]
  simp only [Icc.coe_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one r.property.1 p

theorem pow_oneU (n : ℕ) : (⊤ : U) ^ n = ⊤ := one_pow n

theorem pow_lim_E (x : H) (a : U) :
    Tendsto (fun n => (powH x n).E a) atTop (𝓝 ((box (capH x)).E a)) := by
  simp only [pow_E,boxE]
  split
  · rename_i h
    simp only [(cap_iff x).mp h,pow_oneU]
    exact tendsto_const_nhds
  · exact pow_lim ((cap_lt x).mp (lt_of_not_ge ‹_›))

theorem pow_unique {x y : H} (h : Tendsto (powH x) atTop (@nhds H tauEp y)) :
    y = box (capH x) :=
  extH fun a _ => tendsto_nhds_unique ((ep_coord.mp h).1 a) (pow_lim_E x a)

theorem cap_S_above {x : H} {a : U} (p : negU (capH x) < a) : x.S a = ⊤ :=
  top_unique (le_iSup₂_of_le (capH x) (nlt.mp p) ((cap_iff x).mp le_rfl).ge)

theorem cap_S_below {x : H} {a : U} (p : a < negU (capH x)) : x.S a < ⊤ := by
  refine lt_of_le_of_lt ?_ ((cap_lt x).mp (ltn.mp p))
  exact iSup_le fun _ => iSup_le fun h => x.anti h.le

theorem pow_lim_S (x : H) (k : x.S (negU (capH x)) < ⊤) (a : U) :
    Tendsto (fun n => (powH x n).S a) atTop (𝓝 ((box (capH x)).S a)) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with h|h
  · simp only [← h,H.zeroS];exact tendsto_const_nhds
  simp only [pow_S _ _ h,boxS]
  split
  · exact pow_lim ((x.mono ‹_›).trans_lt k)
  · simp only [cap_S_above (lt_of_not_ge ‹_›),pow_oneU]
    exact tendsto_const_nhds

theorem pow_bad {x : H} (p : capH x < ⊤) (h : ¬ x.S (negU (capH x)) < ⊤) :
    ¬ ∃ y, Tendsto (powH x) atTop (@nhds H tauEp y) := by
  rintro ⟨y,k⟩
  have q := (ep_coord.mp k).2 (negU (capH x))
  rw [pow_unique k] at q
  simp only [pow_S _ _ (npos.mpr p),top_unique (le_of_not_gt h),pow_oneU,boxS,le_refl,
    ↓reduceIte] at q
  exact top_ne_bot (tendsto_nhds_unique tendsto_const_nhds q)

def claim_25 : Prop := ∀ x : H,
    (capH x = ⊤ → x = sharp ⊤ ∧ ∀ n, powH x n = sharp ⊤) ∧
    (capH x < ⊤ →
      (Tendsto (powH x) atTop (@nhds H tauEp (box (capH x))) ↔ x.S (negU (capH x)) < ⊤) ∧
      (¬ x.S (negU (capH x)) < ⊤ → ¬ ∃ y, Tendsto (powH x) atTop (@nhds H tauEp y)))

theorem prove_claim_25 : claim_25 := by
  intro x
  constructor
  · intro h
    have e : x = sharp ⊤ := extH fun a p =>
      ((cap_iff x).mp (by rw [h];exact le_top)).trans (sharpE _ p).symm
    refine ⟨e,fun n => extH fun a p => ?_⟩
    rw [pow_E,e,sharpE _ p,pow_oneU]
  · intro p
    exact ⟨⟨fun h => by_contra fun k => pow_bad p k ⟨_,h⟩,
      fun k => ep_coord.mpr ⟨pow_lim_E x,pow_lim_S x k⟩⟩,pow_bad p⟩

def claim_26 : Prop := ∀ (x : FReal) (a : U), ⊥ < a →
    IsGreatest {r | a ≤ leftV x r} (eps x a) ∧ IsLeast {r | a ≤ negU (rightV x r)} (sig x a) ∧
      ∀ r, (r ≤ eps x a ↔ a ≤ leftV x r) ∧ (sig x a ≤ r ↔ a ≤ negU (rightV x r))

theorem prove_claim_26 : claim_26 := fun x a _ =>
  ⟨⟨(epsGC x a _).mp le_rfl,fun _ p => (epsGC x a _).mpr p⟩,
    ⟨(sigGC x a _).mp le_rfl,fun _ p => (sigGC x a _).mpr p⟩,fun r => ⟨epsGC x a r,sigGC x a r⟩⟩

def claim_27 : Prop := (∀ x : FReal, NonnegR x ↔ constE 0 ≤ x) ∧
    (∀ x : FReal, InUnit x → x ≠ constE 0 → constE 0 < x) ∧
    ∀ x y : H, ∃ p : NonnegR (asReal x), ∃ q : NonnegR (asReal y),
      asReal (prodH x y) = timesR (asReal x) (asReal y) p q ∧ InUnit (timesR (asReal x) (asReal y) p q)

theorem prove_claim_27 : claim_27 := by
  have e : ∀ x : FReal, NonnegR x ↔ constE 0 ≤ x := by
    intro x
    rw [eps_ord]
    exact ⟨fun p a h => by rw [epsConst _ _ h,EReal.coe_zero];exact p a h,
      fun p a h => by simpa only [epsConst _ _ h,EReal.coe_zero] using p a h⟩
  exact ⟨e,fun x p q => lt_of_le_of_ne ((e x).mp (unit_nonneg p)) q.symm,
    fun x y => ⟨_,_,prod_real x y,times_unit (real_unit x) (real_unit y)⟩⟩

def claim_28 : Prop := Nonempty (BoundedOrder H) ∧ sharp ⊥ = ⊥ ∧ sharp ⊤ = ⊤ ∧
    ∀ W : HOp, Tri W → ∀ x, W x (sharp ⊥) = sharp ⊥ ∧ W (sharp ⊥) x = sharp ⊥

theorem prove_claim_28 : claim_28 :=
  ⟨⟨inferInstance⟩,sharp_bot,sharp_top,fun _ h x => by rw [sharp_bot];exact ⟨h.zero' x,h.zero x⟩⟩

theorem meet_E (x y : H) (a : U) : (x ⊓ y).E a = min (x.E a) (y.E a) := by
  rw [← sInf_pair,inf_E,iInf_pair]

noncomputable def tile (r q : U) := twoLevel q r ⊥ bot_le

theorem tile_E (r q : U) {a : U} (p : ⊥ < a) : (tile r q).E a = if a ≤ q then r else ⊥ :=
  twoE p

theorem tile_meet (r q : U) : tile r q = sharp r ⊓ box q := by
  refine extH fun a p => ?_
  rw [tile_E _ _ p,meet_E,sharpE _ p,boxE]
  split <;> simp

theorem tile_rep (r q : U) (v : EReal) :
    asReal (tile r q) v = if v ≤ 0 then ⊤ else if v ≤ castU r then q else ⊥ := by
  by_cases h : v ≤ 0
  · rw [ite_eq_left h,(real_unit _).1 v h]
  rw [ite_eq_right h]
  refine eq_of_forall_le_iff fun a => ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
  · simp [← e]
  rw [← invGC (asReal _).left]
  change v ≤ eps (asReal (tile r q)) a ↔ _
  rw [real_E _ _ p,tile_E _ _ p]
  by_cases k : a ≤ q <;> by_cases l : v ≤ castU r <;> simp [k,l,cast_zero,h,p.not_ge]

theorem tile_top (q : U) : tile ⊤ q = box q := by rw [tile_meet,sharp_top,top_inf_eq]

def claim_29 : Prop :=
    Function.Injective sharp ∧ Function.Injective box ∧
    (∀ r s, (sharp r ≤ sharp s ↔ r ≤ s) ∧ (box r ≤ box s ↔ r ≤ s)) ∧
    ∀ r : U, (asReal (sharp r) = constE r.val) ∧
      (∀ v, asReal (box r) v = if v ≤ 0 then ⊤ else if v ≤ 1 then r else ⊥) ∧
      ∀ a, ⊥ < a → (sharp r).E a = r ∧ (sharp r).S a = r ∧
        (box r).E a = (if a ≤ r then ⊤ else ⊥) ∧ (box r).S a = (if a ≤ negU r then ⊥ else ⊤)

theorem prove_claim_29 : claim_29 :=
  ⟨sharp_inj,box_inj,fun _ _ => ⟨sharp_le,box_le⟩,fun r =>
    ⟨as_sharp r,fun v => by rw [← tile_top,tile_rep,cast_one],
      fun a p => ⟨sharpE _ p,sharpS _ p,boxE _ _,boxS _ _⟩⟩⟩

noncomputable def recVal (E : U → U) (v : EReal) :=
  ⨆ a, ⨆ (_ : ⊥ < a), ⨆ (_ : v ≤ castU (E a)), a

def claim_30 : Prop := ∀ E, Admissible E →
    ∃ x : FReal, InUnit x ∧ (∀ v, x v = recVal E v ∧ x v = leftV (recVal E) v) ∧
      ∀ a, ⊥ < a → {v | a ≤ x v} = Iic (castU (E a))

theorem prove_claim_30 : claim_30 := by
  intro E k
  obtain ⟨x,⟨h,e⟩,_⟩ := (prove_claim_3 E k).1
  have r : (x : EReal → U) = recVal E := by
    funext v
    refine le_antisymm ?_ (iSup_le fun a => iSup_le fun p => iSup_le fun z => ?_)
    · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x v) with q|q
      · exact q.ge.trans bot_le
      exact le_iSup₂_of_le (x v) q (le_iSup_of_le (by rw [← e _ q];exact (invGC x.left _ _).mpr le_rfl) le_rfl)
    rw [← e _ p] at z
    exact (invGC x.left _ _).mp z
  refine ⟨x,h,fun v => ⟨congrFun r v,by rw [← r];exact x.left v⟩,fun a p => ?_⟩
  ext v
  rw [mem_ofPred_eq,mem_Iic,← e _ p]
  exact (invGC x.left a v).symm

theorem hat_above {T : Op} (t : Tri T) (x y : H) (a : U) :
    T (x.E a) (y.E a) ≤ (hat T x y).E a :=
  le_iInf fun _ => le_iInf fun h => t.mono (x.anti h.le) (y.anti h.le)

theorem hat_below (T : Op) (x y : H) {a b : U} (p : b < a) :
    (hat T x y).E a ≤ T (x.E b) (y.E b) := iInf₂_le_of_le b p le_rfl

theorem hat_le_iff {T : Op} (t : Tri T) {x y z : H} : hat T x y ≤ z ↔
    ∀ a, T (x.E a) (y.E a) ≤ z.E a := by
  refine ⟨fun h a => (hat_above t x y a).trans (h a),fun k a => ?_⟩
  change (hat T x y).E a ≤ z.E a
  rw [z.closed a]
  exact le_iInf fun b => le_iInf fun p => (hat_below T x y p).trans (k b)

theorem hat_tri {T : Op} (t : Tri T) : Tri (hat T) := by
  refine ⟨⟨fun x => ?_,fun x y => ?_,?_⟩,fun x y z => ?_⟩
  · refine le_antisymm ((hat_le_iff t).mpr fun a => t.fst _ _) (fun a => ?_)
    exact (t.one (x.E a)).ge.trans (by rw [← top_E a]; exact hat_above t _ _ a)
  · exact le_antisymm ((hat_le_iff t).mpr fun a => (t.comm _ _).le.trans (hat_above t _ _ a))
      ((hat_le_iff t).mpr fun a => (t.comm _ _).le.trans (hat_above t _ _ a))
  · intro x y u v p q
    exact (hat_le_iff t).mpr fun a => (t.mono (p a) (q a)).trans (hat_above t _ _ a)
  refine le_antisymm ((hat_le_iff t).mpr fun a => ?_) ((hat_le_iff t).mpr fun a => ?_)
  · rw [(hat T x (hat T y z)).closed a]
    refine le_iInf fun b => le_iInf fun p => ?_
    exact (t.mono (hat_below T x y p) (z.anti p.le)).trans
      ((t.assoc _ _ _).le.trans ((t.mono le_rfl (hat_above t y z b)).trans (hat_above t _ _ b)))
  · rw [(hat T (hat T x y) z).closed a]
    refine le_iInf fun b => le_iInf fun p => ?_
    exact (t.mono (x.anti p.le) (hat_below T y z p)).trans
      ((t.assoc _ _ _).ge.trans ((t.mono (hat_above t x y b) le_rfl).trans (hat_above t _ _ b)))

theorem hat_tile {T : Op} (t : Tri T) (r a s b : U) :
    hat T (tile r a) (tile s b) = tile (T r s) (min a b) := by
  have e : (fun w => T ((tile r a).E w) ((tile s b).E w)) = (tile (T r s) (min a b)).E := by
    funext w
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ w) with p|p
    · rw [← p,H.zeroE,H.zeroE,H.zeroE,t.one]
    rw [tile_E _ _ p,tile_E _ _ p,tile_E _ _ p]
    by_cases h : w ≤ a <;> by_cases k : w ≤ b <;> simp [h,k,t.zero,t.zero',le_min_iff]
  exact extH fun w _ => (congrArg (fun f : U → U => leftV f w) e).trans
    ((tile (T r s) (min a b)).closed w).symm

theorem hat_compatible {T : Op} (t : Tri T) : Compatible (hat T) T := by
  have e (r : U) : tile r ⊤ = sharp r := by rw [tile_meet,box_top,inf_top_eq]
  intro r s
  simpa only [e,min_self] using hat_tile t r ⊤ s ⊤

theorem hat_rep_all {T : Op} (t : Tri T) (x y : H) (v : EReal) :
    asReal (hat T x y) v = recVal (fun a => T (x.E a) (y.E a)) v := by
  let z := asReal (hat T x y)
  refine le_antisymm ?_ (iSup_le fun a => iSup_le fun p => iSup_le fun h => ?_)
  · refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    obtain ⟨a,k,l⟩ := exists_between hb
    have p := bot_lt_of_lt k
    have q : v ≤ eps z (z v) := (invGC z.left _ _).mpr le_rfl
    rw [show z = asReal (hat T x y) from rfl,real_E _ _ (bot_lt_of_lt hb)] at q
    exact k.le.trans (le_iSup₂_of_le a p (le_iSup_of_le
      (q.trans (cast_le.mpr (hat_below T x y l))) le_rfl))
  · apply (invGC z.left a v).mp
    change v ≤ eps (asReal (hat T x y)) a
    rw [real_E _ _ p]
    exact h.trans (cast_le.mpr (hat_above t x y a))

def claim_31 : Prop := ∀ T : Op, Tri T → Tri (hat T) ∧ Compatible (hat T) T ∧
    ∀ (x y : H) (r : EReal), asReal (hat T x y) r = recVal (fun a => T (x.E a) (y.E a)) r

theorem prove_claim_31 : claim_31 :=
  fun _ t => ⟨hat_tri t,hat_compatible t,hat_rep_all t⟩

noncomputable def rr (f : U → U) (x : U) := ⨆ t, ⨆ (_ : x < t), f t

noncomputable def ll (f : U → U) (x : U) := ⨅ t, ⨅ (_ : t < x), f t

def ICond (f : U → U) : Prop := ∀ A : Set U, f (sInf A) = ⨆ t ∈ A, f t

def Fuz := { f : U → U // ICond f }

theorem ranti (f : U → U) : Antitone (rr f) := by
  intro x y h
  exact iSup_le fun t => iSup_le fun p => le_iSup₂_of_le t (h.trans_lt p) le_rfl

theorem lanti (f : U → U) : Antitone (ll f) := by
  intro x y h
  exact le_iInf fun t => le_iInf fun p => iInf₂_le_of_le t (p.trans_le h) le_rfl

theorem rcond (f : U → U) : ICond (rr f) := by
  intro A
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun p => ?_
    obtain ⟨s, hs, st⟩ := sInf_lt_iff.mp p
    exact le_iSup₂_of_le s hs (le_iSup₂_of_le t st le_rfl)
  · exact iSup_le fun t => iSup_le fun p => ranti f (sInf_le p)

theorem inf_above (x : U) : sInf (Ioi x) = x := by
  refine le_antisymm ?_ (le_sInf fun _ ht => ht.le)
  by_contra! h
  obtain ⟨s, hs, st⟩ := exists_between h
  exact st.not_ge (sInf_le (s := Ioi x) hs)

theorem cond_eq (f : U → U) : ICond f ↔ rr f = f := by
  refine ⟨fun h => ?_, fun h => h ▸ rcond f⟩
  funext x
  change (⨆ t ∈ Ioi x, f t) = _
  rw [← h, inf_above]

theorem cond_iff (f : U → U) :
    ICond f ↔ Antitone f ∧ f ⊤ = ⊥ ∧ ∀ x, ContinuousWithinAt f (Ici x) x := by
  rw [cond_eq]
  constructor
  · intro h
    have am : Antitone f := h ▸ ranti f
    refine ⟨am, ?_, fun x => tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
    · have v := congrFun h ⊤
      simpa [rr] using v.symm
    · rw [← congrFun h x, rr, lt_iSup_iff] at hb
      obtain ⟨y, hy⟩ := hb
      obtain ⟨xy, hy⟩ := lt_iSup_iff.mp hy
      filter_upwards [Ico_mem_nhdsGE xy] with z hz
      exact hy.trans_le (am hz.2.le)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (am hy).trans_lt hb
  · rintro ⟨am, ft, c⟩
    funext x
    refine le_antisymm (iSup_le fun t => iSup_le fun p => am p.le) ?_
    rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | h
    · rw [ft]
      exact bot_le
    · have := nhdsGT_neBot_of_exists_gt ⟨_, h⟩
      apply le_of_tendsto (continuousWithinAt_Ioi_iff_Ici.mpr (c x))
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact le_iSup₂_of_le y (mem_Ioi.mp hy) le_rfl

instance : CoeFun Fuz (fun _ => U → U) := ⟨fun x => x.val⟩

theorem fext {f g : Fuz} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (funext h)

instance : PartialOrder Fuz := PartialOrder.lift (fun f : Fuz => f.val) Subtype.val_injective

theorem Fuz.right (f : Fuz) (x : U) : rr f x = f x :=
  congrFun ((cond_eq _).mp f.property) x

theorem Fuz.anti (f : Fuz) : Antitone f := ((cond_iff _).mp f.property).1
theorem Fuz.last (f : Fuz) : f ⊤ = ⊥ := ((cond_iff _).mp f.property).2.1

theorem Fuz.lt_val {f : Fuz} {x b : U} : b < f x ↔ ∃ t, x < t ∧ b < f t := by
  rw [← f.right x, rr, lt_iSup_iff]
  simp only [lt_iSup_iff, exists_prop]

noncomputable instance : SupSet Fuz where
  sSup A := ⟨fun x => ⨆ f ∈ A, f x, by
    intro s
    simp only [show ∀ f : Fuz, f (sInf s) = ⨆ t ∈ s, f t from fun f => f.property s]
    apply le_antisymm
    · exact iSup_le fun f => iSup_le fun hf => iSup_le fun t => iSup_le fun ht =>
        le_iSup₂_of_le t ht (le_iSup₂_of_le f hf le_rfl)
    · exact iSup_le fun t => iSup_le fun ht => iSup_le fun f => iSup_le fun hf =>
        le_iSup₂_of_le f hf (le_iSup₂_of_le t ht le_rfl)⟩

noncomputable instance : CompleteLattice Fuz := completeLatticeOfSup Fuz fun _ =>
  ⟨fun f hf _ => le_iSup₂_of_le f hf le_rfl, fun _ h x => iSup_le fun _ =>
    iSup_le fun hf => h hf x⟩

theorem sup_eval (A : Set Fuz) (x : U) : (sSup A) x = ⨆ f ∈ A, f x := rfl

theorem join_eval (f g : Fuz) (x : U) : (f ⊔ g) x = max (f x) (g x) := by
  rw [← sSup_pair, sup_eval, iSup_pair]

theorem big_eval {ι : Sort*} (p : ι → Fuz) (x : U) :
    (⨆ i, p i) x = ⨆ i, p i x := by
  rw [← sSup_range, sup_eval, iSup_range]

theorem bot_eval (x : U) : (⊥ : Fuz) x = ⊥ := by
  rw [← sSup_empty, sup_eval]
  simp

theorem recover_left {f : U → U} (h : Antitone f) : ll (rr f) = ll f := by
  funext x
  refine le_antisymm (le_iInf fun t => le_iInf fun p => iInf₂_le_of_le t p ?_) ?_
  · exact iSup_le fun y => iSup_le fun q => h q.le
  · refine le_iInf fun t => le_iInf fun p => ?_
    obtain ⟨z, tz, zx⟩ := exists_between p
    exact iInf₂_le_of_le z zx (le_iSup₂_of_le z tz le_rfl)

noncomputable def rect (r a : U) : Fuz :=
  ⟨fun x => if x < r then a else ⊥, by
    intro s
    by_cases h : sInf s < r
    · obtain ⟨x, hx, xr⟩ := sInf_lt_iff.mp h
      simp only [h, ↓reduceIte]
      apply le_antisymm
      · exact le_iSup₂_of_le x hx (by simp [xr])
      · exact iSup_le fun t => iSup_le fun _ => by split <;> simp
    · simp only [h, ↓reduceIte]
      exact bot_unique (iSup_le fun t => iSup_le fun ht =>
        (ite_eq_right (not_lt_of_ge ((le_of_not_gt h).trans (sInf_le ht)))).le) |>.symm⟩

theorem rect_eval (r a x : U) : rect r a x = if x < r then a else ⊥ := rfl

theorem rect_le (r a : U) (f : Fuz) : rect r a ≤ f ↔ a ≤ ll f r := by
  refine ⟨fun h => le_iInf fun t => le_iInf fun ht => ?_, fun h x => ?_⟩
  · simpa only [rect_eval, ht, ↓reduceIte] using h t
  · change rect r a x ≤ f x
    rw [rect_eval]
    split
    next h' => exact h.trans (iInf₂_le_of_le x h' le_rfl)
    next => exact bot_le

noncomputable def starF (T S : Op) (f g : Fuz) : Fuz :=
  ⨆ r, ⨆ a, ⨆ s, ⨆ b, ⨆ (_ : rect r a ≤ f), ⨆ (_ : rect s b ≤ g), rect (T r s) (S a b)

theorem star_le {T S : Op} {f g h : Fuz} :
    starF T S f g ≤ h ↔
    ∀ r a s b, rect r a ≤ f → rect s b ≤ g → rect (T r s) (S a b) ≤ h := by
  simp only [starF, iSup_le_iff]

theorem term_le {T S : Op} {f g : Fuz} {r a s b : U} (hf : rect r a ≤ f)
    (hg : rect s b ≤ g) : rect (T r s) (S a b) ≤ starF T S f g :=
  star_le.mp le_rfl _ _ _ _ hf hg

noncomputable def J (x : H) : Fuz := ⟨rr (representU x),rcond _⟩

noncomputable def unJ (f : Fuz) : H := ⟨invCut (ll f),invClosed (leftClosed _)⟩

theorem J_left (x : H) : ll (J x) = representU x :=
  (recover_left (invClosed x.closed).anti).trans (funext fun a => ((invClosed x.closed) a).symm)

theorem unJ_J (x : H) : unJ (J x) = x := by
  refine extH fun a _ => ?_
  change invCut (ll (J x)) a = x.E a
  rw [J_left,representU,invInv x.closed]

theorem J_unJ (f : Fuz) : J (unJ f) = f := by
  refine fext fun x => ?_
  change rr (invCut (invCut (ll f))) x = f x
  rw [invInv (show ClosedDown (ll f) from leftClosed _),← f.right x]
  refine le_antisymm (iSup_le fun t => iSup_le fun p => ?_)
    (iSup_le fun t => iSup_le fun p => le_iSup₂_of_le t p
      (le_iInf fun u => le_iInf fun q => f.anti q.le))
  obtain ⟨s,xs,st⟩ := exists_between p
  exact le_iSup₂_of_le s xs (iInf₂_le_of_le s st le_rfl)

theorem J_le {x y : H} : J x ≤ J y ↔ x ≤ y := by
  constructor
  · intro h
    rw [← unJ_J x,← unJ_J y]
    exact invOrd (show ll (J x) ≤ ll (J y) from fun r =>
      le_iInf fun a => le_iInf fun p => iInf₂_le_of_le a p (h a))
  intro h a
  exact iSup_le fun b => iSup_le fun p =>
    le_iSup₂_of_le b p (invOrd (show x.E ≤ y.E from h) b)

noncomputable def Jiso : H ≃o Fuz := ⟨⟨J,unJ,unJ_J,J_unJ⟩,J_le⟩

theorem rect_J (r a : U) (x : H) : rect r a ≤ J x ↔ r ≤ x.E a := by
  rw [rect_le,J_left,repGC]

theorem tile_le (r a : U) (x : H) : tile r a ≤ x ↔ r ≤ x.E a := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
  · rw [← e,H.zeroE,tile_meet,box_bot];simp
  refine ⟨fun h => (show (tile r a).E a = r by rw [tile_E _ _ p,ite_eq_left le_rfl]).ge.trans
    (h a),fun k => hle.mpr fun b hb => ?_⟩
  rw [tile_E _ _ hb]
  split
  · exact k.trans (x.anti ‹_›)
  exact bot_le

theorem J_tile (r a : U) : J (tile r a) = rect r a := by
  apply eq_of_forall_ge_iff
  intro f
  rw [← J_unJ f,J_le,tile_le,rect_J]

theorem J_hat {T : Op} (t : Tri T) (x y : H) : J (hat T x y) = starF T min (J x) (J y) := by
  refine eq_of_forall_ge_iff fun f => ?_
  rw [← J_unJ f,J_le,hat_le_iff t,star_le]
  constructor
  · intro k r a s b p q
    apply (rect_J _ _ _).mpr
    exact (t.mono (((rect_J _ _ _).mp p).trans (x.anti (min_le_left a b)))
      (((rect_J _ _ _).mp q).trans (y.anti (min_le_right a b)))).trans (k _)
  intro h a
  have p := h (x.E a) a (y.E a) a ((rect_J _ _ _).mpr le_rfl) ((rect_J _ _ _).mpr le_rfl)
  rw [min_self] at p
  exact (rect_J _ _ _).mp p

theorem star_min_tri {T : Op} (t : Tri T) : Tri (starF T min) := by
  have k : J ⊤ = ⊤ := Jiso.map_top
  have l := hat_tri t
  refine ⟨⟨fun f => ?_,fun f g => ?_,?_⟩,fun f g h => ?_⟩
  · rw [← J_unJ f,← k,← J_hat t,l.one]
  · rw [← J_unJ f,← J_unJ g,← J_hat t,← J_hat t,l.comm]
  · intro x y z w p q
    rw [← J_unJ x,← J_unJ y,← J_unJ z,← J_unJ w,← J_hat t,← J_hat t,J_le]
    exact l.mono (J_le.mp (by rw [J_unJ,J_unJ];exact p)) (J_le.mp (by rw [J_unJ,J_unJ];exact q))
  rw [← J_unJ f,← J_unJ g,← J_unJ h,← J_hat t,← J_hat t,← J_hat t,← J_hat t,l.assoc]

theorem J_eval (x : H) (r : U) : J x r = rightV (asReal x) (castU r) := by
  refine le_antisymm (iSup_le fun t => iSup_le fun p =>
    le_iSup₂_of_le (castU t) (cast_lt.mpr p) (rep_real x t).ge)
    (iSup_le fun t => iSup_le fun p => ?_)
  by_cases h : 1 < t
  · rw [(real_unit _).2 t h];exact bot_le
  have nonneg : 0 ≤ t := (cast_zero.ge.trans (cast_le.mpr (bot_le : ⊥ ≤ r))).trans p.le
  have fin : (1:EReal) ≠ ⊤ := (EReal.coe_one.ge.trans_lt (EReal.coe_lt_top _)).ne
  have nb := (EReal.bot_lt_zero.trans_le nonneg).ne'
  let u : U := ⟨t.toReal,EReal.toReal_nonneg nonneg,
    by simpa using EReal.toReal_le_toReal (le_of_not_gt h) nb fin⟩
  have k : castU u = t := EReal.coe_toReal (ne_top_of_le_ne_top fin (le_of_not_gt h)) nb
  rw [← k,rep_real]
  exact le_iSup₂_of_le u (cast_lt.mp (p.trans_eq k.symm)) le_rfl

def claim_32 : Prop :=
    (∀ x r, Jiso x r = rightV (asReal x) (castU r)) ∧
    (∀ f : Fuz, Antitone f ∧ f ⊤ = ⊥ ∧ ∀ x, ContinuousWithinAt f (Ici x) x) ∧
    (∀ r a, J (tile r a) = rect r a) ∧
    ∀ r a, ⊥ < r → ⊥ < a → asReal (tile r a) (castU r) = a ∧ J (tile r a) r = ⊥ ∧
      asReal (tile r a) (castU r) ≠ J (tile r a) r

theorem prove_claim_32 : claim_32 := by
  refine ⟨J_eval,fun f => (cond_iff _).mp f.property,J_tile,fun r a p q => ?_⟩
  have l : 0 < castU r := cast_zero.ge.trans_lt (cast_lt.mpr p)
  rw [tile_rep,ite_eq_right l.not_ge,ite_eq_left le_rfl,J_tile,rect_eval,ite_eq_right (lt_irrefl _)]
  exact ⟨rfl,rfl,q.ne'⟩

def claim_33 : Prop := ∀ T : Op, Tri T → Tri (starF T min) ∧
    (∀ r a s b, starF T min (rect r a) (rect s b) = rect (T r s) (min a b)) ∧
    ∀ x y, J (hat T x y) = starF T min (J x) (J y)

theorem prove_claim_33 : claim_33 := by
  intro T t
  refine ⟨star_min_tri t,fun r a s b => ?_,J_hat t⟩
  rw [← J_tile,← J_tile,← J_hat t,hat_tile t,J_tile]

noncomputable def nmSeq (n : ℕ) : U :=
  ⟨1/2 + 1/((n+3:ℕ):ℝ),by positivity,by
    have h : (2:ℝ) ≤ ((n+3:ℕ):ℝ) := by push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) n)]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h]⟩

theorem nmSeq_anti : Antitone nmSeq := by
  intro i j h
  exact add_le_add_right (one_div_le_one_div_of_le
    (show (0:ℝ) < ((i+3:ℕ):ℝ) by positivity) (Nat.cast_le.mpr (Nat.add_le_add_right h 3))) _

theorem nmSeq_lim : Tendsto nmSeq atTop (𝓝 halfU) := by
  rw [tendsto_subtype_rng]
  have h := (tendsto_const_nhds (x:=((1:ℝ)/2))).add
    (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3))
  rw [add_zero] at h
  exact h

theorem nmSeq_val (i : ℕ) : nilmin (nmSeq i) (nmSeq i) = nmSeq i := by
  rw [nm_hi,min_self]
  change 1 < (1/2+1/((i+3:ℕ):ℝ))+(1/2+1/((i+3:ℕ):ℝ))
  linarith [show (0:ℝ) < 1/((i+3:ℕ):ℝ) by positivity]

theorem nm_bot : nilmin halfU halfU = ⊥ := nm_lo (by norm_num [halfU])

theorem nm_bad : ¬ DownSeq nilmin := by
  intro h
  have v := h _ _ _ _ nmSeq_anti nmSeq_anti nmSeq_lim nmSeq_lim
  simp only [nm_bot,nmSeq_val] at v
  exact half_pos.ne (v.trans (tendsto_nhds_unique (tendsto_atTop_iInf nmSeq_anti) nmSeq_lim))

def claim_34 : Prop := Tri nilmin ∧ Tri (starF nilmin min) ∧
    (∀ n, (nmSeq n).val = 1/2+1/((n+3:ℕ):ℝ) ∧ nilmin (nmSeq n) (nmSeq n) = nmSeq n) ∧
    Antitone nmSeq ∧ Tendsto nmSeq atTop (𝓝 halfU) ∧
    Tendsto (fun n => nilmin (nmSeq n) (nmSeq n)) atTop (𝓝 halfU) ∧ nilmin halfU halfU = ⊥ ∧
    ¬ DownSeq nilmin ∧ ¬ Realizable nilmin ∧ ¬ ∃ W, Weak W nilmin

theorem prove_claim_34 : claim_34 :=
  ⟨nm_tri,star_min_tri nm_tri,fun n => ⟨rfl,nmSeq_val n⟩,nmSeq_anti,nmSeq_lim,
    by simpa only [nmSeq_val] using nmSeq_lim,nm_bot,nm_bad,
    fun p => nm_bad ((prove_claim_9 _ nm_tri).1.mp p),
    fun ⟨_,w⟩ => nm_bad (seq_weak nm_tri w.first)⟩

theorem lc_of_join {T : Op} (t : Tri T) (h : Joins T) : LC T := by
  apply lc_of_down t
  intro x u v p
  have e : u = ⨆ i : Iio u, i.val := by
    refine le_antisymm ?_ (iSup_le fun i => i.property.le)
    by_contra! k
    obtain ⟨a,q,l⟩ := exists_between k
    exact q.not_ge (le_iSup (fun i : Iio u => i.val) ⟨a,l⟩)
  rw [t.comm,e,h] at p
  obtain ⟨i,k⟩ := lt_iSup_iff.mp p
  exact ⟨i.val,i.property,by rwa [t.comm]⟩

def claim_35 : Prop :=
    (Realizable drastic ∧ ¬ LC drastic ∧ ¬ Cont drastic) ∧
    (LC nilmin ∧ ¬ Realizable nilmin) ∧
    ∀ T : Op, Tri T → (LC T ↔ ∃ R, Residual T R) ∧
      (Cont T → Realizable T) ∧ (Realizable T → (LC T ↔ Cont T)) ∧
      ∀ W, Strong W T → DownSeq T ∧ UpSeq T

theorem prove_claim_35 : claim_35 := by
  refine ⟨⟨(real_iff dr_tri).mpr drClosed,dr_no_lc,fun c => dr_no_lc c.left⟩,
    ⟨nm_lc,fun k => nm_bad ((prove_claim_9 _ nm_tri).1.mp k)⟩,fun T t =>
      ⟨⟨fun c => ⟨_,scalar_res t c⟩,fun ⟨_,h⟩ => lc_of_join t (residual_joins h)⟩,
        fun c => (real_iff t).mpr (cont_ends t c),fun w =>
          ⟨fun l => seq_cont t ((prove_claim_9 _ t).1.mp w)
            (seq_of_joins t (residual_joins (scalar_res t l))),fun c => c.left⟩,
        fun _ e => ⟨seq_weak t e.first,seq_second t e.second⟩⟩⟩

theorem hat_min : hat min = (· ⊓ ·) := by
  funext x y
  exact extH fun a p => ((strong_hat min_tri min_cont).first x y a p).trans (meet_E x y a).symm

theorem hat_prod : hat prodU = prodH :=
  first_unique (strong_hat prod_tri prod_cont).first prod_first

def claim_36 : Prop :=
    hat min = (· ⊓ ·) ∧ hat prodU = prodH ∧ ∀ x y : H,
      asReal (hat luka x y) = maxR (minusR (plusR (asReal x) (asReal y)) (constE 1)) (constE 0) ∧
      ∀ a, ⊥ < a → eps (maxR (minusR (plusR (asReal x) (asReal y)) (constE 1)) (constE 0)) a =
        ((max 0 ((x.E a).val + (y.E a).val - 1) : ℝ) : EReal)

theorem prove_claim_36 : claim_36 := by
  refine ⟨hat_min,hat_prod,fun x y => ?_⟩
  have h : ∀ a, ⊥ < a → eps (maxR (minusR (plusR (asReal x) (asReal y)) (constE 1)) (constE 0)) a =
      ((max 0 ((x.E a).val + (y.E a).val - 1) : ℝ) : EReal) := by
    intro a p
    rw [maxR_eps,minus_eps _ _ _ p,plus_eps _ _ _ p,real_E _ _ p,real_E _ _ p,
      sigConst _ _ p,epsConst _ _ p,max_comm]
    have m : Monotone ((↑) : ℝ → EReal) := fun _ _ l => EReal.coe_le_coe_iff.mpr l
    simp only [castU,m.map_max,EReal.coe_sub,EReal.coe_add]
  refine ⟨epsExt fun a p => ?_,h⟩
  rw [h a p,real_E _ _ p,(strong_hat luka_tri luka_cont).first _ _ _ p];rfl

theorem neg_bot : negH ⊥ = ⊤ := by rw [← sharp_bot,neg_sharp,nBot,sharp_top]

theorem neg_top : negH ⊤ = ⊥ := by rw [← sharp_top,neg_sharp,nTop,sharp_bot]

def claim_37 : Prop := Antitone negH ∧ Function.Involutive negH ∧ negH ⊥ = ⊤ ∧ negH ⊤ = ⊥ ∧
    ∀ x, asReal (negH x) = minusR (constE 1) (asReal x) ∧
      ∀ a, ⊥ < a → (negH x).E a = negU (x.S a) ∧ (negH x).S a = negU (x.E a)

theorem prove_claim_37 : claim_37 := by
  refine ⟨fun _ _ h => neg_anti h,neg_inv,neg_bot,neg_top,fun x =>
    ⟨epsExt fun a p => ?_,fun a _ => ⟨neg_E _ a,neg_S _ a⟩⟩⟩
  rw [minus_eps _ _ _ p,epsConst _ _ p,real_E _ _ p,neg_E,real_S _ _ p]
  exact EReal.coe_sub _ _

def CoTri {X : Type} [PartialOrder X] [OrderBot X] (S : X → X → X) : Prop :=
  (∀ x, S x ⊥ = x) ∧ (∀ x y, S x y = S y x) ∧
  (∀ x y z w, x ≤ z → y ≤ w → S x y ≤ S z w) ∧ ∀ x y z, S (S x y) z = S x (S y z)

theorem dual_tri {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X} (t : Tri T)
    {n : X → X} (a : Antitone n) (i : Function.Involutive n) (b : n ⊥ = ⊤) :
    CoTri (fun x y => n (T (n x) (n y))) := by
  dsimp only [CoTri]
  refine ⟨fun x => by rw [b,t.one,i x],fun x y => by rw [t.comm],
    fun _ _ _ _ h k => a (t.mono (a h) (a k)),fun x y z => ?_⟩
  rw [i _,i _,t.assoc]

noncomputable def cop (T : Op) : Op := fun r s => negU (T (negU r) (negU s))

noncomputable def dualH (T : Op) : HOp := fun x y => negH (hat T (negH x) (negH y))

theorem dual_first {T : Op} (t : Tri T) (c : Cont T) : FirstLaw (dualH T) (cop T) := by
  intro x y a p
  rw [dualH,neg_E,(strong_hat t c).second _ _ _ p,neg_S,neg_S];rfl

def claim_38 : Prop :=
    (∀ T : Op, Tri T → Cont T → CoTri (cop T) ∧ CoTri (dualH T) ∧
      Compatible (dualH T) (cop T) ∧ FirstLaw (dualH T) (cop T) ∧ SecondLaw (dualH T) (cop T)) ∧
    dualH min = (· ⊔ ·)

theorem prove_claim_38 : claim_38 := by
  constructor
  · intro T t c
    have h := strong_hat t c
    refine ⟨dual_tri t (fun _ _ k => nrev.mpr k) nInv nBot,
      dual_tri h.tri (fun _ _ k => neg_anti k) neg_inv neg_bot,
      fun r s => ?_,dual_first t c,fun x y a p => ?_⟩
    · rw [dualH,neg_sharp,neg_sharp,h.compat,neg_sharp];rfl
    · rw [dualH,neg_S,h.first _ _ _ p,neg_E,neg_E];rfl
  funext x y
  refine extH fun a p => ?_
  rw [dual_first min_tri min_cont _ _ _ p,join_E,cop]
  rcases le_total (x.E a) (y.E a) with h|h
  · rw [min_eq_right (nrev.mpr h),max_eq_right h,nInv]
  · rw [min_eq_left (nrev.mpr h),max_eq_left h,nInv]

def claim_39 : Prop := ∀ (ι : Type) (l : Filter ι) (u : ι → H) (x : H),
    Tendsto u l (@nhds H tauEp x) ↔ ∀ a, ⊥ < a →
      Tendsto (fun i => (u i).E a) l (𝓝 (x.E a)) ∧ Tendsto (fun i => (u i).S a) l (𝓝 (x.S a))

theorem prove_claim_39 : claim_39 := by
  intro ι l u x
  rw [ep_coord]
  refine ⟨fun h a _ => ⟨h.1 a,h.2 a⟩,fun h => ⟨fun a => ?_,fun a => ?_⟩⟩
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
    · simp only [← e,H.zeroE];exact tendsto_const_nhds
    exact (h a p).1
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
    · simp only [← e,H.zeroS];exact tendsto_const_nhds
    exact (h a p).2

theorem sharp_dist (r s : U) : dist (sharp r) (sharp s) = dist r s := by
  refine le_antisymm ((hdist_le dist_nonneg).mpr fun a => ?_) ?_
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
    · rw [← e,H.zeroE,H.zeroE,dist_self];exact dist_nonneg
    rw [sharpE _ p,sharpE _ p]
  simpa only [sharpE _ bot_lt_top] using evalE_le (sharp r) (sharp s) ⊤

def claim_40 : Prop := Isometry sharp ∧
    ∀ r s, dE (sharp r) (sharp s) = |r.val-s.val| ∧ (r ≠ s → dE (box r) (box s) = 1)

theorem prove_claim_40 : claim_40 := by
  refine ⟨Isometry.of_dist_eq sharp_dist,fun r s => ?_⟩
  rw [hd_formula,sharp_dist,distU,hd_formula]
  exact ⟨rfl,box_sep⟩

def claim_41 : Prop :=
    (∀ x : H, ∀ ε : ℝ, 0 < ε → ∃ A : Set U, A.Finite ∧
      ∀ y, (∀ k ∈ A, Seen x y k (ε/5)) → dE y x < ε) ∧
    ∀ u : ℕ → H, CauchySeq u → ∃ x : H, (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a, dist ((u n).E a) (x.E a) < ε) ∧ Tendsto (fun n => dE (u n) x) atTop (𝓝 0)

theorem prove_claim_41 : claim_41 := by
  constructor
  · intro x ε h
    obtain ⟨A,p,q⟩ := finite_control x ε h
    exact ⟨A,p,fun y k => (hd_formula y x).trans_lt (q y k)⟩
  intro u k
  have : CompleteSpace H := metric_complete
  obtain ⟨x,h⟩ := cauchySeq_tendsto_of_complete k
  exact ⟨x,fun ε p =>
    (Metric.tendsto_nhds.mp h ε p).mono fun n hn a => (evalE_le _ _ a).trans_lt hn,
    by simp only [hd_formula];exact tendsto_iff_dist_tendsto_zero.mp h⟩

def claim_42 : Prop := ∀ T : Op, Cont T → UniformContinuous (Function.uncurry T) ∧
    (∀ d, 0 ≤ modulus T d) ∧ Tendsto (modulus T) (𝓝 0) (𝓝 0)

theorem prove_claim_42 : claim_42 := by
  intro T c
  refine ⟨CompactSpace.uniformContinuous_of_continuous c,mod_pos T,Metric.tendsto_nhds.mpr ?_⟩
  intro ε p
  obtain ⟨d,pd,k⟩ := mod_small c ε p
  filter_upwards [gt_mem_nhds pd] with t ht
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (mod_pos T t)]
  exact k t ht

theorem min_dist_est (r s u v : U) {a b : ℝ} (h : dist r u ≤ a) (k : dist s v ≤ b) :
    dist (min r s) (min u v) ≤ max a b := by
  have m := le_max_left a b
  have l := le_max_right a b
  rw [distU,abs_le] at h k
  rw [distU]
  change |min r.val s.val - min u.val v.val| ≤ max a b
  simp only [min_def,abs_le]
  split_ifs <;> constructor <;> linarith

theorem prod_dist_est (r s u v : U) {a b : ℝ} (h : dist r u ≤ a) (k : dist s v ≤ b) :
    dist (prodU r s) (prodU u v) ≤ a+b := by
  rw [distU] at h k ⊢
  change |r.val * s.val - u.val * v.val| ≤ a+b
  rw [show r.val * s.val-u.val*v.val = (r.val-u.val)*s.val + u.val*(s.val-v.val) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg s.property.1,abs_of_nonneg u.property.1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) s.property.2).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) u.property.2).trans k)

theorem luka_dist_est (r s u v : U) {a b : ℝ} (h : dist r u ≤ a) (k : dist s v ≤ b) :
    dist (luka r s) (luka u v) ≤ a+b := by
  rw [distU,abs_le] at h k ⊢
  simp only [luka_val,max_def]
  split_ifs <;> constructor <;> linarith

theorem estimate_first {W : HOp} {T : Op} (e : FirstLaw W T) (x y z w : H)
    (d : ℝ) (p : 0 ≤ d) (k : ∀ r s u v : U, dist r u ≤ dist x z → dist s v ≤ dist y w →
      dist (T r s) (T u v) ≤ d) : dist (W x y) (W z w) ≤ d := by
  refine (hdist_le p).mpr fun a => ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with l|h
  · rw [← l,H.zeroE,H.zeroE,dist_self];exact p
  rw [e _ _ _ h,e _ _ _ h]
  exact k _ _ _ _ (evalE_le _ _ a) (evalE_le _ _ a)

def claim_43 : Prop := ∀ x y z w,
    dE (x ⊓ y) (z ⊓ w) ≤ max (dE x z) (dE y w) ∧
    dE (prodH x y) (prodH z w) ≤ dE x z + dE y w ∧
    dE (hat luka x y) (hat luka z w) ≤ dE x z + dE y w

theorem prove_claim_43 : claim_43 := by
  intro x y z w
  simp only [hd_formula]
  have e : FirstLaw (· ⊓ ·) min := fun x y a _ => meet_E x y a
  exact ⟨estimate_first e x y z w _ (le_max_of_le_left dist_nonneg) (fun r s u v => min_dist_est r s u v),
    estimate_first prod_first x y z w _ (add_nonneg dist_nonneg dist_nonneg)
      (fun r s u v => prod_dist_est r s u v),
    estimate_first (strong_hat luka_tri luka_cont).first x y z w _ (add_nonneg dist_nonneg dist_nonneg)
      (fun r s u v => luka_dist_est r s u v)⟩

noncomputable def outsideDeg (x : H) (A : Set H) :=
  ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨅ y ∈ A, D x y r

theorem below_out {a : U} {x : H} {A : Set H} (p : x ∈ A) (l : a < deg A) :
    ∃ r > (0:ℝ), ∀ y ∉ A, a ≤ D x y r := by
  have k : a < outsideDeg x Aᶜ := l.trans_le (iInf₂_le_of_le x p le_rfl)
  obtain ⟨r,h⟩ := lt_iSup_iff.mp k
  obtain ⟨q,h⟩ := lt_iSup_iff.mp h
  exact ⟨r,q,fun y n => h.le.trans (iInf₂_le_of_le y n le_rfl)⟩

theorem deg_inter (A B : Set H) : min (deg A) (deg B) ≤ deg (A ∩ B) := by
  refine le_iInf fun x => le_iInf fun hx => le_of_forall_lt_imp_le_of_dense fun a h => ?_
  obtain ⟨r,p,l⟩ := below_out hx.1 (lt_min_iff.mp h).1
  obtain ⟨s,q,k⟩ := below_out hx.2 (lt_min_iff.mp h).2
  refine le_iSup₂_of_le (min r s) (lt_min p q) (le_iInf fun y => le_iInf fun hy => ?_)
  by_cases m : y ∈ A
  · exact (k y fun w => hy ⟨m,w⟩).trans
      ((Dnum x y).left.anti (EReal.coe_le_coe_iff.mpr (min_le_right _ _)))
  exact (l y m).trans ((Dnum x y).left.anti (EReal.coe_le_coe_iff.mpr (min_le_left _ _)))

theorem deg_union {ι : Type} (F : ι → Set H) : (⨅ i,deg (F i)) ≤ deg (⋃ i,F i) := by
  refine le_iInf fun x => le_iInf fun hx => ?_
  obtain ⟨i,p⟩ := mem_iUnion.mp hx
  exact (iInf_le (fun j => deg (F j)) i).trans (iInf₂_le_of_le x p
    (iSup₂_mono fun _ _ => le_iInf fun y => le_iInf fun n =>
      iInf₂_le_of_le y (fun h => n (mem_iUnion.mpr ⟨i,h⟩)) le_rfl))

def claim_44 : Prop := deg ∅ = ⊤ ∧ deg univ = ⊤ ∧
    (∀ A B, min (deg A) (deg B) ≤ deg (A ∩ B)) ∧
    ∀ (ι : Type) (F : ι → Set H), (⨅ i,deg (F i)) ≤ deg (⋃ i,F i)

theorem prove_claim_44 : claim_44 := by
  refine ⟨by simp [deg],?_,deg_inter,fun _ => deg_union⟩
  exact top_unique (le_iInf fun _ => le_iInf fun _ =>
    le_iSup₂_of_le 1 zero_lt_one (le_iInf fun y => le_iInf fun p => (p (mem_univ y)).elim))

def claim_45 : Prop :=
    (∀ x y : FReal, IsLUB {x,y} (maxR x y) ∧ ∀ a, eps (maxR x y) a = max (eps x a) (eps y a)) ∧
    ∀ x y : H,
      (∀ a, ⊥ < a → eps (Dnum x y) a = (delta x y a : EReal) ∧
        ∀ r, a ≤ D x y r ↔ r ≤ delta x y a) ∧
      (∀ r, D x y r = ⨆ a, ⨆ (_ : ⊥ < a), ⨆ (_ : r ≤ delta x y a), a) ∧
      Q x y = ⨆ a, ⨆ (_ : ⊥ < a), ⨆ (_ : 0 < delta x y a), a

theorem prove_claim_45 : claim_45 := ⟨fun x y => ⟨maxR_lub x y,maxR_eps x y⟩,fun x y =>
  ⟨fun _ p => ⟨d_eps _ _ p,d_cut _ _ p⟩,d_formula x y,q_formula x y⟩⟩

def claim_46 : Prop := ∀ a : U, ⊥ < a → a < halfU → ∀ v w : H,
    w.S a ≤ w.E a ∧ ((v.E a).val-(v.S a).val)/2 ≤ delta w v a ∧
       ∀ r : ℝ, 0 < r → r < ((v.E a).val-(v.S a).val)/2 → a ≤ D w v r

theorem prove_claim_46 : claim_46 := fun _ p l v w => ⟨small_order w l,gap_lower v w l,
  fun _ _ k => (d_cut _ _ p _).mpr (k.le.trans (gap_lower v w l))⟩

theorem scale_inj {c : U} (p : ⊥ < c) : Function.Injective (transH (sharp c)) := by
  intro x y h
  refine extH fun a l => Subtype.ext ?_
  have k := congrArg (fun z : H => (z.E a).val) h
  rw [scale_E _ _ l,scale_E _ _ l] at k
  exact mul_left_cancel₀ (show c.val ≠ 0 from (show 0 < c.val from p).ne') k

theorem out_image (x : H) (A : Set H) {c : U} (p : ⊥ < c) :
    let L := transH (sharp c)
    outsideDeg x (L ⁻¹' A)ᶜ = outsideDeg (L x) (range L \ A) ∧
      outsideDeg (L x) Aᶜ ≤ outsideDeg (L x) (range L \ A) := by
  let L := transH (sharp c)
  have h : 0 < c.val := p
  refine ⟨le_antisymm ?_ ?_,iSup₂_mono fun _ _ => le_iInf fun v => le_iInf fun hv =>
    iInf₂_le_of_le v hv.2 le_rfl⟩
  · refine iSup_le fun r => iSup_le fun hr => le_iSup₂_of_le (r*c.val) (mul_pos hr h)
      (le_iInf fun v => le_iInf fun hv => ?_)
    obtain ⟨⟨y,rfl⟩,k⟩ := hv
    refine iInf₂_le_of_le y k ?_
    rw [scale_D _ _ p,mul_div_cancel_right₀ _ h.ne']
  · refine iSup_le fun r => iSup_le fun hr => le_iSup₂_of_le (r/c.val) (div_pos hr h)
      (le_iInf fun y => le_iInf fun k => ?_)
    exact iInf₂_le_of_le (L y) ⟨⟨y,rfl⟩,k⟩ (scale_D _ _ p r).le

def claim_47 : Prop :=
    (∀ x, transH (sharp ⊥) x = ⊥) ∧ ∀ c : U, ⊥ < c →
    let L := transH (sharp c)
    Function.Injective L ∧
      (∀ x y a, ⊥ < a → ((L x).E a).val = c.val * (x.E a).val ∧
        ((L x).S a).val = c.val * (x.S a).val ∧ delta (L x) (L y) a = c.val * delta x y a) ∧
      (∀ x y r, 0 < r → D (L x) (L y) r = D x y (r/c.val)) ∧
      ∀ x A, outsideDeg x (L ⁻¹' A)ᶜ = outsideDeg (L x) (range L \ A) ∧
        outsideDeg (L x) Aᶜ ≤ outsideDeg (L x) (range L \ A)

theorem prove_claim_47 : claim_47 :=
  ⟨fun x => by rw [transH,sharp_bot,prod_strong.tri.zero'],fun _ p =>
    ⟨scale_inj p,fun x y _ h => ⟨scale_E _ _ h,scale_S _ _ h,scale_delta x y _ h⟩,
      fun x y r _ => scale_D x y p r, fun x A => out_image x A p⟩⟩

def claim_48 : Prop := ∀ q c d r : U, ⊥ < q → q < halfU → ⊥ < c → ∀ h : c < d, ∀ k : d < r,
    let x := twoLevel q r c (h.trans k).le
    let y := twoLevel q d c h.le
    Q x y = q ∧ ∀ a, ⊥ < a →
      x.E a = (if a ≤ q then r else c) ∧ y.E a = (if a ≤ q then d else c) ∧
      x.S a = (if a ≤ negU q then c else r) ∧ y.S a = (if a ≤ negU q then c else d) ∧
      (0 < delta x y a ↔ a ≤ q)

theorem prove_claim_48 : claim_48 := fun _ _ _ _ p l _ h k =>
  ⟨two_Q p l h k,fun _ u => ⟨twoE u,twoE u,twoS u,twoS u,two_delta l h k u⟩⟩

def claim_49 : Prop := ∀ (z : H) (a q c d r : U), ⊥ < q → q < a → a < halfU →
    z.S a < z.E a → ⊥ < c → ∀ h : c < d, ∀ k : d < r,
    let x := twoLevel q r c (h.trans k).le
    let y := twoLevel q d c h.le
    let L := transH z
    let A := {L y}ᶜ
    L x ≠ L y ∧ (L y).S a < (L y).E a ∧
      delta (L x) (L y) a = c.val*((z.E a).val-(z.S a).val) ∧
      0 < delta (L x) (L y) a ∧ Q x y = q ∧ Q x y < a ∧ a ≤ Q (L x) (L y) ∧
      deg (L ⁻¹' A) ≤ q ∧ a ≤ deg A ∧ deg (L ⁻¹' A) < deg A

theorem prove_claim_49 : claim_49 := by
  intro z a q c d r p l m w v h k x y L A
  obtain ⟨u,s,b,f⟩ := disrupt p l m w v h k
  have e : Q x y = q := two_Q p (l.trans m) h k
  have n : deg (L ⁻¹' A) ≤ q :=
    (deg_point (x:=x) (y:=y) (A:=L ⁻¹' A) u (fun j => j (mem_singleton _))).trans_eq e
  have g : a ≤ deg A := open_gap (p.trans l) m s
  refine ⟨u,s,b,?_,e,e.trans_lt l,f,n,g,n.trans_lt (l.trans_le g)⟩
  exact (mul_pos (show 0 < c.val from v) (sub_pos.mpr (show (z.S a).val < (z.E a).val from w))).trans_eq b.symm

def claim_50 : Prop := ∀ x : H, Dnum x x = constE 0 ↔ IsSharp x

theorem prove_claim_50 : claim_50 := by
  intro x
  constructor
  · intro h
    by_contra k
    obtain ⟨a,p,_,w⟩ := (prove_claim_14 x).2 k
    have z := d_eps x x p
    rw [h,epsConst _ _ p,EReal.coe_eq_coe_iff] at z
    have u : 0 < delta x x a := lt_max_of_lt_left
      (lt_max_of_lt_left (sub_pos.mpr (show (x.S a).val < (x.E a).val from w)))
    exact u.ne z
  rintro ⟨r,rfl⟩
  refine epsExt fun a p => ?_
  rw [d_eps _ _ p,epsConst _ _ p,delta,sharpE _ p,sharpS _ p]
  simp

def claim_51 : Prop :=
    (∀ (W : HOp) (T : Op), Strong W T → LocalEnds W) ∧
    Weak (hat drastic) drastic ∧ FixSharp (hat drastic) ∧ ¬ LocalEnds (hat drastic)

theorem prove_claim_51 : claim_51 := by
  have h := weak_hat dr_tri drClosed
  refine ⟨fun _ _ e => (local_of_strong e).1,h,fun r s => ⟨_,h.compat r s⟩,?_⟩
  rintro ⟨F,G,k⟩
  exact prove_claim_8.2.2.2.2.2.2 ((prove_claim_16 _ F G _ h.tri k dr_tri h.compat).2.2)

theorem hat_order {T S : Op} (t : Tri T) (s : Tri S) : T ≤ S ↔ hat T ≤ hat S := by
  refine ⟨fun h x y => (hat_le_iff t).mpr fun a => (h _ _).trans (hat_above s _ _ a),
    fun h r u => sharp_le.mp ?_⟩
  rw [← hat_compatible t,← hat_compatible s]
  exact h _ _

def claim_52 : Prop :=
    (∀ T S : Op, Tri T → Tri S → (T ≤ S ↔ hat T ≤ hat S)) ∧
      ∀ T : Op, Tri T → T ≤ min ∧ ∀ x y, hat T x y ≤ x ⊓ y

theorem prove_claim_52 : claim_52 :=
  ⟨fun _ _ t s => hat_order t s,fun _ t =>
    ⟨fun _ _ => le_min (t.fst _ _) (t.snd _ _),
      fun x y => le_inf ((hat_tri t).fst x y) ((hat_tri t).snd x y)⟩⟩

noncomputable def sqU (x : U) : U := ⟨x.val^2,sq_nonneg _,
  by nlinarith [x.property.1,x.property.2]⟩

noncomputable def sqrtU (x : U) : U := ⟨Real.sqrt x.val,Real.sqrt_nonneg _,
  Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using x.property.2⟩⟩

theorem sqrt_sqU (x : U) : sqrtU (sqU x) = x := Subtype.ext (Real.sqrt_sq x.property.1)

theorem sq_sqrtU (x : U) : sqU (sqrtU x) = x := Subtype.ext (Real.sq_sqrt x.property.1)

theorem sq_le {x y : U} : sqU x ≤ sqU y ↔ x ≤ y := by
  change x.val ^ 2 ≤ y.val ^ 2 ↔ x.val ≤ y.val
  constructor
  · intro p
    have k := Real.sqrt_le_sqrt p
    rwa [Real.sqrt_sq x.property.1,Real.sqrt_sq y.property.1] at k
  exact fun h => pow_le_pow_left₀ x.property.1 h 2

noncomputable def phiSq : U ≃o U := ⟨⟨sqU,sqrtU,sqrt_sqU,sq_sqrtU⟩,sq_le⟩

noncomputable def moved (r s : U) := sqrtU (luka (sqU r) (sqU s))

theorem sq_moved (r s : U) : sqU (moved r s) = luka (sqU r) (sqU s) := sq_sqrtU _

theorem sq_top : sqU ⊤ = ⊤ := phiSq.map_top

theorem moved_tri : Tri moved := by
  have p : Function.Injective sqU := phiSq.injective
  refine ⟨⟨fun x => p ?_,fun x y => p ?_,?_⟩,fun x y z => p ?_⟩
  · rw [sq_moved,sq_top,luka_tri.one]
  · rw [sq_moved,sq_moved,luka_tri.comm]
  · intro x y z w l h
    rw [← sq_le,sq_moved,sq_moved]
    exact luka_tri.mono (sq_le.mpr l) (sq_le.mpr h)
  simp only [sq_moved,luka_tri.assoc]

theorem moved_cont : Cont moved := by
  have m : Continuous sqU := Continuous.subtype_mk (by fun_prop) _
  have n : Continuous sqrtU := Continuous.subtype_mk (Real.continuous_sqrt.comp continuous_subtype_val) _
  exact n.comp (luka_cont.comp ((m.comp continuous_fst).prodMk (m.comp continuous_snd)))

noncomputable def fourF : U := ⟨4/5,by norm_num,by norm_num⟩

theorem moved_val : (moved fourF fourF).val = Real.sqrt 7 / 5 := by
  change Real.sqrt (max 0 ((4/5:ℝ)^2+(4/5:ℝ)^2-1)) = _
  rw [show max 0 ((4/5:ℝ)^2+(4/5:ℝ)^2-1) = 7/25 by norm_num,Real.sqrt_div (by norm_num)]
  norm_num

theorem luka_four : (luka fourF fourF).val = 3/5 := by norm_num [luka_val,fourF]

theorem moved_lt : moved fourF fourF < luka fourF fourF := by
  change (moved fourF fourF).val < (luka fourF fourF).val
  rw [moved_val,luka_four,div_lt_div_iff_of_pos_right (by norm_num),Real.sqrt_lt' (by norm_num)]
  norm_num

def claim_53 : Prop :=
    (∀ x, (phiSq x).val = x.val^2 ∧ (phiSq.symm x).val = Real.sqrt x.val) ∧
    (∀ r s, moved r s = phiSq.symm (luka (phiSq r) (phiSq s)) ∧
      (moved r s).val = Real.sqrt (max 0 (r.val^2+s.val^2-1))) ∧
    Tri moved ∧ Cont moved ∧ (moved fourF fourF).val = Real.sqrt 7 / 5 ∧
    moved fourF fourF < luka fourF fourF ∧ (luka fourF fourF).val = 3/5 ∧
    hat moved (sharp fourF) (sharp fourF) < hat luka (sharp fourF) (sharp fourF) ∧
    ¬ hat luka ≤ hat moved

theorem prove_claim_53 : claim_53 := by
  have k : hat moved (sharp fourF) (sharp fourF) < hat luka (sharp fourF) (sharp fourF) := by
    rw [hat_compatible moved_tri,hat_compatible luka_tri,lt_iff_le_not_ge,sharp_le,sharp_le]
    exact ⟨moved_lt.le,moved_lt.not_ge⟩
  exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,moved_tri,moved_cont,moved_val,moved_lt,luka_four,
    k,fun h => k.not_ge (h _ _)⟩

def SegmentTri (T : Op) (a b : U) :=
  a < b ∧ T a a = a ∧ T b b = b ∧ ∀ e ∈ Ioo a b, T e e ≠ e

theorem idem_min {T : Op} (t : Tri T) (c : Cont T) {x e y : U}
    (l : x ≤ e) (p : e ≤ y) (k : T e e = e) : T x y = x := by
  have f : Continuous (fun r => T r e) := c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨z,_,h⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ e) f.continuousOn
    (show x ∈ Icc (T ⊥ e) (T e e) by rw [t.zero,k]; exact ⟨bot_le,l⟩)
  have v : T x e = x := by
    change T z e = x at h
    rw [← h,t.assoc,k]
  exact le_antisymm (t.fst _ _) (v.ge.trans (t.mono le_rfl p))

theorem tri_split {T : Op} (t : Tri T) (c : Cont T) {x y : U} (l : x ≤ y) :
    ((∃ e ∈ Icc x y, T e e = e) ∧ T x y = x) ∨
    ∃ a b, SegmentTri T a b ∧ x ∈ Ioo a b ∧ y ∈ Ioo a b ∧ T x y ∈ Icc a b := by
  by_cases k : ∃ e ∈ Icc x y, T e e = e
  · obtain ⟨e,⟨p,q⟩,h⟩ := k
    exact Or.inl ⟨⟨e,⟨p,q⟩,h⟩,idem_min t c p q h⟩
  right
  have cl : IsClosed (Idems T) := isClosed_eq (c.comp (continuous_id.prodMk continuous_id)) continuous_id
  let A := Iic x ∩ Idems T
  let B := Ici y ∩ Idems T
  let a := sSup A
  let b := sInf B
  have ha : a ∈ A := (isClosed_Iic.inter cl).sSup_mem ⟨⊥,show (⊥:U) ≤ x from bot_le,t.zero _⟩
  have hb : b ∈ B := (isClosed_Ici.inter cl).sInf_mem ⟨⊤,show y ≤ (⊤:U) from le_top,t.one _⟩
  have p : a < x := lt_of_le_not_ge ha.1 (fun h => k ⟨a,⟨h,(show a ≤ x from ha.1).trans l⟩,ha.2⟩)
  have q : y < b := lt_of_le_not_ge hb.1 (fun h => k ⟨b,⟨l.trans hb.1,h⟩,hb.2⟩)
  have o := p.trans_le l
  have r := l.trans_lt q
  refine ⟨a,b,⟨o.trans q,ha.2,hb.2,?_⟩,⟨p,r⟩,⟨o,q⟩,
    ⟨(show T a a = a from ha.2).ge.trans (t.mono p.le o.le),(t.fst _ _).trans r.le⟩⟩
  intro e he f
  rcases le_total e x with m|m
  · exact he.1.not_ge (le_sSup (s:=A) ⟨m,f⟩)
  rcases le_total y e with n|n
  · exact he.2.not_ge (sInf_le (s:=B) ⟨n,f⟩)
  exact k ⟨e,⟨m,n⟩,f⟩

def claim_54 : Prop := ∀ T : Op, Tri T → Cont T →
    (∀ x e y, x ≤ e → e ≤ y → T e e = e → T x y = min x y) ∧
    ∀ (x y : H) (a : U), ⊥ < a → x.E a ≤ y.E a →
      ((∃ e ∈ Icc (x.E a) (y.E a), T e e = e) ∧ (hat T x y).E a = x.E a) ∨
      ∃ u v, SegmentTri T u v ∧ x.E a ∈ Ioo u v ∧ y.E a ∈ Ioo u v ∧
        (hat T x y).E a ∈ Icc u v

theorem prove_claim_54 : claim_54 := by
  intro T t c
  refine ⟨fun _ _ _ p l k => (idem_min t c p l k).trans (min_eq_left (p.trans l)).symm,
    fun x y a p q => ?_⟩
  rw [(strong_hat t c).first _ _ _ p]
  exact tri_split t c q

noncomputable def partLo (x : U) : U := ⟨min (2*x.val) 1,le_min
  (mul_nonneg (by norm_num) x.property.1) zero_le_one,min_le_right _ _⟩

noncomputable def partHi (x : U) : U := ⟨max (2*x.val-1) 0,le_max_right _ _,
  max_le (by linarith [x.property.2]) zero_le_one⟩

noncomputable def combineU (x y : U) : U := ⟨(x.val+y.val)/2,by
  constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]⟩

theorem part_join (x : U) : combineU (partLo x) (partHi x) = x := by
  apply Subtype.ext
  change (min (2*x.val) 1 + max (2*x.val-1) 0)/2 = x.val
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem part_pair (x y : U) (p : x = ⊤ ∨ y = ⊥) :
    partLo (combineU x y) = x ∧ partHi (combineU x y) = y := by
  have h : x.val = 1 ∨ y.val = 0 := p.imp (congrArg Subtype.val) (congrArg Subtype.val)
  constructor
  · apply Subtype.ext
    change min (2*((x.val+y.val)/2)) 1 = x.val
    rw [min_def]
    rcases h with h|h <;> split <;> linarith [x.property.2,y.property.1]
  · apply Subtype.ext
    change max (2*((x.val+y.val)/2)-1) 0 = y.val
    rw [max_def]
    rcases h with h|h <;> split <;> linarith [x.property.2,y.property.1]

theorem part_inj {x y : U} (p : partLo x = partLo y) (q : partHi x = partHi y) : x = y := by
  exact (part_join x).symm.trans (by rw [p,q,part_join])

theorem part_ok (x : U) : partLo x = ⊤ ∨ partHi x = ⊥ := by
  rcases le_total 1 (2*x.val) with p|p
  · exact Or.inl (Subtype.ext (min_eq_right p))
  exact Or.inr (Subtype.ext (max_eq_right (sub_nonpos.mpr p)))

theorem part_mono : Monotone partLo ∧ Monotone partHi := by
  constructor
  · exact fun _ _ h => min_le_min (mul_le_mul_of_nonneg_left
      (show (_:U).val ≤ (_:U).val from h) (by norm_num : (0:ℝ) ≤ 2)) le_rfl
  exact fun _ _ h => max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (show (_:U).val ≤ (_:U).val from h) (by norm_num : (0:ℝ) ≤ 2)) 1) le_rfl

noncomputable def ordinal (x y : U) :=
  combineU (prodU (partLo x) (partLo y)) (luka (partHi x) (partHi y))

theorem ordinal_parts (x y : U) :
    partLo (ordinal x y) = prodU (partLo x) (partLo y) ∧
    partHi (ordinal x y) = luka (partHi x) (partHi y) := by
  apply part_pair
  rcases part_ok x with h|h
  · rcases part_ok y with k|k
    · left;rw [h,k,prod_tri.one]
    right;rw [k,luka_tri.zero']
  right;rw [h,luka_tri.zero]

theorem ord_low (x y : U) : partLo (ordinal x y) = prodU (partLo x) (partLo y) :=
  (ordinal_parts x y).1

theorem ord_high (x y : U) : partHi (ordinal x y) = luka (partHi x) (partHi y) :=
  (ordinal_parts x y).2

theorem ord_tri : Tri ordinal := by
  have top : partLo ⊤ = ⊤ ∧ partHi ⊤ = ⊤ := by
    constructor <;> apply Subtype.ext <;> norm_num [partLo,partHi]
  refine ⟨⟨fun x => part_inj ?_ ?_,fun x y => part_inj ?_ ?_,?_⟩,fun x y z => part_inj ?_ ?_⟩
  · rw [ord_low,top.1,prod_tri.one]
  · rw [ord_high,top.2,luka_tri.one]
  · rw [ord_low,ord_low,prod_tri.comm]
  · rw [ord_high,ord_high,luka_tri.comm]
  · intro x y z w p q
    have h := prod_tri.mono (part_mono.1 p) (part_mono.1 q)
    have k := luka_tri.mono (part_mono.2 p) (part_mono.2 q)
    exact div_le_div_of_nonneg_right (add_le_add (show (_:U).val ≤ (_:U).val from h)
      (show (_:U).val ≤ (_:U).val from k)) (by norm_num : (0:ℝ) ≤ 2)
  · simp only [ord_low,prod_tri.assoc]
  · simp only [ord_high,luka_tri.assoc]

theorem ord_cont : Cont ordinal := by
  have a : Continuous partLo := Continuous.subtype_mk (by fun_prop) _
  have b : Continuous partHi := Continuous.subtype_mk (by fun_prop) _
  have d : Continuous (Function.uncurry combineU) := by
    unfold Function.uncurry combineU
    exact Continuous.subtype_mk (by fun_prop) _
  exact d.comp ((prod_cont.comp ((a.comp continuous_fst).prodMk (a.comp continuous_snd))).prodMk
    (luka_cont.comp ((b.comp continuous_fst).prodMk (b.comp continuous_snd))))

noncomputable def oneF : U := ⟨1/5,by norm_num,by norm_num⟩

noncomputable def twoF : U := ⟨2/5,by norm_num,by norm_num⟩

noncomputable def threeD : U := ⟨3/10,by norm_num,by norm_num⟩

noncomputable def oneD : U := ⟨1/10,by norm_num,by norm_num⟩

theorem one_four : oneF ≤ fourF := by norm_num [oneF,fourF,Subtype.mk_le_mk]

theorem three_two : threeD ≤ twoF := by norm_num [threeD,twoF,Subtype.mk_le_mk]

noncomputable def stepX := twoLevel halfU fourF oneF one_four

noncomputable def stepZ := twoLevel halfU twoF threeD three_two

def claim_55 : Prop := Tri ordinal ∧ Cont ordinal ∧
    (∀ x y, partLo (ordinal x y) = prodU (partLo x) (partLo y) ∧
      partHi (ordinal x y) = luka (partHi x) (partHi y)) ∧
    ∀ a, ⊥ < a → (stepX.E a).val = (if a ≤ halfU then 4/5 else 1/5) ∧
      ((hat ordinal stepX stepX).E a).val = (if a ≤ halfU then 3/5 else 2/25)

theorem prove_claim_55 : claim_55 := by
  refine ⟨ord_tri,ord_cont,ordinal_parts,fun a p => ?_⟩
  rw [(strong_hat ord_tri ord_cont).first _ _ _ p,stepX,twoE p]
  split <;> norm_num [ordinal,combineU,partLo,partHi,prodU,luka_val,fourF,oneF]

theorem lbound (f : Fuz) (s : U) : f s ≤ ll f s :=
  le_iInf fun _ => le_iInf fun ht => f.anti ht.le

theorem rect_self (f : Fuz) (s : U) : rect s (f s) ≤ f :=
  (rect_le _ _ _).mpr (lbound f s)

theorem rect_mono {s t a b : U} (h : s ≤ t) (k : a ≤ b) : rect s a ≤ rect t b := by
  intro x
  simp only [rect_eval]
  by_cases p : x < s
  · simpa [p, p.trans_le h] using k
  · simp [p]

theorem step_dense (f : Fuz) : f = ⨆ r, rect r (f r) := by
  refine le_antisymm (fun x => ?_) (iSup_le (rect_self f))
  change f x ≤ (⨆ r, rect r (f r)) x
  rw [big_eval, ← f.right x, rr]
  exact iSup_le fun t => iSup_le fun ht => le_iSup_of_le t (by simp [rect_eval, ht])

theorem star_mono (T S : Op) {f g h k : Fuz} (p : f ≤ h) (q : g ≤ k) :
    starF T S f g ≤ starF T S h k :=
  star_le.mpr fun _ _ _ _ h₁ h₂ => term_le (h₁.trans p) (h₂.trans q)

theorem star_comm {T S : Op} (t : Tri T) (s : Tri S) (f g : Fuz) :
    starF T S f g = starF T S g f := by
  have h : ∀ x y, starF T S x y ≤ starF T S y x := by
    intro x y
    apply star_le.mpr
    intro u a v b p q
    rw [t.comm, s.comm]
    exact term_le q p
  exact le_antisymm (h _ _) (h _ _)

theorem star_pre {T S : Op} (t : Tri T) (s : Tri S) : PreT (starF T S) := by
  refine ⟨fun f => ?_, star_comm t s, star_mono T S⟩
  refine le_antisymm (star_le.mpr (fun _ _ _ _ h _ =>
    (rect_mono (t.fst _ _) (s.fst _ _)).trans h)) ?_
  conv_lhs => rw [step_dense f]
  apply iSup_le
  intro u
  have h : rect (T u ⊤) (S (f u) ⊤) ≤ starF T S f ⊤ := term_le (rect_self f u) le_top
  rwa [t.one, s.one] at h

theorem lim_join (f g : Fuz) (r : U) :
    ll (f ⊔ g : Fuz) r = max (ll f r) (ll g r) := by
  simp only [ll, join_eval]
  refine le_antisymm ?_ (max_le (iInf₂_mono fun _ _ => le_max_left _ _)
    (iInf₂_mono fun _ _ => le_max_right _ _))
  by_contra! h
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp ha
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hb
  obtain ⟨xr, hx⟩ := iInf_lt_iff.mp hx
  obtain ⟨yr, hy⟩ := iInf_lt_iff.mp hy
  have v := max_lt (lt_of_le_of_lt (f.anti (le_max_left x y)) hx)
    (lt_of_le_of_lt (g.anti (le_max_right x y)) hy)
  exact v.not_ge (iInf₂_le_of_le (max x y) (max_lt xr yr) le_rfl)

theorem prime_step (u a : U) (f g : Fuz) :
    rect u a ≤ f ⊔ g ↔ rect u a ≤ f ∨ rect u a ≤ g := by
  simp only [rect_le, lim_join, le_max_iff]

theorem star_join {T S : Op} (f g h : Fuz) :
    starF T S (f ⊔ g) h = starF T S f h ⊔ starF T S g h := by
  refine le_antisymm (star_le.mpr ?_) (sup_le (star_mono _ _ le_sup_left le_rfl)
    (star_mono _ _ le_sup_right le_rfl))
  intro r a v b p q
  rcases (prime_step _ _ _ _).mp p with hp | hp
  · exact le_sup_of_le_left (term_le hp q)
  · exact le_sup_of_le_right (term_le hp q)

theorem join_star {T S : Op} (t : Tri T) (s : Tri S) (h f g : Fuz) :
    starF T S h (f ⊔ g) = starF T S h f ⊔ starF T S h g := by
  rw [star_comm t s, star_join, star_comm t s f, star_comm t s g]

theorem star_fin {T S : Op} (t : Tri T) (s : Tri S) {ι : Type} (a : Finset ι)
    (p : ι → Fuz) (h : Fuz) : starF T S (a.sup p) h = a.sup (fun i => starF T S (p i) h) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, (star_pre t s).zero]
  | @insert i a _ ih => rw [Finset.sup_insert, star_join, ih, Finset.sup_insert]

def claim_56 : Prop := ∀ T S : Op, Tri T → Tri S → ∀ (ι : Type) (a : Finset ι) (p : ι → Fuz)
    (h : Fuz), starF T S (a.sup p) h = a.sup (fun i => starF T S (p i) h) ∧
      starF T S h (a.sup p) = a.sup (fun i => starF T S h (p i))

theorem prove_claim_56 : claim_56 := by
  intro T S t s ι a p h
  refine ⟨star_fin t s a p h,?_⟩
  rw [star_comm t s,star_fin t s]
  exact congrArg a.sup (funext fun i => star_comm t s _ _)

def claim_57 : Prop := ∀ W R : HOp, Residual W R →
    R = adjVal W ∧ (∀ P, Residual W P → P = R) ∧ ∀ x z, R x z = sSup {y | W x y ≤ z}

theorem prove_claim_57 : claim_57 := fun _ _ h =>
  ⟨residual_sup h,fun _ k => (residual_sup k).trans (residual_sup h).symm,
    fun x z => by rw [residual_sup h];rfl⟩

theorem adj_top {X : Type} [CompleteLattice X] {T : X → X → X}
    (t : Tri T) {u v : X} (h : u ≤ v) : adjVal T u v = ⊤ :=
  top_unique (le_sSup (s:={z | T u z ≤ v}) ((t.one u).le.trans h))

theorem adj_unit {X : Type} [CompleteLattice X] {T : X → X → X}
    (t : Tri T) (u : X) : adjVal T ⊤ u = u :=
  le_antisymm (sSup_le fun y k => (t.unit y).ge.trans k)
    (le_sSup (s:={z | T ⊤ z ≤ u}) (t.unit u).le)

theorem zero_rep {u : U} (p : u ≠ ⊥) : representU (sharp ⊥) u = ⊥ := by
  apply bot_unique
  by_contra! h
  have k := (repGC (sharp ⊥) u _).mp le_rfl
  rw [sharpE _ h] at k
  exact p (bot_unique k)

theorem sharp_adj {T : Op} {W : HOp} (t : Tri T) (c : LC T) (e : FirstLaw W T)
    (r s : U) : adjVal W (sharp r) (sharp s) = sharp (adjVal T r s) := by
  refine le_antisymm (sSup_le fun y h => hle.mpr fun a p => ?_) (le_sSup ?_)
  · have k := hle.mp (show W (sharp r) y ≤ sharp s from h) a p
    rw [e _ _ _ p,sharpE _ p,sharpE _ p] at k
    rw [sharpE _ p]
    exact (scalar_res t c r _ s).mp k
  · change W (sharp r) (sharp (adjVal T r s)) ≤ sharp s
    rw [(weak_of_law t e).compat, sharp_le]
    exact (scalar_res t c r _ s).mpr le_rfl

def claim_58 : Prop := ∀ T : Op, Tri T → Cont T →
    IsGreatest (MinImage (adjVal T) (sharp ⊥) (sharp ⊥) ⊥ (· = ·)) ⊥ ∧
    representU (adjVal (hat T) (sharp ⊥) (sharp ⊥)) ⊥ = ⊤ ∧
    sSup (MinImage (adjVal T) (sharp ⊥) (sharp ⊥) ⊥ (· = ·)) ≠
      representU (adjVal (hat T) (sharp ⊥) (sharp ⊥)) ⊥

theorem prove_claim_58 : claim_58 := by
  intro T t _
  have k : IsGreatest (MinImage (adjVal T) (sharp ⊥) (sharp ⊥) ⊥ (· = ·)) ⊥ := by
    refine ⟨⟨⊤,⊥,(adj_unit t ⊥).symm,by rw [zero_rep top_ne_bot, min_eq_left bot_le]⟩,?_⟩
    rintro _ ⟨u,v,p,rfl⟩
    have q : u ≠ ⊥ := fun z => bot_ne_top (p.trans (adj_top t (z.le.trans bot_le)))
    rw [zero_rep q];exact min_le_left _ _
  have h : representU (adjVal (hat T) (sharp ⊥) (sharp ⊥)) ⊥ = ⊤ :=
    top_unique ((repGC _ _ _).mpr bot_le)
  exact ⟨k,h,by rw [k.csSup_eq,h];exact bot_ne_top⟩

def claim_59 : Prop := ∀ T : Op, Tri T → Cont T →
    adjVal T ⊥ ⊥ = ⊤ ∧ adjVal T ⊥ ⊤ = ⊤ ∧ adjVal T ⊤ ⊤ = ⊤ ∧ adjVal T ⊤ ⊥ = ⊥

theorem prove_claim_59 : claim_59 :=
  fun _ t _ => ⟨adj_top t le_rfl,adj_top t bot_le,adj_top t le_rfl,adj_unit t _⟩

theorem step_numer : adjVal prodU fourF twoF = halfU := by
  have k := scalar_res prod_tri prod_cont.left
  have p := (k fourF (adjVal prodU fourF twoF) twoF).mpr le_rfl
  refine le_antisymm ?_ ((k _ _ _).mp ?_)
  · change (4/5:ℝ)*(adjVal prodU fourF twoF).val ≤ 2/5 at p
    change (adjVal prodU fourF twoF).val ≤ 1/2
    linarith
  change (4/5:ℝ)*(1/2) ≤ 2/5
  norm_num

theorem one_three : oneF ≤ threeD := by norm_num [oneF,threeD,Subtype.mk_le_mk]

theorem step_point {a : U} (p : ⊥ < a) :
    adjVal prodU (stepX.E a) (stepZ.E a) = if a ≤ halfU then halfU else ⊤ := by
  rw [stepX,stepZ,twoE p,twoE p]
  split
  · exact step_numer
  exact adj_top prod_tri one_three

theorem step_out {a : U} (p : ⊥ < a) :
    (prodH stepX (sharp halfU)).E a = if a ≤ halfU then twoF else oneD := by
  rw [prod_first _ _ _ p,stepX,twoE p,sharpE _ p]
  split <;> apply Subtype.ext <;> norm_num [prodU,twoF,fourF,oneF,oneD,halfU]

theorem step_best : IsGreatest {y | prodH stepX y ≤ stepZ} (sharp halfU) := by
  constructor
  · refine hle.mpr fun a p => ?_
    rw [step_out p,stepZ,twoE p]
    split
    · exact le_rfl
    norm_num [oneD,threeD,Subtype.mk_le_mk]
  intro y h
  refine hle.mpr fun a p => ?_
  let b := min a halfU
  have q : ⊥ < b := lt_min p half_pos
  have k := hle.mp (show prodH stepX y ≤ stepZ from h) b q
  rw [prod_first _ _ _ q,scalar_res prod_tri prod_cont.left,step_point q,
    ite_eq_left (min_le_right a halfU)] at k
  rw [sharpE _ p]
  exact (y.anti (min_le_left a halfU)).trans k

theorem step_res : adjVal prodH stepX stepZ = sharp halfU := step_best.csSup_eq

theorem step_bad : ¬ ∃ y : H, ∀ a, ⊥ < a → y.E a = adjVal prodU (stepX.E a) (stepZ.E a) := by
  rintro ⟨y,h⟩
  have l := y.anti half_lt.le
  rw [h _ bot_lt_top,h _ half_pos,step_point bot_lt_top,step_point half_pos,
    ite_eq_right half_lt.not_ge,ite_eq_left le_rfl] at l
  exact half_lt.not_ge l

theorem dr_no_res : ¬ ∃ R, Residual (hat drastic) R := by
  intro k
  obtain ⟨e,h,_⟩ := prove_claim_19 _ _ dr_tri (weak_hat dr_tri drClosed)
  exact dr_no_lc (e.mpr (h.mpr k)).left

def claim_60 : Prop :=
    (∀ a, ⊥ < a → stepX.E a = (if a ≤ halfU then fourF else oneF) ∧
      stepZ.E a = (if a ≤ halfU then twoF else threeD) ∧
      adjVal prodU (stepX.E a) (stepZ.E a) = (if a ≤ halfU then halfU else ⊤) ∧
      (prodH stepX (sharp halfU)).E a = (if a ≤ halfU then twoF else oneD)) ∧
    (¬ ∃ y : H, ∀ a, ⊥ < a → y.E a = adjVal prodU (stepX.E a) (stepZ.E a)) ∧
    IsGreatest {y | prodH stepX y ≤ stepZ} (sharp halfU) ∧
    adjVal prodH stepX stepZ = sharp halfU ∧
    (∀ T : Op, Tri T → Cont T → ∀ r s,
      adjVal (hat T) (sharp r) (sharp s) = sharp (adjVal T r s)) ∧
    ¬ ∃ R, Residual (hat drastic) R

theorem prove_claim_60 : claim_60 :=
  ⟨fun _ p => ⟨twoE p,twoE p,step_point p,step_out p⟩,step_bad,step_best,step_res,
    fun _ t c => sharp_adj t c.left (strong_hat t c).first,dr_no_res⟩

theorem mixed {T : Op} {W : HOp} (t : Tri T) (e : FirstLaw W T) (r q : U) :
    W (sharp r) (box q) = tile r q := by
  refine extH fun a p => ?_
  rw [e _ _ _ p,sharpE _ p,boxE,tile_E _ _ p]
  split
  · exact t.one _
  exact t.zero' _

def claim_61 : Prop := ∀ (T : Op) (W : HOp), Tri T → Cont T → Strong W T →
    ∀ r q, W (sharp r) (box q) = tile r q ∧
      (∀ a, ⊥ < a → (W (sharp r) (box q)).E a = if a ≤ q then r else ⊥) ∧
      ∀ v, asReal (W (sharp r) (box q)) v = if v ≤ 0 then ⊤ else if v ≤ castU r then q else ⊥

theorem prove_claim_61 : claim_61 := by
  intro T W t _ e r q
  rw [mixed t e.first]
  exact ⟨rfl,fun _ p => tile_E _ _ p,tile_rep _ _⟩

theorem neg_box (q : U) : negH (box q) = box (negU q) := by
  refine extH fun a _ => ?_
  rw [neg_E,boxS,boxE]
  split <;> first | exact nBot | exact nTop

def claim_62 : Prop := ∀ r, negH (sharp r) = sharp (negU r) ∧ negH (box r) = box (negU r)

theorem prove_claim_62 : claim_62 := fun r => ⟨neg_sharp r,neg_box r⟩

def claim_63 : Prop := ∀ T : Op, Tri T → Cont T → ∀ r q : U, ⊥ < r → r < ⊤ → ⊥ < q → q < ⊤ →
    let L := adjVal (hat T) (sharp r) (box q)
    let R := adjVal (hat T) (box q) (sharp r)
    let n := adjVal T r ⊥
    n < ⊤ ∧ max r n < ⊤ ∧ ∀ a, ⊥ < a →
      L.E a = (if a ≤ q then ⊤ else n) ∧ R.E a = r ∧
      (L ⊔ R).E a = (if a ≤ q then ⊤ else max r n)

theorem prove_claim_63 : claim_63 := by
  intro T t c r q p k l _
  dsimp only
  have e := (strong_hat t c).first
  have n := neg_bound t c.left p
  rw [sharp_box_adj t c.left e,box_sharp_adj t e _ l]
  refine ⟨n,max_lt k n,fun a h => ⟨twoE h,sharpE _ h,?_⟩⟩
  rw [join_E,twoE h,sharpE _ h]
  split
  · exact max_eq_left le_top
  exact max_comm _ _

def DivisibleH (W : HOp) := ∀ x z, W x (adjVal W x z) = x ⊓ z

theorem step_meet {a : U} (p : ⊥ < a) :
    (stepX ⊓ stepZ).E a = if a ≤ halfU then twoF else oneF := by
  rw [meet_E,stepX,stepZ,twoE p,twoE p]
  split
  · exact min_eq_right (show (2/5:ℝ) ≤ 4/5 by norm_num)
  exact min_eq_left one_three

def claim_64 : Prop :=
    (∀ a, ⊥ < a →
      (hat prodU stepX (adjVal (hat prodU) stepX stepZ)).E a = (if a ≤ halfU then twoF else oneD) ∧
      (stepX ⊓ stepZ).E a = (if a ≤ halfU then twoF else oneF)) ∧
    hat prodU stepX (adjVal (hat prodU) stepX stepZ) ≠ stepX ⊓ stepZ ∧ ¬ DivisibleH (hat prodU)

theorem prove_claim_64 : claim_64 := by
  unfold claim_64
  rw [hat_prod,step_res]
  have k : prodH stepX (sharp halfU) ≠ stepX ⊓ stepZ := by
    intro h
    have u := congrArg (fun x : H => (x.E ⊤).val) h
    rw [step_out bot_lt_top,step_meet bot_lt_top,ite_eq_right half_lt.not_ge,
      ite_eq_right half_lt.not_ge] at u
    norm_num [oneD,oneF] at u
  exact ⟨fun _ p => ⟨step_out p,step_meet p⟩,k,fun h => k (by rw [← step_res];exact h _ _)⟩

def claim_65 : Prop :=
    (∀ r, (prodU r r = r ↔ r = ⊥ ∨ r = ⊤) ∧ (luka r r = r ↔ r = ⊥ ∨ r = ⊤)) ∧
    ∀ x : H, (∀ a, ⊥ < a → x.E a = ⊥ ∨ x.E a = ⊤) ↔ x = box (capH x)

theorem prove_claim_65 : claim_65 := by
  refine ⟨fun r => ⟨prod_id r,luka_id r⟩,fun x => ⟨bool_box x,fun h a _ => ?_⟩⟩
  rw [h,boxE]
  split <;> simp

def series {X : Type} (T : X → X → X) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => T (series T x n) x

def Arch {X : Type} [PartialOrder X] [BoundedOrder X] (T : X → X → X) : Prop :=
  ∀ x y, (∀ n, y ≤ series T x n) → x = ⊤ ∨ y = ⊥

theorem arch_iff {X : Type} [CompleteLattice X] (T : X → X → X) :
    Arch T ↔ ∀ x, x ≠ ⊤ → (⨅ n, series T x n) = ⊥ := by
  refine ⟨fun h x hx => (h x _ (fun n => iInf_le _ n)).resolve_left hx, ?_⟩
  intro h x y p
  by_cases e : x = ⊤
  · exact Or.inl e
  right
  exact bot_unique ((le_iInf p).trans_eq (h x e))

def iterT {X : Type} [Top X] (T : X → X → X) (x : X) : ℕ → X
  | 0 => ⊤
  | n+1 => series T x n

theorem iter_succ {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (t : PreT T) (x : X) (n : ℕ) : iterT T x (n+1) = T (iterT T x n) x := by
  cases n with
  | zero => exact (t.unit _).symm
  | succ _ => rfl

theorem product_power (x : U) (n : ℕ) : iterT prodU x n = x ^ n := by
  induction n with
  | zero => rw [iterT, pow_zero]; rfl
  | succ n ih => rw [iter_succ prod_tri.toPreT, ih, pow_succ]; rfl

theorem prod_arch : Arch prodU := by
  intro x y h
  by_cases p : x = ⊤
  · exact Or.inl p
  right
  by_contra e
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < y.val from bot_lt_iff_ne_bot.mpr e)
    (show x.val < 1 from lt_top_iff_ne_top.mpr p)
  have yn : y ≤ iterT prodU x n := by
    cases n with
    | zero => exact le_top
    | succ n => exact h n
  rw [product_power] at yn
  apply hn.not_ge
  rw [← Icc.coe_pow]
  exact yn

theorem box_lt {p q : U} : box p < box q ↔ p < q := by
  rw [lt_iff_le_not_ge,box_le,box_le,lt_iff_le_not_ge]

theorem box_mid {p : U} (h : ⊥ < p) (k : p < ⊤) :
    ⊥ < box p ∧ box p < ⊤ ∧ ¬ IsSharp (box p) := by
  refine ⟨by rw [← box_bot,box_lt];exact h,by rw [← box_top,box_lt];exact k,?_⟩
  rintro ⟨r,e⟩
  have a := congrArg (fun z : H => z.E p) e
  have b := congrArg (fun z : H => z.E ⊤) e
  rw [boxE,ite_eq_left le_rfl,sharpE _ h] at a
  rw [boxE,ite_eq_right k.not_ge,sharpE _ bot_lt_top] at b
  exact top_ne_bot (a.trans b.symm)

theorem box_id (q : U) : prodH (box q) (box q) = box q := by
  rw [box_mul prod_tri prod_first,min_self]

noncomputable def idBoxes (p : Ioo (0 : ℝ) 1) : H := box ⟨p.val,p.property.1.le,p.property.2.le⟩

def claim_66 : Prop :=
    (Function.Injective idBoxes ∧ range idBoxes = {x | prodH x x = x ∧ ¬ IsSharp x}) ∧
    (∀ r : U, ⊥ < r → StrictMono (prodU r) ∧ StrictMono (fun s => prodH (sharp r) (sharp s))) ∧
    ∃ x y z : H, ⊥ < x ∧ x < y ∧ y < z ∧ z < ⊤ ∧ prodH x y = prodH x z

theorem prove_claim_66 : claim_66 := by
  refine ⟨⟨fun p q e => Subtype.ext (congrArg (fun z : U => z.val) (box_inj e)),?_⟩,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨box_id _,(box_mid (p:=(⟨p.val,p.property.1.le,p.property.2.le⟩ : U))
        p.property.1 p.property.2).2.2⟩
    rintro ⟨h,k⟩
    have v : x ∈ Idems prodH := h
    rw [prove_claim_24.2.2] at v
    obtain ⟨q,rfl⟩ := v
    have a : ⊥ < q := bot_lt_iff_ne_bot.mpr fun p => k ⟨⊥,by rw [p,box_bot,sharp_bot]⟩
    have b : q < ⊤ := lt_top_iff_ne_top.mpr fun p => k ⟨⊤,by rw [p,box_top,sharp_top]⟩
    exact ⟨⟨q.val,a,b⟩,rfl⟩
  · intro r p
    have h : StrictMono (prodU r) := fun _ _ l => mul_lt_mul_of_pos_left
      (show (_:U).val < (_:U).val from l) (show 0 < r.val from p)
    refine ⟨h,fun x y l => ?_⟩
    dsimp only
    rw [prod_strong.compat,prod_strong.compat,lt_iff_le_not_ge,sharp_le,sharp_le]
    exact ⟨(h l).le,(h l).not_ge⟩
  obtain ⟨y,py,qy⟩ := exists_between half_lt
  obtain ⟨z,pz,qz⟩ := exists_between qy
  refine ⟨box halfU,box y,box z,(box_mid half_pos half_lt).1,box_lt.mpr py,
    box_lt.mpr pz,(box_mid (half_pos.trans (py.trans pz)) qz).2.1,?_⟩
  rw [box_mul prod_tri prod_first,box_mul prod_tri prod_first,min_eq_left py.le,
    min_eq_left (py.trans pz).le]

theorem idem_series {X : Type} {T : X → X → X} {x : X} (p : T x x = x) (n : ℕ) :
    series T x n = x := by
  induction n with
  | zero => rfl
  | succ n h => rw [series,h,p]

def claim_67 : Prop := Arch prodU ∧ ¬ Arch (min : Op) ∧ ¬ Arch prodH ∧
    ∀ q, ⊥ < q → q < ⊤ →
      (∀ n, series prodH (box q) n = box q) ∧ (⨅ n, series prodH (box q) n) = box q ∧ box q ≠ ⊥

theorem prove_claim_67 : claim_67 := by
  have l := box_mid half_pos half_lt
  refine ⟨prod_arch,fun h => half_pos.ne'
    ((h halfU halfU (fun n => (idem_series (T:=min) (min_self _) n).ge)).resolve_left half_lt.ne),
    fun h => l.1.ne' ((h (box halfU) (box halfU) (fun n =>
      (idem_series (box_id _) n).ge)).resolve_left l.2.1.ne),fun q p k =>
        ⟨idem_series (box_id q),?_,(box_mid p k).1.ne'⟩⟩
  simp only [idem_series (box_id q),iInf_const]

theorem inf_power (x : H) : (⨅ n, powH x n) = box (capH x) := by
  refine extH fun a p => ?_
  rw [iinf_E]
  refine le_antisymm ?_ (le_iInf fun n => ?_)
  · apply ge_of_tendsto (pow_lim_E x a)
    exact Eventually.of_forall fun n => iInf_le _ n
  rw [boxE,pow_E]
  split
  · rw [(cap_iff x).mp ‹_›,pow_oneU]
  exact bot_le

theorem pow_side {x : H} {a : U} (p : ⊥ < a) (h : a ≠ negU (capH x)) :
    Tendsto (fun n => (powH x n).S a) atTop (𝓝 ((box (capH x)).S a)) := by
  simp only [pow_S _ _ p,boxS]
  rcases lt_or_gt_of_ne h with k|k
  · rw [ite_eq_left k.le];exact pow_lim (cap_S_below k)
  rw [ite_eq_right k.not_ge]
  simp only [cap_S_above k,pow_oneU]
  exact tendsto_const_nhds

def claim_68 : Prop := ∀ x : H, capH x = representU x ⊤ ∧
    (⊥ < capH x → x.E (capH x) = ⊤) ∧ (⨅ n, powH x n) = box (capH x) ∧
    ∀ a, ⊥ < a →
    (∀ n : ℕ, (powH x n).E a = x.E a ^ n ∧ (powH x n).S a = x.S a ^ n) ∧
    Tendsto (fun n => (powH x n).E a) atTop (𝓝 ((box (capH x)).E a)) ∧
    (a < negU (capH x) → x.S a < ⊤) ∧ (negU (capH x) < a → x.S a = ⊤) ∧
    (a ≠ negU (capH x) → Tendsto (fun n => (powH x n).S a) atTop (𝓝 ((box (capH x)).S a)))

theorem prove_claim_68 : claim_68 := fun x =>
  ⟨cap_rep x,fun _ => (cap_iff x).mp le_rfl,inf_power x,fun a p =>
    ⟨fun n => ⟨pow_E x n a,pow_S x n p⟩,pow_lim_E x a,cap_S_below,cap_S_above,pow_side p⟩⟩

theorem tri_cap : capH triangle = ⊥ := by
  apply bot_unique
  by_contra! h
  exact (nsmall.mpr h).ne ((cap_iff triangle).mp le_rfl)

def claim_69 : Prop := (∀ a, triangle.E a = negU a ∧ triangle.S a = a) ∧
    capH triangle = ⊥ ∧ triangle.S ⊤ = ⊤ ∧ (⨅ n,powH triangle n) = ⊥ ∧
      ¬ ∃ y, Tendsto (powH triangle) atTop (@nhds H tauEp y)

theorem prove_claim_69 : claim_69 := by
  refine ⟨fun a => ⟨rfl,tri_S a⟩,tri_cap,tri_S ⊤,
    by rw [inf_power,tri_cap,box_bot],pow_bad ?_ ?_⟩
  · rw [tri_cap];exact bot_lt_top
  rw [tri_cap,nBot,tri_S];exact lt_irrefl _

end Audit.A5448
