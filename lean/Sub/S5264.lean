import Audit.A5183
import Audit.A5183s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5264

open scoped Classical

abbrev Pt := Audit.A5183.Pt

noncomputable def toPt (U : ℝ → ℝ → ℝ)
    (hcl : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ U x y ∧ U x y ≤ 1)
    (x y : Pt) : Pt :=
  ⟨U x.1 y.1, hcl x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2⟩

noncomputable def extPt (U : Pt → Pt → Pt) (x y : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (0:ℝ) 1 then
    if hy : y ∈ Set.Icc (0:ℝ) 1 then (U ⟨x, hx⟩ ⟨y, hy⟩).1 else 0
  else 0

theorem extPt_of_mem (U : Pt → Pt → Pt) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    extPt U x y = (U ⟨x, hx⟩ ⟨y, hy⟩).1 := by
  simp [extPt, hx, hy]

theorem toPt_two {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (he0 : 0 ≤ e) (hea : e ≤ a) (haf : a ≤ f) (hf1 : f ≤ 1)
    (hcl : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ U x y ∧ U x y ≤ 1)
    (hcomm : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → U x y = U y x)
    (hassoc : ∀ x y z, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      U (U x y) z = U x (U y z))
    (hinc2 : ∀ x y₁ y₂, 0 ≤ x → x ≤ 1 → 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 → U x y₁ ≤ U x y₂)
    (hlow : ∀ x, 0 ≤ x → x ≤ a → U e x = x)
    (hup : ∀ x, a ≤ x → x ≤ 1 → U f x = x) :
    Audit.A5183.Two (toPt U hcl)
      ⟨e, ⟨he0, le_trans hea (le_trans haf hf1)⟩⟩
      ⟨a, ⟨le_trans he0 hea, le_trans haf hf1⟩⟩
      ⟨f, ⟨le_trans he0 (le_trans hea haf), hf1⟩⟩ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply Subtype.ext
    exact hcomm x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2
  · intro x y z
    apply Subtype.ext
    change U (U x.1 y.1) z.1 = U x.1 (U y.1 z.1)
    exact hassoc x.1 y.1 z.1 x.2.1 x.2.2 y.2.1 y.2.2 z.2.1 z.2.2
  · intro z x y hxy
    change U z.1 x.1 ≤ U z.1 y.1
    exact hinc2 z.1 x.1 y.1 z.2.1 z.2.2 x.2.1 hxy y.2.2
  · change e ≤ a
    exact hea
  · change a ≤ f
    exact haf
  · intro x hx
    apply Subtype.ext
    change U e x.1 = x.1
    exact hlow x.1 x.2.1 hx
  · intro x hx
    apply Subtype.ext
    change U f x.1 = x.1
    exact hup x.1 hx x.2.2

theorem isTwo_he0 {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) : 0 ≤ e := by
  rcases h with ⟨h1, _, _, _, _, _, _, _, _, _, _⟩
  exact h1

theorem isTwo_hea {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) : e ≤ a := by
  rcases h with ⟨_, h1, _, _, _, _, _, _, _, _, _⟩
  exact h1

theorem isTwo_haf {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) : a ≤ f := by
  rcases h with ⟨_, _, h1, _, _, _, _, _, _, _, _⟩
  exact h1

theorem isTwo_hf1 {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) : f ≤ 1 := by
  rcases h with ⟨_, _, _, h1, _, _, _, _, _, _, _⟩
  exact h1

theorem isTwo_he1 {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) : e ≤ 1 := by
  rcases h with ⟨_, hea, haf, hf1, _, _, _, _, _, _, _⟩
  exact le_trans hea (le_trans haf hf1)

theorem isTwo_hcl {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) :
    ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ U x y ∧ U x y ≤ 1 := by
  rcases h with ⟨_, _, _, _, h1, _, _, _, _, _, _⟩
  exact h1

theorem isTwo_comm {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) :
    ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → U x y = U y x := by
  rcases h with ⟨_, _, _, _, _, h1, _, _, _, _, _⟩
  exact h1

theorem isTwo_assoc {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) :
    ∀ x y z, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      U (U x y) z = U x (U y z) := by
  rcases h with ⟨_, _, _, _, _, _, h1, _, _, _, _⟩
  exact h1

theorem isTwo_inc1 {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) :
    ∀ x₁ x₂ y, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 → 0 ≤ y → y ≤ 1 → U x₁ y ≤ U x₂ y := by
  rcases h with ⟨_, _, _, _, _, _, _, h1, _, _, _⟩
  exact h1

theorem isTwo_inc2 {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) :
    ∀ x y₁ y₂, 0 ≤ x → x ≤ 1 → 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 → U x y₁ ≤ U x y₂ := by
  rcases h with ⟨_, _, _, _, _, _, _, _, h1, _, _⟩
  exact h1

theorem isTwo_low {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) :
    ∀ x, 0 ≤ x → x ≤ a → U e x = x := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h1, _⟩
  exact h1

theorem isTwo_up {U : ℝ → ℝ → ℝ} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm U e f a) :
    ∀ x, a ≤ x → x ≤ 1 → U f x = x := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h1⟩
  exact h1

theorem twoOfPt {U : Pt → Pt → Pt} {e a f : Pt} (h : Audit.A5183.Two U e a f) :
    Audit.A5183s1.IsTwoUninorm (extPt U) e.1 f.1 a.1 := by
  have hea : e.1 ≤ a.1 := h.ea
  have haf : a.1 ≤ f.1 := h.af
  refine ⟨e.2.1, hea, haf, f.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx0 hx1 hy0 hy1
    rw [extPt_of_mem U ⟨hx0, hx1⟩ ⟨hy0, hy1⟩]
    exact (U ⟨x, ⟨hx0, hx1⟩⟩ ⟨y, ⟨hy0, hy1⟩⟩).2
  · intro x y hx0 hx1 hy0 hy1
    rw [extPt_of_mem U ⟨hx0, hx1⟩ ⟨hy0, hy1⟩, extPt_of_mem U ⟨hy0, hy1⟩ ⟨hx0, hx1⟩]
    exact congrArg Subtype.val (h.comm ⟨x, ⟨hx0, hx1⟩⟩ ⟨y, ⟨hy0, hy1⟩⟩)
  · intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
    let yP : Pt := ⟨y, ⟨hy0, hy1⟩⟩
    let zP : Pt := ⟨z, ⟨hz0, hz1⟩⟩
    have hL : extPt U (extPt U x y) z = (U (U xP yP) zP).1 := by
      rw [extPt_of_mem U xP.2 yP.2, extPt_of_mem U (U xP yP).2 zP.2]
    have hR : extPt U x (extPt U y z) = (U xP (U yP zP)).1 := by
      rw [extPt_of_mem U yP.2 zP.2, extPt_of_mem U xP.2 (U yP zP).2]
    rw [hL, hR]
    exact congrArg Subtype.val (h.assoc xP yP zP)
  · intro x₁ x₂ y hx10 hx12 hx21 hy0 hy1
    let x1P : Pt := ⟨x₁, ⟨hx10, le_trans hx12 hx21⟩⟩
    let x2P : Pt := ⟨x₂, ⟨le_trans hx10 hx12, hx21⟩⟩
    let yP : Pt := ⟨y, ⟨hy0, hy1⟩⟩
    rw [extPt_of_mem U x1P.2 yP.2, extPt_of_mem U x2P.2 yP.2]
    change (U x1P yP).1 ≤ (U x2P yP).1
    rw [h.comm x1P yP, h.comm x2P yP]
    exact h.inc yP (show x1P ≤ x2P from hx12)
  · intro x y₁ y₂ hx0 hx1 hy10 hy12 hy21
    let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
    let y1P : Pt := ⟨y₁, ⟨hy10, le_trans hy12 hy21⟩⟩
    let y2P : Pt := ⟨y₂, ⟨le_trans hy10 hy12, hy21⟩⟩
    rw [extPt_of_mem U xP.2 y1P.2, extPt_of_mem U xP.2 y2P.2]
    change (U xP y1P).1 ≤ (U xP y2P).1
    exact h.inc xP (show y1P ≤ y2P from hy12)
  · intro x hx0 hxa
    have hx1 : x ≤ 1 := le_trans hxa (le_trans haf f.2.2)
    let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
    rw [extPt_of_mem U e.2 xP.2]
    exact congrArg Subtype.val (h.lower xP (show xP ≤ a from hxa))
  · intro x hxa hx1
    have hx0 : 0 ≤ x := le_trans a.2.1 hxa
    let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
    rw [extPt_of_mem U f.2 xP.2]
    exact congrArg Subtype.val (h.upper xP (show a ≤ xP from hxa))

theorem lawsOfExt {U : Pt → Pt → Pt} {e f a : ℝ}
    (h : Audit.A5183s1.IsTwoUninorm (extPt U) e f a) :
    Audit.A5183.Laws U := by
  rcases h with ⟨he0, hea, haf, hf1, hcl, hcomm, hassoc, hinc1, hinc2, hlow, hup⟩
  have hval : ∀ x y : Pt, extPt U x.1 y.1 = (U x y).1 := by
    intro x y
    rw [extPt_of_mem U x.2 y.2]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    apply Subtype.ext
    have hc := hcomm x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2
    rw [hval x y, hval y x] at hc
    exact hc
  · intro x y z
    apply Subtype.ext
    have ha := hassoc x.1 y.1 z.1 x.2.1 x.2.2 y.2.1 y.2.2 z.2.1 z.2.2
    rw [hval x y, hval y z] at ha
    have h1 : extPt U (U x y).1 z.1 = (U (U x y) z).1 := by
      rw [extPt_of_mem U (U x y).2 z.2]
    have h2 : extPt U x.1 (U y z).1 = (U x (U y z)).1 := by
      rw [extPt_of_mem U x.2 (U y z).2]
    rw [h1, h2] at ha
    exact ha
  · intro z x y hxy
    have hi := hinc2 z.1 x.1 y.1 z.2.1 z.2.2 x.2.1 (show x.1 ≤ y.1 from hxy) y.2.2
    rw [hval z x, hval z y] at hi
    exact hi

theorem singleOfExt {U : Pt → Pt → Pt} {e f a : ℝ} {eP : Pt}
    (heP : eP.1 = e)
    (h : Audit.A5183s1.IsTwoUninorm (extPt U) e f a)
    (ha : a = 1) :
    Audit.A5183.Single U eP := by
  refine ⟨lawsOfExt h, ?_⟩
  intro x
  apply Subtype.ext
  have hlow := isTwo_low h x.1 x.2.1 (show x.1 ≤ a by rw [ha]; exact x.2.2)
  have he0 : 0 ≤ e := isTwo_he0 h
  have he1 : e ≤ 1 := isTwo_he1 h
  have heIcc : e ∈ Set.Icc (0:ℝ) 1 := ⟨he0, he1⟩
  rw [extPt_of_mem U heIcc x.2] at hlow
  have hsub : (⟨e, heIcc⟩ : Pt) = eP := Subtype.ext heP.symm
  rw [hsub] at hlow
  exact hlow

theorem singleBotOfExt {U : Pt → Pt → Pt} {e f a : ℝ} {fP : Pt}
    (hfP : fP.1 = f)
    (h : Audit.A5183s1.IsTwoUninorm (extPt U) e f a)
    (ha : a = 0) :
    Audit.A5183.Single U fP := by
  refine ⟨lawsOfExt h, ?_⟩
  intro x
  apply Subtype.ext
  have hup := isTwo_up h x.1 (show a ≤ x.1 by rw [ha]; exact x.2.1) x.2.2
  have hf0 : 0 ≤ f := le_trans (isTwo_he0 h) (le_trans (isTwo_hea h) (isTwo_haf h))
  have hf1 : f ≤ 1 := isTwo_hf1 h
  have hfIcc : f ∈ Set.Icc (0:ℝ) 1 := ⟨hf0, hf1⟩
  rw [extPt_of_mem U hfIcc x.2] at hup
  have hsub : (⟨f, hfIcc⟩ : Pt) = fP := Subtype.ext hfP.symm
  rw [hsub] at hup
  exact hup

theorem migToPt {U1 U2 : ℝ → ℝ → ℝ}
    (h1 : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ U1 x y ∧ U1 x y ≤ 1)
    (h2 : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ U2 x y ∧ U2 x y ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    Audit.A5183.migrative (toPt U1 h1) (toPt U2 h2) ⟨α, hα⟩ ↔
      ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → U1 (U2 α x) y = U1 x (U2 α y) := by
  constructor
  · intro m x y hx0 hx1 hy0 hy1
    exact congrArg Subtype.val (m ⟨x, ⟨hx0, hx1⟩⟩ ⟨y, ⟨hy0, hy1⟩⟩)
  · intro m x y
    apply Subtype.ext
    exact m x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2

theorem migOfPt {U V : Pt → Pt → Pt} {t : Pt} :
    Audit.A5183.migrative U V t ↔
      ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        extPt U (extPt V t.1 x) y = extPt U x (extPt V t.1 y) := by
  constructor
  · intro m x y hx0 hx1 hy0 hy1
    let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
    let yP : Pt := ⟨y, ⟨hy0, hy1⟩⟩
    have hL : extPt U (extPt V t.1 x) y = (U (V t xP) yP).1 := by
      rw [extPt_of_mem V t.2 xP.2, extPt_of_mem U (V t xP).2 yP.2]
    have hR : extPt U x (extPt V t.1 y) = (U xP (V t yP)).1 := by
      rw [extPt_of_mem V t.2 yP.2, extPt_of_mem U xP.2 (V t yP).2]
    rw [hL, hR]
    exact congrArg Subtype.val (m xP yP)
  · intro m x y
    apply Subtype.ext
    have hh := m x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2
    have hL : extPt U (extPt V t.1 x.1) y.1 = (U (V t x) y).1 := by
      rw [extPt_of_mem V t.2 x.2, extPt_of_mem U (V t x).2 y.2]
    have hR : extPt U x.1 (extPt V t.1 y.1) = (U x (V t y)).1 := by
      rw [extPt_of_mem V t.2 y.2, extPt_of_mem U x.2 (V t y).2]
    rw [hL, hR] at hh
    exact hh

theorem eqOnPt {U V : Pt → Pt → Pt} {α : Pt} :
    (∀ x : Pt, V α x = U α x) ↔
      ∀ x, 0 ≤ x → x ≤ 1 → extPt U α.1 x = extPt V α.1 x := by
  constructor
  · intro h x hx0 hx1
    let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
    rw [extPt_of_mem U α.2 xP.2, extPt_of_mem V α.2 xP.2]
    exact (congrArg Subtype.val (h xP)).symm
  · intro h x
    apply Subtype.ext
    have hh := h x.1 x.2.1 x.2.2
    have hL : extPt U α.1 x.1 = (U α x).1 := by rw [extPt_of_mem U α.2 x.2]
    have hR : extPt V α.1 x.1 = (V α x).1 := by rw [extPt_of_mem V α.2 x.2]
    rw [hL, hR] at hh
    exact hh.symm

theorem eqRow {U V : Pt → Pt → Pt} {t e : Pt} :
    (∀ x : Pt, U (V t e) x = V t x) ↔
      ∀ x, 0 ≤ x → x ≤ 1 → extPt U (extPt V t.1 e.1) x = extPt V t.1 x := by
  constructor
  · intro h x hx0 hx1
    let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
    have hL : extPt U (extPt V t.1 e.1) x = (U (V t e) xP).1 := by
      rw [extPt_of_mem V t.2 e.2, extPt_of_mem U (V t e).2 xP.2]
    have hR : extPt V t.1 x = (V t xP).1 := by rw [extPt_of_mem V t.2 xP.2]
    rw [hL, hR]
    exact congrArg Subtype.val (h xP)
  · intro h x
    apply Subtype.ext
    have hh := h x.1 x.2.1 x.2.2
    have hL : extPt U (extPt V t.1 e.1) x.1 = (U (V t e) x).1 := by
      rw [extPt_of_mem V t.2 e.2, extPt_of_mem U (V t e).2 x.2]
    have hR : extPt V t.1 x.1 = (V t x).1 := by rw [extPt_of_mem V t.2 x.2]
    rw [hL, hR] at hh
    exact hh

theorem solution : Audit.A5183.claim_1 ↔ Audit.A5183s1.claim_1 := by
  constructor
  · intro h U1 U2 e1 f1 a1 e2 f2 a2 α h1 h2 hα0 hα1 hM
    rcases h1 with ⟨he10, he1a, ha1f, hf11, hcl1, hcomm1, hassoc1, hinc11, hinc21, hlow1, hup1⟩
    rcases h2 with ⟨he20, he2a, ha2f, hf21, hcl2, hcomm2, hassoc2, hinc12, hinc22, hlow2, hup2⟩
    let e1P : Pt := ⟨e1, ⟨he10, le_trans he1a (le_trans ha1f hf11)⟩⟩
    let a1P : Pt := ⟨a1, ⟨le_trans he10 he1a, le_trans ha1f hf11⟩⟩
    let f1P : Pt := ⟨f1, ⟨le_trans he10 (le_trans he1a ha1f), hf11⟩⟩
    let e2P : Pt := ⟨e2, ⟨he20, le_trans he2a (le_trans ha2f hf21)⟩⟩
    let a2P : Pt := ⟨a2, ⟨le_trans he20 he2a, le_trans ha2f hf21⟩⟩
    let f2P : Pt := ⟨f2, ⟨le_trans he20 (le_trans he2a ha2f), hf21⟩⟩
    let αP : Pt := ⟨α, ⟨hα0, hα1⟩⟩
    have hT1 : Audit.A5183.Two (toPt U1 hcl1) e1P a1P f1P :=
      toPt_two he10 he1a ha1f hf11 hcl1 hcomm1 hassoc1 hinc21 hlow1 hup1
    have hT2 : Audit.A5183.Two (toPt U2 hcl2) e2P a2P f2P :=
      toPt_two he20 he2a ha2f hf21 hcl2 hcomm2 hassoc2 hinc22 hlow2 hup2
    have hmg : Audit.A5183.migrative (toPt U1 hcl1) (toPt U2 hcl2) αP :=
      (migToPt hcl1 hcl2 ⟨hα0, hα1⟩).mpr hM
    have hres := h (toPt U1 hcl1) (toPt U2 hcl2) e1P a1P f1P e2P a2P f2P αP hT1 hT2 hmg
    constructor
    · intro x hx0 hx1 hxle
      let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
      have hle : toPt U2 hcl2 αP xP ≤ a1P := hxle
      have hh := hres.1 xP hle
      exact congrArg Subtype.val hh
    · intro x hx0 hx1 hxge
      let xP : Pt := ⟨x, ⟨hx0, hx1⟩⟩
      have hge : a1P ≤ toPt U2 hcl2 αP xP := hxge
      have hh := hres.2 xP hge
      exact congrArg Subtype.val hh
  · intro h U V e a f d b g t hU hV hm
    have h1 : Audit.A5183s1.IsTwoUninorm (extPt U) e.1 f.1 a.1 := twoOfPt hU
    have h2 : Audit.A5183s1.IsTwoUninorm (extPt V) d.1 g.1 b.1 := twoOfPt hV
    have hmg : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        extPt U (extPt V t.1 x) y = extPt U x (extPt V t.1 y) := (migOfPt).mp hm
    have hres := h (extPt U) (extPt V) e.1 f.1 a.1 d.1 g.1 b.1 t.1 h1 h2 t.2.1 t.2.2 hmg
    constructor
    · intro x hx
      have hxle : extPt V t.1 x.1 ≤ a.1 := by
        rw [extPt_of_mem V t.2 x.2]
        exact hx
      have hh := hres.1 x.1 x.2.1 x.2.2 hxle
      apply Subtype.ext
      have hL : extPt V t.1 x.1 = (V t x).1 := by rw [extPt_of_mem V t.2 x.2]
      have hM : extPt U x.1 (extPt V t.1 e.1) = (U x (V t e)).1 := by
        rw [extPt_of_mem V t.2 e.2, extPt_of_mem U x.2 (V t e).2]
      rw [hL, hM] at hh
      exact hh
    · intro x hx
      have hxge : a.1 ≤ extPt V t.1 x.1 := by
        rw [extPt_of_mem V t.2 x.2]
        exact hx
      have hh := hres.2 x.1 x.2.1 x.2.2 hxge
      apply Subtype.ext
      have hL : extPt V t.1 x.1 = (V t x).1 := by rw [extPt_of_mem V t.2 x.2]
      have hM : extPt U x.1 (extPt V t.1 f.1) = (U x (V t f)).1 := by
        rw [extPt_of_mem V t.2 f.2, extPt_of_mem U x.2 (V t f).2]
      rw [hL, hM] at hh
      exact hh

end Sub.S5264
