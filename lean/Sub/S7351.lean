import Mathlib
import Audit.A6003

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7351

open Audit.A6003

theorem braceInv_exists {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) (a : X) :
    ∃ b : X, mu a b = 0 ∧ mu b a = 0 := by
  obtain ⟨h0l, h0r, hass, hinv, hax⟩ := hmu
  obtain ⟨b, hb⟩ := hinv a
  obtain ⟨c, hc⟩ := hinv b
  have hca : c = a := by
    calc c = mu 0 c := (h0l c).symm
      _ = mu (mu a b) c := by rw [hb]
      _ = mu a (mu b c) := hass a b c
      _ = mu a 0 := by rw [hc]
      _ = a := h0r a
  exact ⟨b, hb, by rw [← hca]; exact hc⟩

noncomputable def braceInv {X : Type} [AddCommGroup X] (mu : X → X → X) (hmu : isBraceMul mu)
    (a : X) : X :=
  (braceInv_exists hmu a).choose

theorem braceInv_mul_left {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) (a : X) :
    mu a (braceInv mu hmu a) = 0 :=
  (braceInv_exists hmu a).choose_spec.1

theorem braceInv_mul_right {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) (a : X) :
    mu (braceInv mu hmu a) a = 0 :=
  (braceInv_exists hmu a).choose_spec.2

theorem braceInv_eq_of_mul_eq_zero {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu)
    {a b : X} (hb : mu a b = 0) : b = braceInv mu hmu a := by
  have h := braceInv_mul_right hmu a
  have h0l := hmu.1
  have h0r := hmu.2.1
  have hass := hmu.2.2.1
  calc b = mu 0 b := (h0l b).symm
    _ = mu (mu (braceInv mu hmu a) a) b := by rw [h]
    _ = mu (braceInv mu hmu a) (mu a b) := hass _ a b
    _ = mu (braceInv mu hmu a) 0 := by rw [hb]
    _ = braceInv mu hmu a := h0r _

theorem brace_mul_eq_zero_comm {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu)
    {a b : X} (h : mu a b = 0) : mu b a = 0 := by
  have h0l := hmu.1
  have h0r := hmu.2.1
  have hass := hmu.2.2.1
  obtain ⟨c, hc⟩ := hmu.2.2.2.1 b
  have hca : c = a := by
    calc c = mu 0 c := (h0l c).symm
      _ = mu (mu a b) c := by rw [h]
      _ = mu a (mu b c) := hass a b c
      _ = mu a 0 := by rw [hc]
      _ = a := h0r a
  rw [← hca]
  exact hc

theorem braceInv_eq_of_mul_eq_zero_left {X : Type} [AddCommGroup X] {mu : X → X → X}
    (hmu : isBraceMul mu) {a b : X} (h : mu a b = 0) : a = braceInv mu hmu b :=
  braceInv_eq_of_mul_eq_zero hmu (brace_mul_eq_zero_comm hmu h)

theorem lam_zero_apply {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) (h : X) :
    lamFunB mu 0 h = h := by
  have h0l := hmu.1
  show mu 0 h - 0 = h
  rw [h0l h, sub_zero]

noncomputable def lamEquiv {X : Type} [AddCommGroup X] (mu : X → X → X) (hmu : isBraceMul mu) :
    X → X ≃+ X :=
  fun g =>
  { toFun := lamFunB mu g
    invFun := lamFunB mu (braceInv mu hmu g)
    left_inv := by
      intro h
      show lamFunB mu (braceInv mu hmu g) (lamFunB mu g h) = h
      rw [← lam_mul_aux hmu (braceInv mu hmu g) g h]
      rw [braceInv_mul_right hmu g, lam_zero_apply hmu]
    right_inv := by
      intro h
      show lamFunB mu g (lamFunB mu (braceInv mu hmu g) h) = h
      rw [← lam_mul_aux hmu g (braceInv mu hmu g) h]
      rw [braceInv_mul_left hmu g, lam_zero_apply hmu]
    map_add' := by
      intro b c
      exact lam_add_aux hmu g b c }

theorem lamEquiv_apply {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) (g h : X) :
    lamEquiv mu hmu g h = lamFunB mu g h := rfl

theorem lamEquiv_zero {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) :
    lamEquiv mu hmu 0 = AddEquiv.refl X := by
  apply AddEquiv.ext
  intro h
  rw [lamEquiv_apply, AddEquiv.refl_apply]
  exact lam_zero_apply hmu h

theorem lamEquiv_mul {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) (a b : X) :
    lamEquiv mu hmu (mu a b) = (lamEquiv mu hmu b).trans (lamEquiv mu hmu a) := by
  apply AddEquiv.ext
  intro h
  rw [lamEquiv_apply, AddEquiv.trans_apply, lamEquiv_apply, lamEquiv_apply]
  exact lam_mul_aux hmu a b h

theorem lamEquiv_symm {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu) (a : X) :
    (lamEquiv mu hmu a).symm = lamEquiv mu hmu (braceInv mu hmu a) := by
  apply AddEquiv.ext
  intro h
  rw [AddEquiv.symm_apply_eq]
  rw [lamEquiv_apply, lamEquiv_apply]
  rw [← lam_mul_aux hmu a (braceInv mu hmu a) h]
  rw [braceInv_mul_left hmu a, lam_zero_apply hmu]

theorem mem_lamGraph_iff {X : Type} [AddCommGroup X] {mu : X → X → X} (hmu : isBraceMul mu)
    (p : X × (X ≃+ X)) :
    p ∈ lamGraphB mu ↔ p.2 = lamEquiv mu hmu p.1 := by
  constructor
  · intro hp
    apply AddEquiv.ext
    intro h
    exact hp h
  · intro hp h
    rw [hp]
    rfl

theorem brace_regular {X : Type} [AddCommGroup X] (mu : X → X → X) (hmu : isBraceMul mu) :
    isRegularB (lamGraphB mu) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rw [mem_lamGraph_iff hmu]
      exact (lamEquiv_zero hmu).symm
    · intro x hx y hy
      rw [mem_lamGraph_iff hmu] at hx hy ⊢
      have h1 : (holMulB x y).1 = mu x.1 y.1 := by
        show x.1 + x.2 y.1 = mu x.1 y.1
        rw [hx]
        show x.1 + (mu x.1 y.1 - x.1) = mu x.1 y.1
        abel
      have h2 : (holMulB x y).2 = (lamEquiv mu hmu y.1).trans (lamEquiv mu hmu x.1) := by
        show y.2.trans x.2 = _
        rw [hx, hy]
      rw [h2, ← lamEquiv_mul hmu x.1 y.1, h1]
    · intro x hx
      rw [mem_lamGraph_iff hmu] at hx ⊢
      have h2 : (holInvB x).2 = (lamEquiv mu hmu x.1).symm := by
        show x.2.symm = _
        rw [hx]
      have h1 : (holInvB x).1 = braceInv mu hmu x.1 := by
        show -(x.2.symm x.1) = braceInv mu hmu x.1
        rw [hx, lamEquiv_symm, lamEquiv_apply]
        show -((mu (braceInv mu hmu x.1) x.1) - braceInv mu hmu x.1) = braceInv mu hmu x.1
        rw [braceInv_mul_right hmu x.1]
        abel
      rw [h2, h1, lamEquiv_symm]
  · intro w
    refine ⟨(braceInv mu hmu w, lamEquiv mu hmu (braceInv mu hmu w)), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_lamGraph_iff hmu]
    · show braceInv mu hmu w + lamEquiv mu hmu (braceInv mu hmu w) w = 0
      rw [lamEquiv_apply]
      show braceInv mu hmu w + (mu (braceInv mu hmu w) w - braceInv mu hmu w) = 0
      rw [add_sub_cancel]
      exact braceInv_mul_right hmu w
    · intro y hy
      obtain ⟨hyH, hyw⟩ := hy
      rw [mem_lamGraph_iff hmu] at hyH
      have h1 : mu y.1 w = 0 := by
        have h2 : y.1 + lamEquiv mu hmu y.1 w = mu y.1 w := by
          show y.1 + (mu y.1 w - y.1) = mu y.1 w
          abel
        rw [hyH] at hyw
        rw [h2] at hyw
        exact hyw
      have h3 : y.1 = braceInv mu hmu w := braceInv_eq_of_mul_eq_zero_left hmu h1
      exact Prod.ext h3 (by rw [hyH, h3])

theorem hol_inv_mem {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))} (hH : isHolSubB H)
    {x : X × (X ≃+ X)} (hx : x ∈ H) : holInvB x ∈ H :=
  hH.2.2 x hx

theorem hol_mul_mem {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))} (hH : isHolSubB H)
    {x y : X × (X ≃+ X)} (hx : x ∈ H) (hy : y ∈ H) : holMulB x y ∈ H :=
  hH.2.1 x hx y hy

theorem hol_mul_assoc {X : Type} [AddCommGroup X] (x y z : X × (X ≃+ X)) :
    holMulB (holMulB x y) z = holMulB x (holMulB y z) := by
  have h1 : (holMulB (holMulB x y) z).1 = (holMulB x (holMulB y z)).1 := by
    show x.1 + x.2 y.1 + (y.2.trans x.2) z.1 = x.1 + x.2 (y.1 + y.2 z.1)
    rw [map_add]
    abel
  have h2 : (holMulB (holMulB x y) z).2 = (holMulB x (holMulB y z)).2 := by
    show z.2.trans (y.2.trans x.2) = (z.2.trans y.2).trans x.2
    ext h
    rfl
  exact Prod.ext h1 h2

theorem hol_mul_one {X : Type} [AddCommGroup X] (x : X × (X ≃+ X)) :
    holMulB x (0, AddEquiv.refl X) = x := by
  have h1 : (holMulB x (0, AddEquiv.refl X)).1 = x.1 := by
    show x.1 + x.2 0 = x.1
    rw [map_zero, add_zero]
  have h2 : (holMulB x (0, AddEquiv.refl X)).2 = x.2 := by
    show (AddEquiv.refl X).trans x.2 = x.2
    ext h
    rfl
  exact Prod.ext h1 h2

theorem hol_one_mul {X : Type} [AddCommGroup X] (x : X × (X ≃+ X)) :
    holMulB (0, AddEquiv.refl X) x = x := by
  have h1 : (holMulB (0, AddEquiv.refl X) x).1 = x.1 := by
    show (0 : X) + (AddEquiv.refl X) x.1 = x.1
    rw [zero_add]
    rfl
  have h2 : (holMulB (0, AddEquiv.refl X) x).2 = x.2 := by
    show x.2.trans (AddEquiv.refl X) = x.2
    ext h
    rfl
  exact Prod.ext h1 h2

theorem hol_mul_inv {X : Type} [AddCommGroup X] (x : X × (X ≃+ X)) :
    holMulB x (holInvB x) = (0, AddEquiv.refl X) := by
  have h1 : (holMulB x (holInvB x)).1 = 0 := by
    show x.1 + x.2 (-(x.2.symm x.1)) = 0
    rw [map_neg, AddEquiv.apply_symm_apply]
    abel
  have h2 : (holMulB x (holInvB x)).2 = AddEquiv.refl X := by
    show x.2.symm.trans x.2 = AddEquiv.refl X
    exact AddEquiv.symm_trans_self x.2
  exact Prod.ext h1 h2


theorem hol_inv_mul {X : Type} [AddCommGroup X] (x : X × (X ≃+ X)) :
    holMulB (holInvB x) x = (0, AddEquiv.refl X) := by
  have h1 : (holMulB (holInvB x) x).1 = 0 := by
    show -(x.2.symm x.1) + x.2.symm x.1 = 0
    abel
  have h2 : (holMulB (holInvB x) x).2 = AddEquiv.refl X := by
    show x.2.trans x.2.symm = AddEquiv.refl X
    exact AddEquiv.self_trans_symm x.2
  exact Prod.ext h1 h2

theorem hol_mul_left_cancel {X : Type} [AddCommGroup X] {x y z : X × (X ≃+ X)}
    (h : holMulB x y = holMulB x z) : y = z := by
  have h1 : holMulB (holInvB x) (holMulB x y) = holMulB (holInvB x) (holMulB x z) := by
    rw [h]
  calc y = holMulB (0, AddEquiv.refl X) y := (hol_one_mul y).symm
    _ = holMulB (holMulB (holInvB x) x) y := by rw [hol_inv_mul]
    _ = holMulB (holInvB x) (holMulB x y) := hol_mul_assoc (holInvB x) x y
    _ = holMulB (holInvB x) (holMulB x z) := h1
    _ = holMulB (holMulB (holInvB x) x) z := (hol_mul_assoc (holInvB x) x z).symm
    _ = holMulB (0, AddEquiv.refl X) z := by rw [hol_inv_mul]
    _ = z := hol_one_mul z

theorem hol_regular_pi1 {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))}
    (hH : isRegularB H) (a : X) : ∃! x : X × (X ≃+ X), x ∈ H ∧ x.1 = a := by
  obtain ⟨hsub, hreg⟩ := hH
  have hex : ∃ x : X × (X ≃+ X), x ∈ H ∧ x.1 = a := by
    obtain ⟨x, hxH, hxw⟩ := (hreg a).exists
    refine ⟨holInvB x, hol_inv_mem hsub hxH, ?_⟩
    show -(x.2.symm x.1) = a
    have h2 : x.2 a = -x.1 := eq_neg_of_add_eq_zero_right hxw
    have h4 : a = x.2.symm (x.2 a) := (AddEquiv.symm_apply_apply x.2 a).symm
    rw [h4, h2, map_neg]
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  intro x hx
  have hxH : x ∈ H := hx.1
  have hx1 : x.1 = a := hx.2
  have hx'H : hex.choose ∈ H := hex.choose_spec.1
  have hx'1 : hex.choose.1 = a := hex.choose_spec.2
  have hzH : holMulB (holInvB hex.choose) x ∈ H := hol_mul_mem hsub (hol_inv_mem hsub hx'H) hxH
  have hz1 : (holMulB (holInvB hex.choose) x).1 = 0 := by
    show -(hex.choose.2.symm hex.choose.1) + hex.choose.2.symm x.1 = 0
    rw [hx1, hx'1]
    abel
  have hz0 : (holMulB (holInvB hex.choose) x).1 + (holMulB (holInvB hex.choose) x).2 0 = 0 := by
    rw [hz1]
    show (0 : X) + _ = 0
    rw [zero_add, map_zero]
  have hz := (hreg 0).choose_spec.2 _ ⟨hzH, hz0⟩
  have hzr : (hreg 0).choose = (0, AddEquiv.refl X) := by
    have h := (hreg 0).choose_spec.2 (0, AddEquiv.refl X) ⟨hsub.1, ?_⟩
    · exact h.symm
    · show (0 : X) + (AddEquiv.refl X) 0 = 0
      rw [zero_add]
      rfl
  calc x = holMulB (0, AddEquiv.refl X) x := (hol_one_mul x).symm
    _ = holMulB (holMulB hex.choose (holInvB hex.choose)) x := by rw [hol_mul_inv]
    _ = holMulB hex.choose (holMulB (holInvB hex.choose) x) := (hol_mul_assoc _ _ _)
    _ = holMulB hex.choose (hreg 0).choose := by rw [hz]
    _ = holMulB hex.choose (0, AddEquiv.refl X) := by rw [hzr]
    _ = hex.choose := hol_mul_one hex.choose

noncomputable def holPhi {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))} (hH : isRegularB H)
    (a : X) : X ≃+ X :=
  ((hol_regular_pi1 hH a).choose).2

theorem holPhi_mem {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))} (hH : isRegularB H)
    (a : X) : (a, holPhi hH a) ∈ H := by
  have h := (hol_regular_pi1 hH a).choose_spec
  have h2 : (hol_regular_pi1 hH a).choose = (a, holPhi hH a) := Prod.ext h.1.2 rfl
  rw [h2] at h
  exact h.1.1

theorem holPhi_unique {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))} (hH : isRegularB H)
    {a : X} {x : X × (X ≃+ X)} (hx : x ∈ H) (h1 : x.1 = a) : x = (a, holPhi hH a) := by
  have h := (hol_regular_pi1 hH a).choose_spec.2 x ⟨hx, h1⟩
  rw [h]
  exact Prod.ext ((hol_regular_pi1 hH a).choose_spec.1.2) rfl

theorem holPhi_zero {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))} (hH : isRegularB H) :
    holPhi hH 0 = AddEquiv.refl X := by
  have h := holPhi_unique hH (a := 0) (x := (0, AddEquiv.refl X)) hH.1.1 rfl
  exact (congrArg Prod.snd h).symm

theorem holPhi_mul {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))} (hH : isRegularB H)
    (a b : X) : holPhi hH (a + holPhi hH a b) = (holPhi hH b).trans (holPhi hH a) := by
  have hx : (a, holPhi hH a) ∈ H := holPhi_mem hH a
  have hy : (b, holPhi hH b) ∈ H := holPhi_mem hH b
  have hz : holMulB (a, holPhi hH a) (b, holPhi hH b) ∈ H := hol_mul_mem hH.1 hx hy
  have hz1 : (holMulB (a, holPhi hH a) (b, holPhi hH b)).1 = a + holPhi hH a b := rfl
  have h := holPhi_unique hH hz hz1
  exact (congrArg Prod.snd h).symm

noncomputable def braceFromRegular {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))}
    (hH : isRegularB H) (a b : X) : X :=
  a + holPhi hH a b

theorem braceFromRegular_isBrace {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))}
    (hH : isRegularB H) : isBraceMul (braceFromRegular hH) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    show 0 + holPhi hH 0 a = a
    rw [holPhi_zero]
    exact zero_add a
  · intro a
    show a + holPhi hH a 0 = a
    rw [map_zero, add_zero]
  · intro a b c
    simp only [braceFromRegular]
    rw [holPhi_mul, map_add, AddEquiv.trans_apply]
    abel
  · intro a
    refine ⟨-(holPhi hH a).symm a, ?_⟩
    show a + holPhi hH a (-(holPhi hH a).symm a) = 0
    rw [map_neg, AddEquiv.apply_symm_apply]
    abel
  · intro a b c
    simp only [braceFromRegular]
    rw [map_add]
    abel

theorem braceFromRegular_graph {X : Type} [AddCommGroup X] {H : Set (X × (X ≃+ X))}
    (hH : isRegularB H) : lamGraphB (braceFromRegular hH) = H := by
  ext p
  constructor
  · intro hp
    have h2 : p.2 = holPhi hH p.1 := by
      apply AddEquiv.ext
      intro h
      have h3 := hp h
      show p.2 h = holPhi hH p.1 h
      rw [h3]
      show p.1 + holPhi hH p.1 h - p.1 = holPhi hH p.1 h
      abel
    have h3 : p = (p.1, holPhi hH p.1) := Prod.ext rfl h2
    rw [h3]
    exact holPhi_mem hH p.1
  · intro hp
    intro h
    have h2 : p = (p.1, holPhi hH p.1) := holPhi_unique hH hp rfl
    rw [h2]
    simp only [braceFromRegular]
    abel

theorem brace_bijection {X : Type} [AddCommGroup X] (H : Set (X × (X ≃+ X))) (hH : isRegularB H) :
    ∃! mulH : X → X → X, isBraceMul mulH ∧ lamGraphB mulH = H := by
  refine ⟨braceFromRegular hH, ⟨braceFromRegular_isBrace hH, braceFromRegular_graph hH⟩, ?_⟩
  intro mulH' h'
  have hbrace' : isBraceMul mulH' := h'.1
  have hgraph' : lamGraphB mulH' = H := h'.2
  funext a b
  have hx : (a, lamEquiv mulH' hbrace' a) ∈ H := by
    rw [← hgraph']
    rw [mem_lamGraph_iff hbrace']
  have h2 : (a, lamEquiv mulH' hbrace' a) = (a, holPhi hH a) := holPhi_unique hH hx rfl
  have h3 : lamEquiv mulH' hbrace' a = holPhi hH a := congrArg Prod.snd h2
  show mulH' a b = a + holPhi hH a b
  rw [← h3]
  show mulH' a b = a + lamFunB mulH' a b
  show mulH' a b = a + (mulH' a b - a)
  abel

theorem conj_apply1 {X : Type} [AddCommGroup X] (φ : X ≃+ X) (y : X × (X ≃+ X)) :
    (holMulB (holMulB ((0, φ) : X × (X ≃+ X)) y) (holInvB ((0, φ) : X × (X ≃+ X)))).1 = φ y.1 := by
  simp [holMulB, holInvB]

theorem conj_apply2 {X : Type} [AddCommGroup X] (φ : X ≃+ X) (y : X × (X ≃+ X)) (h : X) :
    (holMulB (holMulB ((0, φ) : X × (X ≃+ X)) y) (holInvB ((0, φ) : X × (X ≃+ X)))).2 h
      = φ (y.2 (φ.symm h)) := by
  simp only [holMulB, holInvB, map_zero, neg_zero, AddEquiv.trans_apply]

theorem brace_conj_forward {X : Type} [AddCommGroup X] {mul mul2 : X → X → X}
    (hB : isBraceMul mul) (hB2 : isBraceMul mul2) {φ : X ≃+ X}
    (hφ : ∀ a b : X, φ (mul a b) = mul2 (φ a) (φ b)) {x : X × (X ≃+ X)}
    (hx : x ∈ lamGraphB mul2) :
    ∃ y ∈ lamGraphB mul,
      x = holMulB (holMulB ((0, φ) : X × (X ≃+ X)) y) (holInvB ((0, φ) : X × (X ≃+ X))) := by
  have hx2 : x.2 = lamEquiv mul2 hB2 x.1 := (mem_lamGraph_iff hB2 x).1 hx
  refine ⟨(φ.symm x.1, lamEquiv mul hB (φ.symm x.1)), ?_, ?_⟩
  · rw [mem_lamGraph_iff hB]
  · apply Prod.ext
    · rw [conj_apply1]
      exact (AddEquiv.apply_symm_apply φ x.1).symm
    · rw [hx2]
      apply AddEquiv.ext
      intro h
      rw [conj_apply2, lamEquiv_apply, lamEquiv_apply]
      rw [lamFunB, lamFunB]
      rw [map_sub, hφ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem brace_conj_backward {X : Type} [AddCommGroup X] {mul mul2 : X → X → X}
    (hB : isBraceMul mul) (hB2 : isBraceMul mul2) {φ : X ≃+ X}
    (hconj : ∀ x ∈ lamGraphB mul2, ∃ y ∈ lamGraphB mul,
      x = holMulB (holMulB ((0, φ) : X × (X ≃+ X)) y) (holInvB ((0, φ) : X × (X ≃+ X)))) :
    ∀ a b : X, φ (mul a b) = mul2 (φ a) (φ b) := by
  intro a b
  have hx : (φ a, lamEquiv mul2 hB2 (φ a)) ∈ lamGraphB mul2 := by
    rw [mem_lamGraph_iff hB2]
  obtain ⟨y, hy, hxy⟩ := hconj _ hx
  have hy2 : y.2 = lamEquiv mul hB y.1 := (mem_lamGraph_iff hB y).1 hy
  have hxy1 := congrArg Prod.fst hxy
  rw [conj_apply1] at hxy1
  have hy1 : y.1 = a := (φ.injective hxy1).symm
  have hxy2 := congrArg (fun e : X ≃+ X => e (φ b)) (congrArg Prod.snd hxy)
  rw [conj_apply2] at hxy2
  rw [AddEquiv.symm_apply_apply, hy2, hy1, lamEquiv_apply, lamEquiv_apply] at hxy2
  show φ (mul a b) = mul2 (φ a) (φ b)
  have hv2 : φ (lamFunB mul a b) = φ (mul a b) - φ a := map_sub φ (mul a b) a
  rw [hv2] at hxy2
  rw [lamFunB] at hxy2
  calc φ (mul a b) = φ (mul a b) - φ a + φ a := by abel
    _ = mul2 (φ a) (φ b) - φ a + φ a := by rw [hxy2]
    _ = mul2 (φ a) (φ b) := by abel

theorem solution : Audit.A6003.claim_1 := by
  intro A instA mul hB
  refine ⟨brace_regular mul hB, ?_, ?_⟩
  · intro H hH
    exact brace_bijection H hH
  · intro mul2 hB2 φ
    exact ⟨fun hφ x hx => brace_conj_forward hB hB2 hφ hx, fun hconj => brace_conj_backward hB hB2 hconj⟩

end Sub.S7351
