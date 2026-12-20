import Mathlib
import Audit.A2892
import Audit.A2892s74

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s74

open Audit.A2892 Audit.A2892s74

set_option maxHeartbeats 100000 in
def tripleBridge : MxT ≃ BinQuadForm × ℤ × ℤ where
  toFun t := (⟨t.f, t.g, t.l⟩, t.x, t.y)
  invFun t := ⟨t.1.α, t.1.β, t.1.γ, t.2.1, t.2.2⟩
  left_inv := by rintro ⟨f,g,l,x,y⟩; rfl
  right_inv := by rintro ⟨⟨f,g,l⟩,x,y⟩; rfl

set_option maxHeartbeats 100000 in
theorem root_bridge (C : ℤ) : mxRoots C 1 = hooleyRoots C := by
  ext m
  change (0 ≤ m ∧ m < 2*C ∧ 4*C ∣ m^2-1) ↔
    (0 ≤ m ∧ m < 2*C ∧ Int.ModEq (4*C) (m^2) 1)
  rw [Int.modEq_iff_dvd, show 1 - m^2 = -(m^2 - 1) by ring, Int.dvd_neg]

set_option maxHeartbeats 100000 in
theorem ord_bridge (C D : ℤ) (t : MxT) :
    t ∈ mxOrd 1 C D ↔ tripleBridge t ∈ hooleyQ C D := by
  change (0 < t.f ∧ 0 < t.l ∧ t.g^2 - 4*t.f*t.l = D ∧
    (1:ℤ) ∣ t.f ∧ (1:ℤ) ∣ t.y ∧ IsCoprime t.x t.y ∧
    t.f*t.x^2 + t.g*t.x*t.y + t.l*t.y^2 = 1*C) ↔
    ((0 < t.f ∧ 0 < t.l) ∧ t.g^2 - 4*t.f*t.l = D ∧
    Int.gcd t.x t.y = 1 ∧ t.f*t.x^2 + t.g*t.x*t.y + t.l*t.y^2 = C)
  simp only [one_dvd, true_and, one_mul, Int.isCoprime_iff_gcd_eq_one, and_assoc]

set_option maxHeartbeats 100000 in
theorem orbit_bridge (t : MxT) :
    tripleBridge '' {u | ∃ A, mxSL A ∧ mxAct t A = u} = hooleyOrbit (tripleBridge t) := by
  ext w
  constructor
  · rintro ⟨u,⟨A,hA,rfl⟩,rfl⟩
    exact ⟨⟨A.a,A.b,A.c,A.d,hA⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    let A : MxM := ⟨g.a,g.b,g.c,g.d⟩
    exact ⟨mxAct t A,⟨A,g.det_one,rfl⟩,rfl⟩

set_option maxHeartbeats 100000 in
theorem orbit_set_bridge (C D : ℤ) (S : Set MxT) :
    S ∈ mxOrbits mxSL (mxOrd 1 C D) ↔ tripleBridge.setCongr S ∈ hooleyOrbits C D := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨tripleBridge t,(ord_bridge C D t).mp ht,orbit_bridge t⟩
  · rintro ⟨t,ht,he⟩
    let u := tripleBridge.symm t
    refine ⟨u,(ord_bridge C D u).mpr ?_,?_⟩
    · simpa only [u,Equiv.apply_symm_apply] using ht
    · apply tripleBridge.setCongr.injective
      change tripleBridge '' S = tripleBridge '' {w | ∃ A, mxSL A ∧ mxAct u A = w}
      rw [orbit_bridge]
      change tripleBridge '' S = hooleyOrbit t at he
      simpa only [u,Equiv.apply_symm_apply] using he

set_option maxHeartbeats 100000 in
theorem bij_bridge (C D : ℤ) :
    Nonempty (↥(mxRoots C 1) ≃ ↥(mxOrbits mxSL (mxOrd 1 C D))) ↔
      ∃ f : ℤ → Set (BinQuadForm × ℤ × ℤ), Set.BijOn f (hooleyRoots C) (hooleyOrbits C D) := by
  classical
  let er : ↥(mxRoots C 1) ≃ ↥(hooleyRoots C) := Set.equivOfEq (root_bridge C)
  let ec : ↥(mxOrbits mxSL (mxOrd 1 C D)) ≃ ↥(hooleyOrbits C D) :=
    tripleBridge.setCongr.subtypeEquiv (orbit_set_bridge C D)
  constructor
  · rintro ⟨e⟩
    let g := er.symm.trans (e.trans ec)
    let f : ℤ → Set (BinQuadForm × ℤ × ℤ) := fun m =>
      if hm : m ∈ hooleyRoots C then (g ⟨m,hm⟩).val else ∅
    have hf (m : ℤ) (hm : m ∈ hooleyRoots C) : f m = (g ⟨m,hm⟩).val := by
      simp only [f,dif_pos hm]
    refine ⟨f,?_,?_,?_⟩
    · intro m hm
      rw [hf m hm]
      exact (g ⟨m,hm⟩).property
    · intro m hm n hn he
      rw [hf m hm,hf n hn] at he
      exact congrArg Subtype.val (g.injective (Subtype.ext he))
    · intro y hy
      obtain ⟨x,hx⟩ := g.surjective ⟨y,hy⟩
      exact ⟨x.val,x.property,(hf x.val x.property).trans (congrArg Subtype.val hx)⟩
  · rintro ⟨f,hf⟩
    exact ⟨er.trans ((Set.BijOn.equiv f hf).trans ec.symm)⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2892.claim_74 ↔ Audit.A2892s74.claim_1 := by
  unfold Audit.A2892.claim_74 Audit.A2892s74.claim_1
  constructor
  · intro h C D hC hD
    exact (bij_bridge C D).mp (h C D hC hD)
  · intro h C D hC hD
    exact (bij_bridge C D).mpr (h C D hC hD)

end Sub.S2892s74
