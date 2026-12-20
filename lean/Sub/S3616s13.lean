import Mathlib
import Audit.A3616
import Audit.A3616s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3616s13

open Audit.A3616 Audit.A3616s13

set_option maxHeartbeats 100000 in
def coeffBridge {G : Type} (v : MonoidAlgebra (ZMod 2) G) : GroupRing (ZMod 2) G := fun g => v.coeff g

set_option maxHeartbeats 100000 in
theorem coeff_inj {G : Type} : Function.Injective (@coeffBridge G) := by
  intro x y h
  apply MonoidAlgebra.coeff_injective
  ext g
  exact congrFun h g

set_option maxHeartbeats 100000 in
theorem coeff_zero {G : Type} : coeffBridge (0 : MonoidAlgebra (ZMod 2) G) = 0 := rfl

set_option maxHeartbeats 100000 in
theorem coeff_one {G : Type} [Group G] [DecidableEq G] :
    coeffBridge (1 : MonoidAlgebra (ZMod 2) G) = 1 := by
  funext g
  change (1 : MonoidAlgebra (ZMod 2) G).coeff g = if g = 1 then 1 else 0
  rw [MonoidAlgebra.one_def,MonoidAlgebra.coeff_single_apply]
  by_cases hg : g = 1
  · subst g; simp only [ite_true]
  · simp only [hg,Ne.symm hg,ite_false]

set_option maxHeartbeats 100000 in
theorem coeff_mul {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (x y : MonoidAlgebra (ZMod 2) G) : coeffBridge (x*y) = coeffBridge x * coeffBridge y := by
  funext m
  change (x*y).coeff m = ∑ a : G, ∑ b : G, if a*b=m then x.coeff a*y.coeff b else 0
  rw [MonoidAlgebra.coeff_mul_antidiag x y m ((Finset.univ ×ˢ Finset.univ).filter (fun p : G × G => p.1*p.2=m))
      (by intro p; simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,and_self])]
  rw [Finset.sum_filter,Finset.sum_product]

set_option maxHeartbeats 100000 in
theorem coeff_pow {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (x : MonoidAlgebra (ZMod 2) G) (n : ℕ) : coeffBridge (x^n) = (coeffBridge x)^n := by
  induction n with
  | zero => rw [pow_zero,coeff_one]; rfl
  | succ n ih => rw [pow_succ',coeff_mul,ih]; rfl

set_option maxHeartbeats 100000 in
theorem coeff_single {G : Type} [Group G] [DecidableEq G] (g : G) :
    coeffBridge (MonoidAlgebra.single g (1 : ZMod 2)) = groupRingOf (ZMod 2) g := by
  funext h
  change (MonoidAlgebra.single g (1 : ZMod 2)).coeff h = if h = g then 1 else 0
  rw [MonoidAlgebra.coeff_single_apply]
  by_cases he : h = g
  · subst h; simp only [ite_true]
  · simp only [he,Ne.symm he,ite_false]

set_option maxHeartbeats 100000 in
theorem coeff_add {G : Type} (x y : MonoidAlgebra (ZMod 2) G) :
    coeffBridge (x+y) = coeffBridge x + coeffBridge y := rfl

set_option maxHeartbeats 100000 in
theorem order_surj (k : ℕ) [NeZero k] : Function.Surjective (dihedralOrder k) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rintro (z|z)
  · let i : Fin (2*k) := ⟨z.val,by have := ZMod.val_lt z; omega⟩
    refine ⟨i,?_⟩
    have hi : i.val < k := ZMod.val_lt z
    simp only [dihedralOrder,hi,ite_true,DihedralGroup.r_pow,one_mul]
    change DihedralGroup.r ((z.val:ℕ) : ZMod k) = DihedralGroup.r z
    rw [ZMod.natCast_zmod_val]
  · let i : Fin (2*k) := ⟨k+z.val,by have := ZMod.val_lt z; omega⟩
    refine ⟨i,?_⟩
    have hi : ¬ i.val < k := by change ¬ k+z.val<k; omega
    simp only [dihedralOrder,hi,ite_false,DihedralGroup.r_pow,one_mul,DihedralGroup.sr_mul_r,zero_add]
    change DihedralGroup.sr (((k+z.val-k):ℕ) : ZMod k) = DihedralGroup.sr z
    rw [show k+z.val-k=z.val by omega,ZMod.natCast_zmod_val]

set_option maxHeartbeats 100000 in
noncomputable def orderEquiv (k : ℕ) [NeZero k] : Fin (2*k) ≃ DihedralGroup k :=
  Equiv.ofBijective (dihedralOrder k) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨order_surj k,by rw [Fintype.card_fin,DihedralGroup.card]⟩)

set_option maxHeartbeats 100000 in
theorem selfdual_bridge (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ)
    (e : Fin n ≃ G) (v : MonoidAlgebra (ZMod 2) G) :
    grSelfDual (grCode v) ↔ IsSelfDual (rowSpace (sigmaMatrix e (coeffBridge v)) : Set (Fin n → ZMod 2)) := by
  let E := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e
  let C := rowSpace (sigmaMatrix e (coeffBridge v))
  have hmap : (grCode v).map E.toLinearMap = C := by
    unfold grCode C rowSpace
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective g
      refine ⟨i,?_⟩
      funext j
      change coeffBridge v ((e i)⁻¹ * e j) = grSigma v (e i) (e j)
      exact (grSigma_apply v (e i) (e j)).symm
    · rintro ⟨i,rfl⟩
      refine ⟨grSigma v (e i),⟨e i,rfl⟩,?_⟩
      funext j
      change grSigma v (e i) (e j) = coeffBridge v ((e i)⁻¹ * e j)
      exact grSigma_apply v (e i) (e j)
  have hmem (x : G → ZMod 2) : E x ∈ C ↔ x ∈ grCode v := by
    rw [← hmap,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  have hinner (x y : G → ZMod 2) : innerProd (E x) (E y) = y ⬝ᵥ x := by
    change (∑ i : Fin n,x (e i)*y (e i)) = ∑ g : G,y g*x g
    rw [Equiv.sum_comp e (fun g => x g*y g)]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  have hdual (x : G → ZMod 2) : E x ∈ codeDual (C : Set (Fin n → ZMod 2)) ↔ x ∈ grDual (grCode v) := by
    change (∀ y ∈ (C : Set (Fin n → ZMod 2)),innerProd (E x) y = 0) ↔ (∀ y ∈ grCode v, y ⬝ᵥ x = 0)
    constructor
    · intro h y hy
      rw [← hinner x y]
      exact h (E y) ((hmem y).mpr hy)
    · intro h y hy
      obtain ⟨z,rfl⟩ := E.surjective y
      rw [hinner]
      exact h z ((hmem z).mp hy)
  change grCode v = grDual (grCode v) ↔ (C : Set (Fin n → ZMod 2)) = codeDual (C : Set (Fin n → ZMod 2))
  constructor
  · intro H
    ext y
    obtain ⟨x,rfl⟩ := E.surjective y
    change E x ∈ C ↔ E x ∈ codeDual (C : Set (Fin n → ZMod 2))
    rw [hmem,hdual]
    exact Iff.of_eq (congrArg (fun S : Submodule (ZMod 2) (G → ZMod 2) => x ∈ S) H)
  · intro H
    apply Submodule.ext
    intro x
    rw [← hmem,← hdual]
    change E x ∈ (C : Set (Fin n → ZMod 2)) ↔ E x ∈ codeDual (C : Set (Fin n → ZMod 2))
    exact Iff.of_eq (congrArg (fun S : Set (Fin n → ZMod 2) => E x ∈ S) H)

set_option maxHeartbeats 100000 in
theorem point_bridge (k : ℕ) [NeZero k] :
    let a : DihedralGroup k := DihedralGroup.sr 0
    let b : DihedralGroup k := DihedralGroup.r 1
    let v : MonoidAlgebra (ZMod 2) (DihedralGroup k) := 1 + MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1
    (v*v ≠ 0 ∧ grSelfDual (grCode v)) ↔
    let w : GroupRing (ZMod 2) (DihedralGroup k) := (1 : ZMod 2) • groupRingOf (ZMod 2) (1 : DihedralGroup k) + groupRingOf (ZMod 2) (a*b)
    let c : GroupRing (ZMod 2) (DihedralGroup k) := 1 + groupRingOf (ZMod 2) (a*b)
    w^2 ≠ 0 ∧ IsSelfDual (rowSpace (sigmaMatrix (dihedralOrder k) c) : Set (Fin (2*k) → ZMod 2)) := by
  dsimp only
  let a : DihedralGroup k := DihedralGroup.sr 0
  let b : DihedralGroup k := DihedralGroup.r 1
  let v : MonoidAlgebra (ZMod 2) (DihedralGroup k) := 1 + MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1
  let c : GroupRing (ZMod 2) (DihedralGroup k) := 1 + groupRingOf (ZMod 2) (a*b)
  let w : GroupRing (ZMod 2) (DihedralGroup k) := (1 : ZMod 2) • groupRingOf (ZMod 2) (1 : DihedralGroup k) + groupRingOf (ZMod 2) (a*b)
  change (v*v ≠ 0 ∧ grSelfDual (grCode v)) ↔ w^2 ≠ 0 ∧ IsSelfDual (rowSpace (sigmaMatrix (dihedralOrder k) c) : Set (Fin (2*k) → ZMod 2))
  have hc : coeffBridge v = c := by
    unfold v c
    rw [MonoidAlgebra.single_mul_single,mul_one,coeff_add,coeff_one,coeff_single]
  have hw : w = c := by
    unfold w c
    congr 1
    funext g
    change (1 : ZMod 2)*(if g=1 then 1 else 0) = if g=1 then 1 else 0
    rw [one_mul]
  have he : (v*v ≠ 0) ↔ w^2 ≠ 0 := by
    rw [← (coeff_inj (G:=DihedralGroup k)).ne_iff,coeff_zero,← pow_two,coeff_pow,hc,hw]
  have hh := selfdual_bridge (DihedralGroup k) (2*k) (orderEquiv k) v
  rw [hc] at hh
  change grSelfDual (grCode v) ↔ IsSelfDual (rowSpace (sigmaMatrix (dihedralOrder k) c) : Set (Fin (2*k) → ZMod 2)) at hh
  exact and_congr he hh

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3616.claim_13 ↔ Audit.A3616s13.claim_1 := by
  unfold Audit.A3616.claim_13 Audit.A3616s13.claim_1
  constructor
  · intro H k hk
    letI : NeZero k := ⟨by omega⟩
    exact (point_bridge k).mp (H k hk _ rfl)
  · intro H k _ hk v hv
    subst v
    exact (point_bridge k).mpr (H k hk)

end Sub.S3616s13
