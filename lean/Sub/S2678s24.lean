import Mathlib
import Audit.A2678
import Audit.A2678s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s24

open Set Real Filter Audit.A2678

private noncomputable def ray24 {n : ℕ} (p : Multi n) (z : RV n) (j : Fin n) : ℝ → ℝ :=
  fun t => valR p (z + Pi.single j t)

private theorem line24 {n : ℕ} (p : Multi n) (z : RV n) (j : Fin n) (x : ℝ) :
    AnalyticAt ℝ (ray24 p z j) x ∧
    HasDerivAt (ray24 p z j)
      (ray24 (MvPolynomial.pderiv j p) z j x) x := by
  unfold ray24 valR
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C,MvPolynomial.pderiv_C,map_zero]
    exact ⟨analyticAt_const, hasDerivAt_const _ _⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, hp.2.add hq.2⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Derivation.leibniz, smul_eq_mul, map_add,
      Pi.add_apply]
    by_cases hi : i = j
    · subst i
      simp only [MvPolynomial.pderiv_X, Pi.single_eq_same,map_one,mul_one]
      refine ⟨hp.1.mul (analyticAt_const.add analyticAt_id),?_⟩
      convert hp.2.mul ((hasDerivAt_id' x).const_add (z j)) using 1
      ring
    · simp only [Pi.single_eq_of_ne hi, MvPolynomial.pderiv_X_of_ne hi, map_zero, mul_zero,
        add_zero, zero_add]
      refine ⟨hp.1.mul analyticAt_const,?_⟩
      rw [mul_comm]
      exact hp.2.mul_const (z i)

private theorem shift24 {n : ℕ} (j : Fin n) (t : ℝ) :
    t • Audit.A2678s24.stdBasis j = Pi.single j t := by
  ext i
  by_cases hi : i = j <;> simp [Audit.A2678s24.stdBasis,hi]

private theorem stable24 {n : ℕ} (p : Multi n) :
    realStable p ↔ Audit.A2678s24.isRealStable p := by
  unfold realStable Audit.A2678s24.isRealStable Audit.A2678s24.isStable
  simp only [MvPolynomial.eval_map]
  rfl

private theorem change24 {n : ℕ} (j : Fin n) (f : RV n → ℝ) (z : RV n) (t : ℝ) :
    Audit.A2678s24.coordDeriv j f (z + Pi.single j t) =
    deriv (fun s => f (z + Pi.single j s)) t := by
  let g := fun x : ℝ => f (fun k => if k = j then x else z k)
  have he : (fun s => f (z + Pi.single j s)) = fun s => g (z j + s) := by
    funext s
    unfold g
    congr 1
    ext k
    by_cases hk : k = j <;> simp [hk]
  rw [he,deriv_comp_const_add]
  unfold Audit.A2678s24.coordDeriv
  simp only [Pi.add_apply,Pi.single_eq_same]
  congr 2
  ext x
  unfold g
  congr 1
  ext k
  by_cases hk : k = j <;> simp [hk]

private theorem bar24 {n : ℕ} (p : Multi n) (i : Fin n) :
    Audit.A2678s24.barrierPhi p i = barrier p i := by
  funext w
  have h := change24 i (valR p) w 0
  have h' := (line24 p w i 0).2.deriv
  unfold ray24 at h'
  rw [h'] at h
  simp only [Pi.single_zero,add_zero] at h
  unfold Audit.A2678s24.barrierPhi barrier
  exact congrArg (fun v => v / valR p w) h

theorem solution : Audit.A2678.claim_24 ↔ Audit.A2678s24.claim_1 := by
  constructor
  · intro h m p z hp hz i j δ hd
    rw [bar24, shift24, change24]
    exact h m p z ((stable24 p).mpr hp) hz i j δ hd
  · intro h m p z hp hz i j δ hd
    have hu := h m p z ((stable24 p).mp hp) hz i j δ hd
    rw [bar24, shift24, change24] at hu
    exact hu

end Sub.S2678s24
