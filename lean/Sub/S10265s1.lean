import Mathlib
import Audit.A10265
import Audit.A10265s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s1

open Audit.A10265 Audit.A10265s1

theorem collapse (h : Audit.A10265.claim_1) : Audit.A10265s1.claim_1 := by
  intro L hL
  cases L with
  | zero => omega
  | succ k =>
    intro d W
    let f : (i : ℕ) → Col (d 1) →ₗ[ℝ] Col (d (i+1)) :=
      Nat.rec (motive := fun i => Col (d 1) →ₗ[ℝ] Col (d (i+1)))
        LinearMap.id (fun i a => if hi : i < k then
          (W ⟨i, hi⟩).mulVecLin.comp a else 0)
    have step (i : Fin k) (x : Col (d 1)) :
        f (i.val+1) x = (W i).mulVec (f i.val x) := by
      change (if hi : i.val < k then
        (W ⟨i.val, hi⟩).mulVecLin.comp (f i.val) else (0 : Col (d 1) →ₗ[ℝ] Col (d (i.val+2)))) x = _
      rw [dif_pos i.isLt]
      rfl
    obtain ⟨M, hM⟩ := h (d 1) (d (k + 1)) (f k)
    refine ⟨M, ?_, ?_⟩
    · intro x
      let v : (i : ℕ) → Col (d i) := fun i =>
        Nat.casesOn (motive := fun j => Col (d j)) i 0 (fun j => f j x)
      exact ⟨f k x, v, rfl, fun i => step i x, rfl⟩
    · rintro x y ⟨v, hv, hv', hy⟩
      have run (i : ℕ) (hi : i ≤ k) : v (i+1) = f i x := by
        induction i with
        | zero => exact hv
        | succ i ih =>
          change v (i+2) = _
          rw [hv' ⟨i, hi⟩, step ⟨i, hi⟩ x, ih (by omega)]
      exact hy.symm.trans ((run k le_rfl).trans (hM x))

theorem linear_model (h : Audit.A10265s1.claim_1) : Audit.A10265.claim_1 := by
  intro n m F
  let d : ℕ → ℕ := fun l => if l = 1 then n else if l = 2 then m*n else m
  let e : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let b := Pi.basisFun ℝ (Fin n)
  let A : Matrix (Fin (m*n)) (Fin n) ℝ :=
    Matrix.of fun u i => if (e u).2 = i then 1 else 0
  let B : Matrix (Fin m) (Fin (m*n)) ℝ :=
    Matrix.of fun j u => if j = (e u).1 then F (b (e u).2) j else 0
  have first (x : Col n) (u : Fin (m*n)) : A.mulVec x u = x (e u).2 := by
    simp [A, Matrix.mulVec, dotProduct]
  have second (x : Col n) : B.mulVec (A.mulVec x) = F x := by
    funext j
    let g : Fin m × Fin n → ℝ := fun u =>
      (if j = u.1 then F (b u.2) j else 0) * x u.2
    calc
      _ = ∑ u, g (e u) := by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, g]
        exact Finset.sum_congr rfl (fun u _ => congrArg (fun t =>
          (if j = (e u).1 then F (b (e u).2) j else 0) * t) (first x u))
      _ = ∑ u, g u := e.sum_comp g
      _ = ∑ i, F (b i) j * x i := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [g, ite_mul]
      _ = F x j := by
        have eq := congrArg (fun u => F u j) (b.sum_repr x)
        simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          b, Pi.basisFun_repr, mul_comm] using eq
  let W : (l : Fin 2) → Matrix (Fin (d (l.val+2))) (Fin (d (l.val+1))) ℝ :=
    Fin.cases A (Fin.cases B (fun i => Fin.elim0 i))
  obtain ⟨M, _, coeff⟩ := h 3 (by decide) d W
  refine ⟨M, fun x => coeff x (F x) ?_⟩
  let v : (i : ℕ) → Col (d i) := fun i =>
    if h1 : i = 1 then h1.symm ▸ x else
    if h2 : i = 2 then h2.symm ▸ A.mulVec x else
    if h3 : i = 3 then h3.symm ▸ F x else 0
  refine ⟨v, rfl, ?_, rfl⟩
  intro l
  fin_cases l
  · rfl
  · exact (second x).symm

theorem solution : Audit.A10265.claim_1 ↔ Audit.A10265s1.claim_1 :=
  ⟨collapse, linear_model⟩

end Sub.S10265s1
