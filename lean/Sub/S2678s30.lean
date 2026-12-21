import Mathlib
import Audit.A2678
import Audit.A2678s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s30

private noncomputable def evalMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (Q : MvPolynomial (Fin d × Fin d) ℂ) : ℂ :=
  MvPolynomial.eval (fun rc => M rc.1 rc.2) Q

private noncomputable def dirDeriv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (Q : MvPolynomial (Fin d × Fin d) ℂ) : MvPolynomial (Fin d × Fin d) ℂ :=
  ∑ rc : Fin d × Fin d, MvPolynomial.C (A rc.1 rc.2) * MvPolynomial.pderiv rc Q

private lemma dirDeriv_add {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (p q : MvPolynomial (Fin d × Fin d) ℂ) :
    dirDeriv A (p + q) = dirDeriv A p + dirDeriv A q := by
  simp only [dirDeriv, map_add, mul_add, Finset.sum_add_distrib]

private lemma dirDeriv_mul_X {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (p : MvPolynomial (Fin d × Fin d) ℂ) (rc : Fin d × Fin d) :
    dirDeriv A (p * MvPolynomial.X rc) =
      dirDeriv A p * MvPolynomial.X rc + p * MvPolynomial.C (A rc.1 rc.2) := by
  simp only [dirDeriv, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun rc' _ => ?_
    ring
  · rw [Finset.sum_eq_single rc]
    · have h1 : MvPolynomial.pderiv rc (MvPolynomial.X rc : MvPolynomial (Fin d × Fin d) ℂ) = 1 := by
        simp [MvPolynomial.pderiv_X]
      rw [h1, mul_one]
      ring
    · intro rc' _ hne
      have h0 : MvPolynomial.pderiv rc' (MvPolynomial.X rc : MvPolynomial (Fin d × Fin d) ℂ) = 0 := by
        simp [MvPolynomial.pderiv_X, hne, Ne.symm hne]
      rw [h0, mul_zero, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ rc)).elim

private lemma hasDerivAt_evalMat {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℂ)
    (Q : MvPolynomial (Fin d × Fin d) ℂ) :
    HasDerivAt (fun t : ℂ => evalMat (M + t • A) Q) (evalMat M (dirDeriv A Q)) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun t : ℂ => evalMat (M + t • A) (MvPolynomial.C c)) = fun _ => c := by
      funext t
      simp only [evalMat, MvPolynomial.eval_C]
    have hval : evalMat M (dirDeriv A (MvPolynomial.C c)) = 0 := by
      simp only [evalMat, dirDeriv, MvPolynomial.pderiv_C, mul_zero, Finset.sum_const_zero, map_zero]
    rw [hfn, hval]
    exact hasDerivAt_const 0 c
  | add p q hp hq =>
    have hfn : (fun t : ℂ => evalMat (M + t • A) (p + q)) =
        fun t : ℂ => evalMat (M + t • A) p + evalMat (M + t • A) q := by
      funext t
      simp only [evalMat, map_add]
    have hval : evalMat M (dirDeriv A (p + q)) =
        evalMat M (dirDeriv A p) + evalMat M (dirDeriv A q) := by
      simp only [dirDeriv_add, evalMat, map_add]
    rw [hfn, hval]
    exact hp.add hq
  | mul_X p rc hp =>
    have hfn : (fun t : ℂ => evalMat (M + t • A) (p * MvPolynomial.X rc)) =
        fun t : ℂ => evalMat (M + t • A) p * (M rc.1 rc.2 + t * A rc.1 rc.2) := by
      funext t
      simp only [evalMat, map_mul, MvPolynomial.eval_X, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
    have hx : HasDerivAt (fun t : ℂ => M rc.1 rc.2 + t * A rc.1 rc.2) (A rc.1 rc.2) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => t * A rc.1 rc.2) (1 * A rc.1 rc.2) 0 :=
        (hasDerivAt_id 0).mul_const (A rc.1 rc.2)
      have h2 := (hasDerivAt_const (0 : ℂ) (M rc.1 rc.2)).add h1
      rwa [one_mul, zero_add] at h2
    have hprod := hp.mul hx
    have hval : evalMat M (dirDeriv A (p * MvPolynomial.X rc)) =
        evalMat M (dirDeriv A p) * (M rc.1 rc.2 + 0 * A rc.1 rc.2) +
          evalMat (M + (0 : ℂ) • A) p * A rc.1 rc.2 := by
      rw [dirDeriv_mul_X, zero_mul, add_zero, zero_smul, add_zero]
      simp only [evalMat, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [hfn, hval]
    exact hprod

private lemma foldr_deriv_evalMat {d : ℕ} (L : List (Matrix (Fin d) (Fin d) ℂ))
    (Q : MvPolynomial (Fin d × Fin d) ℂ) :
    L.foldr (fun A (F : Matrix (Fin d) (Fin d) ℂ → ℂ) M =>
      deriv (fun t : ℂ => F (M + t • A)) 0) (fun M => evalMat M Q) =
      fun M => evalMat M (L.foldr dirDeriv Q) := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    simp only [List.foldr_cons, ih]
    funext M
    exact (hasDerivAt_evalMat A M (L.foldr dirDeriv Q)).deriv

private noncomputable def detPoly (d : ℕ) : MvPolynomial (Fin d × Fin d) ℂ :=
  Matrix.det (Matrix.of fun r c : Fin d => MvPolynomial.X (r, c))

private noncomputable def substLin {d : ℕ} (B : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin d × Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
  MvPolynomial.aeval (fun rc =>
    ∑ i : Fin d, (MvPolynomial.X i * MvPolynomial.C (B i rc.1 rc.2) : MvPolynomial (Fin d) ℂ))

private lemma pderiv_substLin {d : ℕ} (B : Fin d → Matrix (Fin d) (Fin d) ℂ) (i : Fin d)
    (Q : MvPolynomial (Fin d × Fin d) ℂ) :
    MvPolynomial.pderiv i (substLin B Q) = substLin B (dirDeriv (B i) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [substLin, dirDeriv, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.pderiv_C, mul_zero, Finset.sum_const_zero, map_zero]
  | add p q hp hq =>
    simp only [map_add, dirDeriv_add, hp, hq]
  | mul_X p rc hp =>
    have hp_x : MvPolynomial.pderiv i (substLin B (MvPolynomial.X rc)) =
        MvPolynomial.C (B i rc.1 rc.2) := by
      simp only [substLin, MvPolynomial.aeval_X, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]
        have h1 : MvPolynomial.pderiv i (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) = 1 := by
          simp [MvPolynomial.pderiv_X]
        rw [h1, one_mul]
      · intro j _ hne
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]
        have h0 : MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin d) ℂ) = 0 := by
          simp [MvPolynomial.pderiv_X, hne, Ne.symm hne]
        rw [h0, zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    have hc : substLin B (MvPolynomial.C (B i rc.1 rc.2)) = MvPolynomial.C (B i rc.1 rc.2) := by
      simp only [substLin, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [map_mul, MvPolynomial.pderiv_mul, hp, hp_x, dirDeriv_mul_X, map_add, map_mul, map_mul, hc]

private lemma foldr_pderiv_substLin {d : ℕ} (B : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (idxs : List (Fin d)) (Q : MvPolynomial (Fin d × Fin d) ℂ) :
    idxs.foldr (fun i p => MvPolynomial.pderiv i p) (substLin B Q) =
      substLin B ((idxs.map B).foldr dirDeriv Q) := by
  induction idxs with
  | nil => rfl
  | cons i idxs ih =>
    simp only [List.foldr_cons, List.map_cons, ih]
    exact pderiv_substLin B i _

private lemma constantCoeff_substLin {d : ℕ} (B : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (Q : MvPolynomial (Fin d × Fin d) ℂ) :
    MvPolynomial.constantCoeff (substLin B Q) = evalMat 0 Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [substLin, evalMat, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.constantCoeff_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    unfold evalMat
    rw [map_add]
  | mul_X p rc hp =>
    simp only [map_mul, hp, substLin, MvPolynomial.aeval_X, evalMat, MvPolynomial.eval_X,
      Matrix.zero_apply, mul_zero, map_sum, MvPolynomial.constantCoeff_X,
      zero_mul, Finset.sum_const_zero]

private lemma substLin_detPoly {d : ℕ} (B : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    substLin B (detPoly d) =
      Matrix.det (Matrix.of fun (r c : Fin d) =>
        ∑ i : Fin d, (MvPolynomial.X i * MvPolynomial.C (B i r c) : MvPolynomial (Fin d) ℂ)) := by
  unfold detPoly
  change (substLin B).toRingHom (Matrix.det (Matrix.of fun r c : Fin d => MvPolynomial.X (r, c))) = _
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, substLin, MvPolynomial.aeval_X]

private lemma md_map_finRange_eq_mixedDisc {d : ℕ} (B : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    ((List.finRange d).map B).foldr
      (fun A (F : Matrix (Fin d) (Fin d) ℂ → ℂ) M =>
        deriv (fun t : ℂ => F (M + t • A)) 0)
      Matrix.det 0 =
    Audit.A2678s30.mixedDisc B := by
  have hdet : (Matrix.det : Matrix (Fin d) (Fin d) ℂ → ℂ) = fun M => evalMat M (detPoly d) := by
    funext M
    symm
    unfold evalMat detPoly
    rw [RingHom.map_det (MvPolynomial.eval (fun rc : Fin d × Fin d => M rc.1 rc.2))]
    congr 1
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_X]
  rw [hdet, foldr_deriv_evalMat]
  unfold Audit.A2678s30.mixedDisc
  rw [← substLin_detPoly B, foldr_pderiv_substLin, constantCoeff_substLin]

private lemma map_const_eq_replicate {α β : Type} (l : List α) (b : β) :
    l.map (fun _ => b) = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]

private lemma map_finRange_pad_one {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    (List.finRange d).map (fun i : Fin d => if h : i.val < 1 then A else 1) =
      [A] ++ List.replicate (d - 1) (1 : Matrix (Fin d) (Fin d) ℂ) := by
  cases d with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ, List.map_cons, List.singleton_append, Nat.add_sub_cancel]
    rw [dif_pos (by simp only [Fin.val_zero]; exact Nat.zero_lt_one)]
    congr 1
    rw [List.map_map]
    have hconst : (fun i : Fin (k + 1) =>
        if h : i.val < 1 then A else (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) ∘ Fin.succ =
        fun _ => (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
      funext i
      simp only [Function.comp_apply]
      exact dif_neg (by simp only [Fin.val_succ]; omega)
    rw [hconst, map_const_eq_replicate, List.length_finRange]

private lemma md_eq_mixedDiscPad_one {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    Audit.A2678.md [A] = Audit.A2678s30.mixedDiscPad (fun _ : Fin 1 => A) := by
  unfold Audit.A2678.md Audit.A2678s30.mixedDiscPad
  dsimp only
  have hlen : ([A] : List (Audit.A2678.Mat d)).length = 1 := rfl
  rw [hlen, ← map_finRange_pad_one hd A, md_map_finRange_eq_mixedDisc]

theorem solution : Audit.A2678.claim_30 ↔ Audit.A2678s30.claim_1 := by
  constructor
  · intro h d A hd
    rw [← md_eq_mixedDiscPad_one hd A]
    exact h d A hd
  · intro h d A hd
    rw [md_eq_mixedDiscPad_one hd A]
    exact h d A hd

end Sub.S2678s30
