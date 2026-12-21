import Mathlib
import Audit.A8687

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9252

open Audit.A8687
open scoped MatrixOrder

lemma w536_cs {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    ∑ i, f i * g i ≤ Real.sqrt (∑ i, (f i) ^ 2) * Real.sqrt (∑ i, (g i) ^ 2) := by
  rcases le_or_gt (∑ i, f i * g i) 0 with h | h
  · exact le_trans h (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hf : 0 ≤ ∑ i, (f i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    calc ∑ i, f i * g i = Real.sqrt ((∑ i, f i * g i) ^ 2) := by
            rw [Real.sqrt_sq h.le]
      _ ≤ Real.sqrt ((∑ i, (f i) ^ 2) * ∑ i, (g i) ^ 2) :=
            Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i, (f i) ^ 2) * Real.sqrt (∑ i, (g i) ^ 2) :=
            Real.sqrt_mul hf _

lemma w536_opNorm_mulVec {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    Real.sqrt (∑ i, (W.mulVec x i) ^ 2) ≤
      opNorm W * Real.sqrt (∑ j, (x j) ^ 2) := by
  have h := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W))
    ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simpa [opNorm] using h

lemma w536_gram {n : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hP : P.PosSemidef) :
    ∃ B : Matrix n n ℝ, ∀ a b, P a b = ∑ t, B t a * B t b := by
  refine ⟨CFC.sqrt P, fun a b => ?_⟩
  have hsymm : (CFC.sqrt P).transpose = CFC.sqrt P := by
    have hstar : star (CFC.sqrt P) = CFC.sqrt P :=
      (CFC.sqrt_nonneg P).isSelfAdjoint.star_eq
    have hH : (CFC.sqrt P).conjTranspose = CFC.sqrt P := hstar
    ext i j
    have hij := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij.symm
  have hBP : (CFC.sqrt P).transpose * CFC.sqrt P = P := by
    rw [hsymm]
    exact CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hab := congrFun (congrFun hBP a) b
  rw [Matrix.mul_apply] at hab
  rw [← hab]
  exact Finset.sum_congr rfl fun t _ => by
    rw [Matrix.transpose_apply]

lemma w536_bound {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (c : Fin m → ℝ)
    (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ)
    (hP : SDPFeasible W (fun _ => -1) (fun _ => 1) P) :
    ∑ i, c i * Pz P i ≤ Real.sqrt (d : ℝ) * opNorm W * l2Norm c := by
  obtain ⟨hpsd, h1, _hz, _hwx, hzz, hxx⟩ := hP
  obtain ⟨B, hB⟩ := w536_gram P hpsd
  set a : SDPIdx d m → ℝ := fun t => B t (Sum.inl ()) with ha
  set x : SDPIdx d m → Fin d → ℝ :=
    fun t j => B t (Sum.inr (Sum.inl j)) with hx
  set z : SDPIdx d m → Fin m → ℝ :=
    fun t i => B t (Sum.inr (Sum.inr i)) with hz
  have hPz : ∀ i, Pz P i = ∑ t, z t i * a t := fun i => hB _ _
  have hPxz : ∀ j i, Pxz P j i = ∑ t, x t j * z t i := fun j i => hB _ _
  have ha2 : ∑ t, (a t) ^ 2 = 1 := by
    have h := hB (Sum.inl ()) (Sum.inl ())
    rw [← h1]
    show ∑ t, (a t) ^ 2 = P1 P
    simp only [P1]
    rw [h]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hxj : ∀ j, ∑ t, (x t j) ^ 2 ≤ 1 := by
    intro j
    have hle : Pxx P j j ≤ 1 := by
      have h := hxx j
      simpa using h
    have heq : ∑ t, (x t j) ^ 2 = Pxx P j j := by
      show ∑ t, (x t j) ^ 2 = P (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j))
      rw [hB]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [heq]
    exact hle
  have hx_le : ∑ t, ∑ j, (x t j) ^ 2 ≤ (d : ℝ) := by
    calc ∑ t, ∑ j, (x t j) ^ 2 = ∑ j, ∑ t, (x t j) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hxj j
      _ = (d : ℝ) := by simp
  set Sz : ℝ := ∑ t, ∑ i, (z t i) ^ 2 with hSz
  have hSz_nonneg : 0 ≤ Sz :=
    Finset.sum_nonneg fun t _ =>
      Finset.sum_nonneg fun i _ => sq_nonneg _
  have htrace_i : ∀ i, (W * Pxz P) i i =
      ∑ t, z t i * (W.mulVec (x t)) i := by
    intro i
    rw [Matrix.mul_apply]
    simp only [hPxz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    show (∑ j, W i j * (x t j * z t i)) = z t i * (W.mulVec (x t)) i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hPzz : ∀ i, ∑ t, (z t i) ^ 2 =
      ∑ t, z t i * (W.mulVec (x t)) i := by
    intro i
    have heq : ∑ t, (z t i) ^ 2 = Pzz P i i := by
      show ∑ t, (z t i) ^ 2 = P (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i))
      rw [hB]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [heq, hzz i]
    exact htrace_i i
  have hSz_trace : Sz = ∑ t, ∑ i, z t i * (W.mulVec (x t)) i := by
    show (∑ t, ∑ i, (z t i) ^ 2) = _
    calc (∑ t, ∑ i, (z t i) ^ 2) = ∑ i, ∑ t, (z t i) ^ 2 := Finset.sum_comm
      _ = ∑ i, ∑ t, z t i * (W.mulVec (x t)) i :=
          Finset.sum_congr rfl fun i _ => hPzz i
      _ = ∑ t, ∑ i, z t i * (W.mulVec (x t)) i := Finset.sum_comm
  have hop : 0 ≤ opNorm W := norm_nonneg _
  have hSz_le : Sz ≤ opNorm W * (Real.sqrt Sz * Real.sqrt (d : ℝ)) := by
    calc Sz = ∑ t, ∑ i, z t i * (W.mulVec (x t)) i := hSz_trace
      _ ≤ ∑ t, Real.sqrt (∑ i, (z t i) ^ 2) *
            Real.sqrt (∑ i, (W.mulVec (x t) i) ^ 2) :=
          Finset.sum_le_sum fun t _ => w536_cs _ _
      _ ≤ ∑ t, Real.sqrt (∑ i, (z t i) ^ 2) *
            (opNorm W * Real.sqrt (∑ j, (x t j) ^ 2)) :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (w536_opNorm_mulVec W (x t))
              (Real.sqrt_nonneg _)
      _ = opNorm W * ∑ t, Real.sqrt (∑ i, (z t i) ^ 2) *
            Real.sqrt (∑ j, (x t j) ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ opNorm W * (Real.sqrt (∑ t, (Real.sqrt (∑ i, (z t i) ^ 2)) ^ 2) *
            Real.sqrt (∑ t, (Real.sqrt (∑ j, (x t j) ^ 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (w536_cs _ _) hop
      _ = opNorm W * (Real.sqrt Sz *
            Real.sqrt (∑ t, ∑ j, (x t j) ^ 2)) := by
          congr 2
          · congr 1
            exact Finset.sum_congr rfl fun t _ =>
              Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
          · congr 1
            exact Finset.sum_congr rfl fun t _ =>
              Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      _ ≤ opNorm W * (Real.sqrt Sz * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx_le)
              (Real.sqrt_nonneg _)) hop
  have hsqrtSz : Real.sqrt Sz ≤ opNorm W * Real.sqrt (d : ℝ) := by
    rcases eq_or_lt_of_le hSz_nonneg with h0 | hpos
    · rw [← h0]
      simp [mul_nonneg hop (Real.sqrt_nonneg _)]
    · have hsqrt_pos : 0 < Real.sqrt Sz := Real.sqrt_pos.mpr hpos
      have hmul : Real.sqrt Sz * Real.sqrt Sz ≤
          Real.sqrt Sz * (opNorm W * Real.sqrt (d : ℝ)) := by
        rw [Real.mul_self_sqrt hSz_nonneg]
        calc Sz ≤ opNorm W * (Real.sqrt Sz * Real.sqrt (d : ℝ)) := hSz_le
          _ = Real.sqrt Sz * (opNorm W * Real.sqrt (d : ℝ)) := by ring
      exact le_of_mul_le_mul_left hmul hsqrt_pos
  have hobj_eq : ∑ i, c i * Pz P i = ∑ t, a t * (∑ i, c i * z t i) := by
    calc ∑ i, c i * Pz P i = ∑ i, ∑ t, c i * (z t i * a t) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hPz i, Finset.mul_sum]
      _ = ∑ t, ∑ i, c i * (z t i * a t) := Finset.sum_comm
      _ = ∑ t, a t * (∑ i, c i * z t i) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
  calc ∑ i, c i * Pz P i = ∑ t, a t * (∑ i, c i * z t i) := hobj_eq
    _ ≤ Real.sqrt (∑ t, (a t) ^ 2) *
          Real.sqrt (∑ t, (∑ i, c i * z t i) ^ 2) := w536_cs _ _
    _ = Real.sqrt (∑ t, (∑ i, c i * z t i) ^ 2) := by
        rw [ha2, Real.sqrt_one, one_mul]
    _ ≤ Real.sqrt ((∑ i, (c i) ^ 2) * Sz) := by
        refine Real.sqrt_le_sqrt ?_
        show (∑ t, (∑ i, c i * z t i) ^ 2) ≤
          (∑ i, (c i) ^ 2) * ∑ t, ∑ i, (z t i) ^ 2
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (z t)
    _ = l2Norm c * Real.sqrt Sz := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        rfl
    _ ≤ l2Norm c * (opNorm W * Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrtSz (Real.sqrt_nonneg _)
    _ = Real.sqrt (d : ℝ) * opNorm W * l2Norm c := by ring

lemma w536_feasible {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    SDPFeasible W (fun _ => -1) (fun _ => 1)
      (Matrix.diagonal
        (fun k : SDPIdx d m => if k = Sum.inl () then (1 : ℝ) else 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.PosSemidef.diagonal fun k => by
      split <;> norm_num
  · simp [P1, Matrix.diagonal]
  · intro i
    simp [Pz, Matrix.diagonal]
  · intro i
    simp [Px, Pz, Matrix.mulVec, dotProduct, Matrix.diagonal]
  · intro i
    simp [Pzz, Pxz, Matrix.mul_apply, Matrix.diagonal]
  · intro j
    simp [Pxx, Px, Matrix.diagonal]

theorem prove_claim_2 : claim_2 := by
  intro m d W c
  show sSup {v : ℝ | ∃ P, SDPFeasible W (fun _ => -1) (fun _ => 1) P ∧
      v = ∑ i, c i * Pz P i} ≤ _
  refine csSup_le ⟨∑ i, c i * Pz
      (Matrix.diagonal
        (fun k : SDPIdx d m => if k = Sum.inl () then (1 : ℝ) else 0)) i,
    _, w536_feasible W, rfl⟩ ?_
  rintro v ⟨P, hP, rfl⟩
  exact w536_bound W c P hP

end Sub.S9252
