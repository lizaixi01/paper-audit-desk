import Mathlib
import Audit.A10232
import Audit.A10232s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s53

open Matrix

private lemma sum_eq_diag {p : ℕ} (a b : Fin p) (f : Fin p → ℝ) :
    ∑ x : Fin p, (if x = a then (1 : ℝ) else 0) * f x * (if x = b then (1 : ℝ) else 0) =
      if a = b then f a else 0 := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ↓reduceIte]; exact Finset.sum_eq_zero fun x _ => by
      by_cases hx : x = a
      · subst hx; simp [h]
      · simp [hx]

private lemma weightedGram_apply {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ)
    (d : Fin 4 × Fin p → ℝ) (rk ck : Fin 2) (ri ci : Fin p) :
    Audit.A10232s53.weightedGram (Audit.A10232s53.Fmat U) d (rk, ri) (ck, ci) =
      ∑ k : Fin 4, ∑ x : Fin p, Audit.A10232s53.Fmat U (k, x) (rk, ri) * d (k, x) *
        Audit.A10232s53.Fmat U (k, x) (ck, ci) := by
  simp only [Audit.A10232s53.weightedGram, Matrix.mul_apply, Matrix.transpose_apply,
    Audit.A10232s53.diagonalFull, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  have hinner : ∑ k' : Fin 4, ∑ x' : Fin p,
      Audit.A10232s53.Fmat U (k', x') (rk, ri) * (if (k', x') = (k, x) then d (k', x') else 0) =
      Audit.A10232s53.Fmat U (k, x) (rk, ri) * d (k, x) := by
    rw [Finset.sum_eq_single k (fun k' _ hk' => Finset.sum_eq_zero fun x' _ => by
      simp [Prod.mk.injEq, hk']) (fun h => absurd (Finset.mem_univ k) h)]
    rw [Finset.sum_eq_single x (fun x' _ hx' => by
      simp [Prod.mk.injEq, hx']) (fun h => absurd (Finset.mem_univ x) h)]
    simp
  rw [hinner]

private lemma weightedGram_eq_gramRHS {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ)
    (d : Fin 4 × Fin p → ℝ) :
    Audit.A10232s53.weightedGram (Audit.A10232s53.Fmat U) d =
      Audit.A10232s53.gramRHS U
        (Audit.A10232s53.Dblock d 0)
        (Audit.A10232s53.Dblock d 1)
        (Audit.A10232s53.Dblock d 2)
        (Audit.A10232s53.Dblock d 3) := by
  ext ⟨rk, ri⟩ ⟨ck, ci⟩
  rw [weightedGram_apply, Fin.sum_univ_four]
  have hD : ∀ q : Fin 4, Audit.A10232s53.Dblock d q ri ci = if ri = ci then d (q, ri) else 0 :=
    fun q => rfl
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have hne : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  rcases hne rk with rfl | rfl <;> rcases hne ck with rfl | rfl <;>
    simp only [Audit.A10232s53.Fmat, Audit.A10232s53.identMatrix, Audit.A10232s53.gramRHS,
      Matrix.add_apply, Matrix.sub_apply, hD,
      ↓reduceIte, one_ne_zero, zero_ne_one, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
      neg_mul, mul_neg, neg_neg, zero_mul, mul_zero, Finset.sum_const_zero,
      Finset.sum_neg_distrib, add_zero, zero_add, sum_eq_diag]
  · have hU : (Matrix.transpose U * (Audit.A10232s53.Dblock d 2 + Audit.A10232s53.Dblock d 3) * U) ri ci =
        ∑ x : Fin p, U x ri * d (2, x) * U x ci + ∑ x : Fin p, U x ri * d (3, x) * U x ci := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Audit.A10232s53.Dblock]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : ∑ y : Fin p, U y ri * ((if y = x then d (2, y) else 0) + (if y = x then d (3, y) else 0)) =
          U x ri * (d (2, x) + d (3, x)) := by
        simp [mul_add, Finset.sum_add_distrib]
      rw [this]; ring
    rw [hU]; ring
  · ring
  · ring

private lemma weightedGram_mulVec_eq {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ)
    (d : Fin 4 → Audit.A10232.V p) (x z : Audit.A10232.V p) :
    let v : Fin 2 × Fin p → ℝ := fun c => if c.1 = 0 then x c.2 else z c.2
    let w := Audit.A10232.blocksFt U (fun k => Audit.A10232.timesV (d k) (Audit.A10232.blocksF U x z k))
    (∀ i, (Audit.A10232s53.weightedGram (Audit.A10232s53.Fmat U) (fun r => d r.1 r.2)).mulVec v (0, i) = w.1 i) ∧
    (∀ i, (Audit.A10232s53.weightedGram (Audit.A10232s53.Fmat U) (fun r => d r.1 r.2)).mulVec v (1, i) = w.2 i) := by
  intro v w
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have hFv : ∀ (k : Fin 4) (r : Fin p),
      ∑ c : Fin p, Audit.A10232s53.Fmat U (k, r) (0, c) * x c +
      ∑ c : Fin p, Audit.A10232s53.Fmat U (k, r) (1, c) * z c =
      Audit.A10232.blocksF U x z k r := fun k r => by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp only [Audit.A10232s53.Fmat, Audit.A10232s53.identMatrix, Audit.A10232.blocksF,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ↓reduceIte, one_ne_zero, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
        neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        Finset.sum_const_zero, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct,
        Pi.sub_apply, Pi.neg_apply, add_zero] <;> ring
  have hstep : ∀ (rk : Fin 2) (i : Fin p),
      (Audit.A10232s53.weightedGram (Audit.A10232s53.Fmat U) (fun r => d r.1 r.2)).mulVec v (rk, i) =
      ∑ k : Fin 4, ∑ r : Fin p, Audit.A10232s53.Fmat U (k, r) (rk, i) *
        (d k r * Audit.A10232.blocksF U x z k r) := fun rk i => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      weightedGram_apply, v, ↓reduceIte, one_ne_zero]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hL1 : ∑ k : Fin 4, ∑ c : Fin p, ∑ r : Fin p,
        Audit.A10232s53.Fmat U (k, r) (rk, i) * d k r * Audit.A10232s53.Fmat U (k, r) (0, c) * x c =
        ∑ k : Fin 4, ∑ r : Fin p, ∑ c : Fin p,
        Audit.A10232s53.Fmat U (k, r) (rk, i) * d k r * Audit.A10232s53.Fmat U (k, r) (0, c) * x c :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have hL2 : ∑ c : Fin p, ∑ k : Fin 4, ∑ r : Fin p,
        Audit.A10232s53.Fmat U (k, r) (rk, i) * d k r * Audit.A10232s53.Fmat U (k, r) (1, c) * z c =
        ∑ k : Fin 4, ∑ r : Fin p, ∑ c : Fin p,
        Audit.A10232s53.Fmat U (k, r) (rk, i) * d k r * Audit.A10232s53.Fmat U (k, r) (1, c) * z c := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hL1, hL2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hFv k r, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun c _ => by ring
  constructor
  · intro i
    rw [hstep 0 i, Fin.sum_univ_four]
    simp only [Audit.A10232s53.Fmat, Audit.A10232s53.identMatrix, w, Audit.A10232.blocksFt,
      Audit.A10232.timesV, ↓reduceIte, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
      neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
    ring
  · intro i
    rw [hstep 1 i, Fin.sum_univ_four]
    simp only [Audit.A10232s53.Fmat, Audit.A10232s53.identMatrix, w, Audit.A10232.blocksFt,
      Audit.A10232.timesV, one_ne_zero, ↓reduceIte, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
      neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      Finset.sum_const_zero, Finset.sum_neg_distrib, Pi.sub_apply, Pi.neg_apply, add_zero]
    ring

private lemma gramRHS_mulVec_eq {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ)
    (d : Fin 4 → Audit.A10232.V p) (x z : Audit.A10232.V p) :
    let v : Fin 2 × Fin p → ℝ := fun c => if c.1 = 0 then x c.2 else z c.2
    let w := Audit.A10232.weightedSystem U d x z
    (∀ i, (Audit.A10232s53.gramRHS U
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 0)
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 1)
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 2)
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 3)).mulVec v (0, i) = w.1 i) ∧
    (∀ i, (Audit.A10232s53.gramRHS U
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 0)
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 1)
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 2)
        (Audit.A10232s53.Dblock (fun r => d r.1 r.2) 3)).mulVec v (1, i) = w.2 i) := by
  intro v w
  have h1 := weightedGram_mulVec_eq U d x z
  rw [weightedGram_eq_gramRHS U (fun r => d r.1 r.2)] at h1
  have hst : Audit.A10232.blocksFt U (fun k => Audit.A10232.timesV (d k) (Audit.A10232.blocksF U x z k)) =
      Audit.A10232.weightedSystem U d x z := by
    ext i
    · simp only [Audit.A10232.blocksFt, Audit.A10232.blocksF, Audit.A10232.timesV,
        Audit.A10232.weightedSystem, Audit.A10232.gramPart,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      have hG : (Uᵀ.mulVec (Audit.A10232.timesV (d 2) (U.mulVec x) -
          Audit.A10232.timesV (d 3) (-(U.mulVec x)))) i =
          (Uᵀ.mulVec (Audit.A10232.timesV (d 2 + d 3) (U.mulVec x))) i := by
        congr 2; ext j; simp only [Audit.A10232.timesV, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
      rw [hG]; ring
    · simp only [Audit.A10232.blocksFt, Audit.A10232.blocksF, Audit.A10232.timesV,
        Audit.A10232.weightedSystem, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
  refine ⟨fun i => (h1.1 i).trans (congr_fun (congr_arg Prod.fst hst) i),
          fun i => (h1.2 i).trans (congr_fun (congr_arg Prod.snd hst) i)⟩

private lemma epigraph_iff_blocks {n p : ℕ} (X : Audit.A10232.Mat n p)
    (y : Audit.A10232.V n) (a : ℝ) (b u : Audit.A10232.V p) :
    Audit.A10232.epigraph X y a b u ↔
      ∀ k i, Audit.A10232.blocksF (Xᵀ * X) b u k i ≤
        Audit.A10232.rhsBlocks (Xᵀ.mulVec y) a k i := by
  have hmul : Xᵀ.mulVec (y - X.mulVec b) = Xᵀ.mulVec y - (Xᵀ * X).mulVec b := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨h1, h2⟩ k i
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp only [Audit.A10232.blocksF, Audit.A10232.rhsBlocks, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
    · linarith [(h1 i).2]
    · linarith [(h1 i).1]
    · have := (h2 i).1; rw [hmul] at this; simp only [Pi.sub_apply] at this; linarith
    · have := (h2 i).2; rw [hmul] at this; simp only [Pi.sub_apply] at this; linarith
  · intro h
    refine ⟨fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · have := h 1 i
      simp only [Audit.A10232.blocksF, Audit.A10232.rhsBlocks, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at this
      linarith
    · have := h 0 i
      simp only [Audit.A10232.blocksF, Audit.A10232.rhsBlocks, Matrix.cons_val_zero,
        Pi.sub_apply, Pi.zero_apply] at this
      linarith
    · have := h 2 i
      simp only [Audit.A10232.blocksF, Audit.A10232.rhsBlocks, Matrix.cons_val] at this
      rw [hmul]; simp only [Pi.sub_apply]; linarith
    · have := h 3 i
      simp only [Audit.A10232.blocksF, Audit.A10232.rhsBlocks, Matrix.cons_val,
        Pi.neg_apply] at this
      rw [hmul]; simp only [Pi.sub_apply]; linarith

private lemma blocks_adjoint {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ)
    (x z : Audit.A10232.V p) (v : Fin 4 → Audit.A10232.V p) :
    (∑ k, v k ⬝ᵥ Audit.A10232.blocksF U x z k) =
      (Audit.A10232.blocksFt U v).1 ⬝ᵥ x + (Audit.A10232.blocksFt U v).2 ⬝ᵥ z := by
  simp only [Fin.sum_univ_four, Audit.A10232.blocksF, Audit.A10232.blocksFt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dotProduct_sub, dotProduct_neg, sub_dotProduct, add_dotProduct, neg_dotProduct,
    Matrix.dotProduct_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_transpose]
  ring

theorem solution : Audit.A10232.claim_53 ↔ Audit.A10232s53.claim_1 := by
  constructor
  · intro h n p hn hp X hX y lam_p sigma hlam hsigma beta u lam
    let U := Audit.A10232s53.UMatrix X
    let f := Audit.A10232s53.fVec U (Audit.A10232s53.deltaVec p lam_p sigma)
      (Audit.A10232s53.yTilde X y) beta u
    let d : Fin 4 → Audit.A10232.V p := fun k i => lam (k, i) / f (k, i)
    ext ⟨rk, ri⟩ ⟨ck, ci⟩
    let x : Audit.A10232.V p := if ck = 0 then Pi.single ci 1 else 0
    let z : Audit.A10232.V p := if ck = 0 then 0 else Pi.single ci 1
    have h4 := (h X y 1 beta u x z d zero_lt_one).2.2.2
    have hL := weightedGram_mulVec_eq U d x z
    have hR := gramRHS_mulVec_eq U d x z
    have hv_eq : (fun c : Fin 2 × Fin p => if c.1 = 0 then x c.2 else z c.2) = Pi.single (ck, ci) 1 := by
      funext ⟨a, b⟩
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      have hc : ck = 0 ∨ ck = 1 := by fin_cases ck <;> simp
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp [x, z, Pi.single_apply, Prod.mk.injEq, eq_comm]
    have h12 : rk = 0 ∨ rk = 1 := by fin_cases rk <;> simp
    rcases h12 with rfl | rfl
    · have hmv := (hL.1 ri).trans ((congr_fun (congr_arg Prod.fst h4) ri).trans (hR.1 ri).symm)
      simpa [hv_eq, Matrix.mulVec_single, Matrix.col] using hmv
    · have hmv := (hL.2 ri).trans ((congr_fun (congr_arg Prod.snd h4) ri).trans (hR.2 ri).symm)
      simpa [hv_eq, Matrix.mulVec_single, Matrix.col] using hmv
  · intro h n p X y a b u x z d ha
    refine ⟨epigraph_iff_blocks X y a b u,
      by simp [dotProduct],
      blocks_adjoint (Xᵀ * X) x z, ?_⟩
    by_cases hunit : (0 < n ∧ 0 < p ∧ ∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1)
    · rcases hunit with ⟨hn, hp, hX⟩
      let f := Audit.A10232s53.fVec (Audit.A10232s53.UMatrix X)
        (Audit.A10232s53.deltaVec p 1 1) (Audit.A10232s53.yTilde X 0) 0 (fun _ => 1)
      have hf : ∀ r : Fin 4 × Fin p, f r = -1 := by
        rintro ⟨k, i⟩
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl | rfl <;>
          simp [f, Audit.A10232s53.fVec, Audit.A10232s53.deltaVec,
            Audit.A10232s53.yTilde, Audit.A10232s53.matVec]
      let lam : Fin 4 × Fin p → ℝ := fun r => -d r.1 r.2
      have hlam_eq : (fun r => lam r / f r) = fun r => d r.1 r.2 := by
        funext r; simp [lam, hf r]
      have hg := h n p hn hp X hX 0 1 1 zero_lt_one zero_le_one 0 (fun _ => 1) lam
      dsimp only at hg
      have hlam_eq' : (fun r => lam r / f r) = fun r => d r.1 r.2 := hlam_eq
      change Audit.A10232s53.weightedGram (Audit.A10232s53.Fmat (Xᵀ * X)) (fun r => lam r / f r) =
        Audit.A10232s53.gramRHS (Xᵀ * X)
          (Audit.A10232s53.Dblock (fun r => lam r / f r) 0)
          (Audit.A10232s53.Dblock (fun r => lam r / f r) 1)
          (Audit.A10232s53.Dblock (fun r => lam r / f r) 2)
          (Audit.A10232s53.Dblock (fun r => lam r / f r) 3) at hg
      rw [hlam_eq'] at hg
      have hL := weightedGram_mulVec_eq (Xᵀ * X) d x z
      have hR := gramRHS_mulVec_eq (Xᵀ * X) d x z
      ext i
      · exact (hL.1 i).symm.trans ((congr_fun (congr_arg (fun M => M.mulVec (fun c => if c.1 = 0 then x c.2 else z c.2)) hg) (0, i)).trans (hR.1 i))
      · exact (hL.2 i).symm.trans ((congr_fun (congr_arg (fun M => M.mulVec (fun c => if c.1 = 0 then x c.2 else z c.2)) hg) (1, i)).trans (hR.2 i))
    · have hg := weightedGram_eq_gramRHS (Xᵀ * X) (fun r => d r.1 r.2)
      have hL := weightedGram_mulVec_eq (Xᵀ * X) d x z
      have hR := gramRHS_mulVec_eq (Xᵀ * X) d x z
      ext i
      · exact (hL.1 i).symm.trans ((congr_fun (congr_arg (fun M => M.mulVec (fun c => if c.1 = 0 then x c.2 else z c.2)) hg) (0, i)).trans (hR.1 i))
      · exact (hL.2 i).symm.trans ((congr_fun (congr_arg (fun M => M.mulVec (fun c => if c.1 = 0 then x c.2 else z c.2)) hg) (1, i)).trans (hR.2 i))

end Sub.S10232s53
