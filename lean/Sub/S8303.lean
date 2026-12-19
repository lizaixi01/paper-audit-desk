import Mathlib
import Audit.A6915

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8303

open Audit.A6915

open Matrix Filter Finset
open scoped Topology

variable {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}

theorem stochasticOne : IsStochasticL (1 : Matrix (Fin r) (Fin r) ℝ) := by
  constructor
  · intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  intro i
  simp [Matrix.one_apply]

theorem stochasticMul (ha : IsStochasticL A) (hb : IsStochasticL B) : IsStochasticL (A*B) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (ha.1 _ _) (hb.1 _ _)
  intro i
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [← mul_sum,hb.2,mul_one]
  exact ha.2 i

theorem stochasticPow (ha : IsStochasticL A) (n : ℕ) : IsStochasticL (A^n) := by
  induction n with
  | zero => rw [pow_zero];exact stochasticOne
  | succ n ih => rw [pow_succ];exact stochasticMul ih ha

theorem positiveRow (ha : IsStochasticL A) (i : Fin r) : ∃ j, 0 < A i j := by
  by_contra! hn
  have hh := sum_nonpos (s:=univ) (fun j _ => hn j)
  rw [ha.2] at hh
  exact not_le.mpr zero_lt_one hh

theorem positiveEntry (ha : IsStochasticL A) (hb : IsStochasticL B) (i j : Fin r) :
    0 < (A*B) i j ↔ ∃ k, 0 < A i k ∧ 0 < B k j := by
  rw [Matrix.mul_apply,sum_pos_iff_of_nonneg (fun k _ => mul_nonneg (ha.1 _ _) (hb.1 _ _))]
  constructor
  · rintro ⟨k,_,hp⟩
    exact ⟨k,pos_of_mul_pos_left hp (hb.1 _ _),pos_of_mul_pos_right hp (ha.1 _ _)⟩
  rintro ⟨k,hk,hj⟩
  exact ⟨k,mem_univ _,mul_pos hk hj⟩

-- The common limit of the rows sums to one. Thus some column has
-- positive entries eventually in each row (the times may differ).
theorem limitingColumn (ha : IsSIAL A) (i : Fin r) :
    ∃ j, ∀ u, ∃ n : ℕ, 0 < (A^n) u j := by
  obtain ⟨hs,f,hf⟩ := ha
  have ht := tendsto_finsetSum (f:=fun j (n:ℕ) => (A^n) i j) univ (fun j _ => hf i j)
  have hh : ∑ j, f j = 1 := by
    have hl : Tendsto (fun n : ℕ => ∑ j, (A^n) i j) atTop (𝓝 1) := by
      simp only [(stochasticPow hs _).2]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hl
  have hp : ∃ j, 0 < f j := by
    by_contra! hn
    have hv := sum_nonpos (s:=univ) (fun j _ => hn j)
    linarith
  obtain ⟨j,hj⟩ := hp
  exact ⟨j,fun u => ((hf u j).eventually (lt_mem_nhds hj)).exists⟩

theorem positiveColumn (ha : IsSIAL A) (hb : IsStochasticL B) (i : Fin r)
    (h : ∀ x y, 0 < (A*B) x y → 0 < B x y) :
    ∃ j, ∀ u, 0 < B u j := by
  obtain ⟨k,hk⟩ := limitingColumn ha i
  obtain ⟨j,hj⟩ := positiveRow hb k
  have hh (n : ℕ) (x y : Fin r) (hx : 0 < (A^n * B) x y) : 0 < B x y := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ',Matrix.mul_assoc] at hx
      obtain ⟨z,hz,hz'⟩ := (positiveEntry ha.1 (stochasticMul (stochasticPow ha.1 n) hb) x y).mp hx
      exact h x y ((positiveEntry ha.1 hb x y).mpr ⟨z,hz,ih _ hz'⟩)
  refine ⟨j,?_⟩
  intro u
  obtain ⟨n,hn⟩ := hk u
  exact hh n u j ((positiveEntry (stochasticPow ha.1 n) hb u j).mpr ⟨_,hn,hj⟩)

-- All product intervals are half open. The later interval multiplies
-- the earlier one on the left, as specified on p. 4.
theorem splitProduct (A : ℕ → Matrix (Fin r) (Fin r) ℝ) {i j n : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    matProdL A i n = matProdL A j n * matProdL A i j := by
  unfold matProdL
  rw [show n-i=(n-j)+(j-i) by omega,List.range_add,List.map_append,List.prod_append,
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  exact congrArg A (show n-1-(n-j+x) = j-1-x by omega)

theorem oneFactor (A : ℕ → Matrix (Fin r) (Fin r) ℝ) (i : ℕ) :
    matProdL A i (i+1) = A i := by simp [matProdL,List.range_succ]

abbrev Pattern (r : ℕ) := {p : Fin r → Fin r → Bool //
    ∃ B : Matrix (Fin r) (Fin r) ℝ, IsSIAL B ∧ ∀ i j, p i j = true ↔ 0 < B i j}

noncomputable def supportOf (A : Matrix (Fin r) (Fin r) ℝ) (h : IsSIAL A) : Pattern r :=
  ⟨fun i j => decide (0 < A i j),A,h,fun _ _ => decide_eq_true_iff⟩

theorem repeatPattern {k : ℕ} (A : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ k → IsSIAL (matProdL A 1 (i+1))) (hk : numSIAL r < k) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ k ∧
      ∀ x y, 0 < matProdL A 1 (j+1) x y ↔ 0 < matProdL A 1 (i+1) x y := by
  classical
  let f (t : Fin k) := supportOf (matProdL A 1 (t.val+1+1)) (h _ (by omega) (by omega))
  have hl : Fintype.card (Pattern r) < Fintype.card (Fin k) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hk
  obtain ⟨u,v,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hl
  have heq (x y : Fin r) : 0 < matProdL A 1 (v.val+1+1) x y ↔
      0 < matProdL A 1 (u.val+1+1) x y := by
    have hh : decide (0 < matProdL A 1 (v.val+1+1) x y) =
        decide (0 < matProdL A 1 (u.val+1+1) x y) :=
      congrArg (fun p : Pattern r => p.val x y) he.symm
    exact decide_eq_true_iff.symm.trans ((iff_of_eq (congrArg (· = true) hh)).trans decide_eq_true_iff)
  rcases lt_or_gt_of_ne hn with ht|ht
  · exact ⟨u.val+1,v.val+1,by omega,by omega,by omega,heq⟩
  exact ⟨v.val+1,u.val+1,by omega,by omega,by omega,fun x y => (heq x y).symm⟩

theorem prove_claim_5 : Audit.A6915.claim_5 := by
  intro r k A hs hm hk
  have h (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ k) :
      IsSIAL (matProdL A i (j+1)) := by
    rcases hij.eq_or_lt with rfl|ht
    · rw [oneFactor];exact hs i hi hj
    exact hm i j hi ht hj
  obtain ⟨i,j,hi,hij,hj,he⟩ := repeatPattern A (fun v hv => h 1 v le_rfl hv) hk
  let P := matProdL A 1 (i+1)
  let B := matProdL A (i+1) (j+1)
  let D := matProdL A (i+1) (k+1)
  have hp : IsStochasticL P := (h 1 i le_rfl hi (by omega)).1
  have hb : IsSIAL B := h (i+1) j (by omega) hij hj
  have hd : IsStochasticL D := (h (i+1) k (by omega) (by omega) le_rfl).1
  have ht (x y : Fin r) : 0 < (B*P) x y → 0 < P x y := by
    unfold B P
    rw [← splitProduct A (by omega : 1 ≤ i+1) (by omega : i+1 ≤ j+1)]
    exact (he x y).mp
  rw [splitProduct A (by omega : 1 ≤ i+1) (by omega : i+1 ≤ k+1)]
  intro x y
  obtain ⟨z,hz⟩ := positiveColumn hb hp x ht
  have hu (u : Fin r) : 0 < (D*P) u z := by
    obtain ⟨w,hw⟩ := positiveRow hd u
    exact (positiveEntry hd hp u z).mpr ⟨_,hw,hz w⟩
  have hv := stochasticMul hd hp
  exact sum_pos' (fun _ _ => le_min (hv.1 _ _) (hv.1 _ _))
    ⟨z,mem_univ _,lt_min (hu x) (hu y)⟩

end Sub.S8303
