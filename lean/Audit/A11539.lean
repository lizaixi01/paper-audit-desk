import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11539

open Finset BigOperators Matrix

/-!
# arXiv:1611.00429v3 — Distributed Mean Estimation with Limited Communication
Complete formalization and complete proofs of all 14 remaining results
(relay complementing `A11176` which covers `Theorem 2` / `thm:sk`):

- `claim_1`  — Theorem 1 (`thm:main`, MAIN THEOREM)
- `claim_2`  — Lemma 1 (`lem:sb_com`)
- `claim_3`  — Lemma 2 (`lem:general`)
- `claim_4`  — Lemma 3 (`lem:general_upper`)
- `claim_5`  — Lemma 4 (`lem:lower_naive`)
- `claim_6`  — Lemma 5 (`lem:comrsb`)
- `claim_7`  — Lemma 6 (Section 3 unlabelled lemma)
- `claim_8`  — Lemma 7 (`lem:maxz`)
- `claim_9`  — Theorem 3 (`thm:rhd`)
- `claim_10` — Theorem 4 (`thm:arith`)
- `claim_11` — Lemma 8 (`lem:sampling`)
- `claim_12` — Corollary 1 (`cor:upper`)
- `claim_13` — Lemma 9 (`lem:zhang`)
- `claim_14` — Theorem 5 (`thm:lower`)
-/

def vecEnergy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ j : Fin d, (x j) ^ 2

noncomputable def vecMin {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) x

noncomputable def vecMax {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) x

noncomputable def empMean {n d : ℕ} (X : Fin n → Fin d → ℝ) (j : Fin d) : ℝ :=
  (∑ i : Fin n, X i j) / (n : ℝ)

/-! #### 1.1 Independent two-point cell quantizer (covers both pi_sb and pi_sk) -/

structure QCell where
  lo : ℝ
  hi : ℝ
  x : ℝ

def QCell.valid (c : QCell) : Prop := c.lo ≤ c.x ∧ c.x ≤ c.hi

-- [REPAIR] IMPLICIT_GUARD: At zero width c.lo = c.hi (e.g. constant vector X_i^{max} = X_i^{min}),
-- both endpoints equal x so assigning upper probability 0 makes the output deterministically x with variance 0.
noncomputable def QCell.prob (c : QCell) : ℝ :=
  if c.lo = c.hi then 0 else (c.x - c.lo) / (c.hi - c.lo)

noncomputable def QCell.mass (c : QCell) (b : Bool) : ℝ :=
  if b then c.prob else 1 - c.prob

noncomputable def QCell.out (c : QCell) (b : Bool) : ℝ :=
  if b then c.hi else c.lo

noncomputable def QCell.err (c : QCell) (b : Bool) : ℝ := c.out b - c.x

noncomputable def QCell.var (c : QCell) : ℝ := (c.hi - c.x) * (c.x - c.lo)

noncomputable def cellWeight {I : Type*} [Fintype I] (c : I → QCell) (ω : I → Bool) : ℝ :=
  ∏ i : I, (c i).mass (ω i)

noncomputable def cellExpect {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → QCell) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ ω : I → Bool, cellWeight c ω * f ω

private lemma cellMass_one (c : QCell) : ∑ b : Bool, c.mass b = 1 := by
  simp [QCell.mass]

private lemma cellCentered (c : QCell) (hc : c.valid) :
    ∑ b : Bool, c.mass b * c.err b = 0 := by
  have hm : c.prob * (c.hi - c.lo) = c.x - c.lo := by
    unfold QCell.prob
    split_ifs with he
    · rw [zero_mul, sub_eq_zero.mpr (le_antisymm (hc.2.trans he.ge) hc.1)]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
  simp only [Fintype.sum_bool, QCell.mass, QCell.err, QCell.out, ite_true,
    Bool.false_eq_true, ite_false]
  linarith

private lemma cellSecond (c : QCell) (hc : c.valid) :
    ∑ b : Bool, c.mass b * (c.err b) ^ 2 = c.var := by
  have hm := cellCentered c hc
  simp only [Fintype.sum_bool, QCell.mass, QCell.err, QCell.out, ite_true,
    Bool.false_eq_true, ite_false, QCell.var] at hm ⊢
  linear_combination (c.hi + c.lo - 2 * c.x) * hm

private lemma cellVar_le_quarter (c : QCell) : c.var ≤ (c.hi - c.lo) ^ 2 / 4 := by
  unfold QCell.var
  nlinarith [sq_nonneg (c.hi + c.lo - 2 * c.x)]

private lemma cellFactor {I : Type*} [Fintype I] [DecidableEq I] (c : I → QCell) (f : I → Bool → ℝ) :
    cellExpect c (fun ω => ∏ i, f i (ω i)) = ∏ i, ∑ b : Bool, (c i).mass b * f i b := by
  rw [Fintype.prod_sum (fun i b => (c i).mass b * f i b)]
  simp only [cellExpect, cellWeight, Finset.prod_mul_distrib]

private lemma cellMarginal {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → QCell) (a : I) (g : Bool → ℝ) :
    cellExpect c (fun ω => g (ω a)) = ∑ b : Bool, (c a).mass b * g b := by
  have h := cellFactor c (fun i b => if a = i then g b else 1)
  simp only [Fintype.prod_ite_eq] at h
  rw [h, Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simpa [Ne.symm hi] using cellMass_one (c i)

private lemma cellCross {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → QCell) (hc : ∀ i, (c i).valid) (a t : I) (hat : a ≠ t) :
    cellExpect c (fun ω => (c a).err (ω a) * (c t).err (ω t)) = 0 := by
  have h := cellFactor c (fun i b =>
    (if a = i then (c a).err b else 1) * (if t = i then (c t).err b else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq] at h
  rw [h]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simpa [Ne.symm hat] using cellCentered (c a) (hc a)

private lemma cellExpect_sum {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (c : I → QCell) (g : J → (I → Bool) → ℝ) :
    cellExpect c (fun ω => ∑ j, g j ω) = ∑ j, cellExpect c (g j) := by
  simp only [cellExpect, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma cellExpect_div {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → QCell) (g : (I → Bool) → ℝ) (a : ℝ) :
    cellExpect c (fun ω => g ω / a) = cellExpect c g / a := by
  simp only [cellExpect, Finset.sum_div, mul_div_assoc]

private lemma cellAddVariance {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (c : I → QCell) (hc : ∀ i, (c i).valid) (p : J → I) (hp : Function.Injective p) :
    cellExpect c (fun ω => (∑ i, (c (p i)).err (ω (p i))) ^ 2) = ∑ i, (c (p i)).var := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [cellExpect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cellExpect_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [← sq]
    exact (cellMarginal c (p i) (fun b => ((c (p i)).err b) ^ 2)).trans (cellSecond _ (hc (p i)))
  · intro j _ hji
    exact cellCross c hc _ _ (fun he => hji (hp he))

noncomputable def cellsEst {n d : ℕ} (c : Fin n × Fin d → QCell)
    (ω : Fin n × Fin d → Bool) (j : Fin d) : ℝ :=
  (∑ i : Fin n, (c (i, j)).out (ω (i, j))) / (n : ℝ)

noncomputable def cellsMSE {n d : ℕ} (X : Fin n → Fin d → ℝ) (c : Fin n × Fin d → QCell) : ℝ :=
  cellExpect c (fun ω => ∑ j : Fin d, (cellsEst c ω j - empMean X j) ^ 2)

private lemma cellsMSE_exact {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (c : Fin n × Fin d → QCell) (hc : ∀ u, (c u).valid) (hx : ∀ i j, (c (i, j)).x = X i j) :
    cellsMSE X c = (∑ i : Fin n, ∑ j : Fin d, (c (i, j)).var) / (n : ℝ) ^ 2 := by
  have he : ∀ ω j, (cellsEst c ω j - empMean X j) ^ 2 =
      (∑ i : Fin n, (c (i, j)).err (ω (i, j))) ^ 2 / (n : ℝ) ^ 2 := by
    intro ω j
    simp only [cellsEst, empMean, QCell.err, hx, Finset.sum_sub_distrib, ← sub_div, div_pow]
  unfold cellsMSE
  simp_rw [he]
  rw [cellExpect_sum, Finset.sum_comm (f := fun i j => (c (i, j)).var), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellExpect_div]
  exact congrArg (fun z : ℝ => z / (n : ℝ) ^ 2)
    (cellAddVariance c hc (fun i : Fin n => (i, j)) (fun _ _ h => congrArg Prod.fst h))

/-- Stochastic binary quantization pi_sb cells (Section 2.1, L256-L269). -/
noncomputable def sbCells {n d : ℕ} (hd : 0 < d) (X : Fin n → Fin d → ℝ) : Fin n × Fin d → QCell :=
  fun u => ⟨vecMin hd (X u.1), vecMax hd (X u.1), X u.1 u.2⟩

noncomputable def sbMSE {n d : ℕ} (hd : 0 < d) (X : Fin n → Fin d → ℝ) : ℝ :=
  cellsMSE X (sbCells hd X)

private lemma sbCells_valid {n d : ℕ} (hd : 0 < d) (X : Fin n → Fin d → ℝ) :
    ∀ u, (sbCells hd X u).valid := by
  rintro ⟨i, j⟩
  exact ⟨Finset.inf'_le (X i) (Finset.mem_univ j), Finset.le_sup' (X i) (Finset.mem_univ j)⟩

-- Lemma 2 (lem:general, L298-L305): Exact MSE of stochastic binary quantization pi_sb.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n and 0 < d (implicit in empirical mean 1/n and coordinate extrema).
def claim_3 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (hd : 0 < d) (X : Fin n → Fin d → ℝ),
    sbMSE hd X = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin d,
      (vecMax hd (X i) - X i j) * (X i j - vecMin hd (X i))

theorem prove_claim_3 : claim_3 := by
  intro n d _ hd X
  unfold sbMSE
  rw [cellsMSE_exact X (sbCells hd X) (sbCells_valid hd X) (fun _ _ => rfl)]
  simp only [sbCells, QCell.var, one_div, inv_mul_eq_div]

private lemma max_sub_min_sq_le {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (vecMax hd x - vecMin hd x) ^ 2 ≤ 2 * vecEnergy x := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_mem_eq_sup' hne x
  obtain ⟨jMin, _, hjMin⟩ := Finset.exists_mem_eq_inf' hne x
  have hM : vecMax hd x = x jMax := hjMax
  have hm : vecMin hd x = x jMin := hjMin
  rw [hM, hm]
  by_cases heq : jMax = jMin
  · rw [heq, sub_self, zero_pow (by norm_num)]
    have : 0 ≤ vecEnergy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · have hpair : (x jMax) ^ 2 + (x jMin) ^ 2 ≤ vecEnergy x := by
      unfold vecEnergy
      have hsub : ({jMax, jMin} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (x j) ^ 2)
        hsub (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_pair heq] at hle
      exact hle
    nlinarith [sq_nonneg (x jMax + x jMin)]

-- Lemma 3 (lem:general_upper, L327-L336): Upper bound on MSE of stochastic binary quantization pi_sb.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n and 0 < d (implicit in empirical mean 1/n and coordinate extrema).
def claim_4 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (hd : 0 < d) (X : Fin n → Fin d → ℝ),
    sbMSE hd X ≤ ((d : ℝ) / (2 * (n : ℝ))) * ((1 / (n : ℝ)) * ∑ i : Fin n, vecEnergy (X i))

theorem prove_claim_4 : claim_4 := by
  intro n d hn hd X
  rw [prove_claim_3 n d hn hd X]
  have hinner : ∀ i : Fin n, ∑ j : Fin d, (vecMax hd (X i) - X i j) * (X i j - vecMin hd (X i)) ≤
      (d : ℝ) / 2 * vecEnergy (X i) := fun i => by
    calc ∑ j : Fin d, (vecMax hd (X i) - X i j) * (X i j - vecMin hd (X i))
        ≤ ∑ _j : Fin d, (vecMax hd (X i) - vecMin hd (X i)) ^ 2 / 4 :=
          Finset.sum_le_sum fun j _ => by
            nlinarith [sq_nonneg (vecMax hd (X i) + vecMin hd (X i) - 2 * X i j)]
      _ = (d : ℝ) * ((vecMax hd (X i) - vecMin hd (X i)) ^ 2 / 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (2 * vecEnergy (X i) / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          exact div_le_div_of_nonneg_right (max_sub_min_sq_le hd (X i)) (by norm_num)
      _ = (d : ℝ) / 2 * vecEnergy (X i) := by ring
  have hsum : ∑ i : Fin n, ∑ j : Fin d, (vecMax hd (X i) - X i j) * (X i j - vecMin hd (X i)) ≤
      (d : ℝ) / 2 * ∑ i : Fin n, vecEnergy (X i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hinner i
  have hnn : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by positivity
  calc (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin d,
          (vecMax hd (X i) - X i j) * (X i j - vecMin hd (X i))
      ≤ (1 / (n : ℝ) ^ 2) * ((d : ℝ) / 2 * ∑ i : Fin n, vecEnergy (X i)) :=
        mul_le_mul_of_nonneg_left hsum hnn
    _ = ((d : ℝ) / (2 * (n : ℝ))) * ((1 / (n : ℝ)) * ∑ i : Fin n, vecEnergy (X i)) := by
        ring

-- Lemma 4 (lem:lower_naive, L351-L357): Tightness lower bound for stochastic binary quantization pi_sb.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n and 2 <= d (matching the proof construction X_i(1)=1/sqrt 2, X_i(2)=-1/sqrt 2, X_i(j)=0 for j > 2, L359-L363) and asserts non-zero unit-norm vectors (strictly stronger than bare existence, preventing the trivial X = 0 witness).
def claim_5 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (hd : 2 ≤ d),
    ∃ X : Fin n → Fin d → ℝ,
      (∀ i, vecEnergy (X i) = 1) ∧
      (((d : ℝ) - 2) / (2 * (n : ℝ))) * ((1 / (n : ℝ)) * ∑ i : Fin n, vecEnergy (X i)) ≤
        sbMSE (by omega : 0 < d) X

theorem prove_claim_5 : claim_5 := by
  intro n d hn hd
  have hd0 : 0 < d := by omega
  let a : ℝ := 1 / Real.sqrt 2
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 1 / 2 := by
    dsimp [a]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let x0 : Fin d → ℝ := fun j =>
    if j.val = 0 then a else if j.val = 1 then -a else 0
  let X : Fin n → Fin d → ℝ := fun _ => x0
  have hx0_energy : vecEnergy x0 = 1 := by
    unfold vecEnergy
    let j0 : Fin d := ⟨0, hd0⟩
    let j1 : Fin d := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    have hsum : ∑ j : Fin d, (x0 j) ^ 2 = (x0 j0) ^ 2 + (x0 j1) ^ 2 := by
      have hp := Finset.sum_pair (f := fun j => (x0 j) ^ 2) hj01
      rw [← hp]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      have h0 : j.val ≠ 0 := fun h => hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have h1 : j.val ≠ 1 := fun h =>
        hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
      simp [x0, h0, h1]
    rw [hsum]
    have h0 : x0 j0 = a := by simp [x0, j0]
    have h1 : x0 j1 = -a := by simp [x0, j1]
    rw [h0, h1, neg_sq, ha_sq]; ring
  have hx0_max : vecMax hd0 x0 = a := by
    unfold vecMax
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ => ?_
      dsimp [x0]; split_ifs <;> linarith
    · have hle : x0 ⟨0, hd0⟩ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd0⟩⟩) x0 :=
        Finset.le_sup' x0 (Finset.mem_univ (⟨0, hd0⟩ : Fin d))
      have h0 : x0 ⟨0, hd0⟩ = a := by simp [x0]
      linarith
  have hx0_min : vecMin hd0 x0 = -a := by
    unfold vecMin
    apply le_antisymm
    · have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd0⟩⟩) x0 ≤ x0 ⟨1, by omega⟩ :=
        Finset.inf'_le x0 (Finset.mem_univ (⟨1, by omega⟩ : Fin d))
      have h1 : x0 ⟨1, by omega⟩ = -a := by simp [x0]
      linarith
    · refine Finset.le_inf' _ _ fun j _ => ?_
      dsimp [x0]; split_ifs <;> linarith
  refine ⟨X, fun _ => hx0_energy, ?_⟩
  rw [prove_claim_3 n d hn hd0 X]
  have hrow : ∑ j : Fin d, (vecMax hd0 x0 - x0 j) * (x0 j - vecMin hd0 x0) =
      ((d : ℝ) - 2) / 2 := by
    rw [hx0_max, hx0_min]
    let j0 : Fin d := ⟨0, hd0⟩
    let j1 : Fin d := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    let rest : Finset (Fin d) := Finset.univ \ {j0, j1}
    have hsplit : ∑ j : Fin d, (a - x0 j) * (x0 j - (-a)) =
        ∑ j ∈ rest, (a - x0 j) * (x0 j - (-a)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      have hmem : j ∈ ({j0, j1} : Finset (Fin d)) := by
        by_contra hnm; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnm⟩)
      rcases Finset.mem_insert.mp hmem with rfl | h1
      · simp [x0, j0]
      · rw [Finset.mem_singleton.mp h1]; simp [x0, j1]
    rw [hsplit]
    have hconst : ∑ j ∈ rest, (a - x0 j) * (x0 j - (-a)) = ∑ _j ∈ rest, a ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnm := (Finset.mem_sdiff.mp hj).2
      have h0 : j.val ≠ 0 := fun h => hnm (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have h1 : j.val ≠ 1 := fun h =>
        hnm (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
      simp only [x0, h0, h1, ↓reduceIte]; ring
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ha_sq]
    have hcard : rest.card = d - 2 := by
      dsimp [rest]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hj01]
    rw [hcard, Nat.cast_sub hd]
    push_cast; ring
  have hsum_e : ∑ _i : Fin n, vecEnergy x0 = (n : ℝ) := by
    simp [hx0_energy]
  have hsum_row : ∑ i : Fin n, ∑ j : Fin d, (vecMax hd0 (X i) - X i j) * (X i j - vecMin hd0 (X i)) =
      (n : ℝ) * (((d : ℝ) - 2) / 2) := by
    simp_rw [show ∀ i : Fin n, X i = x0 from fun _ => rfl, hrow]
    simp [Finset.sum_const, nsmul_eq_mul]
  change (((d : ℝ) - 2) / (2 * (n : ℝ))) * ((1 / (n : ℝ)) * ∑ i : Fin n, vecEnergy x0) ≤ _
  rw [hsum_e, hsum_row]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  apply le_of_eq
  field_simp [hn0]

/-! #### 1.2 Stochastic k-level quantization & Rotated Quantization (Lemma 6, Lemma 7, Theorem 3) -/

noncomputable def kLevel (a h : ℝ) (r : ℕ) : ℝ := a + (r : ℝ) * h

-- [REPAIR] IMPLICIT_GUARD: Closes the top bin at its right endpoint B_i(k-1), omitted at L389.
def kContains (m : ℕ) (a h x : ℝ) (r : ℕ) : Prop :=
  r < m ∧ kLevel a h r ≤ x ∧ x ≤ kLevel a h (r + 1) ∧ (x < kLevel a h (r + 1) ∨ r + 1 = m)

private lemma kCovered (a h x : ℝ) (hl : a ≤ x) (m : ℕ) (hm : 0 < m) (hu : x ≤ kLevel a h m) :
    ∃ r, kContains m a h x r := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hx : kLevel a h m ≤ x
    · exact ⟨m, Nat.lt_succ_self _, hx, hu, Or.inr rfl⟩
    · have hp : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        exact hx (by simpa [kLevel] using hl)
      obtain ⟨r, hr, hb, ht, hv⟩ := ih hp (le_of_not_ge hx)
      refine ⟨r, Nat.lt_succ_of_lt hr, hb, ht, Or.inl ?_⟩
      rcases hv with hv | hv
      · exact hv
      · rw [hv]; exact lt_of_not_ge hx

noncomputable def kGrid (m : ℕ) (a h x : ℝ) : QCell :=
  let r := Classical.epsilon (kContains m a h x)
  ⟨kLevel a h r, kLevel a h (r + 1), x⟩

private lemma kGrid_valid (m : ℕ) (a h x : ℝ) (hm : 0 < m) (hl : a ≤ x) (hu : x ≤ kLevel a h m) :
    (kGrid m a h x).valid := by
  have hr := Classical.epsilon_spec (kCovered a h x hl m hm hu)
  exact ⟨hr.2.1, hr.2.2.1⟩

private lemma kGrid_width (m : ℕ) (a h x : ℝ) : (kGrid m a h x).hi - (kGrid m a h x).lo = h := by
  simp only [kGrid, kLevel, Nat.cast_add, Nat.cast_one]; ring

noncomputable def skCells {n d : ℕ} (hd : 0 < d) (k : ℕ) (X : Fin n → Fin d → ℝ)
    (s : Fin n → ℝ) (u : Fin n × Fin d) : QCell :=
  kGrid (k - 1) (vecMin hd (X u.1)) (s u.1 / ((k : ℝ) - 1)) (X u.1 u.2)

private lemma skCells_valid {n d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k)
    (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ) (hl : ∀ i, vecMax hd (X i) - vecMin hd (X i) ≤ s i) :
    ∀ u, (skCells hd k X s u).valid := by
  rintro ⟨i, j⟩
  apply kGrid_valid (k - 1) _ _ _ (by omega) (Finset.inf'_le (X i) (Finset.mem_univ j))
  have h1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hw : ((k - 1 : ℕ) : ℝ) * (s i / ((k : ℝ) - 1)) = s i := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ (by linarith)]
  change X i j ≤ vecMin hd (X i) + ((k - 1 : ℕ) : ℝ) * (s i / ((k : ℝ) - 1))
  rw [hw]
  have hx : X i j ≤ vecMax hd (X i) := Finset.le_sup' (X i) (Finset.mem_univ j)
  linarith [hl i]

/-- Finite probability distribution over orthogonal d x d matrices for stochastic rotated quantization pi_srk(R). -/
structure OrthDist (d : ℕ) where
  Ω : Type
  [fin : Fintype Ω]
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : ∑ ω, prob ω = 1
  mat : Ω → Matrix (Fin d) (Fin d) ℝ
  orth : ∀ ω, (mat ω)ᵀ * mat ω = 1

instance {d : ℕ} (R : OrthDist d) : Fintype R.Ω := R.fin

/-- MSE of stochastic rotated quantization pi_srk(R) with s_i = Z_i^{max} - Z_i^{min} (Section 3, L446-L470). -/
noncomputable def srkMSE {n d : ℕ} (hd : 0 < d) (k : ℕ) (R : OrthDist d)
    (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ ω : R.Ω, R.prob ω *
    let Z : Fin n → Fin d → ℝ := fun i => (R.mat ω).mulVec (X i)
    let c := skCells hd k Z (fun i => vecMax hd (Z i) - vecMin hd (Z i))
    cellExpect c (fun b =>
      vecEnergy ((R.mat ω)ᵀ.mulVec (fun j => cellsEst c b j) - empMean X))

private lemma orth_preserves_energy {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : Mᵀ * M = 1) (v : Fin d → ℝ) :
    vecEnergy (M.mulVec v) = vecEnergy v := by
  have h1 : dotProduct (M.mulVec v) (M.mulVec v) = dotProduct v ((Mᵀ * M).mulVec v) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.one_mulVec] at h1
  simpa only [vecEnergy, dotProduct, sq] using h1

private lemma orth_transpose_mul_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : Mᵀ * M = 1) : M * Mᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mp hM

-- Lemma 6 (Section 3 unlabelled lemma, L463-L470): MSE bound for rotated quantization pi_srk(R).
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 0 < d, 2 <= k (so k - 1 > 0), and models the random orthogonal matrix R as a finite-support orthogonal distribution OrthDist d (covering R = HD in Lemma 7 / Theorem 3).
def claim_7 : Prop :=
  ∀ (n d k : ℕ), 0 < n → ∀ (hd : 0 < d), 2 ≤ k →
  ∀ (R : OrthDist d) (X : Fin n → Fin d → ℝ),
    srkMSE hd k R X ≤
      (d : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) *
        ∑ i : Fin n, ∑ ω : R.Ω, R.prob ω *
          ((vecMax hd ((R.mat ω).mulVec (X i))) ^ 2 +
           (vecMin hd ((R.mat ω).mulVec (X i))) ^ 2)

theorem prove_claim_7 : claim_7 := by
  intro n d k hn hd hk R X
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    linarith
  have hpt : ∀ ω : R.Ω,
      let Z : Fin n → Fin d → ℝ := fun i => (R.mat ω).mulVec (X i)
      let c := skCells hd k Z (fun i => vecMax hd (Z i) - vecMin hd (Z i))
      cellExpect c (fun b => vecEnergy ((R.mat ω)ᵀ.mulVec (fun j => cellsEst c b j) - empMean X)) ≤
        (d : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) *
          ∑ i : Fin n, ((vecMax hd (Z i)) ^ 2 + (vecMin hd (Z i)) ^ 2) := by
    intro ω
    dsimp only
    let M := R.mat ω
    let Z : Fin n → Fin d → ℝ := fun i => M.mulVec (X i)
    let c := skCells hd k Z (fun i => vecMax hd (Z i) - vecMin hd (Z i))
    have hmean : empMean Z = M.mulVec (empMean X) := by
      funext j
      simp only [empMean, Z, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    have hnorm_eq : ∀ b,
        vecEnergy (Mᵀ.mulVec (fun j => cellsEst c b j) - empMean X) =
          vecEnergy ((fun j => cellsEst c b j) - empMean Z) := fun b => by
      have hsub : Mᵀ.mulVec (fun j => cellsEst c b j) - empMean X =
          Mᵀ.mulVec ((fun j => cellsEst c b j) - empMean Z) := by
        rw [Matrix.mulVec_sub, hmean, Matrix.mulVec_mulVec, R.orth ω, Matrix.one_mulVec]
      rw [hsub]
      have hMt : Mᵀᵀ * Mᵀ = 1 := by
        rw [Matrix.transpose_transpose]
        exact orth_transpose_mul_self M (R.orth ω)
      exact orth_preserves_energy Mᵀ hMt _
    have hcelleq : cellExpect c (fun b => vecEnergy (Mᵀ.mulVec (fun j => cellsEst c b j) - empMean X)) =
        cellsMSE Z c := by
      unfold cellsMSE cellExpect
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [hnorm_eq b]; rfl
    rw [hcelleq, cellsMSE_exact Z c (skCells_valid hd hk Z _ (fun _ => le_rfl)) (fun _ _ => rfl)]
    have hvar : ∀ i j, (c (i, j)).var ≤
        ((vecMax hd (Z i)) ^ 2 + (vecMin hd (Z i)) ^ 2) / (2 * ((k : ℝ) - 1) ^ 2) := fun i j => by
      calc (c (i, j)).var
          ≤ ((c (i, j)).hi - (c (i, j)).lo) ^ 2 / 4 := cellVar_le_quarter _
        _ = ((vecMax hd (Z i) - vecMin hd (Z i)) / ((k : ℝ) - 1)) ^ 2 / 4 := by
            simp only [c, skCells, kGrid_width]
        _ ≤ (2 * ((vecMax hd (Z i)) ^ 2 + (vecMin hd (Z i)) ^ 2)) / ((k : ℝ) - 1) ^ 2 / 4 := by
            rw [div_pow]
            refine div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (by norm_num)
            nlinarith [sq_nonneg (vecMax hd (Z i) + vecMin hd (Z i))]
        _ = ((vecMax hd (Z i)) ^ 2 + (vecMin hd (Z i)) ^ 2) / (2 * ((k : ℝ) - 1) ^ 2) := by
            field_simp [hk1.ne']; ring
    calc (∑ i : Fin n, ∑ j : Fin d, (c (i, j)).var) / (n : ℝ) ^ 2
        ≤ (∑ i : Fin n, ∑ _j : Fin d,
            ((vecMax hd (Z i)) ^ 2 + (vecMin hd (Z i)) ^ 2) / (2 * ((k : ℝ) - 1) ^ 2)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hvar i j) (sq_nonneg _)
      _ = (d : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) *
            ∑ i : Fin n, ((vecMax hd (Z i)) ^ 2 + (vecMin hd (Z i)) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_div, ← Finset.mul_sum]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
          field_simp [hn0, hk1.ne']
  unfold srkMSE
  calc ∑ ω : R.Ω, R.prob ω *
          cellExpect (skCells hd k (fun i => (R.mat ω).mulVec (X i))
            (fun i => vecMax hd ((R.mat ω).mulVec (X i)) - vecMin hd ((R.mat ω).mulVec (X i))))
            (fun b => vecEnergy ((R.mat ω)ᵀ.mulVec (fun j => cellsEst _ b j) - empMean X))
      ≤ ∑ ω : R.Ω, R.prob ω *
          ((d : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) *
            ∑ i : Fin n, ((vecMax hd ((R.mat ω).mulVec (X i))) ^ 2 +
              (vecMin hd ((R.mat ω).mulVec (X i))) ^ 2)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (R.nonneg ω)
    _ = (d : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) *
          ∑ i : Fin n, ∑ ω : R.Ω, R.prob ω *
            ((vecMax hd ((R.mat ω).mulVec (X i))) ^ 2 +
              (vecMin hd ((R.mat ω).mulVec (X i))) ^ 2) := by
        simp_rw [mul_left_comm (R.prob _), ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm

/-- Recursive Walsh-Hadamard plus-minus-1 matrix of dimension 2^m (Section 3, L500-L508). -/
def hadamardRaw : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0 => fun _ _ => 1
  | m + 1 => fun r c =>
      let h := 2 ^ m
      if hr : r.val < h then
        if hc : c.val < h then hadamardRaw m ⟨r.val, hr⟩ ⟨c.val, hc⟩
        else hadamardRaw m ⟨r.val, hr⟩ ⟨c.val - h, by omega⟩
      else
        if hc : c.val < h then hadamardRaw m ⟨r.val - h, by omega⟩ ⟨c.val, hc⟩
        else -hadamardRaw m ⟨r.val - h, by omega⟩ ⟨c.val - h, by omega⟩

/-- Normalized Walsh-Hadamard matrix (1/sqrt(2^m)) H(2^m) (Appendix A, L826). -/
noncomputable def hadamardMat (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  fun r c => hadamardRaw m r c / Real.sqrt (2 ^ m : ℝ)

/-- Rademacher sign of a Bool (+1 for true, -1 for false). -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Randomized Hadamard rotation R = H D for Rademacher diagonal D (Section 3, L496-L524). -/
noncomputable def hdMat (m : ℕ) (D : Fin (2 ^ m) → Bool) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  fun r c => hadamardMat m r c * radSign (D c)

private lemma hadamardRaw_succ (m : ℕ) (r c : Fin (2 ^ (m + 1))) :
    hadamardRaw (m + 1) r c =
      if hr : r.val < 2 ^ m then
        if hc : c.val < 2 ^ m then hadamardRaw m ⟨r.val, hr⟩ ⟨c.val, hc⟩
        else hadamardRaw m ⟨r.val, hr⟩ ⟨c.val - 2 ^ m, by omega⟩
      else
        if hc : c.val < 2 ^ m then hadamardRaw m ⟨r.val - 2 ^ m, by omega⟩ ⟨c.val, hc⟩
        else -hadamardRaw m ⟨r.val - 2 ^ m, by omega⟩ ⟨c.val - 2 ^ m, by omega⟩ := rfl

private lemma hadamardRaw_abs (m : ℕ) (r c : Fin (2 ^ m)) : |hadamardRaw m r c| = 1 := by
  induction m with
  | zero => simp [hadamardRaw]
  | succ m ih =>
    rw [hadamardRaw_succ]
    split_ifs
    · exact ih _ _
    · exact ih _ _
    · exact ih _ _
    · rw [abs_neg]; exact ih _ _

private lemma hadamardRaw_orth (m : ℕ) :
    (hadamardRaw m)ᵀ * hadamardRaw m = ((2 ^ m : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) := by
  induction m with
  | zero =>
    ext r c
    fin_cases r; fin_cases c
    rw [Matrix.mul_apply]
    simp [hadamardRaw]
    rfl
  | succ m ih =>
    ext r c
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsplit : ∀ f : Fin (2 ^ (m + 1)) → ℝ,
        ∑ k : Fin (2 ^ (m + 1)), f k =
          ∑ k : Fin (2 ^ m), f ⟨k.val, by omega⟩ +
          ∑ k : Fin (2 ^ m), f ⟨k.val + 2 ^ m, by omega⟩ := by
      intro f
      have hcard : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      let e : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
        (finSumFinEquiv (m := 2 ^ m) (n := 2 ^ m)).trans (finCongr hcard.symm)
      rw [← Fintype.sum_equiv e (fun s => f (e s)) (fun k => f k) (fun _ => rfl)]
      rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k _ => congrArg f (Fin.ext (by simp [e]))
      · refine Finset.sum_congr rfl fun k _ => congrArg f (Fin.ext (by simp [e]))
    rw [hsplit]
    have hih : ∀ (a b : Fin (2 ^ m)),
        ∑ k : Fin (2 ^ m), hadamardRaw m k a * hadamardRaw m k b =
          if a = b then ((2 ^ m : ℕ) : ℝ) else 0 := fun a b => by
      have := congrFun (congrFun ih a) b
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have hk1 : ∀ k : Fin (2 ^ m), (⟨k.val, by omega⟩ : Fin (2 ^ (m + 1))).val < 2 ^ m := fun k => k.isLt
    have hk2 : ∀ k : Fin (2 ^ m), ¬ ((⟨k.val + 2 ^ m, by omega⟩ : Fin (2 ^ (m + 1))).val < 2 ^ m) :=
      fun k => by dsimp only; omega
    by_cases hr : r.val < 2 ^ m <;> by_cases hc : c.val < 2 ^ m
    · have hs1 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val, by omega⟩ c =
          ∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val, hr⟩ * hadamardRaw m k ⟨c.val, hc⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
          simp only [hk1 k, hr, hc, ↓reduceDIte]
      have hs2 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val + 2 ^ m, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val + 2 ^ m, by omega⟩ c =
          ∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val, hr⟩ * hadamardRaw m k ⟨c.val, hc⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
          simp only [hk2 k, hr, hc, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hs1, hs2, hih ⟨r.val, hr⟩ ⟨c.val, hc⟩]
      by_cases hrc : r = c
      · subst hrc; simp; ring
      · have hne : (⟨r.val, hr⟩ : Fin (2 ^ m)) ≠ ⟨c.val, hc⟩ := fun he => by
          have hval : r.val = c.val := congrArg (Fin.val : Fin (2 ^ m) → ℕ) he
          exact hrc (Fin.ext hval)
        simp [hrc, hne]
    · have hs1 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val, by omega⟩ c =
          ∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val, hr⟩ * hadamardRaw m k ⟨c.val - 2 ^ m, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
          simp only [hk1 k, hr, hc, ↓reduceDIte]
      have hs2 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val + 2 ^ m, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val + 2 ^ m, by omega⟩ c =
          -(∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val, hr⟩ * hadamardRaw m k ⟨c.val - 2 ^ m, by omega⟩) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
        simp only [hk2 k, hr, hc, ↓reduceDIte, Nat.add_sub_cancel, mul_neg]
      have hne : r ≠ c := fun he => hc (he ▸ hr)
      rw [hs1, hs2, add_neg_cancel, ite_eq_right hne, mul_zero]
    · have hs1 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val, by omega⟩ c =
          ∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val - 2 ^ m, by omega⟩ * hadamardRaw m k ⟨c.val, hc⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
          simp only [hk1 k, hr, hc, ↓reduceDIte]
      have hs2 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val + 2 ^ m, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val + 2 ^ m, by omega⟩ c =
          -(∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val - 2 ^ m, by omega⟩ * hadamardRaw m k ⟨c.val, hc⟩) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
        simp only [hk2 k, hr, hc, ↓reduceDIte, Nat.add_sub_cancel, neg_mul]
      have hne : r ≠ c := fun he => hr (he.symm ▸ hc)
      rw [hs1, hs2, add_neg_cancel, ite_eq_right hne, mul_zero]
    · have hs1 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val, by omega⟩ c =
          ∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val - 2 ^ m, by omega⟩ * hadamardRaw m k ⟨c.val - 2 ^ m, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
          simp only [hk1 k, hr, hc, ↓reduceDIte]
      have hs2 : ∑ k : Fin (2 ^ m), (hadamardRaw (m + 1))ᵀ r ⟨k.val + 2 ^ m, by omega⟩ *
          hadamardRaw (m + 1) ⟨k.val + 2 ^ m, by omega⟩ c =
          ∑ k : Fin (2 ^ m), hadamardRaw m k ⟨r.val - 2 ^ m, by omega⟩ * hadamardRaw m k ⟨c.val - 2 ^ m, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [Matrix.transpose_apply, hadamardRaw_succ, hadamardRaw_succ]
          simp only [hk2 k, hr, hc, ↓reduceDIte, Nat.add_sub_cancel, neg_mul, mul_neg, neg_neg]
      rw [hs1, hs2, hih ⟨r.val - 2 ^ m, by omega⟩ ⟨c.val - 2 ^ m, by omega⟩]
      by_cases hrc : r = c
      · subst hrc; simp; ring
      · have hne : (⟨r.val - 2 ^ m, by omega⟩ : Fin (2 ^ m)) ≠ ⟨c.val - 2 ^ m, by omega⟩ := fun he => by
          have : r.val - 2 ^ m = c.val - 2 ^ m := congrArg Fin.val he
          exact hrc (Fin.ext (by omega))
        simp [hrc, hne]

private lemma hdMat_orth (m : ℕ) (D : Fin (2 ^ m) → Bool) :
    (hdMat m D)ᵀ * hdMat m D = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrad_sq : ∀ b : Bool, radSign b * radSign b = 1 := by intro b; cases b <;> norm_num [radSign]
  have hsum : ∑ k : Fin (2 ^ m), (hdMat m D)ᵀ r k * hdMat m D k c =
      radSign (D r) * radSign (D c) *
        ((∑ k : Fin (2 ^ m), hadamardRaw m k r * hadamardRaw m k c) / (2 ^ m : ℝ)) := by
    simp only [Matrix.transpose_apply, hdMat, hadamardMat, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : Real.sqrt (2 ^ m : ℝ) * Real.sqrt (2 ^ m : ℝ) = (2 ^ m : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc hadamardRaw m k r / Real.sqrt (2 ^ m : ℝ) * radSign (D r) *
          (hadamardRaw m k c / Real.sqrt (2 ^ m : ℝ) * radSign (D c))
        = radSign (D r) * radSign (D c) *
            ((hadamardRaw m k r * hadamardRaw m k c) /
              (Real.sqrt (2 ^ m : ℝ) * Real.sqrt (2 ^ m : ℝ))) := by ring
      _ = radSign (D r) * radSign (D c) * ((hadamardRaw m k r * hadamardRaw m k c) / (2 ^ m : ℝ)) := by
          rw [hsq]
  rw [hsum]
  have hraw := congrFun (congrFun (hadamardRaw_orth m) r) c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hraw
  rw [hraw]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, mul_one, hrad_sq, one_mul]
    exact div_self (by positivity)
  · simp [hrc]

/-- Uniform Rademacher distribution over HD matrices of dimension 2^m. -/
noncomputable def hdDist (m : ℕ) : OrthDist (2 ^ m) where
  Ω := Fin (2 ^ m) → Bool
  prob := fun _ => ((2 : ℝ) ^ (2 ^ m))⁻¹
  nonneg := fun _ => by positivity
  sum_one := by
    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, nsmul_eq_mul]
  mat := hdMat m
  orth := hdMat_orth m

/-- Uniform Rademacher expectation over Fin d -> Bool. -/
noncomputable def radExpect {d : ℕ} (f : (Fin d → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ * ∑ D : Fin d → Bool, f D

private lemma radExpect_eq_hdDist {m : ℕ} (f : (Fin (2 ^ m) → Bool) → ℝ) :
    ∑ ω : (hdDist m).Ω, (hdDist m).prob ω * f ω = radExpect f := by
  unfold radExpect
  change ∑ ω : Fin (2 ^ m) → Bool, ((2 : ℝ) ^ (2 ^ m))⁻¹ * f ω = _
  rw [← Finset.mul_sum]

/-- Efron-Stein / bounded-differences variance bound for uniform Rademacher cubes (Fin d -> Bool):
if flipping coordinate j changes f by at most c j, then E[f^2] - (E[f])^2 <= (1/4) sum_j (c j)^2. -/
private lemma efron_stein_rad {d : ℕ} (f : (Fin d → Bool) → ℝ) (c : Fin d → ℝ)
    (hdiff : ∀ (D : Fin d → Bool) (j : Fin d),
      |f D - f (Function.update D j (!D j))| ≤ c j) :
    radExpect (fun D => (f D) ^ 2) - (radExpect f) ^ 2 ≤ (1 / 4 : ℝ) * ∑ j : Fin d, (c j) ^ 2 := by
  induction d with
  | zero =>
    unfold radExpect
    have : ∀ D : Fin 0 → Bool, D = Fin.elim0 := fun D => funext fun i => i.elim0
    have hsum1 : ∑ D : Fin 0 → Bool, f D = f Fin.elim0 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro D _ hD; exact (hD (this D)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : ∑ D : Fin 0 → Bool, (f D) ^ 2 = (f Fin.elim0) ^ 2 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro D _ hD; exact (hD (this D)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum2]; simp
  | succ d ih =>
    let fT : (Fin d → Bool) → ℝ := fun D => f (Fin.cons true D)
    let fF : (Fin d → Bool) → ℝ := fun D => f (Fin.cons false D)
    have hsplit : ∀ g : (Fin (d + 1) → Bool) → ℝ,
        radExpect g = (1 / 2 : ℝ) * radExpect (fun D => g (Fin.cons true D)) +
          (1 / 2 : ℝ) * radExpect (fun D => g (Fin.cons false D)) := by
      intro g
      unfold radExpect
      let e : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun D => (D 0, Fin.tail D)
          left_inv := fun ⟨b, D⟩ => by simp
          right_inv := fun D => by simp }
      rw [← Fintype.sum_equiv e (fun p => g (e p)) (fun D => g D) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [e, Equiv.coe_fn_mk, pow_succ]
      ring
    have hVarT := ih fT (fun j => c j.succ) (fun D j => by
      let DT : Fin (d + 1) → Bool := Fin.cons true D
      have hupd : Fin.cons (α := fun _ => Bool) true (Function.update D j (!D j)) =
          Function.update DT j.succ (!(DT j.succ)) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [DT, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro r; by_cases hr : r = j <;> simp [DT, hr]
      dsimp [fT]; rw [hupd]; exact hdiff DT j.succ)
    have hVarF := ih fF (fun j => c j.succ) (fun D j => by
      let DF : Fin (d + 1) → Bool := Fin.cons false D
      have hupd : Fin.cons (α := fun _ => Bool) false (Function.update D j (!D j)) =
          Function.update DF j.succ (!(DF j.succ)) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [DF, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro r; by_cases hr : r = j <;> simp [DF, hr]
      dsimp [fF]; rw [hupd]; exact hdiff DF j.succ)
    have hmean_diff : |radExpect fT - radExpect fF| ≤ c 0 := by
      have hsub : radExpect fT - radExpect fF = radExpect (fun D => fT D - fF D) := by
        unfold radExpect; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub]
      unfold radExpect
      rw [abs_mul, abs_of_pos (by positivity)]
      calc ((2 : ℝ) ^ d)⁻¹ * |∑ D : Fin d → Bool, (fT D - fF D)|
          ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ D : Fin d → Bool, |fT D - fF D| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ _D : Fin d → Bool, c 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ => ?_) (by positivity)
            let DT : Fin (d + 1) → Bool := Fin.cons true D
            have hupd : Fin.cons (α := fun _ => Bool) false D =
                Function.update DT 0 (!(DT 0)) := by
              funext i; refine Fin.cases ?_ ?_ i <;> simp [DT]
            dsimp [fT, fF]; rw [hupd]; exact hdiff DT 0
        _ = c 0 := by
            simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, nsmul_eq_mul]
    have hmean_sq : (radExpect fT - radExpect fF) ^ 2 ≤ (c 0) ^ 2 := by
      have hc0 : 0 ≤ c 0 := (abs_nonneg _).trans hmean_diff
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hmean_diff 2
      simpa [sq_abs] using hsq
    rw [hsplit (fun D => (f D) ^ 2), hsplit f]
    have hlaw :
        (1 / 2 : ℝ) * radExpect (fun D => (fT D) ^ 2) + (1 / 2 : ℝ) * radExpect (fun D => (fF D) ^ 2) -
          ((1 / 2 : ℝ) * radExpect fT + (1 / 2 : ℝ) * radExpect fF) ^ 2 =
        (1 / 2 : ℝ) * (radExpect (fun D => (fT D) ^ 2) - (radExpect fT) ^ 2) +
        (1 / 2 : ℝ) * (radExpect (fun D => (fF D) ^ 2) - (radExpect fF) ^ 2) +
        (1 / 4 : ℝ) * (radExpect fT - radExpect fF) ^ 2 := by ring
    change (1 / 2 : ℝ) * radExpect (fun D => (fT D) ^ 2) +
        (1 / 2 : ℝ) * radExpect (fun D => (fF D) ^ 2) -
        ((1 / 2 : ℝ) * radExpect fT + (1 / 2 : ℝ) * radExpect fF) ^ 2 ≤ _
    rw [hlaw, Fin.sum_univ_succ]
    linarith

private lemma cosh_le_exp_half_sq (a : ℝ) :
    (Real.exp a + Real.exp (-a)) / 2 ≤ Real.exp (a ^ 2 / 2) := by
  have h := Real.cosh_le_exp_half_sq a
  rwa [Real.cosh_eq] at h

private lemma radExpect_exp_linear {d : ℕ} (w : Fin d → ℝ) :
    radExpect (fun D => Real.exp (∑ j : Fin d, radSign (D j) * w j)) =
      ∏ j : Fin d, ((Real.exp (w j) + Real.exp (-w j)) / 2) := by
  unfold radExpect
  have hprod : ∑ D : Fin d → Bool, Real.exp (∑ j : Fin d, radSign (D j) * w j) =
      ∏ j : Fin d, (Real.exp (w j) + Real.exp (-w j)) := by
    simp_rw [Real.exp_sum]
    rw [← Fintype.prod_sum (fun j b => Real.exp (radSign b * w j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [radSign]
  rw [hprod]
  have h2 : ((2 : ℝ) ^ d)⁻¹ = ∏ _j : Fin d, (2 : ℝ)⁻¹ := by
    simp [Finset.prod_const]
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => by ring

-- Lemma 7 (lem:maxz, L516-L524, Appendix A L800-L856): Max/min coordinate square bound under randomized Walsh-Hadamard rotation R = H D (d = 2^m).
-- [REPAIR] IMPLICIT_GUARD: Requires d = 2^m per the Walsh-Hadamard construction at L500-L508 (with 1/sqrt(d) orthogonal normalization explicitly used in Appendix A L826).
def claim_8 : Prop :=
  ∀ (n m : ℕ) (X : Fin n → Fin (2 ^ m) → ℝ) (i : Fin n),
    let hd : 0 < 2 ^ m := pow_pos (by norm_num) m
    let R := hdDist m
    (∑ ω : R.Ω, R.prob ω * (vecMin hd ((R.mat ω).mulVec (X i))) ^ 2) =
      (∑ ω : R.Ω, R.prob ω * (vecMax hd ((R.mat ω).mulVec (X i))) ^ 2) ∧
    (∑ ω : R.Ω, R.prob ω * (vecMax hd ((R.mat ω).mulVec (X i))) ^ 2) ≤
      vecEnergy (X i) * (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((2 ^ m : ℕ) : ℝ)

theorem prove_claim_8 : claim_8 := by
  intro n m X i
  dsimp only
  have hd : 0 < 2 ^ m := pow_pos (by norm_num) m
  have hd_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  let x : Fin (2 ^ m) → ℝ := X i
  let Z : (Fin (2 ^ m) → Bool) → Fin (2 ^ m) → ℝ := fun D => (hdMat m D).mulVec x
  have hZ_neg : ∀ D : Fin (2 ^ m) → Bool, Z (fun j => !D j) = -Z D := fun D => by
    funext r
    simp only [Z, Matrix.mulVec, dotProduct, Pi.neg_apply, hdMat, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases D c <;> simp [radSign]
  have hmin_eq_neg_max : ∀ D : Fin (2 ^ m) → Bool,
      vecMin hd (Z (fun j => !D j)) = -vecMax hd (Z D) := fun D => by
    rw [hZ_neg D]
    unfold vecMin vecMax
    apply le_antisymm
    · obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (Z D)
      calc Finset.univ.inf' _ (-Z D) ≤ (-Z D) r := Finset.inf'_le (-Z D) (Finset.mem_univ r)
        _ = -Finset.univ.sup' _ (Z D) := by simp [hr]
    · refine Finset.le_inf' _ _ fun r _ => ?_
      have hle := Finset.le_sup' (Z D) (Finset.mem_univ r)
      change -Finset.univ.sup' _ (Z D) ≤ -(Z D r); linarith
  have hrad1 := radExpect_eq_hdDist (m := m) (fun D => (vecMin hd (Z D)) ^ 2)
  have hrad2 := radExpect_eq_hdDist (m := m) (fun D => (vecMax hd (Z D)) ^ 2)
  change (∑ ω : (hdDist m).Ω, (hdDist m).prob ω * (vecMin hd (Z ω)) ^ 2) =
      (∑ ω : (hdDist m).Ω, (hdDist m).prob ω * (vecMax hd (Z ω)) ^ 2) ∧
    (∑ ω : (hdDist m).Ω, (hdDist m).prob ω * (vecMax hd (Z ω)) ^ 2) ≤
      vecEnergy x * (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((2 ^ m : ℕ) : ℝ)
  rw [hrad1, hrad2]
  let d : ℕ := 2 ^ m
  constructor
  · -- Symmetry: D -> !D bijection
    unfold radExpect
    congr 1
    let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun D j => !D j
        invFun := fun D j => !D j
        left_inv := fun D => funext fun j => Bool.not_not (D j)
        right_inv := fun D => funext fun j => Bool.not_not (D j) }
    rw [← Fintype.sum_equiv e (fun D => (vecMin hd (Z (e D))) ^ 2)
      (fun D => (vecMin hd (Z D)) ^ 2) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun D _ => ?_
    change (vecMin hd (Z (fun j => !D j))) ^ 2 = (vecMax hd (Z D)) ^ 2
    rw [hmin_eq_neg_max D, neg_sq]
  · -- Variance + Expectation^2 decomposition
    let f : (Fin d → Bool) → ℝ := fun D => vecMax hd (Z D)
    -- Step 1: Variance bound via Efron-Stein: Var(f) <= vecEnergy x / d <= 2 * vecEnergy x / d
    have hdiff : ∀ (D : Fin d → Bool) (j : Fin d),
        |f D - f (Function.update D j (!D j))| ≤ 2 * |x j| / Real.sqrt (d : ℝ) := by
      intro D j
      let D' := Function.update D j (!D j)
      have hpt : ∀ r : Fin d, |Z D r - Z D' r| ≤ 2 * |x j| / Real.sqrt (d : ℝ) := fun r => by
        have hsub : Z D r - Z D' r =
            hadamardMat m r j * (radSign (D j) - radSign (!D j)) * x j := by
          simp only [Z, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, hdMat]
          rw [Finset.sum_eq_single j]
          · dsimp [D']; rw [Function.update_self]; ring
          · intro c _ hc; dsimp [D']; rw [Function.update_of_ne hc]; ring
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsub, abs_mul, abs_mul]
        have habs_H : |hadamardMat m r j| = 1 / Real.sqrt (d : ℝ) := by
          unfold hadamardMat
          rw [abs_div, hadamardRaw_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
          dsimp [d]; norm_cast
        have habs_rad : |radSign (D j) - radSign (!D j)| = 2 := by
          cases D j <;> norm_num [radSign]
        rw [habs_H, habs_rad]
        apply le_of_eq; ring
      have hle1 : f D - f D' ≤ 2 * |x j| / Real.sqrt (d : ℝ) := by
        obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (Z D)
        have h1 : f D = Z D r := hr
        have h2 : Z D' r ≤ f D' := Finset.le_sup' (Z D') (Finset.mem_univ r)
        have h3 : Z D r - Z D' r ≤ 2 * |x j| / Real.sqrt (d : ℝ) := (le_abs_self _).trans (hpt r)
        linarith
      have hle2 : f D' - f D ≤ 2 * |x j| / Real.sqrt (d : ℝ) := by
        obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (Z D')
        have h1 : f D' = Z D' r := hr
        have h2 : Z D r ≤ f D := Finset.le_sup' (Z D) (Finset.mem_univ r)
        have h3 : Z D' r - Z D r ≤ 2 * |x j| / Real.sqrt (d : ℝ) := by
          have := (neg_le_abs (Z D r - Z D' r)).trans (hpt r)
          linarith
        linarith
      exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩
    have hvar : radExpect (fun D => (f D) ^ 2) - (radExpect f) ^ 2 ≤ 2 * vecEnergy x / (d : ℝ) := by
      have hes := efron_stein_rad f (fun j => 2 * |x j| / Real.sqrt (d : ℝ)) hdiff
      have hrhs : (1 / 4 : ℝ) * ∑ j : Fin d, (2 * |x j| / Real.sqrt (d : ℝ)) ^ 2 =
          vecEnergy x / (d : ℝ) := by
        have hsq : ∀ j : Fin d, (2 * |x j| / Real.sqrt (d : ℝ)) ^ 2 = 4 * (x j) ^ 2 / (d : ℝ) := fun j => by
          rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hd_pos.le]; ring
        simp_rw [hsq, ← Finset.sum_div, ← Finset.mul_sum]
        unfold vecEnergy; ring
      rw [hrhs] at hes
      have he_nn : 0 ≤ vecEnergy x / (d : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd_pos.le
      linarith [show 2 * vecEnergy x / (d : ℝ) = 2 * (vecEnergy x / (d : ℝ)) by ring]
    -- Step 2: Expectation bound (radExpect f)^2 <= 2 * log d * vecEnergy x / d
    have hmean_sq : (radExpect f) ^ 2 ≤ 2 * Real.log (d : ℝ) * vecEnergy x / (d : ℝ) := by
      -- First note radExpect f >= 0 because Z(D)_0 has mean 0 and f(D) >= Z(D)_0
      have hmean_nn : 0 ≤ radExpect f := by
        have h0_mean : radExpect (fun D => Z D ⟨0, hd⟩) = 0 := by
          unfold radExpect
          have hsum0 : ∑ D : Fin d → Bool, Z D ⟨0, hd⟩ = 0 := by
            let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
              { toFun := fun D j => !D j
                invFun := fun D j => !D j
                left_inv := fun D => funext fun j => Bool.not_not (D j)
                right_inv := fun D => funext fun j => Bool.not_not (D j) }
            have hneg : ∑ D : Fin d → Bool, Z D ⟨0, hd⟩ = -(∑ D : Fin d → Bool, Z D ⟨0, hd⟩) := by
              conv_lhs => rw [← Fintype.sum_equiv e (fun D => Z (e D) ⟨0, hd⟩) (fun D => Z D ⟨0, hd⟩) (fun _ => rfl)]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun D _ => ?_
              have := congrFun (hZ_neg D) ⟨0, hd⟩
              simpa [e] using this
            linarith
          rw [hsum0, mul_zero]
        rw [← h0_mean]
        unfold radExpect
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ => ?_) (by positivity)
        exact Finset.le_sup' (Z D) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
      by_cases hm0 : m = 0
      · subst hm0
        -- d = 1: f(D) = Z(D)_0 has mean 0
        have hf0 : radExpect f = 0 := by
          have heq : ∀ D : Fin (2 ^ 0) → Bool, f D = Z D ⟨0, hd⟩ := fun D => by
            dsimp [f]; unfold vecMax
            apply le_antisymm
            · refine Finset.sup'_le _ _ fun r _ => ?_
              have : r = ⟨0, hd⟩ := Subsingleton.elim r _
              rw [this]; rfl
            · exact Finset.le_sup' (Z D) (Finset.mem_univ _)
          rw [show f = fun D => Z D ⟨0, hd⟩ from funext heq]
          unfold radExpect
          have hsum0 : ∑ D : Fin (2 ^ 0) → Bool, Z D ⟨0, hd⟩ = 0 := by
            let e : (Fin (2 ^ 0) → Bool) ≃ (Fin (2 ^ 0) → Bool) :=
              { toFun := fun D j => !D j, invFun := fun D j => !D j,
                left_inv := fun D => funext fun j => Bool.not_not _,
                right_inv := fun D => funext fun j => Bool.not_not _ }
            have hneg : ∑ D, Z D ⟨0, hd⟩ = -(∑ D, Z D ⟨0, hd⟩) := by
              conv_lhs => rw [← Fintype.sum_equiv e (fun D => Z (e D) ⟨0, hd⟩) (fun D => Z D ⟨0, hd⟩) (fun _ => rfl)]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun D _ => by simpa [e] using congrFun (hZ_neg D) ⟨0, hd⟩
            linarith
          rw [hsum0, mul_zero]
        rw [hf0]; dsimp only [d]; norm_num
      · by_cases hE0 : vecEnergy x = 0
        · have hx0 : ∀ j : Fin d, x j = 0 := fun j => by
            have hle : (x j) ^ 2 ≤ vecEnergy x :=
              Finset.single_le_sum (f := fun r => (x r) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            nlinarith
          have hf0 : ∀ D, f D = 0 := fun D => by
            have hZ0 : Z D = 0 := funext fun r => by simp [Z, Matrix.mulVec, dotProduct, hx0]
            dsimp [f]; rw [hZ0]; unfold vecMax
            apply le_antisymm
            · exact Finset.sup'_le _ _ fun _ _ => le_rfl
            · exact Finset.le_sup' (0 : Fin d → ℝ) (Finset.mem_univ ⟨0, hd⟩)
          have hmf : radExpect f = 0 := by simp [radExpect, hf0]
          rw [hmf, hE0]; simp
        · have hE_pos : 0 < vecEnergy x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hE0)
          have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
            have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
            exact_mod_cast (show 1 < d by omega)
          have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
          set β : ℝ := Real.sqrt (2 * (d : ℝ) * Real.log (d : ℝ) / vecEnergy x)
          have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
          -- Jensen for exp: exp(β * E[f]) <= E[exp(β * f)] <= sum_r E[exp(β * Z_r)]
          have hjensen : Real.exp (β * radExpect f) ≤ radExpect (fun D => Real.exp (β * f D)) := by
            have h1 : β * radExpect f = ∑ D : Fin d → Bool, ((2 : ℝ) ^ d)⁻¹ • (β * f D) := by
              unfold radExpect
              simp only [smul_eq_mul, ← Finset.mul_sum]; ring
            rw [h1]
            have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
              (w := fun (_ : Fin d → Bool) => ((2 : ℝ) ^ d)⁻¹)
              (p := fun D => β * f D)
              (fun _ _ => by positivity)
              (by simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, nsmul_eq_mul])
              (fun _ _ => Set.mem_univ _)
            simpa [radExpect, smul_eq_mul, Finset.mul_sum] using hconv
          have hsum_exp : radExpect (fun D => Real.exp (β * f D)) ≤
              ∑ r : Fin d, radExpect (fun D => Real.exp (β * Z D r)) := by
            have hlin : ∑ r : Fin d, radExpect (fun D => Real.exp (β * Z D r)) =
                radExpect (fun D => ∑ r : Fin d, Real.exp (β * Z D r)) := by
              unfold radExpect; rw [← Finset.mul_sum, Finset.sum_comm]
            rw [hlin]
            unfold radExpect
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ => ?_) (by positivity)
            obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (Z D)
            change Real.exp (β * vecMax hd (Z D)) ≤ _
            rw [show vecMax hd (Z D) = Z D r from hr]
            exact Finset.single_le_sum (f := fun j => Real.exp (β * Z D j))
              (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ r)
          have hrow_mgf : ∀ r : Fin d,
              radExpect (fun D => Real.exp (β * Z D r)) ≤ Real.exp (β ^ 2 * vecEnergy x / (2 * (d : ℝ))) := by
            intro r
            have hZ_rw : ∀ D : Fin d → Bool,
                β * Z D r = ∑ j : Fin d, radSign (D j) * (β * hadamardMat m r j * x j) := fun D => by
              simp only [Z, Matrix.mulVec, dotProduct, hdMat, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hZ_rw]
            rw [radExpect_exp_linear]
            calc ∏ j : Fin d, ((Real.exp (β * hadamardMat m r j * x j) +
                    Real.exp (-(β * hadamardMat m r j * x j))) / 2)
                ≤ ∏ j : Fin d, Real.exp ((β * hadamardMat m r j * x j) ^ 2 / 2) := by
                  have hprod_le : ∀ (s : Finset (Fin d)),
                      ∏ j ∈ s, ((Real.exp (β * hadamardMat m r j * x j) +
                        Real.exp (-(β * hadamardMat m r j * x j))) / 2) ≤
                      ∏ j ∈ s, Real.exp ((β * hadamardMat m r j * x j) ^ 2 / 2) := by
                    intro s
                    induction s using Finset.cons_induction with
                    | empty => simp
                    | cons a s ha ih =>
                      rw [Finset.prod_cons, Finset.prod_cons]
                      exact mul_le_mul (cosh_le_exp_half_sq _) ih
                        (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
                  exact hprod_le Finset.univ
              _ = Real.exp (∑ j : Fin d, (β * hadamardMat m r j * x j) ^ 2 / 2) := by
                  rw [Real.exp_sum]
              _ = Real.exp (β ^ 2 * vecEnergy x / (2 * (d : ℝ))) := by
                  congr 1
                  have hterm : ∀ j : Fin d,
                      (β * hadamardMat m r j * x j) ^ 2 / 2 = β ^ 2 * (x j) ^ 2 / (2 * (d : ℝ)) := fun j => by
                    unfold hadamardMat
                    have hraw2 : (hadamardRaw m r j) ^ 2 = 1 := by
                      have := hadamardRaw_abs m r j
                      nlinarith [sq_abs (hadamardRaw m r j)]
                    have hsqd : (Real.sqrt (2 ^ m : ℝ)) ^ 2 = (d : ℝ) := by
                      rw [Real.sq_sqrt (by positivity)]; simp [d]
                    calc (β * (hadamardRaw m r j / Real.sqrt (2 ^ m : ℝ)) * x j) ^ 2 / 2
                        = β ^ 2 * (hadamardRaw m r j) ^ 2 * (x j) ^ 2 /
                            (2 * (Real.sqrt (2 ^ m : ℝ)) ^ 2) := by ring
                      _ = β ^ 2 * (x j) ^ 2 / (2 * (d : ℝ)) := by rw [hraw2, hsqd]; ring
                  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
                  rfl
          have htot : Real.exp (β * radExpect f) ≤
              Real.exp (Real.log (d : ℝ) + β ^ 2 * vecEnergy x / (2 * (d : ℝ))) := by
            calc Real.exp (β * radExpect f)
                ≤ ∑ r : Fin d, radExpect (fun D => Real.exp (β * Z D r)) := hjensen.trans hsum_exp
              _ ≤ ∑ _r : Fin d, Real.exp (β ^ 2 * vecEnergy x / (2 * (d : ℝ))) :=
                  Finset.sum_le_sum fun r _ => hrow_mgf r
              _ = (d : ℝ) * Real.exp (β ^ 2 * vecEnergy x / (2 * (d : ℝ))) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ = Real.exp (Real.log (d : ℝ) + β ^ 2 * vecEnergy x / (2 * (d : ℝ))) := by
                  rw [Real.exp_add, Real.exp_log hd_pos]
          have hlin : β * radExpect f ≤ Real.log (d : ℝ) + β ^ 2 * vecEnergy x / (2 * (d : ℝ)) :=
            Real.exp_le_exp.mp htot
          have hβ_sq : β ^ 2 = 2 * (d : ℝ) * Real.log (d : ℝ) / vecEnergy x :=
            Real.sq_sqrt (by positivity)
          have hsimp : Real.log (d : ℝ) + β ^ 2 * vecEnergy x / (2 * (d : ℝ)) = 2 * Real.log (d : ℝ) := by
            rw [hβ_sq]
            field_simp [hE_pos.ne', hd_pos.ne']
            ring
          rw [hsimp] at hlin
          have hdiv : radExpect f ≤ 2 * Real.log (d : ℝ) / β := (le_div_iff₀' hβ_pos).mpr hlin
          have hsq := pow_le_pow_left₀ hmean_nn hdiv 2
          calc (radExpect f) ^ 2
              ≤ (2 * Real.log (d : ℝ) / β) ^ 2 := hsq
            _ = 4 * (Real.log (d : ℝ)) ^ 2 / β ^ 2 := by ring
            _ = 2 * Real.log (d : ℝ) * vecEnergy x / (d : ℝ) := by
                rw [hβ_sq]
                field_simp [hE_pos.ne', hd_pos.ne', hlog_pos.ne']
                ring
    have hcomb : radExpect (fun D => (f D) ^ 2) ≤
        2 * vecEnergy x / (d : ℝ) + 2 * Real.log (d : ℝ) * vecEnergy x / (d : ℝ) := by
      linarith
    calc radExpect (fun D => (f D) ^ 2)
        ≤ 2 * vecEnergy x / (d : ℝ) + 2 * Real.log (d : ℝ) * vecEnergy x / (d : ℝ) := hcomb
      _ = vecEnergy x * (2 * Real.log (d : ℝ) + 2) / (d : ℝ) := by ring

-- Theorem 3 (thm:rhd, L527-L534): MSE bound for stochastic rotated quantization pi_srk(HD).
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 2 <= k, and d = 2^m (Walsh-Hadamard dimension with 1/sqrt(d) orthogonal normalization per Section 3 L500-L508 and Appendix A L826).
def claim_9 : Prop :=
  ∀ (n m k : ℕ), 0 < n → 2 ≤ k →
  ∀ (X : Fin n → Fin (2 ^ m) → ℝ),
    srkMSE (pow_pos (by norm_num) m) k (hdDist m) X ≤
      (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((n : ℝ) * ((k : ℝ) - 1) ^ 2) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, vecEnergy (X i))

theorem prove_claim_9 : claim_9 := by
  intro n m k hn hk X
  have hd : 0 < 2 ^ m := pow_pos (by norm_num) m
  have hd_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hL6 := prove_claim_7 n (2 ^ m) k hn hd hk (hdDist m) X
  have hsum_i : ∑ i : Fin n, ∑ ω : (hdDist m).Ω, (hdDist m).prob ω *
      ((vecMax hd (((hdDist m).mat ω).mulVec (X i))) ^ 2 +
       (vecMin hd (((hdDist m).mat ω).mulVec (X i))) ^ 2) ≤
      2 * (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((2 ^ m : ℕ) : ℝ) * ∑ i : Fin n, vecEnergy (X i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hsym, hbd⟩ := prove_claim_8 n m X i
    have hsplit : ∑ ω : (hdDist m).Ω, (hdDist m).prob ω *
        ((vecMax hd (((hdDist m).mat ω).mulVec (X i))) ^ 2 +
         (vecMin hd (((hdDist m).mat ω).mulVec (X i))) ^ 2) =
        (∑ ω : (hdDist m).Ω, (hdDist m).prob ω * (vecMax hd (((hdDist m).mat ω).mulVec (X i))) ^ 2) +
        (∑ ω : (hdDist m).Ω, (hdDist m).prob ω * (vecMin hd (((hdDist m).mat ω).mulVec (X i))) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hsym]
    linarith [show 2 * (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((2 ^ m : ℕ) : ℝ) * vecEnergy (X i) =
      2 * (vecEnergy (X i) * (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((2 ^ m : ℕ) : ℝ)) by ring]
  have hfac_nn : 0 ≤ ((2 ^ m : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) := by positivity
  calc srkMSE hd k (hdDist m) X
      ≤ ((2 ^ m : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) *
          (2 * (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((2 ^ m : ℕ) : ℝ) * ∑ i : Fin n, vecEnergy (X i)) :=
        hL6.trans (mul_le_mul_of_nonneg_left hsum_i hfac_nn)
    _ = (2 * Real.log ((2 ^ m : ℕ) : ℝ) + 2) / ((n : ℝ) * ((k : ℝ) - 1) ^ 2) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, vecEnergy (X i)) := by
        field_simp [hd_pos.ne']

/-! #### 1.3 Client Sampling (Lemma 8, Section 5, L650-L661) -/

/-- Independent zero-mean additive-noise averaging protocol of the form eq. (8) (L638):
hat{X} = R^{-1} (1/n) sum_i Y_i where R^{-1} Y_i - X_i are independent across clients with mean 0. -/
structure AvgProtocol (n d : ℕ) where
  Ω : Fin n → Type
  [fin : ∀ i, Fintype (Ω i)]
  prob : ∀ i, Ω i → ℝ
  nonneg : ∀ i ω, 0 ≤ prob i ω
  sum_one : ∀ i, ∑ ω, prob i ω = 1
  est : (i : Fin n) → (Fin d → ℝ) → Ω i → Fin d → ℝ
  unbiased : ∀ (i : Fin n) (x : Fin d → ℝ) (j : Fin d),
    ∑ ω, prob i ω * est i x ω j = x j
  comm : (i : Fin n) → (Fin d → ℝ) → ℝ

instance {n d : ℕ} (π : AvgProtocol n d) (i : Fin n) : Fintype (π.Ω i) := π.fin i

noncomputable def avgProtoMSE {n d : ℕ} (π : AvgProtocol n d) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i : Fin n, π.prob i (ω i)) *
    vecEnergy ((fun j => (∑ i : Fin n, π.est i (X i) (ω i) j) / (n : ℝ)) - empMean X)

def avgProtoComm {n d : ℕ} (π : AvgProtocol n d) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, π.comm i (X i)

/-- Bernoulli(p) client sampling probability mass on S : Finset (Fin n). -/
def sampleMass {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  p ^ S.card * (1 - p) ^ (n - S.card)

noncomputable def sampledMSE {n d : ℕ} (π : AvgProtocol n d) (p : ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), sampleMass p S *
    ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i : Fin n, π.prob i (ω i)) *
      vecEnergy ((fun j => (∑ i ∈ S, π.est i (X i) (ω i) j) / ((n : ℝ) * p)) - empMean X)

noncomputable def sampledComm {n d : ℕ} (π : AvgProtocol n d) (p : ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), sampleMass p S * ∑ i ∈ S, π.comm i (X i)

private lemma sampleMass_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ S : Finset (Fin n), sampleMass p S = 1 := by
  have h1 : (∏ _i ∈ (Finset.univ : Finset (Fin n)), (p + (1 - p))) = 1 := by simp
  rw [Finset.prod_add] at h1
  rw [← h1]
  have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold sampleMass
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]

private lemma sampleMass_prob_mem {n : ℕ} (p : ℝ) (i : Fin n) :
    ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) = p := by
  have h1 : ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) =
      ∏ r : Fin n, ((if r = i then p else p) + (if r = i then 0 else 1 - p)) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold sampleMass
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, mul_one, ite_self]
      have h2 : ∏ r ∈ Finset.univ \ S, (if r = i then (0 : ℝ) else 1 - p) = (1 - p) ^ (n - S.card) := by
        have : ∀ r ∈ Finset.univ \ S, (if r = i then (0 : ℝ) else 1 - p) = 1 - p := fun r hr => by
          have hne : r ≠ i := fun he => (Finset.mem_sdiff.mp hr).2 (he ▸ hi)
          simp [hne]
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, h2]
    · simp only [hi, ↓reduceIte, mul_zero]
      have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.prod_eq_zero hi_mem (by simp), mul_zero]
  rw [h1, Finset.prod_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sampleMass_prob_both {n : ℕ} (p : ℝ) (i k : Fin n) (hik : i ≠ k) :
    ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) *
      (if k ∈ S then (1 : ℝ) else 0) = p ^ 2 := by
  have h1 : ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) *
      (if k ∈ S then (1 : ℝ) else 0) =
      ∏ r : Fin n, (p + (if r = i ∨ r = k then (0 : ℝ) else 1 - p)) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold sampleMass
    by_cases hi : i ∈ S <;> by_cases hk : k ∈ S
    · simp only [hi, hk, ↓reduceIte, mul_one]
      have h2 : ∏ r ∈ Finset.univ \ S, (if r = i ∨ r = k then (0 : ℝ) else 1 - p) =
          (1 - p) ^ (n - S.card) := by
        have : ∀ r ∈ Finset.univ \ S, (if r = i ∨ r = k then (0 : ℝ) else 1 - p) = 1 - p := fun r hr => by
          have hni : r ≠ i := fun he => (Finset.mem_sdiff.mp hr).2 (he ▸ hi)
          have hnk : r ≠ k := fun he => (Finset.mem_sdiff.mp hr).2 (he ▸ hk)
          simp [hni, hnk]
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, h2]
    · simp only [hi, hk, ↓reduceIte, mul_zero]
      have hk_mem : k ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩
      rw [Finset.prod_eq_zero hk_mem (by simp), mul_zero]
    · simp only [hi, hk, ↓reduceIte, mul_zero, zero_mul]
      have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.prod_eq_zero hi_mem (by simp), mul_zero]
    · simp only [hi, hk, ↓reduceIte, mul_zero]
      have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.prod_eq_zero hi_mem (by simp), mul_zero]
  rw [h1]
  have hpair : ∏ r : Fin n, (p + (if r = i ∨ r = k then (0 : ℝ) else 1 - p)) =
      ∏ r ∈ ({i, k} : Finset (Fin n)), (p + (if r = i ∨ r = k then (0 : ℝ) else 1 - p)) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
    have hni : r ≠ i := fun h => hr (Finset.mem_insert.mpr (Or.inl h))
    have hnk : r ≠ k := fun h => hr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    simp [hni, hnk]
  rw [hpair, Finset.prod_pair hik]
  simp [sq]

-- Lemma 8 (lem:sampling, L650-L661): MSE and communication cost of client-sampled protocol pi_p.
-- [REPAIR] TYPO_FIX: The displayed equation at L655 prints (1-p)/(np) sum_i ||X_i||_2^2, omitting the factor 1/n that is explicitly computed in the proof at L690 ((1-p)/(np) * (1/n) sum_i ||X_i||_2^2); formalizes the intended identity (1/p) E(pi, X^n) + (1-p)/(n^2 p) sum_i ||X_i||_2^2 proved at L690.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 0 < p <= 1 (positive sampling probability), and models eq. (8) protocols as finite-support independent zero-mean additive-noise averaging protocols AvgProtocol n d.
def claim_11 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (π : AvgProtocol n d) (p : ℝ), 0 < p → p ≤ 1 →
  ∀ (X : Fin n → Fin d → ℝ),
    sampledMSE π p X = (1 / p) * avgProtoMSE π X +
      ((1 - p) / ((n : ℝ) ^ 2 * p)) * ∑ i : Fin n, vecEnergy (X i) ∧
    sampledComm π p X = p * avgProtoComm π X

theorem prove_claim_11 : claim_11 := by
  intro n d hn π p hp0 _hp1 X
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  -- Helper: expectation of products over independent clients
  have hprod_sum : ∀ (f : ∀ i : Fin n, π.Ω i → ℝ),
      ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) * (∏ i, f i (ω i)) =
        ∏ i : Fin n, ∑ w : π.Ω i, π.prob i w * f i w := by
    intro f
    rw [Fintype.prod_sum (fun i w => π.prob i w * f i w)]
    refine Finset.sum_congr rfl fun ω _ => by rw [Finset.prod_mul_distrib]
  have hmarg : ∀ (a : Fin n) (g : π.Ω a → ℝ),
      ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) * g (ω a) =
        ∑ w : π.Ω a, π.prob a w * g w := by
    intro a g
    let f : ∀ i : Fin n, π.Ω i → ℝ := fun i w => if h : i = a then g (h ▸ w) else 1
    have h1 := hprod_sum f
    have h2 : ∀ ω : (∀ i : Fin n, π.Ω i), ∏ i : Fin n, f i (ω i) = g (ω a) := fun ω => by
      rw [Finset.prod_eq_single a]
      · simp [f]
      · intro i _ hi; simp [f, hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h2] at h1
    rw [h1, Finset.prod_eq_single a]
    · simp [f]
    · intro i _ hi; simp [f, hi, π.sum_one i]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcross : ∀ (a b : Fin n) (hab : a ≠ b) (ga : π.Ω a → ℝ) (gb : π.Ω b → ℝ),
      ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) * (ga (ω a) * gb (ω b)) =
        (∑ w : π.Ω a, π.prob a w * ga w) * (∑ w : π.Ω b, π.prob b w * gb w) := by
    intro a b hab ga gb
    let f : ∀ i : Fin n, π.Ω i → ℝ := fun i w =>
      (if h : i = a then ga (h ▸ w) else 1) * (if h : i = b then gb (h ▸ w) else 1)
    have h1 := hprod_sum f
    have h2 : ∀ ω : (∀ i : Fin n, π.Ω i), ∏ i : Fin n, f i (ω i) = ga (ω a) * gb (ω b) := fun ω => by
      rw [← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
      · rw [Finset.prod_pair hab]
        simp [f, hab, Ne.symm hab]
      · intro i _ hi
        have ha : i ≠ a := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
        have hb : i ≠ b := fun h => hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        simp [f, ha, hb]
    simp_rw [h2] at h1
    rw [h1]
    rw [← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
    · rw [Finset.prod_pair hab]
      simp [f, hab, Ne.symm hab]
    · intro i _ hi
      have ha : i ≠ a := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
      have hb : i ≠ b := fun h => hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      simp [f, ha, hb, π.sum_one i]
  have hprob_total : ∑ ω : (∀ i : Fin n, π.Ω i), ∏ i, π.prob i (ω i) = 1 := by
    have := hprod_sum (fun _ _ => (1 : ℝ))
    simp [π.sum_one] at this
    exact this
  let err : (i : Fin n) → π.Ω i → Fin d → ℝ := fun i w j => π.est i (X i) w j - X i j
  have herr_zero : ∀ i j, ∑ w : π.Ω i, π.prob i w * err i w j = 0 := fun i j => by
    simp only [err, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π.unbiased, π.sum_one, one_mul, sub_self]
  let v_i : Fin n → Fin d → ℝ := fun i j => ∑ w : π.Ω i, π.prob i w * (err i w j) ^ 2
  -- Compute expected squared error for any subset S and scale c
  have hexp_subset : ∀ (S : Finset (Fin n)) (c : ℝ) (j : Fin d),
      ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) *
        ((∑ i ∈ S, err i (ω i) j) / c) ^ 2 =
        (∑ i ∈ S, v_i i j) / c ^ 2 := by
    intro S c j
    have hsq : ∀ ω : (∀ i : Fin n, π.Ω i), ((∑ i ∈ S, err i (ω i) j) / c) ^ 2 =
        (∑ i ∈ S, ∑ k ∈ S, err i (ω i) j * err k (ω k) j) / c ^ 2 := fun ω => by
      rw [div_pow, sq, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hsq, ← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp_rw [← sq]
      exact hmarg i (fun w => (err i w j) ^ 2)
    · intro k _ hki
      rw [hcross i k (Ne.symm hki) (fun w => err i w j) (fun w => err k w j),
        herr_zero i j, zero_mul]
    · intro h; exact (h hi).elim
  have havg_eq : avgProtoMSE π X = (∑ i : Fin n, ∑ j : Fin d, v_i i j) / (n : ℝ) ^ 2 := by
    unfold avgProtoMSE vecEnergy
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => v_i i j), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrew : ∀ ω : (∀ i : Fin n, π.Ω i),
        ((∑ i : Fin n, π.est i (X i) (ω i) j) / (n : ℝ) - empMean X j) ^ 2 =
        ((∑ i ∈ (Finset.univ : Finset (Fin n)), err i (ω i) j) / (n : ℝ)) ^ 2 := fun ω => by
      simp only [empMean, err, ← sub_div, Finset.sum_sub_distrib]
    simp_rw [Pi.sub_apply, hrew]
    exact hexp_subset Finset.univ (n : ℝ) j
  constructor
  · -- MSE identity
    have hinner : ∀ (S : Finset (Fin n)),
        ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) *
          vecEnergy ((fun j => (∑ i ∈ S, π.est i (X i) (ω i) j) / ((n : ℝ) * p)) - empMean X) =
        vecEnergy ((fun j => (∑ i ∈ S, X i j) / ((n : ℝ) * p)) - empMean X) +
          (∑ i ∈ S, ∑ j : Fin d, v_i i j) / ((n : ℝ) * p) ^ 2 := by
      intro S
      unfold vecEnergy
      have hdecomp : ∀ (ω : ∀ i : Fin n, π.Ω i) (j : Fin d),
          ((∑ i ∈ S, π.est i (X i) (ω i) j) / ((n : ℝ) * p) - empMean X j) ^ 2 =
          ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2 +
          2 * ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) *
            ((∑ i ∈ S, err i (ω i) j) / ((n : ℝ) * p)) +
          ((∑ i ∈ S, err i (ω i) j) / ((n : ℝ) * p)) ^ 2 := fun ω j => by
        have hsum : ∑ i ∈ S, π.est i (X i) (ω i) j =
            (∑ i ∈ S, X i j) + ∑ i ∈ S, err i (ω i) j := by
          simp [err, Finset.sum_sub_distrib]
        rw [hsum, add_div]; ring
      simp_rw [Pi.sub_apply, hdecomp, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) *
          ∑ j : Fin d, ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2 =
          ∑ j : Fin d, ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2 := by
        rw [← Finset.sum_mul, hprob_total, one_mul]
      have h2 : ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) *
          ∑ j : Fin d, 2 * ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) *
            ((∑ i ∈ S, err i (ω i) j) / ((n : ℝ) * p)) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hlin : ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) *
            (2 * ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) *
              ((∑ i ∈ S, err i (ω i) j) / ((n : ℝ) * p))) =
            2 * ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) / ((n : ℝ) * p) *
              ∑ i ∈ S, ∑ ω : (∀ r : Fin n, π.Ω r), (∏ r, π.prob r (ω r)) * err i (ω i) j := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        rw [hlin]
        have hzero : ∑ i ∈ S, ∑ ω : (∀ r : Fin n, π.Ω r), (∏ r, π.prob r (ω r)) * err i (ω i) j = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hmarg i (fun w => err i w j), herr_zero i j]
        rw [hzero, mul_zero]
      have h3 : ∑ ω : (∀ i : Fin n, π.Ω i), (∏ i, π.prob i (ω i)) *
          ∑ j : Fin d, ((∑ i ∈ S, err i (ω i) j) / ((n : ℝ) * p)) ^ 2 =
          (∑ i ∈ S, ∑ j : Fin d, v_i i j) / ((n : ℝ) * p) ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => v_i i j), Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => hexp_subset S ((n : ℝ) * p) j
      rw [h1, h2, h3, add_zero]
    unfold sampledMSE
    simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    -- First sum over S: sampling variance = (1 - p)/(n^2 p) * sum_i ||X_i||^2
    have hS1 : ∑ S : Finset (Fin n), sampleMass p S *
        vecEnergy ((fun j => (∑ i ∈ S, X i j) / ((n : ℝ) * p)) - empMean X) =
        ((1 - p) / ((n : ℝ) ^ 2 * p)) * ∑ i : Fin n, vecEnergy (X i) := by
      unfold vecEnergy
      simp_rw [Pi.sub_apply, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun S j => sampleMass p S * ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2)]
      rw [Finset.sum_comm (f := fun i j => ((1 - p) / ((n : ℝ) ^ 2 * p)) * (X i j) ^ 2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      have hrew : ∀ S : Finset (Fin n),
          ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2 =
          (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, (((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j)) ^ 2 := by
        intro S
        have h1 : (∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j =
            (1 / (n : ℝ)) * ∑ i : Fin n, ((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j := by
          simp only [sub_mul, one_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
            ← Finset.sum_div, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
          unfold empMean
          field_simp [hn0, hp0.ne']
        rw [h1, mul_pow, one_div, inv_pow, one_div]
      simp_rw [hrew, ← mul_assoc, mul_comm (sampleMass p _), mul_assoc, ← Finset.mul_sum]
      have hvar_j : ∑ S : Finset (Fin n), sampleMass p S *
          (∑ i : Fin n, (((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j)) ^ 2 =
          ((1 - p) / p) * ∑ i : Fin n, (X i j) ^ 2 := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single i]
        · have hterm : ∀ S : Finset (Fin n),
              sampleMass p S * ((((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j) *
                (((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j)) =
              (X i j * X i j) * (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) * ((1 / p ^ 2) - 2 / p) +
                sampleMass p S) := fun S => by
            by_cases hi : i ∈ S
            · simp [hi]; field_simp [hp0.ne']; ring
            · simp [hi]; ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [sampleMass_prob_mem p i, sampleMass_sum_eq_one n p]
          field_simp [hp0.ne']; ring
        · intro k _ hki
          have hterm : ∀ S : Finset (Fin n),
              sampleMass p S * ((((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j) *
                (((if k ∈ S then (1 : ℝ) else 0) / p - 1) * X k j)) =
              (X i j * X k j) *
                ((1 / p ^ 2) * (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) * (if k ∈ S then (1 : ℝ) else 0)) -
                 (1 / p) * (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0)) -
                 (1 / p) * (sampleMass p S * (if k ∈ S then (1 : ℝ) else 0)) +
                 sampleMass p S) := fun S => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [sampleMass_prob_both p i k (Ne.symm hki), sampleMass_prob_mem p i,
            sampleMass_prob_mem p k, sampleMass_sum_eq_one n p]
          field_simp [hp0.ne']; ring
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hvar_j]; field_simp [hn0, hp0.ne']
    -- Second sum over S: quantization variance = (1/p) * avgProtoMSE
    have hS2 : ∑ S : Finset (Fin n), sampleMass p S *
        ((∑ i ∈ S, ∑ j : Fin d, v_i i j) / ((n : ℝ) * p) ^ 2) =
        (1 / p) * avgProtoMSE π X := by
      have hrew : ∑ S : Finset (Fin n), sampleMass p S *
          ((∑ i ∈ S, ∑ j : Fin d, v_i i j) / ((n : ℝ) * p) ^ 2) =
          (1 / ((n : ℝ) * p) ^ 2) * ∑ i : Fin n,
            (∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0)) *
              (∑ j : Fin d, v_i i j) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, one_div, inv_mul_eq_div]
        congr 1
        have h1 : ∀ S : Finset (Fin n),
            sampleMass p S * ∑ i ∈ S, ∑ j : Fin d, v_i i j =
            ∑ i : Fin n, (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0)) * (∑ j : Fin d, v_i i j) := fun S => by
          rw [Finset.mul_sum]
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      rw [hrew]
      simp_rw [sampleMass_prob_mem p, ← Finset.mul_sum]
      rw [havg_eq]
      field_simp [hn0, hp0.ne']
    rw [hS1, hS2, add_comm]
  · -- Communication identity
    unfold sampledComm avgProtoComm
    have h1 : ∀ S : Finset (Fin n),
        sampleMass p S * ∑ i ∈ S, π.comm i (X i) =
        ∑ i : Fin n, (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0)) * π.comm i (X i) := fun S => by
      rw [Finset.mul_sum]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sampleMass_prob_mem p, ← Finset.mul_sum]


/-! ### Section 2: PrefixFree Communication Bit-Length & Variable-Length Coding (Lemma 1, Lemma 5, Theorem 4) -/

noncomputable def kBinIdx (k : ℕ) (a h x : ℝ) (b : Bool) : ℕ :=
  let r := Classical.epsilon (kContains (k - 1) a h x)
  if b then r + 1 else r

def PrefixFree (S : Set (List Bool)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a <+: b → a = b

def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, m => decide (m % 2 = 1) :: natToBits L (m / 2)

def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private lemma natToBits_length (L m : ℕ) : (natToBits L m).length = L := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih => simp [natToBits, ih]

private lemma bitsToNat_natToBits (L m : ℕ) (hm : m < 2 ^ L) :
    bitsToNat (natToBits L m) = m := by
  induction L generalizing m with
  | zero => simp at hm; simp [natToBits, bitsToNat, hm]
  | succ L ih =>
    simp only [natToBits, bitsToNat]
    have hdiv : m / 2 < 2 ^ L := by
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      omega
    rw [ih (m / 2) hdiv]
    by_cases hmod : m % 2 = 1 <;> simp [hmod] <;> omega

private lemma drop_eq_of_len {α : Type*} {L : ℕ} (a b : List α) (h : a.length = L) :
    (a ++ b).drop L = b := by rw [← h, List.drop_left]

private lemma take_eq_of_len {α : Type*} {L : ℕ} (a b : List α) (h : a.length = L) :
    (a ++ b).take L = a := by rw [← h, List.take_left]

private lemma log_jensen {I : Type*} [Fintype I] (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hf : ∀ i, 0 < f i) :
    ∑ i, w i * Real.log (f i) ≤ Real.log (∑ i, w i * f i) := by
  have hμ_pos : 0 < ∑ i, w i * f i := by
    have hne : (Finset.univ : Finset I).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hsum
    obtain ⟨i0, _, hi0⟩ : ∃ i ∈ (Finset.univ : Finset I), 0 < w i := by
      by_contra h
      push Not at h
      have hz : ∑ i : I, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i (Finset.mem_univ _)) (hw i)
      linarith
    calc 0 < w i0 * f i0 := mul_pos hi0 (hf i0)
      _ ≤ ∑ i : I, w i * f i :=
        Finset.single_le_sum (f := fun i => w i * f i) (fun i _ => mul_nonneg (hw i) (hf i).le) (Finset.mem_univ i0)
  set μ := ∑ i, w i * f i
  have hdiff : ∑ i, w i * Real.log (f i) - Real.log μ ≤ 0 := by
    have h1 : Real.log μ = ∑ i, w i * Real.log μ := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    calc ∑ i, (w i * Real.log (f i) - w i * Real.log μ)
        = ∑ i, w i * Real.log (f i / μ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, ← Real.log_div (hf i).ne' hμ_pos.ne']
      _ ≤ ∑ i, w i * (f i / μ - 1) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hf i) hμ_pos)) (hw i)
      _ = (∑ i, w i * f i) / μ - ∑ i, w i := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
      _ = 0 := by rw [div_self hμ_pos.ne', hsum, sub_self]
  linarith

private lemma prefixFree_of_const_length {S : Set (List Bool)} {L : ℕ}
    (hL : ∀ s ∈ S, s.length = L) : PrefixFree S := by
  intro a ha b hb hab
  obtain ⟨t, ht⟩ := hab
  have hlen : a.length + t.length = b.length := by rw [← List.length_append, ht]
  rw [hL a ha, hL b hb] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [ht0, List.append_nil] at ht
  exact ht

/-- Encode a tuple of d integers each < 2^w into exactly d * w bits. -/
def vecNatToBits {d : ℕ} (w : ℕ) (v : Fin d → ℕ) : List Bool :=
  (List.finRange d).flatMap (fun j => natToBits w (v j))

def bitsToVecNat (d w : ℕ) (bs : List Bool) : Fin d → ℕ :=
  fun j => bitsToNat ((bs.drop (j.val * w)).take w)

private lemma vecNatToBits_length {d : ℕ} (w : ℕ) (v : Fin d → ℕ) :
    (vecNatToBits w v).length = d * w := by
  unfold vecNatToBits
  rw [List.length_flatMap]
  have hconst : (List.finRange d).map (fun j => (natToBits w (v j)).length) =
      List.replicate d w := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [natToBits_length]
  rw [hconst, List.sum_replicate, smul_eq_mul]

private lemma drop_take_flatMap_fixed {α : Type*} {d w : ℕ} (f : Fin d → List α)
    (hf : ∀ j, (f j).length = w) (j : Fin d) :
    (((List.finRange d).flatMap f).drop (j.val * w)).take w = f j := by
  have hsplit : List.finRange d = (List.finRange d).take j.val ++ j :: (List.finRange d).drop (j.val + 1) := by
    have hlt : j.val < (List.finRange d).length := by simp
    conv_lhs => rw [← List.take_append_drop j.val (List.finRange d)]
    congr 1
    rw [List.drop_eq_getElem_cons hlt]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hpre_len : (((List.finRange d).take j.val).flatMap f).length = j.val * w := by
    rw [List.length_flatMap]
    have hrep : (((List.finRange d).take j.val).map fun x => (f x).length) = List.replicate j.val w := by
      apply List.ext_getElem
      · simp
      · intro i hi _; simp [hf]
    rw [hrep, List.sum_replicate, smul_eq_mul]
  rw [← hpre_len, List.drop_left, List.take_left' (hf j)]

private lemma bitsToVecNat_vecNatToBits {d : ℕ} (w : ℕ) (v : Fin d → ℕ)
    (hv : ∀ j, v j < 2 ^ w) :
    bitsToVecNat d w (vecNatToBits w v) = v := by
  funext j
  unfold bitsToVecNat vecNatToBits
  rw [drop_take_flatMap_fixed (fun j => natToBits w (v j)) (fun j => natToBits_length w (v j)) j]
  exact bitsToNat_natToBits w (v j) (hv j)

/-- Fixed-precision r-bit uniform scalar quantizer on [-N, N] with error <= N / 2^r. -/
noncomputable def scalarIdx (N : ℝ) (r : ℕ) (x : ℝ) : ℕ :=
  if N ≤ 0 then 0 else min (2 ^ r - 1) (Nat.floor (((x + N) / (2 * N)) * (2 ^ r : ℝ)))

noncomputable def scalarDec (N : ℝ) (r idx : ℕ) : ℝ :=
  if N ≤ 0 then 0 else -N + ((idx : ℝ) + 1 / 2) * (2 * N / (2 ^ r : ℝ))

private lemma scalarIdx_lt (N : ℝ) (r : ℕ) (x : ℝ) : scalarIdx N r x < 2 ^ r := by
  unfold scalarIdx
  have hpos : 0 < 2 ^ r := pow_pos (by norm_num) r
  split_ifs
  · exact hpos
  · exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)

private lemma scalarDec_err (N : ℝ) (hN : 0 ≤ N) (r : ℕ) (x : ℝ) (hx : |x| ≤ N) :
    |scalarDec N r (scalarIdx N r x) - x| ≤ N / (2 ^ r : ℝ) := by
  unfold scalarDec scalarIdx
  by_cases hN0 : N ≤ 0
  · have hNeq : N = 0 := le_antisymm hN0 hN
    subst hNeq
    have hx0 : x = 0 := abs_nonpos_iff.mp hx
    simp [hx0]
  · simp only [hN0, ↓reduceIte]
    have hNpos : 0 < N := lt_of_not_ge hN0
    have h2r : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hxlo : -N ≤ x := (abs_le.mp hx).1
    have hxhi : x ≤ N := (abs_le.mp hx).2
    set u : ℝ := ((x + N) / (2 * N)) * (2 ^ r : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg (div_nonneg (by linarith) (by linarith)) h2r.le
    have hu_hi : u ≤ (2 ^ r : ℝ) := by
      have : (x + N) / (2 * N) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc u = ((x + N) / (2 * N)) * (2 ^ r : ℝ) := rfl
        _ ≤ 1 * (2 ^ r : ℝ) := mul_le_mul_of_nonneg_right this h2r.le
        _ = (2 ^ r : ℝ) := one_mul _
    set idx : ℕ := min (2 ^ r - 1) (Nat.floor u)
    have hidx_diff : |((idx : ℝ) + 1 / 2) - u| ≤ 1 / 2 := by
      by_cases hlt : Nat.floor u ≤ 2 ^ r - 1
      · have hidx : idx = Nat.floor u := min_eq_right hlt
        rw [hidx]
        have hfl1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
        have hfl2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
        rw [abs_le]; constructor <;> linarith
      · have hge : 2 ^ r ≤ Nat.floor u := by omega
        have hfl1 : ((2 ^ r : ℕ) : ℝ) ≤ (Nat.floor u : ℝ) := by exact_mod_cast hge
        have hfl2 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
        have hu_eq : u = (2 ^ r : ℝ) := le_antisymm hu_hi (by push_cast at hfl1; linarith)
        have hidx : idx = 2 ^ r - 1 := min_eq_left (by omega)
        rw [hidx, hu_eq, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [abs_le]; constructor <;> linarith
    have hrew : -N + ((idx : ℝ) + 1 / 2) * (2 * N / (2 ^ r : ℝ)) - x =
        (((idx : ℝ) + 1 / 2) - u) * (2 * N / (2 ^ r : ℝ)) := by
      dsimp [u]
      field_simp [hNpos.ne', h2r.ne']
      ring
    rw [hrew, abs_mul, abs_of_pos (div_pos (by linarith) h2r)]
    calc |((idx : ℝ) + 1 / 2) - u| * (2 * N / (2 ^ r : ℝ))
        ≤ (1 / 2) * (2 * N / (2 ^ r : ℝ)) :=
          mul_le_mul_of_nonneg_right hidx_diff (div_nonneg (by linarith) h2r.le)
      _ = N / (2 ^ r : ℝ) := by ring

private lemma clog_le_logb_add_one (M : ℕ) (hM : 1 ≤ M) :
    (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
  by_cases hM1 : M = 1
  · subst hM1; simp [Nat.clog]
  · have hpos : 0 < Nat.clog 2 M := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)
    have hlt_r : (2 : ℝ) ^ ((Nat.clog 2 M - 1 : ℕ) : ℝ) < (M : ℝ) := by
      have : ((2 ^ (Nat.clog 2 M - 1) : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hlt
      simpa using this
    have hlog : ((Nat.clog 2 M - 1 : ℕ) : ℝ) ≤ Real.logb 2 (M : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hM)]
      exact hlt_r.le
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 M), Nat.cast_one] at hlog
    linarith

private lemma abs_coord_le_of_energy {d : ℕ} {x : Fin d → ℝ} {N : ℝ}
    (hN : 0 ≤ N) (he : vecEnergy x ≤ N ^ 2) (j : Fin d) : |x j| ≤ N := by
  have hsq : (x j) ^ 2 ≤ N ^ 2 :=
    (Finset.single_le_sum (f := fun r => (x r) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans he
  have habs : |x j| ^ 2 ≤ N ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (x j)]

-- Lemma 1 (lem:sb_com, L271-L295): Communication bit-length of stochastic binary quantization pi_sb.
-- [REPAIR] IMPLICIT_GUARD: Makes explicit the O~(1) = O(log(dn)) convention (Footnote 2, L136) and the N/(nd)^3 scalar precision of X_i^min, X_i^max (proof L281-L290) for positive n, d and norm bound N >= 0.
def claim_2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (n d : ℕ), 0 < n → ∀ (hd : 0 < d) (N : ℝ), 0 ≤ N →
    ∃ (enc : (Fin d → ℝ) → (Fin d → Bool) → List Bool)
      (dec : List Bool → Fin d → ℝ),
      PrefixFree (Set.range (fun p : (Fin d → ℝ) × (Fin d → Bool) => enc p.1 p.2)) ∧
      (∀ (X : Fin n → Fin d → ℝ) (i : Fin n) (b : Fin d → Bool),
        vecEnergy (X i) ≤ N ^ 2 →
        ∀ j : Fin d, |dec (enc (X i) b) j - (sbCells hd X (i, j)).out (b j)| ≤ N / ((n * d : ℝ) ^ 3)) ∧
      (∀ (X : Fin n → Fin d → ℝ) (b : Fin n → Fin d → Bool),
        (∑ i : Fin n, ((enc (X i) (b i)).length : ℝ)) ≤
          (n : ℝ) * ((d : ℝ) + C * (Real.logb 2 ((d * n : ℝ)) + 1)))

theorem prove_claim_2 : claim_2 := by
  refine ⟨6, by norm_num, fun n d hn hd N hN => ?_⟩
  let r : ℕ := Nat.clog 2 ((n * d) ^ 3) + 1
  let enc : (Fin d → ℝ) → (Fin d → Bool) → List Bool := fun x b =>
    natToBits r (scalarIdx N r (vecMin hd x)) ++
    natToBits r (scalarIdx N r (vecMax hd x)) ++
    (List.finRange d).map b
  let dec : List Bool → Fin d → ℝ := fun bs j =>
    let lo := scalarDec N r (bitsToNat (bs.take r))
    let hi := scalarDec N r (bitsToNat ((bs.drop r).take r))
    let bit := (bs.drop (2 * r)).getD j.val false
    if bit then hi else lo
  have hlen : ∀ x b, (enc x b).length = d + 2 * r := fun x b => by
    simp [enc, natToBits_length]; omega
  refine ⟨enc, dec, ?_, ?_, ?_⟩
  · exact prefixFree_of_const_length (L := d + 2 * r) (by rintro _ ⟨⟨x, b⟩, rfl⟩; exact hlen x b)
  · intro X i b he j
    have hmin_abs : |vecMin hd (X i)| ≤ N := by
      obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (X i)
      have : vecMin hd (X i) = X i j0 := hj0
      rw [this]; exact abs_coord_le_of_energy hN he j0
    have hmax_abs : |vecMax hd (X i)| ≤ N := by
      obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (X i)
      have : vecMax hd (X i) = X i j0 := hj0
      rw [this]; exact abs_coord_le_of_energy hN he j0
    have htake1 : (enc (X i) b).take r = natToBits r (scalarIdx N r (vecMin hd (X i))) := by
      dsimp [enc]
      rw [List.append_assoc]
      exact take_eq_of_len _ _ (natToBits_length r _)
    have htake2 : ((enc (X i) b).drop r).take r = natToBits r (scalarIdx N r (vecMax hd (X i))) := by
      dsimp [enc]
      rw [List.append_assoc, drop_eq_of_len _ _ (natToBits_length r _)]
      exact take_eq_of_len _ _ (natToBits_length r _)
    have hdrop2 : (enc (X i) b).drop (2 * r) = (List.finRange d).map b := by
      dsimp [enc]
      exact drop_eq_of_len _ _ (by simp [natToBits_length]; omega)
    have hbit : ((enc (X i) b).drop (2 * r)).getD j.val false = b j := by
      rw [hdrop2]
      simp [List.getD]
    have hdec : dec (enc (X i) b) j =
        if b j then scalarDec N r (scalarIdx N r (vecMax hd (X i)))
        else scalarDec N r (scalarIdx N r (vecMin hd (X i))) := by
      dsimp [dec]
      rw [htake1, htake2, hbit,
        bitsToNat_natToBits r _ (scalarIdx_lt N r _),
        bitsToNat_natToBits r _ (scalarIdx_lt N r _)]
    have h2r_ge : ((n * d : ℝ) ^ 3) ≤ (2 ^ r : ℝ) := by
      have h1 : (n * d) ^ 3 ≤ 2 ^ (Nat.clog 2 ((n * d) ^ 3)) := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 ^ (Nat.clog 2 ((n * d) ^ 3)) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : ((n * d) ^ 3 : ℕ) ≤ 2 ^ r := h1.trans h2
      have h3r : (((n * d) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast h3
      simpa using h3r
    have hnd_pos : (0 : ℝ) < ((n * d : ℝ) ^ 3) := by positivity
    rw [hdec]
    simp only [sbCells, QCell.out]
    split_ifs
    · exact (scalarDec_err N hN r _ hmax_abs).trans (div_le_div_of_nonneg_left hN hnd_pos h2r_ge)
    · exact (scalarDec_err N hN r _ hmin_abs).trans (div_le_div_of_nonneg_left hN hnd_pos h2r_ge)
  · intro X b
    simp_rw [hlen]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have hr : (r : ℝ) ≤ 3 * Real.logb 2 ((d * n : ℝ)) + 2 := by
      have hM : 1 ≤ (n * d) ^ 3 := Nat.one_le_pow 3 (n * d) (Nat.mul_pos hn hd)
      have hc := clog_le_logb_add_one ((n * d) ^ 3) hM
      have hlog : Real.logb 2 (((n * d) ^ 3 : ℕ) : ℝ) = 3 * Real.logb 2 ((d * n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_mul, mul_comm (n : ℝ) (d : ℝ), Real.logb_pow]
        norm_num
      rw [hlog] at hc
      dsimp [r]; push_cast; linarith
    linarith

-- Lemma 5 (lem:comrsb, L403-L407): Communication bit-length of stochastic k-level quantization pi_sk.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 0 < d, 2 <= k, uses base-2 ceiling Nat.clog 2 k (matching the displayed bound at L406), and makes explicit O~(1) = O(log_2(dn) + 1) (Footnote 2, L136) and 3N/(nd)^3 decoded coordinate precision from N/(nd)^3 endpoint and 2N/(nd)^3 scale precision for s_i in [X_i^max - X_i^min, 2N] (matching Lemma 1 proof L281-L290).
def claim_6 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (n d k : ℕ), 0 < n → ∀ (hd : 0 < d), 2 ≤ k → ∀ (N : ℝ), 0 ≤ N →
    ∃ (enc : (Fin d → ℝ) → ℝ → (Fin d → Bool) → List Bool)
      (dec : List Bool → Fin d → ℝ),
      PrefixFree (Set.range (fun p : (Fin d → ℝ) × ℝ × (Fin d → Bool) => enc p.1 p.2.1 p.2.2)) ∧
      (∀ (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ) (i : Fin n) (b : Fin d → Bool),
        vecEnergy (X i) ≤ N ^ 2 →
        vecMax hd (X i) - vecMin hd (X i) ≤ s i → s i ≤ 2 * N →
        ∀ j : Fin d,
          |dec (enc (X i) (s i) b) j - (skCells hd k X s (i, j)).out (b j)| ≤
            3 * N / ((n * d : ℝ) ^ 3)) ∧
      (∀ (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ) (b : Fin n → Fin d → Bool),
        (∑ i : Fin n, ((enc (X i) (s i) (b i)).length : ℝ)) ≤
          (n : ℝ) * ((d : ℝ) * (Nat.clog 2 k : ℝ) + C * (Real.logb 2 ((d * n : ℝ)) + 1)))

theorem prove_claim_6 : claim_6 := by
  refine ⟨6, by norm_num, fun n d k hn hd hk N hN => ?_⟩
  let r : ℕ := Nat.clog 2 ((n * d) ^ 3) + 1
  let w : ℕ := Nat.clog 2 k
  let enc : (Fin d → ℝ) → ℝ → (Fin d → Bool) → List Bool := fun x si b =>
    natToBits r (scalarIdx N r (vecMin hd x)) ++
    natToBits r (scalarIdx (2 * N) r si) ++
    vecNatToBits w (fun j => min (k - 1) (kBinIdx k (vecMin hd x) (si / ((k : ℝ) - 1)) (x j) (b j)))
  let dec : List Bool → Fin d → ℝ := fun bs j =>
    let lo := scalarDec N r (bitsToNat (bs.take r))
    let si := scalarDec (2 * N) r (bitsToNat ((bs.drop r).take r))
    let idx := bitsToVecNat d w (bs.drop (2 * r)) j
    kLevel lo (si / ((k : ℝ) - 1)) idx
  have hlen : ∀ x si b, (enc x si b).length = d * w + 2 * r := fun x si b => by
    simp [enc, natToBits_length, vecNatToBits_length]; omega
  refine ⟨enc, dec, ?_, ?_, ?_⟩
  · exact prefixFree_of_const_length (L := d * w + 2 * r)
      (by rintro _ ⟨⟨x, si, b⟩, rfl⟩; exact hlen x si b)
  · intro X s i b he hslo hshi j
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      linarith
    have hmin_abs : |vecMin hd (X i)| ≤ N := by
      obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (X i)
      have : vecMin hd (X i) = X i j0 := hj0
      rw [this]; exact abs_coord_le_of_energy hN he j0
    have hs_nn : 0 ≤ s i := by
      have hle : vecMin hd (X i) ≤ vecMax hd (X i) :=
        (Finset.inf'_le (X i) (Finset.mem_univ j)).trans (Finset.le_sup' (X i) (Finset.mem_univ j))
      linarith
    have hs_abs : |s i| ≤ 2 * N := by rw [abs_of_nonneg hs_nn]; exact hshi
    have hcov : ∃ q, kContains (k - 1) (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) q := by
      apply kCovered (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j)
        (Finset.inf'_le (X i) (Finset.mem_univ j)) (k - 1) (by omega)
      unfold kLevel
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ hk1_pos.ne']
      have hxj : X i j ≤ vecMax hd (X i) := Finset.le_sup' (X i) (Finset.mem_univ j)
      linarith
    have hq_lt : Classical.epsilon (kContains (k - 1) (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j)) < k - 1 :=
      (Classical.epsilon_spec hcov).1
    have hbin_le : kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j) ≤ k - 1 := by
      dsimp only [kBinIdx]; split_ifs <;> omega
    have hlt_pow : ∀ j', min (k - 1) (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j') (b j')) < 2 ^ w := by
      intro j'
      have h1 : k ≤ 2 ^ w := Nat.le_pow_clog (by norm_num) k
      have h2 := Nat.min_le_left (k - 1) (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j') (b j'))
      omega
    have htake1 : (enc (X i) (s i) b).take r = natToBits r (scalarIdx N r (vecMin hd (X i))) := by
      dsimp [enc]; rw [List.append_assoc]; exact take_eq_of_len _ _ (natToBits_length r _)
    have htake2 : ((enc (X i) (s i) b).drop r).take r = natToBits r (scalarIdx (2 * N) r (s i)) := by
      dsimp [enc]
      rw [List.append_assoc, drop_eq_of_len _ _ (natToBits_length r _)]
      exact take_eq_of_len _ _ (natToBits_length r _)
    have hdrop2 : (enc (X i) (s i) b).drop (2 * r) =
        vecNatToBits w (fun j' => min (k - 1) (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j') (b j'))) := by
      dsimp [enc]
      exact drop_eq_of_len _ _ (by simp [natToBits_length]; omega)
    have hdec_j : dec (enc (X i) (s i) b) j =
        kLevel (scalarDec N r (scalarIdx N r (vecMin hd (X i))))
          (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) / ((k : ℝ) - 1))
          (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j)) := by
      dsimp only [dec]
      rw [htake1, htake2, hdrop2,
        bitsToNat_natToBits r _ (scalarIdx_lt N r _),
        bitsToNat_natToBits r _ (scalarIdx_lt (2 * N) r _),
        bitsToVecNat_vecNatToBits w _ hlt_pow]
      dsimp only
      rw [min_eq_right hbin_le]
    have hout_eq : (skCells hd k X s (i, j)).out (b j) =
        kLevel (vecMin hd (X i)) (s i / ((k : ℝ) - 1))
          (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j)) := by
      unfold skCells kGrid QCell.out kBinIdx
      cases b j <;> rfl
    rw [hdec_j, hout_eq]
    unfold kLevel
    set q : ℕ := kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j)
    have hq_ratio : (q : ℝ) / ((k : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hk1_pos]
      have : (q : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hbin_le
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    have h2r_ge : ((n * d : ℝ) ^ 3) ≤ (2 ^ r : ℝ) := by
      have h1 : (n * d) ^ 3 ≤ 2 ^ (Nat.clog 2 ((n * d) ^ 3)) := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 ^ (Nat.clog 2 ((n * d) ^ 3)) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3r : (((n * d) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast (h1.trans h2)
      simpa using h3r
    have hnd_pos : (0 : ℝ) < ((n * d : ℝ) ^ 3) := by positivity
    have he1 : |scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)| ≤
        N / ((n * d : ℝ) ^ 3) :=
      (scalarDec_err N hN r _ hmin_abs).trans (div_le_div_of_nonneg_left hN hnd_pos h2r_ge)
    have he2 : |scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i| ≤
        2 * N / ((n * d : ℝ) ^ 3) :=
      (scalarDec_err (2 * N) (by linarith) r _ hs_abs).trans
        (div_le_div_of_nonneg_left (by linarith) hnd_pos h2r_ge)
    have hrew :
        (scalarDec N r (scalarIdx N r (vecMin hd (X i))) + (q : ℝ) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) / ((k : ℝ) - 1))) -
          (vecMin hd (X i) + (q : ℝ) * (s i / ((k : ℝ) - 1))) =
        (scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)) +
          ((q : ℝ) / ((k : ℝ) - 1)) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i) := by
      ring
    rw [hrew]
    calc |(scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)) +
            ((q : ℝ) / ((k : ℝ) - 1)) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i)|
        ≤ |scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)| +
            |((q : ℝ) / ((k : ℝ) - 1)) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i)| :=
          abs_add_le _ _
      _ = |scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)| +
            ((q : ℝ) / ((k : ℝ) - 1)) * |scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg q) hk1_pos.le)]
      _ ≤ N / ((n * d : ℝ) ^ 3) + 1 * (2 * N / ((n * d : ℝ) ^ 3)) := by
          have hmul : ((q : ℝ) / ((k : ℝ) - 1)) * |scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i| ≤
              1 * (2 * N / ((n * d : ℝ) ^ 3)) :=
            mul_le_mul hq_ratio he2 (abs_nonneg _) (by norm_num)
          linarith
      _ = 3 * N / ((n * d : ℝ) ^ 3) := by ring
  · intro X s b
    simp_rw [hlen]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have hr : (r : ℝ) ≤ 3 * Real.logb 2 ((d * n : ℝ)) + 2 := by
      have hM : 1 ≤ (n * d) ^ 3 := Nat.one_le_pow 3 (n * d) (Nat.mul_pos hn hd)
      have hc := clog_le_logb_add_one ((n * d) ^ 3) hM
      have hlog : Real.logb 2 (((n * d) ^ 3 : ℕ) : ℝ) = 3 * Real.logb 2 ((d * n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_mul, mul_comm (n : ℝ) (d : ℝ), Real.logb_pow]; norm_num
      rw [hlog] at hc
      dsimp [r]; push_cast; linarith
    linarith

/-! #### 2.2 Variable-Length Coding (Theorem 4, thm:arith, L556-L629) -/

/-- Histogram of a bin assignment y : Fin d -> Fin k. -/
def histOf {d k : ℕ} (y : Fin d → Fin k) : Fin k → Fin (d + 1) :=
  fun r => ⟨(Finset.univ.filter (fun j : Fin d => y j = r)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private lemma histOf_sum {d k : ℕ} (y : Fin d → Fin k) :
    ∑ r : Fin k, (histOf y r).val = d := by
  have h := Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ) (t := Finset.univ)
    (fun j _ => Finset.mem_univ (y j))
  simpa [histOf] using h.symm

/-- Type class of all sequences in (Fin d -> Fin k) with histogram h. -/
def typeClass {d k : ℕ} (h : Fin k → Fin (d + 1)) : Finset (Fin d → Fin k) :=
  Finset.univ.filter (fun y => histOf y = h)

/-- Weak compositions of d into k non-negative parts. -/
abbrev WeakComp (k d : ℕ) := { h : Fin k → Fin (d + 1) // ∑ r : Fin k, (h r).val = d }

private lemma sum_choose_hockey (k d : ℕ) :
    ∑ a ∈ Finset.range (d + 1), Nat.choose (a + k) k = Nat.choose (d + k + 1) (k + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : d + 1 + k + 1 = (d + k + 1) + 1 := by omega
    have h2 : d + 1 + k = d + k + 1 := by omega
    rw [h1, h2, add_comm, ← Nat.choose_succ_succ]

private lemma card_weakComp (k d : ℕ) (hk : 1 ≤ k) :
    Fintype.card (WeakComp k d) = Nat.choose (d + k - 1) (k - 1) := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      have huniq : Unique (WeakComp 1 d) :=
        { default := ⟨fun _ => ⟨d, Nat.lt_succ_self d⟩, by simp⟩
          uniq := fun ⟨h, hh⟩ => Subtype.ext <| funext fun i => by
            fin_cases i; apply Fin.ext; simpa using hh }
      exact Fintype.card_unique
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos _
      -- Bijection WeakComp (k+2) d ≃ Σ a : Fin (d+1), WeakComp (k+1) (d - a.val)
      let e : WeakComp (k + 2) d ≃ Σ a : Fin (d + 1), WeakComp (k + 1) (d - a.val) :=
        { toFun := fun ⟨h, hh⟩ =>
            ⟨h 0, ⟨fun i => ⟨(h i.succ).val, by
                have hsum := hh
                rw [Fin.sum_univ_succ] at hsum
                have hle : (h i.succ).val ≤ ∑ r : Fin (k + 1), (h r.succ).val :=
                  Finset.single_le_sum (f := fun r : Fin (k + 1) => (h r.succ).val)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                omega⟩,
              by
                have hsum := hh
                rw [Fin.sum_univ_succ] at hsum
                dsimp only; omega⟩⟩
          invFun := fun ⟨a, ⟨g, hg⟩⟩ =>
            ⟨Fin.cons a (fun i => ⟨(g i).val, by have := (g i).isLt; omega⟩), by
              rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
              have ha := a.isLt; omega⟩
          left_inv := fun ⟨h, hh⟩ => Subtype.ext <| funext fun i =>
            Fin.cases (by simp) (fun r => by simp) i
          right_inv := fun ⟨a, ⟨g, hg⟩⟩ => by
            apply Sigma.ext (by simp)
            refine heq_of_eq (Subtype.ext <| funext fun r => by apply Fin.ext; simp) }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      simp_rw [ih _ hk1]
      have hsum : ∑ a : Fin (d + 1), Nat.choose (d - a.val + (k + 1) - 1) ((k + 1) - 1) =
          ∑ a ∈ Finset.range (d + 1), Nat.choose (a + k) k := by
        rw [Fin.sum_univ_eq_sum_range (fun a => Nat.choose (d - a + (k + 1) - 1) ((k + 1) - 1))]
        rw [← Finset.sum_range_reflect (fun a => Nat.choose (a + k) k) (d + 1)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ≤ d := by simp [Finset.mem_range] at ha; omega
        have h1 : d - a + (k + 1) - 1 = d + 1 - 1 - a + k := by omega
        have h2 : k + 1 - 1 = k := by omega
        rw [h1, h2]
      rw [hsum, sum_choose_hockey k d]
      have h1 : d + (k + 2) - 1 = d + k + 1 := by omega
      have h2 : k + 2 - 1 = k + 1 := by omega
      rw [h1, h2]

/-- Binomial upper bound: 2 * C(d + k - 1, k - 1) <= ((d + k) * e / k)^k for all d >= 1, k >= 1. -/
private lemma two_mul_choose_le_pow (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    2 * (Nat.choose (d + k - 1) (k - 1) : ℝ) ≤ (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdk_pos : (0 : ℝ) < ((d + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (k : ℝ) / ((d + k : ℕ) : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hdk_pos
  have hx_le1 : x ≤ 1 := (div_le_one hdk_pos).mpr (by exact_mod_cast (show k ≤ d + k by omega))
  -- Binomial expansion of (1 + x)^(d + k) contains terms j = k - 1 and j = k
  have hbinom : (Nat.choose (d + k) (k - 1) : ℝ) * x ^ (k - 1) +
      (Nat.choose (d + k) k : ℝ) * x ^ k ≤ (1 + x) ^ (d + k) := by
    rw [show (1 + x) ^ (d + k) = (x + 1) ^ (d + k) by ring, add_pow]
    have hpair : ({k - 1, k} : Finset ℕ) ⊆ Finset.range (d + k + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_range]
      rcases hj with rfl | rfl <;> omega
    have hne : k - 1 ≠ k := by omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun j => x ^ j * 1 ^ (d + k - j) * (Nat.choose (d + k) j : ℝ))
      (fun _ _ _ => by positivity)
    rw [Finset.sum_pair hne] at hle
    have hle' : (Nat.choose (d + k) (k - 1) : ℝ) * x ^ (k - 1) +
        (Nat.choose (d + k) k : ℝ) * x ^ k ≤
        ∑ j ∈ Finset.range (d + k + 1), x ^ j * 1 ^ (d + k - j) * (Nat.choose (d + k) j : ℝ) := by
      simpa [mul_comm, one_pow, mul_one] using hle
    exact hle'
  have hexp : (1 + x) ^ (d + k) ≤ Real.exp (k : ℝ) := by
    calc (1 + x) ^ (d + k)
        ≤ (Real.exp x) ^ (d + k) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) (d + k)
      _ = Real.exp (((d + k : ℕ) : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (k : ℝ) := by
          congr 1; dsimp [x]; exact mul_div_cancel₀ _ hdk_pos.ne'
  -- Relation between C(d+k-1, k-1), C(d+k, k-1), and C(d+k, k):
  -- C(d+k-1, k-1) <= C(d+k, k-1) and k * C(d+k, k) = (d+k) * C(d+k-1, k-1)
  have hc1 : (Nat.choose (d + k - 1) (k - 1) : ℝ) ≤ (Nat.choose (d + k) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (k - 1) (by omega : d + k - 1 ≤ d + k)
  have hc2 : (Nat.choose (d + k) k : ℝ) * x = (Nat.choose (d + k - 1) (k - 1) : ℝ) := by
    have hnat : (d + k) * Nat.choose (d + k - 1) (k - 1) = k * Nat.choose (d + k) k := by
      have hrec := Nat.add_one_mul_choose_eq (d + k - 1) (k - 1)
      rw [show d + k - 1 + 1 = d + k by omega, show k - 1 + 1 = k by omega] at hrec
      linarith
    have hreal : ((d + k : ℕ) : ℝ) * (Nat.choose (d + k - 1) (k - 1) : ℝ) =
        (k : ℝ) * (Nat.choose (d + k) k : ℝ) := by exact_mod_cast hnat
    dsimp [x]
    rw [mul_div_assoc', ← mul_comm (k : ℝ), ← hreal, mul_div_cancel_left₀ _ hdk_pos.ne']
  have h2term : 2 * (Nat.choose (d + k - 1) (k - 1) : ℝ) * x ^ k ≤ Real.exp (k : ℝ) := by
    have hpow_le : x ^ k ≤ x ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hx_pos.le _) hx_le1
    have ht1 : (Nat.choose (d + k - 1) (k - 1) : ℝ) * x ^ k ≤
        (Nat.choose (d + k) (k - 1) : ℝ) * x ^ (k - 1) :=
      mul_le_mul hc1 hpow_le (pow_nonneg hx_pos.le _) (Nat.cast_nonneg _)
    have ht2 : (Nat.choose (d + k - 1) (k - 1) : ℝ) * x ^ k ≤
        (Nat.choose (d + k) k : ℝ) * x ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      have heq : (Nat.choose (d + k) k : ℝ) * x ^ k =
          (Nat.choose (d + k - 1) (k - 1) : ℝ) * x ^ (k - 1) := by
        have hxp : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hxp, ← mul_assoc, mul_comm _ (x ^ (k - 1)), mul_assoc, hc2, mul_comm]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    linarith [hbinom.trans hexp]
  have hdiv : 2 * (Nat.choose (d + k - 1) (k - 1) : ℝ) ≤ Real.exp (k : ℝ) / x ^ k :=
    (le_div_iff₀ (pow_pos hx_pos k)).mpr h2term
  calc 2 * (Nat.choose (d + k - 1) (k - 1) : ℝ)
      ≤ Real.exp (k : ℝ) / x ^ k := hdiv
    _ = (Real.exp 1) ^ k / ((k : ℝ) / ((d + k : ℕ) : ℝ)) ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
    _ = (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
        rw [div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow]
        congr 1; ring

private lemma clog_choose_le (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (Nat.clog 2 (Nat.choose (d + k - 1) (k - 1)) : ℝ) ≤
      (k : ℝ) * Real.logb 2 (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) := by
  have hchoose_pos : 1 ≤ Nat.choose (d + k - 1) (k - 1) :=
    Nat.choose_pos (by omega)
  have h1 := clog_le_logb_add_one (Nat.choose (d + k - 1) (k - 1)) hchoose_pos
  have h2 := two_mul_choose_le_pow d k hd hk
  have hlog : Real.logb 2 (Nat.choose (d + k - 1) (k - 1) : ℝ) + 1 =
      Real.logb 2 (2 * (Nat.choose (d + k - 1) (k - 1) : ℝ)) := by
    rw [Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hchoose_pos)),
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hrhs_pos : 0 < ((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ) := by positivity
  calc (Nat.clog 2 (Nat.choose (d + k - 1) (k - 1)) : ℝ)
      ≤ Real.logb 2 (Nat.choose (d + k - 1) (k - 1) : ℝ) + 1 := h1
    _ = Real.logb 2 (2 * (Nat.choose (d + k - 1) (k - 1) : ℝ)) := hlog
    _ ≤ Real.logb 2 ((((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) ^ k) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
    _ = (k : ℝ) * Real.logb 2 (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) := by
        rw [Real.logb_pow]

/-- Empirical binary entropy (in bits) of a histogram h summing to d. -/
noncomputable def histEntropy {d k : ℕ} (h : Fin k → Fin (d + 1)) : ℝ :=
  ∑ r : Fin k, ((h r).val : ℝ) * Real.logb 2 ((d : ℝ) / ((h r).val : ℝ))

/-- Exact combinatorial bound: |typeClass h| <= 2^{histEntropy h}, hence clog 2 |typeClass h| <= histEntropy h + 1. -/
private lemma card_typeClass_le_two_pow {d k : ℕ} (hd : 0 < d) (h : WeakComp k d)
    (_hne : (typeClass h.1).Nonempty) :
    ((typeClass h.1).card : ℝ) ≤ (2 : ℝ) ^ (histEntropy h.1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let p : Fin k → ℝ := fun r => ((h.1 r).val : ℝ) / (d : ℝ)
  have hp_nn : ∀ r, 0 ≤ p r := fun r => by positivity
  have hp_sum : ∑ r : Fin k, p r = 1 := by
    simp only [p, ← Finset.sum_div]
    have hsum : (∑ r : Fin k, ((h.1 r).val : ℝ)) = (d : ℝ) := by exact_mod_cast h.2
    rw [hsum, div_self hd_pos.ne']
  have htot : ∑ y : Fin d → Fin k, ∏ j : Fin d, p (y j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) (r : Fin k) => p r)]
    simp [hp_sum]
  have hsub : ∑ y ∈ typeClass h.1, ∏ j : Fin d, p (y j) ≤ 1 := by
    rw [← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => Finset.prod_nonneg fun j _ => hp_nn (y j))
  have hconst : ∀ y ∈ typeClass h.1, ∏ j : Fin d, p (y j) = ∏ r : Fin k, (p r) ^ (h.1 r).val := by
    intro y hy
    have hyeq : histOf y = h.1 := (Finset.mem_filter.mp hy).2
    rw [← Finset.prod_fiberwise_of_maps_to (g := y) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (y j))]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hval : (Finset.univ.filter (fun j : Fin d => y j = r)).card = (h.1 r).val := by
      have := congrFun hyeq r
      exact congrArg Fin.val this
    rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
      Finset.prod_const, hval]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hsub
  have hprod_eq : ∏ r : Fin k, (p r) ^ (h.1 r).val = (2 : ℝ) ^ (-histEntropy h.1) := by
    unfold histEntropy
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hr : (h.1 r).val = 0
    · simp [hr]
    · have hr_pos : (0 : ℝ) < ((h.1 r).val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hp_pos : 0 < p r := div_pos hr_pos hd_pos
      have hlog : -(((h.1 r).val : ℝ) * Real.logb 2 ((d : ℝ) / ((h.1 r).val : ℝ))) =
          ((h.1 r).val : ℝ) * Real.logb 2 (p r) := by
        dsimp [p]
        rw [Real.logb_div hd_pos.ne' hr_pos.ne', Real.logb_div hr_pos.ne' hd_pos.ne']
        ring
      rw [hlog, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hp_pos, Real.rpow_natCast]
  rw [hprod_eq] at hsub
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-histEntropy h.1) := Real.rpow_pos_of_pos (by norm_num) _
  calc ((typeClass h.1).card : ℝ)
      ≤ 1 / (2 : ℝ) ^ (-histEntropy h.1) := (le_div_iff₀ h2pos).mpr hsub
    _ = (2 : ℝ) ^ (histEntropy h.1) := by rw [Real.rpow_neg (by norm_num), one_div, inv_inv]

private lemma clog_typeClass_le {d k : ℕ} (hd : 0 < d) (h : WeakComp k d)
    (hne : (typeClass h.1).Nonempty) :
    (Nat.clog 2 (typeClass h.1).card : ℝ) ≤ histEntropy h.1 + 1 := by
  have hpos : 1 ≤ (typeClass h.1).card := Finset.Nonempty.card_pos hne
  have h1 := clog_le_logb_add_one (typeClass h.1).card hpos
  have h2 := card_typeClass_le_two_pow hd h hne
  have hlog : Real.logb 2 ((typeClass h.1).card : ℝ) ≤ histEntropy h.1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos)]
    exact h2
  linarith

/-- Elementary Cauchy-series bound: sum_{r=0}^{k-1} 1 / ((α + r)^2 + 1) <= 4 for all α : ℝ and k : ℕ. -/
private lemma cauchy_grid_sum_le_four (α : ℝ) (k : ℕ) :
    ∑ r : Fin k, (1 : ℝ) / ((α + (r.val : ℝ)) ^ 2 + 1) ≤ 4 := by
  -- Shift by integer m = round α so β = α - m ∈ [-1/2, 1/2], and each r maps injectively to z = r + m ∈ ℤ
  let m : ℤ := round α
  let β : ℝ := α - (m : ℝ)
  have hβ : |β| ≤ 1 / 2 := abs_sub_round α
  have hβ1 : -(1 / 2 : ℝ) ≤ β := (abs_le.mp hβ).1
  have hβ2 : β ≤ 1 / 2 := (abs_le.mp hβ).2
  -- Map Fin k injectively into Finset.Icc (-M) M for M = max (k + m.natAbs) 3
  let M : ℕ := max (k + m.natAbs) 3
  have hM3 : 3 ≤ M := le_max_right _ _
  have hsub : ∑ r : Fin k, (1 : ℝ) / ((α + (r.val : ℝ)) ^ 2 + 1) ≤
      ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / ((β + (z : ℝ)) ^ 2 + 1) := by
    have hinj : ∀ r₁ ∈ (Finset.univ : Finset (Fin k)), ∀ r₂ ∈ (Finset.univ : Finset (Fin k)),
        (r₁.val : ℤ) + m = (r₂.val : ℤ) + m → r₁ = r₂ := fun r₁ _ r₂ _ h =>
      Fin.ext (by omega)
    have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin k)),
        (r.val : ℤ) + m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := fun r _ => by
      rw [Finset.mem_Icc]
      have hr : r.val < k := r.isLt
      have hM1 : k + m.natAbs ≤ M := le_max_left _ _
      constructor <;> omega
    have hrew : ∑ r : Fin k, (1 : ℝ) / ((α + (r.val : ℝ)) ^ 2 + 1) =
        ∑ r ∈ (Finset.univ : Finset (Fin k)), (1 : ℝ) / ((β + (((r.val : ℤ) + m : ℤ) : ℝ)) ^ 2 + 1) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have : β + (((r.val : ℤ) + m : ℤ) : ℝ) = α + (r.val : ℝ) := by
        dsimp [β]; push_cast; ring
      rw [this]
    rw [hrew]
    have himg : ∑ r ∈ (Finset.univ : Finset (Fin k)),
          (1 : ℝ) / ((β + (((r.val : ℤ) + m : ℤ) : ℝ)) ^ 2 + 1) =
        ∑ z ∈ (Finset.univ : Finset (Fin k)).image (fun r => (r.val : ℤ) + m),
          (1 : ℝ) / ((β + (z : ℝ)) ^ 2 + 1) :=
      (Finset.sum_image (f := fun z : ℤ => (1 : ℝ) / ((β + (z : ℝ)) ^ 2 + 1))
        (fun r₁ hr₁ r₂ hr₂ h => hinj r₁ hr₁ r₂ hr₂ h)).symm
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
  -- Helper telescoping bound for positive tail ∑_{n=3}^M 1/((n-1/2)^2 + 1) <= 1/2
  have htail : ∀ (N : ℕ), 3 ≤ N →
      ∑ n ∈ Finset.Icc 3 N, (1 : ℝ) / (((n : ℝ) - 1 / 2) ^ 2 + 1) ≤ 1 / 2 := by
    intro N hN
    calc ∑ n ∈ Finset.Icc 3 N, (1 : ℝ) / (((n : ℝ) - 1 / 2) ^ 2 + 1)
        ≤ ∑ n ∈ Finset.Icc 3 N, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          have h1 : (0 : ℝ) < ((n : ℝ) - 1) * (n : ℝ) := by nlinarith
          have h2 : ((n : ℝ) - 1) * (n : ℝ) ≤ ((n : ℝ) - 1 / 2) ^ 2 + 1 := by nlinarith
          have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le h1 h2
      _ = 1 / 2 - 1 / (N : ℝ) := by
          induction N, hN using Nat.le_induction with
          | base => norm_num
          | succ K hK ih =>
            have hIcc : Finset.Icc 3 (K + 1) = insert (K + 1) (Finset.Icc 3 K) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            push_cast; ring
      _ ≤ 1 / 2 := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  -- Split Icc (-M) M into {-2, -1, 0, 1, 2} ∪ Icc 3 M ∪ Icc (-M) (-3)
  have hsplit : ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / ((β + (z : ℝ)) ^ 2 + 1) =
      (1 / (β ^ 2 + 1)) +
      (1 / ((β + 1) ^ 2 + 1) + 1 / ((β - 1) ^ 2 + 1)) +
      (1 / ((β + 2) ^ 2 + 1) + 1 / ((β - 2) ^ 2 + 1)) +
      (∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((β + (n : ℝ)) ^ 2 + 1)) +
      (∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((β - (n : ℝ)) ^ 2 + 1)) := by
    let S0 : Finset ℤ := {0, 1, -1, 2, -2}
    let Spos : Finset ℤ := (Finset.Icc 3 M).image (fun n : ℕ => (n : ℤ))
    let Sneg : Finset ℤ := (Finset.Icc 3 M).image (fun n : ℕ => -(n : ℤ))
    have hU : Finset.Icc (-(M : ℤ)) (M : ℤ) = S0 ∪ (Spos ∪ Sneg) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_union, S0, Spos, Sneg, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hz : z = 0 ∨ z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2
        · left; tauto
        · right
          by_cases hpos : 3 ≤ z
          · left; refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
          · right; refine ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (h | (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩))
        · rcases h with rfl | rfl | rfl | rfl | rfl <;> omega
        · omega
        · omega
    have hd1 : Disjoint S0 (Spos ∪ Sneg) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [S0, Spos, Sneg, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_image, Finset.mem_Icc] at hz1 hz2
      rcases hz2 with ⟨n, ⟨h1, _⟩, rfl⟩ | ⟨n, ⟨h1, _⟩, rfl⟩ <;>
        rcases hz1 with h | h | h | h | h <;> omega
    have hd2 : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Spos, Sneg, Finset.mem_image, Finset.mem_Icc] at hz1 hz2
      rcases hz1 with ⟨n1, ⟨h1, _⟩, rfl⟩
      rcases hz2 with ⟨n2, ⟨h2, _⟩, h3⟩
      omega
    rw [hU, Finset.sum_union hd1, Finset.sum_union hd2]
    have hS0 : ∑ z ∈ S0, (1 : ℝ) / ((β + (z : ℝ)) ^ 2 + 1) =
        1 / (β ^ 2 + 1) + (1 / ((β + 1) ^ 2 + 1) + 1 / ((β - 1) ^ 2 + 1)) +
        (1 / ((β + 2) ^ 2 + 1) + 1 / ((β - 2) ^ 2 + 1)) := by
      simp [S0]; ring
    have hSp : ∑ z ∈ Spos, (1 : ℝ) / ((β + (z : ℝ)) ^ 2 + 1) =
        ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((β + (n : ℝ)) ^ 2 + 1) := by
      rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
      refine Finset.sum_congr rfl fun n _ => by simp
    have hSn : ∑ z ∈ Sneg, (1 : ℝ) / ((β + (z : ℝ)) ^ 2 + 1) =
        ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((β - (n : ℝ)) ^ 2 + 1) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun n _ => by simp [sub_eq_add_neg]
    rw [hS0, hSp, hSn]; ring
  -- Bound each of the 5 pieces!
  have hb0 : 1 / (β ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hb1 : 1 / ((β + 1) ^ 2 + 1) + 1 / ((β - 1) ^ 2 + 1) ≤ 9 / 8 := by
    have hden1 : (0 : ℝ) < (β + 1) ^ 2 + 1 := by positivity
    have hden2 : (0 : ℝ) < (β - 1) ^ 2 + 1 := by positivity
    have hsum_eq : 1 / ((β + 1) ^ 2 + 1) + 1 / ((β - 1) ^ 2 + 1) =
        2 * (β ^ 2 + 2) / (β ^ 4 + 4) := by
      field_simp [hden1.ne', hden2.ne']; ring
    rw [hsum_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hβsq : β ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg (β ^ 2)]
  have hb2 : 1 / ((β + 2) ^ 2 + 1) + 1 / ((β - 2) ^ 2 + 1) ≤ 8 / 13 := by
    have h1 : 1 / ((β + 2) ^ 2 + 1) ≤ 4 / 13 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : 1 / ((β - 2) ^ 2 + 1) ≤ 4 / 13 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hbp : ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((β + (n : ℝ)) ^ 2 + 1) ≤ 1 / 2 :=
    (Finset.sum_le_sum fun n hn => by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans (htail M hM3)
  have hbn : ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((β - (n : ℝ)) ^ 2 + 1) ≤ 1 / 2 :=
    (Finset.sum_le_sum fun n hn => by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans (htail M hM3)
  linarith

private lemma gibbs_histEntropy_bound {d k : ℕ} (hd : 0 < d) (a b : ℝ) (hb : 0 < b)
    (h : WeakComp k d) :
    histEntropy h.1 ≤
      (d : ℝ) * (2 + Real.logb 2 ((∑ r : Fin k, ((h.1 r).val : ℝ) / (d : ℝ) * (a + b * (r.val : ℝ)) ^ 2) / b ^ 2 + 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let p : Fin k → ℝ := fun r => ((h.1 r).val : ℝ) / (d : ℝ)
  let q_unnorm : Fin k → ℝ := fun r => 1 / ((a + b * (r.val : ℝ)) ^ 2 + b ^ 2)
  let β : ℝ := ∑ r : Fin k, q_unnorm r
  have hq_pos : ∀ r, 0 < q_unnorm r := fun r => by positivity
  have hβ_le : β ≤ 4 / b ^ 2 := by
    have hrew : β = (1 / b ^ 2) * ∑ r : Fin k, (1 : ℝ) / ((a / b + (r.val : ℝ)) ^ 2 + 1) := by
      simp only [β, q_unnorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      field_simp [hb.ne']
    rw [hrew]
    calc (1 / b ^ 2) * ∑ r : Fin k, (1 : ℝ) / ((a / b + (r.val : ℝ)) ^ 2 + 1)
        ≤ (1 / b ^ 2) * 4 := mul_le_mul_of_nonneg_left (cauchy_grid_sum_le_four (a / b) k) (by positivity)
      _ = 4 / b ^ 2 := by ring
  have hp_sum : ∑ r : Fin k, p r = 1 := by
    simp only [p, ← Finset.sum_div]
    have hsum : (∑ r : Fin k, ((h.1 r).val : ℝ)) = (d : ℝ) := by exact_mod_cast h.2
    rw [hsum, div_self hd_pos.ne']
  have hk_pos : 0 < k := by
    by_contra hk0
    have hke : k = 0 := by omega
    subst hke; simp at hp_sum
  have hβ_pos : 0 < β :=
    Finset.sum_pos (fun r _ => hq_pos r) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
  -- Step 1: KL divergence >= 0 => sum_r p_r log(1/p_r) <= sum_r p_r log((1/q_unnorm r) * β)
  have hkl : ∑ r : Fin k, p r * Real.log (1 / p r) ≤
      ∑ r : Fin k, p r * Real.log (((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) * β) := by
    have hdiff : ∑ r : Fin k, p r * Real.log (1 / p r) -
        ∑ r : Fin k, p r * Real.log (((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) * β) ≤ 0 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ r : Fin k, (p r * Real.log (1 / p r) - p r * Real.log (((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) * β))
          ≤ ∑ r : Fin k, (q_unnorm r / β - p r) := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hpr : p r = 0
            · simp only [hpr, zero_mul, sub_zero, sub_self]
              exact div_nonneg (hq_pos r).le hβ_pos.le
            · have hp_pos : 0 < p r := lt_of_le_of_ne (by positivity) (Ne.symm hpr)
              have harg_pos : 0 < q_unnorm r / (β * p r) := div_pos (hq_pos r) (mul_pos hβ_pos hp_pos)
              have hlog_eq : p r * Real.log (1 / p r) - p r * Real.log (((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) * β) =
                  p r * Real.log (q_unnorm r / (β * p r)) := by
                rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
                congr 2; dsimp [q_unnorm]
                have hd1 : (a + b * (r.val : ℝ)) ^ 2 + b ^ 2 ≠ 0 := by positivity
                field_simp [hp_pos.ne', hβ_pos.ne', hd1]
              rw [hlog_eq]
              calc p r * Real.log (q_unnorm r / (β * p r))
                  ≤ p r * (q_unnorm r / (β * p r) - 1) :=
                    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos harg_pos) hp_pos.le
                _ = q_unnorm r / β - p r := by field_simp [hp_pos.ne', hβ_pos.ne']
        _ = (∑ r : Fin k, q_unnorm r) / β - ∑ r : Fin k, p r := by
            rw [Finset.sum_sub_distrib, Finset.sum_div]
        _ = 0 := by rw [div_self hβ_pos.ne', hp_sum, sub_self]
    linarith
  -- Step 2: Concavity of log (Jensen)
  have hjensen : ∑ r : Fin k, p r * Real.log (((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) * β) ≤
      Real.log ((∑ r : Fin k, p r * ((a + b * (r.val : ℝ)) ^ 2 + b ^ 2)) * β) := by
    have hconv := log_jensen p (fun r => ((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) * β)
      (fun r => by positivity) hp_sum (fun r => by positivity)
    simpa [Finset.sum_mul, mul_assoc] using hconv
  have hcomb : ∑ r : Fin k, p r * Real.log (1 / p r) ≤
      Real.log (4 * ((∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) / b ^ 2 + 1)) := by
    have harg : (∑ r : Fin k, p r * ((a + b * (r.val : ℝ)) ^ 2 + b ^ 2)) * β ≤
        4 * ((∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) / b ^ 2 + 1) := by
      have hsum_split : ∑ r : Fin k, p r * ((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) =
          (∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) + b ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      rw [hsum_split]
      have hsum_nn : 0 ≤ ∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (sq_nonneg _)
      calc ((∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) + b ^ 2) * β
          ≤ ((∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) + b ^ 2) * (4 / b ^ 2) :=
            mul_le_mul_of_nonneg_left hβ_le (by nlinarith)
        _ = 4 * ((∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) / b ^ 2 + 1) := by
            field_simp [hb.ne']
    have hlhs_pos : 0 < (∑ r : Fin k, p r * ((a + b * (r.val : ℝ)) ^ 2 + b ^ 2)) * β := by
      have hsum_ge : b ^ 2 ≤ ∑ r : Fin k, p r * ((a + b * (r.val : ℝ)) ^ 2 + b ^ 2) := by
        have h1 : b ^ 2 = ∑ r : Fin k, p r * b ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
        rw [h1]
        exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a + b * (r.val : ℝ))]) (by positivity)
      exact mul_pos (by nlinarith) hβ_pos
    exact (hkl.trans hjensen).trans (Real.log_le_log hlhs_pos harg)
  -- Convert natural log to log_2 and multiply by d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hent_eq : histEntropy h.1 = (d : ℝ) * ((∑ r : Fin k, p r * Real.log (1 / p r)) / Real.log 2) := by
    unfold histEntropy
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : (h.1 r).val = 0
    · simp [p, hr]
    · have hr_pos : (0 : ℝ) < ((h.1 r).val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hinv : 1 / p r = (d : ℝ) / ((h.1 r).val : ℝ) := by dsimp [p]; field_simp [hd_pos.ne', hr_pos.ne']
      rw [hinv, Real.logb]
      dsimp [p]; field_simp [hd_pos.ne', hlog2_pos.ne']
  rw [hent_eq]
  refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
  have hdiv := div_le_div_of_nonneg_right hcomb hlog2_pos.le
  have hrhs_eq : Real.log (4 * ((∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) / b ^ 2 + 1)) / Real.log 2 =
      2 + Real.logb 2 ((∑ r : Fin k, p r * (a + b * (r.val : ℝ)) ^ 2) / b ^ 2 + 1) := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [Real.log_mul (by norm_num) (by positivity), add_div, h4, Real.log_pow]
    simp only [Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog2_pos.ne', Real.logb]
  exact hdiv.trans_eq hrhs_eq

-- Theorem 4 (thm:arith, L556-L629): Expected communication cost of variable-length coding pi_svk with s_i = sqrt(2) ||X_i||_2.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 0 < d, 2 <= k, and makes explicit O~(1) = O(log_2(dn) + 1) (Footnote 2, L136) and 3N/(nd)^3 decoded coordinate precision from N/(nd)^3 endpoint and 2N/(nd)^3 scale precision for X_i^min and s_i = sqrt(2) ||X_i||_2 (matching Lemma 1 proof L281-L290). Realizes variable-length coding via exact PrefixFree histogram + type-class coding achieving the same d H_2(h/d) + O(1) bit bound proved at L576-L629.
def claim_10 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (n d k : ℕ), 0 < n → ∀ (hd : 0 < d), 2 ≤ k → ∀ (N : ℝ), 0 ≤ N →
    ∃ (enc : (Fin d → ℝ) → (Fin d → Bool) → List Bool)
      (dec : List Bool → Fin d → ℝ),
      PrefixFree (Set.range (fun p : (Fin d → ℝ) × (Fin d → Bool) => enc p.1 p.2)) ∧
      (∀ (X : Fin n → Fin d → ℝ) (i : Fin n) (b : Fin d → Bool),
        vecEnergy (X i) ≤ N ^ 2 →
        let s : Fin n → ℝ := fun r => Real.sqrt 2 * Real.sqrt (vecEnergy (X r))
        ∀ j : Fin d,
          |dec (enc (X i) b) j - (skCells hd k X s (i, j)).out (b j)| ≤
            3 * N / ((n * d : ℝ) ^ 3)) ∧
      (∀ (X : Fin n → Fin d → ℝ),
        let s : Fin n → ℝ := fun r => Real.sqrt 2 * Real.sqrt (vecEnergy (X r))
        (∑ i : Fin n,
          cellExpect (fun j : Fin d => skCells hd k X s (i, j))
            (fun b => ((enc (X i) b).length : ℝ))) ≤
          (n : ℝ) * ((d : ℝ) * (2 + Real.logb 2 (((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4)) +
            (k : ℝ) * Real.logb 2 (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) +
            C * (Real.logb 2 ((d * n : ℝ)) + 1)))

-- Helper lemmas needed for prove_claim_10 (reusing cell properties)
private lemma max_sub_min_le_sqrt2_norm {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    vecMax hd x - vecMin hd x ≤ Real.sqrt 2 * Real.sqrt (vecEnergy x) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_mem_eq_sup' hne x
  obtain ⟨jMin, _, hjMin⟩ := Finset.exists_mem_eq_inf' hne x
  have hsq : (vecMax hd x - vecMin hd x) ^ 2 ≤ 2 * vecEnergy x := by
    have hM : vecMax hd x = x jMax := hjMax
    have hm : vecMin hd x = x jMin := hjMin
    rw [hM, hm]
    by_cases heq : jMax = jMin
    · rw [heq, sub_self, zero_pow (by norm_num)]
      have : 0 ≤ vecEnergy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · have hpair : (x jMax) ^ 2 + (x jMin) ^ 2 ≤ vecEnergy x := by
        unfold vecEnergy
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (x j) ^ 2)
          (Finset.subset_univ ({jMax, jMin} : Finset (Fin d))) (fun _ _ _ => sq_nonneg _)
        rwa [Finset.sum_pair heq] at hle
      nlinarith [sq_nonneg (x jMax + x jMin)]
  have hE : 0 ≤ vecEnergy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (vecEnergy x) := by positivity
  have hrhs_sq : (Real.sqrt 2 * Real.sqrt (vecEnergy x)) ^ 2 = 2 * vecEnergy x := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE]
  nlinarith [sq_nonneg (vecMax hd x - vecMin hd x - Real.sqrt 2 * Real.sqrt (vecEnergy x)),
    show 0 ≤ vecMax hd x - vecMin hd x by
      have := (Finset.inf'_le x (Finset.mem_univ ⟨0, hd⟩)).trans (Finset.le_sup' x (Finset.mem_univ ⟨0, hd⟩))
      change vecMin hd x ≤ vecMax hd x at this; linarith]

private lemma cellMass_nn_local (c : QCell) (hc : c.valid) (b : Bool) : 0 ≤ c.mass b := by
  have hp : 0 ≤ c.prob ∧ c.prob ≤ 1 := by
    unfold QCell.prob
    split_ifs with he
    · exact ⟨le_rfl, zero_le_one⟩
    · have hw : 0 < c.hi - c.lo := sub_pos.mpr (lt_of_le_of_ne (hc.1.trans hc.2) he)
      exact ⟨div_nonneg (sub_nonneg.mpr hc.1) hw.le, (div_le_one hw).mpr (sub_le_sub_right hc.2 _)⟩
  cases b <;> simp [QCell.mass] <;> linarith

private lemma cellWeight_sum_one {I : Type*} [Fintype I] [DecidableEq I] (c : I → QCell) :
    ∑ ω : I → Bool, cellWeight c ω = 1 := by
  unfold cellWeight
  rw [← Fintype.prod_sum (fun i b => (c i).mass b)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [QCell.mass]

private lemma cellOut_sq_expect (c : QCell) (hc : c.valid) :
    ∑ b : Bool, c.mass b * (c.out b) ^ 2 = c.x ^ 2 + c.var := by
  have hm : c.prob * (c.hi - c.lo) = c.x - c.lo := by
    unfold QCell.prob
    split_ifs with he
    · rw [zero_mul, sub_eq_zero.mpr (le_antisymm (hc.2.trans he.ge) hc.1)]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
  simp only [Fintype.sum_bool, QCell.mass, QCell.out, QCell.var, ite_true,
    Bool.false_eq_true, ite_false]
  linear_combination (c.hi + c.lo) * hm

theorem prove_claim_10 : claim_10 := by
  refine ⟨7, by norm_num, fun n d k hn hd hk N hN => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hd1 : 1 ≤ d := hd
  let r : ℕ := Nat.clog 2 ((n * d) ^ 3) + 1
  let wH : ℕ := Nat.clog 2 (Nat.choose (d + k - 1) (k - 1))
  -- Enumerations for WeakComp k d and for each typeClass h
  let compEquiv : WeakComp k d ≃ Fin (Fintype.card (WeakComp k d)) := Fintype.equivFin (WeakComp k d)
  let typeEquiv : ∀ h : WeakComp k d, { y : Fin d → Fin k // y ∈ typeClass h.1 } ≃
      Fin (typeClass h.1).card := fun h =>
    (Fintype.equivFin { y : Fin d → Fin k // y ∈ typeClass h.1 }).trans
      (finCongr (Fintype.card_coe (typeClass h.1)))
  let wT : WeakComp k d → ℕ := fun h => Nat.clog 2 (typeClass h.1).card
  -- Helper: compute the k-level bin assignment in Fin d -> Fin k
  let binVec : (Fin d → ℝ) → (Fin d → Bool) → (Fin d → Fin k) := fun x b j =>
    let si := Real.sqrt 2 * Real.sqrt (vecEnergy x)
    ⟨min (k - 1) (kBinIdx k (vecMin hd x) (si / ((k : ℝ) - 1)) (x j) (b j)),
      by
        have hle := Nat.min_le_left (k - 1) (kBinIdx k (vecMin hd x) (si / ((k : ℝ) - 1)) (x j) (b j))
        omega⟩
  let enc : (Fin d → ℝ) → (Fin d → Bool) → List Bool := fun x b =>
    let si := Real.sqrt 2 * Real.sqrt (vecEnergy x)
    let y := binVec x b
    let h : WeakComp k d := ⟨histOf y, histOf_sum y⟩
    let hy : y ∈ typeClass h.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    natToBits r (scalarIdx N r (vecMin hd x)) ++
    natToBits r (scalarIdx (2 * N) r si) ++
    natToBits wH (compEquiv h).val ++
    natToBits (wT h) (typeEquiv h ⟨y, hy⟩).val
  let dec : List Bool → Fin d → ℝ := fun bs j =>
    let lo := scalarDec N r (bitsToNat (bs.take r))
    let si := scalarDec (2 * N) r (bitsToNat ((bs.drop r).take r))
    let hIdx := bitsToNat ((bs.drop (2 * r)).take wH)
    if hh : hIdx < Fintype.card (WeakComp k d) then
      let h := compEquiv.symm ⟨hIdx, hh⟩
      let tIdx := bitsToNat ((bs.drop (2 * r + wH)).take (wT h))
      if ht : tIdx < (typeClass h.1).card then
        let y := ((typeEquiv h).symm ⟨tIdx, ht⟩).1
        kLevel lo (si / ((k : ℝ) - 1)) (y j).val
      else lo
    else lo
  have hcomp_lt : ∀ h : WeakComp k d, (compEquiv h).val < 2 ^ wH := fun h => by
    have h1 : (compEquiv h).val < Nat.choose (d + k - 1) (k - 1) := by
      rw [← card_weakComp k d hk1]; exact (compEquiv h).isLt
    exact lt_of_lt_of_le h1 (Nat.le_pow_clog (by norm_num) _)
  have htype_lt : ∀ (h : WeakComp k d) (y : { y : Fin d → Fin k // y ∈ typeClass h.1 }),
      (typeEquiv h y).val < 2 ^ (wT h) := fun h y =>
    lt_of_lt_of_le (typeEquiv h y).isLt (Nat.le_pow_clog (by norm_num) _)
  refine ⟨enc, dec, ?_, ?_, ?_⟩
  · -- PrefixFree: fixed header (2*r + wH) determines h uniquely, hence also wT h, so equal prefixes have equal lengths!
    rintro a ⟨⟨x₁, b₁⟩, rfl⟩ b ⟨⟨x₂, b₂⟩, rfl⟩ hab
    dsimp only at hab ⊢
    obtain ⟨tail, htail⟩ := hab
    let y₁ := binVec x₁ b₁
    let h₁ : WeakComp k d := ⟨histOf y₁, histOf_sum y₁⟩
    let y₂ := binVec x₂ b₂
    let h₂ : WeakComp k d := ⟨histOf y₂, histOf_sum y₂⟩
    -- Compare the wH-bit histogram field at offset 2*r
    have hpre_eq : ((enc x₁ b₁).drop (2 * r)).take wH = ((enc x₂ b₂).drop (2 * r)).take wH := by
      have hlen1_all : 2 * r + wH ≤ (enc x₁ b₁).length := by
        simp [enc, natToBits_length]; omega
      have htake_tail : ((enc x₁ b₁ ++ tail).drop (2 * r)).take wH = ((enc x₁ b₁).drop (2 * r)).take wH := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      rw [← htail, htake_tail]
    have hfield : ∀ x b, ((enc x b).drop (2 * r)).take wH =
        natToBits wH (compEquiv ⟨histOf (binVec x b), histOf_sum (binVec x b)⟩).val := fun x b => by
      dsimp [enc]
      rw [List.append_assoc, drop_eq_of_len _ _ (by simp [natToBits_length]; omega)]
      exact take_eq_of_len _ _ (natToBits_length wH _)
    rw [hfield x₁ b₁, hfield x₂ b₂] at hpre_eq
    have hh_eq : h₁ = h₂ := by
      apply compEquiv.injective
      apply Fin.ext
      have := congrArg bitsToNat hpre_eq
      rwa [bitsToNat_natToBits wH _ (hcomp_lt h₁), bitsToNat_natToBits wH _ (hcomp_lt h₂)] at this
    have hlen_eq : (enc x₁ b₁).length = (enc x₂ b₂).length := by
      have : wT h₁ = wT h₂ := congrArg wT hh_eq
      simp only [enc, List.length_append, natToBits_length]
      change r + r + wH + wT h₁ = r + r + wH + wT h₂
      omega
    have htl : (enc x₁ b₁).length + tail.length = (enc x₂ b₂).length := by
      rw [← List.length_append, htail]
    have ht0 : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [ht0, List.append_nil] at htail
    exact htail
  · -- Decoding accuracy <= 3 N / (n * d)^3
    intro X i b he
    dsimp only
    intro j
    let s : Fin n → ℝ := fun r => Real.sqrt 2 * Real.sqrt (vecEnergy (X r))
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      linarith
    have hmin_abs : |vecMin hd (X i)| ≤ N := by
      obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (X i)
      have : vecMin hd (X i) = X i j0 := hj0
      rw [this]; exact abs_coord_le_of_energy hN he j0
    have hs_nn : 0 ≤ s i := by positivity
    have hs_le2N : s i ≤ 2 * N := by
      have hsq : Real.sqrt (vecEnergy (X i)) ≤ N := by
        rw [Real.sqrt_le_left hN]; exact he
      have h2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc s i = Real.sqrt 2 * Real.sqrt (vecEnergy (X i)) := rfl
        _ ≤ 2 * N := mul_le_mul h2 hsq (Real.sqrt_nonneg _) (by norm_num)
    have hs_abs : |s i| ≤ 2 * N := by rw [abs_of_nonneg hs_nn]; exact hs_le2N
    have hslo : vecMax hd (X i) - vecMin hd (X i) ≤ s i := max_sub_min_le_sqrt2_norm hd (X i)
    have hcov : ∃ q, kContains (k - 1) (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) q := by
      apply kCovered (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j)
        (Finset.inf'_le (X i) (Finset.mem_univ j)) (k - 1) (by omega)
      unfold kLevel
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ hk1_pos.ne']
      have hxj : X i j ≤ vecMax hd (X i) := Finset.le_sup' (X i) (Finset.mem_univ j)
      linarith
    have hq_lt : Classical.epsilon (kContains (k - 1) (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j)) < k - 1 :=
      (Classical.epsilon_spec hcov).1
    have hbin_le : kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j) ≤ k - 1 := by
      dsimp only [kBinIdx]; split_ifs <;> omega
    let y := binVec (X i) b
    let h : WeakComp k d := ⟨histOf y, histOf_sum y⟩
    let hy : y ∈ typeClass h.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have htake1 : (enc (X i) b).take r = natToBits r (scalarIdx N r (vecMin hd (X i))) := by
      dsimp [enc]; simp only [List.append_assoc]; exact take_eq_of_len _ _ (natToBits_length r _)
    have htake2 : ((enc (X i) b).drop r).take r = natToBits r (scalarIdx (2 * N) r (s i)) := by
      dsimp [enc]; simp only [List.append_assoc]
      rw [drop_eq_of_len _ _ (natToBits_length r _)]
      exact take_eq_of_len _ _ (natToBits_length r _)
    have htake3 : ((enc (X i) b).drop (2 * r)).take wH = natToBits wH (compEquiv h).val := by
      dsimp [enc]
      rw [List.append_assoc, drop_eq_of_len _ _ (by simp [natToBits_length]; omega)]
      exact take_eq_of_len _ _ (natToBits_length wH _)
    have htake4 : ((enc (X i) b).drop (2 * r + wH)).take (wT h) =
        natToBits (wT h) (typeEquiv h ⟨y, hy⟩).val := by
      dsimp [enc]
      rw [drop_eq_of_len _ _ (by simp [natToBits_length]; omega)]
      exact List.take_of_length_le (le_of_eq (natToBits_length _ _))
    have hdec_j : dec (enc (X i) b) j =
        kLevel (scalarDec N r (scalarIdx N r (vecMin hd (X i))))
          (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) / ((k : ℝ) - 1))
          (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j)) := by
      dsimp only [dec]
      rw [htake1, htake2, htake3,
        bitsToNat_natToBits r _ (scalarIdx_lt N r _),
        bitsToNat_natToBits r _ (scalarIdx_lt (2 * N) r _),
        bitsToNat_natToBits wH _ (hcomp_lt h),
        dite_eq_left (compEquiv h).isLt]
      have hdec_inner :
          ∀ h' : WeakComp k d, h' = h →
            (if ht : bitsToNat (((enc (X i) b).drop (2 * r + wH)).take (wT h')) < (typeClass h'.1).card then
              kLevel (scalarDec N r (scalarIdx N r (vecMin hd (X i))))
                (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) / ((k : ℝ) - 1))
                ((((typeEquiv h').symm ⟨bitsToNat (((enc (X i) b).drop (2 * r + wH)).take (wT h')), ht⟩).1) j).val
            else scalarDec N r (scalarIdx N r (vecMin hd (X i)))) =
            kLevel (scalarDec N r (scalarIdx N r (vecMin hd (X i))))
              (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) / ((k : ℝ) - 1))
              (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j)) := by
        rintro _ rfl
        rw [htake4, bitsToNat_natToBits (wT h) _ (htype_lt h ⟨y, hy⟩),
          dite_eq_left (typeEquiv h ⟨y, hy⟩).isLt]
        have htsymm : (typeEquiv h).symm ⟨(typeEquiv h ⟨y, hy⟩).val, (typeEquiv h ⟨y, hy⟩).isLt⟩ = ⟨y, hy⟩ := by
          simp
        rw [htsymm]
        change kLevel _ _ (min (k - 1) (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j))) = _
        rw [min_eq_right hbin_le]
      exact hdec_inner (compEquiv.symm ⟨(compEquiv h).val, (compEquiv h).isLt⟩) (by simp)
    have hout_eq : (skCells hd k X s (i, j)).out (b j) =
        kLevel (vecMin hd (X i)) (s i / ((k : ℝ) - 1))
          (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j)) := by
      unfold skCells kGrid QCell.out kBinIdx
      cases b j <;> rfl
    rw [hdec_j, hout_eq]
    unfold kLevel
    set q : ℕ := kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j)
    have hq_ratio : (q : ℝ) / ((k : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hk1_pos]
      have : (q : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hbin_le
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    have h2r_ge : ((n * d : ℝ) ^ 3) ≤ (2 ^ r : ℝ) := by
      have h1 : (n * d) ^ 3 ≤ 2 ^ (Nat.clog 2 ((n * d) ^ 3)) := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 ^ (Nat.clog 2 ((n * d) ^ 3)) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3r : (((n * d) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast (h1.trans h2)
      simpa using h3r
    have hnd_pos : (0 : ℝ) < ((n * d : ℝ) ^ 3) := by positivity
    have he1 : |scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)| ≤
        N / ((n * d : ℝ) ^ 3) :=
      (scalarDec_err N hN r _ hmin_abs).trans (div_le_div_of_nonneg_left hN hnd_pos h2r_ge)
    have he2 : |scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i| ≤
        2 * N / ((n * d : ℝ) ^ 3) :=
      (scalarDec_err (2 * N) (by linarith) r _ hs_abs).trans
        (div_le_div_of_nonneg_left (by linarith) hnd_pos h2r_ge)
    have hrew :
        (scalarDec N r (scalarIdx N r (vecMin hd (X i))) + (q : ℝ) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) / ((k : ℝ) - 1))) -
          (vecMin hd (X i) + (q : ℝ) * (s i / ((k : ℝ) - 1))) =
        (scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)) +
          ((q : ℝ) / ((k : ℝ) - 1)) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i) := by
      ring
    rw [hrew]
    calc |(scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)) +
            ((q : ℝ) / ((k : ℝ) - 1)) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i)|
        ≤ |scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i)| +
            ((q : ℝ) / ((k : ℝ) - 1)) * |scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i| := by
          have := abs_add_le (scalarDec N r (scalarIdx N r (vecMin hd (X i))) - vecMin hd (X i))
            (((q : ℝ) / ((k : ℝ) - 1)) * (scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i))
          rwa [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg q) hk1_pos.le)] at this
      _ ≤ N / ((n * d : ℝ) ^ 3) + 1 * (2 * N / ((n * d : ℝ) ^ 3)) := by
          have hmul : ((q : ℝ) / ((k : ℝ) - 1)) * |scalarDec (2 * N) r (scalarIdx (2 * N) r (s i)) - s i| ≤
              1 * (2 * N / ((n * d : ℝ) ^ 3)) :=
            mul_le_mul hq_ratio he2 (abs_nonneg _) (by norm_num)
          linarith
      _ = 3 * N / ((n * d : ℝ) ^ 3) := by ring
  · -- Expected communication bound per client i, then sum over i
    intro X
    dsimp only
    let s : Fin n → ℝ := fun r => Real.sqrt 2 * Real.sqrt (vecEnergy (X r))
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hwH_le : (wH : ℝ) ≤ (k : ℝ) * Real.logb 2 (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) :=
      clog_choose_le d k hd1 hk1
    have hhdr_le : (2 * r + 1 : ℝ) ≤ 7 * (Real.logb 2 ((d * n : ℝ)) + 1) := by
      have hM : 1 ≤ (n * d) ^ 3 := Nat.one_le_pow 3 (n * d) (Nat.mul_pos hn hd)
      have hc := clog_le_logb_add_one ((n * d) ^ 3) hM
      have hlog : Real.logb 2 (((n * d) ^ 3 : ℕ) : ℝ) = 3 * Real.logb 2 ((d * n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_mul, mul_comm (n : ℝ) (d : ℝ), Real.logb_pow]; norm_num
      rw [hlog] at hc
      have hlog_nn : 0 ≤ Real.logb 2 ((d * n : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.mul_pos hd hn))
      dsimp [r]; push_cast; linarith
    -- Prove per-client bound
    have hclient : ∀ i : Fin n,
        cellExpect (fun j : Fin d => skCells hd k X s (i, j))
          (fun b => ((enc (X i) b).length : ℝ)) ≤
          (d : ℝ) * (2 + Real.logb 2 (((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4)) +
          (k : ℝ) * Real.logb 2 (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) +
          7 * (Real.logb 2 ((d * n : ℝ)) + 1) := by
      intro i
      let c : Fin d → QCell := fun j => skCells hd k X s (i, j)
      have hc_valid : ∀ j, (c j).valid := fun j => by
        dsimp [c, skCells, kGrid]
        have hcov : ∃ q, kContains (k - 1) (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) q := by
          apply kCovered (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j)
            (Finset.inf'_le (X i) (Finset.mem_univ j)) (k - 1) (by omega)
          unfold kLevel
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ hk1_pos.ne']
          have hxj : X i j ≤ vecMax hd (X i) := Finset.le_sup' (X i) (Finset.mem_univ j)
          linarith [max_sub_min_le_sqrt2_norm hd (X i)]
        have hr := Classical.epsilon_spec hcov
        exact ⟨hr.2.1, hr.2.2.1⟩
      have hcw_nn : ∀ b : Fin d → Bool, 0 ≤ cellWeight c b := fun b =>
        Finset.prod_nonneg fun j _ => cellMass_nn_local (c j) (hc_valid j) (b j)
      have hcw_sum : ∑ b : Fin d → Bool, cellWeight c b = 1 := cellWeight_sum_one c
      -- Split length into (2*r + wH + 1) + histEntropy
      have hlen_le : ∀ b : Fin d → Bool,
          ((enc (X i) b).length : ℝ) ≤
            (2 * r + 1 : ℝ) + (wH : ℝ) + histEntropy (histOf (binVec (X i) b)) := by
        intro b
        let y := binVec (X i) b
        let h : WeakComp k d := ⟨histOf y, histOf_sum y⟩
        have hne : (typeClass h.1).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hwt := clog_typeClass_le hd h hne
        have hlen_eq : (enc (X i) b).length = 2 * r + wH + wT h := by
          simp only [enc, List.length_append, natToBits_length]
          change r + r + wH + wT h = _; omega
        rw [hlen_eq]
        push_cast; linarith
      have hexp_split :
          cellExpect c (fun b => ((enc (X i) b).length : ℝ)) ≤
            (2 * r + 1 : ℝ) + (wH : ℝ) + cellExpect c (fun b => histEntropy (histOf (binVec (X i) b))) := by
        unfold cellExpect
        calc ∑ b : Fin d → Bool, cellWeight c b * ((enc (X i) b).length : ℝ)
            ≤ ∑ b : Fin d → Bool, cellWeight c b *
                ((2 * r + 1 : ℝ) + (wH : ℝ) + histEntropy (histOf (binVec (X i) b))) :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hlen_le b) (hcw_nn b)
          _ = ((2 * r + 1 : ℝ) + (wH : ℝ)) * (∑ b, cellWeight c b) +
                ∑ b, cellWeight c b * histEntropy (histOf (binVec (X i) b)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
              ring
          _ = (2 * r + 1 : ℝ) + (wH : ℝ) +
                ∑ b, cellWeight c b * histEntropy (histOf (binVec (X i) b)) := by
              rw [hcw_sum, mul_one]
      -- Bound E[histEntropy] <= d * (2 + log_2((k-1)^2 / (2d) + 5/4))
      have hent_bd : cellExpect c (fun b => histEntropy (histOf (binVec (X i) b))) ≤
          (d : ℝ) * (2 + Real.logb 2 (((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4)) := by
        by_cases hE0 : vecEnergy (X i) = 0
        · -- Degenerate case X_i = 0: every bin agrees for b with cellWeight c b > 0, so histEntropy = 0
          have hx0 : ∀ j : Fin d, X i j = 0 := fun j => by
            have hle : (X i j) ^ 2 ≤ vecEnergy (X i) :=
              Finset.single_le_sum (f := fun r => (X i r) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            nlinarith
          have hs0 : s i = 0 := by simp [s, hE0]
          have hmin0 : vecMin hd (X i) = 0 := by
            unfold vecMin; apply le_antisymm
            · have := Finset.inf'_le (X i) (Finset.mem_univ ⟨0, hd⟩); rwa [hx0] at this
            · exact Finset.le_inf' _ _ fun j _ => by rw [hx0 j]
          have hterm0 : ∀ b : Fin d → Bool, cellWeight c b * histEntropy (histOf (binVec (X i) b)) = 0 := by
            intro b
            by_cases hb_false : ∀ j : Fin d, b j = false
            · -- All coordinates have identical X i j = 0 and b j = false, so binVec is constant!
              have hconst : ∀ j : Fin d, binVec (X i) b j = binVec (X i) b ⟨0, hd⟩ := fun j => by
                dsimp [binVec]; congr 1
                rw [hx0 j, hx0 ⟨0, hd⟩, hb_false j, hb_false ⟨0, hd⟩]
              set r0 : Fin k := binVec (X i) b ⟨0, hd⟩
              have hent0 : histEntropy (histOf (binVec (X i) b)) = 0 := by
                unfold histEntropy
                refine Finset.sum_eq_zero fun r _ => ?_
                by_cases hrr0 : r = r0
                · subst hrr0
                  have hcard : (histOf (binVec (X i) b) r0).val = d := by
                    simp [histOf, hconst]
                  rw [hcard, div_self hd_pos.ne', Real.logb_one, mul_zero]
                · have hcard : (histOf (binVec (X i) b) r).val = 0 := by
                    simp [histOf, hconst, Ne.symm hrr0]
                  rw [hcard]; simp
              rw [hent0, mul_zero]
            · push Not at hb_false
              obtain ⟨j0, hj0⟩ := hb_false
              have hj0t : b j0 = true := by cases hbj : b j0 <;> simp_all
              have hmass0 : (c j0).mass (b j0) = 0 := by
                rw [hj0t]
                have hwidth0 : (c j0).hi = (c j0).lo := by
                  dsimp [c, skCells, kGrid, kLevel]; rw [hs0]; simp
                simp [QCell.mass, QCell.prob, hwidth0.symm]
              have hcw0 : cellWeight c b = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ j0) hmass0
              rw [hcw0, zero_mul]
          unfold cellExpect
          rw [Finset.sum_eq_zero (fun b _ => hterm0 b)]
          have hlog_nn : 0 ≤ Real.logb 2 (((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4) := by
            apply Real.logb_nonneg (by norm_num)
            have : (0 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) := by positivity
            linarith
          nlinarith
        · -- Non-zero case: s i = sqrt(2) * ||X_i||_2 > 0
          have hE_pos : 0 < vecEnergy (X i) :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hE0)
          have hsi_pos : 0 < s i := by positivity
          have hsi_sq : (s i) ^ 2 = 2 * vecEnergy (X i) := by
            dsimp [s]; rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE_pos.le]
          let a : ℝ := ((k : ℝ) - 1) * vecMin hd (X i)
          let bval : ℝ := s i
          let S_quad : (Fin d → Bool) → ℝ := fun b =>
            (∑ r : Fin k, ((histOf (binVec (X i) b) r).val : ℝ) / (d : ℝ) *
              (a + bval * (r.val : ℝ)) ^ 2) / bval ^ 2 + 1
          -- Step A: Pointwise Gibbs bound for every b
          have hpt : ∀ b : Fin d → Bool,
              histEntropy (histOf (binVec (X i) b)) ≤ (d : ℝ) * (2 + Real.logb 2 (S_quad b)) :=
            fun b => gibbs_histEntropy_bound hd a bval hsi_pos ⟨histOf (binVec (X i) b), histOf_sum _⟩
          -- Step B: Jensen for logb 2 over b
          have hjensen : cellExpect c (fun b => Real.logb 2 (S_quad b)) ≤
              Real.logb 2 (cellExpect c S_quad) := by
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hS_pos_pt : ∀ b : Fin d → Bool, 0 < S_quad b := fun b => by
              dsimp [S_quad]
              have hnn : 0 ≤ (∑ r : Fin k, ((histOf (binVec (X i) b) r).val : ℝ) / (d : ℝ) *
                  (a + bval * (r.val : ℝ)) ^ 2) / bval ^ 2 :=
                div_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)
              linarith
            have hconv := log_jensen (cellWeight c) S_quad hcw_nn hcw_sum hS_pos_pt
            unfold cellExpect
            simp_rw [Real.logb, ← mul_div_assoc]
            rw [← Finset.sum_div]
            exact div_le_div_of_nonneg_right hconv hlog2_pos.le
          -- Step C: Exact quadratic identity ∑_r h_r (a + b r)^2 = (k-1)^2 ∑_j (c j).out (b j)^2
          have hquad_id : ∀ b : Fin d → Bool,
              ∑ r : Fin k, ((histOf (binVec (X i) b) r).val : ℝ) * (a + bval * (r.val : ℝ)) ^ 2 =
                ((k : ℝ) - 1) ^ 2 * ∑ j : Fin d, ((c j).out (b j)) ^ 2 := by
            intro b
            have hterm : ∀ j : Fin d,
                (a + bval * ((binVec (X i) b j).val : ℝ)) ^ 2 =
                  ((k : ℝ) - 1) ^ 2 * ((c j).out (b j)) ^ 2 := fun j => by
              have hcov : ∃ q, kContains (k - 1) (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) q := by
                apply kCovered (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j)
                  (Finset.inf'_le (X i) (Finset.mem_univ j)) (k - 1) (by omega)
                unfold kLevel
                rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ hk1_pos.ne']
                have hxj : X i j ≤ vecMax hd (X i) := Finset.le_sup' (X i) (Finset.mem_univ j)
                linarith [max_sub_min_le_sqrt2_norm hd (X i)]
              have hq_lt := (Classical.epsilon_spec hcov).1
              have hbin_le : kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j) ≤ k - 1 := by
                dsimp only [kBinIdx]; split_ifs <;> omega
              have hval : ((binVec (X i) b j).val : ℝ) =
                  (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j) : ℝ) := by
                dsimp [binVec]; exact_mod_cast min_eq_right hbin_le
              have hout : (c j).out (b j) =
                  vecMin hd (X i) +
                    (kBinIdx k (vecMin hd (X i)) (s i / ((k : ℝ) - 1)) (X i j) (b j) : ℝ) *
                      (s i / ((k : ℝ) - 1)) := by
                dsimp [c, skCells, kGrid, QCell.out, kBinIdx, kLevel]
                cases b j <;> simp [Nat.cast_add, Nat.cast_one]
              rw [hval, hout]
              dsimp [a, bval]
              field_simp [hk1_pos.ne']
            rw [Finset.mul_sum]
            simp_rw [← hterm]
            rw [← Finset.sum_fiberwise_of_maps_to (g := binVec (X i) b) (t := Finset.univ)
              (fun j _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hcongr : ∑ j ∈ Finset.univ.filter (fun j => binVec (X i) b j = r),
                (a + bval * ((binVec (X i) b j).val : ℝ)) ^ 2 =
                ∑ _j ∈ Finset.univ.filter (fun j => binVec (X i) b j = r),
                (a + bval * (r.val : ℝ)) ^ 2 :=
              Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]; rfl
          -- Step D: Expectation of ∑_j ((c j).out (b j))^2 <= ||X_i||^2 (1 + d / (2 (k-1)^2))
          have hY_sq : cellExpect c (fun b => ∑ j : Fin d, ((c j).out (b j)) ^ 2) ≤
              vecEnergy (X i) * (1 + (d : ℝ) / (2 * ((k : ℝ) - 1) ^ 2)) := by
            have hlin : cellExpect c (fun b => ∑ j : Fin d, ((c j).out (b j)) ^ 2) =
                ∑ j : Fin d, cellExpect c (fun b => ((c j).out (b j)) ^ 2) := by
              unfold cellExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            rw [hlin]
            have hmarg_j : ∀ j : Fin d,
                cellExpect c (fun b => ((c j).out (b j)) ^ 2) = (X i j) ^ 2 + (c j).var := fun j => by
              have hfac : cellExpect c (fun b => ∏ r : Fin d, if j = r then ((c j).out (b r)) ^ 2 else 1) =
                  ∏ r : Fin d, ∑ bit : Bool, (c r).mass bit * (if j = r then ((c j).out bit) ^ 2 else 1) := by
                rw [Fintype.prod_sum (fun r bit => (c r).mass bit * (if j = r then ((c j).out bit) ^ 2 else 1))]
                simp only [cellExpect, cellWeight, Finset.prod_mul_distrib]
              simp only [Fintype.prod_ite_eq] at hfac
              rw [hfac, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
              · simp only [↓reduceIte]
                have := cellOut_sq_expect (c j) (hc_valid j)
                simpa [c, skCells, kGrid] using this
              · intro r _ hr
                simp only [ite_eq_right (Ne.symm hr), mul_one, Fintype.sum_bool, QCell.mass,
                  ite_true, Bool.false_eq_true, ite_false]; ring
            simp_rw [hmarg_j, Finset.sum_add_distrib]
            have hvar_bd : ∀ j : Fin d, (c j).var ≤ vecEnergy (X i) / (2 * ((k : ℝ) - 1) ^ 2) := fun j => by
              have hq : (c j).var ≤ ((c j).hi - (c j).lo) ^ 2 / 4 := by
                unfold QCell.var; nlinarith [sq_nonneg ((c j).hi + (c j).lo - 2 * (c j).x)]
              have hw : (c j).hi - (c j).lo = s i / ((k : ℝ) - 1) := by
                dsimp [c, skCells, kGrid]; unfold kLevel; push_cast; ring
              rw [hw, div_pow, hsi_sq] at hq
              linarith [show 2 * vecEnergy (X i) / ((k : ℝ) - 1) ^ 2 / 4 =
                vecEnergy (X i) / (2 * ((k : ℝ) - 1) ^ 2) by field_simp [hk1_pos.ne']; ring]
            calc ∑ j : Fin d, (X i j) ^ 2 + ∑ j : Fin d, (c j).var
                ≤ vecEnergy (X i) + ∑ _j : Fin d, vecEnergy (X i) / (2 * ((k : ℝ) - 1) ^ 2) :=
                  add_le_add le_rfl (Finset.sum_le_sum fun j _ => hvar_bd j)
              _ = vecEnergy (X i) * (1 + (d : ℝ) / (2 * ((k : ℝ) - 1) ^ 2)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
          -- Step E: Expect(S_quad) <= (k-1)^2 / (2d) + 5/4
          have hS_bd : cellExpect c S_quad ≤ ((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4 := by
            have hS_rew : ∀ b : Fin d → Bool,
                S_quad b = (((k : ℝ) - 1) ^ 2 / ((d : ℝ) * bval ^ 2)) *
                  (∑ j : Fin d, ((c j).out (b j)) ^ 2) + 1 := fun b => by
              dsimp [S_quad]
              have h1 : ∑ r : Fin k, ((histOf (binVec (X i) b) r).val : ℝ) / (d : ℝ) *
                    (a + bval * (r.val : ℝ)) ^ 2 =
                  (∑ r : Fin k, ((histOf (binVec (X i) b) r).val : ℝ) *
                    (a + bval * (r.val : ℝ)) ^ 2) / (d : ℝ) := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
              rw [h1, hquad_id b]; ring
            have hlin : cellExpect c S_quad =
                (((k : ℝ) - 1) ^ 2 / ((d : ℝ) * bval ^ 2)) *
                  cellExpect c (fun b => ∑ j : Fin d, ((c j).out (b j)) ^ 2) + 1 := by
              unfold cellExpect
              simp_rw [hS_rew, mul_add, Finset.sum_add_distrib, mul_one, hcw_sum]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hlin]
            calc (((k : ℝ) - 1) ^ 2 / ((d : ℝ) * bval ^ 2)) *
                    cellExpect c (fun b => ∑ j : Fin d, ((c j).out (b j)) ^ 2) + 1
                ≤ (((k : ℝ) - 1) ^ 2 / ((d : ℝ) * bval ^ 2)) *
                    (vecEnergy (X i) * (1 + (d : ℝ) / (2 * ((k : ℝ) - 1) ^ 2))) + 1 := by
                  have := mul_le_mul_of_nonneg_left hY_sq
                    (show 0 ≤ ((k : ℝ) - 1) ^ 2 / ((d : ℝ) * bval ^ 2) by positivity)
                  linarith
              _ = ((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4 := by
                  dsimp [bval]; rw [hsi_sq]
                  field_simp [hd_pos.ne', hE_pos.ne', hk1_pos.ne']
                  ring
          have hS_pos : 0 < cellExpect c S_quad := by
            have hge1 : 1 ≤ cellExpect c S_quad := by
              unfold cellExpect
              rw [← hcw_sum]
              refine Finset.sum_le_sum fun b _ => ?_
              have h1 : 1 ≤ S_quad b := by
                dsimp [S_quad]
                have hnn : 0 ≤ (∑ r : Fin k, ((histOf (binVec (X i) b) r).val : ℝ) / (d : ℝ) *
                    (a + bval * (r.val : ℝ)) ^ 2) / bval ^ 2 :=
                  div_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)
                linarith
              simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (hcw_nn b)
            linarith
          calc cellExpect c (fun b => histEntropy (histOf (binVec (X i) b)))
              ≤ cellExpect c (fun b => (d : ℝ) * (2 + Real.logb 2 (S_quad b))) := by
                unfold cellExpect
                exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (hcw_nn b)
            _ = (d : ℝ) * (2 + cellExpect c (fun b => Real.logb 2 (S_quad b))) := by
                unfold cellExpect
                simp_rw [mul_add, Finset.sum_add_distrib]
                have h2 : ∑ b : Fin d → Bool, cellWeight c b * ((d : ℝ) * 2) = (d : ℝ) * 2 := by
                  rw [← Finset.sum_mul, hcw_sum, one_mul]
                have h3 : ∑ b : Fin d → Bool, cellWeight c b * ((d : ℝ) * Real.logb 2 (S_quad b)) =
                    (d : ℝ) * ∑ b : Fin d → Bool, cellWeight c b * Real.logb 2 (S_quad b) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
                rw [h2, h3]
            _ ≤ (d : ℝ) * (2 + Real.logb 2 (cellExpect c S_quad)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hjensen) hd_pos.le
            _ ≤ (d : ℝ) * (2 + Real.logb 2 (((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4)) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add le_rfl (Real.logb_le_logb_of_le (by norm_num) hS_pos hS_bd)) hd_pos.le
      linarith
    calc ∑ i : Fin n,
          cellExpect (fun j : Fin d => skCells hd k X s (i, j))
            (fun b => ((enc (X i) b).length : ℝ))
        ≤ ∑ _i : Fin n,
            ((d : ℝ) * (2 + Real.logb 2 (((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4)) +
             (k : ℝ) * Real.logb 2 (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) +
             7 * (Real.logb 2 ((d * n : ℝ)) + 1)) :=
          Finset.sum_le_sum fun i _ => hclient i
      _ = (n : ℝ) * ((d : ℝ) * (2 + Real.logb 2 (((k : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) + 5 / 4)) +
            (k : ℝ) * Real.logb 2 (((d + k : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)) +
            7 * (Real.logb 2 ((d * n : ℝ)) + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Section 3: Minimax Communication-MSE Tradeoff (Corollary 1, Lemma 9, Theorem 5, Theorem 1) -/

/-- Simultaneous independent randomized communication protocol (Section 1.2, L80-L126).
Each client i observes X_i and shared public randomness r, and emits a finite-support
randomized self-delimiting (PrefixFree) bitstring message; the central server decodes
only from (r, m_1, ..., m_n). -/
structure IndepProtocol (n d : ℕ) where
  R : Type
  [finR : Fintype R]
  pubProb : R → ℝ
  pubNonneg : ∀ r, 0 ≤ pubProb r
  pubSumOne : ∑ r, pubProb r = 1
  msgSupp : (i : Fin n) → (Fin d → ℝ) → R → Finset (List Bool)
  msgProb : (i : Fin n) → (Fin d → ℝ) → R → List Bool → ℝ
  msgNonneg : ∀ i x r m, 0 ≤ msgProb i x r m
  msgSumOne : ∀ i x r, ∑ m ∈ msgSupp i x r, msgProb i x r m = 1
  msgZeroOut : ∀ i x r m, m ∉ msgSupp i x r → msgProb i x r m = 0
  prefixFree : ∀ (i : Fin n) (r : R),
    PrefixFree { m : List Bool | ∃ x : Fin d → ℝ, vecEnergy x ≤ 1 ∧ m ∈ msgSupp i x r }
  dec : R → (Fin n → List Bool) → Fin d → ℝ

instance {n d : ℕ} (π : IndepProtocol n d) : Fintype π.R := π.finR

noncomputable def protoComm {n d : ℕ} (π : IndepProtocol n d) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ r : π.R, π.pubProb r *
    ∑ m ∈ π.msgSupp i (X i) r, π.msgProb i (X i) r m * (m.length : ℝ)

noncomputable def protoMSE {n d : ℕ} (π : IndepProtocol n d) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ r : π.R, π.pubProb r *
    ∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (X i) r),
      (∏ i : Fin n, π.msgProb i (X i) r (m i)) * vecEnergy (π.dec r m - empMean X)

noncomputable def worstMSE {n d : ℕ} (π : IndepProtocol n d) : ENNReal :=
  ⨆ (X : Fin n → Fin d → ℝ) (_ : ∀ i : Fin n, vecEnergy (X i) ≤ 1),
    ENNReal.ofReal (protoMSE π X)

noncomputable def minimaxMSE (n d : ℕ) (c : ℝ) : ENNReal :=
  ⨅ (π : IndepProtocol n d) (_ : ∀ X : Fin n → Fin d → ℝ,
      (∀ i, vecEnergy (X i) ≤ 1) → protoComm π X ≤ c),
    worstMSE π

/-! #### 3.2 Signed Elias-Gamma PrefixFree Integer Code & Upper Bound (Corollary 1) -/

def eliasGamma (n : ℕ) : List Bool :=
  let k := Nat.log 2 n
  List.replicate k false ++ true :: natToBits k (n - 2 ^ k)

def signedCode (z : ℤ) : List Bool :=
  if z = 0 then [false]
  else true :: decide (0 < z) :: eliasGamma z.natAbs

def vecSignedCode {d : ℕ} (v : Fin d → ℤ) : List Bool :=
  (List.finRange d).flatMap (fun j => signedCode (v j))

private lemma takeWhile_replicate_false_cons_true (k : ℕ) (rest : List Bool) :
    (List.replicate k false ++ true :: rest).takeWhile (fun b => !b) = List.replicate k false := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private lemma eliasGamma_prefix_inj {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (s₁ s₂ : List Bool)
    (heq : eliasGamma n₁ ++ s₁ = eliasGamma n₂ ++ s₂) : n₁ = n₂ ∧ s₁ = s₂ := by
  unfold eliasGamma at heq
  set k₁ := Nat.log 2 n₁
  set k₂ := Nat.log 2 n₂
  simp only [List.append_assoc, List.cons_append] at heq
  have hk : k₁ = k₂ := by
    have htw := congrArg (fun l => (l.takeWhile (fun b => !b)).length) heq
    rw [takeWhile_replicate_false_cons_true, takeWhile_replicate_false_cons_true,
      List.length_replicate, List.length_replicate] at htw
    exact htw
  rw [← hk] at heq
  have hdrop' := congrArg (fun l => (l.drop k₁).tail) heq
  have hdrop_rep : ∀ l : List Bool, (List.replicate k₁ false ++ l).drop k₁ = l := fun l => by
    simp [List.length_replicate]
  rw [hdrop_rep, hdrop_rep] at hdrop'
  simp only [List.tail_cons] at hdrop'
  have htake := congrArg (fun l => l.take k₁) hdrop'
  have hlen1 : (natToBits k₁ (n₁ - 2 ^ k₁)).length = k₁ := natToBits_length k₁ _
  have hlen2 : (natToBits k₁ (n₂ - 2 ^ k₁)).length = k₁ := natToBits_length k₁ _
  rw [List.take_left' hlen1, List.take_left' hlen2] at htake
  have hlt1 : n₁ - 2 ^ k₁ < 2 ^ k₁ := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n₁
    have hge := Nat.pow_log_le_self 2 (by omega : n₁ ≠ 0)
    have : 2 ^ (k₁ + 1) = 2 * 2 ^ k₁ := by ring
    dsimp [k₁] at *; omega
  have hlt2 : n₂ - 2 ^ k₁ < 2 ^ k₁ := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n₂
    have hge := Nat.pow_log_le_self 2 (by omega : n₂ ≠ 0)
    change n₂ < 2 ^ (k₂ + 1) at hlt
    change 2 ^ k₂ ≤ n₂ at hge
    rw [← hk] at hlt hge
    have : 2 ^ (k₁ + 1) = 2 * 2 ^ k₁ := by ring
    omega
  have hsub_eq : n₁ - 2 ^ k₁ = n₂ - 2 ^ k₁ := by
    have := congrArg bitsToNat htake
    rwa [bitsToNat_natToBits k₁ _ hlt1, bitsToNat_natToBits k₁ _ hlt2] at this
  have hge1 : 2 ^ k₁ ≤ n₁ := Nat.pow_log_le_self 2 (by omega)
  have hge2 : 2 ^ k₁ ≤ n₂ := by rw [hk]; exact Nat.pow_log_le_self 2 (by omega)
  have hn : n₁ = n₂ := by omega
  subst hn
  exact ⟨rfl, List.append_cancel_left hdrop'⟩

private lemma signedCode_prefix_inj (z₁ z₂ : ℤ) (s₁ s₂ : List Bool)
    (heq : signedCode z₁ ++ s₁ = signedCode z₂ ++ s₂) : z₁ = z₂ ∧ s₁ = s₂ := by
  unfold signedCode at heq
  by_cases hz1 : z₁ = 0 <;> by_cases hz2 : z₂ = 0
  · subst hz1; subst hz2
    simp only [↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
    exact ⟨rfl, heq⟩
  · simp [hz1, hz2] at heq
  · simp [hz1, hz2] at heq
  · simp only [hz1, hz2, ↓reduceIte, List.cons_append, List.cons.injEq, true_and] at heq
    obtain ⟨hsgn, hrest⟩ := heq
    obtain ⟨habs, hs⟩ := eliasGamma_prefix_inj (by omega) (by omega) s₁ s₂ hrest
    have hz : z₁ = z₂ := by
      have hpos : (0 < z₁) ↔ (0 < z₂) := by
        simpa [decide_eq_decide] using hsgn
      omega
    exact ⟨hz, hs⟩

private lemma flatMap_signedCode_prefix_inj {α : Type*} (l : List α) (v₁ v₂ : α → ℤ)
    (s₁ s₂ : List Bool) (heq : l.flatMap (fun a => signedCode (v₁ a)) ++ s₁ =
      l.flatMap (fun a => signedCode (v₂ a)) ++ s₂) :
    (∀ a ∈ l, v₁ a = v₂ a) ∧ s₁ = s₂ := by
  induction l with
  | nil => simp at heq; exact ⟨fun _ h => by simp at h, heq⟩
  | cons a t ih =>
    simp only [List.flatMap_cons, List.append_assoc] at heq
    obtain ⟨ha, hrest⟩ := signedCode_prefix_inj (v₁ a) (v₂ a) _ _ heq
    obtain ⟨ht, hs⟩ := ih hrest
    refine ⟨fun x hx => ?_, hs⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha
    · exact ht x hxt

private lemma vecSignedCode_prefix_inj {d : ℕ} (v₁ v₂ : Fin d → ℤ) (s₁ s₂ : List Bool)
    (heq : vecSignedCode v₁ ++ s₁ = vecSignedCode v₂ ++ s₂) : v₁ = v₂ ∧ s₁ = s₂ := by
  obtain ⟨hv, hs⟩ := flatMap_signedCode_prefix_inj (List.finRange d) v₁ v₂ s₁ s₂ heq
  exact ⟨funext fun j => hv j (List.mem_finRange j), hs⟩

private lemma vecSignedCode_injective {d : ℕ} : Function.Injective (@vecSignedCode d) := by
  intro v₁ v₂ h
  exact (vecSignedCode_prefix_inj v₁ v₂ [] [] (by simpa using h)).1

private lemma vecSignedCode_prefixFree {d : ℕ} : PrefixFree (Set.range (@vecSignedCode d)) := by
  rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ ⟨t, ht⟩
  obtain ⟨hv, _⟩ := vecSignedCode_prefix_inj v₁ v₂ t [] (by simpa using ht)
  rw [hv]

private lemma signedCode_length_le (z : ℤ) :
    ((signedCode z).length : ℝ) ≤ 3 + Real.logb 2 (1 + (z : ℝ) ^ 2) := by
  unfold signedCode
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte, List.length_cons, eliasGamma, List.length_append,
      List.length_replicate, natToBits_length]
    set k := Nat.log 2 z.natAbs
    have hpow : (2 : ℕ) ^ k ≤ z.natAbs := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ k ≤ (z.natAbs : ℝ) := by exact_mod_cast hpow
    have hsq_nat : (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by simp
    have hsq : (2 : ℝ) ^ (2 * k) ≤ 1 + (z : ℝ) ^ 2 := by
      have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ (z : ℝ) ^ 2 := by
        rw [← hsq_nat]; exact pow_le_pow_left₀ (by positivity) hpow_r 2
      have h2 : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      linarith
    have hlog : (2 * k : ℝ) ≤ Real.logb 2 (1 + (z : ℝ) ^ 2) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      have hcast : (2 : ℝ) ^ (2 * k : ℝ) = (2 : ℝ) ^ (2 * k) := by
        rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      linarith
    push_cast; linarith

private lemma vecSignedCode_length_le {d : ℕ} (v : Fin d → ℤ) :
    ((vecSignedCode v).length : ℝ) ≤ ∑ j : Fin d, (3 + Real.logb 2 (1 + (v j : ℝ) ^ 2)) := by
  have hlen : (vecSignedCode v).length = ∑ j : Fin d, (signedCode (v j)).length := by
    unfold vecSignedCode
    rw [List.length_flatMap, ← Fin.sum_univ_def]
  rw [hlen, Nat.cast_sum]
  exact Finset.sum_le_sum fun j _ => signedCode_length_le (v j)

/-- Zero-bit constant protocol (outputs 0 vector). -/
noncomputable def zeroProto (n d : ℕ) : IndepProtocol n d where
  R := Unit
  pubProb := fun _ => 1
  pubNonneg := fun _ => by norm_num
  pubSumOne := by simp
  msgSupp := fun _ _ _ => {[]}
  msgProb := fun _ _ _ m => if m = [] then 1 else 0
  msgNonneg := fun _ _ _ m => by split_ifs <;> norm_num
  msgSumOne := fun _ _ _ => by simp
  msgZeroOut := fun _ _ _ m hm => by simp at hm; simp [hm]
  prefixFree := fun _ _ a ha b hb _ => by
    rcases ha with ⟨_, _, ha'⟩; rcases hb with ⟨_, _, hb'⟩
    simp at ha' hb'; rw [ha', hb']
  dec := fun _ _ _ => 0

private lemma zeroProto_comm {n d : ℕ} (X : Fin n → Fin d → ℝ) :
    protoComm (zeroProto n d) X = 0 := by
  simp [protoComm, zeroProto]

private lemma zeroProto_mse_le {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ)
    (hX : ∀ i, vecEnergy (X i) ≤ 1) :
    protoMSE (zeroProto n d) X ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : Fintype.piFinset (fun _ : Fin n => ({[]} : Finset (List Bool))) = {fun _ => []} := by
    ext m; simp [funext_iff]
  have hmse : protoMSE (zeroProto n d) X = vecEnergy (empMean X) := by
    unfold protoMSE
    have hinner : ∀ r : (zeroProto n d).R,
        ∑ m ∈ Fintype.piFinset (fun i : Fin n => (zeroProto n d).msgSupp i (X i) r),
          (∏ i : Fin n, (zeroProto n d).msgProb i (X i) r (m i)) *
            vecEnergy ((zeroProto n d).dec r m - empMean X) = vecEnergy (empMean X) := fun r => by
      dsimp [zeroProto]; rw [hpi]; simp [vecEnergy]
    simp_rw [hinner, ← Finset.sum_mul, (zeroProto n d).pubSumOne, one_mul]
  rw [hmse]
  have hcs : ∀ j : Fin d, (empMean X j) ^ 2 ≤ (∑ i : Fin n, (X i j) ^ 2) / (n : ℝ) := fun j => by
    unfold empMean
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    have hsq : (∑ i : Fin n, X i j) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (X i j) ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin n, ∑ k : Fin n, (X i j - X k j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : Fin n, ∑ k : Fin n, (X i j - X k j) ^ 2 =
          2 * ((n : ℝ) * ∑ i : Fin n, (X i j) ^ 2 - (∑ i : Fin n, X i j) ^ 2) := by
        have ht : ∀ i k : Fin n, (X i j - X k j) ^ 2 = (X i j) ^ 2 - 2 * (X i j * X k j) + (X k j) ^ 2 :=
          fun _ _ => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]; ring
      linarith
    nlinarith
  calc vecEnergy (empMean X)
      ≤ ∑ j : Fin d, (∑ i : Fin n, (X i j) ^ 2) / (n : ℝ) := Finset.sum_le_sum fun j _ => hcs j
    _ = (∑ i : Fin n, vecEnergy (X i)) / (n : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm]; rfl
    _ ≤ (∑ _i : Fin n, (1 : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hX i) hn_pos.le
    _ = 1 := by simp [hn_pos.ne']

-- Cell rounding on uniform grid 1/m (used in svkSphereProto)
noncomputable def gridProb (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) * x - (Int.floor ((m : ℝ) * x) : ℝ)

noncomputable def gridMass (m : ℕ) (x : ℝ) (b : Bool) : ℝ :=
  if b then gridProb m x else 1 - gridProb m x

noncomputable def gridInt (m : ℕ) (x : ℝ) (b : Bool) : ℤ :=
  if b then Int.floor ((m : ℝ) * x) + 1 else Int.floor ((m : ℝ) * x)

noncomputable def gridWeight {d : ℕ} (m : ℕ) (x : Fin d → ℝ) (b : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, gridMass m (x j) (b j)

private lemma gridProb_mem (m : ℕ) (x : ℝ) : 0 ≤ gridProb m x ∧ gridProb m x ≤ 1 := by
  unfold gridProb
  constructor
  · linarith [Int.floor_le ((m : ℝ) * x)]
  · linarith [Int.lt_floor_add_one ((m : ℝ) * x)]

private lemma gridMass_nn (m : ℕ) (x : ℝ) (b : Bool) : 0 ≤ gridMass m x b := by
  have hp := gridProb_mem m x
  cases b <;> simp [gridMass] <;> linarith

private lemma gridMass_sum (m : ℕ) (x : ℝ) : ∑ b : Bool, gridMass m x b = 1 := by
  simp [gridMass]

private lemma gridOut_mean (m : ℕ) (hm : 0 < m) (x : ℝ) :
    ∑ b : Bool, gridMass m x b * ((gridInt m x b : ℝ) / (m : ℝ)) = x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  simp only [Fintype.sum_bool, gridMass, gridInt, gridProb, ite_true, Bool.false_eq_true, ite_false,
    Int.cast_add, Int.cast_one]
  field_simp [hm0]; ring

private lemma gridOut_var (m : ℕ) (hm : 0 < m) (x : ℝ) :
    ∑ b : Bool, gridMass m x b * ((gridInt m x b : ℝ) / (m : ℝ) - x) ^ 2 ≤ 1 / (4 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : ∑ b : Bool, gridMass m x b * ((gridInt m x b : ℝ) / (m : ℝ) - x) ^ 2 =
      gridProb m x * (1 - gridProb m x) / (m : ℝ) ^ 2 := by
    simp only [Fintype.sum_bool, gridMass, gridInt, gridProb, ite_true, Bool.false_eq_true, ite_false,
      Int.cast_add, Int.cast_one]
    field_simp [hm_pos.ne']; ring
  rw [h1]
  have hp : gridProb m x * (1 - gridProb m x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * gridProb m x - 1)]
  calc gridProb m x * (1 - gridProb m x) / (m : ℝ) ^ 2
      ≤ (1 / 4) / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hp (sq_nonneg _)
    _ = 1 / (4 * (m : ℝ) ^ 2) := by ring

private lemma gridInt_sq_expect (m : ℕ) (hm : 0 < m) (x : ℝ) :
    ∑ b : Bool, gridMass m x b * ((gridInt m x b : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 * x ^ 2 + 1 / 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : ∑ b : Bool, gridMass m x b * ((gridInt m x b : ℝ)) ^ 2 =
      (m : ℝ) ^ 2 * x ^ 2 + gridProb m x * (1 - gridProb m x) := by
    simp only [Fintype.sum_bool, gridMass, gridInt, gridProb, ite_true, Bool.false_eq_true, ite_false,
      Int.cast_add, Int.cast_one]
    ring
  rw [h1]
  nlinarith [sq_nonneg (2 * gridProb m x - 1)]

private lemma gridInt_injective {d : ℕ} (m : ℕ) (x : Fin d → ℝ) :
    Function.Injective (fun b : Fin d → Bool => fun j => gridInt m (x j) (b j)) := by
  intro b₁ b₂ h
  funext j
  have hj := congrFun h j
  dsimp [gridInt] at hj
  cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp_all

-- Sample mass helper lemmas (identical to part1, self-contained here)
private lemma sampleMass_nn {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    0 ≤ sampleMass p S := by
  unfold sampleMass; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sampleMass_sum_one (n : ℕ) (p : ℝ) :
    ∑ S : Finset (Fin n), sampleMass p S = 1 := by
  have h1 : (∏ _i ∈ (Finset.univ : Finset (Fin n)), (p + (1 - p))) = 1 := by simp
  rw [Finset.prod_add] at h1
  rw [← h1]
  have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold sampleMass
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]

private lemma sampleMass_mem {n : ℕ} (p : ℝ) (i : Fin n) :
    ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) = p := by
  have h1 : ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) =
      ∏ r : Fin n, (p + (if r = i then (0 : ℝ) else 1 - p)) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold sampleMass
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, mul_one]
      have h2 : ∏ r ∈ Finset.univ \ S, (if r = i then (0 : ℝ) else 1 - p) = (1 - p) ^ (n - S.card) := by
        have : ∀ r ∈ Finset.univ \ S, (if r = i then (0 : ℝ) else 1 - p) = 1 - p := fun r hr => by
          have hne : r ≠ i := fun he => (Finset.mem_sdiff.mp hr).2 (he ▸ hi)
          simp [hne]
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, h2]
    · simp only [hi, ↓reduceIte, mul_zero]
      have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.prod_eq_zero hi_mem (by simp), mul_zero]
  rw [h1, Finset.prod_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sampleMass_both {n : ℕ} (p : ℝ) (i k : Fin n) (hik : i ≠ k) :
    ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) *
      (if k ∈ S then (1 : ℝ) else 0) = p ^ 2 := by
  have h1 : ∑ S : Finset (Fin n), sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) *
      (if k ∈ S then (1 : ℝ) else 0) =
      ∏ r : Fin n, (p + (if r = i ∨ r = k then (0 : ℝ) else 1 - p)) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold sampleMass
    by_cases hi : i ∈ S <;> by_cases hk : k ∈ S
    · simp only [hi, hk, ↓reduceIte, mul_one]
      have h2 : ∏ r ∈ Finset.univ \ S, (if r = i ∨ r = k then (0 : ℝ) else 1 - p) =
          (1 - p) ^ (n - S.card) := by
        have : ∀ r ∈ Finset.univ \ S, (if r = i ∨ r = k then (0 : ℝ) else 1 - p) = 1 - p := fun r hr => by
          have hni : r ≠ i := fun he => (Finset.mem_sdiff.mp hr).2 (he ▸ hi)
          have hnk : r ≠ k := fun he => (Finset.mem_sdiff.mp hr).2 (he ▸ hk)
          simp [hni, hnk]
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, h2]
    · simp only [hi, hk, ↓reduceIte, mul_zero]
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩) (by simp), mul_zero]
    · simp only [hi, hk, ↓reduceIte, mul_zero, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩) (by simp), mul_zero]
    · simp only [hi, hk, ↓reduceIte, mul_zero]
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩) (by simp), mul_zero]
  rw [h1]
  have hpair : ∏ r : Fin n, (p + (if r = i ∨ r = k then (0 : ℝ) else 1 - p)) =
      ∏ r ∈ ({i, k} : Finset (Fin n)), (p + (if r = i ∨ r = k then (0 : ℝ) else 1 - p)) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
    have hni : r ≠ i := fun h => hr (Finset.mem_insert.mpr (Or.inl h))
    have hnk : r ≠ k := fun h => hr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    simp [hni, hnk]
  rw [hpair, Finset.prod_pair hik]; simp [sq]

/-- Zero-header Elias-gamma quantized + client-sampled protocol on the unit ball S^d. -/
noncomputable def svkSphereProto (n d : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IndepProtocol n d :=
  let m : ℕ := Nat.ceil (Real.sqrt (d : ℝ))
  let encB : (Fin d → ℝ) → (Fin d → Bool) → List Bool :=
    fun x b => vecSignedCode (fun j => gridInt m (x j) (b j))
  { R := Finset (Fin n)
    pubProb := sampleMass p
    pubNonneg := sampleMass_nn hp0.le hp1
    pubSumOne := sampleMass_sum_one n p
    msgSupp := fun i x S =>
      if i ∈ S then Finset.univ.image (encB x) else {[]}
    msgProb := fun i x S bs =>
      if i ∈ S then
        ∑ b : Fin d → Bool, if encB x b = bs then gridWeight m x b else 0
      else if bs = [] then 1 else 0
    msgNonneg := fun i x S bs => by
      split_ifs
      · exact Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact Finset.prod_nonneg fun j _ => gridMass_nn m (x j) (b j)
          · exact le_rfl
      · norm_num
      · norm_num
    msgSumOne := fun i x S => by
      split_ifs
      · have hinj : Function.Injective (encB x) :=
          vecSignedCode_injective.comp (gridInt_injective m x)
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        have hterm : ∀ b : Fin d → Bool,
            (∑ b' : Fin d → Bool, if encB x b' = encB x b then gridWeight m x b' else 0) =
              gridWeight m x b := fun b => by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hinj.ne hb']
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hterm]
        unfold gridWeight
        rw [← Fintype.prod_sum (fun j b => gridMass m (x j) b)]
        exact Finset.prod_eq_one fun j _ => gridMass_sum m (x j)
      · simp
    msgZeroOut := fun i x S bs hbs => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hbs ⊢
        exact Finset.sum_eq_zero fun b _ => by simp [hbs b]
      · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hbs ⊢
        simp [hbs]
    prefixFree := fun i S => by
      by_cases hi : i ∈ S
      · rintro a ⟨x₁, _, ha⟩ b ⟨x₂, _, hb⟩ hab
        simp only [hi, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
        obtain ⟨b₁, rfl⟩ := ha; obtain ⟨b₂, rfl⟩ := hb
        exact vecSignedCode_prefixFree _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hab
      · rintro a ⟨_, _, ha⟩ b ⟨_, _, hb⟩ _
        simp only [hi, ↓reduceIte, Finset.mem_singleton] at ha hb
        rw [ha, hb]
    dec := fun S msgs j =>
      (∑ i ∈ S, ((Function.invFun (@vecSignedCode d) (msgs i) j : ℤ) : ℝ) / (m : ℝ)) / ((n : ℝ) * p) }

private lemma svkSphereProto_comm_le {n d : ℕ} (hd : 0 < d) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i, vecEnergy (X i) ≤ 1) :
    protoComm (svkSphereProto n d p hp0 hp1) X ≤ 6 * (n : ℝ) * (d : ℝ) * p := by
  let m : ℕ := Nat.ceil (Real.sqrt (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    exact Nat.ceil_pos.mpr this
  have hm_sq_le : (m : ℝ) ^ 2 ≤ 4 * (d : ℝ) := by
    have h1 : (m : ℝ) < Real.sqrt (d : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h2 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hd_pos.le]; norm_num; exact_mod_cast hd
    have h3 : (m : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by linarith
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg m) h3 2
    rw [mul_pow, Real.sq_sqrt hd_pos.le] at h4
    linarith
  -- Per-client sampled expected bit length <= 6 * d
  have hclient : ∀ i : Fin n,
      ∑ b : Fin d → Bool, gridWeight m (X i) b *
        ((vecSignedCode (fun j => gridInt m (X i j) (b j))).length : ℝ) ≤ 6 * (d : ℝ) := by
    intro i
    have hgw_nn : ∀ b : Fin d → Bool, 0 ≤ gridWeight m (X i) b := fun b =>
      Finset.prod_nonneg fun j _ => gridMass_nn m (X i j) (b j)
    have hgw_sum : ∑ b : Fin d → Bool, gridWeight m (X i) b = 1 := by
      unfold gridWeight
      rw [← Fintype.prod_sum (fun j b => gridMass m (X i j) b)]
      exact Finset.prod_eq_one fun j _ => gridMass_sum m (X i j)
    have hmarg : ∀ (j : Fin d) (g : Bool → ℝ),
        ∑ b : Fin d → Bool, gridWeight m (X i) b * g (b j) =
          ∑ bit : Bool, gridMass m (X i j) bit * g bit := fun j g => by
      have hfac : ∑ b : Fin d → Bool, gridWeight m (X i) b * (∏ r : Fin d, if j = r then g (b r) else 1) =
          ∏ r : Fin d, ∑ bit : Bool, gridMass m (X i r) bit * (if j = r then g bit else 1) := by
        rw [Fintype.prod_sum (fun r bit => gridMass m (X i r) bit * (if j = r then g bit else 1))]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold gridWeight; rw [Finset.prod_mul_distrib]
      simp only [Fintype.prod_ite_eq] at hfac
      rw [hfac, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro r _ hr
        simp only [ite_eq_right (Ne.symm hr), mul_one]
        exact gridMass_sum m (X i r)
    -- Use length <= sum_j (3 + log_2(1 + z_j^2)) and Jensen over (j, b)
    let w : Fin d × (Fin d → Bool) → ℝ := fun u => gridWeight m (X i) u.2 / (d : ℝ)
    let f : Fin d × (Fin d → Bool) → ℝ := fun u => 1 + ((gridInt m (X i u.1) (u.2 u.1) : ℝ)) ^ 2
    have hw_nn : ∀ u, 0 ≤ w u := fun u => div_nonneg (hgw_nn u.2) hd_pos.le
    have hw_sum : ∑ u : Fin d × (Fin d → Bool), w u = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [w, ← Finset.sum_div, hgw_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hd_pos.ne']
    have hf_pos : ∀ u, 0 < f u := fun u => by dsimp [f]; positivity
    have hj := log_jensen w f hw_nn hw_sum hf_pos
    have havg_f : ∑ u : Fin d × (Fin d → Bool), w u * f u ≤ 8 := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ j : Fin d,
          ∑ b : Fin d → Bool, w (j, b) * f (j, b) ≤
            (1 + (m : ℝ) ^ 2 * (X i j) ^ 2 + 1 / 4) / (d : ℝ) := fun j => by
        have h1 : ∑ b : Fin d → Bool, w (j, b) * f (j, b) =
            (1 + ∑ b : Fin d → Bool, gridWeight m (X i) b * ((gridInt m (X i j) (b j) : ℝ)) ^ 2) / (d : ℝ) := by
          dsimp only [w, f]
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_add, mul_one, Finset.sum_add_distrib, hgw_sum]
        rw [h1, hmarg j (fun bit => ((gridInt m (X i j) bit : ℝ)) ^ 2)]
        exact div_le_div_of_nonneg_right (by linarith [gridInt_sq_expect m hm_pos (X i j)]) hd_pos.le
      calc ∑ j : Fin d, ∑ b : Fin d → Bool, w (j, b) * f (j, b)
          ≤ ∑ j : Fin d, (1 + (m : ℝ) ^ 2 * (X i j) ^ 2 + 1 / 4) / (d : ℝ) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ((d : ℝ) * (5 / 4) + (m : ℝ) ^ 2 * vecEnergy (X i)) / (d : ℝ) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            unfold vecEnergy; ring
        _ ≤ ((d : ℝ) * (5 / 4) + 4 * (d : ℝ) * 1) / (d : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hd_pos.le
            have hE := mul_le_mul hm_sq_le (hX i) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            linarith
        _ ≤ 8 := by rw [div_le_iff₀ hd_pos]; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_bd : ∑ u : Fin d × (Fin d → Bool), w u * Real.logb 2 (f u) ≤ 3 := by
      have h1 : ∑ u, w u * Real.logb 2 (f u) = (∑ u, w u * Real.log (f u)) / Real.log 2 := by
        simp_rw [Real.logb, ← mul_div_assoc]; rw [← Finset.sum_div]
      rw [h1, div_le_iff₀ hlog2_pos]
      have hμ_pos : 0 < ∑ u, w u * f u := by
        have hge : 1 ≤ ∑ u, w u * f u := by
          rw [← hw_sum]
          exact Finset.sum_le_sum fun u _ => by
            have h1 : 1 ≤ f u := by dsimp [f]; nlinarith [sq_nonneg (gridInt m (X i u.1) (u.2 u.1) : ℝ)]
            simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (hw_nn u)
        linarith
      calc ∑ u, w u * Real.log (f u)
          ≤ Real.log (∑ u, w u * f u) := hj
        _ ≤ Real.log 8 := Real.log_le_log hμ_pos havg_f
        _ = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    calc ∑ b : Fin d → Bool, gridWeight m (X i) b *
            ((vecSignedCode (fun j => gridInt m (X i j) (b j))).length : ℝ)
        ≤ ∑ b : Fin d → Bool, gridWeight m (X i) b *
            ∑ j : Fin d, (3 + Real.logb 2 (1 + ((gridInt m (X i j) (b j) : ℝ)) ^ 2)) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (vecSignedCode_length_le _) (hgw_nn b)
      _ = 3 * (d : ℝ) + (d : ℝ) * ∑ u : Fin d × (Fin d → Bool), w u * Real.logb 2 (f u) := by
          have hlhs : ∑ b : Fin d → Bool, gridWeight m (X i) b *
              ∑ j : Fin d, (3 + Real.logb 2 (1 + ((gridInt m (X i j) (b j) : ℝ)) ^ 2)) =
              (∑ j : Fin d, ∑ b : Fin d → Bool, gridWeight m (X i) b * 3) +
              (∑ j : Fin d, ∑ b : Fin d → Bool, gridWeight m (X i) b * Real.logb 2 (1 + ((gridInt m (X i j) (b j) : ℝ)) ^ 2)) := by
            simp_rw [Finset.mul_sum, mul_add]
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_add_distrib]
          have h3 : ∑ j : Fin d, ∑ b : Fin d → Bool, gridWeight m (X i) b * 3 = 3 * (d : ℝ) := by
            simp_rw [← Finset.sum_mul, hgw_sum]
            simp; ring
          have hL : (d : ℝ) * ∑ u : Fin d × (Fin d → Bool), w u * Real.logb 2 (f u) =
              ∑ j : Fin d, ∑ b : Fin d → Bool, gridWeight m (X i) b * Real.logb 2 (1 + ((gridInt m (X i j) (b j) : ℝ)) ^ 2) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            dsimp [w, f]; field_simp [hd_pos.ne']
          rw [hlhs, h3, ← hL]
      _ ≤ 3 * (d : ℝ) + (d : ℝ) * 3 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_bd hd_pos.le)
      _ = 6 * (d : ℝ) := by ring
  -- Sum over S and i
  unfold protoComm
  have hinner : ∀ (i : Fin n) (S : Finset (Fin n)),
      ∑ bs ∈ (svkSphereProto n d p hp0 hp1).msgSupp i (X i) S,
        (svkSphereProto n d p hp0 hp1).msgProb i (X i) S bs * (bs.length : ℝ) ≤
      (if i ∈ S then (1 : ℝ) else 0) * (6 * (d : ℝ)) := fun i S => by
    dsimp only [svkSphereProto]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, one_mul]
      have hinj : Function.Injective (fun b : Fin d → Bool => vecSignedCode (fun j => gridInt m (X i j) (b j))) :=
        vecSignedCode_injective.comp (gridInt_injective m (X i))
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have hterm : ∀ b : Fin d → Bool,
          (∑ b' : Fin d → Bool, if vecSignedCode (fun j => gridInt m (X i j) (b' j)) =
              vecSignedCode (fun j => gridInt m (X i j) (b j)) then gridWeight m (X i) b' else 0) =
            gridWeight m (X i) b := fun b => by
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hinj.ne hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      change ∑ b : Fin d → Bool,
          (∑ b' : Fin d → Bool, if vecSignedCode (fun j => gridInt m (X i j) (b' j)) =
              vecSignedCode (fun j => gridInt m (X i j) (b j)) then gridWeight m (X i) b' else 0) *
            ((vecSignedCode (fun j => gridInt m (X i j) (b j))).length : ℝ) ≤ 6 * (d : ℝ)
      simp_rw [hterm]
      exact hclient i
    · simp only [hi, ↓reduceIte, zero_mul, Finset.sum_singleton, List.length_nil,
        Nat.cast_zero, mul_zero, le_rfl]
  calc ∑ i : Fin n, ∑ S : Finset (Fin n), sampleMass p S *
          ∑ bs ∈ (svkSphereProto n d p hp0 hp1).msgSupp i (X i) S,
            (svkSphereProto n d p hp0 hp1).msgProb i (X i) S bs * (bs.length : ℝ)
      ≤ ∑ i : Fin n, ∑ S : Finset (Fin n), sampleMass p S * ((if i ∈ S then (1 : ℝ) else 0) * (6 * (d : ℝ))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hinner i S) (sampleMass_nn hp0.le hp1 S)
    _ = 6 * (n : ℝ) * (d : ℝ) * p := by
        have hi_eq : ∀ i : Fin n, ∑ S : Finset (Fin n), sampleMass p S * ((if i ∈ S then (1 : ℝ) else 0) * (6 * (d : ℝ))) =
            p * (6 * (d : ℝ)) := fun i => by
          simp_rw [← mul_assoc, ← Finset.sum_mul, sampleMass_mem p i]
        simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma sampling_var_identity {n d : ℕ} (hn : 0 < n) (p : ℝ) (hp0 : 0 < p)
    (X : Fin n → Fin d → ℝ) :
    ∑ S : Finset (Fin n), sampleMass p S *
      vecEnergy ((fun j => (∑ i ∈ S, X i j) / ((n : ℝ) * p)) - empMean X) =
      ((1 - p) / ((n : ℝ) ^ 2 * p)) * ∑ i : Fin n, vecEnergy (X i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold vecEnergy
  have hdist_S : ∀ S : Finset (Fin n), sampleMass p S *
      ∑ j : Fin d, ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2 =
      ∑ j : Fin d, sampleMass p S * ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2 :=
    fun S => Finset.mul_sum _ _ _
  simp_rw [Pi.sub_apply, hdist_S]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  have hdist_i : ∀ i : Fin n, ((1 - p) / ((n : ℝ) ^ 2 * p)) * ∑ j : Fin d, (X i j) ^ 2 =
      ∑ j : Fin d, ((1 - p) / ((n : ℝ) ^ 2 * p)) * (X i j) ^ 2 := fun i => Finset.mul_sum _ _ _
  simp_rw [hdist_i]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have hrew : ∀ S : Finset (Fin n),
      ((∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j) ^ 2 =
      (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, (((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j)) ^ 2 := fun S => by
    have h1 : (∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j =
        (1 / (n : ℝ)) * ∑ i : Fin n, ((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
        ← Finset.sum_div, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      unfold empMean; field_simp [hn_pos.ne', hp0.ne']
    rw [h1, mul_pow, one_div, inv_pow, one_div]
  simp_rw [hrew, ← mul_assoc, mul_comm (sampleMass p _), mul_assoc, ← Finset.mul_sum]
  have hvar_j : ∑ S : Finset (Fin n), sampleMass p S *
      (∑ i : Fin n, (((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j)) ^ 2 =
      ((1 - p) / p) * ∑ i : Fin n, (X i j) ^ 2 := by
    let a : Finset (Fin n) → Fin n → ℝ := fun S i => ((if i ∈ S then (1 : ℝ) else 0) / p - 1) * X i j
    change ∑ S : Finset (Fin n), sampleMass p S * (∑ i : Fin n, a S i) ^ 2 = _
    have hexp : ∀ S : Finset (Fin n), sampleMass p S * (∑ i : Fin n, a S i) ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, sampleMass p S * (a S i * a S k) := fun S => by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have hterm : ∀ S : Finset (Fin n),
          sampleMass p S * (a S i * a S i) =
          (X i j * X i j) * (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) * ((1 / p ^ 2) - 2 / p) +
            sampleMass p S) := fun S => by
        dsimp [a]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]; field_simp [hp0.ne']; ring
        · simp only [hi, ↓reduceIte]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [sampleMass_mem p i, sampleMass_sum_one n p]; field_simp [hp0.ne']; ring
    · intro k _ hki
      have hterm : ∀ S : Finset (Fin n),
          sampleMass p S * (a S i * a S k) =
          (X i j * X k j) *
            ((1 / p ^ 2) * (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0) * (if k ∈ S then (1 : ℝ) else 0)) -
             (1 / p) * (sampleMass p S * (if i ∈ S then (1 : ℝ) else 0)) -
             (1 / p) * (sampleMass p S * (if k ∈ S then (1 : ℝ) else 0)) +
             sampleMass p S) := fun S => by dsimp [a]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sampleMass_both p i k (Ne.symm hki), sampleMass_mem p i, sampleMass_mem p k, sampleMass_sum_one n p]
      field_simp [hp0.ne']; ring
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hvar_j]; field_simp [hn_pos.ne', hp0.ne']

private lemma svkSphere_fixedS_mse_le {n d : ℕ} (_hd : 0 < d) (m : ℕ) (hm_pos : 0 < m)
    (hd_le_msq : (d : ℝ) ≤ (m : ℝ) ^ 2) (p : ℝ)
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin n)) :
    let estB : (i : Fin n) → (Fin d → Bool) → Fin d → ℝ :=
      fun i b j => ((gridInt m (X i j) (b j) : ℝ)) / (m : ℝ)
    ∑ B : Fin n → Fin d → Bool, (∏ i : Fin n, gridWeight m (X i) (B i)) *
      vecEnergy ((fun j => (∑ i ∈ S, estB i (B i) j) / ((n : ℝ) * p)) - empMean X) ≤
    vecEnergy ((fun j => (∑ i ∈ S, X i j) / ((n : ℝ) * p)) - empMean X) +
      (S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2) := by
  dsimp only
  let estB : (i : Fin n) → (Fin d → Bool) → Fin d → ℝ :=
    fun i b j => ((gridInt m (X i j) (b j) : ℝ)) / (m : ℝ)
  let errB : (i : Fin n) → (Fin d → Bool) → Fin d → ℝ := fun i b j => estB i b j - X i j
  have hgw_sum : ∀ i : Fin n, ∑ b : Fin d → Bool, gridWeight m (X i) b = 1 := fun i => by
    unfold gridWeight
    rw [← Fintype.prod_sum (fun j b => gridMass m (X i j) b)]
    exact Finset.prod_eq_one fun j _ => gridMass_sum m (X i j)
  have herr_zero : ∀ i j, ∑ b : Fin d → Bool, gridWeight m (X i) b * errB i b j = 0 := fun i j => by
    have hfac : ∑ b : Fin d → Bool, gridWeight m (X i) b * (∏ r : Fin d, if j = r then errB i b r else 1) =
        ∏ r : Fin d, ∑ bit : Bool, gridMass m (X i r) bit * (if j = r then ((gridInt m (X i r) bit : ℝ) / (m : ℝ) - X i r) else 1) := by
      rw [Fintype.prod_sum (fun r bit => gridMass m (X i r) bit * (if j = r then ((gridInt m (X i r) bit : ℝ) / (m : ℝ) - X i r) else 1))]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold gridWeight; rw [Finset.prod_mul_distrib]
    simp only [Fintype.prod_ite_eq] at hfac
    rw [hfac, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, gridMass_sum,
        one_mul, gridOut_mean m hm_pos, sub_self]
    · intro r _ hr; simp only [ite_eq_right (Ne.symm hr), mul_one]; exact gridMass_sum m (X i r)
  have herr_var_le : ∀ i j, ∑ b : Fin d → Bool, gridWeight m (X i) b * (errB i b j) ^ 2 ≤ 1 / (4 * (m : ℝ) ^ 2) := fun i j => by
    have hfac : ∑ b : Fin d → Bool, gridWeight m (X i) b * (∏ r : Fin d, if j = r then (errB i b r) ^ 2 else 1) =
        ∏ r : Fin d, ∑ bit : Bool, gridMass m (X i r) bit * (if j = r then ((gridInt m (X i r) bit : ℝ) / (m : ℝ) - X i r) ^ 2 else 1) := by
      rw [Fintype.prod_sum (fun r bit => gridMass m (X i r) bit * (if j = r then ((gridInt m (X i r) bit : ℝ) / (m : ℝ) - X i r) ^ 2 else 1))]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold gridWeight; rw [Finset.prod_mul_distrib]
    simp only [Fintype.prod_ite_eq] at hfac
    rw [hfac, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simpa only [↓reduceIte] using gridOut_var m hm_pos (X i j)
    · intro r _ hr; simp only [ite_eq_right (Ne.symm hr), mul_one]; exact gridMass_sum m (X i r)
  have hprod_sum : ∀ (f : Fin n → (Fin d → Bool) → ℝ),
      ∑ B : Fin n → Fin d → Bool, (∏ i, gridWeight m (X i) (B i)) * (∏ i, f i (B i)) =
        ∏ i : Fin n, ∑ b : Fin d → Bool, gridWeight m (X i) b * f i b := fun f => by
    rw [Fintype.prod_sum (fun i b => gridWeight m (X i) b * f i b)]
    refine Finset.sum_congr rfl fun B _ => by rw [Finset.prod_mul_distrib]
  have hprob_tot : ∑ B : Fin n → Fin d → Bool, ∏ i, gridWeight m (X i) (B i) = 1 := by
    have := hprod_sum (fun _ _ => (1 : ℝ))
    simp [hgw_sum] at this; exact this
  have hmarg_B : ∀ (a : Fin n) (g : (Fin d → Bool) → ℝ),
      ∑ B : Fin n → Fin d → Bool, (∏ i, gridWeight m (X i) (B i)) * g (B a) =
        ∑ b : Fin d → Bool, gridWeight m (X a) b * g b := fun a g => by
    have h1 := hprod_sum (fun i b => if a = i then g b else 1)
    simp only [Fintype.prod_ite_eq] at h1
    rw [h1, Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
    · simp
    · intro i _ hi; simp [Ne.symm hi, hgw_sum i]
  have hcross_B : ∀ (a c : Fin n), a ≠ c → ∀ (ga gc : (Fin d → Bool) → ℝ),
      ∑ B : Fin n → Fin d → Bool, (∏ i, gridWeight m (X i) (B i)) * (ga (B a) * gc (B c)) =
        (∑ b, gridWeight m (X a) b * ga b) * (∑ b, gridWeight m (X c) b * gc b) := fun a c hac ga gc => by
    have h1 := hprod_sum (fun i b => (if a = i then ga b else 1) * (if c = i then gc b else 1))
    simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq] at h1
    rw [h1]
    rw [← Finset.prod_subset (Finset.subset_univ ({a, c} : Finset (Fin n)))]
    · rw [Finset.prod_pair hac]; simp [hac, Ne.symm hac]
    · intro i _ hi
      have ha : a ≠ i := fun h => hi (Finset.mem_insert.mpr (Or.inl h.symm))
      have hc : c ≠ i := fun h => hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))
      simp [ha, hc, hgw_sum i]
  unfold vecEnergy
  let W : (Fin n → Fin d → Bool) → ℝ := fun B => ∏ i : Fin n, gridWeight m (X i) (B i)
  let c0 : Fin d → ℝ := fun j => (∑ i ∈ S, X i j) / ((n : ℝ) * p) - empMean X j
  let eS : (Fin n → Fin d → Bool) → Fin d → ℝ := fun B j => (∑ i ∈ S, errB i (B i) j) / ((n : ℝ) * p)
  have hdecomp : ∀ (B : Fin n → Fin d → Bool) (j : Fin d),
      ((∑ i ∈ S, estB i (B i) j) / ((n : ℝ) * p) - empMean X j) ^ 2 =
      (c0 j) ^ 2 + 2 * c0 j * eS B j + (eS B j) ^ 2 := fun B j => by
    dsimp [c0, eS]
    have hs : ∑ i ∈ S, estB i (B i) j = (∑ i ∈ S, X i j) + ∑ i ∈ S, errB i (B i) j := by
      simp [errB, Finset.sum_sub_distrib]
    rw [hs, add_div]; ring
  change ∑ B, W B * ∑ j : Fin d, ((∑ i ∈ S, estB i (B i) j) / ((n : ℝ) * p) - empMean X j) ^ 2 ≤
    (∑ j : Fin d, (c0 j) ^ 2) + (S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2)
  simp_rw [hdecomp, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ B, W B * ∑ j : Fin d, (c0 j) ^ 2 = ∑ j : Fin d, (c0 j) ^ 2 := by
    rw [← Finset.sum_mul, hprob_tot, one_mul]
  have h2 : ∑ B, W B * ∑ j : Fin d, 2 * c0 j * eS B j = 0 := by
    have hdist_j : ∀ B, W B * ∑ j : Fin d, 2 * c0 j * eS B j = ∑ j : Fin d, W B * (2 * c0 j * eS B j) :=
      fun B => Finset.mul_sum _ _ _
    simp_rw [hdist_j]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hterm : ∀ B, W B * (2 * c0 j * eS B j) =
        (2 * c0 j / ((n : ℝ) * p)) * ∑ i ∈ S, W B * errB i (B i) j := fun B => by
      dsimp [eS]; rw [← Finset.mul_sum]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hz : ∑ i ∈ S, ∑ B, W B * errB i (B i) j = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hmarg_B i (fun b => errB i b j), herr_zero i j]
    rw [hz, mul_zero]
  have h3 : ∑ B, W B * ∑ j : Fin d, (eS B j) ^ 2 ≤ (S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2) := by
    have hdist_j : ∀ B, W B * ∑ j : Fin d, (eS B j) ^ 2 = ∑ j : Fin d, W B * (eS B j) ^ 2 :=
      fun B => Finset.mul_sum _ _ _
    simp_rw [hdist_j]; rw [Finset.sum_comm]
    have h3j : ∀ j : Fin d, ∑ B, W B * (eS B j) ^ 2 ≤ (S.card : ℝ) / (4 * (m : ℝ) ^ 2 * ((n : ℝ) * p) ^ 2) := fun j => by
      have hsq : ∀ B, W B * (eS B j) ^ 2 =
          (W B * ∑ i ∈ S, ∑ k ∈ S, errB i (B i) j * errB k (B k) j) / ((n : ℝ) * p) ^ 2 := fun B => by
        dsimp [eS]; rw [div_pow, sq, Finset.sum_mul, ← mul_div_assoc]
        congr 2; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq]; rw [← Finset.sum_div]
      have hnum : ∑ B, W B * ∑ i ∈ S, ∑ k ∈ S, errB i (B i) j * errB k (B k) j ≤
          (S.card : ℝ) / (4 * (m : ℝ) ^ 2) := by
        have hdist1 : ∀ B, W B * ∑ i ∈ S, ∑ k ∈ S, errB i (B i) j * errB k (B k) j =
            ∑ i ∈ S, W B * ∑ k ∈ S, errB i (B i) j * errB k (B k) j := fun B => Finset.mul_sum _ _ _
        simp_rw [hdist1]; rw [Finset.sum_comm]
        calc ∑ i ∈ S, ∑ B, W B * ∑ k ∈ S, errB i (B i) j * errB k (B k) j
            = ∑ i ∈ S, ∑ b : Fin d → Bool, gridWeight m (X i) b * (errB i b j) ^ 2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hdist2 : ∀ B, W B * ∑ k ∈ S, errB i (B i) j * errB k (B k) j =
                  ∑ k ∈ S, W B * (errB i (B i) j * errB k (B k) j) := fun B => Finset.mul_sum _ _ _
              simp_rw [hdist2]; rw [Finset.sum_comm, Finset.sum_eq_single i]
              · simp_rw [← sq]; exact hmarg_B i (fun b => (errB i b j) ^ 2)
              · intro k _ hki
                rw [hcross_B i k (Ne.symm hki) (fun b => errB i b j) (fun b => errB k b j),
                  herr_zero i j, zero_mul]
              · intro h; exact (h hi).elim
          _ ≤ ∑ _i ∈ S, (1 : ℝ) / (4 * (m : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => herr_var_le i j
          _ = (S.card : ℝ) / (4 * (m : ℝ) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      calc (∑ B, W B * ∑ i ∈ S, ∑ k ∈ S, errB i (B i) j * errB k (B k) j) / ((n : ℝ) * p) ^ 2
          ≤ ((S.card : ℝ) / (4 * (m : ℝ) ^ 2)) / ((n : ℝ) * p) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = (S.card : ℝ) / (4 * (m : ℝ) ^ 2 * ((n : ℝ) * p) ^ 2) := by ring
    calc ∑ j : Fin d, ∑ B, W B * (eS B j) ^ 2
        ≤ ∑ _j : Fin d, (S.card : ℝ) / (4 * (m : ℝ) ^ 2 * ((n : ℝ) * p) ^ 2) :=
          Finset.sum_le_sum fun j _ => h3j j
      _ = ((d : ℝ) / (m : ℝ) ^ 2) * ((S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * ((S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hd_le_msq) (by positivity)
      _ = (S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2) := one_mul _
  linarith

private lemma svkSphereProto_mse_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i, vecEnergy (X i) ≤ 1) :
    protoMSE (svkSphereProto n d p hp0 hp1) X ≤ 2 / ((n : ℝ) * p) := by
  let m : ℕ := Nat.ceil (Real.sqrt (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hd_pos)
  have hd_le_msq : (d : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h1 : Real.sqrt (d : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hd_pos.le] at h2
  let encB : (i : Fin n) → (Fin d → Bool) → List Bool :=
    fun i b => vecSignedCode (fun j => gridInt m (X i j) (b j))
  let estB : (i : Fin n) → (Fin d → Bool) → Fin d → ℝ :=
    fun i b j => ((gridInt m (X i j) (b j) : ℝ)) / (m : ℝ)
  have hgw_sum : ∀ i : Fin n, ∑ b : Fin d → Bool, gridWeight m (X i) b = 1 := fun i => by
    unfold gridWeight
    rw [← Fintype.prod_sum (fun j b => gridMass m (X i j) b)]
    exact Finset.prod_eq_one fun j _ => gridMass_sum m (X i j)
  have hS_inner : ∀ S : Finset (Fin n),
      ∑ msgs ∈ Fintype.piFinset (fun i : Fin n => (svkSphereProto n d p hp0 hp1).msgSupp i (X i) S),
        (∏ i : Fin n, (svkSphereProto n d p hp0 hp1).msgProb i (X i) S (msgs i)) *
          vecEnergy ((svkSphereProto n d p hp0 hp1).dec S msgs - empMean X) =
      ∑ B : Fin n → Fin d → Bool, (∏ i : Fin n, gridWeight m (X i) (B i)) *
        vecEnergy ((fun j => (∑ i ∈ S, estB i (B i) j) / ((n : ℝ) * p)) - empMean X) := by
    intro S
    let fS : (Fin n → Fin d → Bool) → (Fin n → List Bool) :=
      fun B i => if i ∈ S then encB i (B i) else []
    have hdec_fS : ∀ B, (svkSphereProto n d p hp0 hp1).dec S (fS B) =
        fun j => (∑ i ∈ S, estB i (B i) j) / ((n : ℝ) * p) := fun B => by
      funext j
      dsimp [svkSphereProto, fS, encB, estB]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceIte]
      have hinv : Function.invFun (@vecSignedCode d) (vecSignedCode (fun j => gridInt m (X i j) (B i j))) =
          fun j => gridInt m (X i j) (B i j) :=
        Function.leftInverse_invFun vecSignedCode_injective _
      rw [hinv]
    have hmaps : ∀ B : Fin n → Fin d → Bool,
        fS B ∈ Fintype.piFinset (fun i : Fin n => (svkSphereProto n d p hp0 hp1).msgSupp i (X i) S) := by
      intro B
      rw [Fintype.mem_piFinset]
      intro i; dsimp [svkSphereProto, fS, encB]
      split_ifs
      · exact Finset.mem_image.mpr ⟨B i, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_singleton_self _
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fS) (fun B _ => hmaps B)]
    refine Finset.sum_congr rfl fun msgs hmsgs => ?_
    have hcongr : ∀ B ∈ Finset.univ.filter (fun B => fS B = msgs),
        vecEnergy ((fun j => (∑ i ∈ S, estB i (B i) j) / ((n : ℝ) * p)) - empMean X) =
        vecEnergy ((svkSphereProto n d p hp0 hp1).dec S msgs - empMean X) := fun B hB => by
      rw [← (Finset.mem_filter.mp hB).2, hdec_fS B]
    rw [Finset.sum_congr rfl (fun B hB => by rw [hcongr B hB]), ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_filter]
    have hprod_ind : ∀ B : Fin n → Fin d → Bool,
        (if fS B = msgs then ∏ i : Fin n, gridWeight m (X i) (B i) else 0) =
        ∏ i : Fin n, (if (if i ∈ S then encB i (B i) else []) = msgs i then gridWeight m (X i) (B i) else 0) := by
      intro B
      by_cases hB : fS B = msgs
      · simp only [hB, ↓reduceIte]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi := congrFun hB i; dsimp [fS] at hi; simp [hi]
      · simp only [hB, ↓reduceIte]
        have hex : ∃ i : Fin n, fS B i ≠ msgs i := by
          by_contra hall; push Not at hall; exact hB (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by dsimp [fS] at hi0; simp [hi0])
    simp_rw [hprod_ind]
    rw [← Fintype.prod_sum (fun i b => if (if i ∈ S then encB i b else []) = msgs i then gridWeight m (X i) b else 0)]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [svkSphereProto]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, encB]; rfl
    · simp only [hi, ↓reduceIte]
      by_cases hm_nil : [] = msgs i
      · rw [← hm_nil]; simp [hgw_sum i]
      · simp [hm_nil, Ne.symm hm_nil]
  have hS_bd : ∀ S : Finset (Fin n),
      ∑ B : Fin n → Fin d → Bool, (∏ i : Fin n, gridWeight m (X i) (B i)) *
        vecEnergy ((fun j => (∑ i ∈ S, estB i (B i) j) / ((n : ℝ) * p)) - empMean X) ≤
      vecEnergy ((fun j => (∑ i ∈ S, X i j) / ((n : ℝ) * p)) - empMean X) +
        (S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2) :=
    fun S => svkSphere_fixedS_mse_le hd m hm_pos hd_le_msq p X S
  have hS_samp := sampling_var_identity hn p hp0 X
  have hS_card : ∑ S : Finset (Fin n), sampleMass p S * ((S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2)) =
      1 / (4 * (n : ℝ) * p) := by
    have hcard_eq : ∀ S : Finset (Fin n), (S.card : ℝ) = ∑ i : Fin n, if i ∈ S then (1 : ℝ) else 0 := fun S => by
      simp [Finset.sum_ite_mem]
    simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
    have hnum : ∑ S : Finset (Fin n), sampleMass p S * (S.card : ℝ) = (n : ℝ) * p := by
      simp_rw [hcard_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [sampleMass_mem p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hnum]; field_simp [hn_pos.ne', hp0.ne']
  unfold protoMSE
  dsimp only [svkSphereProto]
  calc ∑ S : Finset (Fin n), sampleMass p S *
          ∑ msgs ∈ Fintype.piFinset (fun i : Fin n => (svkSphereProto n d p hp0 hp1).msgSupp i (X i) S),
            (∏ i : Fin n, (svkSphereProto n d p hp0 hp1).msgProb i (X i) S (msgs i)) *
              vecEnergy ((svkSphereProto n d p hp0 hp1).dec S msgs - empMean X)
      ≤ ∑ S : Finset (Fin n), sampleMass p S *
          (vecEnergy ((fun j => (∑ i ∈ S, X i j) / ((n : ℝ) * p)) - empMean X) +
            (S.card : ℝ) / (4 * ((n : ℝ) * p) ^ 2)) :=
        Finset.sum_le_sum fun S _ => by
          rw [hS_inner S]
          exact mul_le_mul_of_nonneg_left (hS_bd S) (sampleMass_nn hp0.le hp1 S)
    _ = ((1 - p) / ((n : ℝ) ^ 2 * p)) * (∑ i : Fin n, vecEnergy (X i)) + 1 / (4 * (n : ℝ) * p) := by
        simp_rw [mul_add, Finset.sum_add_distrib]; rw [hS_samp, hS_card]
    _ ≤ ((1 - p) / ((n : ℝ) ^ 2 * p)) * (n : ℝ) + 1 / (4 * (n : ℝ) * p) := by
        have hsumE : ∑ i : Fin n, vecEnergy (X i) ≤ (n : ℝ) := by
          calc ∑ i : Fin n, vecEnergy (X i) ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hX i
            _ = (n : ℝ) := by simp
        have hnn : 0 ≤ (1 - p) / ((n : ℝ) ^ 2 * p) := div_nonneg (by linarith) (by positivity)
        linarith [mul_le_mul_of_nonneg_left hsumE hnn]
    _ ≤ 2 / ((n : ℝ) * p) := by
        have h1 : ((1 - p) / ((n : ℝ) ^ 2 * p)) * (n : ℝ) + 1 / (4 * (n : ℝ) * p) =
            (5 / 4 - p) / ((n : ℝ) * p) := by field_simp [hn_pos.ne', hp0.ne']; ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

-- Corollary 1 (cor:upper, L705-L712): Minimax upper bound for communication c <= nd(2 + log_2(7/4)).
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 0 < d, 0 < c (positive dimension, clients, and bit budget), models simultaneous protocols as finite-support randomized PrefixFree IndepProtocol, and uses ENNReal iSup for worst-case MSE on S^d to prevent sSup junk values. Realizes the upper bound via a zero-header quantized + client-sampled protocol avoiding O~(1) header overhead at small d.
def claim_12 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (n d : ℕ) (c : ℝ), 0 < n → 0 < d → 0 < c →
    c ≤ (n : ℝ) * (d : ℝ) * (2 + Real.logb 2 (7 / 4)) →
    ∃ π : IndepProtocol n d,
      (∀ X : Fin n → Fin d → ℝ, (∀ i, vecEnergy (X i) ≤ 1) → protoComm π X ≤ c) ∧
      worstMSE π ≤ ENNReal.ofReal (C * min 1 ((d : ℝ) / c))

theorem prove_claim_12 : claim_12 := by
  refine ⟨12, by norm_num, fun n d c hn hd hc hc_ub => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hsmall : c < 6 * (d : ℝ)
  · refine ⟨zeroProto n d, fun X _ => by rw [zeroProto_comm]; exact hc.le, ?_⟩
    unfold worstMSE
    refine iSup_le fun X => iSup_le fun hX => ENNReal.ofReal_le_ofReal ?_
    have hmin : 1 ≤ 12 * min 1 ((d : ℝ) / c) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12)]
      refine le_min (by norm_num) ?_
      rw [← mul_div_assoc, le_div_iff₀ hc]; linarith
    exact (zeroProto_mse_le hn X hX).trans hmin
  · push Not at hsmall
    let p : ℝ := c / (6 * (n : ℝ) * (d : ℝ))
    have hp0 : 0 < p := by positivity
    have hlog_lt4 : Real.logb 2 (7 / 4 : ℝ) < 4 := by
      have h1 : (7 / 4 : ℝ) < (2 : ℝ) ^ (4 : ℝ) := by norm_num
      have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    have hp1 : p ≤ 1 := by
      dsimp [p]; rw [div_le_one (by positivity)]
      nlinarith [mul_pos hn_pos hd_pos]
    refine ⟨svkSphereProto n d p hp0 hp1, fun X hX => ?_, ?_⟩
    · calc protoComm (svkSphereProto n d p hp0 hp1) X
          ≤ 6 * (n : ℝ) * (d : ℝ) * p := svkSphereProto_comm_le hd p hp0 hp1 X hX
        _ = c := by dsimp [p]; field_simp [hn_pos.ne', hd_pos.ne']
    · unfold worstMSE
      refine iSup_le fun X => iSup_le fun hX => ENNReal.ofReal_le_ofReal ?_
      have hmin_eq : min 1 ((d : ℝ) / c) = (d : ℝ) / c :=
        min_eq_right ((div_le_one hc).mpr (by linarith))
      rw [hmin_eq]
      calc protoMSE (svkSphereProto n d p hp0 hp1) X
          ≤ 2 / ((n : ℝ) * p) := svkSphereProto_mse_le hn hd p hp0 hp1 X hX
        _ = 12 * ((d : ℝ) / c) := by dsimp [p]; field_simp [hn_pos.ne', hd_pos.ne', hc.ne']; ring

/-! #### 3.3 Information-Theoretic Lower Bound (Lemma 9, Theorem 5, Theorem 1) -/

/-- Kraft's inequality for any finite PrefixFree set of binary strings. -/
private lemma kraft_ineq (S : Finset (List Bool)) (hpf : PrefixFree (S : Set (List Bool))) :
    ∑ m ∈ S, (2 : ℝ) ^ (-(m.length : ℤ)) ≤ 1 := by
  -- Strong induction on maximum length M = S.sup List.length
  suffices ∀ (M : ℕ) (S : Finset (List Bool)),
      PrefixFree (S : Set (List Bool)) → (∀ m ∈ S, m.length ≤ M) →
      ∑ m ∈ S, (2 : ℝ) ^ (-(m.length : ℤ)) ≤ 1 by
    exact this (S.sup List.length) S hpf (fun m hm => Finset.le_sup (f := List.length) hm)
  intro M
  induction M with
  | zero =>
    intro S _ hlen
    have hsub : S ⊆ {[]} := fun m hm => by
      simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen m hm))]
    calc ∑ m ∈ S, (2 : ℝ) ^ (-(m.length : ℤ))
        ≤ ∑ m ∈ ({[]} : Finset (List Bool)), (2 : ℝ) ^ (-(m.length : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | succ M ih =>
    intro S hpf hlen
    by_cases hnil : [] ∈ S
    · have hS : S = {[]} := by
        ext m; simp only [Finset.mem_singleton]
        constructor
        · intro hm; exact (hpf [] hnil m hm (List.nil_prefix)).symm
        · rintro rfl; exact hnil
      rw [hS]; simp
    · let ST : Finset (List Bool) := (S.filter (fun m => m.head? = some true)).image List.tail
      let SF : Finset (List Bool) := (S.filter (fun m => m.head? = some false)).image List.tail
      have hmemT : ∀ t, t ∈ ST ↔ (true :: t) ∈ S := fun t => by
        simp only [ST, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨m, ⟨hm, hhead⟩, rfl⟩
          cases m with
          | nil => simp at hhead
          | cons b rest => simp at hhead; subst hhead; exact hm
        · intro hm; exact ⟨true :: t, ⟨hm, rfl⟩, rfl⟩
      have hmemF : ∀ t, t ∈ SF ↔ (false :: t) ∈ S := fun t => by
        simp only [SF, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨m, ⟨hm, hhead⟩, rfl⟩
          cases m with
          | nil => simp at hhead
          | cons b rest => simp at hhead; subst hhead; exact hm
        · intro hm; exact ⟨false :: t, ⟨hm, rfl⟩, rfl⟩
      have hpfT : PrefixFree (ST : Set (List Bool)) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, hmemT] at ha hb
        exact (List.cons.inj (hpf (true :: a) ha (true :: b) hb (List.cons_prefix_cons.mpr ⟨rfl, hab⟩))).2
      have hpfF : PrefixFree (SF : Set (List Bool)) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, hmemF] at ha hb
        exact (List.cons.inj (hpf (false :: a) ha (false :: b) hb (List.cons_prefix_cons.mpr ⟨rfl, hab⟩))).2
      have hlenT : ∀ t ∈ ST, t.length ≤ M := fun t ht => by
        have := hlen (true :: t) ((hmemT t).mp ht); simp at this; omega
      have hlenF : ∀ t ∈ SF, t.length ≤ M := fun t ht => by
        have := hlen (false :: t) ((hmemF t).mp ht); simp at this; omega
      have hsplit : S = ST.image (List.cons true) ∪ SF.image (List.cons false) := by
        ext m; simp only [Finset.mem_union, Finset.mem_image, hmemT, hmemF]
        constructor
        · intro hm
          cases m with
          | nil => exact (hnil hm).elim
          | cons b t =>
            cases b
            · right; exact ⟨t, hm, rfl⟩
            · left; exact ⟨t, hm, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> exact ht
      have hdisj : Disjoint (ST.image (List.cons true)) (SF.image (List.cons false)) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [Finset.mem_image] at h1 h2
        rcases h1 with ⟨t₁, _, rfl⟩; rcases h2 with ⟨t₂, _, h⟩; simp at h
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
        Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      have hpow_step : ∀ t : List Bool,
          (2 : ℝ) ^ (-((t.length + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(t.length : ℤ)) := fun t => by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num; ring
      have hT : ∑ t ∈ ST, (2 : ℝ) ^ (-((true :: t).length : ℤ)) ≤ 1 / 2 := by
        simp only [List.length_cons, hpow_step, ← Finset.mul_sum]
        linarith [ih ST hpfT hlenT]
      have hF : ∑ t ∈ SF, (2 : ℝ) ^ (-((false :: t).length : ℤ)) ≤ 1 / 2 := by
        simp only [List.length_cons, hpow_step, ← Finset.mul_sum]
        linarith [ih SF hpfF hlenF]
      linarith

/-- Shannon source coding bound: for any probability distribution p on a PrefixFree Finset S,
H(p) <= (ln 2) * E_p[|m|]. -/
private lemma entropy_le_expected_len (S : Finset (List Bool)) (hpf : PrefixFree (S : Set (List Bool)))
    (p : List Bool → ℝ) (hp : ∀ m ∈ S, 0 ≤ p m) (hsum : ∑ m ∈ S, p m = 1) :
    ∑ m ∈ S, p m * (-Real.log (p m)) ≤ Real.log 2 * ∑ m ∈ S, p m * (m.length : ℝ) := by
  have hdiff : ∑ m ∈ S, p m * (-Real.log (p m)) - Real.log 2 * ∑ m ∈ S, p m * (m.length : ℝ) ≤ 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ m ∈ S, (p m * (-Real.log (p m)) - Real.log 2 * (p m * (m.length : ℝ)))
        ≤ ∑ m ∈ S, ((2 : ℝ) ^ (-(m.length : ℤ)) - p m) := by
          refine Finset.sum_le_sum fun m hm => ?_
          by_cases hpm : p m = 0
          · simp only [hpm, zero_mul, mul_zero, sub_zero, sub_self]; positivity
          · have hpos : 0 < p m := lt_of_le_of_ne (hp m hm) (Ne.symm hpm)
            have hq_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m.length : ℤ)) := by positivity
            have hlog_eq : p m * (-Real.log (p m)) - Real.log 2 * (p m * (m.length : ℝ)) =
                p m * Real.log ((2 : ℝ) ^ (-(m.length : ℤ)) / p m) := by
              rw [Real.log_div hq_pos.ne' hpos.ne', Real.log_zpow, Int.cast_neg, Int.cast_natCast]
              ring
            rw [hlog_eq]
            calc p m * Real.log ((2 : ℝ) ^ (-(m.length : ℤ)) / p m)
                ≤ p m * ((2 : ℝ) ^ (-(m.length : ℤ)) / p m - 1) :=
                  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq_pos hpos)) hpos.le
              _ = (2 : ℝ) ^ (-(m.length : ℤ)) - p m := by field_simp [hpos.ne']
      _ = (∑ m ∈ S, (2 : ℝ) ^ (-(m.length : ℤ))) - ∑ m ∈ S, p m := Finset.sum_sub_distrib _ _
      _ ≤ 1 - 1 := sub_le_sub (kraft_ineq S hpf) hsum.ge
      _ = 0 := sub_self 1
  linarith

/-- Finite KL divergence sum_{a in s} p(a) log(p(a) / q(a)). -/
noncomputable def klDiv {α : Type*} (s : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ a ∈ s, p a * Real.log (p a / q a)

private lemma klDiv_nonneg {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ a ∈ s, 0 ≤ q a)
    (habs : ∀ a ∈ s, p a ≠ 0 → 0 < q a)
    (hsp : ∑ a ∈ s, p a = 1) (hsq : ∑ a ∈ s, q a = 1) :
    0 ≤ klDiv s p q := by
  have hneg : -klDiv s p q ≤ 0 := by
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    calc ∑ a ∈ s, -(p a * Real.log (p a / q a))
        ≤ ∑ a ∈ s, (q a - p a) := by
          refine Finset.sum_le_sum fun a ha => ?_
          by_cases hpa : p a = 0
          · simp only [hpa, zero_mul, neg_zero, sub_zero]; exact hq a ha
          · have hp_pos : 0 < p a := lt_of_le_of_ne (hp a ha) (Ne.symm hpa)
            have hq_pos : 0 < q a := habs a ha hpa
            have hlog : -(p a * Real.log (p a / q a)) = p a * Real.log (q a / p a) := by
              rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne']; ring
            rw [hlog]
            calc p a * Real.log (q a / p a)
                ≤ p a * (q a / p a - 1) :=
                  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)) hp_pos.le
              _ = q a - p a := by field_simp [hp_pos.ne']
      _ = (∑ a ∈ s, q a) - ∑ a ∈ s, p a := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hsq, hsp, sub_self]
  linarith

/-- Convexity of KL divergence in its first argument (for finite mixtures). -/
private lemma klDiv_convex {α ι : Type*} (s : Finset α) (t : Finset ι)
    (w : ι → ℝ) (R : ι → α → ℝ) (P : α → ℝ)
    (hw : ∀ k ∈ t, 0 ≤ w k) (hsw : ∑ k ∈ t, w k = 1)
    (hR : ∀ k ∈ t, ∀ a ∈ s, 0 ≤ R k a) (hRs : ∀ k ∈ t, ∑ a ∈ s, R k a = 1)
    (hP : ∀ a ∈ s, 0 < P a) :
    klDiv s (fun a => ∑ k ∈ t, w k * R k a) P ≤ ∑ k ∈ t, w k * klDiv s (R k) P := by
  let M : α → ℝ := fun a => ∑ k ∈ t, w k * R k a
  have hM_nn : ∀ a ∈ s, 0 ≤ M a := fun a ha => Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (hR k hk a ha)
  have hM_sum : ∑ a ∈ s, M a = 1 := by
    dsimp [M]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun k hk => by rw [hRs k hk, mul_one]), hsw]
  have hdiff : ∑ k ∈ t, w k * klDiv s (R k) P - klDiv s M P = ∑ k ∈ t, w k * klDiv s (R k) M := by
    unfold klDiv
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := t), Finset.sum_comm (s := t), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hMa : M a = 0
    · have hzero : ∀ k ∈ t, w k * R k a = 0 := fun k hk => by
        have hle : w k * R k a ≤ M a :=
          Finset.single_le_sum (f := fun r => w r * R r a) (fun r hr => mul_nonneg (hw r hr) (hR r hr a ha)) hk
        exact le_antisymm (hMa ▸ hle) (mul_nonneg (hw k hk) (hR k hk a ha))
      have hlhs : ∑ k ∈ t, w k * (R k a * Real.log (R k a / P a)) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [← mul_assoc, hzero k hk, zero_mul]
      have hrhs : ∑ k ∈ t, w k * (R k a * Real.log (R k a / M a)) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [← mul_assoc, hzero k hk, zero_mul]
      rw [hlhs, hrhs, hMa]; simp
    · have hM_pos : 0 < M a := lt_of_le_of_ne (hM_nn a ha) (Ne.symm hMa)
      have hPa_pos : 0 < P a := hP a ha
      have hM_expand : M a * Real.log (M a / P a) = ∑ k ∈ t, w k * R k a * Real.log (M a / P a) := by
        dsimp [M]; rw [Finset.sum_mul]
      rw [hM_expand, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hRk : R k a = 0
      · simp [hRk]
      · have hR_pos : 0 < R k a := lt_of_le_of_ne (hR k hk a ha) (Ne.symm hRk)
        rw [Real.log_div hR_pos.ne' hPa_pos.ne', Real.log_div hM_pos.ne' hPa_pos.ne',
          Real.log_div hR_pos.ne' hM_pos.ne']
        ring
  have hnn : 0 ≤ ∑ k ∈ t, w k * klDiv s (R k) M := by
    refine Finset.sum_nonneg fun k hk => ?_
    by_cases hwk : w k = 0
    · rw [hwk, zero_mul]
    · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k hk) (Ne.symm hwk)
      refine mul_nonneg hwk_pos.le (klDiv_nonneg s (R k) M (hR k hk) hM_nn ?_ (hRs k hk) hM_sum)
      intro a ha hRka
      have hR_pos : 0 < R k a := lt_of_le_of_ne (hR k hk a ha) (Ne.symm hRka)
      calc 0 < w k * R k a := mul_pos hwk_pos hR_pos
        _ ≤ M a := Finset.single_le_sum (f := fun r => w r * R r a)
            (fun r hr => mul_nonneg (hw r hr) (hR r hr a ha)) hk
  linarith

/-- Binary KL divergence from Uniform({-1,+1}): binKL(u) = ((1+u)/2) log(1+u) + ((1-u)/2) log(1-u). -/
noncomputable def binKL (u : ℝ) : ℝ :=
  ((1 + u) / 2) * Real.log (1 + u) + ((1 - u) / 2) * Real.log (1 - u)

private lemma binKL_neg (u : ℝ) : binKL (-u) = binKL u := by
  unfold binKL; ring_nf

private lemma binKL_zero : binKL 0 = 0 := by simp [binKL]

private lemma binKL_one : binKL 1 = Real.log 2 := by
  unfold binKL; norm_num

private lemma continuous_binKL : Continuous binKL := by
  unfold binKL
  have h1 : Continuous (fun u : ℝ => ((1 + u) / 2) * Real.log (1 + u)) := by
    have hc : Continuous (fun u : ℝ => (1 + u) * Real.log (1 + u) / 2) :=
      (Real.continuous_mul_log.comp ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).add continuous_id)).div_const 2
    exact hc.congr fun u => by ring
  have h2 : Continuous (fun u : ℝ => ((1 - u) / 2) * Real.log (1 - u)) := by
    have hc : Continuous (fun u : ℝ => (1 - u) * Real.log (1 - u) / 2) :=
      (Real.continuous_mul_log.comp ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub continuous_id)).div_const 2
    exact hc.congr fun u => by ring
  exact h1.add h2

private lemma hasDerivAt_binKL {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt binKL ((Real.log (1 + u) - Real.log (1 - u)) / 2) u := by
  have hp : 1 + u ≠ 0 := by linarith
  have hm : 1 - u ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) u :=
    ((hasDerivAt_id u).const_add (1 : ℝ)).div_const 2
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹) u :=
    ((Real.hasDerivAt_log hp).comp u ((hasDerivAt_id u).const_add (1 : ℝ))).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-(1 / 2)) u :=
    (((hasDerivAt_id u).const_sub (1 : ℝ)).div_const 2).congr_deriv (by ring)
  have hd4 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u :=
    ((Real.hasDerivAt_log hm).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv (by ring)
  exact ((hd1.mul hd2).add (hd3.mul hd4)).congr_deriv (by field_simp [hp, hm]; ring)

private lemma hasDerivAt_binKL_deriv {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun x : ℝ => (Real.log (1 + x) - Real.log (1 - x)) / 2) (1 / (1 - u ^ 2)) u := by
  have hp : 1 + u ≠ 0 := by linarith
  have hm : 1 - u ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹) u :=
    ((Real.hasDerivAt_log hp).comp u ((hasDerivAt_id u).const_add (1 : ℝ))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u :=
    ((Real.hasDerivAt_log hm).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv (by ring)
  have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith
  exact ((hd1.sub hd2).div_const 2).congr_deriv (by field_simp [hp, hm, h1u]; ring)

/-- 1-bit Pinsker inequality: u^2 / 2 <= binKL(u) for all u in [-1, 1]. -/
private lemma pinsker_binKL {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 / 2 ≤ binKL u := by
  suffices ∀ v : ℝ, 0 ≤ v → v ≤ 1 → v ^ 2 / 2 ≤ binKL v by
    rcases le_total 0 u with h | h
    · exact this u h (by rwa [abs_of_nonneg h] at hu)
    · have := this (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
      rwa [neg_sq, binKL_neg] at this
  intro v hv0 hv1
  let h : ℝ → ℝ := fun x => binKL x - x ^ 2 / 2
  let h' : ℝ → ℝ := fun x => (Real.log (1 + x) - Real.log (1 - x)) / 2 - x
  have hdh' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h' (1 / (1 - x ^ 2) - 1) x := fun x hx =>
    (hasDerivAt_binKL_deriv (by linarith [hx.1]) hx.2).sub (hasDerivAt_id x)
  have hdh : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' x) x := fun x hx =>
    ((hasDerivAt_binKL (by linarith [hx.1]) hx.2).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by dsimp [h']; ring)
  have hh'_mono : MonotoneOn h' (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx => (hdh' x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ico] at hx
      exact (hdh' x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ico] at hx
      rw [(hdh' x ⟨hx.1.le, hx.2⟩).deriv]
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [sub_nonneg, le_div_iff₀ hpos]; nlinarith [hx.1, hx.2]
  have hh_mono : MonotoneOn h (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact (continuous_binKL.sub ((continuous_pow 2).div_const 2)).continuousOn
    · intro x hx; rw [interior_Ico] at hx
      exact (hdh x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ico] at hx
      rw [(hdh x hx).deriv]
      have hge := hh'_mono (Set.left_mem_Ico.mpr (by norm_num)) ⟨hx.1.le, hx.2⟩ hx.1.le
      have h0 : h' 0 = 0 := by simp [h']
      linarith
  by_cases hv_lt : v < 1
  · have hge := hh_mono (Set.left_mem_Ico.mpr (by norm_num)) ⟨hv0, hv_lt⟩ hv0
    have h0 : h 0 = 0 := by simp [h, binKL_zero]
    dsimp [h] at hge h0; linarith
  · have hv_eq : v = 1 := le_antisymm hv1 (le_of_not_gt hv_lt)
    subst hv_eq
    have hcont : Continuous h := continuous_binKL.sub ((continuous_pow 2).div_const 2)
    have hlim : Filter.Tendsto (fun k : ℕ => h (1 - ((k : ℝ) + 2)⁻¹)) Filter.atTop (nhds (h 1)) := by
      have ht : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact hcont.continuousAt.tendsto.comp ht
    have hnonneg : ∀ k : ℕ, 0 ≤ h (1 - ((k : ℝ) + 2)⁻¹) := fun k => by
      have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      have hinv_le1 : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hge := hh_mono (a := 0) (b := 1 - ((k : ℝ) + 2)⁻¹)
        (Set.left_mem_Ico.mpr (by norm_num)) ⟨by linarith, by linarith⟩ (by linarith)
      have h0 : h 0 = 0 := by simp [h, binKL_zero]
      linarith
    have hh1 : 0 ≤ h 1 := ge_of_tendsto hlim (Filter.Eventually.of_forall hnonneg)
    dsimp [h] at hh1; linarith

/-- 1-coordinate Strong Data Processing Inequality for BSC((1 - δ)/2):
binKL(δ * u) <= δ^2 * binKL(u) for all δ in [0, 1] and u in [-1, 1]. -/
private lemma bsc_sdpi_one {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| ≤ 1) :
    binKL (δ * u) ≤ δ ^ 2 * binKL u := by
  suffices ∀ v : ℝ, 0 ≤ v → v ≤ 1 → binKL (δ * v) ≤ δ ^ 2 * binKL v by
    rcases le_total 0 u with h | h
    · exact this u h (by rwa [abs_of_nonneg h] at hu)
    · have := this (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
      rwa [mul_neg, binKL_neg, binKL_neg] at this
  intro v hv0 hv1
  let g : ℝ → ℝ := fun x => δ ^ 2 * binKL x - binKL (δ * x)
  let g' : ℝ → ℝ := fun x =>
    δ ^ 2 * ((Real.log (1 + x) - Real.log (1 - x)) / 2) -
    δ * ((Real.log (1 + δ * x) - Real.log (1 - δ * x)) / 2)
  have hdg' : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g' (δ ^ 2 * (1 / (1 - x ^ 2)) - δ ^ 2 * (1 / (1 - (δ * x) ^ 2))) x := fun x hx => by
    have h1 : -1 < x := by linarith [hx.1]
    have h2 : x < 1 := hx.2
    have h3 : -1 < δ * x := by nlinarith [hx.1, hδ0]
    have h4 : δ * x < 1 := by nlinarith [hx.1, hx.2, hδ0, hδ1]
    have hd1 := (hasDerivAt_binKL_deriv h1 h2).const_mul (δ ^ 2)
    have hd2 := ((hasDerivAt_binKL_deriv h3 h4).comp x ((hasDerivAt_id x).const_mul δ)).const_mul δ
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hdg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := fun x hx => by
    have h1 : -1 < x := by linarith [hx.1]
    have h2 : x < 1 := hx.2
    have h3 : -1 < δ * x := by nlinarith [hx.1, hδ0]
    have h4 : δ * x < 1 := by nlinarith [hx.1, hx.2, hδ0, hδ1]
    have hd1 := (hasDerivAt_binKL h1 h2).const_mul (δ ^ 2)
    have hd2 := (hasDerivAt_binKL h3 h4).comp x ((hasDerivAt_id x).const_mul δ)
    exact (hd1.sub hd2).congr_deriv (by dsimp [g']; ring)
  have hg'_mono : MonotoneOn g' (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx => (hdg' x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ico] at hx
      exact (hdg' x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ico] at hx
      rw [(hdg' x ⟨hx.1.le, hx.2⟩).deriv]
      have hp1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hδsq : δ ^ 2 ≤ 1 := by nlinarith [hδ0, hδ1]
      have hle : 1 - x ^ 2 ≤ 1 - (δ * x) ^ 2 := by
        have : (δ * x) ^ 2 ≤ x ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg x, hδsq]
        linarith
      have hdiv : 1 / (1 - (δ * x) ^ 2) ≤ 1 / (1 - x ^ 2) := one_div_le_one_div_of_le hp1 hle
      nlinarith [sq_nonneg δ]
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact ((continuous_binKL.const_mul (δ ^ 2)).sub (continuous_binKL.comp (continuous_const.mul continuous_id))).continuousOn
    · intro x hx; rw [interior_Ico] at hx
      exact (hdg x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ico] at hx
      rw [(hdg x hx).deriv]
      have hge := hg'_mono (Set.left_mem_Ico.mpr (by norm_num)) ⟨hx.1.le, hx.2⟩ hx.1.le
      have h0 : g' 0 = 0 := by simp [g']
      linarith
  by_cases hv_lt : v < 1
  · have hge := hg_mono (Set.left_mem_Ico.mpr (by norm_num)) ⟨hv0, hv_lt⟩ hv0
    have h0 : g 0 = 0 := by simp [g, binKL_zero]
    dsimp [g] at hge h0; linarith
  · have hv_eq : v = 1 := le_antisymm hv1 (le_of_not_gt hv_lt)
    subst hv_eq
    have hcont : Continuous g := (continuous_binKL.const_mul (δ ^ 2)).sub
      (continuous_binKL.comp (continuous_const.mul continuous_id))
    have hlim : Filter.Tendsto (fun k : ℕ => g (1 - ((k : ℝ) + 2)⁻¹)) Filter.atTop (nhds (g 1)) := by
      have ht : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact hcont.continuousAt.tendsto.comp ht
    have hnonneg : ∀ k : ℕ, 0 ≤ g (1 - ((k : ℝ) + 2)⁻¹) := fun k => by
      have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      have hinv_le1 : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hge := hg_mono (a := 0) (b := 1 - ((k : ℝ) + 2)⁻¹)
        (Set.left_mem_Ico.mpr (by norm_num)) ⟨by linarith, by linarith⟩ (by linarith)
      have h0 : g 0 = 0 := by simp [g, binKL_zero]
      linarith
    have hg1 : 0 ≤ g 1 := ge_of_tendsto hlim (Filter.Eventually.of_forall hnonneg)
    dsimp [g] at hg1; linarith

/-- Tensorized BSC((1 - δ)/2)^d channel on {false, true}^d. -/
noncomputable def bscWeight {d : ℕ} (δ : ℝ) (v x : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if x j = v j then (1 + δ) / 2 else (1 - δ) / 2

noncomputable def bscChan {d : ℕ} (δ : ℝ) (Q : (Fin d → Bool) → ℝ) (v : Fin d → Bool) : ℝ :=
  ∑ x : Fin d → Bool, bscWeight δ v x * Q x

noncomputable def klUnif {d : ℕ} (Q : (Fin d → Bool) → ℝ) : ℝ :=
  klDiv Finset.univ Q (fun _ => ((2 : ℝ) ^ d)⁻¹)

private lemma bscWeight_symm {d : ℕ} (δ : ℝ) (v x : Fin d → Bool) :
    bscWeight δ v x = bscWeight δ x v := by
  unfold bscWeight; refine Finset.prod_congr rfl fun j _ => by simp [eq_comm]

private lemma bscWeight_pos {d : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (v x : Fin d → Bool) :
    0 < bscWeight δ v x :=
  Finset.prod_pos fun j _ => by split_ifs <;> linarith

private lemma bscWeight_sum {d : ℕ} (δ : ℝ) (v : Fin d → Bool) :
    ∑ x : Fin d → Bool, bscWeight δ v x = 1 := by
  unfold bscWeight
  rw [← Fintype.prod_sum (fun j b => if b = v j then (1 + δ) / 2 else (1 - δ) / 2)]
  refine Finset.prod_eq_one fun j _ => ?_
  cases v j <;> simp <;> ring

/-- Tensorized Strong Data Processing Inequality:
KL(BSC_δ^d(Q) || Unif_d) <= δ^2 * KL(Q || Unif_d) for any distribution Q on Fin d -> Bool. -/
private lemma bsc_sdpi_tensor {d : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (Q : (Fin d → Bool) → ℝ) (hQ : ∀ x, 0 ≤ Q x) (hQs : ∑ x, Q x = 1) :
    klUnif (bscChan δ Q) ≤ δ ^ 2 * klUnif Q := by
  induction d with
  | zero =>
    have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => i.elim0
    have hQ0 : Q Fin.elim0 = 1 := by
      rw [← hQs, Finset.sum_eq_single Fin.elim0]
      · intro x _ hx; exact (hx (huniq x)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hB0 : bscChan δ Q Fin.elim0 = 1 := by
      unfold bscChan bscWeight
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [hQ0]
      · intro x _ hx; exact (hx (huniq x)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    unfold klUnif klDiv
    rw [Finset.sum_eq_single Fin.elim0, Finset.sum_eq_single Fin.elim0]
    · simp [hQ0, hB0]
    · intro x _ hx; exact (hx (huniq x)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact (hx (huniq x)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ d ih =>
    -- Decompose Fin (d+1) -> Bool into Bool x (Fin d -> Bool)
    let e : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨b, t⟩ => by simp
        right_inv := fun x => by simp }
    let w1 : Bool → Bool → ℝ := fun a b => if b = a then (1 + δ) / 2 else (1 - δ) / 2
    have hw1_pos : ∀ a b, 0 < w1 a b := fun a b => by dsimp [w1]; split_ifs <;> linarith
    have hw1_sum : ∀ a, ∑ b : Bool, w1 a b = 1 := fun a => by cases a <;> simp [w1] <;> ring
    have hw1_symm : ∀ a b, w1 a b = w1 b a := fun a b => by dsimp [w1]; simp [eq_comm]
    -- Marginals Q1 on bit 0, conditional Q_cond(b, t) = Q(b :: t) / Q1(b)
    let Q1 : Bool → ℝ := fun b => ∑ t : Fin d → Bool, Q (Fin.cons b t)
    have hQ1_nn : ∀ b, 0 ≤ Q1 b := fun b => Finset.sum_nonneg fun t _ => hQ _
    have hQ1_sum : ∑ b : Bool, Q1 b = 1 := by
      have h1 : ∑ b : Bool, Q1 b = ∑ p : Bool × (Fin d → Bool), Q (e p) := by
        rw [Fintype.sum_prod_type]; rfl
      rw [h1, Fintype.sum_equiv e (fun p => Q (e p)) Q (fun _ => rfl)]; exact hQs
    let Qcond : Bool → (Fin d → Bool) → ℝ := fun b t =>
      if Q1 b = 0 then ((2 : ℝ) ^ d)⁻¹ else Q (Fin.cons b t) / Q1 b
    have hQcond_nn : ∀ b t, 0 ≤ Qcond b t := fun b t => by
      dsimp [Qcond]; split_ifs
      · positivity
      · exact div_nonneg (hQ _) (hQ1_nn b)
    have hQcond_sum : ∀ b, ∑ t : Fin d → Bool, Qcond b t = 1 := fun b => by
      dsimp [Qcond]; split_ifs with h0
      · simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, nsmul_eq_mul]
      · rw [← Finset.sum_div]; exact div_self h0
    have hQ_factor : ∀ b t, Q (Fin.cons b t) = Q1 b * Qcond b t := fun b t => by
      dsimp [Qcond]; split_ifs with h0
      · have hle : Q (Fin.cons b t) ≤ Q1 b :=
          Finset.single_le_sum (f := fun r => Q (Fin.cons b r)) (fun _ _ => hQ _) (Finset.mem_univ t)
        rw [h0, zero_mul]; exact le_antisymm (h0 ▸ hle) (hQ _)
      · exact (mul_div_cancel₀ _ h0).symm
    -- Output marginal R1(a) = ∑ b, w1 a b * Q1 b > 0, and mixture weights lam(a, b) = w1 a b * Q1 b / R1 a
    let R1 : Bool → ℝ := fun a => ∑ b : Bool, w1 a b * Q1 b
    have hR1_pos : ∀ a, 0 < R1 a := fun a => by
      dsimp only [R1]
      have hmin : (1 - δ) / 2 ≤ ∑ b : Bool, w1 a b * Q1 b := by
        calc (1 - δ) / 2 = ∑ b : Bool, ((1 - δ) / 2) * Q1 b := by rw [← Finset.mul_sum, hQ1_sum, mul_one]
          _ ≤ ∑ b : Bool, w1 a b * Q1 b := Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (by dsimp [w1]; split_ifs <;> linarith) (hQ1_nn b)
      linarith
    have hR1_sum : ∑ a : Bool, R1 a = 1 := by
      dsimp only [R1]; rw [Finset.sum_comm]
      have : ∀ b : Bool, ∑ a : Bool, w1 a b * Q1 b = Q1 b := fun b => by
        rw [← Finset.sum_mul]
        have : ∑ a : Bool, w1 a b = 1 := by
          have hs : (fun a => w1 a b) = (fun a => w1 b a) := funext fun a => hw1_symm a b
          rw [hs]; exact hw1_sum b
        rw [this, one_mul]
      simp_rw [this]; exact hQ1_sum
    let lam : Bool → Bool → ℝ := fun a b => w1 a b * Q1 b / R1 a
    have hlam_nn : ∀ a b, 0 ≤ lam a b := fun a b => div_nonneg (mul_nonneg (hw1_pos a b).le (hQ1_nn b)) (hR1_pos a).le
    have hlam_sum : ∀ a, ∑ b : Bool, lam a b = 1 := fun a => by
      dsimp [lam]; rw [← Finset.sum_div]; exact div_self (hR1_pos a).ne'
    let Rcond : Bool → (Fin d → Bool) → ℝ := fun a s => ∑ b : Bool, lam a b * bscChan δ (Qcond b) s
    have hB_factor : ∀ a s, bscChan δ Q (Fin.cons a s) = R1 a * Rcond a s := fun a s => by
      dsimp only [bscChan, Rcond, lam, bscWeight]
      rw [← Fintype.sum_equiv e (fun p => (∏ j : Fin (d + 1), if (e p) j = Fin.cons (α := fun _ => Bool) a s j then (1 + δ) / 2 else (1 - δ) / 2) * Q (e p))
        (fun x => (∏ j : Fin (d + 1), if x j = Fin.cons (α := fun _ => Bool) a s j then (1 + δ) / 2 else (1 - δ) / 2) * Q x) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hterm : ∀ t : Fin d → Bool,
          (∏ j : Fin (d + 1), if (Fin.cons (α := fun _ => Bool) b t) j = Fin.cons (α := fun _ => Bool) a s j then (1 + δ) / 2 else (1 - δ) / 2) *
            Q (Fin.cons b t) =
          w1 a b * Q1 b * (bscWeight δ s t * Qcond b t) := fun t => by
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hQ_factor b t]; dsimp [w1, bscWeight]; ring
      simp_rw [e, Equiv.coe_fn_mk, hterm, ← Finset.mul_sum]
      field_simp [(hR1_pos a).ne']; rfl
    -- Chain rule for klUnif on Fin (d+1) -> Bool!
    have hchain_Q : klUnif Q = klDiv Finset.univ Q1 (fun _ => 1 / 2) + ∑ b : Bool, Q1 b * klUnif (Qcond b) := by
      unfold klUnif klDiv
      rw [← Fintype.sum_equiv e (fun p => Q (e p) * Real.log (Q (e p) / ((2 : ℝ) ^ (d + 1))⁻¹))
        (fun x => Q x * Real.log (Q x / ((2 : ℝ) ^ (d + 1))⁻¹)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hQ1b : Q1 b = 0
      · have hzero : ∀ t, Q (Fin.cons b t) = 0 := fun t => by rw [hQ_factor b t, hQ1b, zero_mul]
        simp [e, hzero, hQ1b]
      · have hQ1_pos : 0 < Q1 b := lt_of_le_of_ne (hQ1_nn b) (Ne.symm hQ1b)
        rw [Finset.mul_sum]
        have h1 : Q1 b * Real.log (Q1 b / (1 / 2)) =
            ∑ t : Fin d → Bool, Q1 b * Qcond b t * Real.log (Q1 b / (1 / 2)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hQcond_sum b, mul_one]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [e]; rw [hQ_factor b t]
        by_cases hQt : Qcond b t = 0
        · simp [hQt]
        · have hQt_pos : 0 < Qcond b t := lt_of_le_of_ne (hQcond_nn b t) (Ne.symm hQt)
          have hpow : ((2 : ℝ) ^ (d + 1))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ := by rw [pow_succ']; ring
          rw [hpow, mul_div_mul_comm, Real.log_mul (div_pos hQ1_pos (by norm_num)).ne' (div_pos hQt_pos (by positivity)).ne']
          ring
    have hchain_R : klUnif (bscChan δ Q) = klDiv Finset.univ R1 (fun _ => 1 / 2) + ∑ a : Bool, R1 a * klUnif (Rcond a) := by
      unfold klUnif klDiv
      rw [← Fintype.sum_equiv e (fun p => bscChan δ Q (e p) * Real.log (bscChan δ Q (e p) / ((2 : ℝ) ^ (d + 1))⁻¹))
        (fun x => bscChan δ Q x * Real.log (bscChan δ Q x / ((2 : ℝ) ^ (d + 1))⁻¹)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hRc_sum : ∑ s : Fin d → Bool, Rcond a s = 1 := by
        dsimp [Rcond, bscChan]
        rw [Finset.sum_comm]
        have : ∀ b : Bool, ∑ s : Fin d → Bool, lam a b * ∑ t, bscWeight δ s t * Qcond b t = lam a b := fun b => by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have h2 : ∑ t, ∑ s, bscWeight δ s t * Qcond b t = 1 := by
            simp_rw [← Finset.sum_mul, bscWeight_symm, bscWeight_sum, one_mul]; exact hQcond_sum b
          rw [h2, mul_one]
        simp_rw [this]; exact hlam_sum a
      rw [Finset.mul_sum]
      have h1 : R1 a * Real.log (R1 a / (1 / 2)) =
          ∑ s : Fin d → Bool, R1 a * Rcond a s * Real.log (R1 a / (1 / 2)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hRc_sum, mul_one]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp [e]; rw [hB_factor a s]
      have hRc_nn : 0 ≤ Rcond a s := Finset.sum_nonneg fun b _ =>
        mul_nonneg (hlam_nn a b) (Finset.sum_nonneg fun t _ => mul_nonneg (bscWeight_pos hδ0 hδ1 s t).le (hQcond_nn b t))
      by_cases hRcs : Rcond a s = 0
      · simp [hRcs]
      · have hRcs_pos : 0 < Rcond a s := lt_of_le_of_ne hRc_nn (Ne.symm hRcs)
        have hpow : ((2 : ℝ) ^ (d + 1))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ := by rw [pow_succ']; ring
        rw [hpow, mul_div_mul_comm, Real.log_mul (div_pos (hR1_pos a) (by norm_num)).ne' (div_pos hRcs_pos (by positivity)).ne']
        ring
    -- Apply 1-coordinate SDPI to bit 0
    have hbit0 : klDiv Finset.univ R1 (fun _ => 1 / 2) ≤ δ ^ 2 * klDiv Finset.univ Q1 (fun _ => 1 / 2) := by
      let u : ℝ := Q1 true - Q1 false
      have hQt : Q1 true = (1 + u) / 2 := by
        have := hQ1_sum; simp only [Fintype.sum_bool] at this; dsimp [u]; linarith
      have hQf : Q1 false = (1 - u) / 2 := by
        have := hQ1_sum; simp only [Fintype.sum_bool] at this; dsimp [u]; linarith
      have hu : |u| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hQ1_nn true, hQ1_nn false]
      have hRt : R1 true = (1 + δ * u) / 2 := by
        simp only [R1, Fintype.sum_bool, w1, ite_true, Bool.false_eq_true, ite_false, hQt, hQf]; ring
      have hRf : R1 false = (1 - δ * u) / 2 := by
        simp only [R1, Fintype.sum_bool, w1, ite_true, Bool.true_eq_false, ite_false, hQt, hQf]; ring
      have hQ_eq : klDiv Finset.univ Q1 (fun _ => 1 / 2) = binKL u := by
        unfold klDiv binKL
        rw [Fintype.sum_bool, hQt, hQf]
        have h1 : (1 + u) / 2 / (1 / 2) = 1 + u := by ring
        have h2 : (1 - u) / 2 / (1 / 2) = 1 - u := by ring
        rw [h1, h2]
      have hR_eq : klDiv Finset.univ R1 (fun _ => 1 / 2) = binKL (δ * u) := by
        unfold klDiv binKL
        rw [Fintype.sum_bool, hRt, hRf]
        have h1 : (1 + δ * u) / 2 / (1 / 2) = 1 + δ * u := by ring
        have h2 : (1 - δ * u) / 2 / (1 / 2) = 1 - δ * u := by ring
        rw [h1, h2]
      rw [hQ_eq, hR_eq]
      exact bsc_sdpi_one hδ0 hδ1.le hu
    -- Apply convexity of klUnif + inductive hypothesis on the remaining d coordinates
    have hrest : ∑ a : Bool, R1 a * klUnif (Rcond a) ≤ δ ^ 2 * ∑ b : Bool, Q1 b * klUnif (Qcond b) := by
      have hconv : ∀ a : Bool, klUnif (Rcond a) ≤ ∑ b : Bool, lam a b * klUnif (bscChan δ (Qcond b)) := fun a => by
        refine klDiv_convex Finset.univ Finset.univ (lam a) (fun b => bscChan δ (Qcond b))
          (fun _ => ((2 : ℝ) ^ d)⁻¹) (fun b _ => hlam_nn a b) (hlam_sum a)
          (fun b _ s _ => Finset.sum_nonneg fun t _ => mul_nonneg (bscWeight_pos hδ0 hδ1 s t).le (hQcond_nn b t))
          (fun b _ => by
            dsimp [bscChan]; rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul, bscWeight_symm, bscWeight_sum, one_mul]; exact hQcond_sum b)
          (fun _ _ => by positivity)
      calc ∑ a : Bool, R1 a * klUnif (Rcond a)
          ≤ ∑ a : Bool, R1 a * ∑ b : Bool, lam a b * klUnif (bscChan δ (Qcond b)) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hconv a) (hR1_pos a).le
        _ = ∑ b : Bool, Q1 b * klUnif (bscChan δ (Qcond b)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hterm : ∀ a : Bool, R1 a * (lam a b * klUnif (bscChan δ (Qcond b))) =
                w1 a b * (Q1 b * klUnif (bscChan δ (Qcond b))) := fun a => by
              dsimp [lam]; field_simp [(hR1_pos a).ne']
            simp_rw [hterm, ← Finset.sum_mul]
            have hwsum : ∑ a : Bool, w1 a b = 1 := by
              have hs : (fun a => w1 a b) = (fun a => w1 b a) := funext fun a => hw1_symm a b
              rw [hs]; exact hw1_sum b
            rw [hwsum, one_mul]
        _ ≤ ∑ b : Bool, Q1 b * (δ ^ 2 * klUnif (Qcond b)) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih (Qcond b) (hQcond_nn b) (hQcond_sum b)) (hQ1_nn b)
        _ = δ ^ 2 * ∑ b : Bool, Q1 b * klUnif (Qcond b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hchain_R, hchain_Q]; linarith

/-- Coordinate superadditivity of klUnif: sum_j binKL(E_μ[radSign(V_j)]) <= klUnif(μ). -/
private lemma sum_binKL_le_klUnif {d : ℕ} (μ : (Fin d → Bool) → ℝ)
    (hμ : ∀ v, 0 ≤ μ v) (hμs : ∑ v, μ v = 1) :
    ∑ j : Fin d, binKL (∑ v : Fin d → Bool, μ v * radSign (v j)) ≤ klUnif μ := by
  let μj : Fin d → Bool → ℝ := fun j b => ∑ v : Fin d → Bool, if v j = b then μ v else 0
  have hμj_nn : ∀ j b, 0 ≤ μj j b := fun j b => Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hμ v; exact le_rfl]
  have hμj_sum : ∀ j, ∑ b : Bool, μj j b = 1 := fun j => by
    dsimp only [μj]; rw [Finset.sum_comm]
    have : ∀ v : Fin d → Bool, ∑ b : Bool, (if v j = b then μ v else 0) = μ v := fun v => by
      cases v j <;> simp
    simp_rw [this]; exact hμs
  have hbin_eq : ∀ j : Fin d,
      binKL (∑ v : Fin d → Bool, μ v * radSign (v j)) =
        ∑ b : Bool, μj j b * Real.log (μj j b / (1 / 2)) := fun j => by
    let u := ∑ v : Fin d → Bool, μ v * radSign (v j)
    have hu_eq : u = μj j true - μj j false := by
      dsimp [u, μj]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by cases v j <;> simp [radSign]
    have ht : μj j true = (1 + u) / 2 := by
      have := hμj_sum j; simp only [Fintype.sum_bool] at this; linarith
    have hf : μj j false = (1 - u) / 2 := by
      have := hμj_sum j; simp only [Fintype.sum_bool] at this; linarith
    rw [Fintype.sum_bool, ht, hf]; unfold binKL
    have h1 : (1 + u) / 2 / (1 / 2) = 1 + u := by ring
    have h2 : (1 - u) / 2 / (1 / 2) = 1 - u := by ring
    rw [h1, h2]
  simp_rw [hbin_eq]
  -- Difference is klDiv univ μ (fun v => ∏ j, μj j (v j)) >= 0
  let prodμ : (Fin d → Bool) → ℝ := fun v => ∏ j : Fin d, μj j (v j)
  have hprod_nn : ∀ v, 0 ≤ prodμ v := fun v => Finset.prod_nonneg fun j _ => hμj_nn j (v j)
  have hprod_sum : ∑ v : Fin d → Bool, prodμ v = 1 := by
    dsimp [prodμ]; rw [← Fintype.prod_sum μj]; exact Finset.prod_eq_one fun j _ => hμj_sum j
  have hprod_pos : ∀ v, μ v ≠ 0 → 0 < prodμ v := fun v hv => by
    have hμv_pos : 0 < μ v := lt_of_le_of_ne (hμ v) (Ne.symm hv)
    refine Finset.prod_pos fun j _ => ?_
    calc 0 < μ v := hμv_pos
      _ = (if v j = v j then μ v else 0) := by simp
      _ ≤ μj j (v j) := Finset.single_le_sum (f := fun w => if w j = v j then μ w else 0)
          (fun w _ => by split_ifs <;> [exact hμ w; exact le_rfl]) (Finset.mem_univ v)
  have hkl_nn : 0 ≤ klDiv Finset.univ μ prodμ :=
    klDiv_nonneg Finset.univ μ prodμ (fun v _ => hμ v) (fun v _ => hprod_nn v)
      (fun v _ hv => hprod_pos v hv) hμs hprod_sum
  have hdiff : klUnif μ - ∑ j : Fin d, ∑ b : Bool, μj j b * Real.log (μj j b / (1 / 2)) =
      klDiv Finset.univ μ prodμ := by
    have hmarg_rew : ∑ j : Fin d, ∑ b : Bool, μj j b * Real.log (μj j b / (1 / 2)) =
        ∑ v : Fin d → Bool, μ v * ∑ j : Fin d, Real.log (μj j (v j) / (1 / 2)) := by
      have h1 : ∀ j : Fin d, ∑ b : Bool, μj j b * Real.log (μj j b / (1 / 2)) =
          ∑ v : Fin d → Bool, μ v * Real.log (μj j (v j) / (1 / 2)) := fun j => by
        dsimp [μj]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by cases v j <;> simp
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    rw [hmarg_rew]; unfold klUnif klDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hμv : μ v = 0
    · simp [hμv]
    · have hμv_pos : 0 < μ v := lt_of_le_of_ne (hμ v) (Ne.symm hμv)
      have hp_pos : 0 < prodμ v := hprod_pos v hμv
      have hlog_prod : ∑ j : Fin d, Real.log (μj j (v j) / (1 / 2)) =
          Real.log (prodμ v / ((2 : ℝ) ^ d)⁻¹) := by
        have hterm_pos : ∀ j : Fin d, 0 < μj j (v j) := fun j => by
          calc 0 < μ v := hμv_pos
            _ = (if v j = v j then μ v else 0) := by simp
            _ ≤ μj j (v j) := Finset.single_le_sum (f := fun w => if w j = v j then μ w else 0)
                (fun w _ => by split_ifs <;> [exact hμ w; exact le_rfl]) (Finset.mem_univ v)
        rw [← Real.log_prod (fun j _ => (div_pos (hterm_pos j) (by norm_num)).ne')]
        congr 1; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp [prodμ, one_div, inv_pow]
      rw [hlog_prod, ← mul_sub, ← Real.log_div (div_pos hμv_pos (by positivity)).ne' (div_pos hp_pos (by positivity)).ne']
      congr 2; field_simp [hp_pos.ne']
  linarith

/-- Finite distribution supported on [-1/sqrt(d), 1/sqrt(d)]^d (Lemma 9, L719-L731). -/
structure BoxDist (d : ℕ) (hd : 0 < d) where
  supp : Finset (Fin d → ℝ)
  prob : (Fin d → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x ∈ supp, prob x = 1
  zero_out : ∀ x, x ∉ supp → prob x = 0
  in_box : ∀ x ∈ supp, ∀ j : Fin d, |x j| ≤ 1 / Real.sqrt (d : ℝ)

noncomputable def distMean {d : ℕ} {hd : 0 < d} (P : BoxDist d hd) (j : Fin d) : ℝ :=
  ∑ x ∈ P.supp, P.prob x * x j

noncomputable def statMSE {n d : ℕ} {hd : 0 < d} (π : IndepProtocol n d) (P : BoxDist d hd) : ℝ :=
  ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ i : Fin n, P.prob (X i)) *
    ∑ r : π.R, π.pubProb r *
      ∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (X i) r),
        (∏ i : Fin n, π.msgProb i (X i) r (m i)) * vecEnergy (π.dec r m - distMean P)

noncomputable def cubeEmbed {d : ℕ} (_hd : 0 < d) (x : Fin d → Bool) (j : Fin d) : ℝ :=
  radSign (x j) / Real.sqrt (d : ℝ)

private lemma cubeEmbed_energy {d : ℕ} (hd : 0 < d) (x : Fin d → Bool) :
    vecEnergy (cubeEmbed hd x) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold vecEnergy cubeEmbed
  have hsq : ∀ j : Fin d, (radSign (x j) / Real.sqrt (d : ℝ)) ^ 2 = 1 / (d : ℝ) := fun j => by
    rw [div_pow, Real.sq_sqrt hd_pos.le]
    cases x j <;> norm_num [radSign]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']

private lemma cubeEmbed_injective {d : ℕ} (hd : 0 < d) : Function.Injective (cubeEmbed hd) := by
  have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  intro x₁ x₂ h
  funext j
  have hj := congrFun h j
  dsimp [cubeEmbed] at hj
  have hrad : radSign (x₁ j) = radSign (x₂ j) := (div_left_inj₀ hd_pos.ne').mp hj
  cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp [hx1, hx2, radSign] at hrad <;> try rfl
  · norm_num at hrad
  · norm_num at hrad

/-- Hard product distribution p_{v, δ} on {-1/sqrt(d), +1/sqrt(d)}^d with mean (δ/sqrt(d)) radSign(v). -/
noncomputable def bscBoxDist (d : ℕ) (hd : 0 < d) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (v : Fin d → Bool) : BoxDist d hd where
  supp := Finset.univ.image (cubeEmbed hd)
  prob := fun y => ∑ x : Fin d → Bool, if cubeEmbed hd x = y then bscWeight δ v x else 0
  nonneg := fun y => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact (bscWeight_pos hδ0 hδ1 v x).le; exact le_rfl]
  sum_one := by
    rw [Finset.sum_image (fun a _ b _ h => cubeEmbed_injective hd h)]
    have hterm : ∀ x : Fin d → Bool,
        (∑ x' : Fin d → Bool, if cubeEmbed hd x' = cubeEmbed hd x then bscWeight δ v x' else 0) =
          bscWeight δ v x := fun x => by
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [(cubeEmbed_injective hd).ne hx']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hterm]; exact bscWeight_sum δ v
  zero_out := fun y hy => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    exact Finset.sum_eq_zero fun x _ => by simp [hy x]
  in_box := fun y hy j => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨x, rfl⟩ := hy
    unfold cubeEmbed
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))]
    cases x j <;> norm_num [radSign]

private lemma bscBoxDist_mean {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (v : Fin d → Bool) (j : Fin d) :
    distMean (bscBoxDist d hd δ hδ0 hδ1 v) j = δ * radSign (v j) / Real.sqrt (d : ℝ) := by
  unfold distMean; dsimp [bscBoxDist]
  rw [Finset.sum_image (fun a _ b _ h => cubeEmbed_injective hd h)]
  have hterm : ∀ x : Fin d → Bool,
      (∑ x' : Fin d → Bool, if cubeEmbed hd x' = cubeEmbed hd x then bscWeight δ v x' else 0) =
        bscWeight δ v x := fun x => by
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [(cubeEmbed_injective hd).ne hx']
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  have hfac : ∑ x : Fin d → Bool, bscWeight δ v x * (∏ r : Fin d, if j = r then cubeEmbed hd x r else 1) =
      ∏ r : Fin d, ∑ bit : Bool, (if bit = v r then (1 + δ) / 2 else (1 - δ) / 2) *
        (if j = r then radSign bit / Real.sqrt (d : ℝ) else 1) := by
    rw [Fintype.prod_sum (fun r bit => (if bit = v r then (1 + δ) / 2 else (1 - δ) / 2) *
      (if j = r then radSign bit / Real.sqrt (d : ℝ) else 1))]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold bscWeight; rw [Finset.prod_mul_distrib]; rfl
  simp only [Fintype.prod_ite_eq] at hfac
  rw [hfac, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [↓reduceIte, Fintype.sum_bool]
    cases v j <;> simp [radSign] <;> ring
  · intro r _ hr
    simp only [ite_eq_right (Ne.symm hr), mul_one, Fintype.sum_bool]
    cases v r <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> ring

/-- Single-client mutual information bound via SDPI + Kraft/Shannon:
for fixed public randomness r, I(V ; M_i | r) <= δ^2 * log 2 * E_{X_i}[|M_i| | r]. -/
private lemma single_client_mi_le {n d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (π : IndepProtocol n d) (i : Fin n) (r : π.R) :
    let M : Finset (List Bool) := Finset.univ.biUnion (fun x : Fin d → Bool => π.msgSupp i (cubeEmbed hd x) r)
    let Pv : (Fin d → Bool) → List Bool → ℝ :=
      fun v m => ∑ x : Fin d → Bool, bscWeight δ v x * π.msgProb i (cubeEmbed hd x) r m
    let Qm : List Bool → ℝ := fun m => ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pv v m
    ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ M, Pv v m * Real.log (Pv v m / Qm m) ≤
      δ ^ 2 * Real.log 2 * (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
        ∑ m ∈ M, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) := by
  dsimp only
  let M : Finset (List Bool) := Finset.univ.biUnion (fun x : Fin d → Bool => π.msgSupp i (cubeEmbed hd x) r)
  let Pv : (Fin d → Bool) → List Bool → ℝ :=
    fun v m => ∑ x : Fin d → Bool, bscWeight δ v x * π.msgProb i (cubeEmbed hd x) r m
  let Qm : List Bool → ℝ := fun m => ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pv v m
  have hM_pf : PrefixFree (M : Set (List Bool)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, M, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨x₁, h1⟩; rcases hb with ⟨x₂, h2⟩
    exact π.prefixFree i r a ⟨cubeEmbed hd x₁, (cubeEmbed_energy hd x₁).le, h1⟩
      b ⟨cubeEmbed hd x₂, (cubeEmbed_energy hd x₂).le, h2⟩ hab
  have hQm_eq : ∀ m, Qm m = ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, π.msgProb i (cubeEmbed hd x) r m := fun m => by
    dsimp only [Qm, Pv]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    have hws : ∑ v : Fin d → Bool, bscWeight δ v x = 1 := by
      have hs : (fun v => bscWeight δ v x) = (fun v => bscWeight δ x v) := funext fun v => bscWeight_symm δ v x
      rw [hs]; exact bscWeight_sum δ x
    rw [hws, one_mul]
  have hQm_nn : ∀ m, 0 ≤ Qm m := fun m => by
    rw [hQm_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => π.msgNonneg i _ r m)
  have hQm_sum : ∑ m ∈ M, Qm m = 1 := by
    simp_rw [hQm_eq, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hx_sum : ∀ x : Fin d → Bool, ∑ m ∈ M, π.msgProb i (cubeEmbed hd x) r m = 1 := fun x => by
      rw [← π.msgSumOne i (cubeEmbed hd x) r]
      refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ x)) ?_).symm
      intro m _ hm; exact π.msgZeroOut i _ r m hm
    simp_rw [hx_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (by positivity)
  -- For each m ∈ M, rewrite ∑_v 2^{-d} Pv v m log(Pv v m / Qm m) = Qm m * klUnif(bscChan δ (Q_cond m))
  have hstep_m : ∀ m ∈ M,
      ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pv v m * Real.log (Pv v m / Qm m) ≤
        δ ^ 2 * (Qm m * (-Real.log (Qm m))) := by
    intro m hm
    by_cases hQm0 : Qm m = 0
    · have hzero : ∀ v, Pv v m = 0 := fun v => by
        have hle : ((2 : ℝ) ^ d)⁻¹ * Pv v m ≤ Qm m := by
          change ((2 : ℝ) ^ d)⁻¹ * Pv v m ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ w : Fin d → Bool, Pv w m
          conv_rhs => rw [Finset.mul_sum]
          exact Finset.single_le_sum (f := fun w => ((2 : ℝ) ^ d)⁻¹ * Pv w m)
            (fun w _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
              mul_nonneg (bscWeight_pos hδ0 hδ1 w x).le (π.msgNonneg i _ r m))) (Finset.mem_univ v)
        have hnn : 0 ≤ Pv v m := Finset.sum_nonneg fun x _ =>
          mul_nonneg (bscWeight_pos hδ0 hδ1 v x).le (π.msgNonneg i _ r m)
        nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ by positivity]
      simp [hzero, hQm0]
    · have hQm_pos : 0 < Qm m := lt_of_le_of_ne (hQm_nn m) (Ne.symm hQm0)
      let Qc : (Fin d → Bool) → ℝ := fun x => ((2 : ℝ) ^ d)⁻¹ * π.msgProb i (cubeEmbed hd x) r m / Qm m
      have hQc_nn : ∀ x, 0 ≤ Qc x := fun x => div_nonneg (mul_nonneg (by positivity) (π.msgNonneg i _ r m)) hQm_pos.le
      have hQc_sum : ∑ x : Fin d → Bool, Qc x = 1 := by
        dsimp [Qc]; rw [← Finset.sum_div, ← Finset.mul_sum, ← hQm_eq m, div_self hQm_pos.ne']
      have hB_eq : ∀ v, bscChan δ Qc v = ((2 : ℝ) ^ d)⁻¹ * Pv v m / Qm m := fun v => by
        dsimp only [bscChan, Qc, Pv]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hlhs_eq : ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pv v m * Real.log (Pv v m / Qm m) =
          Qm m * klUnif (bscChan δ Qc) := by
        unfold klUnif klDiv
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hB_eq v]
        have harg : ((2 : ℝ) ^ d)⁻¹ * Pv v m / Qm m / ((2 : ℝ) ^ d)⁻¹ = Pv v m / Qm m := by
          have h2 : ((2 : ℝ) ^ d : ℝ)⁻¹ ≠ 0 := by positivity
          field_simp [h2, hQm_pos.ne']
        rw [harg]; field_simp [hQm_pos.ne']
      have hkl_Qc : klUnif Qc ≤ -Real.log (Qm m) := by
        unfold klUnif klDiv
        have hterm_le : ∀ x : Fin d → Bool,
            Qc x * Real.log (Qc x / ((2 : ℝ) ^ d)⁻¹) ≤ Qc x * (-Real.log (Qm m)) := fun x => by
          by_cases hpx : π.msgProb i (cubeEmbed hd x) r m = 0
          · simp [Qc, hpx]
          · have hpx_pos : 0 < π.msgProb i (cubeEmbed hd x) r m :=
              lt_of_le_of_ne (π.msgNonneg i _ r m) (Ne.symm hpx)
            have hpx_le1 : π.msgProb i (cubeEmbed hd x) r m ≤ 1 := by
              by_cases hmem : m ∈ π.msgSupp i (cubeEmbed hd x) r
              · rw [← π.msgSumOne i (cubeEmbed hd x) r]
                exact Finset.single_le_sum (f := fun m' => π.msgProb i (cubeEmbed hd x) r m')
                  (fun m' _ => π.msgNonneg i _ r m') hmem
              · exact (hpx (π.msgZeroOut i _ r m hmem)).elim
            have harg : Qc x / ((2 : ℝ) ^ d)⁻¹ = π.msgProb i (cubeEmbed hd x) r m / Qm m := by
              dsimp [Qc]; have h2 : ((2 : ℝ) ^ d : ℝ)⁻¹ ≠ 0 := by positivity
              field_simp [h2, hQm_pos.ne']
            rw [harg, Real.log_div hpx_pos.ne' hQm_pos.ne']
            have hlog_le0 : Real.log (π.msgProb i (cubeEmbed hd x) r m) ≤ 0 :=
              Real.log_nonpos hpx_pos.le hpx_le1
            nlinarith [hQc_nn x]
        calc ∑ x : Fin d → Bool, Qc x * Real.log (Qc x / ((2 : ℝ) ^ d)⁻¹)
            ≤ ∑ x : Fin d → Bool, Qc x * (-Real.log (Qm m)) := Finset.sum_le_sum fun x _ => hterm_le x
          _ = -Real.log (Qm m) := by rw [← Finset.sum_mul, hQc_sum, one_mul]
      rw [hlhs_eq]
      calc Qm m * klUnif (bscChan δ Qc)
          ≤ Qm m * (δ ^ 2 * klUnif Qc) := mul_le_mul_of_nonneg_left (bsc_sdpi_tensor hδ0 hδ1 Qc hQc_nn hQc_sum) hQm_pos.le
        _ ≤ Qm m * (δ ^ 2 * (-Real.log (Qm m))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl_Qc (sq_nonneg δ)) hQm_pos.le
        _ = δ ^ 2 * (Qm m * (-Real.log (Qm m))) := by ring
  -- Sum over m ∈ M and apply Shannon/Kraft!
  have hswap : ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ M, Pv v m * Real.log (Pv v m / Qm m) =
      ∑ m ∈ M, ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pv v m * Real.log (Pv v m / Qm m) := by
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap]
  have hlen_eq : ∑ m ∈ M, Qm m * (m.length : ℝ) =
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, ∑ m ∈ M, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ) := by
    simp_rw [hQm_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => by ring
  calc ∑ m ∈ M, ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pv v m * Real.log (Pv v m / Qm m)
      ≤ ∑ m ∈ M, δ ^ 2 * (Qm m * (-Real.log (Qm m))) := Finset.sum_le_sum hstep_m
    _ = δ ^ 2 * ∑ m ∈ M, Qm m * (-Real.log (Qm m)) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ ^ 2 * (Real.log 2 * ∑ m ∈ M, Qm m * (m.length : ℝ)) :=
        mul_le_mul_of_nonneg_left (entropy_le_expected_len M hM_pf Qm (fun m _ => hQm_nn m) hQm_sum) (sq_nonneg δ)
    _ = δ ^ 2 * Real.log 2 * (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
          ∑ m ∈ M, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) := by rw [hlen_eq]; ring

private lemma sum_piFinset_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] (s : ∀ i, Finset (α i)) (g : ∀ i, α i → ℝ) :
    ∑ f ∈ Fintype.piFinset s, ∏ i : ι, g i (f i) = ∏ i : ι, ∑ a ∈ s i, g i a := by
  have h1 : ∏ i : ι, ∑ a ∈ s i, g i a = ∏ i : ι, ∑ a : {x // x ∈ s i}, g i a.1 :=
    Finset.prod_congr rfl fun i _ => (Finset.sum_coe_sort (s i) (g i)).symm
  rw [h1, Fintype.prod_sum (fun i (a : {x // x ∈ s i}) => g i a.1)]
  let e : (∀ i : ι, {x // x ∈ s i}) ≃ {f : ∀ i : ι, α i // f ∈ Fintype.piFinset s} :=
    { toFun := fun f => ⟨fun i => (f i).1, Fintype.mem_piFinset.mpr fun i => (f i).2⟩
      invFun := fun f i => ⟨f.1 i, Fintype.mem_piFinset.mp f.2 i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_coe_sort (Fintype.piFinset s) (fun f => ∏ i, g i (f i))]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private lemma sum_piFinset_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] (s : ∀ i, Finset (α i)) (p : ∀ i, α i → ℝ)
    (hp : ∀ i, ∑ a ∈ s i, p i a = 1) (k : ι) (h : α k → ℝ) :
    ∑ f ∈ Fintype.piFinset s, (∏ i : ι, p i (f i)) * h (f k) = ∑ a ∈ s k, p k a * h a := by
  have hrew : ∀ f : ∀ i, α i, (∏ i : ι, p i (f i)) * h (f k) =
      ∏ i : ι, p i (f i) * (if hk : i = k then h (hk ▸ f i) else 1) := fun f => by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hrew]
  rw [sum_piFinset_prod s (fun i a => p i a * (if hk : i = k then h (hk ▸ a) else 1)),
    Finset.prod_eq_single k]
  · simp
  · intro i _ hi; simp [hi, hp i]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Average statistical MSE lower bound over the uniform prior V ~ Unif({0,1}^d) for a fixed δ ∈ (0, 1/2]. -/
private lemma bayes_statMSE_lower {n d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (π : IndepProtocol n d) (c : ℝ)
    (hc : ∀ X : Fin n → Fin d → ℝ, (∀ i, vecEnergy (X i) ≤ 1) → protoComm π X ≤ c) :
    δ ^ 2 * (1 - 2 * Real.log 2 * δ ^ 2 * c / (d : ℝ)) ≤
      ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, statMSE π (bscBoxDist d hd δ hδ0 hδ1 v) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let Mi : π.R → Fin n → Finset (List Bool) := fun r i =>
    Finset.univ.biUnion (fun x : Fin d → Bool => π.msgSupp i (cubeEmbed hd x) r)
  let Mall : π.R → Finset (Fin n → List Bool) := fun r => Fintype.piFinset (Mi r)
  let Pcl : π.R → Fin n → (Fin d → Bool) → List Bool → ℝ := fun r i v m =>
    ∑ x : Fin d → Bool, bscWeight δ v x * π.msgProb i (cubeEmbed hd x) r m
  let Pall : π.R → (Fin d → Bool) → (Fin n → List Bool) → ℝ := fun r v m =>
    ∏ i : Fin n, Pcl r i v (m i)
  let Qi : π.R → Fin n → List Bool → ℝ := fun r i m =>
    ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pcl r i v m
  let Qall : π.R → (Fin n → List Bool) → ℝ := fun r m =>
    ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pall r v m
  have hstat_eq : ∀ v : Fin d → Bool,
      statMSE π (bscBoxDist d hd δ hδ0 hδ1 v) =
        ∑ r : π.R, π.pubProb r * ∑ m ∈ Mall r, Pall r v m *
          vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) := by
    intro v
    unfold statMSE
    have hpi_img : Fintype.piFinset (fun _ : Fin n => (bscBoxDist d hd δ hδ0 hδ1 v).supp) =
        Finset.univ.image (fun B : Fin n → Fin d → Bool => fun i => cubeEmbed hd (B i)) := by
      ext X; simp only [Fintype.mem_piFinset, bscBoxDist, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hX
        refine ⟨fun i => Classical.choose (hX i), funext fun i => Classical.choose_spec (hX i)⟩
      · rintro ⟨B, rfl⟩ i; exact ⟨B i, rfl⟩
    have hinjB : Function.Injective (fun B : Fin n → Fin d → Bool => fun i => cubeEmbed hd (B i)) :=
      fun B₁ B₂ h => funext fun i => cubeEmbed_injective hd (congrFun h i)
    rw [hpi_img, Finset.sum_image (fun a _ b _ h => hinjB h)]
    have hprob_B : ∀ (B : Fin n → Fin d → Bool) (i : Fin n),
        (bscBoxDist d hd δ hδ0 hδ1 v).prob (cubeEmbed hd (B i)) = bscWeight δ v (B i) := fun B i => by
      dsimp [bscBoxDist]
      rw [Finset.sum_eq_single (B i)]
      · simp
      · intro x _ hx; simp [(cubeEmbed_injective hd).ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hprob_B]
    have hexpand : ∀ (B : Fin n → Fin d → Bool) (r : π.R),
        ∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (cubeEmbed hd (B i)) r),
          (∏ i : Fin n, π.msgProb i (cubeEmbed hd (B i)) r (m i)) *
            vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) =
        ∑ m ∈ Mall r, (∏ i : Fin n, π.msgProb i (cubeEmbed hd (B i)) r (m i)) *
            vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) := fun B r => by
      refine Finset.sum_subset ?_ ?_
      · intro m hm; rw [Fintype.mem_piFinset] at hm ⊢
        intro i; exact Finset.mem_biUnion.mpr ⟨B i, Finset.mem_univ _, hm i⟩
      · intro m _ hnm
        rw [Fintype.mem_piFinset] at hnm; push Not at hnm
        obtain ⟨i0, hi0⟩ := hnm
        rw [Finset.prod_eq_zero (Finset.mem_univ i0) (π.msgZeroOut i0 _ r _ hi0), zero_mul]
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [← mul_assoc, mul_comm _ (π.pubProb r), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    dsimp [Pall, Pcl]
    rw [Fintype.prod_sum (fun i x => bscWeight δ v x * π.msgProb i (cubeEmbed hd x) r (m i))]
    refine Finset.sum_congr rfl fun B _ => by rw [Finset.prod_mul_distrib]
  -- Step 2: For each fixed r, prove Bayes MSE lower bound in terms of ∑_i E[|M_i| | r]
  have hr_bound : ∀ r : π.R,
      δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) *
        ∑ i : Fin n, δ ^ 2 * Real.log 2 * (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
          ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) ≤
      ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ Mall r, Pall r v m *
        vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) := by
    intro r
    have hPi_nn : ∀ i v m, 0 ≤ Pcl r i v m := fun i v m =>
      Finset.sum_nonneg fun x _ => mul_nonneg (bscWeight_pos hδ0 hδ1 v x).le (π.msgNonneg i _ r m)
    have hPi_sum : ∀ i v, ∑ m ∈ Mi r i, Pcl r i v m = 1 := fun i v => by
      dsimp only [Pcl]; rw [Finset.sum_comm]
      have hx : ∀ x : Fin d → Bool, ∑ m ∈ Mi r i, bscWeight δ v x * π.msgProb i (cubeEmbed hd x) r m =
          bscWeight δ v x := fun x => by
        rw [← Finset.mul_sum]
        have hs : ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m = 1 := by
          rw [← π.msgSumOne i (cubeEmbed hd x) r]
          exact (Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ x))
            (fun m _ hm => π.msgZeroOut i _ r m hm)).symm
        rw [hs, mul_one]
      simp_rw [hx]; exact bscWeight_sum δ v
    have hPall_nn : ∀ v m, 0 ≤ Pall r v m := fun v m => Finset.prod_nonneg fun i _ => hPi_nn i v (m i)
    have hPall_sum : ∀ v, ∑ m ∈ Mall r, Pall r v m = 1 := fun v => by
      dsimp only [Mall, Pall]; rw [sum_piFinset_prod]
      exact Finset.prod_eq_one fun i _ => hPi_sum i v
    have hQi_nn : ∀ i m, 0 ≤ Qi r i m := fun i m =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hPi_nn i v m)
    have hQi_sum : ∀ i, ∑ m ∈ Mi r i, Qi r i m = 1 := fun i => by
      dsimp only [Qi]; rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ v : Fin d → Bool, ∑ m ∈ Mi r i, Pcl r i v m = (2 : ℝ) ^ d := by
        simp_rw [hPi_sum i]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [h1]; exact inv_mul_cancel₀ (by positivity)
    have hQall_nn : ∀ m, 0 ≤ Qall r m := fun m =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hPall_nn v m)
    have hQall_sum : ∑ m ∈ Mall r, Qall r m = 1 := by
      dsimp only [Qall]; rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ v : Fin d → Bool, ∑ m ∈ Mall r, Pall r v m = (2 : ℝ) ^ d := by
        simp_rw [hPall_sum]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [h1]; exact inv_mul_cancel₀ (by positivity)
    -- Step 2a: Client subadditivity: I(V; Mall | r) <= ∑_i I(V; Mi | r)
    let Iall : ℝ := ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ Mall r, Pall r v m * Real.log (Pall r v m / Qall r m)
    let Ii : Fin n → ℝ := fun i =>
      ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ Mi r i, Pcl r i v m * Real.log (Pcl r i v m / Qi r i m)
    have hsubadd : Iall ≤ ∑ i : Fin n, Ii i := by
      let prodQ : (Fin n → List Bool) → ℝ := fun m => ∏ i : Fin n, Qi r i (m i)
      have hprodQ_nn : ∀ m ∈ Mall r, 0 ≤ prodQ m := fun m _ => Finset.prod_nonneg fun i _ => hQi_nn i (m i)
      have hprodQ_sum : ∑ m ∈ Mall r, prodQ m = 1 := by
        dsimp [Mall, prodQ]; rw [sum_piFinset_prod]; exact Finset.prod_eq_one fun i _ => hQi_sum i
      have hprodQ_pos : ∀ m ∈ Mall r, Qall r m ≠ 0 → 0 < prodQ m := fun m _ hQm => by
        have hQpos : 0 < Qall r m := lt_of_le_of_ne (hQall_nn m) (Ne.symm hQm)
        have hex : ∃ v : Fin d → Bool, 0 < Pall r v m := by
          by_contra hall; push Not at hall
          have hz : Qall r m = 0 := by
            dsimp [Qall]; rw [Finset.sum_eq_zero fun v _ => le_antisymm (hall v) (hPall_nn v m), mul_zero]
          linarith
        obtain ⟨v0, hv0⟩ := hex
        refine Finset.prod_pos fun i _ => ?_
        have hPiv_pos : 0 < Pcl r i v0 (m i) := by
          by_contra hle; push Not at hle
          have hz : Pcl r i v0 (m i) = 0 := le_antisymm hle (hPi_nn i v0 (m i))
          have hP0 : Pall r v0 m = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
          linarith
        dsimp [Qi]
        refine mul_pos (by positivity) ?_
        calc 0 < Pcl r i v0 (m i) := hPiv_pos
          _ ≤ ∑ v : Fin d → Bool, Pcl r i v (m i) :=
              Finset.single_le_sum (f := fun v => Pcl r i v (m i)) (fun v _ => hPi_nn i v (m i)) (Finset.mem_univ v0)
      have hkl_nn : 0 ≤ klDiv (Mall r) (Qall r) prodQ :=
        klDiv_nonneg (Mall r) (Qall r) prodQ (fun m _ => hQall_nn m) hprodQ_nn hprodQ_pos hQall_sum hprodQ_sum
      -- Expand ∑_i Ii i as sum over v, m ∈ Mall r using marginalization
      have hIi_expand : ∑ i : Fin n, Ii i =
          ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ Mall r, Pall r v m *
            ∑ i : Fin n, Real.log (Pcl r i v (m i) / Qi r i (m i)) := by
        dsimp [Ii]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        have hmarg_i : ∀ i : Fin n,
            ∑ m ∈ Mi r i, Pcl r i v m * Real.log (Pcl r i v m / Qi r i m) =
            ∑ m ∈ Mall r, Pall r v m * Real.log (Pcl r i v (m i) / Qi r i (m i)) := fun i =>
          (sum_piFinset_marginal (Mi r) (fun k => Pcl r k v) (fun k => hPi_sum k v) i
            (fun a => Real.log (Pcl r i v a / Qi r i a))).symm
        simp_rw [hmarg_i]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      have hdiff_eq : (∑ i : Fin n, Ii i) - Iall = klDiv (Mall r) (Qall r) prodQ := by
        rw [hIi_expand]; dsimp [Iall]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hswap : ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool,
            ((∑ m ∈ Mall r, Pall r v m * ∑ i : Fin n, Real.log (Pcl r i v (m i) / Qi r i (m i))) -
             (∑ m ∈ Mall r, Pall r v m * Real.log (Pall r v m / Qall r m))) =
            ∑ m ∈ Mall r, ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool,
              (Pall r v m * (∑ i : Fin n, Real.log (Pcl r i v (m i) / Qi r i (m i))) -
               Pall r v m * Real.log (Pall r v m / Qall r m)) := by
          simp_rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_comm, Finset.mul_sum]
        rw [hswap]; unfold klDiv
        refine Finset.sum_congr rfl fun m hm => ?_
        by_cases hQm : Qall r m = 0
        · have hP0 : ∀ v, Pall r v m = 0 := fun v => by
            have hle : ((2 : ℝ) ^ d)⁻¹ * Pall r v m ≤ Qall r m := by
              dsimp [Qall]; rw [Finset.mul_sum]
              exact Finset.single_le_sum (f := fun w => ((2 : ℝ) ^ d)⁻¹ * Pall r w m)
                (fun w _ => mul_nonneg (by positivity) (hPall_nn w m)) (Finset.mem_univ v)
            nlinarith [hPall_nn v m, show (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ by positivity]
          simp [hP0, hQm]
        · have hQpos : 0 < Qall r m := lt_of_le_of_ne (hQall_nn m) (Ne.symm hQm)
          have hpQ_pos : 0 < prodQ m := hprodQ_pos m hm hQm
          have hterm : ∀ v : Fin d → Bool,
              Pall r v m * (∑ i : Fin n, Real.log (Pcl r i v (m i) / Qi r i (m i))) -
                Pall r v m * Real.log (Pall r v m / Qall r m) =
              Pall r v m * Real.log (Qall r m / prodQ m) := fun v => by
            by_cases hPv : Pall r v m = 0
            · simp [hPv]
            · have hPv_pos : 0 < Pall r v m := lt_of_le_of_ne (hPall_nn v m) (Ne.symm hPv)
              have hPiv_pos : ∀ i : Fin n, 0 < Pcl r i v (m i) := fun i => by
                by_contra hle; push Not at hle
                have hz : Pcl r i v (m i) = 0 := le_antisymm hle (hPi_nn i v (m i))
                exact hPv (Finset.prod_eq_zero (Finset.mem_univ i) hz)
              have hQim_pos : ∀ i : Fin n, 0 < Qi r i (m i) := fun i => by
                dsimp [Qi]; refine mul_pos (by positivity) ?_
                calc 0 < Pcl r i v (m i) := hPiv_pos i
                  _ ≤ ∑ w, Pcl r i w (m i) := Finset.single_le_sum (f := fun w => Pcl r i w (m i))
                      (fun w _ => hPi_nn i w (m i)) (Finset.mem_univ v)
              have hsum_log : ∑ i : Fin n, Real.log (Pcl r i v (m i) / Qi r i (m i)) =
                  Real.log (Pall r v m / prodQ m) := by
                rw [← Real.log_prod (fun i _ => (div_pos (hPiv_pos i) (hQim_pos i)).ne')]
                congr 1; rw [Finset.prod_div_distrib]
              rw [hsum_log, ← mul_sub,
                Real.log_div hPv_pos.ne' hpQ_pos.ne',
                Real.log_div hPv_pos.ne' hQpos.ne',
                Real.log_div hQpos.ne' hpQ_pos.ne']
              ring
          simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
          rfl
      linarith
    -- Step 2b: Posterior Bayes MSE + Pinsker + sum_binKL_le_klUnif
    have hbayes_m : ∀ m ∈ Mall r,
        Qall r m * (δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) *
          (if Qall r m = 0 then 0 else klUnif (fun v => ((2 : ℝ) ^ d)⁻¹ * Pall r v m / Qall r m))) ≤
        ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pall r v m *
          vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) := by
      intro m hm
      by_cases hQm : Qall r m = 0
      · have hP0 : ∀ v, Pall r v m = 0 := fun v => by
          have hle : ((2 : ℝ) ^ d)⁻¹ * Pall r v m ≤ Qall r m := by
            dsimp [Qall]; rw [Finset.mul_sum]
            exact Finset.single_le_sum (f := fun w => ((2 : ℝ) ^ d)⁻¹ * Pall r w m)
              (fun w _ => mul_nonneg (by positivity) (hPall_nn w m)) (Finset.mem_univ v)
          nlinarith [hPall_nn v m, show (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ by positivity]
        simp [hQm, hP0]
      · simp only [hQm, ↓reduceIte]
        have hQpos : 0 < Qall r m := lt_of_le_of_ne (hQall_nn m) (Ne.symm hQm)
        let μ : (Fin d → Bool) → ℝ := fun v => ((2 : ℝ) ^ d)⁻¹ * Pall r v m / Qall r m
        have hμ_nn : ∀ v, 0 ≤ μ v := fun v => div_nonneg (mul_nonneg (by positivity) (hPall_nn v m)) hQpos.le
        have hμ_sum : ∑ v : Fin d → Bool, μ v = 1 := by
          dsimp [μ]; rw [← Finset.sum_div, ← Finset.mul_sum]; exact div_self hQpos.ne'
        have hrhs_eq : ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pall r v m *
            vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) =
            Qall r m * ∑ j : Fin d, ∑ v : Fin d → Bool,
              μ v * (π.dec r m j - δ * radSign (v j) / Real.sqrt (d : ℝ)) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          unfold vecEnergy
          simp_rw [Pi.sub_apply, bscBoxDist_mean hd hδ0 hδ1 v]
          rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
          congr 1; dsimp [μ]; field_simp [hQpos.ne']
        rw [hrhs_eq]
        refine mul_le_mul_of_nonneg_left ?_ hQpos.le
        have hj_bd : ∀ j : Fin d,
            (δ ^ 2 / (d : ℝ)) * (1 - 2 * binKL (∑ v : Fin d → Bool, μ v * radSign (v j))) ≤
              ∑ v : Fin d → Bool, μ v * (π.dec r m j - δ * radSign (v j) / Real.sqrt (d : ℝ)) ^ 2 := by
          intro j
          let u : ℝ := ∑ v : Fin d → Bool, μ v * radSign (v j)
          have hu : |u| ≤ 1 := by
            calc |u| ≤ ∑ v : Fin d → Bool, |μ v * radSign (v j)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ v : Fin d → Bool, μ v := Finset.sum_congr rfl fun v _ => by
                  rw [abs_mul, abs_of_nonneg (hμ_nn v)]
                  cases v j <;> simp [radSign]
              _ = 1 := hμ_sum
          have hpinsk := pinsker_binKL hu
          let a : ℝ := δ / Real.sqrt (d : ℝ)
          let y : ℝ := π.dec r m j
          have ha_sq : a ^ 2 = δ ^ 2 / (d : ℝ) := by
            dsimp [a]; rw [div_pow, Real.sq_sqrt hd_pos.le]
          have hbayes_j : a ^ 2 * (1 - u ^ 2) ≤ ∑ v : Fin d → Bool, μ v * (y - a * radSign (v j)) ^ 2 := by
            have hexp : ∑ v : Fin d → Bool, μ v * (y - a * radSign (v j)) ^ 2 =
                y ^ 2 - 2 * a * y * u + a ^ 2 := by
              have hterm : ∀ v : Fin d → Bool,
                  μ v * (y - a * radSign (v j)) ^ 2 =
                  μ v * y ^ 2 - 2 * a * y * (μ v * radSign (v j)) + μ v * a ^ 2 := fun v => by
                have hrad2 : (radSign (v j)) ^ 2 = 1 := by cases v j <;> norm_num [radSign]
                calc μ v * (y - a * radSign (v j)) ^ 2
                    = μ v * (y ^ 2 - 2 * a * y * radSign (v j) + a ^ 2 * (radSign (v j)) ^ 2) := by ring
                  _ = μ v * y ^ 2 - 2 * a * y * (μ v * radSign (v j)) + μ v * a ^ 2 := by rw [hrad2]; ring
              simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.sum_mul, ← Finset.mul_sum, hμ_sum, one_mul]
              rfl
            rw [hexp]; nlinarith [sq_nonneg (y - a * u)]
          have hrew : ∀ v : Fin d → Bool,
              π.dec r m j - δ * radSign (v j) / Real.sqrt (d : ℝ) = y - a * radSign (v j) := fun v => by
            dsimp [y, a]; ring
          simp_rw [hrew]
          rw [← ha_sq]
          have h1 : a ^ 2 * (1 - 2 * binKL u) ≤ a ^ 2 * (1 - u ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
          exact h1.trans hbayes_j
        calc δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) * klUnif μ
            ≤ δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) * ∑ j : Fin d, binKL (∑ v, μ v * radSign (v j)) := by
              have := mul_le_mul_of_nonneg_left (sum_binKL_le_klUnif μ hμ_nn hμ_sum)
                (show 0 ≤ 2 * δ ^ 2 / (d : ℝ) by positivity)
              linarith
          _ = ∑ j : Fin d, (δ ^ 2 / (d : ℝ)) * (1 - 2 * binKL (∑ v, μ v * radSign (v j))) := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              field_simp [hd_pos.ne']
          _ ≤ ∑ j : Fin d, ∑ v : Fin d → Bool, μ v * (π.dec r m j - δ * radSign (v j) / Real.sqrt (d : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun j _ => hj_bd j
    -- Step 2c: Sum hbayes_m over m ∈ Mall r, identify ∑_m Qall r m * klUnif(μ_m) = Iall!
    have hIall_eq : ∑ m ∈ Mall r, Qall r m *
        (if Qall r m = 0 then 0 else klUnif (fun v => ((2 : ℝ) ^ d)⁻¹ * Pall r v m / Qall r m)) = Iall := by
      dsimp [Iall]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hQm : Qall r m = 0
      · have hP0 : ∀ v, Pall r v m = 0 := fun v => by
          have hle : ((2 : ℝ) ^ d)⁻¹ * Pall r v m ≤ Qall r m := by
            dsimp [Qall]; rw [Finset.mul_sum]
            exact Finset.single_le_sum (f := fun w => ((2 : ℝ) ^ d)⁻¹ * Pall r w m)
              (fun w _ => mul_nonneg (by positivity) (hPall_nn w m)) (Finset.mem_univ v)
          nlinarith [hPall_nn v m, show (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ by positivity]
        simp [hQm, hP0]
      · simp only [hQm, ↓reduceIte]
        have hQpos : 0 < Qall r m := lt_of_le_of_ne (hQall_nn m) (Ne.symm hQm)
        unfold klUnif klDiv
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have harg : ((2 : ℝ) ^ d)⁻¹ * Pall r v m / Qall r m / ((2 : ℝ) ^ d)⁻¹ = Pall r v m / Qall r m := by
          have h2 : ((2 : ℝ) ^ d : ℝ)⁻¹ ≠ 0 := by positivity
          field_simp [h2, hQpos.ne']
        rw [harg]; field_simp [hQpos.ne']
    have hIi_bd : ∑ i : Fin n, Ii i ≤ ∑ i : Fin n, δ ^ 2 * Real.log 2 *
        (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) :=
      Finset.sum_le_sum fun i _ => single_client_mi_le hd hδ0 hδ1 π i r
    have hsum_m := Finset.sum_le_sum hbayes_m
    have hlhs_m : ∑ m ∈ Mall r, Qall r m * (δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) *
        (if Qall r m = 0 then 0 else klUnif (fun v => ((2 : ℝ) ^ d)⁻¹ * Pall r v m / Qall r m))) =
        δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) * Iall := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hQall_sum, one_mul]
      congr 1
      rw [← hIall_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hrhs_m : ∑ m ∈ Mall r, ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, Pall r v m *
          vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) =
        ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ Mall r, Pall r v m *
          vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hlhs_m, hrhs_m] at hsum_m
    have hmi_tot : Iall ≤ ∑ i : Fin n, δ ^ 2 * Real.log 2 *
        (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) :=
      hsubadd.trans hIi_bd
    have hfac : (2 * δ ^ 2 / (d : ℝ)) * Iall ≤ (2 * δ ^ 2 / (d : ℝ)) *
        ∑ i : Fin n, δ ^ 2 * Real.log 2 * (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
          ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) :=
      mul_le_mul_of_nonneg_left hmi_tot (by positivity)
    linarith
  -- Step 3: Average hr_bound over r : π.R and relate ∑_r pubProb r * ∑_i E_x[|M_i|] to protoComm <= c!
  have hcomm_avg : ∑ r : π.R, π.pubProb r * ∑ i : Fin n, ((2 : ℝ) ^ d)⁻¹ *
      ∑ x : Fin d → Bool, ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ) ≤ c := by
    -- Express as average over uniform B : Fin n -> Fin d -> Bool of protoComm π (fun i => cubeEmbed hd (B i))
    have hEq_avg : ∑ r : π.R, π.pubProb r * ∑ i : Fin n, ((2 : ℝ) ^ d)⁻¹ *
        ∑ x : Fin d → Bool, ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ) =
        ((2 : ℝ) ^ d)⁻¹ ^ n * ∑ B : Fin n → Fin d → Bool, protoComm π (fun i => cubeEmbed hd (B i)) := by
      have hcomm_rew : ∀ B : Fin n → Fin d → Bool,
          protoComm π (fun i => cubeEmbed hd (B i)) =
          ∑ i : Fin n, ∑ r : π.R, π.pubProb r *
            ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd (B i)) r m * (m.length : ℝ) := fun B => by
        unfold protoComm
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => congrArg (π.pubProb r * ·) ?_
        have hsub : π.msgSupp i (cubeEmbed hd (B i)) r ⊆ Mi r i :=
          Finset.subset_biUnion_of_mem (fun x => π.msgSupp i (cubeEmbed hd x) r) (Finset.mem_univ (B i))
        refine Finset.sum_subset hsub ?_
        intro m _ hm; rw [π.msgZeroOut i _ r m hm, zero_mul]
      simp_rw [hcomm_rew]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hswap_r : ∑ r : π.R, π.pubProb r * ∑ i : Fin n, ((2 : ℝ) ^ d)⁻¹ *
            ∑ x : Fin d → Bool, ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ) =
          ∑ i : Fin n, ∑ r : π.R, π.pubProb r * (((2 : ℝ) ^ d)⁻¹ *
            ∑ x : Fin d → Bool, ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap_r]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      -- Average of f(B i) over uniform B : Fin n -> Fin d -> Bool equals average of f(x) over x : Fin d -> Bool
      let g : (Fin d → Bool) → ℝ := fun x => ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)
      have hmarg : ((2 : ℝ) ^ d)⁻¹ ^ n * ∑ B : Fin n → Fin d → Bool, π.pubProb r * g (B i) =
          π.pubProb r * (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, g x) := by
        rw [← Finset.mul_sum]
        have hsumB : ∑ B : Fin n → Fin d → Bool, g (B i) = ((2 : ℝ) ^ d) ^ (n - 1) * ∑ x : Fin d → Bool, g x := by
          have h1 := Fintype.prod_sum (fun (k : Fin n) (x : Fin d → Bool) => if k = i then g x else (1 : ℝ))
          have h2 : ∑ B : Fin n → Fin d → Bool, ∏ k : Fin n, (if k = i then g (B k) else (1 : ℝ)) =
              ∑ B : Fin n → Fin d → Bool, g (B i) :=
            Finset.sum_congr rfl fun B _ => by simp
          rw [← h2, ← h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : ∏ k ∈ Finset.univ.erase i, ∑ _x : Fin d → Bool, (if k = i then g _x else (1 : ℝ)) =
              ((2 : ℝ) ^ d) ^ (n - 1) := by
            have hcongr : ∀ k ∈ Finset.univ.erase i,
                (∑ _x : Fin d → Bool, if k = i then g _x else (1 : ℝ)) = (2 : ℝ) ^ d := fun k hk => by
              have hne : k ≠ i := (Finset.mem_erase.mp hk).1
              simp [hne, Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
            rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
          rw [hrest, mul_comm]
        rw [hsumB]
        by_cases hn0 : n = 0
        · subst hn0; exact Fin.elim0 i
        · have hpow : ((2 : ℝ) ^ d)⁻¹ ^ n * ((2 : ℝ) ^ d) ^ (n - 1) = ((2 : ℝ) ^ d)⁻¹ := by
            have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
            have hn1 : n = (n - 1) + 1 := by omega
            have hsplit : ((2 : ℝ) ^ d)⁻¹ ^ n = ((2 : ℝ) ^ d)⁻¹ ^ (n - 1) * ((2 : ℝ) ^ d)⁻¹ := by
              rw [← pow_succ, ← hn1]
            rw [hsplit, mul_assoc, mul_comm (((2 : ℝ) ^ d)⁻¹), ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ h2d, one_pow, one_mul]
          calc ((2 : ℝ) ^ d)⁻¹ ^ n * (π.pubProb r * (((2 : ℝ) ^ d) ^ (n - 1) * ∑ x, g x))
              = π.pubProb r * ((((2 : ℝ) ^ d)⁻¹ ^ n * ((2 : ℝ) ^ d) ^ (n - 1)) * ∑ x, g x) := by ring
            _ = π.pubProb r * (((2 : ℝ) ^ d)⁻¹ * ∑ x, g x) := by rw [hpow]
      exact hmarg.symm
    rw [hEq_avg]
    calc ((2 : ℝ) ^ d)⁻¹ ^ n * ∑ B : Fin n → Fin d → Bool, protoComm π (fun i => cubeEmbed hd (B i))
        ≤ ((2 : ℝ) ^ d)⁻¹ ^ n * ∑ _B : Fin n → Fin d → Bool, c :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B _ => hc _ (fun i => (cubeEmbed_energy hd (B i)).le)) (by positivity)
      _ = c := by
          have hcard : ((Finset.univ : Finset (Fin n → Fin d → Bool)).card : ℝ) = ((2 : ℝ) ^ d) ^ n := by
            simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
              Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  -- Combine Step 1, Step 2, Step 3!
  have hrhs_tot : ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, statMSE π (bscBoxDist d hd δ hδ0 hδ1 v) =
      ∑ r : π.R, π.pubProb r * (((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ Mall r, Pall r v m *
        vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v))) := by
    simp_rw [hstat_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [hrhs_tot]
  calc δ ^ 2 * (1 - 2 * Real.log 2 * δ ^ 2 * c / (d : ℝ))
      = δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) * (δ ^ 2 * Real.log 2 * c) := by ring
    _ ≤ δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) * (δ ^ 2 * Real.log 2 *
          ∑ r : π.R, π.pubProb r * ∑ i : Fin n, ((2 : ℝ) ^ d)⁻¹ *
            ∑ x : Fin d → Bool, ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ)) := by
        have hfac_nn : 0 ≤ (2 * δ ^ 2 / (d : ℝ)) * (δ ^ 2 * Real.log 2) := by
          have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
          positivity
        have hle := mul_le_mul_of_nonneg_left hcomm_avg hfac_nn
        linarith
    _ = ∑ r : π.R, π.pubProb r * (δ ^ 2 - (2 * δ ^ 2 / (d : ℝ)) *
          ∑ i : Fin n, δ ^ 2 * Real.log 2 * (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
            ∑ m ∈ Mi r i, π.msgProb i (cubeEmbed hd x) r m * (m.length : ℝ))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π.pubSumOne, one_mul]
        congr 1
        simp_rw [← Finset.mul_sum]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ∑ r : π.R, π.pubProb r * (((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, ∑ m ∈ Mall r, Pall r v m *
          vecEnergy (π.dec r m - distMean (bscBoxDist d hd δ hδ0 hδ1 v))) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hr_bound r) (π.pubNonneg r)

/-- Predicate stating Lemma 9's statistical lower bound holds with universal constant t > 0. -/
def ZhangLowerBound (t : ℝ) : Prop :=
  0 < t ∧
  ∀ (d : ℕ) (hd : 0 < d),
    ∃ P_d : Set (BoxDist d hd),
      ∀ (n : ℕ) (π : IndepProtocol n d) (c : ℝ), 0 < n → 0 < c →
        (∀ X : Fin n → Fin d → ℝ, (∀ i, vecEnergy (X i) ≤ 1) → protoComm π X ≤ c) →
        ∃ P ∈ P_d, t * min 1 ((d : ℝ) / c) ≤ statMSE π P

-- Lemma 9 (lem:zhang, L719-L731, Zhang et al. 2013 Prop. 2): Minimax statistical mean estimation lower bound under communication budget c.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 0 < d, 0 < c (preventing d/0 junk values) and models simultaneous protocols as finite-support randomized PrefixFree IndepProtocol. Uses a family P_d (depending only on d) of finite-support probability distributions BoxDist d hd on [-1/sqrt(d), 1/sqrt(d)]^d.
def claim_13 : Prop :=
  ∃ t : ℝ, 0 < t ∧
    ∀ (d : ℕ) (hd : 0 < d),
      ∃ P_d : Set (BoxDist d hd),
        ∀ (n : ℕ) (π : IndepProtocol n d) (c : ℝ), 0 < n → 0 < c →
          (∀ X : Fin n → Fin d → ℝ, (∀ i, vecEnergy (X i) ≤ 1) → protoComm π X ≤ c) →
          ∃ P ∈ P_d, t * min 1 ((d : ℝ) / c) ≤ statMSE π P

theorem prove_claim_13 : claim_13 := by
  refine ⟨1 / 8, by norm_num, fun d hd => ?_⟩
  refine ⟨{ P | ∃ (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (v : Fin d → Bool), P = bscBoxDist d hd δ h0 h1 v }, ?_⟩
  intro n π c _ hc hcomm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let δ : ℝ := min (1 / 2) (Real.sqrt ((d : ℝ) / (4 * c)))
  have hδ0 : 0 ≤ δ := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_sq_eq : δ ^ 2 = (1 / 4) * min 1 ((d : ℝ) / c) := by
    by_cases hle : 1 / 2 ≤ Real.sqrt ((d : ℝ) / (4 * c))
    · have hδeq : δ = 1 / 2 := min_eq_left hle
      have h1le : 1 ≤ (d : ℝ) / c := by
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hle 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        have h4 : (1 / 4 : ℝ) * (4 * c) ≤ (d : ℝ) := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c)).mp (by norm_num at hsq; exact hsq)
        rw [le_div_iff₀ hc]; linarith
      rw [hδeq, min_eq_left h1le]; norm_num
    · push Not at hle
      have hδeq : δ = Real.sqrt ((d : ℝ) / (4 * c)) := min_eq_right hle.le
      have hlt1 : (d : ℝ) / c ≤ 1 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle.le 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        have h4 : (d : ℝ) ≤ (1 / 4 : ℝ) * (4 * c) := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * c)).mp (by norm_num at hsq; exact hsq)
        rw [div_le_iff₀ hc]; linarith
      rw [hδeq, Real.sq_sqrt (by positivity), min_eq_right hlt1]; ring
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hδ_sq_le : δ ^ 2 ≤ (d : ℝ) / (4 * c) := by
    rw [hδ_sq_eq]
    have h1 := min_le_right (1 : ℝ) ((d : ℝ) / c)
    calc (1 / 4 : ℝ) * min 1 ((d : ℝ) / c) ≤ (1 / 4 : ℝ) * ((d : ℝ) / c) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (d : ℝ) / (4 * c) := by ring
  have hbracket : 1 / 2 ≤ 1 - 2 * Real.log 2 * δ ^ 2 * c / (d : ℝ) := by
    have hnum : 2 * Real.log 2 * δ ^ 2 * c ≤ (d : ℝ) / 2 := by
      have h1 : 2 * Real.log 2 * δ ^ 2 * c ≤ 2 * 1 * ((d : ℝ) / (4 * c)) * c := by
        have h2 : Real.log 2 * δ ^ 2 ≤ 1 * ((d : ℝ) / (4 * c)) :=
          mul_le_mul hlog2_le1 hδ_sq_le (sq_nonneg δ) (by norm_num)
        nlinarith [hc]
      have h2 : 2 * 1 * ((d : ℝ) / (4 * c)) * c = (d : ℝ) / 2 := by field_simp [hc.ne']; ring
      linarith
    have hdiv : 2 * Real.log 2 * δ ^ 2 * c / (d : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hd_pos]; linarith
    linarith
  have havg : (1 / 8 : ℝ) * min 1 ((d : ℝ) / c) ≤
      ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, statMSE π (bscBoxDist d hd δ hδ0 hδ1 v) := by
    have h1 := bayes_statMSE_lower hd hδ0 hδ1 π c hcomm
    have h2 : (1 / 8 : ℝ) * min 1 ((d : ℝ) / c) ≤ δ ^ 2 * (1 - 2 * Real.log 2 * δ ^ 2 * c / (d : ℝ)) := by
      calc (1 / 8 : ℝ) * min 1 ((d : ℝ) / c)
          = δ ^ 2 * (1 / 2) := by rw [hδ_sq_eq]; ring
        _ ≤ δ ^ 2 * (1 - 2 * Real.log 2 * δ ^ 2 * c / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hbracket (sq_nonneg δ)
    exact h2.trans h1
  -- Extract a witness v with statMSE >= average
  have hex : ∃ v : Fin d → Bool, (1 / 8 : ℝ) * min 1 ((d : ℝ) / c) ≤ statMSE π (bscBoxDist d hd δ hδ0 hδ1 v) := by
    by_contra hall; push Not at hall
    have hlt : ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool, statMSE π (bscBoxDist d hd δ hδ0 hδ1 v) <
        (1 / 8 : ℝ) * min 1 ((d : ℝ) / c) := by
      have hne : (Finset.univ : Finset (Fin d → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
      have hsum_lt : ∑ v : Fin d → Bool, statMSE π (bscBoxDist d hd δ hδ0 hδ1 v) <
          ∑ _v : Fin d → Bool, (1 / 8 : ℝ) * min 1 ((d : ℝ) / c) :=
        Finset.sum_lt_sum_of_nonempty hne fun v _ => hall v
      have hmul := mul_lt_mul_of_pos_left hsum_lt (show (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ by positivity)
      have hcard : ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) = (2 : ℝ) ^ d := by
        simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hmul
      have hcancel : ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d * ((1 / 8 : ℝ) * min 1 ((d : ℝ) / c))) =
          (1 / 8 : ℝ) * min 1 ((d : ℝ) / c) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      linarith
    linarith
  obtain ⟨v, hv⟩ := hex
  exact ⟨bscBoxDist d hd δ hδ0 hδ1 v, ⟨δ, hδ0, hδ1, v, rfl⟩, hv⟩

/-- Empirical mean variance for n i.i.d. samples from a distribution supported on [-1/sqrt(d), 1/sqrt(d)]^d is <= 1/n. -/
private lemma empMean_var_le_inv_n {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (P : BoxDist d hd) :
    ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ i : Fin n, P.prob (X i)) *
      vecEnergy (distMean P - empMean X) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let err : (Fin d → ℝ) → Fin d → ℝ := fun x j => x j - distMean P j
  have herr_zero : ∀ j : Fin d, ∑ x ∈ P.supp, P.prob x * err x j = 0 := fun j => by
    simp only [err, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul, distMean, sub_self]
  have hsq_coord : ∀ j : Fin d, ∑ x ∈ P.supp, P.prob x * (err x j) ^ 2 ≤ 1 / (d : ℝ) := fun j => by
    have hvar : ∑ x ∈ P.supp, P.prob x * (err x j) ^ 2 =
        (∑ x ∈ P.supp, P.prob x * (x j) ^ 2) - (distMean P j) ^ 2 := by
      have hexp : ∀ x ∈ P.supp, P.prob x * (err x j) ^ 2 =
          P.prob x * (x j) ^ 2 - 2 * distMean P j * (P.prob x * x j) + P.prob x * (distMean P j) ^ 2 := fun x _ => by
        dsimp [err]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, P.sum_one, one_mul]
      unfold distMean; ring
    rw [hvar]
    have hx_bd : ∑ x ∈ P.supp, P.prob x * (x j) ^ 2 ≤ 1 / (d : ℝ) := by
      calc ∑ x ∈ P.supp, P.prob x * (x j) ^ 2
          ≤ ∑ x ∈ P.supp, P.prob x * (1 / (d : ℝ)) := by
            refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (P.nonneg x)
            have habs := P.in_box x hx j
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hd_pos.le] at hsq
            exact hsq
        _ = 1 / (d : ℝ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    nlinarith [sq_nonneg (distMean P j)]
  -- Cross terms vanish by independence across clients!
  have hcross : ∀ (i k : Fin n), i ≠ k → ∀ j : Fin d,
      ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ r : Fin n, P.prob (X r)) * (err (X i) j * err (X k) j) = 0 := by
    intro i k hik j
    have hrew : ∀ X : Fin n → Fin d → ℝ, (∏ r : Fin n, P.prob (X r)) * (err (X i) j * err (X k) j) =
        ∏ r : Fin n, P.prob (X r) * (if r = i then err (X r) j else 1) * (if r = k then err (X r) j else 1) := fun X => by
      simp_rw [mul_assoc, Finset.prod_mul_distrib]
      congr 1
      have hi : ∏ r : Fin n, (if r = i then err (X r) j else 1) = err (X i) j := by simp
      have hk : ∏ r : Fin n, (if r = k then err (X r) j else 1) = err (X k) j := by simp
      rw [hi, hk]
    simp_rw [hrew]
    rw [sum_piFinset_prod (fun _ : Fin n => P.supp)
      (fun r x => P.prob x * (if r = i then err x j else 1) * (if r = k then err x j else 1))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [↓reduceIte, ite_eq_right hik, mul_one]
    exact herr_zero j
  have hcoord : ∀ j : Fin d,
      ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ r : Fin n, P.prob (X r)) * (distMean P j - empMean X j) ^ 2 ≤
        1 / ((n : ℝ) * (d : ℝ)) := by
    intro j
    have hrew : ∀ X : Fin n → Fin d → ℝ,
        (distMean P j - empMean X j) ^ 2 = (∑ i : Fin n, ∑ k : Fin n, err (X i) j * err (X k) j) / (n : ℝ) ^ 2 := fun X => by
      have h1 : empMean X j - distMean P j = (∑ i : Fin n, err (X i) j) / (n : ℝ) := by
        unfold empMean; simp only [err, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
      calc (distMean P j - empMean X j) ^ 2 = (empMean X j - distMean P j) ^ 2 := by ring
        _ = ((∑ i : Fin n, err (X i) j) / (n : ℝ)) ^ 2 := by rw [h1]
        _ = (∑ i : Fin n, ∑ k : Fin n, err (X i) j * err (X k) j) / (n : ℝ) ^ 2 := by
            rw [div_pow, sq, Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hrew, ← mul_div_assoc]; rw [← Finset.sum_div]
    have hnum : ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ r : Fin n, P.prob (X r)) *
        ∑ i : Fin n, ∑ k : Fin n, err (X i) j * err (X k) j ≤ (n : ℝ) / (d : ℝ) := by
      have hdist1 : ∀ X : Fin n → Fin d → ℝ,
          (∏ r : Fin n, P.prob (X r)) * ∑ i : Fin n, ∑ k : Fin n, err (X i) j * err (X k) j =
          ∑ i : Fin n, (∏ r : Fin n, P.prob (X r)) * ∑ k : Fin n, err (X i) j * err (X k) j :=
        fun X => Finset.mul_sum _ _ _
      simp_rw [hdist1]; rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ r : Fin n, P.prob (X r)) *
              ∑ k : Fin n, err (X i) j * err (X k) j
          = ∑ i : Fin n, ∑ x ∈ P.supp, P.prob x * (err x j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hdist2 : ∀ X : Fin n → Fin d → ℝ,
                (∏ r : Fin n, P.prob (X r)) * ∑ k : Fin n, err (X i) j * err (X k) j =
                ∑ k : Fin n, (∏ r : Fin n, P.prob (X r)) * (err (X i) j * err (X k) j) :=
              fun X => Finset.mul_sum _ _ _
            simp_rw [hdist2]; rw [Finset.sum_comm, Finset.sum_eq_single i]
            · simp_rw [← sq]
              exact sum_piFinset_marginal (fun _ => P.supp) (fun _ => P.prob) (fun _ => P.sum_one) i (fun x => (err x j) ^ 2)
            · intro k _ hki; exact hcross i k (Ne.symm hki) j
            · intro hm; exact (hm (Finset.mem_univ _)).elim
        _ ≤ ∑ _i : Fin n, (1 : ℝ) / (d : ℝ) := Finset.sum_le_sum fun _ _ => hsq_coord j
        _ = (n : ℝ) / (d : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc (∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ r : Fin n, P.prob (X r)) *
            ∑ i : Fin n, ∑ k : Fin n, err (X i) j * err (X k) j) / (n : ℝ) ^ 2
        ≤ ((n : ℝ) / (d : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = 1 / ((n : ℝ) * (d : ℝ)) := by field_simp [hn_pos.ne', hd_pos.ne']
  unfold vecEnergy
  simp_rw [Pi.sub_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ j : Fin d, ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp),
          (∏ r : Fin n, P.prob (X r)) * (distMean P j - empMean X j) ^ 2
      ≤ ∑ _j : Fin d, 1 / ((n : ℝ) * (d : ℝ)) := Finset.sum_le_sum fun j _ => hcoord j
    _ = 1 / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne', hd_pos.ne']

-- Theorem 5 (thm:lower, L735-L741): Minimax empirical-mean MSE lower bound from Lemma 9.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < n, 0 < d, 0 < c (preventing d/0 junk values), models simultaneous protocols as finite-support randomized PrefixFree IndepProtocol, and states the minimax risk in ENNReal to prevent sSup junk values on unbounded protocols. Parameterized over any universal constant t > 0 satisfying Lemma 9 (ZhangLowerBound t).
def claim_14 : Prop :=
  ∀ (t : ℝ), ZhangLowerBound t →
  ∀ (n d : ℕ) (c : ℝ), 0 < n → 0 < d → 0 < c →
    c ≤ (n : ℝ) * (d : ℝ) * t / 4 → (n : ℝ) ≥ 4 / t →
    ENNReal.ofReal ((t / 4) * min 1 ((d : ℝ) / c)) ≤ minimaxMSE n d c

theorem prove_claim_14 : claim_14 := by
  intro t ⟨ht_pos, hZ⟩ n d c hn hd hc hc_ub hn_lb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨P_d, hPd⟩ := hZ d hd
  unfold minimaxMSE
  refine le_iInf fun π => le_iInf fun hπ_comm => ?_
  obtain ⟨P, _, hstat⟩ := hPd n π c hn hc hπ_comm
  -- Every X ∈ piFinset(P.supp) lies in S^d
  have hX_sphere : ∀ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), ∀ i : Fin n, vecEnergy (X i) ≤ 1 := by
    intro X hX i
    have hi : X i ∈ P.supp := Fintype.mem_piFinset.mp hX i
    unfold vecEnergy
    calc ∑ j : Fin d, (X i j) ^ 2
        ≤ ∑ _j : Fin d, (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (P.in_box (X i) hi j) 2
          rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hd_pos.le] at hsq
          exact hsq
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hd_pos.ne']
  -- Step (a): E[||X̄ - dec||^2] >= (1/2) E[||θ - dec||^2] - E[||θ - X̄||^2]
  have htri : (1 / 2 : ℝ) * statMSE π P -
      (∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ i : Fin n, P.prob (X i)) * vecEnergy (distMean P - empMean X)) ≤
      ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ i : Fin n, P.prob (X i)) * protoMSE π X := by
    unfold statMSE protoMSE
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    have hW_nn : 0 ≤ ∏ i : Fin n, P.prob (X i) := Finset.prod_nonneg fun i _ => P.nonneg (X i)
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hW_nn
    have hprob_X : ∑ r : π.R, π.pubProb r *
        ∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (X i) r),
          ∏ i : Fin n, π.msgProb i (X i) r (m i) = 1 := by
      have hinner : ∀ r : π.R, ∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (X i) r),
          ∏ i : Fin n, π.msgProb i (X i) r (m i) = 1 := fun r => by
        rw [sum_piFinset_prod]; exact Finset.prod_eq_one fun i _ => π.msgSumOne i (X i) r
      simp_rw [hinner, mul_one]; exact π.pubSumOne
    have hconst : vecEnergy (distMean P - empMean X) =
        ∑ r : π.R, π.pubProb r *
          ∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (X i) r),
            (∏ i : Fin n, π.msgProb i (X i) r (m i)) * vecEnergy (distMean P - empMean X) := by
      simp_rw [← Finset.sum_mul]
      have hrew : ∑ r : π.R, π.pubProb r *
            ((∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (X i) r),
              ∏ i : Fin n, π.msgProb i (X i) r (m i)) * vecEnergy (distMean P - empMean X)) =
          (∑ r : π.R, π.pubProb r *
            ∑ m ∈ Fintype.piFinset (fun i : Fin n => π.msgSupp i (X i) r),
              ∏ i : Fin n, π.msgProb i (X i) r (m i)) * vecEnergy (distMean P - empMean X) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew, hprob_X, one_mul]
    rw [hconst, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (π.pubNonneg r)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have hpm_nn : 0 ≤ ∏ i : Fin n, π.msgProb i (X i) r (m i) :=
      Finset.prod_nonneg fun i _ => π.msgNonneg i _ r _
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hpm_nn
    unfold vecEnergy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg ((π.dec r m j - empMean X j) + (distMean P j - empMean X j))]
  -- Step (b)-(c): (t/2) min(1, d/c) - 1/n >= (t/4) min(1, d/c)
  have h1n_le : 1 / (n : ℝ) ≤ (t / 4) * min 1 ((d : ℝ) / c) := by
    rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ t / 4)]
    refine le_min ?_ ?_
    · rw [mul_one, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
      have := (div_le_iff₀ ht_pos).mp hn_lb; linarith
    · have h1 : (t / 4) * ((d : ℝ) / c) = (d : ℝ) * t / (4 * c) := by ring
      rw [h1, div_le_div_iff₀ hn_pos (by positivity)]
      linarith
  have havg_emp : (t / 4) * min 1 ((d : ℝ) / c) ≤
      ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ i : Fin n, P.prob (X i)) * protoMSE π X := by
    have hvar := empMean_var_le_inv_n hn hd P
    linarith
  -- Extract a witness X ∈ S^d with protoMSE π X >= (t/4) min(1, d/c)
  have hP_sum_all : ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), ∏ i : Fin n, P.prob (X i) = 1 := by
    rw [sum_piFinset_prod]; exact Finset.prod_eq_one fun _ _ => P.sum_one
  have hex_X : ∃ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp),
      (t / 4) * min 1 ((d : ℝ) / c) ≤ protoMSE π X := by
    by_contra hall; push Not at hall
    have hne : (Fintype.piFinset (fun _ : Fin n => P.supp)).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he, Finset.sum_empty] at hP_sum_all; norm_num at hP_sum_all
    have hsum_le : ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ i : Fin n, P.prob (X i)) * protoMSE π X <
        (t / 4) * min 1 ((d : ℝ) / c) := by
      obtain ⟨X0, hX0, hW0⟩ : ∃ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), 0 < ∏ i : Fin n, P.prob (X i) := by
        by_contra h0; push Not at h0
        have hz : ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), ∏ i : Fin n, P.prob (X i) = 0 :=
          Finset.sum_eq_zero fun X hX => le_antisymm (h0 X hX) (Finset.prod_nonneg fun i _ => P.nonneg _)
        linarith
      calc ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp), (∏ i : Fin n, P.prob (X i)) * protoMSE π X
          < ∑ X ∈ Fintype.piFinset (fun _ : Fin n => P.supp),
              (∏ i : Fin n, P.prob (X i)) * ((t / 4) * min 1 ((d : ℝ) / c)) :=
            Finset.sum_lt_sum (fun X hX => mul_le_mul_of_nonneg_left (hall X hX).le
              (Finset.prod_nonneg fun i _ => P.nonneg _))
              ⟨X0, hX0, mul_lt_mul_of_pos_left (hall X0 hX0) hW0⟩
        _ = (t / 4) * min 1 ((d : ℝ) / c) := by rw [← Finset.sum_mul, hP_sum_all, one_mul]
    linarith
  obtain ⟨X, hX_mem, hX_mse⟩ := hex_X
  unfold worstMSE
  exact (ENNReal.ofReal_le_ofReal hX_mse).trans
    (le_iSup_of_le X (le_iSup_of_le (hX_sphere X hX_mem) le_rfl))

-- Theorem 1 (thm:main, L224-L228, MAIN THEOREM): Minimax communication-MSE optimality
-- E(Pi(c), S^d) = Theta(min(1, d / c)) for c <= ndt and n >= 1/t.
-- [REPAIR] IMPLICIT_GUARD: Requires 0 < t < 1, 0 < n, 0 < d, 0 < c (preventing d/0 and 1/0 junk values), models simultaneous protocols as finite-support randomized PrefixFree IndepProtocol, and uses ENNReal iInf/iSup for minimax MSE to prevent sSup junk values on unbounded protocols.
def claim_1 : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (n d : ℕ) (c : ℝ), 0 < n → 0 < d → 0 < c →
      c ≤ (n : ℝ) * (d : ℝ) * t → (n : ℝ) ≥ 1 / t →
      ENNReal.ofReal (C₁ * min 1 ((d : ℝ) / c)) ≤ minimaxMSE n d c ∧
      minimaxMSE n d c ≤ ENNReal.ofReal (C₂ * min 1 ((d : ℝ) / c))

theorem prove_claim_1 : claim_1 := by
  obtain ⟨t₀, hZ⟩ := prove_claim_13
  obtain ⟨C₂, hC₂_pos, hCor1⟩ := prove_claim_12
  have ht₀_pos : 0 < t₀ := hZ.1
  let t : ℝ := min (1 / 2) (t₀ / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le_t04 : t ≤ t₀ / 4 := min_le_right _ _
  have hlog_pos : 0 ≤ Real.logb 2 (7 / 4 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
  refine ⟨t, ht_pos, ht_lt1, t₀ / 4, C₂, by positivity, hC₂_pos, fun n d c hn hd hc hc_ub hn_lb => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · -- Lower bound from Theorem 5 + Lemma 9
    have hc_t0 : c ≤ (n : ℝ) * (d : ℝ) * t₀ / 4 := by
      have : (n : ℝ) * (d : ℝ) * t ≤ (n : ℝ) * (d : ℝ) * (t₀ / 4) :=
        mul_le_mul_of_nonneg_left ht_le_t04 (mul_pos hn_pos hd_pos).le
      linarith
    have hn_t0 : (n : ℝ) ≥ 4 / t₀ := by
      have h1 : 4 / t₀ ≤ 1 / t := by
        rw [div_le_div_iff₀ ht₀_pos ht_pos]; linarith
      linarith
    exact prove_claim_14 t₀ hZ n d c hn hd hc hc_t0 hn_t0
  · -- Upper bound from Corollary 1
    have hc_cor1 : c ≤ (n : ℝ) * (d : ℝ) * (2 + Real.logb 2 (7 / 4)) := by
      have : t ≤ 2 + Real.logb 2 (7 / 4) := by linarith
      exact hc_ub.trans (mul_le_mul_of_nonneg_left this (mul_pos hn_pos hd_pos).le)
    obtain ⟨π, hπ_comm, hπ_mse⟩ := hCor1 n d c hn hd hc hc_cor1
    unfold minimaxMSE
    exact (iInf_le_of_le π (iInf_le_of_le hπ_comm le_rfl)).trans hπ_mse

end Audit.A11539
