import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11448

-- The rank-one independence polytope is the simplex with vertices 0 and the unit vectors.
def crScaledSimplex {n : ℕ} (b : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ b

-- K x A I is the probability of returning the subset I on input x and A.
abbrev CRKernel (n : ℕ) := (Fin n → ℝ) → Finset (Fin n) → Finset (Fin n) → ℝ

def crFeasibleAt {n : ℕ} (K : CRKernel n) (x : Fin n → ℝ) : Prop :=
  ∀ A, (∀ I, 0 ≤ K x A I) ∧ (∑ I, K x A I) = 1 ∧
    ∀ I, K x A I ≠ 0 → I ⊆ A ∧ (∀ i ∈ I, 0 < x i) ∧ I.card ≤ 1

noncomputable def crInputMass {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∏ j ∈ A, x j) * ∏ j ∈ Aᶜ, (1 - x j)

noncomputable def crInputProb {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ A, if i ∈ A then crInputMass x A else 0

noncomputable def crJointProb {n : ℕ} (K : CRKernel n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ A, crInputMass x A * ∑ I, K x A I * (if i ∈ A ∩ I then 1 else 0)

def crBalanced {n : ℕ} (b c : ℝ) (K : CRKernel n) : Prop :=
  ∀ x, crScaledSimplex b x → crFeasibleAt K x ∧
    ∀ i, 0 < x i → c ≤ crJointProb K x i / crInputProb x i

-- [REPAIR] IMPLICIT_GUARD: Rank one implies a nonempty ground set, hence n > 0.
-- [REPAIR] SAFE_GENERALIZATION: Allow arbitrary probability kernels. Every randomized procedure induces such a kernel by its output law on each input.
def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ b c : ℝ, 0 < b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
    ∀ K : CRKernel n, crBalanced b c K → c ≤ (1 - (1 - b / n) ^ n) / b

theorem crMassTotal {n : ℕ} (x : Fin n → ℝ) :
    (∑ A, crInputMass x A) = 1 := by
  unfold crInputMass
  rw [← Fintype.prod_add x (fun j => 1 - x j)]
  exact Finset.prod_eq_one fun j _ => by rw [add_comm, sub_add_cancel]

-- Setting the exclusion weight of i to zero leaves exactly the subsets containing i.
theorem crMarginal {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : crInputProb x i = x i := by
  let g := fun j => if j = i then (0 : ℝ) else 1 - x j
  calc
    crInputProb x i = ∑ A : Finset (Fin n), (∏ j ∈ A, x j) * ∏ j ∈ Aᶜ, g j := by
      unfold crInputProb
      refine Finset.sum_congr rfl ?_
      intro A _
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        unfold crInputMass
        refine congrArg ((∏ j ∈ A, x j) * ·) (Finset.prod_congr rfl ?_)
        intro j hj
        have hji : j ≠ i := fun e => Finset.mem_compl.mp hj (e.symm ▸ hi)
        simp [g, hji]
      · have hzero : (∏ j ∈ Aᶜ, g j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp [g])
        rw [ite_eq_right hi, hzero, mul_zero]
    _ = ∏ j, (x j + g j) := (Fintype.prod_add x g).symm
    _ = ∏ j, (if j = i then x j else 1) := by
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj : j = i
      · simp [g, hj]
      · simp only [g, ite_eq_right hj]
        rw [add_comm, sub_add_cancel]
    _ = x i := Fintype.prod_ite_eq' i x

theorem crJointSum {n : ℕ} (K : CRKernel n) (x : Fin n → ℝ) :
    (∑ i, crJointProb K x i) =
      ∑ A, crInputMass x A * ∑ I, K x A I * ((A ∩ I).card : ℝ) := by
  unfold crJointProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (crInputMass x A * ·)
  refine Finset.sum_congr rfl ?_
  intro I _
  rw [← Finset.mul_sum, Finset.sum_ite_mem_eq (A ∩ I) (fun _ => (1 : ℝ))]
  simp

theorem crRankBoundAt {n : ℕ} {K : CRKernel n} {x : Fin n → ℝ}
    (hk : crFeasibleAt K x) (A : Finset (Fin n)) :
    (∑ I, K x A I * ((A ∩ I).card : ℝ)) ≤ if A = ∅ then 0 else 1 := by
  obtain ⟨hnonneg, htotal, hvalid⟩ := hk A
  calc
    _ ≤ ∑ I, K x A I * (if A = ∅ then (0 : ℝ) else 1) := by
      refine Finset.sum_le_sum ?_
      intro I _
      by_cases hz : K x A I = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_left _ (hnonneg I)
      by_cases ha : A = ∅
      · simp [ha]
      rw [ite_eq_right ha, Nat.cast_le_one]
      exact (Finset.card_le_card Finset.inter_subset_right).trans (hvalid I hz).2.2
    _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]

theorem crRankBound {n : ℕ} {K : CRKernel n} {x : Fin n → ℝ}
    (hk : crFeasibleAt K x) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) :
    (∑ i, crJointProb K x i) ≤ 1 - crInputMass x ∅ := by
  rw [crJointSum]
  calc
    _ ≤ ∑ A, (crInputMass x A - if A = ∅ then crInputMass x A else 0) := by
      refine Finset.sum_le_sum ?_
      intro A _
      have hp : 0 ≤ crInputMass x A :=
        mul_nonneg (Finset.prod_nonneg fun i _ => hx i)
          (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hx' i))
      refine (mul_le_mul_of_nonneg_left (crRankBoundAt hk A) hp).trans ?_
      by_cases ha : A = ∅ <;> simp [ha]
    _ = _ := by
      rw [Finset.sum_sub_distrib, crMassTotal, Fintype.sum_ite_eq' ∅ (crInputMass x)]

theorem prove_claim_1 : claim_1 := by
  intro n hn b c hb hb' _ _ K hk
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let x := fun _ : Fin n => b / (n : ℝ)
  have hx : ∀ i, 0 < x i := fun _ => div_pos hb hn'
  have hx' : ∀ i, x i ≤ 1 := fun _ =>
    (div_le_one₀ hn').mpr (hb'.trans (Nat.one_le_cast.mpr hn))
  have hsum : (∑ i, x i) = b := by
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ b hn'.ne'
  obtain ⟨hfeas, hbal⟩ := hk x ⟨fun i => (hx i).le, hsum.le⟩
  apply (le_div_iff₀ hb).mpr
  calc
    c * b = ∑ i, c * x i := by rw [← Finset.mul_sum, hsum]
    _ ≤ ∑ i, crJointProb K x i := by
      refine Finset.sum_le_sum ?_
      intro i _
      apply (le_div_iff₀ (hx i)).mp
      simpa only [crMarginal] using hbal i (hx i)
    _ ≤ 1 - crInputMass x ∅ := crRankBound hfeas (fun i => (hx i).le) hx'
    _ = _ := by simp [crInputMass, x]

end Audit.A11448
