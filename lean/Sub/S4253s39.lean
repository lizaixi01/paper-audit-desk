import Audit.A4253
import Audit.A4253s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4253s39

open Filter
open scoped Classical

private theorem codegree_agrees {n : ℕ} (H : Audit.A4253.BMSGraph n)
    (k : ℕ) (c p : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) :
    Audit.A4253.bmsCodegreeBound k H c p ↔
      ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin n), T.card = l →
        (Audit.A4253s39.multiDeg H T : ℝ) ≤ c * p ^ (l - 1) * ((H.card : ℝ) / n) := by
  unfold Audit.A4253.bmsCodegreeBound Audit.A4253.bmsMaximumDegree
  have bound (j : ℕ) : 0 ≤ c * p ^ (j - 1) * ((H.card : ℝ) / n) :=
    mul_nonneg (mul_nonneg hc (pow_nonneg hp _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  constructor
  · intro h l hlo hhi T hT
    have hmax := (Nat.le_floor_iff (bound l)).mpr (h l hlo hhi)
    apply (Nat.le_floor_iff (bound l)).mp
    exact Finset.sup_le_iff.mp hmax T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩)
  · intro h l hlo hhi
    apply (Nat.le_floor_iff (bound l)).mp
    exact Finset.sup_le_iff.mpr fun T hT =>
      (Nat.le_floor_iff (bound l)).mpr (h l hlo hhi T (Finset.mem_powersetCard.mp hT).2)

private theorem probability_agrees (n : ℕ) (q : ℝ) (P : Finset (Fin n) → Prop) :
    (∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
      if P W then q ^ W.card * (1 - q) ^ (n - W.card) else 0) = Audit.A4253s39.probSubset n q P := by
  rw [Audit.A4253s39.probSubset, Finset.powerset_univ]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4253.claim_39 ↔ Audit.A4253s39.claim_1 := by
  unfold Audit.A4253.claim_39 Audit.A4253s39.claim_1
  constructor
  · intro first k v hv H hu α ha₀ ha₁ c hc p hp hdenseDegree hdense δ hδ
    have hDegree : ∀ᶠ n in atTop, Audit.A4253.bmsCodegreeBound k (H n) c (p n) :=
      hdenseDegree.mono fun n h => (codegree_agrees (H n) k c (p n) hc.le (hp n).1).mpr h
    obtain ⟨C,hC,h⟩ := first k v H hv hu α c ha₀ ha₁ hc p hp hDegree hdense δ hδ
    refine ⟨C,hC,?_⟩
    intro q hq hqC hlim
    let P := fun n (W : Finset (Fin (v n))) =>
      (Audit.A4253s39.inducedIndepNum (H n) W : ℝ) ≤ (α + δ) * q n * v n
    have heq := funext fun n => probability_agrees (v n) (q n) (P n)
    change Tendsto (fun n => Audit.A4253s39.probSubset (v n) (q n) (P n)) atTop (nhds 1)
    rw [← heq]
    exact h q hq hqC hlim
  · intro second k v H hv hu α c ha₀ ha₁ hc p hp hdenseDegree hdense δ hδ
    have hDegree := hdenseDegree.mono fun n h =>
      (codegree_agrees (H n) k c (p n) hc.le (hp n).1).mp h
    obtain ⟨C,hC,h⟩ := second k v hv H hu α ha₀ ha₁ c hc p hp hDegree hdense δ hδ
    refine ⟨C,hC,?_⟩
    intro q hq hqC hlim
    let P := fun n (W : Finset (Fin (v n))) =>
      (Audit.A4253s39.inducedIndepNum (H n) W : ℝ) ≤ (α + δ) * q n * v n
    have heq := funext fun n => probability_agrees (v n) (q n) (P n)
    change Tendsto (fun n => ∑ W ∈ (Finset.univ : Finset (Fin (v n))).powerset,
      if P n W then (q n) ^ W.card * (1 - q n) ^ (v n - W.card) else 0) atTop (nhds 1)
    rw [heq]
    exact h q hq hqC hlim

end Sub.S4253s39
