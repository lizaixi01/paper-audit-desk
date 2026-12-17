import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s105

abbrev GF4 := QuadraticAlgebra (ZMod 2) 1 1

instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

instance : Fintype GF4 :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm

def hammingWeight {n : ℕ} (u : Fin n → GF4) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ 0)).card

def traceInner {n : ℕ} (u v : Fin n → GF4) : GF4 :=
  ∑ i : Fin n, (u i * (v i) ^ 2 + (u i) ^ 2 * v i)

def traceDual {n : ℕ} (C : AddSubgroup (Fin n → GF4)) : AddSubgroup (Fin n → GF4) where
  carrier := {u | ∀ v ∈ C, traceInner u v = 0}
  zero_mem' := fun v _ => by simp [traceInner]
  add_mem' := by
    intro u₁ u₂ hu₁ hu₂ v hv
    have hadd : traceInner (u₁ + u₂) v = traceInner u₁ v + traceInner u₂ v := by
      unfold traceInner
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.add_apply]
      have hsq : (u₁ i + u₂ i) ^ 2 = (u₁ i) ^ 2 + (u₂ i) ^ 2 := by
        have h2 : (2 : GF4) = 0 := by decide
        calc (u₁ i + u₂ i) ^ 2 = (u₁ i) ^ 2 + 2 * u₁ i * u₂ i + (u₂ i) ^ 2 := by ring
          _ = (u₁ i) ^ 2 + (u₂ i) ^ 2 := by rw [h2]; ring
      rw [hsq]
      ring
    rw [hadd, hu₁ v hv, hu₂ v hv, add_zero]
  neg_mem' := by
    intro u hu v hv
    have hneg : traceInner (-u) v = -traceInner u v := by
      unfold traceInner
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hneg1 : (-u i) ^ 2 = -(u i) ^ 2 := by
        have h2 : (2 : GF4) = 0 := by decide
        have h0 : (u i) ^ 2 + (u i) ^ 2 = 0 := by
          calc (u i) ^ 2 + (u i) ^ 2 = 2 * (u i) ^ 2 := by ring
            _ = 0 := by rw [h2, zero_mul]
        calc (-u i) ^ 2 = (u i) ^ 2 := neg_sq (u i)
          _ = -(u i) ^ 2 := eq_neg_of_add_eq_zero_left h0
      simp only [Pi.neg_apply, hneg1]
      ring
    rw [hneg, hu v hv, neg_zero]

def hasQuantumCode (n k d : ℕ) : Prop :=
  ∃ C : AddSubgroup (Fin n → GF4),
    Nat.card C = 2 ^ (n - k) ∧
    (∀ u ∈ C, ∀ v ∈ C, traceInner u v = 0) ∧
    (if k = 0 then ∀ u ∈ C, u ≠ 0 → d ≤ hammingWeight u
     else ∀ u ∈ traceDual C, u ∉ C → d ≤ hammingWeight u)

def claim_1 : Prop :=
  ¬ hasQuantumCode 7 0 4 ∧
  ¬ hasQuantumCode 15 4 5 ∧
  ¬ hasQuantumCode 15 7 4 ∧
  ¬ hasQuantumCode 16 8 4 ∧
  ¬ hasQuantumCode 19 3 3 ∧
  ¬ hasQuantumCode 22 14 4 ∧
  ¬ hasQuantumCode 25 0 10

end Audit.A4037s105
