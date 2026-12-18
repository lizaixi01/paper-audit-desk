import Audit.A2892
import Audit.A2892s82

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s82

open Audit.A2892s82 (IntegralMatrix power identity finiteOrder hasOrder)

def matrixEquiv : Audit.A2892.MxM ≃ IntegralMatrix where
  toFun A := ⟨A.a,A.b,A.c,A.d⟩
  invFun A := ⟨A.a,A.b,A.c,A.d⟩
  left_inv := by intro A; cases A; rfl
  right_inv := by intro A; cases A; rfl

theorem power_map (A : Audit.A2892.MxM) (k : ℕ) :
    matrixEquiv (Audit.A2892.mxPow A k) = power (matrixEquiv A) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Audit.A2892.mxPow, power, ← ih]
    rfl

theorem power_identity_iff (A : Audit.A2892.MxM) (k : ℕ) :
    Audit.A2892.mxPow A k = Audit.A2892.mxId ↔ power (matrixEquiv A) k = identity := by
  rw [← power_map]
  exact matrixEquiv.injective.eq_iff.symm

theorem finite_iff (A : Audit.A2892.MxM) :
    Audit.A2892.mxFin A ↔ finiteOrder (matrixEquiv A) := by
  unfold Audit.A2892.mxFin finiteOrder
  exact exists_congr (fun k => and_congr_right' (power_identity_iff A k))

theorem order_iff (A : Audit.A2892.MxM) (k : ℕ) :
    Audit.A2892.mxOrder A k ↔ hasOrder (matrixEquiv A) k := by
  unfold Audit.A2892.mxOrder hasOrder
  exact and_congr_right' (and_congr (power_identity_iff A k) (forall_congr' (fun j =>
    imp_congr_right (fun _ => imp_congr_right (fun _ => not_congr (power_identity_iff A j))))))

theorem group_iff (n h : ℤ) :
    (∀ M, Audit.A2892.mxOvergroup n h M ↔
      ∃ A, Audit.A2892.mxGamma (n/h) A ∧ M = Audit.A2892.mxConjugated h A) ↔
    (∀ M, Audit.A2892s82.rationalGroup n h M ↔
      ∃ A, Audit.A2892s82.belongs (n/h) A ∧ M = Audit.A2892s82.conjugate h A) := by
  constructor
  · intro hM M
    constructor
    · intro hg
      obtain ⟨A,hA,he⟩ := (hM M).mp hg
      exact ⟨matrixEquiv A,hA,he⟩
    · rintro ⟨⟨a,b,c,d⟩,hA,he⟩
      exact (hM M).mpr ⟨⟨a,b,c,d⟩,hA,he⟩
  · intro hM M
    constructor
    · intro hg
      obtain ⟨⟨a,b,c,d⟩,hA,he⟩ := (hM M).mp hg
      exact ⟨⟨a,b,c,d⟩,hA,he⟩
    · rintro ⟨A,hA,he⟩
      exact (hM M).mpr ⟨matrixEquiv A,hA,he⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2892.claim_82 ↔ Audit.A2892s82.claim_1 := by
  unfold Audit.A2892.claim_82 Audit.A2892s82.claim_1 Audit.A2892.mxQhyp
  constructor
  · intro h n j hn hj hd h24 hc
    obtain ⟨hinc,hcon,hfin⟩ := h n j ⟨hn,hj,hd,h24,hc⟩
    refine ⟨hinc,(group_iff n j).mp hcon,?_⟩
    rintro ⟨a,b,c,d⟩ hA
    let M : Audit.A2892.MxM := ⟨a,b,c,d⟩
    obtain ⟨hf,ho⟩ := hfin M hA
    constructor
    · intro p q r hp hD hfix
      exact (finite_iff M).mp (hf ⟨p,q,r,0,0⟩ hp hD hfix)
    · intro H
      rcases ho ((finite_iff M).mpr H) with H2 | H4 | H6
      · exact Or.inl ((order_iff M 2).mp H2)
      · exact Or.inr (Or.inl ((order_iff M 4).mp H4))
      · exact Or.inr (Or.inr ((order_iff M 6).mp H6))
  · intro h n j ⟨hn,hj,hd,h24,hc⟩
    obtain ⟨hinc,hcon,hfin⟩ := h n j hn hj hd h24 hc
    refine ⟨hinc,(group_iff n j).mpr hcon,?_⟩
    intro A hA
    obtain ⟨hf,ho⟩ := hfin (matrixEquiv A) hA
    constructor
    · intro t hp hD hfix
      exact (finite_iff A).mpr (hf t.f t.g t.l hp hD hfix)
    · intro H
      rcases ho ((finite_iff A).mp H) with H2 | H4 | H6
      · exact Or.inl ((order_iff A 2).mpr H2)
      · exact Or.inr (Or.inl ((order_iff A 4).mpr H4))
      · exact Or.inr (Or.inr ((order_iff A 6).mpr H6))

end Sub.S2892s82
