import Audit.A10861
import Audit.A10861s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10876

open scoped Classical

private theorem countEq133 (A : Set ℕ) (h : ∀ a ∈ A, Nat.Prime a) (n : ℕ) :
    (A ∩ {p : ℕ | p.Prime ∧ p ∈ Set.Icc 1 n}).ncard =
      ((Finset.Icc 1 n).filter (fun p => p ∈ A)).card := by
  have e : A ∩ {p : ℕ | p.Prime ∧ p ∈ Set.Icc 1 n} =
      (↑((Finset.Icc 1 n).filter (fun p => p ∈ A)) : Set ℕ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,Finset.mem_coe,
      Finset.mem_filter,Finset.mem_Icc,Set.mem_Icc]
    exact ⟨fun t => ⟨t.2.2,t.1⟩,fun t => ⟨t.2,h p t.2,t.1⟩⟩
  rw [e,Set.ncard_coe_finset]

theorem solution : Audit.A10861.claim_1 ↔ Audit.A10861s1.claim_1 := by
  constructor
  · rintro h A p ⟨a,t,f⟩
    refine h A (fun {x} u => p x u) ⟨a,t,?_⟩
    intro M
    obtain ⟨n,k,b,e⟩ := f M
    refine ⟨n,k.le,b,?_⟩
    rwa [countEq133 A p n]
  · rintro h A p ⟨a,t,f⟩
    have q : ∀ b ∈ A,Nat.Prime b := fun _ t => p t
    refine h A q ⟨a,t,?_⟩
    intro M
    obtain ⟨n,k,b,e⟩ := f (M+1)
    rw [countEq133 A q n] at e
    exact ⟨n,k,b,e⟩

end Sub.S10876
