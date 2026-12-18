import Audit.A2889
import Audit.A2889s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2889s19

private theorem quantum_agrees (q n : ℕ) (K d c : ℤ) :
    Audit.A2889.qMDS q n K d c ↔ Audit.A2889s19.mdsQuantum q n K d c := by
  unfold Audit.A2889.qMDS Audit.A2889.qEA Audit.A2889.qCan
    Audit.A2889s19.mdsQuantum Audit.A2889s19.quantum
  constructor
  · rintro ⟨⟨hK,hd,hc,hd',U,hU,hD⟩,hbound⟩
    let V : Audit.A2889s19.Encoding q n K.toNat c.toNat := fun x i b => U i b x
    refine ⟨⟨hK,hd,hc,hd',V,?_,?_⟩,hbound⟩
    · intro i j a b
      exact hU i a j b
    · intro S hS a b
      obtain ⟨t,ht,htrace⟩ := hD S hS a b
      exact ⟨t,htrace,ht⟩
  · rintro ⟨⟨hK,hd,hc,hd',U,hU,hD⟩,hbound⟩
    let V : Audit.A2889.QEncoder q n K.toNat c.toNat := fun i b x => U x i b
    refine ⟨⟨hK,hd,hc,hd',V,?_,?_⟩,hbound⟩
    · intro i a j b
      exact hU i j a b
    · intro S hS a b
      obtain ⟨t,htrace,ht⟩ := hD S hS a b
      exact ⟨t,ht,htrace⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2889.claim_19 ↔ Audit.A2889s19.claim_1 := by
  unfold Audit.A2889.claim_19 Audit.A2889s19.claim_1
  constructor
  · intro h q n k hq hq₂ hn hk₁ hk₂
    obtain ⟨hC,h1,h2⟩ := h q hq₂ hq n hn k hk₁ hk₂
    exact ⟨hC,(quantum_agrees _ _ _ _ _).mp h1,(quantum_agrees _ _ _ _ _).mp h2⟩
  · intro h q hq₂ hq n hn k hk₁ hk₂
    obtain ⟨hC,h1,h2⟩ := h q n k hq hq₂ hn hk₁ hk₂
    exact ⟨hC,(quantum_agrees _ _ _ _ _).mpr h1,(quantum_agrees _ _ _ _ _).mpr h2⟩

end Sub.S2889s19
