import Audit.A4030
import Audit.A4030s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6102

theorem solution : Audit.A4030.claim_51 ↔ Audit.A4030s51.claim_1 := by
  have bridge (p c k n m : ℕ) (hp : p ≠ 0) :
      ((n : ℚ) = ((Nat.choose (p - c) k : ℚ) -
        (-1 : ℚ) ^ k * Nat.choose (k + c - 1) k) / (p : ℚ) + (-1 : ℚ) ^ k * m) ↔
      ((p : ℤ) * n = (Nat.choose (p - c) k : ℤ) - (-1 : ℤ) ^ k *
        Nat.choose (k + c - 1) k + (p : ℤ) * (-1 : ℤ) ^ k * m) := by
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    rw [← sub_eq_iff_eq_add, eq_div_iff h, mul_comm _ (p : ℚ), mul_sub,
      ← mul_assoc, sub_eq_iff_eq_add]
    constructor <;> intro he <;> exact_mod_cast he
  constructor
  · intro h p inst D k b hk hd hs
    have hp := inst.out.pos
    obtain ⟨m, hm, hm', he⟩ := h (ZMod p) p (ZMod.card p) (p-D.card) D
      (by omega) (by omega) k b hk hd
    refine ⟨m.toNat, Nat.zero_le _, by omega, ?_⟩
    apply (bridge p (p-D.card) k _ _ (by omega)).mpr
    rw [Int.toNat_of_nonneg hm]
    exact he
  · intro h F _ _ _ p _ hp c D hc hd k b hk hk'
    have nz : p ≠ 0 := by omega
    let _ : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero F nz⟩
    let e : F ≃+* ZMod p := (ZMod.ringEquiv F hp).symm
    let f := e.toEquiv.toEmbedding
    have cnt : Audit.A4030s51.N k (e b) (D.map f) = Audit.A4030.numS k b D := by
      unfold Audit.A4030s51.N Audit.A4030.numS Audit.A4030.subsetsS
      rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro s _
      change (∑ x ∈ s.map f, x) = e b ↔ (∑ x ∈ s, x) = b
      rw [Finset.sum_map]
      change (∑ x ∈ s, e x) = e b ↔ _
      rw [← map_sum, e.injective.eq_iff]
    have hc' : p - (D.map f).card = c := by rw [Finset.card_map]; omega
    have hh := h p (D.map f) k (e b) hk (by rwa [Finset.card_map])
      (by rw [Finset.card_map]; omega)
    dsimp only at hh
    rw [hc', cnt] at hh
    obtain ⟨m, _, hm, he⟩ := hh
    exact ⟨m, by omega, by omega, (bridge p c k _ m nz).mp he⟩

end Sub.S6102
