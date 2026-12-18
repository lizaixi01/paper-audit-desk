import Audit.A3140
import Audit.A3140s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3140s2

theorem dimension_card {p : ℕ} [Fact p.Prime] (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (m : ℕ) : Fintype.card F = p^m ↔ Module.finrank (ZMod p) F = m := by
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  exact ⟨fun h => Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt h, fun h => congrArg (p^·) h⟩

theorem radical_iff {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) (y : F) :
    y ∈ Audit.A3140.quadRadical Q ↔ ∀ x : F, Q (x+y) - Q x - Q y = 0 := by
  unfold Audit.A3140.quadRadical
  rw [LinearMap.mem_ker]
  constructor
  · intro h x
    have he := congrArg (fun u : F →ₗ[ZMod p] ZMod p => u x) h
    rw [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_comm, QuadraticMap.polar] at he
    exact he
  · intro h
    ext x
    rw [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_comm, QuadraticMap.polar]
    exact h x

theorem rank_iff {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) (m : ℕ) (hm : Module.finrank (ZMod p) F = m) :
    Audit.A3140.quadRank Q = m ↔ (∀ y : F, (∀ x : F, Q (x+y)-Q x-Q y=0) → y=0) := by
  unfold Audit.A3140.quadRank
  constructor
  · intro h y hy
    have hsub := Nat.sub_add_cancel (Submodule.finrank_le (Audit.A3140.quadRadical Q))
    rw [h,hm] at hsub
    have hz : Module.finrank (ZMod p) (Audit.A3140.quadRadical Q) = 0 :=
      Nat.add_left_cancel (hsub.trans (Nat.add_zero m).symm)
    have hb := Submodule.finrank_eq_zero.mp hz
    have hy' : y ∈ Audit.A3140.quadRadical Q := (radical_iff Q y).mpr hy
    rw [hb] at hy'
    exact (Submodule.mem_bot (R := ZMod p)).mp hy'
  · intro h
    have hb : Audit.A3140.quadRadical Q = ⊥ :=
      (Submodule.eq_bot_iff _).mpr (fun y hy => h y ((radical_iff Q y).mp hy))
    rw [hb, finrank_bot, Nat.sub_zero,hm]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3140.claim_2 ↔ Audit.A3140s2.claim_1 := by
  unfold Audit.A3140.claim_2 Audit.A3140s2.claim_1
  constructor
  · intro h p m _ hp hm F _ _ _ hF Q hQ lam
    exact h p m hp hm F ((dimension_card F m).mpr hF) Q ((rank_iff Q m hF).mpr hQ) lam
  · intro h p m _ hp hm F _ _ _ hF Q hQ lam
    have hd := (dimension_card F m).mp hF
    exact h p m hp hm F hd Q ((rank_iff Q m hd).mp hQ) lam

end Sub.S3140s2
