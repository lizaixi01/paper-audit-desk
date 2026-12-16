import Audit.A3922
import Audit.A3922s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4315

open Audit.A3922 Audit.A3922s12 Finset

universe u v

theorem falling_nat (n k : ℕ) :
    paperFalling (n : ℝ) k = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [paperFalling]
  | succ k ih =>
    rw [paperFalling, ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    by_cases h : k ≤ n
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
      simp

theorem choose_nat (n k : ℕ) :
    paperChoose (n : ℝ) k = (n.choose k : ℝ) := by
  rw [paperChoose, falling_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem counts_map {F : Type u} {E : Type v} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] [Fintype F] [Fintype E]
    (e : F ≃+* E) (k : ℕ) (b : F) (D : Finset F) :
    subsetSumCount E k (e b) (D.map e.toEquiv.toEmbedding) = subsetSumCount F k b D := by
  unfold subsetSumCount
  rw [powersetCard_map, filter_map, card_map]
  congr 1
  apply filter_congr
  intro s _
  change (∑ x ∈ s.map e.toEquiv.toEmbedding, x) = e b ↔ _
  rw [sum_map]
  change (∑ x ∈ s, e x) = e b ↔ _
  rw [← map_sum, e.injective.eq_iff]

theorem inequality_iff (q p n k N : ℕ) (pos : 0 < q) :
    (|(q:ℤ) * N - n.choose k| ≤
      ((q:ℤ)-p) * (k+q-n-2).choose (q-n-2) * ((q/p-1).choose (k/p):ℤ)) ↔
    (|(N:ℝ) - (1/(q:ℝ)) * paperChoose (n:ℝ) k| ≤
      ((q:ℝ)-(p:ℝ))/(q:ℝ) * paperChoose ((k+q-n-2:ℕ):ℝ) (q-n-2) *
      paperChoose ((q/p-1:ℕ):ℝ) (k/p)) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast pos
  rw [choose_nat, choose_nat, choose_nat,
    show (N:ℝ) - 1 / q * (n.choose k:ℝ) = ((q:ℝ)*N-n.choose k)/q by field_simp,
    abs_div, abs_of_pos hq, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hq]
  exact_mod_cast Iff.rfl

def IntegralBound : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
    ringChar F < Fintype.card F → ∀ (D : Finset F) (k : ℕ) (b : F),
    1 ≤ k → k ≤ D.card → D.card ≤ Fintype.card F - 2 →
    |(Fintype.card F:ℤ) * subsetSumCount F k b D - D.card.choose k| ≤
    ((Fintype.card F:ℤ)-ringChar F) *
    (k+Fintype.card F-D.card-2).choose (Fintype.card F-D.card-2) *
    ((Fintype.card F/ringChar F-1).choose (k/ringChar F):ℤ)

theorem move_field : IntegralBound.{u} → IntegralBound.{v} := by
  intro h F _ _ _ hp D k b hk hd hn
  suffices ∀ (E : Type u) [Fintype E] [DecidableEq E], (E ≃ F) →
      |(Fintype.card F:ℤ) * subsetSumCount F k b D - D.card.choose k| ≤
      ((Fintype.card F:ℤ)-ringChar F) *
      (k+Fintype.card F-D.card-2).choose (Fintype.card F-D.card-2) *
      ((Fintype.card F/ringChar F-1).choose (k/ringChar F):ℤ) from
    this (ULift.{u} (Fin (Fintype.card F))) (Equiv.ulift.trans (Fintype.equivFin F).symm)
  intro E _ _ e
  let : Field E := e.field
  let f : F ≃+* E := e.ringEquiv.symm
  let : CharP E (ringChar F) := f.symm.toRingHom.charP f.symm.injective _
  have pc := ringChar.eq E (ringChar F)
  have eq := Fintype.card_congr e
  have z := h E (by rw [pc,eq]; exact hp) (D.map f.toEquiv.toEmbedding) k (f b) hk
    (by rwa [card_map]) (by rwa [card_map,eq])
  rwa [counts_map, card_map, eq, pc] at z

theorem original_integral : Audit.A3922.claim_12 ↔ IntegralBound.{0} := by
  constructor
  · intro h F _ _ _ hp D k b h1 h2 h3
    exact h F (ringChar F) hp D k b h1 h2 h3
  · intro h F _ _ _ p _ hp D k b h1 h2 h3
    rw [← ringChar.eq F p] at hp ⊢
    exact h F hp D k b h1 h2 h3

theorem second_integral : Audit.A3922s12.claim_1.{u} ↔ IntegralBound.{u} := by
  constructor
  · intro h F _ _ _ hp D k b h1 h2 h3
    exact (inequality_iff _ _ _ _ _ (Fintype.card_pos (α := F))).mpr
      (h F hp D D.card k b rfl h1 h2 h3)
  · intro h F _ _ _
    dsimp only
    intro hp D n k b hn h1 h2 h3
    subst n
    exact (inequality_iff _ _ _ _ _ (Fintype.card_pos (α := F))).mp
      (h F hp D k b h1 h2 h3)

theorem solution : Audit.A3922.claim_12 ↔ Audit.A3922s12.claim_1.{u} := by
  rw [original_integral, second_integral]
  exact ⟨move_field, move_field⟩

end Sub.S4315
