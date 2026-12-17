import Mathlib
import Audit.A5117
import Audit.A5117s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6183

open Audit A5117 A5117s16 Finset

private theorem blocks (m p : ℕ) :
    partitionsOf (univ : Finset (Fin m)) p = parts univ p := by
  ext P
  simp only [partitionsOf, parts, mem_filter, mem_univ, true_and, powerset_univ,
    subset_univ, and_true]

private theorem nine (n : ℕ) (v : Option (Fin 1) → ℕ) (l a : ℝ) :
    (equationNineSum n a l (v none + v (some 0)) : ℂ) =
      ∑ p ∈ Icc 1 n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
        ∑ B ∈ I, (B.card : ℂ) * ((l : ℂ)*totalV v)^(p-1) * attachMass I a := by
  simp only [equationNineSum, blocks, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_prod, Complex.ofReal_natCast, totalV, restV,
    Fin.sum_univ_one, attachMass, ← sum_mul]

theorem solution : A5117.claim_16 ↔ A5117s16.claim_1 := by
  constructor
  · intro h n hn u w a l ha hl
    let v : Option (Fin 1) → ℕ := fun j => j.elim u (fun _ => w)
    have hw := h n v l a hl ha
    rw [derive_defined_7 1 n v l a le_rfl hn hl ha, pow_one, ← nine] at hw
    apply Complex.ofReal_inj.mp
    simpa only [allRho, Fin.prod_univ_one, rhoForest, totalV, restV, Fin.sum_univ_one,
      v, Option.elim, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_add, Nat.cast_add] using hw.symm
  · intro h n v l a hl ha
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [restricted_zero le_rfl]
    rw [derive_defined_7 1 n v l a le_rfl hn hl ha, pow_one, ← nine]
    have hw := Complex.ofReal_inj.mpr (h n hn (v none) (v (some 0)) a l ha hl)
    simpa only [allRho, Fin.prod_univ_one, rhoForest, totalV, restV, Fin.sum_univ_one,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_add, Nat.cast_add] using hw.symm

end Sub.S6183
