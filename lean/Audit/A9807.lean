import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9807

open Finset Equiv Equiv.Perm

noncomputable def timesMod (m : ℕ) (a : ℤ) (h : IsCoprime (m : ℤ) a) :
    Perm (ZMod m) := ((ZMod.isUnit_intCast_iff_isCoprime a m).mpr h).unit.mulLeft

theorem timesMod_apply {m : ℕ} {a : ℤ} {h : IsCoprime (m : ℤ) a} (x : ZMod m) :
    timesMod m a h x = a * x := rfl

/-- Addition by one is a full cycle. Iterating in either direction gives
    the sign of any translation, including a negative carry. -/
theorem translate_sign (d : ℕ) [NeZero d] (c : ℤ) :
    sign (Equiv.addLeft (c : ZMod d)) = ((-1 : ℤˣ) ^ (d - 1)) ^ c := by
  have h1 : sign (Equiv.addLeft (1 : ZMod d)) = (-1 : ℤˣ) ^ (d - 1) := by
    rw [← sign_finRotate d]
    symm
    apply sign_eq_sign_of_equiv _ _ (ZMod.finEquiv d).toEquiv
    intro i
    change ZMod.finEquiv d (finRotate d i) = 1 + ZMod.finEquiv d i
    rw [finRotate_apply, map_add, map_one, add_comm]
  induction c using Int.induction_on with
  | zero => simp
  | succ i ih => rw [Int.cast_add, Int.cast_one, Equiv.addLeft_add, Perm.sign_mul,
      ih, h1, zpow_add, zpow_one]
  | pred i ih =>
    have hn : Equiv.addLeft (-1 : ZMod d) = (Equiv.addLeft (1 : ZMod d))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← Equiv.addLeft_add, neg_add_cancel, Equiv.addLeft_zero]
    rw [sub_eq_add_neg, Int.cast_add, Int.cast_neg 1, Int.cast_one,
      Equiv.addLeft_add, Perm.sign_mul, ih, hn, map_inv, h1, zpow_add, zpow_neg_one]

/-- Residue i + b j, with 0 ≤ i < b and 0 ≤ j < d. No coprimality between
    b and d is needed. -/
noncomputable def residueDigits (b d : ℕ) [NeZero b] [NeZero d] :
    ZMod b × ZMod d ≃ ZMod (b * d) :=
  Equiv.ofBijective (fun z => ((z.1.val + b * z.2.val : ℕ) : ZMod (b * d))) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simp only [Fintype.card_prod, ZMod.card]⟩
    intro y
    have hd : y.val / b < d := (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr
      (by rw [mul_comm d b]; exact y.val_lt)
    refine ⟨(↑y.val, ↑(y.val / b)), ?_⟩
    dsimp
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hd, Nat.mod_add_div, ZMod.natCast_zmod_val])

theorem residueDigits_apply {b d : ℕ} [NeZero b] [NeZero d] (u v : ℤ) :
    residueDigits b d ((u : ZMod b), (v : ZMod d)) =
      ((u % b + (b : ℤ) * v : ℤ) : ZMod (b * d)) := by
  change (( ((u : ZMod b).val + b * (v : ZMod d).val : ℕ)) : ZMod (b * d)) = _
  rw [← Int.cast_natCast, Int.natCast_add, Int.natCast_mul, ZMod.val_intCast,
    ZMod.val_intCast, Int.emod_def v]
  push_cast
  have hz : (b : ZMod (b * d)) * d = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
  linear_combination -((v / d : ℤ) : ZMod (b * d)) * hz

theorem digit_sign {b d : ℕ} [NeZero b] [NeZero d] {a : ℤ}
    (hb : IsCoprime (b : ℤ) a) (hd : IsCoprime (d : ℤ) a)
    (h : IsCoprime ((b * d : ℕ) : ℤ) a) :
    sign (timesMod (b * d) a h) =
      sign (timesMod b a hb) ^ d *
      ((∏ i : ZMod b, ((-1 : ℤˣ) ^ (d - 1)) ^ (a * (i.val : ℤ) / b)) *
        sign (timesMod d a hd) ^ b) := by
  let low := prodCongrLeft fun _ : ZMod d => timesMod b a hb
  let high := prodCongrRight fun i : ZMod b =>
    Equiv.addLeft (((a * (i.val : ℤ) / b : ℤ)) : ZMod d) * timesMod d a hd
  have he : sign (low * high) = sign (timesMod (b * d) a h) := by
    apply sign_eq_sign_of_equiv _ _ (residueDigits b d)
    rintro ⟨i, j⟩
    let u := a * (i.val : ℤ)
    let v := u / b + a * (j.val : ℤ)
    have hel : (low * high) (i, j) = ((u : ZMod b), (v : ZMod d)) := by
      change ((a : ZMod b) * i, ((u / b : ℤ) : ZMod d) + (a : ZMod d) * j) = _
      dsimp [v, u]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hel, residueDigits_apply, timesMod_apply]
    have eqn : u % b + (b : ℤ) * v = a * ((i.val + b * j.val : ℕ) : ℤ) := by
      dsimp [v]
      rw [mul_add, ← add_assoc, Int.emod_add_mul_ediv]
      dsimp [u]
      ring
    rw [eqn, Int.cast_mul, Int.cast_natCast]
    rfl
  rw [← he, Perm.sign_mul]
  simp only [low, high, sign_prodCongrLeft, sign_prodCongrRight, Perm.sign_mul, translate_sign,
    prod_mul_distrib, prod_const, card_univ, ZMod.card]

theorem even_modulus_sign (a : ℤ) (d : ℕ) [NeZero d]
    (h : IsCoprime ((2 * d : ℕ) : ℤ) a) :
    sign (timesMod (2 * d) a h) = ((-1 : ℤˣ) ^ (d - 1)) ^ ((a - 1) / 2 : ℤ) := by
  have h' := h
  rw [Nat.cast_mul, IsCoprime.mul_left_iff] at h'
  have ha : (a : ZMod 2) = 1 := by
    have hu := ((ZMod.isUnit_intCast_iff_isCoprime a 2).mpr h'.1).ne_zero
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hu
  have ha' : a % 2 = 1 := by
    have he := ZMod.val_intCast (n := 2) a
    rw [ha, ZMod.val_one] at he
    norm_num at he
    exact he.symm
  have hlo : timesMod 2 a h'.1 = 1 := by
    ext i
    rw [timesMod_apply, ha, one_mul, Perm.one_apply]
  rw [digit_sign h'.1 h'.2, hlo, Perm.sign_one, one_pow, one_mul, Int.units_pow_two, mul_one]
  rw [← Equiv.prod_comp (ZMod.finEquiv 2).toEquiv, Fin.prod_univ_two]
  have he : (ZMod.finEquiv 2).toEquiv 0 = 0 := map_zero (ZMod.finEquiv 2)
  have he' : (ZMod.finEquiv 2).toEquiv 1 = 1 := map_one (ZMod.finEquiv 2)
  rw [he, he', ZMod.val_zero, ZMod.val_one]
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
    Int.zero_ediv, zpow_zero, one_mul]
  rw [show a / 2 = (a - 1) / 2 by omega]

theorem negEven (m : ℕ) [NeZero m] (h : Even m) :
    sign (Equiv.neg (ZMod m)) = (-1 : ℤˣ) ^ (m / 2 - 1) := by
  obtain ⟨d,hd⟩ := h
  rw [← two_mul] at hd
  subst m
  let _ : NeZero d := ⟨(Nat.pos_of_mul_pos_left (NeZero.pos (2 * d))).ne'⟩
  have hcp : IsCoprime ((2 * d : ℕ) : ℤ) (-1) := isCoprime_one_right.neg_right
  have he : timesMod (2 * d) (-1) hcp = Equiv.neg (ZMod (2 * d)) := by
    ext j
    rw [timesMod_apply, Int.cast_neg, Int.cast_one, neg_one_mul]
    rfl
  rw [← he, even_modulus_sign, show ((-1 - 1) / 2 : ℤ) = -1 by decide,
    zpow_neg_one, Int.units_inv_eq_self, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

-- [REPAIR] IMPLICIT_GUARD: the power in L221 has the ordinary integer
-- exponent (q+1)/2, so it is evaluated for odd q (as in L147 and L177).
-- [REPAIR] SAFE_GENERALIZATION: the first equality holds for every finite
-- field. Neither equality needs the congruence in Theorem 1.1.
def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    [NeZero (q - 1)], Fintype.card K = q →
    sign (Equiv.inv Kˣ) = sign (Equiv.neg (ZMod (q - 1))) ∧
    (Odd q → sign (Equiv.neg (ZMod (q - 1))) = (-1 : ℤˣ) ^ ((q + 1) / 2))

/-- Use the cyclic group identification to transport inversion to negation.
    The conjugating bijection sends the exponent j to the corresponding power. -/
theorem prove_claim_1 : claim_1 := by
  intro K _ _ _ q _ hq
  have hq' : 1 < q := hq ▸ Fintype.one_lt_card
  have hc : Nat.card (Multiplicative (ZMod (q - 1))) = Nat.card Kˣ := by
    change Nat.card (ZMod (q - 1)) = _
    rw [Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_units, hq]
  let g := mulEquivOfCyclicCardEq hc
  constructor
  · symm
    apply sign_eq_sign_of_equiv _ _ (Multiplicative.ofAdd.trans g.toEquiv)
    intro j
    change g ((Multiplicative.ofAdd j)⁻¹) = (g (Multiplicative.ofAdd j))⁻¹
    exact map_inv g _
  · intro ho
    have hodd := Nat.odd_iff.mp ho
    rw [negEven (q - 1) (by rw [Nat.even_iff]; omega)]
    rw [show (q + 1) / 2 = ((q - 1) / 2 - 1) + 2 by omega,
      pow_add, Int.units_pow_two, mul_one]

end Audit.A9807
