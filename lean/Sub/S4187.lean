import Mathlib
import Audit.A4159
import Audit.A4159s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4187

open Audit.A4159

/- Decode the four coefficient bits in the basis with root a. -/
variable {K : Type} [Field K]

def digitValue (b : Bool) (t : K) : K := if b then t else 0

def decode (a : K) (x : ℕ) : K :=
  digitValue (x.testBit 0) 1 + digitValue (x.testBit 1) a +
  digitValue (x.testBit 2) (a^2) + digitValue (x.testBit 3) (a^3)

theorem decode_zero (a : K) : decode a 0 = 0 := by
  simp [decode, digitValue]

theorem decode_one (a : K) : decode a 1 = 1 := by
  norm_num [decode, digitValue, Nat.testBit]

theorem decode_two (a : K) : decode a 2 = a := by
  norm_num [decode, digitValue, Nat.testBit]

theorem xt_bits (x : ℕ) (h : x < 16) :
    f16Xt x < 16 ∧
    (f16Xt x).testBit 0 = x.testBit 3 ∧
    (f16Xt x).testBit 1 = (x.testBit 0 ^^ x.testBit 3) ∧
    (f16Xt x).testBit 2 = x.testBit 1 ∧
    (f16Xt x).testBit 3 = x.testBit 2 := by
  have hh : ∀ i : Fin 16, f16Xt i.val < 16 ∧
      (f16Xt i.val).testBit 0 = i.val.testBit 3 ∧
      (f16Xt i.val).testBit 1 = (i.val.testBit 0 ^^ i.val.testBit 3) ∧
      (f16Xt i.val).testBit 2 = i.val.testBit 1 ∧
      (f16Xt i.val).testBit 3 = i.val.testBit 2 := by decide
  exact hh ⟨x,h⟩

theorem half_bits (y : ℕ) (h : y < 16) :
    y.testBit 0 = decide (y%2 = 1) ∧
    (y/2).testBit 0 = y.testBit 1 ∧ (y/2).testBit 1 = y.testBit 2 ∧
    (y/2).testBit 2 = y.testBit 3 ∧ (y/2).testBit 3 = false := by
  have hh : ∀ i : Fin 16, i.val.testBit 0 = decide (i.val%2 = 1) ∧
      (i.val/2).testBit 0 = i.val.testBit 1 ∧ (i.val/2).testBit 1 = i.val.testBit 2 ∧
      (i.val/2).testBit 2 = i.val.testBit 3 ∧ (i.val/2).testBit 3 = false := by decide
  exact hh ⟨y,h⟩

theorem decode_half (a : K) (y : ℕ) (h : y < 16) :
    decode a y = a * decode a (y/2) + if y%2 = 1 then 1 else 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := half_bits y h
  unfold decode
  rw [h0,h1,h2,h3,h4]
  simp [digitValue, mul_add, mul_ite]
  ring
theorem two_of_card [Fintype K] (h : Fintype.card K = 16) : CharP K 2 := by
  have hc : ringChar K = 2 := FiniteField.even_card_iff_char_two.mpr (by rw [h])
  exact hc ▸ ringChar.charP K

theorem digit_xor [CharP K 2] (b c : Bool) (v : K) :
    digitValue (b ^^ c) v = digitValue b v + digitValue c v := by
  cases b <;> cases c <;> simp [digitValue, CharTwo.add_self_eq_zero]

theorem decode_add [CharP K 2] (a : K) (x y : ℕ) :
    decode a (x ^^^ y) = decode a x + decode a y := by
  simp only [decode, Nat.testBit_xor, digit_xor]
  abel

theorem decode_xt [CharP K 2] (a : K) (ha : a^4 + a + 1 = 0)
    (x : ℕ) (hx : x < 16) : decode a (f16Xt x) = a * decode a x := by
  have h4 : a^4 = a + 1 := sub_eq_zero.mp (by rw [CharTwo.sub_eq_add, ← add_assoc, ha])
  obtain ⟨_,h0,h1,h2,h3⟩ := xt_bits x hx
  unfold decode
  rw [h0,h1,h2,h3,digit_xor]
  simp only [digitValue, mul_add, mul_ite, mul_zero, mul_one, ← pow_succ', h4]
  split_ifs <;> ring

theorem decode_aux [CharP K 2] (a : K) (ha : a^4 + a + 1 = 0)
    (n x y : ℕ) (hx : x < 16) (hy : y < 16) (hn : y < 2^n) :
    f16MulAux n x y < 16 ∧ decode a (f16MulAux n x y) = decode a x * decode a y := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero] at hn
    have : y = 0 := by omega
    subst y
    simp [f16MulAux, decode_zero]
  | succ n ih =>
    rw [pow_succ] at hn
    obtain ⟨hb,hr⟩ := ih (f16Xt x) (y/2) (xt_bits x hx).1 (by omega) (by omega)
    rw [decode_xt a ha x hx] at hr
    rw [decode_half a y hy]
    simp only [f16MulAux]
    split
    · exact ⟨Nat.xor_lt_two_pow (n := 4) hb hx, by rw [decode_add,hr]; ring⟩
    · exact ⟨hb, by rw [hr]; ring⟩

theorem decode_mul [CharP K 2] (a : K) (ha : a^4 + a + 1 = 0)
    (x y : ℕ) (hx : x < 16) (hy : y < 16) :
    f16Mul x y < 16 ∧ decode a (f16Mul x y) = decode a x * decode a y :=
  decode_aux a ha 5 x y hx hy (by omega)

theorem code_inverse (x : ℕ) (hx : x < 16) (hz : x ≠ 0) :
    ∃ y : Fin 16, f16Mul x y.val = 1 := by
  have h : ∀ i : Fin 16, i.val ≠ 0 → ∃ j : Fin 16, f16Mul i.val j.val = 1 := by decide
  exact h ⟨x,hx⟩ hz

theorem decode_eq_zero [CharP K 2] (a : K) (ha : a^4 + a + 1 = 0)
    (x : ℕ) (hx : x < 16) : decode a x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ decode_zero a⟩
  by_contra hn
  obtain ⟨y,hy⟩ := code_inverse x hx hn
  have hxy := (decode_mul a ha x y hx y.isLt).2
  rw [hy,decode_one,h,zero_mul] at hxy
  exact one_ne_zero hxy

theorem decode_bijective [CharP K 2] [Fintype K] (hK : Fintype.card K = 16)
    (a : K) (ha : a^4 + a + 1 = 0) :
    Function.Bijective (fun i : Fin 16 => decode a i.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hK]⟩
  intro i j hij
  change decode a i.val = decode a j.val at hij
  apply Fin.ext
  apply Nat.xor_eq_zero_iff.mp
  apply (decode_eq_zero a ha _ (Nat.xor_lt_two_pow (n := 4) i.isLt j.isLt)).mp
  rw [decode_add,hij,CharTwo.add_self_eq_zero]

open Polynomial in
theorem quartic_root [CharP K 2] [Fintype K] (hK : Fintype.card K = 16) :
    ∃ a : K, a^4 + a + 1 = 0 := by
  have hd : (X^4 - X : Polynomial K).natDegree = 4 :=
    natDegree_X_pow_sub_X (by decide)
  have hne : (X^4 - X : Polynomial K) ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    contradiction
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_of_natDegree_lt_card
    (X^4 - X : Polynomial K) hne (by rw [hd, Cardinal.mk_fintype, hK]; norm_num)
  rw [eval_sub, eval_pow, eval_X, CharTwo.sub_eq_add] at hx
  have h16 := FiniteField.pow_card x
  rw [hK] at h16
  have hb : (x^4 + x)^4 = x^4 + x := by
    rw [show 4 = 2^2 from rfl, add_pow_char_pow, ← pow_mul]
    change x^16 + x^4 = x^4 + x
    rw [h16,add_comm]
  refine ⟨x / (x^4 + x), ?_⟩
  rw [div_pow, hb, ← add_div, div_self hx, CharTwo.add_self_eq_zero]

def bitAS (x : ℕ) := f16Sq x ^^^ x

def bitEquation (x y : ℕ) :=
  f16Sq (bitAS x) ^^^ f16Mul (bitAS x) (bitAS y) ^^^ f16Sq (bitAS y) ^^^ 2

def quarticValue (a x y : K) : K :=
  (x^2 + x)^2 + (x^2 + x) * (y^2 + y) + (y^2 + y)^2 + a

theorem decode_as [CharP K 2] (a : K) (ha : a^4 + a + 1 = 0)
    (x : ℕ) (hx : x < 16) :
    bitAS x < 16 ∧ decode a (bitAS x) = (decode a x)^2 + decode a x := by
  obtain ⟨hb,hr⟩ := decode_mul a ha x x hx hx
  refine ⟨Nat.xor_lt_two_pow (n := 4) hb hx, ?_⟩
  rw [bitAS,f16Sq,decode_add,hr,pow_two]

theorem point_transfer [CharP K 2] (a : K) (ha : a^4 + a + 1 = 0)
    (i j : Fin 16) :
    (bitEquation i j == 0) = true ↔ quarticValue a (decode a i) (decode a j) = 0 := by
  obtain ⟨hi,ei⟩ := decode_as a ha i i.isLt
  obtain ⟨hj,ej⟩ := decode_as a ha j j.isLt
  obtain ⟨hii,eii⟩ := decode_mul a ha _ _ hi hi
  obtain ⟨hij,eij⟩ := decode_mul a ha _ _ hi hj
  obtain ⟨hjj,ejj⟩ := decode_mul a ha _ _ hj hj
  have hb : bitEquation i j < 16 :=
    Nat.xor_lt_two_pow (n := 4) (Nat.xor_lt_two_pow
      (Nat.xor_lt_two_pow hii hij) hjj) (by decide)
  rw [beq_iff_eq, ← decode_eq_zero a ha _ hb]
  simp only [bitEquation, f16Sq, decode_add, eii, eij, ejj, ei, ej, decode_two,
    quarticValue, pow_two]

theorem grid_sum (p : ℕ → ℕ → Bool) :
    ((List.range 16).map fun i => ((List.range 16).filter (p i)).length).sum =
      ∑ i : Fin 16, ∑ j : Fin 16, if p i j then 1 else 0 := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, Finset.card_filter, Finset.sum_range]

theorem affine_transfer [Fintype K] (hK : Fintype.card K = 16)
    (a : K) (ha : a^4 + a + 1 = 0) :
    lrcAffineCount = ({p : K × K | quarticValue a p.1 p.2 = 0} : Set (K × K)).ncard := by
  classical
  haveI := two_of_card hK
  let e : Fin 16 ≃ K := Equiv.ofBijective _ (decode_bijective hK a ha)
  change ((List.range 16).map fun i =>
    ((List.range 16).filter fun j => bitEquation i j == 0).length).sum = _
  rw [grid_sum (fun i j => bitEquation i j == 0), Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred, Finset.card_filter, Fintype.sum_prod_type]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  exact if_congr (point_transfer a ha i j) rfl rfl

theorem solution : Audit.A4159.claim_1 ↔ Audit.A4159s1.claim_1 := by
  constructor
  · intro h K _ _ hK a ha
    change lrcAffineCount = 36 at h
    exact (affine_transfer hK a ha).symm.trans h
  · intro h
    let K := GaloisField 2 4
    haveI : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = 16 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 4 (by decide)
    haveI := two_of_card hK
    obtain ⟨a,ha⟩ := quartic_root hK
    exact (affine_transfer hK a ha).trans (h K hK a ha)

end Sub.S4187
