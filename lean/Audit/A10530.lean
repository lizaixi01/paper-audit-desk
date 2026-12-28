import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10530

open Finset

theorem pivot49 {X M K : Type} [DecidableEq X] [Fintype M] [Field K]
    (S : Finset X) (φ : X → M → K) :
    ∃ B : Finset X, B ⊆ S ∧ B.card ≤ Fintype.card M ∧
      ∀ x ∈ S, x ∉ B → ∃ w : X → K, w x = 1 ∧
        (∀ y, w y ≠ 0 → y = x ∨ y ∈ B) ∧ ∀ i, ∑ y ∈ S, w y * φ y i = 0 := by
  classical
  obtain ⟨b, hb, -, hspan, hind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K φ) (Set.empty_subset (S : Set X))
  obtain ⟨B, rfl⟩ := (S.finite_toSet.subset hb).exists_finset_coe
  have hB : B ⊆ S := hb
  refine ⟨B, hB, ?_, ?_⟩
  · rw [← Module.finrank_pi K, ← Fintype.card_coe]
    exact hind.linearIndependent.fintype_card_le_finrank
  intro x hx hxB
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp
    (hspan (Set.mem_image_of_mem φ hx))
  let w : X → K := fun y => if y = x then 1 else if y ∈ B then -c y else 0
  have hw : w x = 1 := by simp [w]
  have hs : ∀ y, w y ≠ 0 → y = x ∨ y ∈ B := by
    intro y hy
    by_cases h : y = x
    · exact Or.inl h
    · exact Or.inr (by by_contra hh; exact hy (by simp [w, h, hh]))
  refine ⟨w, hw, hs, fun i => ?_⟩
  have hi : ∑ y ∈ B, c y * φ y i = φ x i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc i
  have he : ∑ y ∈ B, w y * φ y i = -φ x i := by
    rw [← hi, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyx : y ≠ x := fun e => hxB (e ▸ hy)
    simp [w, hyx, hy]
  rw [← Finset.sum_subset (Finset.insert_subset hx hB) (fun y _ h => ?_),
    Finset.sum_insert hxB, hw, one_mul, he, add_neg_cancel]
  have hwy : w y = 0 := by
    by_contra hn
    exact h (Finset.mem_insert.mpr (hs y hn))
  rw [hwy, zero_mul]
theorem three49 {X M K : Type} [DecidableEq X] [Fintype M] [Field K]
    (A : Finset X) (φ : X → M → K) (h : 3 * Fintype.card M < A.card) :
    ∃ t ∈ A, ∃ u v w : X → K, u t = 1 ∧ v t = 1 ∧ w t = 1 ∧
      (∀ x, u x ≠ 0 → v x ≠ 0 → w x ≠ 0 → x = t) ∧
      (∀ i, ∑ x ∈ A, u x * φ x i = 0) ∧
      (∀ i, ∑ x ∈ A, v x * φ x i = 0) ∧
      (∀ i, ∑ x ∈ A, w x * φ x i = 0) := by
  obtain ⟨B, hB, b, p⟩ := pivot49 A φ
  obtain ⟨C, hC, c, q⟩ := pivot49 (A \ B) φ
  obtain ⟨D, hD, d, r⟩ := pivot49 ((A \ B) \ C) φ
  have hp : 0 < (((A \ B) \ C) \ D).card := by
    rw [Finset.card_sdiff_of_subset hD, Finset.card_sdiff_of_subset hC,
      Finset.card_sdiff_of_subset hB]
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hp
  obtain ⟨htC, htD'⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨htB, htC'⟩ := Finset.mem_sdiff.mp htC
  obtain ⟨htA, htB'⟩ := Finset.mem_sdiff.mp htB
  obtain ⟨u, hu, su, zu⟩ := p t htA htB'
  obtain ⟨v, hv, sv, zv⟩ := q t htB htC'
  obtain ⟨w, hw, sw, zw⟩ := r t htC htD'
  have extendSum {S P : Finset X} {f : X → K} (hS : S ⊆ A) (htS : t ∈ S) (hP : P ⊆ S)
      (sf : ∀ x, f x ≠ 0 → x = t ∨ x ∈ P) (zf : ∀ i, ∑ x ∈ S, f x * φ x i = 0)
      (i : M) : ∑ x ∈ A, f x * φ x i = 0 := by
    rw [← Finset.sum_subset hS (fun x _ hx => ?_), zf]
    have hf : f x = 0 := by
      by_contra hn
      exact hx ((sf x hn).elim (fun e => e.symm ▸ htS) (fun hxp => hP hxp))
    rw [hf, zero_mul]
  have subB : A \ B ⊆ A := Finset.sdiff_subset
  have subC : (A \ B) \ C ⊆ A := Finset.Subset.trans Finset.sdiff_subset subB
  refine ⟨t, htA, u, v, w, hu, hv, hw, ?_, zu, extendSum subB htB hC sv zv,
    extendSum subC htC hD sw zw⟩
  intro x hux hvx _
  by_contra hxt
  exact (Finset.mem_sdiff.mp (hC ((sv x hvx).resolve_left hxt))).2 ((su x hux).resolve_left hxt)
private theorem expandPow49 {K : Type} [Field K] (a b c : K) (d : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (r : I → K) (p q s : I → ℕ),
      (∀ i, p i + q i + s i = d) ∧ ∀ x y z : K,
        (a*x+b*y+c*z)^d = ∑ i, r i * x ^ p i * y ^ q i * z ^ s i := by
  induction d with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => rfl, ?_⟩
    simp
  | succ d ih =>
    obtain ⟨I, inst, r, p, q, s, deg, he⟩ := ih
    refine ⟨I ⊕ I ⊕ I, inferInstance,
      Sum.elim (fun i => r i * a) (Sum.elim (fun i => r i * b) (fun i => r i * c)),
      Sum.elim (fun i => p i + 1) (Sum.elim p p),
      Sum.elim q (Sum.elim (fun i => q i + 1) q),
      Sum.elim s (Sum.elim s (fun i => s i + 1)), ?_, ?_⟩
    · rintro (i | i | i) <;> simp <;> have := deg i <;> omega
    · intro x y z
      rw [pow_succ, he, Fintype.sum_sum_type, Fintype.sum_sum_type,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Sum.elim_inl, Sum.elim_inr, pow_succ]
      ring

theorem expand49 {K : Type} [Field K] (a b c : K) (d : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (r : I → K) (p q s : I → Fin (d+1)),
      (∀ i, (p i).val + (q i).val + (s i).val ≤ d) ∧ ∀ x y z : K,
        1 - (a*x+b*y+c*z)^d = ∑ i, r i * x ^ (p i).val * y ^ (q i).val * z ^ (s i).val := by
  obtain ⟨I, inst, r, p, q, s, deg, he⟩ := expandPow49 a b c d
  refine ⟨Option I, inferInstance, fun i => i.elim 1 (fun j => -r j),
    fun i => i.elim 0 (fun j => ⟨p j, by have := deg j; omega⟩),
    fun i => i.elim 0 (fun j => ⟨q j, by have := deg j; omega⟩),
    fun i => i.elim 0 (fun j => ⟨s j, by have := deg j; omega⟩), ?_, ?_⟩
  · rintro (_ | i)
    · exact Nat.zero_le _
    · exact (deg i).le
  · intro x y z
    rw [he, Fintype.sum_option]
    simp [Finset.sum_neg_distrib, sub_eq_add_neg]
noncomputable def mon49 {n d : ℕ} {K : Type} [Field K]
    (e : Fin n → Fin (d + 1)) (x : Fin n → K) : K :=
  ∏ i, x i ^ (e i).val

def low49 {n d : ℕ} (e : Fin n → Fin (d + 1)) : Prop :=
  3 * (∑ i, (e i).val) ≤ d * n

theorem prod49 {K I : Type} [Field K] [Fintype I] {d : ℕ} (n : ℕ)
    (a b c : K) (r : I → K) (p q s : I → Fin (d + 1))
    (h : ∀ i, (p i).val + (q i).val + (s i).val ≤ d)
    (he : ∀ x y z : K, 1 - (a*x + b*y + c*z)^d =
      ∑ i, r i * x ^ (p i).val * y ^ (q i).val * z ^ (s i).val) :
    (∀ j : Fin n → I, low49 (p ∘ j) ∨ low49 (q ∘ j) ∨ low49 (s ∘ j)) ∧
    ∀ x y z : Fin n → K, (∏ i, (1 - (a*x i + b*y i + c*z i)^d)) =
      ∑ j : Fin n → I, (∏ i, r (j i)) *
        mon49 (p ∘ j) x * mon49 (q ∘ j) y * mon49 (s ∘ j) z := by
  constructor
  · intro j
    have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (j i))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm n d] at htotal
    simp only [low49, Function.comp_apply]
    omega
  · intro x y z
    simp only [he, Fintype.prod_sum, Finset.prod_mul_distrib, mon49, Function.comp_apply]
theorem diag49 {K : Type} [Field K] [Fintype K] {n : ℕ}
    (A : Finset (Fin n → K)) (a b c : K) (hs : a + b + c = 0)
    (hn : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, (∀ i, a*x i + b*y i + c*z i = 0) → x = y ∧ y = z)
    (t : Fin n → K) (ht : t ∈ A) (u v w : (Fin n → K) → K)
    (hu : u t = 1) (hv : v t = 1) (hw : w t = 1)
    (hsupp : ∀ x, u x ≠ 0 → v x ≠ 0 → w x ≠ 0 → x = t) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
      u x * v y * w z * ∏ i, (1 - (a*x i + b*y i + c*z i)^(Fintype.card K - 1))) = 1 := by
  have only_t (x : Fin n → K) (hx : x ∈ A) (y : Fin n → K) (hy : y ∈ A)
      (z : Fin n → K) (hz : z ∈ A)
      (h : u x * v y * w z * ∏ i, (1 - (a*x i + b*y i + c*z i)^(Fintype.card K - 1)) ≠ 0) :
      x = t ∧ y = t ∧ z = t := by
    have heq (i : Fin n) : a*x i + b*y i + c*z i = 0 := by
      by_contra hne
      apply (right_ne_zero_of_mul h)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]
    obtain ⟨hxy, hyz⟩ := hn x hx y hy z hz heq
    subst y
    subst z
    have h₁ := left_ne_zero_of_mul h
    have h₂ := left_ne_zero_of_mul h₁
    have he := hsupp x (left_ne_zero_of_mul h₂) (right_ne_zero_of_mul h₂)
      (right_ne_zero_of_mul h₁)
    exact ⟨he, he, he⟩
  rw [Finset.sum_eq_single_of_mem t ht]
  · rw [Finset.sum_eq_single_of_mem t ht]
    · rw [Finset.sum_eq_single_of_mem t ht]
      · have hpos : Fintype.card K - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
        simp only [hu, hv, hw, one_mul, ← add_mul, hs, zero_mul, zero_pow hpos,
          sub_zero, Finset.prod_const_one]
      · intro z hz hzt
        exact Classical.byContradiction fun h => hzt (only_t t ht t ht z hz h).2.2
    · intro y hy hyt
      exact Finset.sum_eq_zero fun z hz =>
        Classical.byContradiction fun h => hyt (only_t t ht y hy z hz h).2.1
  · intro x hx hxt
    exact Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun z hz =>
      Classical.byContradiction fun h => hxt (only_t x hx y hy z hz h).1
open Finset

theorem factor49 {K X : Type} [Field K] (A : Finset X)
    (u v w f g h : X → K) (r : K) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
      u x * v y * w z * (r * f x * g y * h z)) =
    r * (∑ x ∈ A, u x * f x) * (∑ y ∈ A, v y * g y) * (∑ z ∈ A, w z * h z) := by
  rw [Finset.mul_sum A _ r, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum A _ (r * (u x * f x)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem zero49 {K X J : Type} [Field K] [Fintype J] (A : Finset X)
    (u v w : X → K) (r : J → K) (f g h : J → X → K)
    (h0 : ∀ j, (∑ x ∈ A, u x * f j x) = 0 ∨
      (∑ x ∈ A, v x * g j x) = 0 ∨ (∑ x ∈ A, w x * h j x) = 0) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, u x * v y * w z *
      ∑ j, r j * f j x * g j y * h j z) = 0 := by
  let T := fun (j : J) (x y z : X) =>
    u x * v y * w z * (r j * f j x * g j y * h j z)
  simp only [Finset.mul_sum]
  change (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ j, T j x y z) = 0
  have hz (x y : X) : (∑ z ∈ A, ∑ j, T j x y z) = ∑ j, ∑ z ∈ A, T j x y z :=
    Finset.sum_comm
  simp only [hz]
  have hy (x : X) : (∑ y ∈ A, ∑ j, ∑ z ∈ A, T j x y z) =
      ∑ j, ∑ y ∈ A, ∑ z ∈ A, T j x y z := Finset.sum_comm
  simp only [hy]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp only [T]
  rw [factor49]
  rcases h0 j with hj | hj | hj <;> rw [hj] <;> simp
-- Each exponent is between zero and q minus one, inclusive.
-- The integer inequality gives the exact rational cutoff, without rounding up.
-- [REPAIR] IMPLICIT_GUARD: n is positive as fixed before Proposition 2. The monomial count uses the definition restated in Theorem 4, for every finite field.
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n : ℕ), 0 < n → ∀ (a b c : K), a+b+c = 0 → c ≠ 0 →
  ∀ A : Finset (Fin n → K),
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, (∀ i, a*x i+b*y i+c*z i = 0) → x = y ∧ y = z) →
    A.card ≤ 3 * Fintype.card {e : Fin n → Fin (Fintype.card K - 1 + 1) //
      3 * (∑ i, (e i).val) ≤ (Fintype.card K - 1) * n}

theorem prove_claim_1 : claim_1 := by
  classical
  intro K _ _ n _hn a b c hs _hc A hn
  let d := Fintype.card K - 1
  let M := {e : Fin n → Fin (d + 1) // 3 * (∑ i, (e i).val) ≤ d * n}
  let φ : (Fin n → K) → M → K := fun x i => mon49 i.val x
  by_contra! h
  obtain ⟨t, ht, u, v, w, hu, hv, hw, hsup, zu, zv, zw⟩ := three49 A φ h
  have hdiag := diag49 A a b c hs hn t ht u v w hu hv hw hsup
  obtain ⟨I, inst, r, p, q, s, deg, he⟩ := expand49 a b c d
  obtain ⟨hlow, eq⟩ := prod49 n a b c r p q s deg he
  have hz := zero49 A u v w (fun j : Fin n → I => ∏ i, r (j i))
    (fun j => mon49 (p ∘ j)) (fun j => mon49 (q ∘ j)) (fun j => mon49 (s ∘ j))
    (by
      intro j
      rcases hlow j with hj | hj | hj
      · exact Or.inl (zu ⟨p ∘ j, hj⟩)
      · exact Or.inr (Or.inl (zv ⟨q ∘ j, hj⟩))
      · exact Or.inr (Or.inr (zw ⟨s ∘ j, hj⟩)))
  change (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, u x * v y * w z *
    ∏ i, (1 - (a*x i+b*y i+c*z i)^d)) = 1 at hdiag
  simp only [eq] at hdiag
  exact zero_ne_one (hz.symm.trans hdiag)

end Audit.A10530
