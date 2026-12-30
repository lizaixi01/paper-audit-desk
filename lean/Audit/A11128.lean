import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11128

open Finset
open scoped Classical

-- A subfamily is a set of distinct members. The ground set Fin n
-- differs from [n] only by the labels of the n points.
def commonPoints {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Fin n) :=
  univ.filter fun x => ∀ B ∈ S, x ∈ B

def evenAt {n : ℕ} (A : Finset (Finset (Fin n))) (j : ℕ) : Prop :=
  ∀ S ⊆ A, S.card = j → Even (commonPoints S).card

-- The multiplicative form in the proof of Lemma 14 preserves the entire exponent loss. Its nonnegativity is verified below.
def claim_1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → ∀ A : Finset (Finset (Fin n)),
    (∀ j : ℕ, 1 ≤ j → j ≤ k → evenAt A j) → ¬ evenAt A (k+1) →
      A.card * 2^(2^k-k-2) ≤ 2^(n/2)

-- In particular the arithmetic used above does not clip the loss.
theorem exact_exponent_loss (k : ℕ) (hk : 2 ≤ k) :
    2^k - k - 2 + k + 2 = 2^k := by
  have h : k+2 ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ];omega
  omega

variable {n k : ℕ}

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def binaryVec (B : Finset (Fin n)) : Bits n := fun x => if x ∈ B then 1 else 0

def meetVec (S : Finset (Finset (Fin n))) : Bits n := binaryVec (commonPoints S)

theorem binaryVec_injective : Function.Injective (binaryVec (n := n)) := by
  intro B C e
  ext x
  have h := congrFun e x
  by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [binaryVec,b,c] at *

theorem meet_single (B : Finset (Fin n)) : meetVec {B} = binaryVec B := by
  have h : commonPoints {B} = B := by ext x; simp [commonPoints]
  rw [meetVec,h]

theorem meet_dot (S T : Finset (Finset (Fin n))) :
    meetVec S ⬝ᵥ meetVec T = ((commonPoints (S ∪ T)).card : ZMod 2) := by
  unfold meetVec binaryVec dotProduct
  unfold commonPoints
  rw [← sum_boole]
  refine sum_congr rfl ?_
  intro x _
  simp only [mem_filter,mem_univ,true_and,Finset.forall_mem_union]
  split_ifs <;> simp_all only [mul_zero,mul_one,and_self,and_false,false_and] <;> tauto

-- Any injective family of mutually orthogonal vectors, including
-- self-pairings, is bounded by the size of its isotropic span.
theorem bits_bound {I : Type} [Fintype I] (f : I → Bits n) (hf : Function.Injective f)
    (orth : ∀ i j, f i ⬝ᵥ f j = 0) : Fintype.card I ≤ 2^(n/2) := by
  let V := Submodule.span (ZMod 2) (Set.range f)
  let D : LinearMap.BilinForm (ZMod 2) (Bits n) := dotProductBilin (ZMod 2) (ZMod 2)
  have nd : D.Nondegenerate := by
    constructor
    · intro x hx
      funext j
      exact (dotProduct_single_one x j).symm.trans (hx _)
    intro x hx
    funext j
    rw [Pi.zero_apply,← dotProduct_single_one x j,dotProduct_comm]
    exact hx _
  have sub : V ≤ D.orthogonal V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u h =>
      obtain ⟨j,rfl⟩ := h
      exact orth j i
    | zero => simp
    | add a b _ _ h g => simp [map_add,h,g]
    | smul a b _ h => simp [map_smul,h]
  have dim := Submodule.finrank_mono sub
  rw [LinearMap.BilinForm.finrank_orthogonal nd, Module.finrank_pi, Fintype.card_fin] at dim
  let F := fun i => (⟨f i,Submodule.subset_span (Set.mem_range_self i)⟩ : V)
  have cnt := Fintype.card_le_of_injective F (fun i j e => hf (congrArg Subtype.val e))
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V),ZMod.card] at cnt
  exact cnt.trans (Nat.pow_le_pow_right (by decide) (by omega))

-- Given mutually orthogonal vectors encoding the original members
-- and the extra intersections, add an arbitrary binary linear
-- combination of the latter to the former.
theorem add_intersections {I J : Type} [Fintype I] [Fintype J]
    (a : I → Bits n) (b d : J → Bits n) (wt : J → ℕ)
    (inj : Function.Injective a)
    (aa : ∀ i j, a i ⬝ᵥ a j = 0)
    (ab : ∀ i j, a i ⬝ᵥ b j = 0)
    (bb : ∀ i j, b i ⬝ᵥ b j = 0)
    (ad : ∀ i j, a i ⬝ᵥ d j = 0)
    (bd : ∀ i j, i ≠ j → wt i ≤ wt j → b i ⬝ᵥ d j = 0)
    (diag : ∀ j, b j ⬝ᵥ d j ≠ 0) :
    Fintype.card I * 2^Fintype.card J ≤ 2^(n/2) := by
  let f : I × (J → ZMod 2) → Bits n := fun w => a w.1 + ∑ j, w.2 j • b j
  have ba (i j) : b i ⬝ᵥ a j = 0 := (dotProduct_comm _ _).trans (ab j i)
  have orth (x y) : f x ⬝ᵥ f y = 0 := by
    simp [f,add_dotProduct,dotProduct_add,sum_dotProduct,dotProduct_sum,
      smul_dotProduct,dotProduct_smul,aa,ab,ba,bb]
  have unique : Function.Injective f := by
    rintro ⟨x,g⟩ ⟨y,h⟩ eq
    change a x + ∑ j, g j • b j = a y + ∑ j, h j • b j at eq
    have same : g = h := by
      by_contra ne
      let T := univ.filter fun j => g j ≠ h j
      have t : T.Nonempty := by
        obtain ⟨j,u⟩ := Function.ne_iff.mp ne
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,u⟩⟩
      obtain ⟨j,hj,mx⟩ := exists_max_image T wt t
      have pair := congrArg (fun z => z ⬝ᵥ d j) eq
      simp only [add_dotProduct,sum_dotProduct,smul_dotProduct,smul_eq_mul,
        ad,zero_add] at pair
      have others :
          (∑ i ∈ univ.erase j, g i * (b i ⬝ᵥ d j)) =
          (∑ i ∈ univ.erase j, h i * (b i ⬝ᵥ d j)) := by
        apply sum_congr rfl
        intro i hi
        by_cases e : g i = h i
        · rw [e]
        have le := mx i (mem_filter.mpr ⟨mem_univ _,e⟩)
        rw [bd i j (mem_erase.mp hi).1 le,mul_zero,mul_zero]
      rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ (fun i => h i * (b i ⬝ᵥ d j))
        (mem_univ j),others] at pair
      exact (mem_filter.mp hj).2 (mul_right_cancel₀ (diag j) (add_left_cancel pair))
    subst h
    exact Prod.ext (inj (add_right_cancel eq)) rfl
  have cnt := bits_bound f unique orth
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card] at cnt
  exact cnt

def extraSets {α : Type} (K : Finset α) : Finset (Finset α) :=
  K.powerset.filter fun S => 2 ≤ S.card ∧ S.card < K.card

theorem extra_count {α : Type} [DecidableEq α] (K : Finset α) :
    2^K.card-K.card-2 ≤ (extraSets K).card := by
  have sub : K.powerset ⊆ extraSets K ∪ (K.powersetCard 0 ∪ K.powersetCard 1) ∪ {K} := by
    intro S hs
    have h := mem_powerset.mp hs
    by_cases e : S = K
    · exact mem_union_right _ (mem_singleton.mpr e)
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩)
    apply mem_union_left
    by_cases l : 2 ≤ S.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,l,lt⟩)
    apply mem_union_right
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with u|u
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨h,u⟩)
    exact mem_union_right _ (mem_powersetCard.mpr ⟨h,u⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have mid := card_union_le (extraSets K) (K.powersetCard 0 ∪ K.powersetCard 1)
  have small := card_union_le (K.powersetCard 0) (K.powersetCard 1)
  rw [card_powerset,card_singleton] at bound
  rw [card_powersetCard,card_powersetCard,Nat.choose_zero_right,Nat.choose_one_right] at small
  omega

theorem meet_zero {A S T : Finset (Finset (Fin n))}
    (strong : ∀ j : ℕ, 1 ≤ j → j ≤ k → evenAt A j)
    (sub : S ∪ T ⊆ A) (lo : 1 ≤ (S ∪ T).card) (hi : (S ∪ T).card ≤ k) :
    meetVec S ⬝ᵥ meetVec T = 0 := by
  rw [meet_dot,ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd.mp (strong _ lo hi _ sub rfl)

-- Each of the k+1 witnesses belongs to the original family. Reserve
-- one and extend the family by meets of 2 to k-1 of the others.
theorem prove_claim_1 : claim_1 := by
  intro n k hk A strong bad
  unfold evenAt at bad
  push Not at bad
  obtain ⟨W,sub,c,odd⟩ := bad
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by omega)
  let K := W.erase z
  have cw : K.card = k := by rw [show K = W.erase z from rfl,card_erase_of_mem hz,c];omega
  have kw : K ⊆ W := erase_subset _ _
  let J := extraSets K
  have js (S : ↥J) : S.val ⊆ K := mem_powerset.mp (mem_filter.mp S.property).1
  have low (S : ↥J) : 2 ≤ S.val.card := (mem_filter.mp S.property).2.1
  have high (S : ↥J) : S.val.card < k := by
    rw [← cw]
    exact (mem_filter.mp S.property).2.2
  have cs (S : ↥J) : (W \ S.val).card = k+1-S.val.card :=
    (card_sdiff_of_subset ((js S).trans kw)).trans (by rw [c])
  let a : ↥A → Bits n := fun B => meetVec {B.val}
  let b : ↥J → Bits n := fun S => meetVec S.val
  let d : ↥J → Bits n := fun S => meetVec (W \ S.val)
  let wt : ↥J → ℕ := fun S => S.val.card
  have inj : Function.Injective a := by
    intro B C e
    simp only [a,meet_single] at e
    exact Subtype.ext (binaryVec_injective e)
  have pair (B : ↥A) (S : Finset (Finset (Fin n))) (s : S ⊆ A) (u : S.card < k) :
      a B ⬝ᵥ meetVec S = 0 := by
    apply meet_zero strong (union_subset (singleton_subset_iff.mpr B.property) s)
    · exact card_pos.mpr ⟨B.val,mem_union_left _ (mem_singleton_self _)⟩
    have le := card_union_le {B.val} S
    rw [card_singleton] at le
    omega
  have aa (B C : ↥A) : a B ⬝ᵥ a C = 0 :=
    pair B {C.val} (singleton_subset_iff.mpr C.property) (by rw [card_singleton];omega)
  have ab (B : ↥A) (S : ↥J) : a B ⬝ᵥ b S = 0 :=
    pair B S.val (((js S).trans kw).trans sub) (high S)
  have ad (B : ↥A) (S : ↥J) : a B ⬝ᵥ d S = 0 :=
    pair B (W \ S.val) (sdiff_subset.trans sub) (by have := low S; rw [cs];omega)
  have bb (S T : ↥J) : b S ⬝ᵥ b T = 0 := by
    have le := union_subset (js S) (js T)
    apply meet_zero strong ((le.trans kw).trans sub)
    · exact (show 1 ≤ S.val.card by have := low S;omega).trans
        (card_le_card subset_union_left)
    exact (card_le_card le).trans cw.le
  have bd (S T : ↥J) (e : S ≠ T) (l : wt S ≤ wt T) : b S ⬝ᵥ d T = 0 := by
    have le : S.val ∪ (W \ T.val) ⊆ W := union_subset ((js S).trans kw) sdiff_subset
    have ne : S.val ∪ (W \ T.val) ≠ W := by
      intro h
      have t : T.val ⊆ S.val := by
        intro x hx
        have u := ((js T).trans kw) hx
        rw [← h] at u
        exact (mem_union.mp u).resolve_right (fun v => (mem_sdiff.mp v).2 hx)
      exact e (Subtype.ext (eq_of_subset_of_card_le t l).symm)
    apply meet_zero strong (le.trans sub)
    · exact (show 1 ≤ S.val.card by have := low S;omega).trans (card_le_card subset_union_left)
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le,ne⟩)
    omega
  have diag (S : ↥J) : b S ⬝ᵥ d S ≠ 0 := by
    unfold b d
    rw [meet_dot,union_sdiff_of_subset ((js S).trans kw),Ne,ZMod.natCast_eq_zero_iff]
    exact fun u => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr u)
  have res := add_intersections a b d wt inj aa ab bb ad bd diag
  rw [Fintype.card_coe,Fintype.card_coe] at res
  have e := extra_count K
  rw [cw] at e
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)).trans res

end Audit.A11128
