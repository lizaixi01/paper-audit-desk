import Mathlib
import Audit.A4338

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8057

open Audit.A4338 Finset
open scoped Classical
variable {n : ℕ}

-- Assign each update a witnessing agent. Each agent other than i
-- contributes at most one time in each half-open bin of width lo.
-- This counting lemma does not depend on the origin of the time index.
theorem separatedCount {lo hi a b : ℝ} (pl : 0 < lo) (width : b-a ≤ hi)
    (i : Fin n) (P : Set ℝ) (f : P → Fin n)
    (inside : ∀ x : P, x.val ∈ Set.Ico a b)
    (home : ∀ x : P, f x=i → x.val=a)
    (gap : ∀ x y : P, f x=f y → x.val < y.val → lo ≤ y.val-x.val) :
    P.ncard ≤ (Nat.floor (hi/lo)+1)*(n-1)+1 := by
  let slot := fun x : P => Nat.floor ((x.val-a)/lo)
  let U := ((univ.erase i) ×ˢ (range (Nat.floor (hi/lo)+1))).image some
  let W := insert none U
  have size : W.card ≤ (Nat.floor (hi/lo)+1)*(n-1)+1 := by
    have h : none∉U := by simp [U]
    rw [card_insert_of_notMem h]
    have c := card_image_le (f:=some)
      (s:=(univ.erase i) ×ˢ (range (Nat.floor (hi/lo)+1)))
    rw [card_product,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,card_range,
      mul_comm] at c
    exact Nat.add_le_add_right c 1
  have strict (x y : P) (eq : f x=f y) (lt : x.val < y.val) : slot x ≠ slot y := by
    have lx : 0 ≤ (x.val-a)/lo := div_nonneg (sub_nonneg.mpr (inside x).1) pl.le
    have le := Nat.floor_le lx
    have u := Nat.lt_floor_add_one ((y.val-a)/lo)
    intro e
    unfold slot at e
    rw [←e] at u
    linarith [(le_div_iff₀ pl).mp le,(div_lt_iff₀ pl).mp u,gap x y eq lt]
  let key := fun x : P => if f x=i then none else some (f x,slot x)
  have mem (x : P) : key x∈W := by
    by_cases e : f x=i
    · simp [key,e,W]
    have top : slot x ≤ Nat.floor (hi/lo) := Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(inside x).2]) pl.le)
    rw [show key x=some (f x,slot x) by simp [key,e]]
    exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_product.mpr
      ⟨mem_erase.mpr ⟨e,mem_univ _⟩,mem_range.mpr (Nat.lt_succ_of_le top)⟩,rfl⟩)
  let enc := fun x : P => (⟨key x,mem x⟩ : W)
  have inj : Function.Injective enc := by
    intro x y e
    have eq : key x=key y := congrArg Subtype.val e
    by_cases l : f x=i <;> by_cases r : f y=i
    · exact Subtype.ext ((home x l).trans (home y r).symm)
    · simp [key,l,r] at eq
    · simp [key,l,r] at eq
    · simp [key,l,r] at eq
      rcases lt_trichotomy x.val y.val with h|h|h
      · exact (strict x y eq.1 h eq.2).elim
      · exact Subtype.ext h
      · exact (strict y x eq.1.symm h eq.2.symm).elim
  rw [←Nat.card_coe_set_eq]
  apply (Nat.card_le_card_of_injective enc inj).trans
  rwa [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem prove_claim_1 : Audit.A4338.claim_1 := by
  intro n lo hi t pl lower upper i k
  let P := {s : ℝ | ∃ (j : Fin n) (l : ℤ), t j l=s ∧ s ∈ Set.Ico (t i k) (t i (k+1))}
  have witness (s : P) : ∃ (j : Fin n) (l : ℤ), t j l=s.val ∧
      s.val ∈ Set.Ico (t i k) (t i (k+1)) := s.property
  choose f index info using witness
  have mono (j : Fin n) : StrictMono (t j) :=
    strictMono_int_of_lt_succ fun l => by linarith [lower j l]
  refine separatedCount pl (upper i k) i P f (fun x => (info x).2) ?_ ?_
  · intro x eq
    obtain ⟨a,b⟩ := (info x).2
    have value := (info x).1
    rw [eq] at value
    have left := (mono i).le_iff_le.mp (a.trans_eq value.symm)
    have right := (mono i).lt_iff_lt.mp (value.trans_lt b)
    rw [show index x=k by omega] at value
    exact value.symm
  · intro x y eq lt
    have v := (info x).1
    rw [eq] at v
    rw [←v,←(info y).1] at lt ⊢
    have le := Int.add_one_le_of_lt ((mono (f y)).lt_iff_lt.mp lt)
    linarith [lower (f y) (index x),(mono (f y)).monotone le]

end Sub.S8057
