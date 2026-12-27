import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10305

open Finset

abbrev SeqZ := ℕ → ℤ
def signSeq (f : SeqZ) (n : ℕ) : Prop := ∀ x, x < n → f x = -1 ∨ f x = 1

def nearGaps (S : Finset ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → y ≤ z) → y ≤ x+d

def gBlock (n d k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range n ∧ S.card = k ∧ nearGaps S d

def hasZero (n d k : ℕ) (f : SeqZ) : Prop :=
  ∃ S, gBlock n d k S ∧ ∑ x ∈ S, f x = 0

-- The printed order is (k,d). By the definition at L431 this means
-- gap at most k and cardinality d. The proof uses the other convention.
-- Our witness has k=d, so neither convention can change it.
def claim_1 : Prop :=
  ∀ k d n : ℕ, 1 ≤ k → 2 ≤ d → 1 ≤ n →
    ∀ f : SeqZ, signSeq f n → ∀ S T, gBlock n k d S → gBlock n k d T →
      ∑ i ∈ S, f i < 0 → 0 < ∑ i ∈ T, f i → hasZero n k d f

def testSix (x : ℕ) : ℤ := if x < 3 then -1 else 1

theorem testParity (S : Finset ℕ) : (∑ x ∈ S, testSix x) % 2 = (S.card:ℤ) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    rw [sum_insert h,card_insert_of_notMem h]
    unfold testSix at *
    split <;> omega

-- With k=d=3 either order of the two parameters gives the same example.
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have signs : signSeq testSix 6 := by intro x _; unfold testSix; split <;> simp
  have a : gBlock 6 3 3 {0,1,2} := by
    refine ⟨by decide,by decide,?_⟩
    intro x hx y hy _ _
    simp at hx hy
    omega
  have b : gBlock 6 3 3 {3,4,5} := by
    refine ⟨by decide,by decide,?_⟩
    intro x hx y hy _ _
    simp at hx hy
    omega
  obtain ⟨S,hs,z⟩ := h 3 3 6 (by decide) (by decide) (by decide) testSix signs
    _ _ a b (by decide) (by decide)
  have u := testParity S
  rw [hs.2.1,z] at u
  norm_num at u

end Audit.A10305
