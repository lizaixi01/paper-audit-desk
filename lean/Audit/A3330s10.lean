import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s10

open scoped BigOperators

def indepSetP {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (Z : Finset α) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ Z

def rPlusOneGraphP {α : Type*} [DecidableEq α] (r : ℕ) (V : Finset α) (H : Finset (Finset α)) : Prop :=
  ∀ e ∈ H, e ⊆ V ∧ e.card = r + 1

def linearGraphP {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1

def triangleP {α : Type*} [DecidableEq α] (e f g : Finset α) : Prop :=
  e ≠ f ∧ f ≠ g ∧ g ≠ e ∧
  (e ∩ f).card = 1 ∧ (f ∩ g).card = 1 ∧ (g ∩ e).card = 1 ∧
  e ∩ f ≠ f ∩ g ∧ f ∩ g ≠ g ∩ e ∧ g ∩ e ≠ e ∩ f

def triangleFreeP {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ¬ triangleP e f g

def omegaP {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (r : ℕ) (Z : Finset α) (b : ℝ) (v : α) : ℝ :=
  min b ((Z.powerset.filter (fun e => e.card = r ∧ insert v e ∈ H)).card : ℝ)

def claim_1 : Prop :=
  ∀ (α : Type*) [DecidableEq α] (r m : ℕ),
    2 ≤ r →
    ∀ (V : Finset α) (H : Finset (Finset α)) (Z : Finset α) (b : ℝ),
      V.card = m →
      rPlusOneGraphP r V H →
      linearGraphP H →
      triangleFreeP H →
      Z ⊆ V →
      indepSetP H Z →
      0 < b →
      (∑ v ∈ V, (if v ∈ Z then Real.exp b else omegaP H r Z b v)) =
        (∑ v ∈ Z, (if v ∈ Z then Real.exp b else omegaP H r Z b v)) +
        (∑ v ∈ (V \ Z), (if v ∈ Z then Real.exp b else omegaP H r Z b v)) ∧
      (∑ v ∈ Z, (if v ∈ Z then Real.exp b else omegaP H r Z b v)) =
        Real.exp b * (Z.card : ℝ) ∧
      (∑ v ∈ (V \ Z), (if v ∈ Z then Real.exp b else omegaP H r Z b v)) =
        ∑ v ∈ (V \ Z), omegaP H r Z b v

end Audit.A3330s10
