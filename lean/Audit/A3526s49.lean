import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s49

open Finset
open scoped BigOperators Classical

def uniformSets (R : Finset ℕ) (k : ℕ) := R.powersetCard k

def fractionalMatching (n : ℕ) (F : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Prop :=
  (∀ A ∈ F, 0 ≤ w A ∧ w A ≤ 1) ∧ (∀ A, A ∉ F → w A = 0) ∧
    ∀ i ∈ Icc 1 n, (∑ A ∈ F.filter (fun A => i ∈ A), w A) ≤ 1

noncomputable def largestFractionalMatching (n : ℕ) (F : Finset (Finset ℕ)) :=
  sSup {z : ℝ | ∃ w, fractionalMatching n F w ∧ z = ∑ A ∈ F, w A}

noncomputable def minimumDegree (R : Finset ℕ) (d : ℕ) (F : Finset (Finset ℕ)) :=
  if h : (R.powersetCard d).Nonempty then
    (R.powersetCard d).inf' h (fun S => (F.filter fun A => S ⊆ A).card)
  else 0

noncomputable def extremalDegree (n k d : ℕ) (z : ℝ) :=
  (@Finset.filter _ (fun F => largestFractionalMatching n F < z+1) (Classical.decPred _)
    (uniformSets (Icc 1 n) k).powerset).sup (minimumDegree (Icc 1 n) d)

noncomputable def fractionalDensity (k d : ℕ) (x : ℝ) :=
  Filter.limsup (fun n : ℕ => (extremalDegree n k d (x*(n:ℝ)):ℝ) /
    ((Nat.choose (n-d) (k-d):ℕ):ℝ)) Filter.atTop

def within (η a b : ℝ) : Prop := (1-η)*a ≤ b ∧ b ≤ (1+η)*a

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (k d : ℕ) (x : ℝ), 1 ≤ k → d ≤ k-1 → 0 ≤ x → x < 1/(k:ℝ) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ F : Finset (Finset ℕ), F ⊆ uniformSets (Icc 1 n) k →
        (fractionalDensity k d (x+ε)+ε)*((Nat.choose (n-d) (k-d):ℕ):ℝ) <
            (minimumDegree (Icc 1 n) d F:ℝ) →
        ∃ R : Fin (Nat.floor ((n:ℝ)^((11:ℝ)/10))) → Finset ℕ,
          (∀ v ∈ Icc 1 n,
            within η ((n:ℝ)^((2:ℝ)/10)) ((univ.filter (fun i => v ∈ R i)).card:ℝ)) ∧
          (∀ i, R i ⊆ Icc 1 n) ∧
          (∀ A ∈ F, (univ.filter (fun i => A ⊆ R i)).card ≤ 1) ∧
          (∀ u ∈ Icc 1 n, ∀ v ∈ Icc 1 n, u ≠ v →
            (univ.filter (fun i => u ∈ R i ∧ v ∈ R i)).card ≤ 2) ∧
          (∀ i, within η ((n:ℝ)^((1:ℝ)/10)) ((R i).card:ℝ)) ∧
          (∀ i, (fractionalDensity k d (x+ε)+ε/2)*
            ((Nat.choose ((R i).card-d) (k-d):ℕ):ℝ) ≤
            (minimumDegree (R i) d (F.filter (fun A => A ⊆ R i)):ℝ))

end Audit.A3526s49
