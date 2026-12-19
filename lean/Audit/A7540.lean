import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7540

open scoped Classical

noncomputable def clusterP : ℝ := Real.log (27 / 4) / Real.log 3
noncomputable def energyP : ℝ := Real.log 6 / Real.log 2

noncomputable def splitCount {α : Type} (F : Finset (Set α)) : ℕ :=
  ((F ×ˢ F).filter (fun v => Disjoint v.1 v.2 ∧ v.1 ∪ v.2 ∈ F)).card

def clusterBound (p : ℝ) : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (splitCount F : ℝ) ≤ (F.card : ℝ)^((3 : ℝ)/p)

def claim_1 : Prop :=
  clusterBound clusterP ∧ ∀ q : ℝ, clusterP < q → ¬ clusterBound q

abbrev Cube (n : ℕ) := Fin n → Bool

noncomputable def lp (p : ℝ) {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, |f x|^p)^(1/p)

-- The label at each coordinate tells which of the three bits is one.
def hit {n : ℕ} (s : Fin n → Fin 3) (j : Fin 3) : Cube n :=
  fun i => decide (s i = j)

noncomputable def triConv {n : ℕ} (f g h : Cube n → ℝ) : ℝ :=
  ∑ s : Fin n → Fin 3, f (hit s 0) * g (hit s 1) * h (hit s 2)

def convolutionBound (n : ℕ) : Prop :=
  ∀ f g h : Cube n → ℝ,
    triConv f g h ≤ lp clusterP f * lp clusterP g * lp clusterP h

def claim_2 : Prop := ∀ n : ℕ, 1 ≤ n → convolutionBound n

def claim_3 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → convolutionBound m → convolutionBound n →
    convolutionBound (m+n)

-- All six ordered bit patterns with x+y=z+w in the integers, once each.
def bits (u : Fin 6) : Fin 4 → Bool :=
  ![![false,false,false,false], ![true,true,true,true],
    ![true,false,true,false], ![true,false,false,true],
    ![false,true,true,false], ![false,true,false,true]] u

def component {n : ℕ} (s : Fin n → Fin 6) (j : Fin 4) : Cube n :=
  fun i => bits (s i) j

def quadCount {n : ℕ} (A B C D : Finset (Cube n)) : ℕ :=
  (Finset.univ.filter (fun s : Fin n → Fin 6 =>
    component s 0 ∈ A ∧ component s 1 ∈ B ∧
    component s 2 ∈ C ∧ component s 3 ∈ D)).card

def energyBound (p : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Finset (Cube n)), (quadCount A A A A : ℝ) ≤ (A.card : ℝ)^p

def claim_4 : Prop :=
  energyBound energyP ∧ ∀ q : ℝ, q < energyP → ¬ energyBound q

def claim_5 : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    x^energyP + 4 * (x*y)^(energyP/2) + y^energyP ≤ (x+y)^energyP

end Audit.A7540
