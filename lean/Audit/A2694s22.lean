import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2694s22

def kellerAdj (n s : ℕ) (u v : Fin n → Fin (2 * s)) : Prop :=
  (∃ i : Fin n, (u i).val + s = (v i).val ∨ (v i).val + s = (u i).val) ∧
  (∃ i j : Fin n, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j)

def kellerGraph (n s : ℕ) : SimpleGraph (Fin n → Fin (2 * s)) :=
  SimpleGraph.fromRel (kellerAdj n s)

noncomputable def unitCube (d : ℕ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | ∀ i : Fin d, x i ≤ y i ∧ y i < x i + 1}

def cubesDisjoint (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  unitCube d x ∩ unitCube d y = ∅

def cubesFacesharing (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  cubesDisjoint d x y ∧
  (∃! i : Fin d, |x i - y i| = 1 ∧ ∀ j : Fin d, j ≠ i → x j = y j)

def isCubeTiling (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → cubesDisjoint d x y) ∧
  (∀ z : Fin d → ℝ, ∃ t ∈ T, z ∈ unitCube d t)

def isFaceshareFree (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  isCubeTiling d T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ cubesFacesharing d x y

def kellerConjectureInDim (d : ℕ) : Prop :=
  ¬ ∃ T : Set (Fin d → ℝ), isFaceshareFree d T

def claim_1 : Prop :=
  ∀ n s : ℕ, 1 ≤ n → 1 ≤ s →
    (∃ C : Finset (Fin n → Fin (2 * s)), (kellerGraph n s).IsNClique (2 ^ n) C) →
    ∀ d : ℕ, 1 ≤ d → n ≤ d → ¬ kellerConjectureInDim d

end Audit.A2694s22
