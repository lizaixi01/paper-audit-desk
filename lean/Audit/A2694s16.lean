import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2694s16

def kellerAdj (n s : ℕ) (u v : Fin n → Fin (2 * s)) : Prop :=
  (∃ i : Fin n, (u i).val + s = (v i).val ∨ (v i).val + s = (u i).val) ∧
  (∃ i j : Fin n, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j)

def kellerGraph (n s : ℕ) : SimpleGraph (Fin n → Fin (2 * s)) where
  Adj := kellerAdj n s
  symm := ⟨by
    intro u v h
    exact ⟨Exists.elim (And.left h) (fun i hi => ⟨i, Or.symm hi⟩),
      Exists.elim (And.right h) (fun i hi =>
        Exists.elim hi (fun j hj => ⟨i, j, hj.1, Ne.symm hj.2.1, Ne.symm hj.2.2⟩))⟩⟩
  loopless := ⟨by
    intro u h
    exact Exists.elim (And.right h) (fun _ hi => Exists.elim hi (fun _ hj => hj.2.1 rfl))⟩

def hasClique {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def unitCube (d : ℕ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { y : Fin d → ℝ | ∀ i : Fin d, x i ≤ y i ∧ y i < x i + 1 }

def cubesDisjoint (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  unitCube d x ∩ unitCube d y = ∅

def cubesFacesharing (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  cubesDisjoint d x y ∧
  (∃! i : Fin d, |x i - y i| = 1 ∧ (∀ j : Fin d, j ≠ i → x j = y j))

def isCubeTiling (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → cubesDisjoint d t₁ t₂) ∧
  (∀ x : Fin d → ℝ, ∃ t ∈ T, x ∈ unitCube d t)

def isFaceshareFree (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ cubesFacesharing d x y

def isPeriodic (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  ∀ t ∈ T, ∀ x : Fin d → ℤ, (fun i => t i + 2 * (x i : ℝ)) ∈ T

def isSDiscrete (d s : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  ∀ i : Fin d, ∃ A : Finset ℝ, A.card ≤ s ∧ ∀ t ∈ T, ∃ a ∈ A, ∃ k : ℤ, t i - a = (k : ℝ)

def claim_1 : Prop :=
  ∀ d s : ℕ, d ≥ 1 → s ≥ 1 →
    (hasClique (kellerGraph d s) (2 ^ d) ↔
      ∃ T : Set (Fin d → ℝ),
        isCubeTiling d T ∧ isFaceshareFree d T ∧ isSDiscrete d s T ∧ isPeriodic d T)

end Audit.A2694s16
