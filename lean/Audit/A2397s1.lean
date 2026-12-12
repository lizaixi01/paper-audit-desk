import Mathlib

set_option autoImplicit false

namespace Audit.A2397s1

noncomputable def valW : WithTop ℕ → ℝ
  | ⊤ => 0
  | (n : ℕ) => (n : ℝ)
noncomputable def d1fun (x y : WithTop ℕ) : ℝ :=
  if x ≤ y then 0 else 1 / valW y
noncomputable def hatd1fun (x y : WithTop ℕ) : ℝ :=
  max (d1fun x y) (d1fun y x)
noncomputable def d1Topology : TopologicalSpace (WithTop ℕ) :=
  TopologicalSpace.generateFrom {s | ∃ (x : WithTop ℕ) (ε : ℝ), 0 < ε ∧ s = {y | d1fun x y < ε}}
noncomputable def hatTopology : TopologicalSpace (WithTop ℕ) :=
  TopologicalSpace.generateFrom {s | ∃ (x : WithTop ℕ) (ε : ℝ), 0 < ε ∧ s = {y | hatd1fun x y < ε}}
def cauchyD1 (u : ℕ → WithTop ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ m n : ℕ, n0 ≤ n → n ≤ m → d1fun (u n) (u m) < ε
def eventuallyConst (u : ℕ → WithTop ℕ) : Prop :=
  ∃ (a : WithTop ℕ) (i : ℕ), ∀ j : ℕ, i ≤ j → u j = a
def claim_1 : Prop :=
  (∀ x y : WithTop ℕ, x ≤ y → d1fun x y = 0) ∧
  (∀ x y : WithTop ℕ, ¬ x ≤ y → ∀ n : ℕ, y = (n : WithTop ℕ) → d1fun x y = 1 / (n : ℝ)) ∧
  (∀ x y : WithTop ℕ, 0 ≤ d1fun x y) ∧
  (∀ x y : WithTop ℕ, x = y ↔ d1fun x y = 0 ∧ d1fun y x = 0) ∧
  (∀ x y z : WithTop ℕ, d1fun x z ≤ d1fun x y + d1fun y z) ∧
  (∀ s : Set (WithTop ℕ), @IsOpen (WithTop ℕ) d1Topology s ↔ s = ∅ ∨ ∃ n : ℕ, s = {y | (n : WithTop ℕ) ≤ y}) ∧
  (¬ @IsOpen (WithTop ℕ) d1Topology {⊤}) ∧
  (∀ s : Set (WithTop ℕ), @IsOpen (WithTop ℕ) hatTopology s ↔ (⊤ ∉ s ∨ Set.Finite (s \ Set.univ))) ∧
  (∀ u : ℕ → WithTop ℕ, cauchyD1 u ↔ ∀ n : ℕ, ∃ i : ℕ, ∀ j : ℕ, i ≤ j → (n : WithTop ℕ) ≤ u j) ∧
  (∀ u : ℕ → WithTop ℕ, cauchyD1 u → eventuallyConst u ∨ Filter.Tendsto u Filter.atTop (@nhds (WithTop ℕ) hatTopology ⊤)) ∧
  (∀ u : ℕ → WithTop ℕ, cauchyD1 u → ∃ a : WithTop ℕ, Filter.Tendsto u Filter.atTop (@nhds (WithTop ℕ) hatTopology a))

end Audit.A2397s1
