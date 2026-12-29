import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10715s1

variable {W Z : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def hypotheses (f : W → Z → ℝ) (G : W → Z → W) (L β : ℝ) : Prop :=
  ∀ z : Z, (∀ u, HasFDerivAt (fun x => f x z) (innerSL ℝ (G u z)) u) ∧
    (∀ u, ‖G u z‖ ≤ L) ∧
    (∀ u v, f v z + inner ℝ (G v z) (u - v) ≤ f u z) ∧
    (∀ u v, ‖G u z - G v z‖ ≤ β * ‖u - v‖)

variable {n T : ℕ}

def near (S S' : Fin n → Z) : Prop :=
  ∃ k : Fin n, ∀ j : Fin n, j ≠ k → S j = S' j

noncomputable def runSG (G : W → Z → W) (a : Fin T → ℝ) (x : W)
    (S : Fin n → Z) (I : Fin T → Fin n) : W :=
  (List.finRange T).foldl (fun w i => w - a i • G w (S (I i))) x

noncomputable def meanLossDiff {U : Type} [Fintype U] (f : W → Z → ℝ)
    (G : W → Z → W) (a : Fin T → ℝ) (x : W) (S S' : Fin n → Z) (z : Z)
    (indices : U → Fin T → Fin n) : ℝ :=
  (∑ u : U, (f (runSG G a x S (indices u)) z - f (runSG G a x S' (indices u)) z))
    / (Fintype.card U : ℝ)

def claim_1 : Prop :=
  ∀ (W Z : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : W → Z → ℝ) (G : W → Z → W) (L β : ℝ),
    0 ≤ L → 0 < β → hypotheses f G L β →
    ∀ (n T : ℕ) (hn : 0 < n) (a : Fin T → ℝ),
    (∀ t, 0 ≤ a t ∧ a t ≤ 2 / β) →
    ∀ (x : W) (S S' : Fin n → Z), near S S' → ∀ z : Z,
    let b := (2 * L^2 / (n : ℝ)) * ∑ t, a t
    meanLossDiff f G a x S S' z (fun I : Fin T → Fin n => I) ≤ b ∧
    meanLossDiff f G a x S S' z
      (fun π : Equiv.Perm (Fin n) => fun i : Fin T => π ⟨i.val % n, Nat.mod_lt _ hn⟩) ≤ b

end Audit.A10715s1
