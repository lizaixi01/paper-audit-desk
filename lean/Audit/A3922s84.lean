import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s84

open Polynomial

noncomputable def paperLagrangeBasis {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (i : F) : F[X] :=
  ∏ j ∈ D.erase i, (C (i - j)⁻¹ * (X - C j))

noncomputable def paperInterp {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (u : ↥D → F) : F[X] :=
  ∑ i : ↥D, C (u i) * paperLagrangeBasis D (↑i)

noncomputable def paperDegree {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (u : ↥D → F) : ℕ :=
  (paperInterp D u).natDegree

def paperRSCode {F : Type*} [Field F] (D : Finset F) (k : ℕ) : Set (↥D → F) :=
  {v | ∃ f : F[X], f.natDegree ≤ k - 1 ∧ ∀ x : ↥D, v x = f.eval (↑x)}

def paperHamming {α β : Type*} [Fintype α] [DecidableEq β] (u v : α → β) : ℕ :=
  (Finset.univ.filter (fun x => u x ≠ v x)).card

noncomputable def paperDist {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (u : ↥D → F) : ℕ :=
  sInf (paperHamming u '' paperRSCode D k)

noncomputable def paperDeepHole {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (u : ↥D → F) : Prop :=
  paperDist D k u = D.card - k

def claim_1 : Prop :=
  ∃ C : ℕ → ℕ, ∀ (k p : ℕ) [Fact (Nat.Prime p)],
    1 ≤ k → k ≤ p - 1 → C k ≤ p →
    {u : ↥(Finset.univ.erase (0 : ZMod p)) → ZMod p |
        paperDegree (Finset.univ.erase (0 : ZMod p)) u = k} =
    {u : ↥(Finset.univ.erase (0 : ZMod p)) → ZMod p |
        paperDeepHole (Finset.univ.erase (0 : ZMod p)) k u}

end Audit.A3922s84
