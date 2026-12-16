import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3622s57

noncomputable def turanGraph (r n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % r ≠ v.val % r
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance turanGraphDecidableAdj (r n : ℕ) : DecidableRel (turanGraph r n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.val % r ≠ v.val % r))

noncomputable def cliqueCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : ℕ :=
  (G.cliqueFinset s).card

noncomputable def spectralRadius {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def turanEquationRoots (r n : ℕ) : Set ℝ :=
  {x : ℝ | x ^ r =
    ∑ s ∈ Finset.Icc 2 r,
      ((s : ℝ) - 1) * (cliqueCount (turanGraph r n) s : ℝ) * x ^ (r - s)}

def claim_1 : Prop :=
  ∀ (r n : ℕ), 1 ≤ r →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree (r + 1) → ¬ Nonempty (G ≃g turanGraph r n) →
      ∃ x : ℝ, x ∈ turanEquationRoots r n ∧
        (∀ y : ℝ, y ∈ turanEquationRoots r n → y ≤ x) ∧
        x = spectralRadius (turanGraph r n) ∧
        spectralRadius G < x

end Audit.A3622s57
