import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finsupp.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s65

open scoped Classical

/-- Independent set polynomial `P_G(λ) = ∑_{I ∈ I(G)} λ ^ |I|`. -/
noncomputable def indepPoly {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v),
    lam ^ I.card

/-- Independent set polynomial of the complete bipartite graph `K_{a, b}` at fugacity `λ`. -/
noncomputable def bicliquePoly (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ a + (1 + lam) ^ b - 1

/-- Total mass `S(ρ) = ∑_i ρ_i` of a finitely supported rational degree-weight sequence `ρ`. -/
def totalMass (ρ : ℕ →₀ ℚ) : ℚ :=
  ρ.sum (fun _ q => q)

/-- Set of positive indices `i ≥ 1` with `ρ_i ≠ 0`. -/
def posSupport (ρ : ℕ →₀ ℚ) : Finset ℕ :=
  ρ.support.filter (fun i => 0 < i)

/-- A finite nonempty graph G on `Fin N` realizes the degree-weight profile `ρ`
(normalized by its total mass `S = ∑_i ρ_i > 0`). -/
def RealizesProfile (ρ : ℕ →₀ ℚ) (N : ℕ) (G : SimpleGraph (Fin N)) : Prop :=
  0 < N ∧
  ∀ i : ℕ, ((Finset.univ.filter (fun v : Fin N => G.degree v = i)).card : ℚ) * totalMass ρ =
    ρ i * (N : ℚ)

/-- Semantic maximum `f_max(ρ; λ)` on finitely supported nonnegative rational sequences `ρ`,
extended from `∑ ρ_i = 1` by homogeneity `P_G(λ) ^ (S(ρ) / |V(G)|)` (with `f_max(0; λ) = 1`). -/
noncomputable def fMax (ρ : ℕ →₀ ℚ) (lam : ℝ) : ℝ :=
  if totalMass ρ = 0 then 1
  else sSup {x : ℝ | ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
    RealizesProfile ρ N G ∧ x = (indepPoly G lam) ^ ((totalMass ρ : ℝ) / (N : ℝ))}

/-- Section 5.1 of arXiv:1805.04021v3 (p. 11), printed initial value and two recursion equations
for `f_max(ρ; λ)` on finitely supported nonnegative rational sequences `ρ` and `λ > 0`. -/
def claim_1 : Prop :=
  ∀ (lam : ℝ) (ρ : ℕ →₀ ℚ), 0 < lam → (∀ i : ℕ, 0 ≤ ρ i) →
    (posSupport ρ = ∅ → fMax ρ lam = (2 : ℝ) ^ (ρ 0 : ℝ)) ∧
    (∀ hne : (posSupport ρ).Nonempty,
      let δ := (posSupport ρ).min' hne
      let Δ := (posSupport ρ).max' hne
      ((δ : ℚ) * ρ δ ≤ (Δ : ℚ) * ρ Δ →
        fMax ρ lam =
          (bicliquePoly δ Δ lam) ^ ((ρ δ / (Δ : ℚ) : ℚ) : ℝ) *
            fMax (ρ - Finsupp.single δ (ρ δ) - Finsupp.single Δ (((δ : ℚ) / (Δ : ℚ)) * ρ δ)) lam) ∧
      ((Δ : ℚ) * ρ Δ ≤ (δ : ℚ) * ρ δ →
        fMax ρ lam =
          (bicliquePoly δ Δ lam) ^ ((ρ Δ / (δ : ℚ) : ℚ) : ℝ) *
            fMax (ρ - Finsupp.single δ (((Δ : ℚ) / (δ : ℚ)) * ρ Δ) - Finsupp.single Δ (ρ Δ)) lam))

end Audit.A4031s65
