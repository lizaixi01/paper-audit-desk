import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8989

open Classical

abbrev Coloring (N : ℕ) : Type := Sym2 (Fin N) → Bool

noncomputable def colorGraph {N : ℕ} (G : SimpleGraph (Fin N)) (col : Coloring N)
    (q : Bool) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun u v => G.Adj u v ∧ col (s(u, v)) = q)

noncomputable def BiDenseSubset {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N))
    (eps rho : ℝ) : Prop :=
  ∀ A B : Finset (Fin N), A ⊆ U → B ⊆ U → Disjoint A B → A.Nonempty → B.Nonempty →
    eps * (U.card : ℝ) ≤ (A.card : ℝ) → eps * (U.card : ℝ) ≤ (B.card : ℝ) →
    rho ≤ (G.edgeDensity A B : ℝ)

noncomputable def DenseColoringF {N : ℕ} (G : SimpleGraph (Fin N)) (col : Coloring N)
    (alpha beta rho : ℝ) (f : ℝ → ℕ → ℝ) (D1 D2 : ℕ) : Prop :=
  ∃ (q : Bool) (t : ℕ) (S : Fin t → Finset (Fin N)) (d : Fin t → ℕ),
    (∀ i, alpha * (N : ℝ) ≤ ((S i).card : ℝ)) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∑ i, d i) + t = (if q then D1 else D2) + 1 ∧
    (∀ i, BiDenseSubset (colorGraph G col q) (S i) (f rho (d i)) rho) ∧
    (∀ i j, i < j → ∀ v, v ∈ S i →
      (((colorGraph G col (!q)).neighborFinset v ∩ (S j)).card : ℝ) ≤ beta * ((S j).card : ℝ))

noncomputable def UniversalF (alpha beta rho : ℝ) (f : ℝ → ℕ → ℝ) (D1 D2 : ℕ) : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (col : Coloring N),
    DenseColoringF G col alpha beta rho f D1 D2

def Dh (h : ℕ) : ℕ := 2 ^ h - 1

noncomputable def alphaH (f : ℝ → ℕ → ℝ) (rho : ℝ) (h : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 * (h : ℤ))) * (f rho 0)⁻¹ * (f rho (2 ^ h - 1))⁻¹ *
    ∏ i ∈ Finset.range (h + 1), (f rho (2 ^ i - 1)) ^ 2

def claim_1 : Prop :=
  ∀ (h : ℕ) (rho : ℝ) (f : ℝ → ℕ → ℝ),
    f rho 0 = 1 →
    f rho (2 ^ h - 1) ≠ 0 →
    UniversalF (alphaH f rho h) ((2 : ℝ) ^ (h + 1) * rho) rho f (Dh h) (Dh h)

end Audit.A8989
