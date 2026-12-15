import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s7

structure Hypergraph (V : Type) where
  E : Multiset (Finset V)

open Classical in
noncomputable def Hypergraph.deg {V : Type} (H : Hypergraph V) (v : V) : ℕ :=
  Multiset.countP (fun e => v ∈ e) H.E

open Classical in
noncomputable def Hypergraph.Linear {V : Type} (H : Hypergraph V) : Prop :=
  ∀ e ∈ H.E, ∀ f ∈ H.E, e ≠ f → (e ∩ f).card ≤ 1

open Classical in
noncomputable def Hypergraph.pull {V V' : Type} (K : Hypergraph V') (ι : V → V')
    (hι : Function.Injective ι) : Hypergraph V where
  E := Multiset.map (fun f => Finset.preimage f ι hι.injOn)
    (Multiset.filter (fun f => (Finset.preimage f ι hι.injOn).Nonempty) K.E)

open Classical in
noncomputable def claim_1 : Prop :=
  ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, 0 < x → x ≤ 1 → 0 < f x ∧ f x ≤ 1) ∧
  ∀ (r : ℕ), 1 ≤ r ∧ (1 / (r : ℝ)) ≤ 1 / 3 →
  ∀ (N₀ D₀ C₀ : ℝ),
    0 < N₀ → 1 / N₀ ≤ f (1 / (r : ℝ)) →
    0 < D₀ → 1 / D₀ ≤ f (1 / (r : ℝ)) →
    0 < C₀ → 1 / C₀ ≤ f (1 / (r : ℝ)) →
    ∀ (N : ℕ) (C D : ℝ),
      N₀ ≤ (N : ℝ) → C₀ ≤ C → D₀ ≤ D →
      ∀ (V : Type) (_ : Fintype V), Fintype.card V = N →
      ∀ H : Hypergraph V,
        H.Linear →
        (∀ v : V, (H.deg v : ℝ) ≤ D) →
        (∀ e ∈ H.E, e.card ≤ r) →
        ∃ (V' : Type) (_ : Fintype V') (K : Hypergraph V') (ι : V → V'),
          ∃ hι : Function.Injective ι,
            K.Linear ∧
            (∀ e ∈ K.E, e.card = r) ∧
            H.E ≤ (Hypergraph.pull K ι hι).E ∧
            (∀ g ∈ (Hypergraph.pull K ι hι).E - H.E, g.card ≤ 1) ∧
            (∀ v : V', D - C ≤ (K.deg v : ℝ) ∧ (K.deg v : ℝ) ≤ D) ∧
            (∀ v : V, D - C ≤ (H.deg v : ℝ) → K.deg (ι v) = H.deg v) ∧
            ((Fintype.card V' : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 1) ^ 2 * D ^ 3 * (N : ℝ))

end Audit.A3635s7
