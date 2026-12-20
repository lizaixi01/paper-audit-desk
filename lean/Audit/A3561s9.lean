import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s9

open scoped BigOperators

noncomputable def edgeIdeal {V K : Type} [Fintype V] [DecidableEq V] [Field K] (G : SimpleGraph V) [DecidableRel G.Adj] : Ideal (MvPolynomial V K) :=
  let edges := ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2) |>.image (fun p => ({p.1,p.2}:Finset V))
  Ideal.span ((fun e : Finset V => ∏ v ∈ e, (MvPolynomial.X v : MvPolynomial V K)) '' (edges:Set (Finset V)))
noncomputable def maximalIdeal (V K : Type) [Fintype V] [Field K] : Ideal (MvPolynomial V K) := Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K)) '' ((Finset.univ : Finset V) : Set V))
def claim_1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (f : Fin (2*k+1) ↪ V), 1 ≤ k → G.Connected →
    (∀ i : Fin (2*k+1), G.Adj (f i) (f (i+1))) →
    (∀ v : V, (∀ i : Fin (2*k+1), f i ≠ v) → ∃! w : V, G.Adj v w) →
    ∀ t : ℕ, k+1 ≤ t →
    let I := edgeIdeal (K:=K) G
    let m := maximalIdeal V K
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I^t) = I.minimalPrimes ∪ {m} ∧
    ∃ e : V →₀ ℕ, (∑ v : V, e v = 2*t-1) ∧ (I^t).colon {MvPolynomial.monomial e (1:K)}=m

end Audit.A3561s9
