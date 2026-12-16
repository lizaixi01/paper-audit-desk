import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s25

noncomputable def iReal {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (Nat.card {I : Finset V // ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v} : ℝ)

noncomputable def degNat {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

noncomputable def edgeFactor {V : Type} (G : SimpleGraph V) (s : Sym2 V) : ℝ :=
  let p : V × V := Quot.out s
  (((2 : ℝ) ^ (degNat G p.1) + (2 : ℝ) ^ (degNat G p.2) - 1) ^
    ((1 : ℝ) / ((degNat G p.1 : ℝ) * (degNat G p.2 : ℝ))))

noncomputable def edgeProd {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact ∏ s ∈ Finset.univ.filter (fun s : Sym2 V => s ∈ G.edgeSet), edgeFactor G s

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ v : V, degNat G v ≠ 0) → iReal G ≤ edgeProd G

end Audit.A3613s25
