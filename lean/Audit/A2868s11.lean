import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2868s11

def tensorProductGraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨by
    intro x y h
    exact ⟨G.symm.symm x.1 y.1 h.1, H.symm.symm x.2 y.2 h.2⟩⟩
  loopless := ⟨by
    intro x h
    exact G.loopless.irrefl x.1 h.1⟩

def colorableWith {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ u v : V, G.Adj u v → f u ≠ f v

noncomputable def graphChromaticNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | colorableWith G k}

def claim_1 : Prop :=
  ∃ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    graphChromaticNumber (tensorProductGraph G H) <
      min (graphChromaticNumber G) (graphChromaticNumber H)

end Audit.A2868s11
