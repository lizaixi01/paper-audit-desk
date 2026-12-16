import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s23

def HypercubeVertex (n : ℕ) : Type := Fin n → Bool

def hypercubeGraph (n : ℕ) : SimpleGraph (HypercubeVertex n) where
  Adj u v := ∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j
  symm := by
    constructor
    intro u v h
    obtain ⟨i, hi, hj⟩ := h
    exact ⟨i, fun h' => hi h'.symm, fun j hj' => (hj j hj').symm⟩
  loopless := by
    constructor
    intro u h
    obtain ⟨i, hi, _⟩ := h
    exact hi rfl

def HypercubeEdge (n : ℕ) : Type :=
  { e : Sym2 (HypercubeVertex n) // e ∈ (hypercubeGraph n).edgeSet }

noncomputable def edgeDistanceToVertex (n : ℕ) (e : HypercubeEdge n) (w : HypercubeVertex n) : ℕ :=
  Sym2.lift
    ⟨fun a b => min ((hypercubeGraph n).dist a w) ((hypercubeGraph n).dist b w),
      by
        intro a b
        exact min_comm _ _⟩
    e.val

def IsEdgeMetricGenerator (n : ℕ) (S : Finset (HypercubeVertex n)) : Prop :=
  ∀ e₁ e₂ : HypercubeEdge n, e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDistanceToVertex n e₁ w ≠ edgeDistanceToVertex n e₂ w

noncomputable def edgeMetricDimension (n : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset (HypercubeVertex n),
    S.card = k ∧ IsEdgeMetricGenerator n S }

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → edgeMetricDimension n ≤ n

end Audit.A3322s23
