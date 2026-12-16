import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s15

/-- A finitary relation on `D`: an arity `n` together with a set of `n`-tuples. -/
def Rel (D : Type) := Σ n : ℕ, Set (Fin n → D)

/-- `f` preserves the relation `R` iff for all tuples `a` in `R`, the componentwise image of `a` under `f` is in `R`. -/
def Preserves {D : Type} (R : Rel D) (f : D → D) : Prop :=
  ∀ a ∈ R.2, (fun i => f (a i)) ∈ R.2

/-- The endomorphisms of the structure with domain `D` and relations `τ`:
unary operations which preserve all relations. -/
def End {D : Type} (τ : Set (Rel D)) : Set (D → D) :=
  {f | ∀ R ∈ τ, Preserves R f}

/-- `g` lies in the topological closure of a set of unary functions on `D`
(domain `D` discrete, function space with the topology of pointwise convergence):
every finite subset of `D` is matched by some member of the set. -/
def LocallyApproached {D : Type} (F : Set (D → D)) (g : D → D) : Prop :=
  ∀ s : Set D, s.Finite → ∃ f ∈ F, ∀ x ∈ s, f x = g x

def claim_1 : Prop :=
  ∀ (D : Type) (τ : Set (Rel D)),
    (∀ f ∈ End τ, ∀ g ∈ End τ, f ∘ g ∈ End τ)
    ∧ (id ∈ End τ)
    ∧ (∀ g : D → D, LocallyApproached (End τ) g → g ∈ End τ)

end Audit.A3422s15
