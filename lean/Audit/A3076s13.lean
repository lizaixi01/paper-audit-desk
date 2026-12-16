import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s13

structure BH where
  V : Finset Nat
  E : Finset (Finset Nat)
  B : Finset (Finset Nat × Finset Nat)
deriving DecidableEq

def trivialBH : BH := ⟨{1, 2}, {{1, 2}}, ∅⟩

def frameEdges (M : BH) : Finset (Finset Nat) :=
  M.E.filter (fun K => K.card = 2)

def spannedEdges (E : Finset (Finset Nat)) (X : Finset Nat) : Finset (Finset Nat) :=
  E.filter (fun K => K ⊆ X)

def subEdges (M : BH) (L : Finset Nat) : Finset (Finset Nat) :=
  M.E.filter (fun K => K ⊆ L)

def subB (M : BH) (L : Finset Nat) : Finset (Finset Nat × Finset Nat) :=
  M.B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)

def SpansForest (M : BH) (X : Finset Nat) : Prop :=
  ∀ S : Finset Nat, S ⊆ X → S.Nonempty →
    ((spannedEdges (frameEdges M) S).card : ℤ) ≤ (S.card : ℤ) - 1

def ind1 (S : Finset Nat) : Finset Nat → ℝ :=
  fun T => if T = S then 1 else 0

def tAB (A B : Finset Nat) : Finset Nat → ℝ :=
  ind1 (A ∪ B) - ind1 A - ind1 B + ind1 (A ∩ B)

def degCount (E : Finset (Finset Nat)) (X : Finset Nat) (v : Nat) : Nat :=
  ((spannedEdges E X).filter (fun e => v ∈ e)).card

def hFun (M : BH) (X : Finset Nat) : Finset Nat → ℝ :=
  - ind1 X
    + (∑ e ∈ spannedEdges (frameEdges M) X, ind1 e)
    - (∑ v ∈ X, (((degCount (frameEdges M) X v : ℝ) - 1) • ind1 {v}))

def inW (M : BH) (w : Finset Nat → ℝ) : Prop :=
  w ∈ Submodule.span ℝ {f : Finset Nat → ℝ | ∃ A B : Finset Nat, (A, B) ∈ M.B ∧ f = tAB A B}

def InQ (V : Finset Nat) (f : Finset Nat → ℝ) : Prop :=
  ∃ c : ℝ, ∃ α : Finset Nat → Finset Nat → ℝ, ∃ β : Finset Nat → ℝ,
    (∀ A ∈ V.powerset, ∀ B ∈ V.powerset, 0 ≤ α A B) ∧
    (∀ A ∈ V.powerset, 0 ≤ β A) ∧
    f = c • ind1 ∅
      + (∑ A ∈ V.powerset, ∑ B ∈ V.powerset, α A B • tAB A B)
      + (∑ A ∈ V.powerset, β A • ind1 A)

def IsThickBH (M : BH) : Prop :=
  ∃ w : Finset Nat → ℝ, ∃ q : Finset Nat → ℝ,
    inW M w ∧ InQ M.V q ∧ w + q = hFun M M.V

def secondE (M : BH) (L X : Finset Nat) (τ1 τ2 : Nat → Nat) : Finset (Finset Nat) :=
  M.E.biUnion (fun K1 => (subEdges M L).biUnion (fun K2 =>
    if X ⊆ K1 ∧ X ⊆ K2 then {K1.image τ1 ∪ K2.image τ2} else ∅))

def secondB (M : BH) (L X : Finset Nat) (τ1 τ2 : Nat → Nat) :
    Finset (Finset Nat × Finset Nat) :=
  M.E.biUnion (fun K1 => (subEdges M L).biUnion (fun K2 =>
    if X ⊆ K1 ∧ X ⊆ K2 then {(K1.image τ1, K2.image τ2)} else ∅))

def GlueStar (M : BH) (L X : Finset Nat) (M' : BH) : Prop :=
  L ∈ M.E ∧ X ⊆ L ∧ X ⊆ M.V ∧
  ∃ τ1 τ2 : Nat → Nat,
    Function.Injective τ1 ∧ Function.Injective τ2 ∧
    (∀ v ∈ M.V, ∀ w ∈ L, τ1 v = τ2 w ↔ v = w ∧ v ∈ X) ∧
    M'.V = M.V.image τ1 ∪ L.image τ2 ∧
    M'.E =
      M.E.image (fun K => K.image τ1) ∪
      (subEdges M L).image (fun K => K.image τ2) ∪
      secondE M L X τ1 τ2 ∧
    M'.B =
      M.B.image (fun p => (p.1.image τ1, p.2.image τ1)) ∪
      (subB M L).image (fun p => (p.1.image τ2, p.2.image τ2)) ∪
      secondB M L X τ1 τ2

inductive IsReflComp : BH → Prop
  | trivial : IsReflComp trivialBH
  | step {N M' : BH} {L X : Finset Nat} :
      IsReflComp N → GlueStar N L X M' → IsReflComp M'

inductive InC : BH → Prop
  | trivial : InC trivialBH
  | step {N M' : BH} {L X : Finset Nat} :
      InC N → SpansForest N X → GlueStar N L X M' → InC M'

def InR (V : Finset Nat) (E : Finset (Finset Nat)) : Prop :=
  ∃ M : BH, InC M ∧ M.V = V ∧ frameEdges M = E

def IsThickGraph (V : Finset Nat) (E : Finset (Finset Nat)) : Prop :=
  ∃ M : BH, IsReflComp M ∧ IsThickBH M ∧ M.V = V ∧ frameEdges M = E

def claim_1 : Prop :=
  ∀ (V : Finset Nat) (E : Finset (Finset Nat)), InR V E → IsThickGraph V E

end Audit.A3076s13
