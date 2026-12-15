import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s3

structure HexagonGraph where
  V : Type
  FintypeV : Fintype V
  edge : V → V → Prop
  centre : V
  hexagon : Fin 6 → V
  distinct : Function.Injective hexagon

structure JGraph where
  V : Type
  FintypeV : Fintype V
  edge : V → V → Prop
  copies : Fin 13 → HexagonGraph
  embedding : ∀ i, (copies i).V → V
  embedding_injective : ∀ i, Function.Injective (embedding i)
  embedding_edge : ∀ i x y, (copies i).edge x y →
    edge (embedding i x) (embedding i y)

structure SpatialSymmetry (J : JGraph) where
  rotate : J.V ≃ J.V
  reflect : J.V ≃ J.V
  rotate_edge : ∀ x y, J.edge x y → J.edge (rotate x) (rotate y)
  reflect_edge : ∀ x y, J.edge x y → J.edge (reflect x) (reflect y)

def IsColouring {J : JGraph} (C : Type) [Fintype C]
    (c : J.V → C) : Prop :=
  ∀ x y, J.edge x y → c x ≠ c y

def HasMonochromaticTriple {J : JGraph} {C : Type}
    (c : J.V → C) (H : HexagonGraph)
    (e : H.V → J.V) : Prop :=
  ∃ a b d : H.V,
    a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ c (e a) = c (e b) ∧ c (e b) = c (e d)

def TripleFree {J : JGraph} {C : Type}
    (c : J.V → C) : Prop :=
  ∀ i, ¬ HasMonochromaticTriple c (J.copies i) (J.embedding i)

def EssentiallyEqual {J : JGraph} (black : Set J.V)
    (S : SpatialSymmetry J) {C : Type} (c d : J.V → C) : Prop := by
  classical
  exact ∃ g : J.V ≃ J.V,
    (g = S.rotate ∨ g = S.reflect ∨
      (∃ k : ℕ, g = S.rotate^k)) ∧
    (∀ x y, J.edge x y → J.edge (g x) (g y)) ∧
    ∃ p : C ≃ C,
      ∃ q : {x : J.V // x ∈ black} ≃ {x : J.V // x ∈ black},
        ∀ x, d (g x) =
          if h : x ∈ black then p (c (q ⟨x, h⟩)) else p (c x)

def EssentiallyDistinct {J : JGraph} (black : Set J.V)
    (S : SpatialSymmetry J) {C : Type} [Fintype C]
    (c : J.V → C) : Prop :=
  Fintype.card C = 4 ∧ IsColouring C c ∧ TripleFree c

def claim_1 : Prop :=
  ∃ (J : JGraph) (black : Set J.V) (S : SpatialSymmetry J)
    (C : Type) (inst : Fintype C),
    ∃ colourings : Fin 6 → J.V → C,
      (∀ i, EssentiallyDistinct black S (colourings i)) ∧
      ∀ c : J.V → C, EssentiallyDistinct black S c →
        ∃ i, EssentiallyEqual black S (colourings i) c

end Audit.A3024s3
