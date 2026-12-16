import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s18

structure RelStruct where
  carrier : Type
  decidableEq : DecidableEq carrier
  rels : List (Set (List carrier))

def IsAut (S : RelStruct) (g : S.carrier ≃ S.carrier) : Prop :=
  ∀ R ∈ S.rels, ∀ u : List S.carrier,
    u ∈ R ↔ u.map g.toEmbedding ∈ R

def IsFiniteIso (S : RelStruct) (s t : Finset S.carrier)
    (f : S.carrier → S.carrier) : Prop :=
  (∀ x ∈ s, f x ∈ t) ∧
  (∀ y ∈ t, ∃ x ∈ s, f x = y) ∧
  (∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y)

def IsPartialIso (S : RelStruct) (s t : Finset S.carrier)
    (f : S.carrier → S.carrier) : Prop :=
  IsFiniteIso S s t f ∧
  ∀ R ∈ S.rels, ∀ u : List S.carrier,
    (∀ x ∈ u, x ∈ s) →
    (u.map f ∈ R ↔ u ∈ R)

def IsHomogeneous (S : RelStruct) : Prop :=
  ∀ s t : Finset S.carrier, ∀ f : S.carrier → S.carrier,
    IsPartialIso S s t f →
    ∃ g : S.carrier ≃ S.carrier,
      (∀ x ∈ s, g x = f x) ∧ IsAut S g

def IsConstantPartialIso (S : RelStruct) (c : List S.carrier)
    (s t : Finset S.carrier) (f : S.carrier → S.carrier) : Prop :=
  IsPartialIso S s t f ∧
  (∀ x ∈ c, x ∈ s) ∧
  (∀ x ∈ c, x ∈ t) ∧
  (∀ x ∈ c, f x = x)

def IsConstantAut (S : RelStruct) (c : List S.carrier)
    (g : S.carrier ≃ S.carrier) : Prop :=
  IsAut S g ∧ ∀ x ∈ c, g x = x

def IsHomogeneousConstantExpansion (S : RelStruct) (c : List S.carrier) : Prop :=
  ∀ s t : Finset S.carrier, ∀ f : S.carrier → S.carrier,
    IsConstantPartialIso S c s t f →
    ∃ g : S.carrier ≃ S.carrier,
      (∀ x ∈ s, g x = f x) ∧ IsConstantAut S c g

def claim_1 : Prop :=
  ∀ (S : RelStruct) (c : List S.carrier),
    IsHomogeneous S → IsHomogeneousConstantExpansion S c

end Audit.A3422s18
