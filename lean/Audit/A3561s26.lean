import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s26

def IsSquareFreeMonomialIdeal (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) : Prop :=
  (∀ e ∈ I, e.Nonempty) ∧
  (∀ e ∈ I, ∀ f ∈ I, e ⊆ f → e = f)

def MinorOf (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) (D C : Finset V) : Finset (Finset V) :=
  (I.filter (fun e => Disjoint e D)).image (fun e => e \ C) |>.filter (fun e => e.Nonempty)

def IsProperMinor (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) (D C : Finset V) : Prop :=
  (D ∪ C).Nonempty ∧ Disjoint D C ∧ MinorOf V I D C ≠ I

def IsNormallyTorsionFree (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) (Ass : Finset (Finset V) → ℕ → Set (Finset V)) : Prop :=
  I ≠ ∅ ∧ ∀ t : ℕ, t ≥ 1 → Ass I t ⊆ Ass I 1

def IsMonomialGrade (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) (beta1 : ℕ) : Prop :=
  (∃ edges : Fin beta1 → Finset V,
    (∀ j, edges j ∈ I) ∧
    (∀ j k : Fin beta1, j ≠ k → Disjoint (edges j) (edges k))) ∧
  (∀ m : ℕ, (∃ edges : Fin m → Finset V,
    (∀ j, edges j ∈ I) ∧
    (∀ j k : Fin m, j ≠ k → Disjoint (edges j) (edges k))) → m ≤ beta1)

def IsHeight (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) (h : ℕ) : Prop :=
  (∃ cover : Finset V, cover.card = h ∧
    (∀ e ∈ I, (e ∩ cover).Nonempty) ∧
    (∀ c' : Finset V, (∀ e ∈ I, (e ∩ c').Nonempty) → h ≤ c'.card))

def HasPackingProperty (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) : Prop :=
  (∀ D C : Finset V, Disjoint D C →
    ∀ h beta1 : ℕ, IsHeight V (MinorOf V I D C) h → IsMonomialGrade V (MinorOf V I D C) beta1 → h = beta1)

def IsUnmixed (V : Type*) [Fintype V] [LinearOrder V]
    (I : Finset (Finset V)) : Prop :=
  ∃ d : ℕ, ∀ S : Finset V,
    (∀ e ∈ I, ¬(e ⊆ S)) →
    (∀ v : V, v ∉ S → ∃ e ∈ I, ¬(e ⊆ S ∪ {v})) →
    S.card = d

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type*) [Fintype V] [LinearOrder V],
  ∀ (I : Finset (Finset V)) (Ass : Finset (Finset V) → ℕ → Set (Finset V)) (m : Finset V),
  IsSquareFreeMonomialIdeal V I →
  m = Finset.univ →
  (∀ D C : Finset V, Disjoint D C → (D ∪ C).Nonempty →
    MinorOf V I D C ≠ ∅ → MinorOf V I D C ≠ I →
    IsNormallyTorsionFree V (MinorOf V I D C) Ass) →
  (∀ beta1 : ℕ, IsMonomialGrade V I beta1 →
    (∀ t : ℕ, t ≥ 1 → t ≤ beta1 → m ∉ Ass I t) ∧
    (¬HasPackingProperty V I → ∀ beta1' : ℕ, IsMonomialGrade V I beta1' → m ∈ Ass I (beta1' + 1)) ∧
    (IsUnmixed V I → HasPackingProperty V I → IsNormallyTorsionFree V I Ass))

end Audit.A3561s26
