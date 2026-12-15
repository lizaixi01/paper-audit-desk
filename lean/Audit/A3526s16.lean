import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s16

def crossDependent {Y : Type*} (s : ℕ)
    (families : ℕ → Finset (Finset Y)) : Prop :=
  ¬ ∃ f : Fin (s + 1) → Finset Y,
    (∀ i, f i ∈ families (i.val + 1)) ∧
    ∀ i j, i ≠ j → Disjoint (f i) (f j)

def nestedFamilies {Y : Type*} (s : ℕ)
    (families : ℕ → Finset (Finset Y)) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ s → families (i + 1) ⊆ families i

def tMatching {Y : Type*} (l t : ℕ)
    (B : Finset (Finset Y)) : Prop :=
  B.card = t ∧
  (∀ A ∈ B, A.card = l) ∧
  ∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C

def claim_1 : Prop :=
  ∀ (Y : Type*) [Fintype Y] [DecidableEq Y] (s l t x q : ℕ),
    1 ≤ x →
    x ≤ s + 1 →
    1 ≤ q →
    q ≤ s + 1 →
    s + x + 1 ≤ t →
    t * l ≤ Fintype.card Y →
    ∀ families : ℕ → Finset (Finset Y),
      (∀ i : ℕ, 1 ≤ i → i ≤ s + 1 →
        ∀ A ∈ families i, A.card = l) →
      crossDependent s families →
      nestedFamilies s families →
      ∀ B : Finset (Finset Y),
        tMatching l t B →
        (x ≤ (B ∩ families (s + 1)).card →
          (∑ i ∈ Finset.Icc 1 s, ((B ∩ families i).card : ℚ)) +
              (q : ℚ) * ((B ∩ families (s + 1)).card : ℚ) ≤
            (s : ℚ) * (t : ℚ) +
              (q : ℚ) * ((B ∩ families (s + 1)).card : ℚ) -
              (s : ℚ) * (x : ℚ)) ∧
        ((B ∩ families (s + 1)).card ≤ x →
          (∑ i ∈ Finset.Icc 1 s, ((B ∩ families i).card : ℚ)) +
              (q : ℚ) * ((B ∩ families (s + 1)).card : ℚ) ≤
            (s : ℚ) * (t : ℚ) -
              ((B ∩ families (s + 1)).card : ℚ) *
                ((x : ℚ) -
                  (q : ℚ) * ((B ∩ families (s + 1)).card : ℚ) /
                    ((s : ℚ) + 1)))

end Audit.A3526s16
