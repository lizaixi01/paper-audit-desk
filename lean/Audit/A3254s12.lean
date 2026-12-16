import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s12

def lineOf {F : Type} [Field F] (s t : F) : Set (F × F) :=
  {pt | pt.2 = s * pt.1 + t}

def pointSet (F : Type) [Field F] (a c : ℤ) : Set (F × F) :=
  (fun ij : ℤ × ℤ => ((ij.1 : F), (ij.2 : F))) ''
    {ij | ij.1 ∈ Finset.Icc (1 : ℤ) a ∧ ij.2 ∈ Finset.Icc (1 : ℤ) (2 * a * c)}

def lineSet (F : Type) [Field F] (a c : ℤ) : Set (Set (F × F)) :=
  (fun st : ℤ × ℤ => lineOf (st.1 : F) (st.2 : F)) ''
    {st | st.1 ∈ Finset.Icc (1 : ℤ) c ∧ st.2 ∈ Finset.Icc (1 : ℤ) (a * c)}

noncomputable def incidenceCount (F : Type) [Field F] (a c : ℤ) : ℕ :=
  {qt : (F × F) × Set (F × F) | qt.1 ∈ pointSet F a c ∧ qt.2 ∈ lineSet F a c ∧ qt.1 ∈ qt.2}.ncard

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (a c : ℤ),
    (∀ p : ℕ, CharP F p → p ≠ 0 → 2 * a * c < (p : ℤ)) →
    (((pointSet F a c).ncard : ℤ) = 2 * a ^ 2 * c ∧
      ((lineSet F a c).ncard : ℤ) = a * c ^ 2 ∧
      (∀ ℓ ∈ lineSet F a c,
        (((pointSet F a c ∩ ℓ).ncard : ℤ) = a)) ∧
      ((incidenceCount F a c : ℤ) = a ^ 2 * c ^ 2))

end Audit.A3254s12
