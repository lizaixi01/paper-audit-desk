import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s4

def claim_1 : Prop :=
  ∀ (Alpha : Type) [LinearOrder Alpha]
    (Sigma : Set Alpha) (hash dollar : Alpha)
    (_ : hash ≠ dollar)
    (_ : ∀ c ∈ Sigma, hash < c)
    (_ : ∀ c ∈ Sigma, dollar < c)
    (w : ℕ) (_ : 1 ≤ w)
    (T : List Alpha) (_ : ∀ c ∈ T, c ∈ Sigma)
    (E : Set (List Alpha)) (_ : ∀ e ∈ E, e.length = w ∧ ∀ c ∈ e, c ∈ Sigma),
    let E' : Set (List Alpha) := E ∪ {[hash], List.replicate w dollar}
    let text : List Alpha := [hash] ++ T ++ List.replicate w dollar
    let D : Set (List Alpha) :=
      { d : List Alpha |
        d <:+: text ∧
        (∃! p : List Alpha, p <+: d ∧ p ≠ d ∧ p ∈ E') ∧
        (∃! q : List Alpha, q <:+ d ∧ q ≠ d ∧ q ∈ E') ∧
        (∀ a u b : List Alpha, d = a ++ u ++ b → u ∈ E' →
          (a = [] ∧ b ≠ []) ∨ (a ≠ [] ∧ b = [])) }
    let S : Set (List Alpha) :=
      { s : List Alpha | w < s.length ∧ ∃ d : List Alpha, d ∈ D ∧ s <:+ d }
    ∀ (x x' fx fx' : List Alpha),
      x <:+ text → w < x.length →
      x' <:+ text → w < x'.length →
      fx ∈ S → fx <+: x →
      fx' ∈ S → fx' <+: x' →
      fx < fx' → x < x'

end Audit.A3499s4
