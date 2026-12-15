import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s1

def pfAlphabet (β : Type) : Type := Option (Option β)

def pfString (β : Type) : Type := List (pfAlphabet β)

def pfHash (β : Type) : pfAlphabet β := none
def pfDollar (β : Type) : pfAlphabet β := some none

def pfLift {β : Type} (b : β) : pfAlphabet β := some (some b)

def pfIsSubstring {β : Type} (u d : pfString β) : Prop :=
  ∃ a b : pfString β, d = List.append (List.append a u) b

def pfProperPrefix {β : Type} (p d : pfString β) : Prop :=
  ∃ t : pfString β, t ≠ [] ∧ d = List.append p t

def pfProperSuffix {β : Type} (s d : pfString β) : Prop :=
  ∃ t : pfString β, t ≠ [] ∧ d = List.append t s

def pfMarkers {β : Type} (w : ℕ) : Set (pfString β) :=
  { [pfHash β], List.replicate w (pfDollar β) }

def pfExtendedText {β : Type} (T : List β) (w : ℕ) : pfString β :=
  List.append (List.append [pfHash β] (List.map pfLift T))
    (List.replicate w (pfDollar β))

def pfEPrime {β : Type} (E : Set (pfString β)) (w : ℕ) : Set (pfString β) :=
  E ∪ pfMarkers w

def pfDictionaryConditions {β : Type} [LinearOrder β]
    (E : Set (pfString β)) (T : List β) (w : ℕ) (d : pfString β) : Prop :=
  pfIsSubstring d (pfExtendedText T w) ∧
  (∃! p : pfString β, pfProperPrefix p d ∧ p ∈ pfEPrime E w) ∧
  (∃! q : pfString β, pfProperSuffix q d ∧ q ∈ pfEPrime E w) ∧
  ∀ u : pfString β, u ∈ pfEPrime E w → pfIsSubstring u d →
    (∃ p : pfString β, pfProperPrefix p d ∧ p ∈ pfEPrime E w ∧
      d = List.append u p) ∨
    (∃ q : pfString β, pfProperSuffix q d ∧ q ∈ pfEPrime E w ∧
      d = List.append q u)

def pfDictionary {β : Type} [LinearOrder β]
    (E : Set (pfString β)) (T : List β) (w : ℕ) : Set (pfString β) :=
  {d | pfDictionaryConditions E T w d}

def pfSuffixSet {β : Type} [LinearOrder β]
    (E : Set (pfString β)) (T : List β) (w : ℕ) : Set (pfString β) :=
  {s | ∃ d ∈ pfDictionary E T w,
    ∃ a b : pfString β,
      d = List.append (List.append a s) b ∧ w < s.length}

def claim_1 : Prop :=
  ∀ (β : Type) [LinearOrder β] (E : Set (pfString β)) (T : List β) (w : ℕ),
    1 ≤ w →
    (∀ e ∈ E, e.length = w) →
    (∀ s ∈ pfSuffixSet E T w, ∀ s' ∈ pfSuffixSet E T w,
      s ≠ s' → (∃ r : pfString β, r ≠ [] ∧ s' = List.append s r) → False)

end Audit.A3499s1
