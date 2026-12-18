import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5313s63

abbrev Interval := ↥unitInterval

def fuzzyConjunction (C : Interval → Interval → Interval) : Prop :=
  (∀ a, Monotone (C a)) ∧ (∀ b, Monotone (fun a => C a b)) ∧
  C 0 0 = 0 ∧ C 0 1 = 0 ∧ C 1 0 = 0 ∧ C 1 1 = 1

noncomputable def naturalNegation (C : Interval → Interval → Interval) (x : Interval) :
    Interval :=
  sSup {t | C x t = 0}

def fuzzyNegation (N : Interval → Interval) : Prop :=
  Antitone N ∧ N 0 = 1 ∧ N 1 = 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (C : Interval → Interval → Interval),
    fuzzyConjunction C →
    (∀ x y, C x y = C y x) →
    fuzzyNegation (naturalNegation C) →
    Continuous (naturalNegation C) →
    ∀ x, naturalNegation C (naturalNegation C (naturalNegation C x)) =
      naturalNegation C (naturalNegation C x)

end Audit.A5313s63
