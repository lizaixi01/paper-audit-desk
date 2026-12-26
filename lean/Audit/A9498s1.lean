import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9498s1

abbrev PaperBitString := List Bool

abbrev PaperBoolFunc := PaperBitString → PaperBitString → Bool

def paperXor (a b : Bool) : Bool :=
  a != b

def paperDistributed (a b c : Bool) : Prop :=
  c = paperXor a b

def PaperProbWeight {Ω : Type*} (w : Ω → ℝ) : Prop :=
  (∀ ω : Ω, 0 ≤ w ω) ∧ HasSum w 1

noncomputable def paperEventProb {Ω : Type*} (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  tsum (fun ω : {ω : Ω // E ω} => w ω.1)

noncomputable def paperSuccessProb {Ω : Type*} (w : Ω → ℝ) (f : PaperBoolFunc)
    (a b : PaperBitString → Ω → Bool) (x y : PaperBitString) : ℝ :=
  paperEventProb w (fun ω : Ω => paperDistributed (a x ω) (b y ω) (f x y))

def PaperSharedRandomProtocol (f : PaperBoolFunc) (m n : Nat) : Prop :=
  ∃ (Ω : Type) (w : Ω → ℝ),
    PaperProbWeight w ∧
    ∃ (a b : PaperBitString → Ω → Bool),
      ∀ (x y : PaperBitString), x.length = m → y.length = n →
        ((1 : ℝ) / 2) < paperSuccessProb w f a b x y

def PaperBiased (f : PaperBoolFunc) : Prop :=
  ∀ m n : Nat, PaperSharedRandomProtocol f m n

def claim_1 : Prop :=
  ∀ f : PaperBoolFunc, PaperBiased f

end Audit.A9498s1
