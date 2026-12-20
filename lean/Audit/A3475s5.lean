import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s5

open scoped BigOperators
def derivative {F : Type} [Field F] (c a : F) (f : F → F) (x : F) : F :=
  f (x+a)-c*f x
def uniformity {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) (f : F → F) : ℕ :=
  Finset.univ.sup (fun ab : F × F =>
    (Finset.univ.filter (fun x : F => derivative c ab.1 f x=ab.2)).card)
def trace {F : Type} [Field F] (p m : ℕ) (x : F) : F :=
  ∑ j∈Finset.range m,x^(p^j)
def claim_1 : Prop :=
  ∀ p m : ℕ,Nat.Prime p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],Fintype.card F=p^m →
    ∀ c γ : F,c≠1 → ∀ (G f : F → F) (inv : F → F → F),
    uniformity c G=1 →
    (∀ a x,inv a (derivative c a G x)=x ∧ derivative c a G (inv a x)=x) →
    (∀ x,f x^p=f x) →
      (p=2 → (uniformity c (fun x => G x+γ*f x)=1 ↔
        ∀ a y,derivative c a f (inv a (y+γ))=derivative c a f (inv a y))) ∧
      (p≠2 → ∀ ζ : ℂ,IsPrimitiveRoot ζ p →
        (uniformity c (fun x => G x+γ*f x)=1 ↔
          ∃ H : F → F → F,
            (∀ a x,derivative c a f x=trace p m (H a x)) ∧
            (∀ a lam : F,∀ beta : ℕ,0 < beta → beta<p → trace p m (γ*lam)=(beta:F) →
              ∃ t : F → ℕ,(∀ y,trace p m ((beta:F)*H a (inv a y)+lam*y)=(t y:F)) ∧
                (∑ y : F,ζ^(t y))=0)))

end Audit.A3475s5
