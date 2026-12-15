import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3442s27

def ABRel {F : Type} [Field F] {q I I' J : Type} [DecidableEq q] [Fintype q]
    (a : I → q → F) (iI : I → q) (iJ : J → q) (iJ' : J → I')
    (x : I → F) (x' : I' → F) : Prop :=
  ∃ w : q → F,
    (∀ i, w (iI i) + ∑ j, a i j * w j = x i) ∧
    (∀ k, w (iJ k) = x' (iJ' k))

def Ymat {F : Type} [Field F] {q I J : Type} [DecidableEq q] [Fintype q] [Fintype J]
    (a : I → q → F) (iI : I → q) (iJ : J → q) : Matrix I q F :=
  fun i j => ((if iI i = j then 1 else 0) + a i j) *
    (if ∃ k : J, iJ k = j then 0 else 1)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (q I I' J : Type)
    [DecidableEq q] [Fintype q] [Fintype I] [Fintype J]
    (a : I → q → F) (iI : I → q) (iJ : J → q) (iJ' : J → I'),
    (∀ (w : q → F) (x : I → F) (x' : I' → F),
        (∀ i, x i = w (iI i) + ∑ j, a i j * w j) →
        (∀ k, x' (iJ' k) = w (iJ k)) →
        ABRel a iI iJ iJ' x x') ∧
    (∀ x' : I' → F,
        ∃ (v : I → F) (S : Submodule F (I → F)),
          {x : I → F | ABRel a iI iJ iJ' x x'} =
            (fun t => v + t) '' (S : Set (I → F)) ∧
          Module.finrank F S = (Ymat a iI iJ).rank) ∧
    (∀ x : I → F,
        Set.Nonempty {x' : I' → F | ABRel a iI iJ iJ' x x'} →
        ∃ (v : I' → F) (S : Submodule F (I' → F)),
          {x' : I' → F | ABRel a iI iJ iJ' x x'} =
            (fun t => v + t) '' (S : Set (I' → F)) ∧
          Module.finrank F S = (Ymat a iI iJ).rank)

end Audit.A3442s27
