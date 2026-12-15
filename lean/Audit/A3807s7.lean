import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s7

abbrev GF4 := ZMod 2 × ZMod 2

def gadd (x y : GF4) : GF4 := (x.1 + y.1, x.2 + y.2)

def gmul (x y : GF4) : GF4 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def gomega : GF4 := (0, 1)

def gconj (x : GF4) : GF4 := (x.1 + x.2, x.2)

def gtrace (x : GF4) : ZMod 2 := x.1 + x.2

def gip (n : ℕ) (u v : Fin n → GF4) : ZMod 2 :=
  ∑ j, gtrace (gmul (u j) (gconj (v j)))

def gwt {n : ℕ} (u : Fin n → GF4) : ℕ :=
  (Finset.univ.filter fun j => u j ≠ 0).card

def gdual (n : ℕ) (C : Set (Fin n → GF4)) : Set (Fin n → GF4) :=
  {u | ∀ v ∈ C, gip n u v = 0}

def IsLinearGF4 (n : ℕ) (C : Set (Fin n → GF4)) : Prop :=
  (∀ u ∈ C, ∀ v ∈ C, (fun j => gadd (u j) (v j)) ∈ C) ∧
    (∀ u ∈ C, (fun j => gmul gomega (u j)) ∈ C)

def IsAssocCode (n k d : ℕ) (C : Set (Fin n → GF4)) : Prop :=
  IsLinearGF4 n C ∧
    (∀ u ∈ C, ∀ v ∈ C, gip n u v = 0) ∧
    C.ncard = 2 ^ (n - k) ∧
    (∀ u ∈ gdual n C, gwt u < d → u ∈ C)

def suppVec {n : ℕ} (u : Fin n → GF4) : Fin n → ZMod 2 :=
  fun j => if u j = 0 then 0 else 1

def suppCode (n : ℕ) (C : Set (Fin n → GF4)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ u ∈ C, v = suppVec u}

def binDual (n : ℕ) (B : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Set (Fin n → ZMod 2) :=
  {x | ∀ y ∈ B, ∑ j, x j * y j = 0}

def bwt {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0).card

def claim_1 : Prop :=
  ∀ n k d : ℕ, ∀ C : Set (Fin n → GF4), IsAssocCode n k d C →
    ∀ m : ℕ, (∃ x ∈ binDual n (suppCode n C), bwt x = m) →
      ∃ k' d' : ℕ, k' ≥ k - m ∧ d' ≥ d ∧
        ∃ C' : Set (Fin (n - m) → GF4), IsAssocCode (n - m) k' d' C'

end Audit.A3807s7
