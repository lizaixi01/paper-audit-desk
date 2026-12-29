import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Subsingleton
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10794s1

abbrev PaiIntroSubspace (K : Type) [Field K] (n : ℕ) :=
  Submodule K (Fin n → K)

noncomputable def paiIntroDistance {K : Type} [Field K] {n : ℕ}
    (X Y : PaiIntroSubspace K n) : ℕ :=
  Module.finrank K X + Module.finrank K Y -
    2 * Module.finrank K (X ⊓ Y : PaiIntroSubspace K n)

def paiIntroLinear {K : Type} [Field K] {n : ℕ}
    (C : Set (PaiIntroSubspace K n)) : Prop :=
  ∃ z : C, z.val = ⊥ ∧
    ∃ add : C → C → C,
      (∀ x y w : C, add (add x y) w = add x (add y w)) ∧
      (∀ x y : C, add x y = add y x) ∧
      (∀ x : C, add z x = x ∧ add x z = x) ∧
      (∀ x : C, add x x = z) ∧
      (∀ x y w : C, paiIntroDistance x.val y.val =
        paiIntroDistance (add x w).val (add y w).val)

def paiIntroEquidistant {K : Type} [Field K] {n : ℕ}
    (C : Set (PaiIntroSubspace K n)) : Prop :=
  ∃ d : ℕ, ∀ x y : C, x ≠ y → paiIntroDistance x.val y.val = d

noncomputable def paiIntroMinDist {K : Type} [Field K] {n : ℕ}
    (C : Set (PaiIntroSubspace K n)) : ℕ :=
  sInf {d : ℕ | ∃ x y : C, x ≠ y ∧ paiIntroDistance x.val y.val = d}

noncomputable def paiIntroMaxDim {K : Type} [Field K] {n : ℕ}
    (C : Set (PaiIntroSubspace K n)) : ℕ :=
  sSup {l : ℕ | ∃ x : C, Module.finrank K x.val = l}

-- Basu, arXiv:2107.10820v1, p. 2, with maximum value from Corollary 17, p. 6.
noncomputable def paiIntroNormalized {K : Type} [Field K] {n : ℕ}
    (C : Set (PaiIntroSubspace K n)) : ℚ :=
  (paiIntroMinDist C : ℚ) / (2 * (paiIntroMaxDim C : ℚ))

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n : ℕ), 0 < n →
    ∀ C : Set (PaiIntroSubspace K n), paiIntroLinear C →
      -- [REPAIR] A minimum over distinct codewords requires at least two words.
      C.Nontrivial → paiIntroEquidistant C →
        paiIntroNormalized C = 1 / 2 ∧
        ∀ D : Set (PaiIntroSubspace K n), paiIntroLinear D →
          -- [REPAIR] Use the same domain of definition for comparison codes.
          D.Nontrivial → paiIntroNormalized D ≤ paiIntroNormalized C

end Audit.A10794s1
