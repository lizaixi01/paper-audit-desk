import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s10

abbrev GF4 := ZMod 2 × ZMod 2

def gfMul (x y : GF4) : GF4 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def gfConj (x : GF4) : GF4 := gfMul x x

def gfOne : GF4 := (1, 0)

def gfOmega : GF4 := (1, 1)

def binToGF4 (a : ZMod 2) : GF4 := (a, 0)

def wt {n : ℕ} (v : Fin n → GF4) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def wtBin {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def traceStar {n : ℕ} (u v : Fin n → GF4) : GF4 :=
  ∑ j, (gfMul (u j) (gfConj (v j)) + gfMul (gfConj (u j)) (v j))

def IsBinarySimplexCode (m : ℕ)
    (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) S = m ∧
    (∀ u ∈ S, u ≠ 0 → 2 ^ (m - 1) ≤ wtBin u) ∧
    ∃ u ∈ S, u ≠ 0 ∧ wtBin u = 2 ^ (m - 1)

def IsFixedPointFreeAutomorphism (m : ℕ)
    (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2))
    (f : S ≃ₗ[ZMod 2] S) : Prop :=
  ∀ u : S, u ≠ 0 → f u ≠ u

def simplexGeneratorVector (m : ℕ)
    (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2))
    (f : S ≃ₗ[ZMod 2] S) (u : S) :
    Fin (2 ^ m) → GF4 :=
  fun i =>
    if h : i.val < 2 ^ m - 1 then
      binToGF4 ((u : Fin (2 ^ m - 1) → ZMod 2) ⟨i.val, h⟩) +
        gfMul gfOmega
          (binToGF4 (((f u : S) : Fin (2 ^ m - 1) → ZMod 2) ⟨i.val, h⟩))
    else 0

noncomputable def simplexCodeG (m : ℕ)
    (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2))
    (f : S ≃ₗ[ZMod 2] S) :
    AddSubgroup (Fin (2 ^ m) → GF4) :=
  AddSubgroup.closure
    ({v | ∃ u : S, v = simplexGeneratorVector m S f u} ∪
      {fun _ => gfOne, fun _ => gfOmega})

def YieldsQuantumCode (m : ℕ)
    (C : AddSubgroup (Fin (2 ^ m) → GF4)) : Prop :=
  ∃ Q : Submodule ℂ (Fin (2 ^ (2 ^ m)) → ℂ),
    Module.finrank ℂ Q = 2 ^ (2 ^ m - m - 2) ∧
      ∀ u : Fin (2 ^ m) → GF4,
        (∀ v ∈ C, traceStar u v = 0) → u ∉ C → 3 ≤ wt u

def claim_1 : Prop :=
  ∀ (m : ℕ)
    (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2))
    (f : S ≃ₗ[ZMod 2] S),
    IsBinarySimplexCode m S →
    gfMul gfOmega gfOmega = gfOmega + gfOne →
    IsFixedPointFreeAutomorphism m S f →
    Nat.card (simplexCodeG m S f) = 2 ^ (m + 2) ∧
      YieldsQuantumCode m (simplexCodeG m S f)

end Audit.A3807s10
