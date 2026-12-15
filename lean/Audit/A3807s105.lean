import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s105

abbrev GF4 : Type := ZMod 2 × ZMod 2

def gf4Zero : GF4 := (0, 0)

def gf4One : GF4 := (1, 0)

def gf4Omega : GF4 := (0, 1)

def gf4OmegaBar : GF4 := (1, 1)

def gf4Add (x y : GF4) : GF4 := (x.1 + y.1, x.2 + y.2)

def gf4Mul (x y : GF4) : GF4 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def gf4Conj (x : GF4) : GF4 := gf4Mul x x

def gf4Tr (x : GF4) : ZMod 2 := (gf4Add x (gf4Conj x)).1

def gf4VecAdd (n : ℕ) (u v : Fin n → GF4) : Fin n → GF4 :=
  fun i => gf4Add (u i) (v i)

def gf4Wt (n : ℕ) (u : Fin n → GF4) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ gf4Zero)).card

def gf4TraceInner (n : ℕ) (u v : Fin n → GF4) : ZMod 2 :=
  ∑ j : Fin n, gf4Tr (gf4Mul (u j) (gf4Conj (v j)))

def gf4Dual (n : ℕ) (C : Finset (Fin n → GF4)) : Finset (Fin n → GF4) :=
  Finset.univ.filter (fun u => ∀ v ∈ C, gf4TraceInner n u v = 0)

def IsAdditiveGF4Code (n : ℕ) (C : Finset (Fin n → GF4)) : Prop :=
  (fun _ => gf4Zero) ∈ C ∧
    ∀ u ∈ C, ∀ v ∈ C, gf4VecAdd n u v ∈ C

def IsSelfOrthogonalGF4 (n : ℕ) (C : Finset (Fin n → GF4)) : Prop :=
  ∀ u ∈ C, u ∈ gf4Dual n C

def IsSelfDualGF4 (n : ℕ) (C : Finset (Fin n → GF4)) : Prop :=
  C = gf4Dual n C

def MinNonzeroWtIs (n d : ℕ) (C : Finset (Fin n → GF4)) : Prop :=
  (∃ u ∈ C, u ≠ (fun _ => gf4Zero) ∧ gf4Wt n u = d) ∧
    (∀ u ∈ C, u ≠ (fun _ => gf4Zero) → d ≤ gf4Wt n u)

def AdditiveQuantumCodeExists (n k d : ℕ) : Prop :=
  ∃ C : Finset (Fin n → GF4),
    IsAdditiveGF4Code n C ∧
    IsSelfOrthogonalGF4 n C ∧
    C.card = 2 ^ (n - k) ∧
    (∀ u ∈ gf4Dual n C, u ∉ C → ¬ (gf4Wt n u ≤ d - 1)) ∧
    (k = 0 → IsSelfDualGF4 n C ∧ MinNonzeroWtIs n d C)

def claim_1 : Prop :=
  ¬ AdditiveQuantumCodeExists 7 0 4 ∧
  ¬ AdditiveQuantumCodeExists 15 4 5 ∧
  ¬ AdditiveQuantumCodeExists 15 7 4 ∧
  ¬ AdditiveQuantumCodeExists 16 8 4 ∧
  ¬ AdditiveQuantumCodeExists 19 3 3 ∧
  ¬ AdditiveQuantumCodeExists 22 14 4 ∧
  ¬ AdditiveQuantumCodeExists 25 0 10

end Audit.A3807s105
