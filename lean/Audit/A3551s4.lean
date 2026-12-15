import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s4

def myCoord (q r p : ℕ) (L : Type) [Field L] [Algebra (ZMod p) L]
    (M : Matrix (Fin q) (Fin r) (ZMod p)) (y : Fin r → L) (i : Fin q) : L :=
  ∑ k : Fin r, algebraMap (ZMod p) L (M i k) * y k

def isGeneric (q r p : ℕ) (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : ℕ) (rows : Fin k → Fin q) (cols : Fin k → Fin r),
    Function.Injective rows → Function.Injective cols →
    (M.submatrix rows cols).det ≠ 0

def inT (p n z r : ℕ) (L : Type) [Field L] [Algebra (ZMod p) L]
    (f : Fin z → Fin n → L) (j : Fin z) (e : Finset (Fin n)) : Prop :=
  Module.finrank (ZMod p)
    (Submodule.span (ZMod p) ((f j) '' (e : Set (Fin n)))) = r

def isRImage (r : ℕ) {q n : ℕ} (φ : Fin q → Fin n) (e : Finset (Fin n)) : Prop :=
  ∃ I : Finset (Fin q), I.card = r ∧ e = I.image φ

def claim_1 : Prop :=
  ∀ (q r n z p a : ℕ) (L : Type) [Field L] [Algebra (ZMod p) L],
    Nat.Prime p →
    2 ^ (8 * q) < p →
    p < 2 ^ (9 * q) →
    1 ≤ r →
    r < q →
    p ^ (a - 2) < n →
    n ≤ p ^ (a - 1) →
    Module.finrank (ZMod p) L = a →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), isGeneric q r p M →
    ∀ (φ : Fin q → Fin n), Function.Injective φ →
    ∀ (G : Set (Finset (Fin n))),
    (∀ e : Finset (Fin n), isRImage r φ e → e ∈ G) →
    ∀ (f : Fin z → Fin n → L), (∀ j : Fin z, Function.Injective (f j)) →
    ∀ (j : Fin z) (e : Finset (Fin n)) (y : Fin r → L),
      isRImage r φ e →
      e ∈ G →
      inT p n z r L f j e →
      (∀ i : Fin q, φ i ∈ e → f j (φ i) = myCoord q r p L M y i) →
      (∀ e' : Finset (Fin n), isRImage r φ e' → e' ∈ G → inT p n z r L f j e') ∧
      Function.Injective (myCoord q r p L M y)

end Audit.A3551s4
