import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s7

def isWeighing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (W : Matrix ι ι ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
  W * W.transpose = (k : ℤ) • (1 : Matrix ι ι ℤ)

def isUnbiasedRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (A B : Matrix ι ι ℤ) : Prop :=
  isWeighing (r ^ 2) A ∧
  isWeighing (r ^ 2) B ∧
  ∀ i j, (A * B.transpose) i j = -(r : ℤ) ∨
         (A * B.transpose) i j = 0 ∨
         (A * B.transpose) i j = (r : ℤ)

def isLatinSquare (n : ℕ) (L : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ i, Function.Bijective (fun j => L i j)) ∧
  (∀ j, Function.Bijective (fun i => L i j))

def areSuitable (n : ℕ)
    (L1 L2 : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  ∀ i j, ∃! c : Fin n, L1 i c = L2 j c

def mutuallySuitable (n f : ℕ)
    (L : Fin f → Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ m, isLatinSquare n (L m)) ∧
  (∀ m m', m ≠ m' → areSuitable n (L m) (L m')) ∧
  Function.Injective L

def columnSquare (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  fun r c => W r a * W c a

def tildeW (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ)
    (L : Matrix (Fin n) (Fin n) (Fin n)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun p q => columnSquare n W (L p.1 q.1) p.2 q.2

def primedW (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun p q => W p.2 q.1 * W q.2 p.1

def claim_1 : Prop :=
  ∀ (n k f : ℕ) (W : Matrix (Fin n) (Fin n) ℤ)
    (L : Fin f → Matrix (Fin n) (Fin n) (Fin n)),
    0 < n →
    0 < k →
    isWeighing k W →
    mutuallySuitable n f L →
    ∀ m : Fin f,
      isUnbiasedRoot k (primedW n W) (tildeW n W (L m))

end Audit.A2606s7
