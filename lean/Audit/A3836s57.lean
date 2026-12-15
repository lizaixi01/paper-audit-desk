import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s57

open Finset

def pointDot {F : Type} [Field F] {k : ℕ} (c x : Fin k → F) : F :=
  ∑ j, c j * x j

def codeword {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (x : Fin k → F) : Fin n → F :=
  fun i => pointDot (c i) x

def codewordWt {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (x : Fin k → F) : ℕ :=
  (Finset.univ.filter (fun i => codeword c x i ≠ 0)).card

def codeDist {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (d : ℕ) : Prop :=
  (∀ x : Fin k → F, x ≠ 0 → d ≤ codewordWt c x) ∧
    ∃ x : Fin k → F, x ≠ 0 ∧ codewordWt c x = d

def locLE {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ (R : Finset (Fin n)) (lam : Fin n → F),
    R.card ≤ r ∧ c i = ∑ j ∈ R, lam j • c j

def infoLoc {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    I.card = k ∧
    LinearIndependent F (fun j : {j // j ∈ I} => c j.val) ∧
    ∀ i ∈ I, locLE c i r

def edge {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (r : ℕ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S.card ≤ r + 1 ∧
    ∃ lam : Fin n → F,
      (∀ i ∈ S, lam i ≠ 0) ∧ ∑ i ∈ S, lam i • c i = 0

def structGood {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  (∀ S : Finset (Fin n), edge c r S → S.card = r + 1) ∧
    ∀ S T : Finset (Fin n), edge c r S → edge c r T → (S ∩ T).Nonempty → S = T

def claim_1 : Prop :=
  ∃ (r d k n : ℕ) (F : Type) (_ : Fintype F) (_ : Field F) (_ : DecidableEq F),
    2 ≤ d ∧
    r ∣ k ∧ r < k ∧ d + 3 ≤ r ∧
    n = k + k / r + d - 2 ∧
    ∃ c : Fin n → (Fin k → F),
      LinearIndependent F c ∧
      codeDist c d ∧
      infoLoc c r ∧
      ¬ structGood c r

end Audit.A3836s57
