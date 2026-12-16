import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s2

def mulMat {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    Matrix (Fin m) (Fin p) ℂ :=
  fun i j => ∑ k, A i k * B k j

def evalWord3 (n : ℕ) : List ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ →
    Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ
  | [], _, _, _ => 1
  | k :: ks, B1, B2, B3 =>
    match k with
    | 0 => evalWord3 n ks B1 B2 B3 * B1
    | 1 => evalWord3 n ks B1 B2 B3 * B2
    | _ => evalWord3 n ks B1 B2 B3 * B3

def evalWord2 (n : ℕ) : List ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ →
    Matrix (Fin n) (Fin n) ℂ
  | [], _, _ => 1
  | k :: ks, B1, B2 =>
    match k with
    | 0 => evalWord2 n ks B1 B2 * B1
    | _ => evalWord2 n ks B1 B2 * B2

structure FramedRep (n r1 r2 r3 : ℕ) where
  B : Fin 3 → Matrix (Fin n) (Fin n) ℂ
  I12 : Matrix (Fin n) (Fin r3) ℂ
  J12 : Matrix (Fin r3) (Fin n) ℂ
  I13 : Matrix (Fin n) (Fin r2) ℂ
  J13 : Matrix (Fin r2) (Fin n) ℂ
  I23 : Matrix (Fin n) (Fin r1) ℂ
  J23 : Matrix (Fin r1) (Fin n) ℂ

def mu12 {n r1 r2 r3 : ℕ} (x : FramedRep n r1 r2 r3) : Matrix (Fin n) (Fin n) ℂ :=
  x.B 0 * x.B 1 - x.B 1 * x.B 0 + mulMat x.I12 x.J12

def mu13 {n r1 r2 r3 : ℕ} (x : FramedRep n r1 r2 r3) : Matrix (Fin n) (Fin n) ℂ :=
  x.B 0 * x.B 2 - x.B 2 * x.B 0 + mulMat x.I13 x.J13

def mu23 {n r1 r2 r3 : ℕ} (x : FramedRep n r1 r2 r3) : Matrix (Fin n) (Fin n) ℂ :=
  x.B 1 * x.B 2 - x.B 2 * x.B 1 + mulMat x.I23 x.J23

def critical {n r1 r2 r3 : ℕ} (x : FramedRep n r1 r2 r3) : Prop :=
  mu12 x = 0 ∧
  mu13 x = 0 ∧
  mu23 x = 0 ∧
  mulMat x.J12 (x.B 2) = 0 ∧
  mulMat x.J13 (x.B 1) = 0 ∧
  mulMat x.J23 (x.B 0) = 0 ∧
  mulMat (x.B 2) x.I12 = 0 ∧
  mulMat (x.B 1) x.I13 = 0 ∧
  mulMat (x.B 0) x.I23 = 0

def stableN {n r1 r2 r3 : ℕ} (x : FramedRep n r1 r2 r3) : Prop :=
  Submodule.span ℂ
      {v : Fin n → ℂ |
        (∃ w : List ℕ, ∃ e : Fin r3,
          v = (evalWord3 n w (x.B 0) (x.B 1) (x.B 2)).mulVec (fun i => x.I12 i e)) ∨
        (∃ w : List ℕ, ∃ e : Fin r2,
          v = (evalWord3 n w (x.B 0) (x.B 1) (x.B 2)).mulVec (fun i => x.I13 i e)) ∨
        (∃ w : List ℕ, ∃ e : Fin r1,
          v = (evalWord3 n w (x.B 0) (x.B 1) (x.B 2)).mulVec (fun i => x.I23 i e))} =
    ⊤

def stableD {n r1 r2 r3 : ℕ} (x : FramedRep n r1 r2 r3) : Prop :=
  Submodule.span ℂ
      {v : Fin n → ℂ |
        (∃ w : List ℕ, ∃ e : Fin r3,
          v = (evalWord2 n w (x.B 0) (x.B 1)).mulVec (fun i => x.I12 i e)) ∨
        (∃ w : List ℕ, ∃ e : Fin r2,
          v = (evalWord2 n w (x.B 0) (x.B 2)).mulVec (fun i => x.I13 i e)) ∨
        (∃ w : List ℕ, ∃ e : Fin r1,
          v = (evalWord2 n w (x.B 1) (x.B 2)).mulVec (fun i => x.I23 i e))} =
    ⊤

def claim_1 : Prop :=
  ∀ (n r1 r2 r3 : ℕ) (x : FramedRep n r1 r2 r3),
    critical x → (stableN x ↔ stableD x)

end Audit.A3065s2
