import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6035

open Matrix Polynomial

private noncomputable def quadCharVal (K : Type) [Field K] [Fintype K] (x : K) : ℤ :=
  open Classical in
  if x = 0 then 0 else if IsSquare x then 1 else -1

private noncomputable def kthPowerSubgroup (K : Type) [Field K] [Fintype K] (k : ℕ) : Finset K :=
  open Classical in
  (Finset.univ.filter (fun x : K => x ≠ 0)).image (fun x => x ^ k)

private noncomputable def matrixAk (K : Type) [Field K] [Fintype K] (k : ℕ) (t : ℤ)
    (e : Fin ((Fintype.card K - 1) / k) ≃ kthPowerSubgroup K k) :
    Matrix (Fin ((Fintype.card K - 1) / k)) (Fin ((Fintype.card K - 1) / k)) ℤ :=
  Matrix.of (fun i j =>
    t + quadCharVal K ((e i).1 + (e j).1) + quadCharVal K ((e i).1 - (e j).1))

private noncomputable def curveCountPlus (K : Type) [Field K] [Fintype K] (k : ℕ) : ℤ :=
  let pts : ℕ := Nat.card { p : K × K // p.2 ^ 2 = p.1 ^ k + 1 }
  (Fintype.card K : ℤ) + 1 - (1 + (pts : ℤ))

private noncomputable def curveCountMinus (K : Type) [Field K] [Fintype K] (k : ℕ) : ℤ :=
  let pts : ℕ := Nat.card { p : K × K // p.2 ^ 2 = p.1 ^ k - 1 }
  (Fintype.card K : ℤ) + 1 - (1 + (pts : ℤ))

private def circulantMat {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (b : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun i j => b ⟨(i.val + n - j.val) % n, Nat.mod_lt _ hn⟩)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ) (t : ℤ),
    Odd (Fintype.card K) →
    0 < k →
    k ∣ (Fintype.card K - 1) →
    Fintype.card K % (2 * k) = 1 →
    ∀ e : Fin ((Fintype.card K - 1) / k) ≃ kthPowerSubgroup K k,
      (matrixAk K k t e).det = 0

def claim_2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (t : ℤ),
    Odd (Fintype.card K) →
    Fintype.card K % 4 = 3 →
    ∀ e : Fin ((Fintype.card K - 1) / 2) ≃ kthPowerSubgroup K 2,
      ((matrixAk K 2 t e).det : ℚ) =
        (((Fintype.card K - 1 : ℕ) : ℚ) / 2 * (t : ℚ) - 1) *
          (Fintype.card K : ℚ) ^ ((Fintype.card K - 3) / 4)

def claim_3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ),
    Odd (Fintype.card K) →
    0 < k →
    k ∣ (Fintype.card K - 1) →
    Fintype.card K % 4 = 1 →
    Fintype.card K % (2 * k) ≠ 1 →
    ∀ e : Fin ((Fintype.card K - 1) / k) ≃ kthPowerSubgroup K k,
      ∃ u : ℤ, ∀ t : ℤ,
        ((matrixAk K k t e).det : ℚ) =
          (((Fintype.card K - 1 : ℕ) : ℚ) / (k : ℚ) * (t : ℚ) -
            (curveCountPlus K k + curveCountMinus K k + 2 : ℚ) / (k : ℚ)) *
            (u : ℚ) ^ 2

def claim_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ℤ),
    p % 4 = 3 →
    let M : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
      Matrix.of (fun i j =>
        let a : ℤ := (i.val + 1 : ℤ) ^ 2
        let b : ℤ := (j.val + 1 : ℤ) ^ 2
        t + legendreSym p (a + b) + legendreSym p (a - b))
    (M.det : ℚ) =
      (((p - 1 : ℕ) : ℚ) / 2 * (t : ℚ) - 1) * (p : ℚ) ^ ((p - 3) / 4)

def claim_5 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (v : Fin n → Fin n → ℂ),
    0 < n →
    (∀ i : Fin n, M.mulVec (v i) = lam i • v i) →
    LinearIndependent ℂ v →
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))

def claim_6 : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (hn : 0 < n) (b : Fin n → R),
    Odd n →
    (∀ i : Fin n, ∀ hi : i.val ≠ 0, b i = b ⟨n - i.val, Nat.sub_lt hn (Nat.pos_of_ne_zero hi)⟩) →
    ∃ u : R, (circulantMat hn b).det = (∑ i : Fin n, b i) * u ^ 2

end Audit.A6035
