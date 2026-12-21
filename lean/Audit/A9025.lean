import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9025

noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

def IsZCCS {q M N : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (L Z : ℕ) : Prop :=
  (∀ i, (∑ n, ∑ k ∈ Finset.range L, (xi q) ^ (fam i n k - fam i n k).val) = ((N * L : ℕ) : ℂ)) ∧
  (∀ i (τ : ℤ), τ ≠ 0 → τ.natAbs < Z →
    (∑ n, if 0 ≤ τ then
      ∑ k ∈ Finset.range (L - τ.toNat), (xi q) ^ (fam i n k - fam i n (k + τ.toNat)).val
    else
      ∑ k ∈ Finset.range (L - (-τ).toNat), (xi q) ^ (fam i n (k + (-τ).toNat) - fam i n k).val) = 0) ∧
  (∀ i j, i ≠ j → ∀ τ : ℤ, τ.natAbs < Z →
    (∑ n, if 0 ≤ τ then
      ∑ k ∈ Finset.range (L - τ.toNat), (xi q) ^ (fam i n k - fam j n (k + τ.toNat)).val
    else
      ∑ k ∈ Finset.range (L - (-τ).toNat), (xi q) ^ (fam i n (k + (-τ).toNat) - fam j n k).val) = 0)

def digit (q k i : ℕ) : ℕ := (i / q ^ k) % q

def digitZ (q k i : ℕ) : ZMod q := (digit q k i : ZMod q)

def digitVec (q i : ℕ) : ℕ → ZMod q := fun k => digitZ q k i

def crossSum {q : ℕ} (π : ℕ → ℕ) (x : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  ∑ k ∈ Finset.range (m - 1), x (π k) * x (π (k + 1))

def uniSum {q : ℕ} (c : ℕ → ℕ → ZMod q) (x : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  ∑ l ∈ Finset.range (q - 1), ∑ k ∈ Finset.range m, c l k * (x k) ^ (l + 1)

def zccsVal {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v : ℕ) (x : ℕ → ZMod q) : ZMod q :=
  α * (∑ k ∈ Finset.range (m - v - 1), x (π k) * x (π (k + 1))) + uniSum c x m + c0

def zccsSeq {q : ℕ} (α β : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v p n i : ℕ) : ZMod q :=
  zccsVal α π c c0 m v (digitVec q i) + (n : ZMod q) * digitZ q (π 0) i +
    β * ((digit q 0 p : ZMod q) * digitZ q (π (m - v - 1)) i +
      ∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (m - v + k) i)

def claim_1 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v ≤ m → ∀ (π : ℕ → ℕ),
    ∀ (α β : ZMod q), IsUnit α → IsUnit β → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q) (r t : ℕ),
      r < q ^ (v + 1) → t < q ^ (v + 1) → r ≠ t →
      (∀ b, b < q ^ v → ∃ d : ZMod q, ∀ (n : ℕ), n < q → ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v r n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v r n i + d) ∧
      (∀ b, b < q ^ v → ∃ d : ZMod q, ∀ (n : ℕ), n < q → ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v t n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v t n i + d)

def claim_2 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v ≤ m → ∀ (π : ℕ → ℕ),
    ∀ (α β : ZMod q), IsUnit α → IsUnit β → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q),
      IsZCCS (fun p : Fin (q ^ (v + 1)) => fun n : Fin q =>
        fun i : ℕ => zccsSeq α β π c c0 m v p.val n.val i) (q ^ m) (q ^ (m - v))

end Audit.A9025
