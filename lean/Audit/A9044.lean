import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9044

noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def corrPos {q : ℕ} (a b : ℕ → ZMod q) (L τ : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (L - τ), (xi q) ^ (a i - b (i + τ)).val

noncomputable def corr {q : ℕ} (a b : ℕ → ZMod q) (L : ℕ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ then corrPos a b L τ.toNat
  else ∑ i ∈ Finset.range (L - (-τ).toNat), (xi q) ^ (a (i + (-τ).toNat) - b i).val

noncomputable def corrSet {q N : ℕ} (A B : Fin N → ℕ → ZMod q) (L : ℕ) (τ : ℤ) : ℂ :=
  ∑ n, corr (A n) (B n) L τ

def IsZCCS {q M N : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (L Z : ℕ) : Prop :=
  (∀ i, corrSet (fam i) (fam i) L 0 = ((N * L : ℕ) : ℂ)) ∧
  (∀ i (τ : ℤ), τ ≠ 0 → τ.natAbs < Z → corrSet (fam i) (fam i) L τ = 0) ∧
  (∀ i j, i ≠ j → ∀ τ : ℤ, τ.natAbs < Z → corrSet (fam i) (fam j) L τ = 0)

def IsMOCSS {q M N : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (L : ℕ) : Prop :=
  IsZCCS fam L L

def IsCCC {q M : ℕ} (fam : Fin M → Fin M → ℕ → ZMod q) (L : ℕ) : Prop :=
  IsMOCSS fam L

def digit (q k i : ℕ) : ℕ := (i / q ^ k) % q

def digitZ (q k i : ℕ) : ZMod q := (digit q k i : ZMod q)

def digitVec (q i : ℕ) : ℕ → ZMod q := fun k => digitZ q k i

def uniSum {q : ℕ} (c : ℕ → ℕ → ZMod q) (x : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  ∑ l ∈ Finset.range (q - 1), ∑ k ∈ Finset.range m, c l k * (x k) ^ (l + 1)

def zccsVal {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v : ℕ) (x : ℕ → ZMod q) : ZMod q :=
  α * (∑ k ∈ Finset.range (m - v - 1), x (π k) * x (π (k + 1))) + uniSum c x m + c0

def zccsSeq {q : ℕ} (α β : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v p n i : ℕ) : ZMod q :=
  zccsVal α π c c0 m v (digitVec q i)
    + (n : ZMod q) * digitZ q (π 0) i
    + β * ((digit q 0 p : ZMod q) * digitZ q (π (m - v - 1)) i
      + ∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (m - v + k) i)

def IsPartition (π : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k, π k < n) ∧ (∀ k, π (π k) = π k)

def concatSeq {q : ℕ} (a b : ℕ → ZMod q) (L1 : ℕ) : ℕ → ZMod q :=
  fun i => if i < L1 then a i else b (i - L1)

def mosccSeq {q : ℕ} (A B : ℕ → ℕ → ℕ → ZMod q) (M L1 m idx : ℕ) : ℕ → ZMod q :=
  if idx < M then concatSeq (A m idx) (B m idx) L1
  else concatSeq (A m (idx - M)) (fun i => -B m (idx - M) i) L1

def claim_1 : Prop :=
  ∀ (q M N L : ℕ), 0 < q → 0 < N → 0 < L →
    ∀ (fam : Fin M → Fin N → ℕ → ZMod q), IsMOCSS fam L → M ≤ N

def claim_2 : Prop :=
  ∀ (q M N L Z : ℕ), 0 < q → 0 < N → 0 < L → 1 ≤ Z →
    ∀ (fam : Fin M → Fin N → ℕ → ZMod q), IsZCCS fam L Z → M ≤ N * (L / Z)

def claim_3 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v ≤ m →
    ∀ (π : ℕ → ℕ), IsPartition π (m - v) →
    ∀ (α β : ZMod q), IsUnit α → IsUnit β →
    ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q),
      IsZCCS (fun p : Fin (q ^ (v + 1)) => fun n : Fin q =>
        fun i : ℕ => zccsSeq α β π c c0 m v p.val n.val i) (q ^ m) (q ^ (m - v))

def claim_4 : Prop :=
  ∀ (q M L1 L2 : ℕ), 0 < q → 0 < L1 → 0 < L2 →
    ∀ (A B : ℕ → ℕ → ℕ → ZMod q),
      IsCCC (fun a b : Fin M => A a.val b.val) L1 →
      IsCCC (fun a b : Fin M => B a.val b.val) L2 →
      IsMOCSS (fun m : Fin M => fun idx : Fin (2 * M) =>
        mosccSeq A B M L1 m.val idx.val) (L1 + L2)

end Audit.A9044
