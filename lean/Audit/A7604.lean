import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7604

/-- q-th root of unity ξ = exp(2πi/q) (paper §2 symbols). -/
noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

/-- Aperiodic cross-correlation for τ ≥ 0 (paper Definition, Eq. for 0 ≤ τ ≤ L-1). -/
noncomputable def corrPos {q : ℕ} (a b : ℕ → ZMod q) (L τ : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (L - τ), (xi q) ^ (a i - b (i + τ)).val

/-- Aperiodic cross-correlation R_{a,b}(τ) for all integers τ (paper §2 Definition;
    τ < 0 branch: ∑_{i=0}^{L-1+τ} ξ^{a_{i-τ}-b_i}). Sequences are ℕ-indexed;
    only indices < L matter. -/
noncomputable def corr {q : ℕ} (a b : ℕ → ZMod q) (L : ℕ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ then corrPos a b L τ.toNat
  else ∑ i ∈ Finset.range (L - (-τ).toNat), (xi q) ^ (a (i + (-τ).toNat) - b i).val

/-- ACCF between two (N,L)-SSs: R_{A,B}(τ) = ∑_{n=1}^N R_{a_n,b_n}(τ). -/
noncomputable def corrSet {q N : ℕ} (A B : Fin N → ℕ → ZMod q) (L : ℕ) (τ : ℤ) : ℂ :=
  ∑ n, corr (A n) (B n) L τ

/-- (N,L)-CSS: R_A(τ) = 0 for all τ ≠ 0 (outside range the sum is empty, hence 0). -/
def IsCSS {q N : ℕ} (A : Fin N → ℕ → ZMod q) (L : ℕ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → corrSet A A L τ = 0

/-- (N,L)-ESCSS: R_A(τ) = 0 for all even τ ≠ 0 (paper: even 1 < |τ|). -/
def IsESCSS {q N : ℕ} (A : Fin N → ℕ → ZMod q) (L : ℕ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → Even τ → corrSet A A L τ = 0

/-- (M,N,L,Z)-ZCCS (paper §2 Definition). -/
def IsZCCS {q M N : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (L Z : ℕ) : Prop :=
  (∀ i, corrSet (fam i) (fam i) L 0 = ((N * L : ℕ) : ℂ)) ∧
  (∀ i (τ : ℤ), τ ≠ 0 → τ.natAbs < Z → corrSet (fam i) (fam i) L τ = 0) ∧
  (∀ i j, i ≠ j → ∀ τ : ℤ, τ.natAbs < Z → corrSet (fam i) (fam j) L τ = 0)

/-- (M,N,L)-MOCSS: ZCCS with Z = L. -/
def IsMOCSS {q M N : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (L : ℕ) : Prop :=
  IsZCCS fam L L

/-- (M,L)-CCC: MOCSS with M = N (flock size equals set size). -/
def IsCCC {q M : ℕ} (fam : Fin M → Fin M → ℕ → ZMod q) (L : ℕ) : Prop :=
  IsMOCSS fam L

/-- q-ary digit: digit q k i = (i / q^k) % q (least significant digit k = 0). -/
def digit (q k i : ℕ) : ℕ := (i / q ^ k) % q

/-- Digit as element of ZMod q: the variable x_{k+1} evaluated at index i. -/
def digitZ (q k i : ℕ) : ZMod q := (digit q k i : ZMod q)

/-- The digit vector of i: x_k = digitZ q (k-1) i, here ℕ-indexed x k = digitZ q k i. -/
def digitVec (q i : ℕ) : ℕ → ZMod q := fun k => digitZ q k i

/-- Cross term ∑_{k=1}^{m-1} x_{π(k)} x_{π(k+1)} (0-based: k = 0..m-2). -/
def crossSum {q : ℕ} (π : ℕ → ℕ) (x : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  ∑ k ∈ Finset.range (m - 1), x (π k) * x (π (k + 1))

/-- Univariate part ∑_{l=1}^{q-1} ∑_{k=1}^{m} c_{l,k} x_k^l (0-based l,k). -/
def uniSum {q : ℕ} (c : ℕ → ℕ → ZMod q) (x : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  ∑ l ∈ Finset.range (q - 1), ∑ k ∈ Finset.range m, c l k * (x k) ^ (l + 1)

/-- EBF value in Theorem th-css: α∑x_{π(k)}x_{π(k+1)} + ∑_{l,k}c_{l,k}x_k^l + c_0. -/
def ebfVal {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m : ℕ) (x : ℕ → ZMod q) : ZMod q :=
  α * crossSum π x m + uniSum c x m + c0

/-- Sequence f_n of Theorem th-css: f_n(x) = f(x) + n·x_{π(1)} associated to index i. -/
def cssSeq {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m n i : ℕ) : ZMod q :=
  ebfVal α π c c0 m (digitVec q i) + (n : ZMod q) * digitZ q (π 0) i

/-- EBF value in Theorem th-zccs: cross sum only over the first m-v variables. -/
def zccsVal {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v : ℕ) (x : ℕ → ZMod q) : ZMod q :=
  α * (∑ k ∈ Finset.range (m - v - 1), x (π k) * x (π (k + 1))) + uniSum c x m + c0

/-- Sequence s_n^p of Theorem th-zccs (p digits LSB-first, as in Table 1 of the paper). -/
def zccsSeq {q : ℕ} (α β : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v p n i : ℕ) : ZMod q :=
  zccsVal α π c c0 m v (digitVec q i)
    + (n : ZMod q) * digitZ q (π 0) i
    + β * ((digit q 0 p : ZMod q) * digitZ q (π (m - v - 1)) i
      + ∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (m - v + k) i)

/-- π 在 {0,...,n-1} 上是置换：映入且单射（有限集上即双射）。 -/
def IsPermOn (π : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k, k < n → π k < n) ∧ (∀ k l, k < n → l < n → π k = π l → k = l)
/-- §2 Lemma (Feng-2013): ZCCS 的集大小上界。 -/
def claim_2 : Prop :=
  ∀ (q M N L Z : ℕ), 0 < q → 0 < N → 0 < L → 1 ≤ Z → Z ≤ L →
    ∀ (fam : Fin M → Fin N → ℕ → ZMod q), IsZCCS fam L Z → M ≤ N * (L / Z)

/-- Eqs. (21)-(23): blocks of s_n^p differ from the first block by a constant. -/
def claim_4 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v < m → ∀ (π : ℕ → ℕ), IsPermOn π (m - v) →
    ∀ (α β : ZMod q), IsUnit α → IsUnit β → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q) (r t : ℕ),
      r < q ^ (v + 1) → t < q ^ (v + 1) → r ≠ t →
      (∀ b, b < q ^ v → ∃ d : ZMod q, ∀ (n : ℕ), n < q → ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v r n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v r n i + d) ∧
      (∀ b, b < q ^ v → ∃ d : ZMod q, ∀ (n : ℕ), n < q → ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v t n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v t n i + d)

/-- Theorem th-zccs: the constructed family is a ZCCS. -/
def claim_6 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v < m → ∀ (π : ℕ → ℕ), IsPermOn π (m - v) →
    ∀ (α β : ZMod q), IsUnit α → IsUnit β → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q),
      IsZCCS (fun p : Fin (q ^ (v + 1)) => fun n : Fin q =>
        fun i : ℕ => zccsSeq α β π c c0 m v p.val n.val i) (q ^ m) (q ^ (m - v))

end Audit.A7604
