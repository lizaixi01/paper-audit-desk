import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6751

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

/-- π 表示 {0,...,n-1} 的一个划分：π k 是 k 所在块的标号，标号落在集合内且为自身的代表。
    n = 0 时不存在这样的映射，与原文公式在 m-v = 0 时引用不存在的 π(0) 一致。 -/
def IsPartition (π : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k, π k < n) ∧ (∀ k, π (π k) = π k)

/-- Concatenation a|b: first part a of length L1 followed by b. -/
def concatSeq {q : ℕ} (a b : ℕ → ZMod q) (L1 : ℕ) : ℕ → ZMod q :=
  fun i => if i < L1 then a i else b (i - L1)

/-- Interleaved sequence I(a,b) = (a_0,b_0,a_1,b_1,…). -/
def interleaveSeq {q : ℕ} (a b : ℕ → ZMod q) : ℕ → ZMod q :=
  fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)

/-- φ(d,a,b) = (a⊕d_0)|(b⊕d_1)|(a⊕d_2)|(b⊕d_3)|… with block length Lb = length of a, b
    (Lemma le-mocss: d = p_t/q_t has length L1, a, b are rows of C of length L2 = Lb). -/
def phiSeq {q : ℕ} (d a b : ℕ → ZMod q) (Lb : ℕ) : ℕ → ZMod q :=
  fun i => (if (i / Lb) % 2 = 0 then a (i % Lb) else b (i % Lb)) + d (i / Lb)

/-- Row (t,j) of S^{k,t} in Lemma le-mocss, ℕ-coded: idx = t*M + j. -/
def mocssSeq {q : ℕ} (P Q : ℕ → ℕ → ZMod q) (C : ℕ → ℕ → ℕ → ZMod q) (M L1 L2 k idx : ℕ) : ℕ → ZMod q :=
  let t := idx / M
  let j := idx % M
  if k < M / 2 then phiSeq (P t) (C (2 * k) j) (C (2 * k + 1) j) L2
  else phiSeq (Q t) (C (2 * k - M) j) (C (2 * k - M + 1) j) L2

/-- Row k of A^m in Theorem th-escss: I(s_{2k}^m, s_{2k+1}^m). -/
def escssSeq {q : ℕ} (S : ℕ → ℕ → ℕ → ZMod q) (m k : ℕ) : ℕ → ZMod q :=
  interleaveSeq (S m (2 * k)) (S m (2 * k + 1))

/-- Row idx of C^m in Theorem th-moscc: rows a_n|b_n then a_n|-b_n (idx < M first). -/
def mosccSeq {q : ℕ} (A B : ℕ → ℕ → ℕ → ZMod q) (M L1 m idx : ℕ) : ℕ → ZMod q :=
  if idx < M then concatSeq (A m idx) (B m idx) L1
  else concatSeq (A m (idx - M)) (fun i => -B m (idx - M) i) L1

/-- The five sequences listed in the Example after Theorem th-css (q=5, m=2), verbatim. -/
def listedRows : List (List ℕ) :=
  [[0,4,3,3,0,1,1,1,2,0,3,4,0,2,1,4,1,3,1,1,2,0,3,2,3],
   [0,4,3,3,0,2,2,2,3,1,0,1,2,4,3,2,4,1,4,4,1,4,2,1,2],
   [0,4,3,3,0,3,3,3,4,2,2,3,4,1,0,0,2,4,2,2,0,3,1,0,1],
   [0,4,3,3,0,4,4,4,0,3,4,0,1,3,2,3,0,2,0,0,4,2,0,4,0],
   [0,4,3,3,0,0,0,0,1,4,1,2,3,0,4,1,3,0,3,3,3,1,4,3,4]]

def listedSeq (n i : ℕ) : ZMod 5 := ((listedRows.getD n []).getD i 0 : ZMod 5)

/-- §2 Lemma (Suehiro-1988): (M,N,L)-MOCSS 满足 M ≤ N。 -/
def claim_1 : Prop :=
  ∀ (q M N L : ℕ), 0 < q → 0 < N → 0 < L → ∀ (fam : Fin M → Fin N → ℕ → ZMod q),
    IsMOCSS fam L → M ≤ N

/-- §2 Lemma (Feng-2013): (M,N,L,Z)-ZCCS 满足 M ≤ N⌊L/Z⌋（Z ≥ 1）。 -/
def claim_2 : Prop :=
  ∀ (q M N L Z : ℕ), 0 < q → 0 < N → 0 < L → 1 ≤ Z → ∀ (fam : Fin M → Fin N → ℕ → ZMod q),
    IsZCCS fam L Z → M ≤ N * (L / Z)

/-- Theorem th-moscc：两个 (M,L1)、(M,L2)-CCC 拼接成 (M,2M,L1+L2)-MOCSS。 -/
def claim_3 : Prop :=
  ∀ (q M L1 L2 : ℕ), 0 < q → 0 < L1 → 0 < L2 → ∀ (A B : ℕ → ℕ → ℕ → ZMod q),
    IsCCC (fun a b : Fin M => A a.val b.val) L1 →
    IsCCC (fun a b : Fin M => B a.val b.val) L2 →
    IsMOCSS (fun m : Fin M => fun idx : Fin (2 * M) =>
      mosccSeq A B M L1 m.val idx.val) (L1 + L2)

/-- Eqs. (21)-(23)：th-zccs 证明中每块等于首块加常数，常数与 n 无关。 -/
def claim_4 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v ≤ m → ∀ (π : ℕ → ℕ), IsPartition π (m - v) →
    ∀ (α β : ZMod q), IsUnit α → IsUnit β → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q) (r t : ℕ),
      r < q ^ (v + 1) → t < q ^ (v + 1) → r ≠ t →
      (∀ b, b < q ^ v → ∃ d : ZMod q, ∀ (n : ℕ), n < q → ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v r n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v r n i + d) ∧
      (∀ b, b < q ^ v → ∃ d : ZMod q, ∀ (n : ℕ), n < q → ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v t n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v t n i + d)

/-- Example after Theorem th-css：印刷列出的五条序列构成 (5,25)-CSS。 -/
def claim_5 : Prop := IsCSS (fun n : Fin 5 => listedSeq n.val) 25

/-- Theorem th-zccs：π 为划分时 S 是 (q^{v+1},q,q^m,q^{m-v})-ZCCS。 -/
def claim_6 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v ≤ m → ∀ (π : ℕ → ℕ), IsPartition π (m - v) →
    ∀ (α β : ZMod q), IsUnit α → IsUnit β → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q),
      IsZCCS (fun p : Fin (q ^ (v + 1)) => fun n : Fin q =>
        fun i : ℕ => zccsSeq α β π c c0 m v p.val n.val i) (q ^ m) (q ^ (m - v))

end Audit.A6751
