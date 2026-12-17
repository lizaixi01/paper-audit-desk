import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6032

open Polynomial

private noncomputable def monicDeg (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  open Classical in
  (Finset.univ : Finset (Fin n → K)).image
    (fun c => X ^ n + ∑ i : Fin n, C (c i) * X ^ i.val)

private noncomputable def monicTupleDeg (K : Type) [Field K] [Fintype K] {d : ℕ}
    (n : Fin d → ℕ) : Finset (Fin d → K[X]) :=
  open Classical in
  Fintype.piFinset (fun i : Fin d => monicDeg K (n i))

private def minOfTuple {d : ℕ} (hd : 0 < d) (f : Fin d → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ f

private noncomputable def minMult {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (p : Fin d → K[X]) (s : K[X]) : ℕ :=
  open Classical in
  minOfTuple hd (fun i => (UniqueFactorizationMonoid.normalizedFactors (p i)).count s)

private def pairsWithSum (a b n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun ij => a * ij.1 + b * ij.2 = n)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n : ℕ), 0 < n →
    let q : ℕ := Fintype.card K
    let irredCount : ℕ :=
      open Classical in ((monicDeg K n).filter (fun p => Irreducible p)).card
    (irredCount : ℚ) =
      (1 / (n : ℚ)) * ∑ k ∈ n.divisors, (ArithmeticFunction.moebius (n / k) : ℚ) * (q : ℚ) ^ k

def claim_2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d r : ℕ) (hd : 0 < d) (n : Fin d → ℕ),
    0 < r →
    let q : ℕ := Fintype.card K
    let N : ℕ := ∑ i : Fin d, n i
    let mmin : ℕ := minOfTuple hd n
    let cnt : ℕ :=
      open Classical in
      ((monicTupleDeg K n).filter (fun p =>
        ∀ s : K[X], s.Monic → Irreducible s → minMult hd p s < r)).card
    cnt = if mmin ≥ r then q ^ N - q ^ (N + 1 - r * d) else q ^ N

def claim_3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (r n : ℕ),
    0 < r →
    let q : ℕ := Fintype.card K
    let cnt : ℕ :=
      open Classical in
      ((monicDeg K n).filter (fun p =>
        ∀ s : K[X], s.Monic → Irreducible s →
          (UniqueFactorizationMonoid.normalizedFactors p).count s < r)).card
    cnt = if n ≥ r then q ^ n - q ^ (n + 1 - r) else q ^ n

def claim_4 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d r m : ℕ) (hd : 0 < d) (n : Fin d → ℕ),
    0 < r → r < m →
    let q : ℚ := (Fintype.card K : ℚ)
    let N : ℕ := ∑ i : Fin d, n i
    let mmin : ℕ := minOfTuple hd n
    let cnt : ℕ :=
      open Classical in
      ((monicTupleDeg K n).filter (fun p =>
        ∀ s : K[X], s.Monic → Irreducible s → minMult hd p s % m < r)).card
    (cnt : ℚ) =
      if mmin < r then
        q ^ N * ∑ k ∈ Finset.range (mmin / m + 1), q ^ ((k : ℤ) * (1 - (m : ℤ) * (d : ℤ)))
      else
        q ^ N * ∑ k ∈ Finset.range (mmin / m + 1), q ^ ((k : ℤ) * (1 - (m : ℤ) * (d : ℤ))) -
        q ^ ((N : ℤ) - (r : ℤ) * (d : ℤ) + 1) *
          ∑ k ∈ Finset.range ((mmin - r) / m + 1), q ^ ((k : ℤ) * (1 - (m : ℤ) * (d : ℤ)))

def claim_5 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (a b n : ℕ),
    0 < a → 0 < b → Nat.Coprime a b →
    let q : ℤ := (Fintype.card K : ℤ)
    let cnt : ℕ :=
      open Classical in
      ((monicDeg K n).filter (fun p =>
        ∀ s : K[X], s.Monic → Irreducible s →
          ∃ i j : ℕ, (UniqueFactorizationMonoid.normalizedFactors p).count s = a * i + b * j)).card
    (cnt : ℤ) =
      (∑ ij ∈ pairsWithSum a b n, q ^ (ij.1 + ij.2)) -
      (if a * b ≤ n then ∑ ij ∈ pairsWithSum a b (n - a * b), q ^ (ij.1 + ij.2 + 1) else 0)

def claim_6 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n : ℕ),
    1 < n →
    let q : ℤ := (Fintype.card K : ℤ)
    let cnt : ℕ :=
      open Classical in
      ((monicDeg K n).filter (fun p =>
        ∀ s : K[X], s.Monic → Irreducible s →
          (UniqueFactorizationMonoid.normalizedFactors p).count s ≠ 1)).card
    (cnt : ℤ) = q ^ (n / 2) + q ^ (n / 2 - 1) - q ^ ((n - 1) / 3)

end Audit.A6032
