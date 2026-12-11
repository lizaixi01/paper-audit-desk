import Mathlib

set_option autoImplicit false

namespace Audit.A1962

def nhD1 (p n : ℕ) : ℕ := (p ^ n - 1) / 2 - 1

def nhD2 (p n : ℕ) : ℕ := p ^ n - 2

def nhFun {K : Type*} [Field K] (p n : ℕ) (u x : K) : K :=
  u * x ^ nhD1 p n + x ^ nhD2 p n

noncomputable def nhChi {K : Type*} [Field K] (x : K) : ℤ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1

noncomputable def nhU0 {K : Type*} [Field K] : Set K :=
  {u | nhChi (K := K) (u + 1) ≠ nhChi (K := K) (u - 1)}

noncomputable def nhU1 {K : Type*} [Field K] : Set K :=
  {u | nhChi (K := K) (u + 1) = nhChi (K := K) (u - 1)}

noncomputable def nhU10 {K : Type*} [Field K] : Set K :=
  {u | nhChi (K := K) (u + 1) = nhChi (K := K) (u - 1) ∧
    nhChi (K := K) (u - 1) = -nhChi (K := K) (5 * u + 3)}

noncomputable def nhU11 {K : Type*} [Field K] : Set K :=
  {u | nhChi (K := K) (u + 1) = nhChi (K := K) (u - 1) ∧
    nhChi (K := K) (u - 1) = -nhChi (K := K) (5 * u - 3)}

noncomputable def nhU12 {K : Type*} [Field K] : Set K :=
  {u | nhChi (K := K) (u + 1) = nhChi (K := K) (u - 1) ∧
    nhChi (K := K) (u - 1) = nhChi (K := K) (5 * u + 3) ∧
    nhChi (K := K) (5 * u + 3) = nhChi (K := K) (5 * u - 3)}

noncomputable def nhT1 {K : Type*} [Field K] (u : K) : ℕ :=
  Nat.card {z : K // z ≠ 0 ∧ nhChi (K := K) ((u + 1) * z) = -1 ∧
    nhChi (K := K) (z ^ 2 - 4 * (u + 1) * z) = 1 ∧
    nhChi (K := K) (z ^ 2 - 4 * z + 4 * u ^ 2) = 1}

noncomputable def nhT2 {K : Type*} [Field K] (u : K) : ℕ :=
  Nat.card {z : K // z ≠ 0 ∧ nhChi (K := K) ((u + 1) * z) = 1 ∧
    nhChi (K := K) (z ^ 2 + 4 * (u - 1) * z) = 1 ∧
    nhChi (K := K) (z ^ 2 - 4 * z + 4 * u ^ 2) = 1}

noncomputable def nhT {K : Type*} [Field K] (u : K) : ℕ := nhT1 (K := K) u + nhT2 (K := K) u

noncomputable def nhGamma0 {K : Type*} [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, nhChi (K := K) ((u + 1) * x ^ 3 - 4 * (u + 1) * x ^ 2 + 4 * u ^ 2 * (u + 1))

noncomputable def nhGamma1 {K : Type*} [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, nhChi (K := K) ((u + 1) ^ 2 * x ^ 3 + (u ^ 2 - 2 * u - 2) * x ^ 2 + (1 - u ^ 2) * x)

noncomputable def nhGamma2 {K : Type*} [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, nhChi (K := K) ((u + 1) * x ^ 3 - 4 * (u + 2) * (u + 1) * x ^ 2 +
    4 * (u + 2) ^ 2 * (u + 1) * x - 16 * u ^ 2 * (u + 1) ^ 2)

noncomputable def nhDelta {K : Type*} [Field K] [Fintype K] (p n : ℕ) (u a b : K) : ℕ :=
  Nat.card {x : K // nhFun (K := K) p n u (x + a) - nhFun (K := K) p n u x = b}

noncomputable def nhOmega {K : Type*} [Field K] [Fintype K] (p n : ℕ) (u : K) (i : ℕ) : ℕ :=
  Nat.card {b : K // nhDelta (K := K) p n u 1 b = i}

def claim_1 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K]
    (p n : ℕ) (hp : p.Prime) (hodd : Odd p) (hn : 0 < n)
    (hcard : Fintype.card K = p ^ n) (hmod : p ^ n % 4 = 3),
  (Nat.card (nhU1 (K := K)) : ℤ) = ((p : ℤ) ^ n - 3) / 2 ∧
  (Nat.card {u : K // u ∈ nhU10 (K := K) ∨ u ∈ nhU11 (K := K)} : ℤ) =
    ((p : ℤ) ^ n - 1 + 2 * nhChi (K := K) 5) / 4 ∧
  (p ^ n > 19 → (nhU12 (K := K)).Nonempty)

def claim_2 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K]
    (p n : ℕ) (hp : p.Prime) (hodd : Odd p) (hn : 0 < n)
    (hcard : Fintype.card K = p ^ n) (hmod : p ^ n % 4 = 3)
    (u : K) (hu : u ∈ nhU1 (K := K)),
  8 * (nhT (K := K) u : ℤ) = 2 * (p : ℤ) ^ n - 14 + nhGamma1 (K := K) u - nhGamma2 (K := K) u +
    nhGamma1 (K := K) (-u) - nhGamma2 (K := K) (-u)

noncomputable def claim_3 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K]
    (p n : ℕ) (hp : p.Prime) (hodd : Odd p) (hn : 0 < n)
    (hcard : Fintype.card K = p ^ n) (hmod : p ^ n % 4 = 3)
    (hsize : 7 ≤ p ^ n) (u : K)
    (hu : u ∈ ((nhU10 (K := K) : Set K) ∪ (nhU11 (K := K) : Set K))),
  nhOmega (K := K) p n u 0 = (p ^ n - 1) * nhT (K := K) u ∧
  nhOmega (K := K) p n u 1 = (p ^ n - 1) * (p ^ n - 2 * nhT (K := K) u) ∧
  nhOmega (K := K) p n u 2 = (p ^ n - 1) * nhT (K := K) u

end Audit.A1962
