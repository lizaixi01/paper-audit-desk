import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s13

noncomputable def primeCast {p : ℕ} {K : Type*} [Field K] [CharP K p] : ZMod p →+* K :=
  ZMod.castHom (dvd_refl p) K

noncomputable def toPrime {p : ℕ} {K : Type*} [Field K] [CharP K p] (a : K) : ZMod p := by
  classical
  exact if h : ∃ b : ZMod p, primeCast (p := p) (K := K) b = a then Classical.choose h else 0

noncomputable def traceFun {p m : ℕ} {K : Type*} [Field K] (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (p ^ i)

noncomputable def omegaP (p : ℕ) : Complex :=
  Complex.exp (2 * Real.pi * Complex.I / (p : Complex))

noncomputable def hgCoeff {p ℓ : ℕ} {K : Type*} [Field K] [CharP K p]
    (b : ZMod (2 * ℓ + 1) → K) (i : ℕ) : K :=
  if i = 0 then (((p + 1) / 2 : ℕ) : K)
  else b ((2 * i : ℕ) : ZMod (2 * ℓ + 1))

noncomputable def hgFun {p m ℓ : ℕ} {K : Type*} [Field K] [CharP K p]
    (b : ZMod (2 * ℓ + 1) → K) (x : K) : K :=
  traceFun (p := p) (m := m) (∑ i ∈ Finset.range (ℓ + 1), hgCoeff (p := p) (ℓ := ℓ) b i * x ^ ((p ^ (2 * i) + 1) / 2))

def isQuadraticBent {p m : ℕ} {K : Type*} [Field K] [CharP K p] [Fintype K] [Algebra (ZMod p) K]
    (Q : K → K) : Prop :=
  (∃ (β : Module.Basis (Fin m) (ZMod p) K) (a : Fin m → Fin m → ZMod p),
    ∀ x : K, toPrime (p := p) (K := K) (Q x) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j),
        a i j * (β.repr x i) * (β.repr x j)) ∧
  ∀ lam : K, ‖∑ x : K, (omegaP p) ^ ((toPrime (p := p) (K := K) (Q x - traceFun (p := p) (m := m) (lam * x))).val)‖ =
    (p : ℝ) ^ ((m : ℝ) / 2)

def claim_1 : Prop :=
  ∀ (p m ℓ s : ℕ) (K : Type*) [Field K] [CharP K p] [Fintype K] [Algebra (ZMod p) K],
    p.Prime → Odd p → 0 < m → m = 2 * ℓ + 1 →
    Fintype.card K = p ^ m →
    1 ≤ s → s ≤ 2 * ℓ → Nat.Coprime s (2 * ℓ + 1) →
    ∀ b : ZMod (2 * ℓ + 1) → K,
      b 0 = 1 →
      (∀ i : ℕ, b (((i * s : ℕ) : ZMod (2 * ℓ + 1))) = (-1 : K) ^ i) →
      (∀ i : ℕ, 1 ≤ i → i ≤ ℓ → b ((i : ℕ) : ZMod (2 * ℓ + 1)) = b (((2 * ℓ + 1 - i : ℕ) : ZMod (2 * ℓ + 1)))) →
      hgCoeff (p := p) (ℓ := ℓ) b 0 = (((p + 1) / 2 : ℕ) : K) →
      (∀ i : ℕ, 1 ≤ i → i ≤ ℓ → hgCoeff (p := p) (ℓ := ℓ) b i = b ((2 * i : ℕ) : ZMod (2 * ℓ + 1))) →
      isQuadraticBent (p := p) (m := m) (fun x : K => hgFun (p := p) (m := m) (ℓ := ℓ) b (x ^ 2))

end Audit.A3140s13
