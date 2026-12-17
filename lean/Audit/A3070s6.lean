import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s6

open Classical

noncomputable def canonicalAddChar (p : ℕ) (Fr : Type) [CommRing Fr] [Algebra (ZMod p) Fr]
    (x : Fr) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((ZMod.val (Algebra.trace (ZMod p) Fr x) : ℕ) : ℂ) / (p : ℂ))

noncomputable def cyclotomicClass {Fr : Type} [Field Fr] [Fintype Fr]
    (α : Frˣ) (N i : ℕ) : Finset Frˣ :=
  Finset.univ.filter (fun x : Frˣ => (α ^ i)⁻¹ * x ∈ Subgroup.zpowers (α ^ N))

noncomputable def gaussPeriod (p : ℕ) {Fr : Type} [Field Fr] [Fintype Fr] [Algebra (ZMod p) Fr]
    (α : Frˣ) (N i : ℕ) : ℂ :=
  ∑ x ∈ cyclotomicClass α N i, canonicalAddChar p Fr x.val

noncomputable def cyclicCodeWord (Fq Fr : Type) [Field Fq] [Field Fr] [Algebra Fq Fr]
    (g₁ g₂ : Frˣ) (n₁ n₂ : ℕ) (a b : Fr) : Fin (n₁ * n₂) → Fq :=
  fun i => Algebra.trace Fq Fr (a * (g₁ ^ (i : ℕ)).val + b * (g₂ ^ (i : ℕ)).val)

noncomputable def cyclicCodeSet (Fq Fr : Type) [Field Fq] [Fintype Fq] [Field Fr] [Fintype Fr]
    [Algebra Fq Fr] (g₁ g₂ : Frˣ) (n₁ n₂ : ℕ) : Finset (Fin (n₁ * n₂) → Fq) :=
  Finset.univ.image (fun ab : Fr × Fr => cyclicCodeWord Fq Fr g₁ g₂ n₁ n₂ ab.1 ab.2)

noncomputable def hammingWeight {n : ℕ} {Fq : Type} [Zero Fq] (c : Fin n → Fq) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p s m n₁ n₂ N₁ N₂ : ℕ),
    Nat.Prime p →
    0 < s →
    0 < m →
    let q := p ^ s
    let r := q ^ m
    r - 1 = n₁ * N₁ →
    r - 1 = n₂ * N₂ →
    Nat.gcd n₁ n₂ = 1 →
    ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [Field Fr] [Fintype Fr]
      [Algebra Fq Fr] [Algebra (ZMod p) Fr],
      Fintype.card Fq = q →
      Fintype.card Fr = r →
      ∀ (α : Frˣ),
        Subgroup.zpowers α = ⊤ →
        let g₁ := α ^ N₁
        let g₂ := α ^ N₂
        let N₀ := (r - 1) / (q - 1)
        let d₁ := Nat.gcd N₀ N₁
        let d₂ := Nat.gcd N₀ N₂
        let d := Nat.gcd (N₀ * N₂ / d₂) N₁
        let code := cyclicCodeSet Fq Fr g₁ g₂ n₁ n₂
        ∀ z : ℂ,
          ((code.filter (fun c => (hammingWeight c : ℂ) = z)).card : ℂ) =
            (if (0 : ℂ) = z then (1 : ℂ) else 0) +
            (∑ j : Fin d₁,
              if (((q - 1 : ℕ) : ℂ) * (n₁ : ℂ) * (n₂ : ℂ)) / (q : ℂ) -
                  (((q - 1 : ℕ) : ℂ) * (d₁ : ℂ) * (n₂ : ℂ)) / ((q : ℂ) * (N₁ : ℂ)) *
                    gaussPeriod p α d₁ (j : ℕ) = z
              then ((r - 1 : ℕ) : ℂ) / (d₁ : ℂ)
              else 0) +
            (∑ j : Fin d₂,
              if (((q - 1 : ℕ) : ℂ) * (n₁ : ℂ) * (n₂ : ℂ)) / (q : ℂ) -
                  (((q - 1 : ℕ) : ℂ) * (d₂ : ℂ) * (n₁ : ℂ)) / ((q : ℂ) * (N₂ : ℂ)) *
                    gaussPeriod p α d₂ (j : ℕ) = z
              then ((r - 1 : ℕ) : ℂ) / (d₂ : ℂ)
              else 0) +
            (∑ j : Fin N₂, ∑ k : Fin d,
              if (((q - 1 : ℕ) : ℂ) * (n₁ : ℂ) * (n₂ : ℂ)) / (q : ℂ) -
                  (((q - 1 : ℕ) : ℂ) * (d : ℂ) * (d₂ : ℂ)) / ((q : ℂ) * (N₁ : ℂ) * (N₂ : ℂ)) *
                    (∑ i : Fin (N₂ / d₂),
                      gaussPeriod p α N₂ (N₀ * (i : ℕ) + (j : ℕ)) *
                        gaussPeriod p α d (N₀ * (i : ℕ) + (k : ℕ))) = z
              then (((r - 1 : ℕ) : ℂ) ^ 2) / ((d : ℂ) * (N₂ : ℂ))
              else 0)

end Audit.A3070s6
