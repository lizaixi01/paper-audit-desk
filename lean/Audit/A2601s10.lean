import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s10

noncomputable def zeroSet (Psi : Finset ℕ) : Finset ℚ :=
  Psi.biUnion (fun b : ℕ =>
    Finset.image (fun a : ℕ => (a : ℚ) / (b : ℚ))
      (Finset.filter (fun a : ℕ => Nat.Coprime a b) (Finset.Icc (1 : ℕ) b)))

def periodP (r : ℚ) (Psi : Finset ℕ) : ℕ :=
  2 * r.den *
    Finset.lcm
      (Psi.biUnion (fun b : ℕ =>
        Finset.filter (fun p : ℕ => Nat.Prime p ∧ p ∣ b) (Finset.Icc (1 : ℕ) b)))
      (fun p : ℕ => p - 1)

noncomputable def auxRatFunc (r : ℚ) (s : ℕ) (Psi : Finset ℕ) (n : ℕ) : RatFunc ℚ :=
  let F : Finset ℚ := zeroSet Psi
  let n0 : ℕ := n / r.den
  let twoRPlusOneN : ℕ := (2 * r.num.natAbs + r.den) * n0
  let rN : ℕ := r.num.natAbs * n0
  let A1n : ℕ := ∏ b ∈ Psi, b ^ (twoRPlusOneN * Nat.totient b)
  let A2n : ℕ :=
    ∏ b ∈ Psi,
      ∏ p ∈ Finset.filter (fun p : ℕ => Nat.Prime p ∧ p ∣ b) (Finset.Icc (1 : ℕ) b),
        p ^ ((twoRPlusOneN / (p - 1)) * Nat.totient b)
  let prefactor : ℚ :=
    (A1n : ℚ) * (A2n : ℚ) *
      ((Nat.factorial n : ℚ) ^ (s + 1) /
        (Nat.factorial n0 : ℚ) ^ ((2 * r.num.natAbs + r.den) * F.card))
  let numPoly : RatFunc ℚ :=
    (RatFunc.X - RatFunc.C (rN : ℚ)) *
      ∏ theta ∈ F, ∏ j ∈ Finset.range twoRPlusOneN,
        (RatFunc.X - RatFunc.C (rN : ℚ) + RatFunc.C (j : ℚ) + RatFunc.C theta)
  let denPoly : RatFunc ℚ :=
    ∏ j ∈ Finset.Icc (0 : ℕ) n, (RatFunc.X + RatFunc.C (j : ℚ)) ^ (s + 1)
  RatFunc.C prefactor * numPoly / denPoly

noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℚ), 0 < r →
    ∀ (s : ℕ), Odd s → C ≤ (s : ℝ) →
    ∀ (B : ℝ), 0 < B → C ≤ B → 10 * (2 * (r : ℝ) + 1) * B ^ 2 ≤ (s : ℝ) →
    ∀ (Psi : Finset ℕ), (∀ b : ℕ, b ∈ Psi ↔ 0 < b ∧ (Nat.totient b : ℝ) ≤ B) →
    ∀ (n : ℕ), 0 < n → periodP r Psi ∣ n →
    ∀ (a : ℕ → ℕ → ℚ),
      (auxRatFunc r s Psi n =
        ∑ i ∈ Finset.Icc (1 : ℕ) s, ∑ k ∈ Finset.Icc (0 : ℕ) n,
          RatFunc.C (a i k) / (RatFunc.X + RatFunc.C (k : ℚ)) ^ i) →
    let d_n : ℕ := Finset.lcm (Finset.Icc (1 : ℕ) n) id
    ∀ i ∈ Finset.Icc (3 : ℕ) s, Odd i →
      let rho_i : ℚ := ∑ k ∈ Finset.Icc (0 : ℕ) n, a i k
      ∃ z : ℤ, (z : ℚ) = (d_n : ℚ) ^ (s + 1 - i) * rho_i

end Audit.A2601s10
