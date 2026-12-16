import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s22

noncomputable def hamWt {n : ℕ} {F : Type} [Zero F] [DecidableEq F] (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def codeFnVec (F K : Type) [Field F] [Field K] [Algebra F K] (θ : K) (n : ℕ) (β : K) : Fin n → F :=
  fun i => Algebra.trace F K (β * θ ^ i.val)

noncomputable def codeSpan (F K : Type) [Field F] [Field K] [Algebra F K] (θ : K) (n : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (codeFnVec F K θ n))

noncomputable def enumPoly (F K : Type) [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K] [Fintype K] (θ : K) (n : ℕ) : Polynomial ℤ :=
  ∑ c ∈ Finset.univ.image (codeFnVec F K θ n), Polynomial.X ^ hamWt c

noncomputable def cycShift {n : ℕ} {F : Type} [Zero F] (c : Fin n → F) : Fin n → F :=
  fun i => if i.val = 0 then if h : n = 0 then c i else c ⟨n - 1, by omega⟩ else c ⟨i.val - 1, by have hi := i.isLt; omega⟩

def claim_1 : Prop :=
  ∀ (p s t ell d j m q r N n : ℕ),
    Nat.Prime p →
    0 < s →
    Nat.Prime t →
    Odd t →
    0 < ell →
    d < ell →
    q = p ^ s →
    r = q ^ m →
    m = t ^ d →
    1 ≤ j →
    j ≤ ell →
    N = (q ^ m - 1) / t ^ j →
    n = (r - 1) / N →
    1 < N →
    N ∣ r - 1 →
    (q ^ (t ^ d) ≡ 1 [MOD t ^ ell] ∧ ∀ e : ℕ, 0 < e → q ^ e ≡ 1 [MOD t ^ ell] → t ^ d ≤ e) →
    ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K],
      Fintype.card F = q →
      Fintype.card K = r →
      CharP F p →
      CharP K p →
      ∀ α : K,
        (∀ x : K, x ≠ 0 → ∃ i : ℕ, α ^ i = x) →
        ((j ≤ ell - d →
          n = t ^ j ∧
          Module.finrank F (codeSpan F K (α ^ N) n) = 1 ∧
          (∀ β : K, codeFnVec F K (α ^ N) n β ≠ 0 → t ^ j ≤ hamWt (codeFnVec F K (α ^ N) n β)) ∧
          (∀ β : K, codeFnVec F K (α ^ N) n β ≠ 0 → hamWt (codeFnVec F K (α ^ N) n β) = t ^ j) ∧
          enumPoly F K (α ^ N) n = 1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X ^ (t ^ j)) ∧
        (ell - d < j →
          n = t ^ j ∧
          Module.finrank F (codeSpan F K (α ^ N) n) = t ^ (j - (ell - d)) ∧
          (∀ β : K, ∃ β' : K, codeFnVec F K (α ^ N) n β' = cycShift (codeFnVec F K (α ^ N) n β)) ∧
          enumPoly F K (α ^ N) n = ∑ w ∈ Finset.range (t ^ (r - ell + d) + 1), ((Nat.choose (t ^ (j - (ell - d))) w : ℕ) : Polynomial ℤ) * Polynomial.X ^ (t ^ (ell - d) * w)))

end Audit.A3443s22
