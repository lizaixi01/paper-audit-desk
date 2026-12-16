import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3731s32

def l1norm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i, |v i|

noncomputable def l2norm {k : ℕ} (v : Fin k → ℝ) : ℝ := Real.sqrt (∑ i, (v i) ^ 2)

def restrictVec {m : ℕ} (T : Finset (Fin m)) (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i ∈ T then v i else 0

noncomputable def claim_1 : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (e : Fin n → ℝ)
    (ε : ℝ) (x0 x h : Fin m → ℝ) (S M J : ℕ) (T0 : Finset (Fin m))
    (T : ℕ → Finset (Fin m)) (enum : ℕ → Fin m),
    y = A.mulVec x0 + e →
    l2norm e ≤ ε →
    h = x - x0 →
    l2norm (A.mulVec x - y) ≤ ε →
    (∀ z : Fin m → ℝ, l2norm (A.mulVec z - y) ≤ ε → l1norm x ≤ l1norm z) →
    0 < S →
    0 < M →
    T0.card = S →
    (∀ i ∈ T0, ∀ j ∈ T0ᶜ, |x0 j| ≤ |x0 i|) →
    M * J = m - S →
    (∀ k ∈ Finset.range (m - S), enum k ∈ T0ᶜ) →
    (∀ k ∈ Finset.range (m - S), ∀ l ∈ Finset.range (m - S), enum k = enum l → k = l) →
    (∀ k ∈ Finset.range (m - S), ∀ l ∈ Finset.range (m - S), k ≤ l →
      |h (enum l)| ≤ |h (enum k)|) →
    (∀ j ∈ Finset.Icc 1 J, T j = (Finset.Ico ((j - 1) * M) (j * M)).image enum) →
    (∀ j, j ∉ Finset.Icc 1 J → T j = ∅) →
    (∑ j ∈ Finset.Icc 2 J, l2norm (restrictVec (T j) h)) ≤
        l1norm (restrictVec (T0 ∪ T 1)ᶜ h) / Real.sqrt (M : ℝ) ∧
      l1norm (restrictVec (T0 ∪ T 1)ᶜ h) / Real.sqrt (M : ℝ) ≤
        Real.sqrt ((S : ℝ) / (M : ℝ)) *
          (l2norm (restrictVec T0 h) +
            2 * (l1norm (restrictVec T0ᶜ x0) / Real.sqrt (S : ℝ)))

end Audit.A3731s32
