import Mathlib

set_option autoImplicit false

namespace Audit.A2540s10

noncomputable def avgF {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

def ratToZMod (N : ℕ) (q : ℚ) : ZMod N :=
  (q.num : ZMod N) * (q.den : ZMod N)⁻¹

def IsMeasureFam (nu : ∀ N : ℕ, ZMod N → ℝ) : Prop :=
  (∀ N x, 0 ≤ nu N x) ∧
    Filter.Tendsto (fun N => avgF (fun x : Fin N => nu N (x.val : ZMod N))) Filter.atTop (nhds 1)

def LinearFormsCondFam (m0 t0 L0 : ℕ) (nu : ∀ N : ℕ, ZMod N → ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Nat.Prime N → L0 < N →
    ∀ m t : ℕ, m ≤ m0 → t ≤ t0 →
    ∀ L : Fin m → Fin t → ℚ,
      (∀ i j, |(L i j).num| ≤ (L0 : ℤ) ∧ (L i j).den ≤ L0) →
    ∀ b : Fin m → ZMod N,
      (∀ i, ∃ j, L i j ≠ 0) →
      (∀ i i', i ≠ i' → ¬ ∃ c : ℚ, c ≠ 0 ∧ ∀ j, L i' j = c * L i j) →
      |avgF (fun x : Fin t → Fin N => ∏ i, nu N ((∑ j, ratToZMod N (L i j) * ((x j).val : ZMod N)) + b i)) - 1| ≤ eps

def CorrelationCondFam (m0 : ℕ) (nu : ∀ N : ℕ, ZMod N → ℝ) : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ m0 →
    ∃ tau : ∀ N : ℕ, ZMod N → ℝ,
      (∀ N x, 0 ≤ tau N x) ∧
      (∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
        avgF (fun x : Fin N => (tau N (x.val : ZMod N)) ^ q) ≤ C) ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Nat.Prime N → ∀ h : Fin m → ZMod N,
        avgF (fun x : Fin N => ∏ i, nu N (((x.val : ZMod N)) + h i)) ≤
          ∑ p ∈ Finset.filter (fun p : Fin m × Fin m => p.1 < p.2) Finset.univ,
            tau N (h p.1 - h p.2)

def KPseudorandomFam (k : ℕ) (nu : ∀ N : ℕ, ZMod N → ℝ) : Prop :=
  IsMeasureFam nu ∧
    LinearFormsCondFam (k * 2 ^ (k - 1)) (3 * k - 4) k nu ∧
    CorrelationCondFam (2 ^ (k - 1)) nu

noncomputable def epsk (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ k * (Nat.factorial (k + 4) : ℝ))

def WOf (w : ℕ) : ℕ :=
  ∏ p ∈ Finset.filter Nat.Prime (Finset.range (w + 1)), p

noncomputable def tildeLambda (W n : ℕ) : ℝ :=
  if Nat.Prime (W * n + 1) then
    ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (W * n + 1 : ℝ)
  else
    0

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ w : ℕ → ℕ, Filter.Tendsto w Filter.atTop Filter.atTop ∧
    ∃ nu : ∀ N : ℕ, ZMod N → ℝ,
      KPseudorandomFam k nu ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Nat.Prime N → ∀ n : ℕ, n < N →
        epsk k * (N : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ 2 * epsk k * (N : ℝ) →
        (k : ℝ)⁻¹ * (2 : ℝ) ^ (-((k : ℤ) + 5)) * tildeLambda (WOf (w N)) n ≤ nu N (n : ZMod N)

end Audit.A2540s10
