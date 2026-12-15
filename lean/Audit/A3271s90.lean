import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s90

noncomputable def dotR {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ∑ i, a i * b i

noncomputable def corrFun {n m : ℕ} (X : Fin m → Fin n → ℝ) (y muhat u : Fin n → ℝ) (γ : ℝ) (j : Fin m) : ℝ :=
  dotR (X j) (fun i => y i - (muhat i + γ * u i))

noncomputable def chatFun {n m : ℕ} (X : Fin m → Fin n → ℝ) (y muhat u : Fin n → ℝ) (hm : 0 < m) (γ : ℝ) : ℝ := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact (Finset.univ.image (fun j => |corrFun X y muhat u γ j|)).max' (Finset.image_nonempty.mpr hne)

noncomputable def activeSetFun {n m : ℕ} (X : Fin m → Fin n → ℝ) (y muhat u : Fin n → ℝ) (hm : 0 < m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j => |corrFun X y muhat u 0 j| = chatFun X y muhat u hm 0)

noncomputable def minAbsFun {n m : ℕ} (X : Fin m → Fin n → ℝ) (y muhat u : Fin n → ℝ) (hm : 0 < m) : ℝ := by
  classical
  exact if h : (activeSetFun X y muhat u hm).Nonempty then ((activeSetFun X y muhat u hm).image (fun j => |dotR (X j) u|)).min' (Finset.image_nonempty.mpr h) else 0

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : 0 < m) (_hn : 0 < n)
      (X : Fin m → Fin n → ℝ) (y muhat u : Fin n → ℝ) (βhat : Fin m → ℝ),
    (∑ i, y i = 0) →
    (∀ j, ∑ i, X j i = 0) →
    (∀ j, ∑ i, (X j i) ^ 2 = 1) →
    LinearIndependent ℝ X →
    muhat = (fun i => ∑ j, βhat j * X j i) →
    dotR u u = 1 →
    (∀ j ∈ activeSetFun X y muhat u hm, 0 ≤ corrFun X y muhat u 0 j) →
    u ∈ Submodule.span ℝ (X '' ↑(activeSetFun X y muhat u hm)) →
    HasDerivAt (chatFun X y muhat u hm) (- minAbsFun X y muhat u hm) 0

end Audit.A3271s90
