import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s23

def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
  ∀ (N K : ℕ) (β δ σ μ η : ℝ)
  (f : E → ℝ) (fi : Fin N → E → ℝ)
  (gradf : E → E) (gradi : Fin N → E → E)
  (hessf : E → (E →L[ℝ] E)) (hessi : Fin N → E → (E →L[ℝ] E))
  (Ω : Type) (Exp : (Ω → ℝ) → ℝ)
  (gi : Fin N → E → Ω → E) (xr : Ω → E) (ex : E) (xprev : E),
  (0 < N) → (0 < K) →
  η ≤ max (1 / (2 * δ * (K : ℝ))) (1 / β) →
  (∃ (ci : Fin N → E) (Ai : Fin N → (E →L[ℝ] E)) (cstar : E) (A : E →L[ℝ] E),
    (∀ i x, fi i x - fi i (ci i) =
      (1 / 2) * inner ℝ (x - ci i) (Ai i (x - ci i))) ∧
    (∀ x, f x = (1 / 2) * inner ℝ (x - cstar) (A (x - cstar)))) →
  (∀ i x, ‖hessi i x - hessf x‖ ≤ δ) →
  (∀ i x v, -δ * inner ℝ v v ≤ inner ℝ v (hessi i x v)) →
  (∀ i x y, ‖gradi i x - gradi i y‖ ≤ β * ‖x - y‖) →
  (∀ i x, Exp (fun ω => ‖gi i x ω - gradi i x‖ ^ 2) ≤ σ ^ 2) →
  (∀ v, inner ℝ ex v = Exp (fun ω => inner ℝ (xr ω) v)) →
  (∃ yseq : Fin N → ℕ → Ω → E,
    (∀ i ω, yseq i 0 ω = xprev) ∧
    (∀ i k ω, k < K →
      yseq i (k + 1) ω =
        yseq i k ω - η • (gi i (yseq i k ω) ω + gradf xprev - gradi i xprev)) ∧
    (∀ ω, xr ω = (N : ℝ)⁻¹ • ∑ i, yseq i K ω)) →
  (Exp (fun ω => f (xr ω)) ≤ f ex + 3 * (K : ℝ) * β * (σ ^ 2 / (N : ℝ))) ∧
  ((∀ i x y, inner ℝ (gradi i x) (y - x) ≤
      -(fi i x - fi i y + (μ / 2) * ‖x - y‖ ^ 2)) →
    Exp (fun ω => f (xr ω)) ≤ f ex +
      β * (σ ^ 2 / (N : ℝ)) *
        ∑ k ∈ Finset.Icc 1 K, (1 - μ * η) ^ (k - 1))

end Audit.A3673s23
