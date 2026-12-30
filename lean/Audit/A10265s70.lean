import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s70

noncomputable def layerActivity {N : ℕ} (g : ℝ) (W : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (φ : ℝ → ℝ) (x1 : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun _ => 0
  | l + 1 =>
      @Nat.rec (fun _ => Fin N → ℝ) x1
        (fun k prev i => ∑ j : Fin N, g * W (k + 1) i j * φ (prev j)) l

noncomputable def popVar {N : ℕ} (x : ℕ → Fin N → ℝ) (l : ℕ) : ℝ :=
  (1 / (N : ℝ)) * (∑ i : Fin N, (x l i) ^ 2)

def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N →
  ∀ (g : ℝ) (φ : ℝ → ℝ),
    (∃ Lpos Lneg : ℝ,
      Filter.Tendsto φ Filter.atTop (nhds Lpos) ∧
      Filter.Tendsto φ Filter.atBot (nhds Lneg)) →
    (∀ t : ℝ, φ (-t) = -φ t) →
    ∀ (x1 : Fin N → ℝ) (W : ℕ → Matrix (Fin N) (Fin N) ℝ),
      (∀ k : ℕ, 1 ≤ k → Matrix.transpose (W k) * W k = 1) →
      (let x := layerActivity g W φ x1;
       let q := popVar x;
       ∀ l : ℕ, 1 ≤ l →
         q (l + 1) = (1 / (N : ℝ)) * (∑ i : Fin N, (x (l + 1) i) ^ 2) ∧
         (1 / (N : ℝ)) * (∑ i : Fin N, (x (l + 1) i) ^ 2) =
           g ^ 2 * ((1 / (N : ℝ)) * (∑ i : Fin N, (φ (x l i)) ^ 2)))

end Audit.A10265s70
