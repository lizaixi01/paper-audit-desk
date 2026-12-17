import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4028s10

-- A4028.claim_10 第二版：照原文 Theorem 1 证明中 t→0+ 的三个极限盲写
-- f(t) = ∏Γ(1+α_i t)∏Γ(1+β_j t)/[∏∏Γ(1+λ_ij t)]^ρ，α_i=行和，β_j=列和
-- (1) lim_{t→0+} [ln f]'' = (π²/6)(Σα²+Σβ²−ρΣλ²)
-- (2) lim_{t→0+} [ln f]'  = −γ(2−ρ)Σλ
-- (3) lim_{t→0+} f = 1

open Filter MeasureTheory Set Real
open scoped Topology Real BigOperators

def oiPos {m n : ℕ} (L : Fin m → Fin n → ℝ) : Prop := ∀ i j, 0 < L i j

noncomputable def oiRow {m n : ℕ} (L : Fin m → Fin n → ℝ) (i : Fin m) : ℝ := ∑ j, L i j
noncomputable def oiCol {m n : ℕ} (L : Fin m → Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, L i j
noncomputable def oiTot {m n : ℕ} (L : Fin m → Fin n → ℝ) : ℝ := ∑ i, ∑ j, L i j

noncomputable def oiBal {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∑ i, g (oiRow L i)) + (∑ j, g (oiCol L j)) - ρ * ∑ i, ∑ j, g (L i j)

noncomputable def oiCap {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) : ℝ :=
  π ^ 2 / 6 * oiBal L ρ (fun a => a ^ 2)

noncomputable def oiStart {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) : ℝ :=
  -eulerMascheroniConstant * (2 - ρ) * oiTot L

noncomputable def oiProd {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∏ i, g (oiRow L i)) * (∏ j, g (oiCol L j)) / (∏ i, ∏ j, g (L i j)) ^ ρ

noncomputable def oiF {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) : ℝ :=
  oiProd L ρ (fun a => Gamma (1 + a * t))

noncomputable def oiLn {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) : ℝ := log (oiF L ρ t)

def claim_1 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), oiPos L →
    ∀ ρ : ℝ, Tendsto (deriv (deriv (oiLn L ρ))) (𝓝[>] 0) (𝓝 (oiCap L ρ)) ∧
      Tendsto (deriv (oiLn L ρ)) (𝓝[>] 0) (𝓝 (oiStart L ρ)) ∧
      Tendsto (oiF L ρ) (𝓝[>] 0) (𝓝 1)

end Audit.A4028s10
