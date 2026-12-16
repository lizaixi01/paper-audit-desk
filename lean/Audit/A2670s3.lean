import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2670s3

def Tensor3 (h w B : ℕ) : Type := Fin h × Fin w × Fin B → ℝ

def StackedTensor (h w B : ℕ) : Type := Fin 3 × Fin h × Fin w × Fin B → ℝ

def predFin {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then i else ⟨i.val - 1, by have hi := i.isLt; omega⟩

def Dh {h w B : ℕ} (Z : Tensor3 h w B) : Tensor3 h w B :=
  fun p => Z p - Z (p.1, p.2.1, predFin p.2.2)

def Dv {h w B : ℕ} (Z : Tensor3 h w B) : Tensor3 h w B :=
  fun p => Z p - Z (p.1, predFin p.2.1, p.2.2)

def Dt {h w B : ℕ} (Z : Tensor3 h w B) : Tensor3 h w B :=
  fun p => Z p - Z (predFin p.1, p.2.1, p.2.2)

def Dw {h w B : ℕ} (w₁ w₂ w₃ : ℝ) (Z : Tensor3 h w B) : StackedTensor h w B :=
  fun q =>
    if q.1 = 0 then w₁ * Dh Z q.2
    else if q.1 = 1 then w₂ * Dv Z q.2
    else w₃ * Dt Z q.2

noncomputable def SoftR (Δ x : ℝ) : ℝ :=
  if x > Δ then x - Δ
  else if x < Δ then x + Δ
  else 0

def L1NormS {h w B : ℕ} (F : StackedTensor h w B) : ℝ :=
  ∑ q, |F q|

def FrobSqS {h w B : ℕ} (F : StackedTensor h w B) : ℝ :=
  ∑ q, (F q) ^ 2

def InnerS {h w B : ℕ} (X Y : StackedTensor h w B) : ℝ :=
  ∑ q, X q * Y q

noncomputable def claim_1 : Prop :=
  ∀ (h w B : ℕ) (_hh : 0 < h) (_hw : 0 < w) (_hB : 0 < B)
    (w₁ w₂ w₃ τ μ : ℝ) (_hμ : μ ≠ 0) (_hΔ : 0 < τ / μ)
    (Znext : Tensor3 h w B) (Γ₃ : StackedTensor h w B)
    (Fnext : StackedTensor h w B),
    (∀ G : StackedTensor h w B,
      τ * L1NormS Fnext +
          InnerS Γ₃ (fun q => Dw w₁ w₂ w₃ Znext q - Fnext q) +
          μ / 2 * FrobSqS (fun q => Dw w₁ w₂ w₃ Znext q - Fnext q) ≤
      τ * L1NormS G +
          InnerS Γ₃ (fun q => Dw w₁ w₂ w₃ Znext q - G q) +
          μ / 2 * FrobSqS (fun q => Dw w₁ w₂ w₃ Znext q - G q)) →
    (∀ q, Fnext q =
      SoftR (τ / μ) (Dw w₁ w₂ w₃ Znext q + Γ₃ q / μ))

end Audit.A2670s3
