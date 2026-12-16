import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s11

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

abbrev V (d : ℕ) := Fin d → ℝ
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

noncomputable def sz2 (p : V d) := ∑ j, (p j)^2

noncomputable def total2 (U : M d) (v : V d) := (∑ i, ∑ j, (U i j)^2) + sz2 v

noncomputable def lin (H : M d) (p : V d) (k : Fin d) (U : M d) (v : V d) : ℝ :=
  ((H⁻¹).mulVec (U.mulVec ((H⁻¹).mulVec p))) k - ((H⁻¹).mulVec v) k

noncomputable def rate (n : ℕ) (θ A σ u v s : ℝ) : ℝ :=
  let b := A / (2 * σ)
  let c20 := b * (2 * (2 / Real.pi) ^ ((1 : ℝ)/6))
  let c21 := b * (2 + (2:ℝ) ^ ((2 : ℝ)/3) / (n:ℝ) ^ ((1:ℝ)/6))
  let c30 := b * ((8 / Real.pi) ^ ((1 : ℝ)/6) / (n:ℝ) ^ ((1:ℝ)/3))
  let c31 := b * (2 / Real.sqrt n)
  let c4 := min (u^2 / (θ^2 * Real.sqrt n))
    ((2 * u^3 + v^3 / Real.sqrt n) / (θ^3 * n))
  0.1393 + 2.3356 * s^3 + (c20 + c21*s)*u^2 + (c30 + c31*s)*v^2 + c4

def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n d : ℕ}, 0 < n → ∀ (H : Fin n → Ω → M d) (p : Fin n → Ω → V d)
      (i : Fin n) (k : Fin d) (a : ℝ), 0 < a →
    let Z := fun j ω => (H j ω, p j ω)
    iIndepFun Z P → (∀ j, IdentDistrib (Z j) (Z i) P P) →
    (∀ j, ∀ᵐ ω ∂P, (H j ω).PosSemidef) →
    (∀ x y, Integrable (fun ω => H i ω x y) P) →
    (∀ x, Integrable (fun ω => p i ω x) P) →
    let B := Matrix.of fun x y => ∫ ω, H i ω x y ∂P
    let b := fun x => ∫ ω, p i ω x ∂P
    let Hn := fun ω => (n : ℝ)⁻¹ • ∑ j, H j ω
    let pn := fun ω => (n : ℝ)⁻¹ • ∑ j, p j ω
    (B - a • (1 : M d)).PosSemidef → (∀ᵐ ω ∂P, (Hn ω).PosDef) →
    let linVal := fun ω => lin B b k (H i ω - B) (p i ω - b)
    let sq := fun ω => total2 (H i ω - B) (p i ω - b)
    Integrable sq P → Integrable (fun ω => sq ω ^ ((3:ℝ)/2)) P →
    Integrable (fun ω => linVal ω ^ 2) P → Integrable (fun ω => |linVal ω| ^ 3) P →
    let σ := Real.sqrt (∫ ω, linVal ω ^ 2 ∂P)
    0 < σ →
    let ν₂ := Real.sqrt (∫ ω, sq ω ∂P)
    let ν₃ := (∫ ω, sq ω ^ ((3:ℝ)/2) ∂P) ^ ((1:ℝ)/3)
    let s := (∫ ω, |linVal ω|^3 ∂P) ^ ((1:ℝ)/3) / σ
    let A := 2 * (a + 2 * Real.sqrt (sz2 b)) / a^3
    let wh := fun ω => -(((Hn ω)⁻¹).mulVec (pn ω))
    let w := -((B⁻¹).mulVec b)
    ∀ z : ℝ, |P.real {ω | (wh ω k - w k) / (σ / Real.sqrt n) ≤ z} -
      cdf (gaussianReal 0 1) z| ≤ rate n (a/2) A σ ν₂ ν₃ s / Real.sqrt n

end Audit.A4535s11
