import Mathlib.FieldTheory.RatFunc.AsPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4552

noncomputable def PA1304.Kmap {K F : Type} [Field K] [Field F] [Algebra (RatFunc K) F] (k : K) : F :=
  algebraMap (RatFunc K) F (algebraMap K (RatFunc K) k)

def PA1304.polyBase {K F : Type} [Field K] [Field F] [Algebra (RatFunc K) F]
    (x : F) (r : ℕ) (p : Fin r → F) : Subring F :=
  Subring.closure (Set.range (algebraMap (RatFunc K) F) ∪ {x} ∪ Set.range p ∪
    Set.range (fun i => (p i)⁻¹))

def PA1304.polyPartial {K F : Type} [Field K] [Field F] [Algebra (RatFunc K) F]
    (x : F) (r : ℕ) (p : Fin r → F) (e : ℕ) (s : Fin e → F) (i : Fin e) : Subring F :=
  Subring.closure ((PA1304.polyBase (K := K) x r p : Set F) ∪
    Set.range (fun j : {j : Fin e // j.val < i.val} => s j.val))

def PA1304.polyRing {K F : Type} [Field K] [Field F] [Algebra (RatFunc K) F]
    (x : F) (r : ℕ) (p : Fin r → F) (e : ℕ) (s : Fin e → F) : Subring F :=
  Subring.closure ((PA1304.polyBase (K := K) x r p : Set F) ∪ Set.range s)

structure PA1304.PolyPiSigma (K F : Type) [Field K] [CharZero K] [Field F] [Algebra (RatFunc K) F] where
  sigma : RingAut F
  sigma_K : ∀ k : K, sigma (PA1304.Kmap k) = PA1304.Kmap k
  constants : ∀ z : F, sigma z = z ↔ ∃ k : K, PA1304.Kmap k = z
  x : F
  x_eq : algebraMap (RatFunc K) F RatFunc.X = x
  r : ℕ
  e : ℕ
  p : Fin r → F
  s : Fin e → F
  a : Fin r → RatFunc K
  a_ne : ∀ i, a i ≠ 0
  f : Fin e → F
  sigma_x : sigma x = x + 1
  sigma_p : ∀ i, sigma (p i) = algebraMap (RatFunc K) F (a i) * p i
  sigma_s : ∀ i, sigma (s i) = s i + f i
  f_mem : ∀ i, f i ∈ PA1304.polyPartial (K := K) x r p e s i
  R : Subring F
  R_eq : R = PA1304.polyRing (K := K) x r p e s
  R_stable : ∀ z ∈ R, sigma z ∈ R
  fraction : IsFractionRing R F

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (σ : RingAut K) (a b : K), a ≠ 0 →
    ∃! τ : RingAut (RatFunc K),
      (∀ c : K, τ (RatFunc.C c) = RatFunc.C (σ c)) ∧
      τ RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b

def claim_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (σ : RingAut K) (a f : K) (_ha : a ≠ 0)
    (τ : RingAut (RatFunc K)),
    (∀ c : K, τ (RatFunc.C c) = RatFunc.C (σ c)) →
    τ RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C f →
    (a = 1 →
      (∀ z : RatFunc K, τ z = z ↔ ∃ c : K, σ c = c ∧ RatFunc.C c = z) ↔
      ¬∃ g : K, σ g = g + f) ∧
    (f = 0 →
      (∀ z : RatFunc K, τ z = z ↔ ∃ c : K, σ c = c ∧ RatFunc.C c = z) ↔
      ¬∃ g : K, g ≠ 0 ∧ ∃ r : ℕ, 0 < r ∧ σ g = a ^ r * g)

def claim_3 : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra (RatFunc K) F]
    (P : PA1304.PolyPiSigma K F) (g : F),
    P.sigma g - g ∈ P.R → g ∈ P.R

noncomputable def PA1304.ratEval {K : Type} [Field K] (q : RatFunc K) (n : ℕ) : K := by
  classical
  exact if q.denom.eval (n : K) = 0 then 0
    else q.num.eval (n : K) / q.denom.eval (n : K)

def PA1304.shiftSeq {K : Type} [Zero K] (j : ℤ) (f : ℕ → K) : ℕ → K :=
  fun k => if _h : 0 ≤ (k : ℤ) + j then f ((k : ℤ) + j).toNat else 0

def PA1304.EvaluationFunction {K F : Type} [Field K] [CharZero K] [Field F] [Algebra (RatFunc K) F]
    (P : PA1304.PolyPiSigma K F) (ev : F → ℕ → K) : Prop :=
  (∀ (c : K) (i : ℕ), ev (PA1304.Kmap c) i = c) ∧
  (∀ f g : P.R, ∃ δ : ℕ, ∀ i : ℕ, δ ≤ i →
    ev ((f * g : P.R) : F) i = ev f i * ev g i ∧
    ev ((f + g : P.R) : F) i = ev f i + ev g i) ∧
  (∀ (f : P.R) (j : ℤ), ∃ δ : ℕ, ∀ i : ℕ, δ ≤ i →
    ev ((P.sigma ^ j) (f : F)) i = ev f ((i : ℤ) + j).toNat)

def PA1304.ConstructedEvaluation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra (RatFunc K) F]
    (P : PA1304.PolyPiSigma K F) (ev : F → ℕ → K) : Prop :=
  PA1304.EvaluationFunction P ev ∧
  (∀ (q : RatFunc K) (i : ℕ), ev (algebraMap (RatFunc K) F q) i = PA1304.ratEval q i) ∧
  (∀ i : Fin P.r, ∃ c : K, c ≠ 0 ∧ ∃ l : ℕ, 1 ≤ l ∧ ∀ k : ℕ,
    ev (P.p i) k = c * ∏ j ∈ Finset.Ico l (k + 1), PA1304.ratEval (P.a i) (j - 1)) ∧
  (∀ i : Fin P.e, ∃ d : K, ∃ lam : ℕ, ∀ k : ℕ,
    ev (P.s i) k = (∑ j ∈ Finset.Ico lam (k + 1), ev (P.f i) (j - 1)) + d)

def PA1304.BoundingFunction {K F : Type} [Field K] [CharZero K] [Field F] [Algebra (RatFunc K) F]
    (P : PA1304.PolyPiSigma K F) (ev : F → ℕ → K) (β : P.R → ℕ) : Prop :=
  (∀ f g : P.R, ∀ i : ℕ, max (β f) (β g) ≤ i →
    ev ((f * g : P.R) : F) i = ev f i * ev g i ∧
    ev ((f + g : P.R) : F) i = ev f i + ev g i) ∧
  (∀ (f : P.R) (j : ℤ), ∀ i : ℕ, β f + (-j).toNat ≤ i →
    ev ((P.sigma ^ j) (f : F)) i = ev f ((i : ℤ) + j).toNat)

def claim_4 : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra (RatFunc K) F]
    (P : PA1304.PolyPiSigma K F) (ev : F → ℕ → K) (β : P.R → ℕ),
    PA1304.ConstructedEvaluation P ev →
    PA1304.BoundingFunction P ev β →
    (∀ f g : P.R,
      (fun k => ev ((f * g : P.R) : F) k) =ᶠ[Filter.atTop] (fun k => ev f k * ev g k) ∧
      (fun k => ev ((f + g : P.R) : F) k) =ᶠ[Filter.atTop] (fun k => ev f k + ev g k)) ∧
    (∀ (f : P.R) (j : ℤ),
      (fun k => ev ((P.sigma ^ j) (f : F)) k) =ᶠ[Filter.atTop]
        PA1304.shiftSeq j (fun k => ev f k)) ∧
    (∀ f g : P.R,
      (fun k => ev f k) =ᶠ[Filter.atTop] (fun k => ev g k) → f = g)

end Audit.A4552
