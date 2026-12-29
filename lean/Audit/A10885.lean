import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10885

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal

abbrev SqMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

noncomputable def topEig {d : ℕ} (A : SqMat d) : ℝ := sSup (spectrum ℝ A)

noncomputable def botEig {d : ℕ} (A : SqMat d) : ℝ := sInf (spectrum ℝ A)

def belowPSD {d : ℕ} (A B : SqMat d) : Prop := (B - A).PosSemidef

noncomputable def mexp {d : ℕ} (A : SqMat d) : SqMat d := NormedSpace.exp A

noncomputable def trExp {d : ℕ} (A : SqMat d) : ℝ := (mexp A).trace.re

noncomputable def mlog {d : ℕ} (A : SqMat d) : SqMat d := CFC.log A

def signLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ε : Ω → ℝ) : Prop :=
  Measurable ε ∧ μ.real {ω | ε ω = 1} = 1/2 ∧ μ.real {ω | ε ω = -1} = 1/2

def seriesLaw {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (ξ : Fin n → Ω → ℝ) : Prop :=
  iIndepFun ξ μ ∧ ((∀ k, Measurable (ξ k) ∧ μ.map (ξ k) = gaussianReal 0 1) ∨
    (∀ k, signLaw μ (ξ k)))

def randomSA {Ω : Type} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (X : Ω → SqMat d) : Prop :=
  Measurable X ∧ ∀ᵐ ω ∂μ, (X ω).IsHermitian

def indepSA {Ω : Type} [MeasurableSpace Ω] {d n : ℕ} (μ : Measure Ω)
    (X : Fin n → Ω → SqMat d) : Prop :=
  iIndepFun X μ ∧ ∀ k, randomSA μ (X k)

-- [REPAIR] 边界延拓：分母为零时按分母从正侧趋零的极限定义指数因子。
noncomputable def tailFactor (u v : ℝ) : ℝ :=
  if v = 0 then (if u = 0 then 1 else 0) else Real.exp (-u / v)

-- [REPAIR] 端点：零上界时均值也为零，两端事件都含等号，保留维数因子。零的零次幂取连续值一。
noncomputable def chernoffFactor (δ m R : ℝ) : ℝ :=
  if R = 0 then 1 else (Real.exp δ / ((1+δ) ^ (1+δ))) ^ (m / R)

-- [REPAIR] 端点：二元相对熵按极限解释，正质量对零质量时指数为零，零质量项贡献为零。
noncomputable def binaryTail (n : ℕ) (a u : ℝ) : ℝ :=
  if (u = 0 ∧ 0 < a) ∨ (u = 1 ∧ a < 1) then 0 else
    Real.exp (-(n : ℝ) * ((if a = 0 then 0 else a * (Real.log a - Real.log u)) +
      (if a = 1 then 0 else (1-a) * (Real.log (1-a) - Real.log (1-u)))))

-- [REPAIR] 连续延拓：零方差时保留阈值零，正阈值取零。零尺度时取高斯极限。
noncomputable def bennettFactor (v R t : ℝ) : ℝ :=
  if v = 0 then (if t = 0 then 1 else 0)
  else if R = 0 then tailFactor (t^2) (2*v)
  else let u := R*t/v
       Real.exp (-(v/R^2) * ((1+u)*Real.log (1+u)-u))

-- [REPAIR] 端点延拓：R 为零时所有项几乎处处为零，右侧保留维数因子。δ 为一时零的零次幂取连续值一。
def claim_1 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (R : ℝ),
    indepSA μ X →
    (∀ k, ∀ᵐ ω ∂μ, (X k ω).PosSemidef ∧ topEig (X k ω) ≤ R) →
    let M := ∑ k, ∫ ω, X k ω ∂μ
    let S := fun ω => ∑ k, X k ω
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      μ.real {ω | botEig (S ω) ≤ (1-δ) * botEig M} ≤
        d * chernoffFactor (-δ) (botEig M) R) ∧
    (∀ δ : ℝ, 0 ≤ δ →
      μ.real {ω | (1+δ) * topEig M ≤ topEig (S ω)} ≤
        d * chernoffFactor δ (topEig M) R)

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_2 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (A : Fin n → SqMat d) (ξ : Fin n → Ω → ℝ),
    (∀ k, (A k).IsHermitian) → seriesLaw μ ξ →
    let v := ‖∑ k, (A k)^2‖
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ topEig (∑ k, ξ k ω • A k)} ≤ (d : ℝ) * tailFactor (t^2) (2*v)

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_3 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (A : Fin n → SqMat d),
    indepSA μ X → (∀ k, (A k).IsHermitian) →
    (∀ k, (∫ ω, X k ω ∂μ) = 0 ∧ ∀ᵐ ω ∂μ, belowPSD ((X k ω)^2) ((A k)^2)) →
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤
        (d : ℝ) * tailFactor (t^2) (8 * ‖∑ k, (A k)^2‖)

-- [REPAIR] 按第2.2节，出现的均值和二阶矩均按存在理解，显式标明可积，避免未定义积分取零。
-- [REPAIR] 上界尺度按非负数读取，零尺度保留。
-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_4 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (R : ℝ),
    0 ≤ R → indepSA μ X →
    (∀ k, Integrable (X k) μ ∧ (∫ ω, X k ω ∂μ) = 0 ∧
      Integrable (fun ω => (X k ω)^2) μ ∧ ∀ᵐ ω ∂μ, topEig (X k ω) ≤ R) →
    let v := ‖∑ k, ∫ ω, (X k ω)^2 ∂μ‖
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤
        (d : ℝ) * tailFactor (t^2 / 2) (v + R*t/3)

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_5 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d e : ℕ) [NeZero d] [NeZero e] (n : ℕ) (B : Fin n → Matrix (Fin d) (Fin e) ℂ) (ξ : Fin n → Ω → ℝ),
    seriesLaw μ ξ →
    let v := max ‖∑ k, B k * (B k).conjTranspose‖ ‖∑ k, (B k).conjTranspose * B k‖
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ ‖∑ k, ξ k ω • B k‖} ≤ ((d : ℝ)+e) * tailFactor (t^2) (2*v)

-- [REPAIR] 上界尺度按非负数读取，零尺度保留。
-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_6 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d e : ℕ) [NeZero d] [NeZero e] (n : ℕ) (Z : Fin n → Ω → Matrix (Fin d) (Fin e) ℂ) (R : ℝ),
    0 ≤ R → iIndepFun Z μ →
    (∀ k, Measurable (Z k) ∧ (∫ ω, Z k ω ∂μ) = 0 ∧ ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ R) →
    let v := max ‖∑ k, ∫ ω, Z k ω * (Z k ω).conjTranspose ∂μ‖
      ‖∑ k, ∫ ω, (Z k ω).conjTranspose * Z k ω ∂μ‖
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ ‖∑ k, Z k ω‖} ≤ ((d : ℝ)+e) * tailFactor (t^2/2) (v + R*t/3)

-- [REPAIR] 扩展期望：非负迹指数以非负扩展积分处理，不要求每个参数都有有限矩母函数。
def claim_7 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (Y : Ω → SqMat d), randomSA μ Y →
    ∀ t : ℝ, μ {ω | t ≤ topEig (Y ω)} ≤
      ⨅ θ : {r : ℝ // 0 < r}, ENNReal.ofReal (Real.exp (-θ.val * t)) *
        ∫⁻ ω, ENNReal.ofReal (trExp (θ.val • Y ω)) ∂μ

def claim_8 : Prop :=
  ∀ (d : ℕ) [NeZero d] (H : SqMat d), H.IsHermitian →
    ConcaveOn ℝ {A : SqMat d | A.PosDef} (fun A => trExp (H + mlog A))

-- [REPAIR] 按第2.2节和第3.1节，仅在右侧矩阵期望存在时使用其对数，并在结论中保证左侧可积。
def claim_9 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (H : SqMat d) (X : Ω → SqMat d),
    H.IsHermitian → randomSA μ X → Integrable (fun ω => mexp (X ω)) μ →
    Integrable (fun ω => trExp (H + X ω)) μ ∧
    (∫ ω, trExp (H + X ω) ∂μ) ≤ trExp (H + mlog (∫ ω, mexp (X ω) ∂μ))

-- [REPAIR] 第3.1节允许矩母函数不存在，按参数逐点要求右侧各期望存在，并在结论中保证左侧可积。
def claim_10 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d), indepSA μ X →
    ∀ θ : ℝ, (∀ k, Integrable (fun ω => mexp (θ • X k ω)) μ) →
      Integrable (fun ω => trExp (∑ k, θ • X k ω)) μ ∧
      (∫ ω, trExp (∑ k, θ • X k ω) ∂μ) ≤ trExp (∑ k, mlog (∫ ω, mexp (θ • X k ω) ∂μ))

-- [REPAIR] 逐点写出下确界界限，等价于对每个使右侧有定义的正参数给出上界。第3.1节允许矩母函数发散，发散项视作正无穷，不限制其他参数。
def claim_11 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d), indepSA μ X →
    ∀ t θ : ℝ, 0 < θ → (∀ k, Integrable (fun ω => mexp (θ • X k ω)) μ) →
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤ Real.exp (-θ*t) * trExp (∑ k, mlog (∫ ω, mexp (θ • X k ω) ∂μ))

-- [REPAIR] 按第6节的用法，g 取无穷表示参数不在有效域。只在有限值处计算矩阵指数并要求对应期望存在，逐点上界等价于取有效域上的下确界。
def claim_12 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (A : Fin n → SqMat d) (g : ℝ → ℝ≥0∞),
    indepSA μ X → (∀ k, (A k).IsHermitian) →
    (∀ θ : ℝ, 0 < θ → g θ ≠ ⊤ → ∀ k, Integrable (fun ω => mexp (θ • X k ω)) μ ∧
      belowPSD (∫ ω, mexp (θ • X k ω) ∂μ) (mexp ((g θ).toReal • A k))) →
    let ρ := topEig (∑ k, A k)
    ∀ t θ : ℝ, 0 < θ → g θ ≠ ⊤ →
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤
        (d : ℝ) * Real.exp (-θ*t + (g θ).toReal * ρ)

-- [REPAIR] 逐点写出下确界界限，等价于对每个使右侧有定义的正参数给出上界。第3.1节允许矩母函数发散，发散项视作正无穷，不限制其他参数。
-- [REPAIR] 平均式含 1/n，明确 n 为正整数。
def claim_13 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) [NeZero n] (X : Fin n → Ω → SqMat d), indepSA μ X →
    ∀ t θ : ℝ, 0 < θ → (∀ k, Integrable (fun ω => mexp (θ • X k ω)) μ) →
      let B := (n : ℝ)⁻¹ • (∑ k, ∫ ω, mexp (θ • X k ω) ∂μ)
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤
        (d : ℝ) * Real.exp (-θ*t + n * Real.log (topEig B))

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_14 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (A : Fin n → SqMat d) (ξ : Fin n → Ω → ℝ),
    (∀ k, (A k).IsHermitian) → seriesLaw μ ξ →
    let v := ‖∑ k, (A k)^2‖
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ topEig (∑ k, ξ k ω • A k)} ≤ (d : ℝ) * tailFactor (t^2) (2*v)
      ∧ μ.real {ω | t ≤ ‖∑ k, ξ k ω • A k‖} ≤ (2*d : ℝ) * tailFactor (t^2) (2*v)

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_15 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d e : ℕ) [NeZero d] [NeZero e] (n : ℕ) (B : Fin n → Matrix (Fin d) (Fin e) ℂ) (ξ : Fin n → Ω → ℝ),
    seriesLaw μ ξ →
    let v := max ‖∑ k, B k * (B k).conjTranspose‖ ‖∑ k, (B k).conjTranspose * B k‖
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ ‖∑ k, ξ k ω • B k‖} ≤ ((d : ℝ)+e) * tailFactor (t^2) (2*v)

def claim_16 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (A : SqMat d) (ε γ : Ω → ℝ),
    A.IsHermitian → signLaw μ ε → Measurable γ → μ.map γ = gaussianReal 0 1 →
    ∀ θ : ℝ,
      belowPSD (∫ ω, mexp ((ε ω * θ) • A) ∂μ) (mexp ((θ^2 / 2) • (A^2))) ∧
      (∫ ω, mexp ((γ ω * θ) • A) ∂μ) = mexp ((θ^2 / 2) • (A^2))

-- [REPAIR] 平均式含 1/n，明确 n 为正整数。
-- [REPAIR] 相对熵按极限延拓，零质量项为零，正质量对应零质量时指数因子为零。
def claim_17 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) [NeZero n] (X : Fin n → Ω → SqMat d),
    indepSA μ X →
    (∀ k, ∀ᵐ ω ∂μ, (X k ω).PosSemidef ∧ topEig (X k ω) ≤ 1) →
    let M := (n : ℝ)⁻¹ • (∑ k, ∫ ω, X k ω ∂μ)
    let S := fun ω => (n : ℝ)⁻¹ • (∑ k, X k ω)
    (∀ a : ℝ, 0 ≤ a → a ≤ botEig M →
      μ.real {ω | botEig (S ω) ≤ a} ≤ (d : ℝ) * binaryTail n a (botEig M)) ∧
    (∀ a : ℝ, topEig M ≤ a → a ≤ 1 →
      μ.real {ω | a ≤ topEig (S ω)} ≤ (d : ℝ) * binaryTail n a (topEig M))

-- [REPAIR] 端点延拓：R 为零时所有项几乎处处为零，右侧保留维数因子。δ 为一时零的零次幂取连续值一。
def claim_18 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (R : ℝ),
    indepSA μ X →
    (∀ k, ∀ᵐ ω ∂μ, (X k ω).PosSemidef ∧ topEig (X k ω) ≤ R) →
    let M := ∑ k, ∫ ω, X k ω ∂μ
    let S := fun ω => ∑ k, X k ω
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      μ.real {ω | botEig (S ω) ≤ (1-δ) * botEig M} ≤
        d * chernoffFactor (-δ) (botEig M) R) ∧
    (∀ δ : ℝ, 0 ≤ δ →
      μ.real {ω | (1+δ) * topEig M ≤ topEig (S ω)} ≤
        d * chernoffFactor δ (topEig M) R)

def claim_19 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (X : Ω → SqMat d),
    Measurable X → (∀ᵐ ω ∂μ, (X ω).PosSemidef ∧ topEig (X ω) ≤ 1) →
    ∀ θ : ℝ, belowPSD (∫ ω, mexp (θ • X ω) ∂μ)
      (1 + (Real.exp θ - 1) • (∫ ω, X ω ∂μ))

-- [REPAIR] 按第2.2节，出现的均值和二阶矩均按存在理解，显式标明可积，避免未定义积分取零。
-- [REPAIR] 上界尺度按非负数读取，零尺度保留。
-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
-- [REPAIR] Bennett 项零方差按极限取值，零尺度用高斯极限。分界用 Rt 与方差比较，避免除以零。
def claim_20 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (R : ℝ),
    0 ≤ R → indepSA μ X →
    (∀ k, Integrable (X k) μ ∧ (∫ ω, X k ω ∂μ) = 0 ∧
      Integrable (fun ω => (X k ω)^2) μ ∧ ∀ᵐ ω ∂μ, topEig (X k ω) ≤ R) →
    let v := ‖∑ k, ∫ ω, (X k ω)^2 ∂μ‖
    ∀ t : ℝ, 0 ≤ t →
      let b := (d : ℝ) * bennettFactor v R t
      let c := (d : ℝ) * tailFactor (t^2/2) (v + R*t/3)
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤ b ∧ b ≤ c ∧
      (R*t ≤ v → c ≤ (d : ℝ) * tailFactor (3*t^2) (8*v)) ∧
      (v ≤ R*t → c ≤ (d : ℝ) * tailFactor (3*t) (8*R))

-- [REPAIR] 每个印出的矩期望按第2.2节显式要求可积。A 按第2.1节记号为固定自伴矩阵。
-- [REPAIR] 上界尺度按非负数读取，零尺度保留。
-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
-- [REPAIR] 分界用 Rt 与方差比较，避免除以零。
def claim_21 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (A : Fin n → SqMat d) (R : ℝ),
    0 ≤ R → indepSA μ X → (∀ k, (A k).IsHermitian) →
    (∀ k, Integrable (X k) μ ∧ (∫ ω, X k ω ∂μ) = 0 ∧
      ∀ p : ℕ, 2 ≤ p → Integrable (fun ω => (X k ω)^p) μ ∧
      belowPSD (∫ ω, (X k ω)^p ∂μ) (((p.factorial : ℝ)/2 * R^(p-2)) • (A k)^2)) →
    let v := ‖∑ k, (A k)^2‖
    ∀ t : ℝ, 0 ≤ t →
      let c := (d : ℝ) * tailFactor (t^2/2) (v + R*t)
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤ c ∧
      (R*t ≤ v → c ≤ (d : ℝ) * tailFactor (t^2) (4*v)) ∧
      (v ≤ R*t → c ≤ (d : ℝ) * tailFactor t (4*R))

-- [REPAIR] 按第2.2节，出现的均值和二阶矩均按存在理解，显式标明可积，避免未定义积分取零。
def claim_22 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (X : Ω → SqMat d),
    randomSA μ X → Integrable X μ → (∫ ω, X ω ∂μ) = 0 →
    Integrable (fun ω => (X ω)^2) μ → (∀ᵐ ω ∂μ, topEig (X ω) ≤ 1) →
    ∀ θ : ℝ, 0 < θ →
      belowPSD (∫ ω, mexp (θ • X ω) ∂μ)
        (mexp ((Real.exp θ - θ - 1) • (∫ ω, (X ω)^2 ∂μ)))

-- [REPAIR] 每个印出的矩期望按第2.2节显式要求可积。A 按第2.1节记号为固定自伴矩阵。
-- [REPAIR] 结论中明确矩阵指数的期望存在，避免未定义积分取零。
def claim_23 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (X : Ω → SqMat d) (A : SqMat d),
    randomSA μ X → A.IsHermitian → Integrable X μ → (∫ ω, X ω ∂μ) = 0 →
    (∀ p : ℕ, 2 ≤ p → Integrable (fun ω => (X ω)^p) μ ∧
      belowPSD (∫ ω, (X ω)^p ∂μ) (((p.factorial : ℝ)/2) • A^2)) →
    ∀ θ : ℝ, 0 < θ → θ < 1 →
      Integrable (fun ω => mexp (θ • X ω)) μ ∧
      belowPSD (∫ ω, mexp (θ • X ω) ∂μ) (mexp ((θ^2 / (2*(1-θ))) • A^2))

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
def claim_24 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (X : Fin n → Ω → SqMat d) (A : Fin n → SqMat d) (F : ℕ → MeasurableSpace Ω),
    Monotone F → (∀ j, F j ≤ m) → (∀ k, (A k).IsHermitian) →
    (∀ k, Measurable[F (k.val+1)] (X k) ∧
      (∀ᵐ ω ∂μ, (X k ω).IsHermitian ∧ belowPSD ((X k ω)^2) ((A k)^2)) ∧
      (∀ᵐ ω ∂μ, condExp (F k.val) μ (X k) ω = 0)) →
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ topEig (∑ k, X k ω)} ≤ (d : ℝ) * tailFactor (t^2) (8 * ‖∑ k, (A k)^2‖)

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
-- [REPAIR] 阈值范围沿用直接引用的定理 7.1 的 t ≥ 0。差分按第7.1节从第一个增量开始，显式包含初值和正整数 n。
def claim_25 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) [NeZero n] (Y : ℕ → Ω → SqMat d) (A : Fin n → SqMat d) (F : ℕ → MeasurableSpace Ω),
    Monotone F → (∀ j, F j ≤ m) →
    (∀ j, j ≤ n → Measurable[F j] (Y j) ∧ Integrable (Y j) μ ∧
      ∀ᵐ ω ∂μ, (Y j ω).IsHermitian) →
    (∀ k : Fin n, ∀ᵐ ω ∂μ, condExp (F k.val) μ (Y (k.val+1)) ω = Y k.val ω) →
    (∀ k, (A k).IsHermitian) →
    (∀ k : Fin n, ∀ᵐ ω ∂μ, belowPSD ((Y (k.val+1) ω - Y k.val ω)^2) ((A k)^2)) →
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ topEig (Y n ω - (∫ x, Y n x ∂μ))} ≤ (d : ℝ) * tailFactor (t^2) (8 * ‖∑ k, (A k)^2‖)

-- [REPAIR] 零分母按正侧极限延拓，分子为零时因子为一，否则为零，保留零方差和零阈值。
-- [REPAIR] 按第2.2节随机量的正则性约定，明确 H 是乘积空间上的可测函数，以便对独立坐标进行替换。
def claim_26 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (n : ℕ) (B : Fin n → Type) [mB : ∀ k, MeasurableSpace (B k)]
    (Z : ∀ k, Ω → B k) (H : ((k : Fin n) → B k) → SqMat d) (A : Fin n → SqMat d),
    iIndepFun Z μ → (∀ k, Measurable (Z k)) →
    Measurable H → (∀ z, (H z).IsHermitian) → (∀ k, (A k).IsHermitian) →
    (∀ k (z w : ∀ i, B i), (∀ i, z i ∈ Set.range (Z i)) →
      (∀ i, w i ∈ Set.range (Z i)) → (∀ i, i ≠ k → z i = w i) →
      belowPSD ((H z - H w)^2) ((A k)^2)) →
    let Y := fun ω => H (fun i => Z i ω)
    ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ topEig (Y ω - (∫ x, Y x ∂μ))} ≤ (d : ℝ) * tailFactor (t^2) (8 * ‖∑ k, (A k)^2‖)

-- [REPAIR] 按第2.2节把所用期望的存在写成可积性。
-- [REPAIR] 扩展期望：非负迹指数用非负扩展积分，允许期望无穷。
def claim_27 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (H : SqMat d) (X : Ω → SqMat d) (ε : Ω → ℝ),
    H.IsHermitian → randomSA μ X → Integrable X μ → (∫ ω, X ω ∂μ) = 0 →
    signLaw μ ε → IndepFun ε X μ →
    (∫⁻ ω, ENNReal.ofReal (trExp (H + X ω)) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (trExp (H + (2 * ε ω) • X ω)) ∂μ

def claim_28 : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) [NeZero d] (A : SqMat d) (X : Ω → SqMat d) (ε : Ω → ℝ),
    A.IsHermitian → randomSA μ X →
    (∀ᵐ ω ∂μ, belowPSD ((X ω)^2) (A^2)) → signLaw μ ε → IndepFun ε X μ →
    ∀ θ : ℝ, ∀ᵐ ω ∂μ,
      belowPSD (mlog (condExp (MeasurableSpace.comap X inferInstance) μ
        (fun x => mexp ((2 * ε x * θ) • X x)) ω)) ((2 * θ^2) • A^2)

end Audit.A10885
