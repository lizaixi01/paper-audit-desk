import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable def modBesselZero (x : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..Real.pi, Real.exp (x * Real.cos u)) / Real.pi

noncomputable def besselZero (x : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..Real.pi, Real.cos (x * Real.sin u)) / Real.pi

noncomputable def marcum (a b : ℝ) : ℝ :=
  1 - ∫ x in (0:ℝ)..b, x * Real.exp (-(x^2+a^2)/2) * modBesselZero (a*x)

abbrev Samples (N : ℕ) := Fin N × Bool → ℝ

noncomputable def sourceLaw (N : ℕ) : Measure (Samples N) :=
  Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 (1/2))

noncomputable def portCorr (n : ℕ) (W : ℝ) (i : Fin n) : ℝ :=
  besselZero (2*Real.pi*((i.val : ℝ)+1)*W/n)

noncomputable def channelAmp {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ)
    (z : Samples (n+1)) (k : Fin (n+1)) : ℝ :=
  let component := fun b : Bool =>
    Fin.cases (motive := fun _ => ℝ) (z (0,b))
      (fun i => Real.sqrt (1 - μ i ^ 2) * z (i.succ,b) + μ i * z (0,b)) k
  σ * Real.sqrt ((component false)^2 + (component true)^2)

noncomputable def ampLaw {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ) :
    Measure (Fin (n+1) → ℝ) := (sourceLaw (n+1)).map (channelAmp σ μ)

noncomputable def riceDensity (σ m u r : ℝ) : ℝ :=
  let v := σ^2*(1-m^2)
  (2*r/v) * Real.exp (-(r^2+m^2*u^2)/v) * modBesselZero (2*m*u*r/v)

noncomputable def jointCdf {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ) (r : Fin (n+1) → ℝ) : ℝ :=
  (ampLaw σ μ).real {x | ∀ k, x k < r k}

-- [REPAIR] 完全相关时给定参考端口功率，另一端口幅度也已确定，直接用严格事件的指示函数。
noncomputable def condBelow (m t r : ℝ) : ℝ :=
  if m^2 = 1 then (if Real.sqrt t < r then 1 else 0)
  else 1 - marcum (Real.sqrt (2*m^2/(1-m^2)) * Real.sqrt t) (Real.sqrt (2/(1-m^2))*r)

noncomputable def outage {n : ℕ} (σ Θ γ : ℝ) (μ : Fin n → ℝ) : ℝ :=
  (ampLaw σ μ).real {x | ∀ k, (x k)^2 * Θ < γ}

noncomputable def outageIntegral {n : ℕ} (μ : Fin n → ℝ) (q : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..q, Real.exp (-t) * ∏ i, condBelow (μ i) t (Real.sqrt q)

noncomputable def mrcOut (L : ℕ) (q : ℝ) : ℝ :=
  (sourceLaw L).real {z | (∑ i : Fin L, ((z (i,false))^2 + (z (i,true))^2)) < q}

noncomputable def appShape (m X x : ℝ) : ℝ :=
  X / ((X - m*x) * Real.sqrt (1 + (4*m*X/(1-m^2))*x))

noncomputable def rhoF (κ : ℝ) : ℝ :=
  Real.exp (1/(Real.pi*(κ-1)+2)) / (2*κ) *
    Real.sqrt ((κ-1)*(Real.pi*(κ-1)+2)/Real.pi)

noncomputable def upperFactor (κ m q : ℝ) : ℝ :=
  1 - rhoF κ / Real.sqrt |m| * Real.exp (-(κ/(1-m^2))*q)

-- [REPAIR] 密度要求 σ 为正、各非参考端口的相关系数绝对值小于一。完全相关时联合分布退化，没有该维数的勒贝格密度。
-- [REPAIR] 孔径按长度非负，密度在非负正交象限外补零。
def claim_1 : Prop :=
  ∀ (n : ℕ) (W σ : ℝ), 0 ≤ W → 0 < σ →
    let μ := portCorr n W
    (∀ i, (μ i)^2 < 1) →
    ampLaw σ μ = (volume : Measure (Fin (n+1) → ℝ)).withDensity (fun r =>
      if ∀ k, 0 ≤ r k then
        ENNReal.ofReal (riceDensity σ 0 (r 0) (r 0) *
          ∏ i, riceDensity σ (μ i) (r 0) (r i.succ)) else 0)

-- [REPAIR] 密度要求 σ 为正、各非参考端口的相关系数绝对值小于一。完全相关时联合分布退化，没有该维数的勒贝格密度。
-- [REPAIR] 孔径按长度非负，密度在非负象限外补零。
def claim_2 : Prop :=
  ∀ (W σ : ℝ), 0 ≤ W → 0 < σ →
    let m := portCorr 1 W 0
    m^2 < 1 →
    ampLaw σ (portCorr 1 W) = (volume : Measure (Fin 2 → ℝ)).withDensity (fun r =>
      if 0 ≤ r 0 ∧ 0 ≤ r 1 then ENNReal.ofReal
        ((4*r 0*r 1/(σ^4*(1-m^2))) * Real.exp (-(r 0)^2/σ^2) *
          Real.exp (-((r 1)^2 + m^2*(r 0)^2)/(σ^2*(1-m^2))) *
          modBesselZero (2*m*r 0*r 1/(σ^2*(1-m^2)))) else 0)

-- [REPAIR] 按物理量定义取正信道尺度、非负孔径和非负幅度门限。
-- [REPAIR] 完全相关端口按给定参考幅度后的确定事件计算，以保留退化情形并避开除零。
def claim_3 : Prop :=
  ∀ (n : ℕ) (W σ : ℝ) (r : Fin (n+1) → ℝ),
    0 ≤ W → 0 < σ → (∀ k, 0 ≤ r k) →
    let μ := portCorr n W
    jointCdf σ μ r = ∫ t in (0:ℝ)..((r 0)^2/σ^2),
      Real.exp (-t) * ∏ i, condBelow (μ i) t (r i.succ / σ)

-- [REPAIR] 按信噪比定义取正 σ 和正 Θ，非负阈值，保留零阈值。
-- [REPAIR] 完全相关端口按给定参考幅度后的确定事件计算，以保留退化情形并避开除零。
-- [REPAIR] 孔径为长度，允许为零。
def claim_4 : Prop :=
  ∀ (n : ℕ) (W σ Θ γ : ℝ), 0 ≤ W → 0 < σ → 0 < Θ → 0 ≤ γ →
    outage σ Θ γ (portCorr n W) = outageIntegral (portCorr n W) (γ/(σ^2*Θ))

-- [REPAIR] 按信噪比定义取正 σ 和正 Θ，非负阈值，保留零阈值。
-- [REPAIR] 孔径非负，完全相关时按正文第260行的单端口公式延拓。
def claim_5 : Prop :=
  ∀ (W σ Θ γ : ℝ), 0 ≤ W → 0 < σ → 0 < Θ → 0 ≤ γ →
    let q := γ/(σ^2*Θ)
    let m := portCorr 1 W 0
    outage σ Θ γ (portCorr 1 W) =
      if m^2 = 1 then 1 - Real.exp (-q)
      else
        let a := Real.sqrt (2/(1-m^2))*Real.sqrt q
        let b := Real.sqrt (2*m^2/(1-m^2))*Real.sqrt q
        1 - Real.exp (-q) - Real.exp (-q) * (marcum a b - marcum b a)

def claim_6 : Prop :=
  Tendsto (fun a : ℝ => marcum a a) atTop (𝓝 (1/2 : ℝ))

-- [REPAIR] 按信噪比定义取正 σ 和正 Θ，非负阈值，保留零阈值。
-- [REPAIR] 完全相关端口按给定参考幅度后的确定事件计算，以保留退化情形并避开除零。
-- [REPAIR] 孔径非负，按证明展开最后因子的读法，比较时原有端口不重新等距铺设。
def claim_7 : Prop :=
  ∀ (n : ℕ) (W σ Θ γ : ℝ), 0 ≤ W → 0 < σ → 0 < Θ → 0 ≤ γ →
    let μ := portCorr (n+1) W
    let q := γ / (σ^2*Θ)
    let old := fun i : Fin n => μ i.castSucc
    outage σ Θ γ old - outage σ Θ γ μ =
      ∫ t in (0:ℝ)..q, Real.exp (-t) *
        (1 - condBelow (μ (Fin.last n)) t (Real.sqrt q)) *
        ∏ i, condBelow (old i) t (Real.sqrt q)

-- [REPAIR] 天线数为正整数，平均信噪比为正，信噪比门限非负。按独立瑞利衰落的最大比合并定义取各路信噪比之和。
def claim_8 : Prop :=
  ∀ (L : ℕ) [NeZero L] (γ Γ : ℝ), 0 ≤ γ → 0 < Γ →
    let q := γ/Γ
    mrcOut L q = 1 - Real.exp (-q) *
      ∑ k ∈ Finset.range L, q^k / (k.factorial : ℝ)

-- [REPAIR] 按信噪比定义取正 σ 和正 Θ，非负阈值，保留零阈值。
-- [REPAIR] 孔径按长度非负，随端口数重新计算第145行的相关系数。
def claim_9 : Prop :=
  ∀ (W σ Θ γ : ℝ), 0 ≤ W → 0 < σ → 0 < Θ → 0 ≤ γ →
    (∀ n : ℕ, ∀ i : Fin n, |portCorr n W i| ≠ 1) →
    Tendsto (fun n : ℕ => outage σ Θ γ (portCorr n W)) atTop (𝓝 0)

-- [REPAIR] 按定理7脚注只使用严格为正的乘积因子。按分母和对数的定义域取正的信噪比、正天线数和非零且不完全相关的系数。
-- [REPAIR] 按第143行允许自由选择相关参数，覆盖第145行的等距配置和推论6的同质配置。
def claim_10 : Prop :=
  ∀ (n L : ℕ) [NeZero n] [NeZero L] (μ : Fin n → ℝ) (γ Γ κ : ℝ),
    0 < γ → 0 < Γ → 1 < κ → 0 < rhoF κ → rhoF κ < 1/2 →
    let q := γ/Γ
    (∀ i, 0 < |μ i| ∧ |μ i| < 1 ∧ 0 < upperFactor κ (μ i) q) →
    (∏ i, upperFactor κ (μ i) q) < mrcOut L q / (1 - Real.exp (-q)) →
    outageIntegral μ q < mrcOut L q

-- [REPAIR] 按定理7脚注只使用严格为正的乘积因子。按分母和对数的定义域取正的信噪比、正天线数和非零且不完全相关的系数。
-- [REPAIR] 按推论6采用第143行允许的独立设定相关参数，绝对值相同而符号可以不同。
def claim_11 : Prop :=
  ∀ (n L : ℕ) [NeZero n] [NeZero L] (μ : Fin n → ℝ) (m γ Γ κ : ℝ),
    0 < γ → 0 < Γ → 1 < κ → 0 < rhoF κ → rhoF κ < 1/2 →
    0 < m → m < 1 → (∀ i, |μ i| = m) →
    let q := γ/Γ
    0 < upperFactor κ m q →
    (n : ℝ)+1 > Real.log (mrcOut L q / (1 - Real.exp (-q))) /
      Real.log (upperFactor κ m q) + 1 →
    outageIntegral μ q < mrcOut L q

-- [REPAIR] 按附录 C 第486行的代入和平方根、Marcum 函数的常规参数域，显式取 a、b、c 非负，保留零值。
def claim_12 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    (∫ t in (0:ℝ)..c, Real.exp (-t) * marcum (a*Real.sqrt t) b) =
      Real.exp (-(b^2)/(a^2+2)) *
        marcum (Real.sqrt (c*(a^2+2))) (a*b/Real.sqrt (a^2+2)) -
      Real.exp (-c) * marcum (a*Real.sqrt c) b

-- [REPAIR] 保留 m=0 的常数情形，此时单调性按非严格理解。m>0 时按导数符号给出严格分段单调性。
def claim_13 : Prop :=
  ∀ m X : ℝ, 0 ≤ m → m < 1 → Real.sqrt ((1-m^2)/2) < X →
    let f := appShape m X
    (∀ x ∈ Set.Icc 0 X, 0 < f x) ∧
    (∃ c ∈ Set.Ioc 0 X, AntitoneOn f (Set.Icc 0 c) ∧ MonotoneOn f (Set.Icc c X) ∧
      (0 < m → StrictAntiOn f (Set.Icc 0 c) ∧ StrictMonoOn f (Set.Icc c X))) ∧
    (∀ x ∈ Set.Icc 0 X, f x ≤ max (f 0) (f X)) ∧
    f 0 = 1 ∧ f X = 1 / ((1-m)*Real.sqrt (1 + 4*m*X^2/(1-m^2))) ∧
    HasDerivAt f (-(m/(1-m^2))*(2*X-(1-m^2)/X)) 0

end Audit.A10907
