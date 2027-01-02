import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11539s1

open scoped BigOperators ENNReal

noncomputable def empiricalMean {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (n : ℝ)) • ∑ i : Fin n, X i

def InUnitBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖x‖ ≤ 1

def AllInUnitBall {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n, InUnitBall (X i)

-- [REPAIR] IMPLICIT_GUARD: 显式规定独立协议随机源为概率测度空间且编码输出满足无前缀歧义自定界条件与可测性以忠实刻画期望传输比特数与均方误差
structure IndepProtocol (n d : ℕ) where
  PubRand : Type
  instMeasPub : MeasurableSpace PubRand
  muPub : MeasureTheory.Measure PubRand
  isProbPub : MeasureTheory.IsProbabilityMeasure muPub
  PrivRand : Fin n → Type
  instMeasPriv : ∀ i, MeasurableSpace (PrivRand i)
  muPriv : ∀ i, MeasureTheory.Measure (PrivRand i)
  isProbPriv : ∀ i, MeasureTheory.IsProbabilityMeasure (muPriv i)
  SrvRand : Type
  instMeasSrv : MeasurableSpace SrvRand
  muSrv : MeasureTheory.Measure SrvRand
  isProbSrv : MeasureTheory.IsProbabilityMeasure muSrv
  encode : (i : Fin n) → EuclideanSpace ℝ (Fin d) → PubRand → PrivRand i → List Bool
  decode : PubRand → SrvRand → (Fin n → List Bool) → EuclideanSpace ℝ (Fin d)
  selfDelimiting : ∀ (i : Fin n) (u : PubRand) (v : PrivRand i)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)),
    InUnitBall x₁ → InUnitBall x₂ →
    List.IsPrefix (encode i x₁ u v) (encode i x₂ u v) →
    encode i x₁ u v = encode i x₂ u v
  meas_len : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
    @Measurable (PubRand × PrivRand i) ℕ
      (@Prod.instMeasurableSpace PubRand (PrivRand i) instMeasPub (instMeasPriv i))
      ⊤
      (fun uv => (encode i x uv.1 uv.2).length)
  meas_err : ∀ (X : Fin n → EuclideanSpace ℝ (Fin d)),
    @Measurable (PubRand × SrvRand × (∀ i : Fin n, PrivRand i)) ℝ≥0∞
      (@Prod.instMeasurableSpace PubRand (SrvRand × (∀ i : Fin n, PrivRand i))
        instMeasPub
        (@Prod.instMeasurableSpace SrvRand (∀ i : Fin n, PrivRand i)
          instMeasSrv
          (@MeasurableSpace.pi (Fin n) PrivRand instMeasPriv)))
      inferInstance
      (fun ω => ENNReal.ofReal
        (‖decode ω.1 ω.2.1 (fun i => encode i (X i) ω.1 (ω.2.2 i)) - empiricalMean X‖ ^ 2))

noncomputable def clientCommCost {n d : ℕ} (π : IndepProtocol n d) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  let _ : MeasurableSpace π.PubRand := π.instMeasPub
  let _ : MeasurableSpace (π.PrivRand i) := π.instMeasPriv i
  ∫⁻ uv : π.PubRand × π.PrivRand i,
    ((π.encode i x uv.1 uv.2).length : ℝ≥0∞) ∂(π.muPub.prod (π.muPriv i))

noncomputable def totalCommCost {n d : ℕ} (π : IndepProtocol n d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑ i : Fin n, clientCommCost π i (X i)

noncomputable def protocolMSE {n d : ℕ} (π : IndepProtocol n d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  let _ : MeasurableSpace π.PubRand := π.instMeasPub
  let _ : MeasurableSpace π.SrvRand := π.instMeasSrv
  let _ : ∀ i, MeasurableSpace (π.PrivRand i) := π.instMeasPriv
  let μ := π.muPub.prod (π.muSrv.prod (MeasureTheory.Measure.pi π.muPriv))
  ∫⁻ ω : π.PubRand × π.SrvRand × (∀ i : Fin n, π.PrivRand i),
    ENNReal.ofReal
      (‖π.decode ω.1 ω.2.1 (fun i => π.encode i (X i) ω.1 (ω.2.2 i)) - empiricalMean X‖ ^ 2) ∂μ

noncomputable def worstCaseMSE {n d : ℕ} (π : IndepProtocol n d) : ℝ≥0∞ :=
  ⨆ (X : {X : Fin n → EuclideanSpace ℝ (Fin d) // AllInUnitBall X}), protocolMSE π X.1

def HasCommBudget {n d : ℕ} (π : IndepProtocol n d) (c : ℝ) : Prop :=
  ∀ X : Fin n → EuclideanSpace ℝ (Fin d), AllInUnitBall X → totalCommCost π X ≤ ENNReal.ofReal c

noncomputable def minimaxMSE (n d : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ⨅ (π : {π : IndepProtocol n d // HasCommBudget π c}), worstCaseMSE π.1

-- [REPAIR] IMPLICIT_GUARD: 补充隐含正性条件 0 < t 与 0 < d 与 0 < c 以防止除零默认值陷阱及 t 非正导致的空真退化
def claim_1 : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n d : ℕ) (c : ℝ),
        0 < d →
        1 / t ≤ (n : ℝ) →
        0 < c →
        c ≤ (n : ℝ) * (d : ℝ) * t →
        ENNReal.ofReal (c₁ * min 1 ((d : ℝ) / c)) ≤ minimaxMSE n d c ∧
        minimaxMSE n d c ≤ ENNReal.ofReal (c₂ * min 1 ((d : ℝ) / c))

end Audit.A11539s1
