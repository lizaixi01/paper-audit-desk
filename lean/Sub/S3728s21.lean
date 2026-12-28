import Mathlib
import Audit.A3728
import Audit.A3728s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s21

open Audit.A3728 Audit.A3728s21
private theorem mean_grad {N d : ℕ} (p : FedWeights (Fin N)) (F : Fin N → ClientVector d → ℝ)
    (w : ClientVector d) (h : ∀ i, DifferentiableAt ℝ (F i) w) :
    HasGradientAt (globalObjective F p.weight) (fedMean p (fun i => gradient (F i) w)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let f := fun i => p.weight i • F i
  let g := fun i => p.weight i • (InnerProductSpace.toDual ℝ (ClientVector d) (gradient (F i) w))
  have eq : globalObjective F p.weight = ∑ i, f i := by
    funext x
    simp only [globalObjective,Finset.sum_apply,f,Pi.smul_apply,smul_eq_mul]
  have ed : InnerProductSpace.toDual ℝ (ClientVector d) (fedMean p (fun i => gradient (F i) w)) =
      ∑ i, g i := by
    ext x
    simp only [fedMean,InnerProductSpace.toDual_apply_apply,sum_inner,real_inner_smul_left,g,
      sum_apply,smul_apply,smul_eq_mul]
  rw [eq,ed]
  apply HasFDerivAt.sum
  intro i _
  exact (hasGradientAt_iff_hasFDerivAt.mp (h i).hasGradientAt).const_smul (p.weight i)


variable {N d : ℕ}

private theorem data (p : FedWeights (Fin N)) (F : Fin N → ClientVector d → ℝ)
    (w : ClientVector d) (v : Fin N → ClientVector d)
    (h : ∀ i, HasGradientAt (F i) (v i) w) :
    DifferentiableAtAll F p.weight w ∧
    globalGradientNormSq F p.weight w = ‖fedMean p v‖ ^ 2 ∧
    varianceAt F p.weight w = fedVariance p v ∧
    (0 < ‖fedMean p v‖ ^ 2 →
      fedBValue p v = some (localDissimilarity F p.weight w)) := by
  have hd (i) := (hasGradientAt_iff_hasFDerivAt.mp (h i)).differentiableAt
  have hg := mean_grad p F w hd
  have h₁ : globalGradient F p.weight w = fedMean p v := by
    rw [globalGradient,hg.gradient]
    simp only [fun i => (h i).gradient]
  have h₂ : globalGradientNormSq F p.weight w = ‖fedMean p v‖^2 := by
    rw [globalGradientNormSq,h₁]
  have h₃ : meanLocalGradientNormSq F p.weight w = fedSquare p v := by
    unfold meanLocalGradientNormSq localGradient
    simp only [fun i => (h i).gradient]
    rfl
  refine ⟨⟨(hasGradientAt_iff_hasFDerivAt.mp hg).differentiableAt,hd⟩,h₂,?_,?_⟩
  · unfold varianceAt localGradient
    simp only [h₁,fun i => (h i).gradient]
    rfl
  · intro hpos
    have hne : ‖fedMean p v‖ ≠ 0 := by intro he;rw [he] at hpos;norm_num at hpos
    unfold localDissimilarity fedBValue
    rw [h₂,h₃]
    split <;> simp_all only [hpos.ne', ↓reduceIte]

private theorem value {p : FedWeights (Fin N)} {v : Fin N → ClientVector d}
    {B a : ℝ} (he : fedBValue p v = some a) :
    (∃ b, fedBValue p v = some b ∧ b ≤ B) ↔ a ≤ B := by simp [he]

private theorem point (h : Audit.A3728.claim_21) (p : FedWeights (Fin N))
    (v : Fin N → ClientVector d) (ε σ a : ℝ) (hp : 0 < ε)
    (hv : fedVariance p v ≤ σ^2) (hm : ε < ‖fedMean p v‖ ^ 2)
    (he : fedBValue p v = some a) : a ≤ Real.sqrt (1 + σ^2/ε) := by
  let G := fun i (x : ClientVector d) => innerSL ℝ (v i) x
  let g := fun i (_ : ClientVector d) => v i
  have hg : ∀ i, fedGradient (G i) (g i) :=
    fun _ _ => ContinuousLinearMap.hasFDerivAt _
  have hb : fedBounded p g ε := ⟨hp,a,fun _ _ => ⟨a,he,le_rfl⟩⟩
  obtain ⟨B,_,hb',hr⟩ := h N d p G g ε σ hg hp hb (fun _ => hv)
  exact ((value he).mp (hr 0 hm)).trans hb'

theorem solution : Audit.A3728.claim_21 ↔ Audit.A3728s21.claim_1 := by
  constructor
  · intro h m l F P ε σ hp hb hv
    let p : FedWeights (Fin m) := ⟨P,hp.1,hp.2⟩
    refine ⟨Real.sqrt (1+σ^2/ε),?_,le_rfl⟩
    intro w hd hgt
    let v := fun i => gradient (F i) w
    obtain ⟨_,hm,hv',he⟩ := data p F w v (fun i => (hd.2 i).hasGradientAt)
    have hpos : ε < ‖fedMean p v‖^2 := lt_of_lt_of_eq hgt hm
    exact point h p v ε σ _ hb.1 (hv' ▸ hv w hd) hpos (he (hb.1.trans hpos))
  · intro h m l p F g ε σ hg hp hb hv
    have cert (w : ClientVector l) :=
      data p F w (fun i => g i w) (fun i => hasGradientAt_iff_hasFDerivAt.mpr (hg i w))
    have hd : BoundedDissimilarity F p.weight ε := by
      obtain ⟨B,hB⟩ := hb.2
      refine ⟨hp,B,?_⟩
      intro w _ hm
      obtain ⟨_,h₁,_,h₂⟩ := cert w
      rw [h₁] at hm
      exact (value (h₂ (hp.trans hm))).mp (hB w hm)
    have hvar : BoundedVariance F p.weight σ := by
      intro w _
      rw [(cert w).2.2.1]
      exact hv w
    obtain ⟨B,hB,hc⟩ := h m l F p.weight ε σ ⟨p.nonnegative,p.total⟩ hd hvar
    refine ⟨Real.sqrt (1+σ^2/ε),Real.sqrt_nonneg _,le_rfl,?_⟩
    intro w hm
    obtain ⟨hd',h₁,_,he⟩ := cert w
    exact (value (he (hp.trans hm))).mpr ((hB w hd' (h₁.symm ▸ hm)).trans hc)

end Sub.S3728s21
