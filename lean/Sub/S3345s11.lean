import Mathlib
import Audit.A3345
import Audit.A3345s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s11

open Audit.A3345 Audit.A3345s11 Filter Finset
open scoped Topology LaurentSeries PowerSeries WithZero

private theorem boxCount (n : ℕ) :
    (leftCoeff n : ℤ) = (Nat.card (jacSquareReps n) : ℤ) := by
  let I := Icc (-(n : ℤ)) (n : ℤ)
  let box := I ×ˢ (I ×ˢ (I ×ˢ I))
  let good := fun t : ℤ × ℤ × ℤ × ℤ =>
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (n : ℤ)
  let B := box.filter good
  have bound (x : jacSquareReps n) (i : Fin 4) : x.1 i ∈ I := by
    have b := jacAllRepsBound n x i
    exact mem_Icc.mpr (by omega)
  let fw : jacSquareReps n → B := fun x =>
    ⟨(x.val 0,x.val 1,x.val 2,x.val 3), mem_filter.mpr
      ⟨mem_product.mpr ⟨bound x 0,mem_product.mpr ⟨bound x 1,mem_product.mpr
        ⟨bound x 2,bound x 3⟩⟩⟩,by simpa only [Fin.sum_univ_four] using x.property⟩⟩
  let bw : B → jacSquareReps n := fun x =>
    ⟨![x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2], by
      rw [Fin.sum_univ_four]
      exact (mem_filter.mp x.2).2⟩
  have left : Function.LeftInverse bw fw := by
    intro x
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have right : Function.RightInverse bw fw := by intro x; rfl
  rw [Nat.card_congr (show jacSquareReps n ≃ B from ⟨fw,bw,left,right⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  change _ = ((box.filter good).card : ℤ)
  rw [← Finset.sum_boole]
  simp only [box,sum_product, I, good,leftCoeff]

private theorem thetaCoeffAt (N n : ℕ) (hn : n ≤ N) :
    ((jacLaurent (jacThetaUnsigned N)) ^ 4).coeff (n : ℤ) = (leftCoeff n : ℚ) := by
  rw [jacRepsCoeff N n hn,boxCount]
  norm_cast

private theorem lambertCoeffAt (N n : ℕ) (hn : n ≤ N) :
    (jacLaurent (jacLambertUnsigned N)).coeff (n : ℤ) = (rightCoeff n : ℚ) := by
  have v : jacLambertUnsigned N = 1 + ∑ k ∈ range N, jacLambertSummand (k+1) := rfl
  rw [v,map_add,map_one,map_sum,HahnSeries.coeff_add,HahnSeries.coeff_sum,
    HahnSeries.coeff_one, jacSumPositive N (fun k => (jacLaurent (jacLambertSummand k)).coeff (n : ℤ))]
  have cmp (k) (hk : k ∈ Icc 1 N) :
      (jacLaurent (jacLambertSummand k)).coeff (n : ℤ) = 8 * (rightTermCoeff k n : ℚ) := by
    rw [jacLambertSummandCoeff k n (mem_Icc.mp hk).1, rightTermCoeff]
    split <;> simp [← Int.natCast_ediv]
  have sub : Icc 1 n ⊆ Icc 1 N :=
    fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans hn⟩
  have cut : ∑ k ∈ Icc 1 N, (rightTermCoeff k n : ℚ) =
      ∑ k ∈ Icc 1 n, (rightTermCoeff k n : ℚ) := by
    symm
    apply Finset.sum_subset sub
    intro k hk out
    have lt : n < k := lt_of_not_ge fun e => out (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,e⟩)
    simp [rightTermCoeff,Nat.div_eq_of_lt lt]
  rw [sum_congr rfl cmp,← Finset.mul_sum,cut]
  simp [rightCoeff,Int.cast_sum]

private theorem compareAtLimit (h : Audit.A3345.claim_11) : Audit.A3345s11.claim_1 := by
  obtain ⟨θ,L,t,l,rfl⟩ := h
  intro n
  have lt := jacCoeffEventually (t.pow 4) (n : ℤ)
  have lr := jacCoeffEventually l (n : ℤ)
  obtain ⟨N,h₁,h₂,large⟩ := (lt.and (lr.and (eventually_ge_atTop n))).exists
  have eq : (leftCoeff n : ℚ) = (rightCoeff n : ℚ) := by
    rw [← thetaCoeffAt N n large, ← lambertCoeffAt N n large]
    exact h₁.trans h₂.symm
  exact_mod_cast eq

private theorem ultra : NonarchimedeanAddGroup (LaurentSeries ℚ) := by
  refine ⟨?_⟩
  intro U h
  obtain ⟨γ,sub⟩ := Valued.mem_nhds_zero.mp h
  let A : AddSubgroup (LaurentSeries ℚ) :=
    { carrier := {x | jacV.restrict x < γ.1}
      zero_mem' := by
        change jacV.restrict 0 < γ.1
        rw [map_zero]
        exact Units.zero_lt _
      add_mem' := by
        intro x y hx hy
        exact lt_of_le_of_lt (jacV.restrict.map_add x y) (max_lt hx hy)
      neg_mem' := by
        intro x hx
        change jacV.restrict (-x) < _
        rw [jacV.restrict.map_neg]
        exact hx }
  exact ⟨⟨A,Valued.isOpen_ball _ γ.1⟩,sub⟩

private theorem limits :
    (∃ θ, Tendsto (fun n => jacLaurent (jacThetaUnsigned n)) atTop (𝓝 θ)) ∧
    (∃ L, Tendsto (fun n => jacLaurent (jacLambertUnsigned n)) atTop (𝓝 L)) := by
  haveI := ultra
  let X := jacLaurent jacQ
  have small : Valued.v X < 1 := jacV_small
  have p := (Valued.tendsto_zero_pow_of_v_lt_one small).comp (tendsto_add_atTop_nat 1)
  have p' := (Valued.tendsto_zero_pow_of_v_lt_one small).comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 1))
  have neg : Valued.v (-X) < 1 := by rw [Valuation.map_neg]; exact small
  have q := (Valued.tendsto_zero_pow_of_v_lt_one neg).comp (tendsto_add_atTop_nat 1)
  have summ (f : ℕ → LaurentSeries ℚ) (h : Tendsto f atTop (𝓝 0)) : Summable f :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f).mpr
      (by rwa [Nat.cofinite_eq_atTop])
  constructor
  · have t : Summable (fun k : ℕ => jacLaurent (2 * jacQ ^ ((k + 1) ^ 2))) := by
      apply summ
      simp only [map_mul,map_pow]
      simpa only [Function.comp_def, mul_zero] using p'.const_mul (jacLaurent 2)
    refine ⟨1 + ∑' k : ℕ, jacLaurent (2 * jacQ ^ ((k + 1) ^ 2)),?_⟩
    simpa only [jacThetaUnsigned,map_add,map_one,map_sum] using
      t.tendsto_sum_tsum_nat.const_add (1 : LaurentSeries ℚ)
  · have t : Summable (fun k : ℕ => jacLaurent (8 * jacQ ^ (k+1) / (1 + (-jacQ) ^ (k+1)) ^ 2)) := by
      apply summ
      simp only [map_div₀,map_mul,map_pow,map_add,map_one,map_neg]
      have u := (p.const_mul (jacLaurent 8)).div ((q.const_add 1).pow 2) (by simp)
      simpa only [Function.comp_def,Pi.div_def,X,mul_zero,zero_div] using u
    refine ⟨1 + ∑' k : ℕ, jacLaurent (8 * jacQ ^ (k+1) / (1 + (-jacQ) ^ (k+1)) ^ 2),?_⟩
    simpa only [jacLambertUnsigned,map_add,map_one,map_sum] using
      t.tendsto_sum_tsum_nat.const_add (1 : LaurentSeries ℚ)

private theorem noNegative (n : ℤ) (hn : n < 0) (N : ℕ) :
    ((jacLaurent (jacThetaUnsigned N)) ^ 4).coeff n =
      (jacLaurent (jacLambertUnsigned N)).coeff n := by
  let toLS := HahnSeries.ofPowerSeries ℤ ℚ
  have zero (f : LaurentSeries ℚ) (p : PowerSeries ℚ) (h : toLS p = f) : f.coeff n = 0 := by
    apply LaurentSeries.coeff_zero_of_lt_valuation ℚ _ hn
    rw [neg_zero,WithZero.exp_zero]
    exact (LaurentSeries.val_le_one_iff_eq_coe ℚ f).mpr ⟨p,h⟩
  have hx : toLS PowerSeries.X = jacLaurent jacQ := by
    rw [jacLaurent_X]
    exact HahnSeries.ofPowerSeries_X
  trans 0
  · apply zero _ ((1 + ∑ k ∈ range N, 2 * PowerSeries.X ^ ((k+1)^2)) ^ 4)
    simp only [jacThetaUnsigned,map_pow,map_add,map_one,map_sum,map_mul,map_ofNat,hx]
  · symm
    apply zero _ (1 + ∑ k ∈ range N, PowerSeries.C (8 * (-1) ^ (k+1) : ℚ) * jacSigSubst (k+1))
    have v : jacLambertUnsigned N = 1 + ∑ k ∈ range N, jacLambertSummand (k+1) := rfl
    rw [v,map_add,map_one,map_sum,map_add,map_one,map_sum]
    exact congrArg (1 + ·) (sum_congr rfl fun k _ => (jacLambertSubst (k+1) (by omega)).symm)

private theorem fromCoeffs (h : Audit.A3345s11.claim_1) : Audit.A3345.claim_11 := by
  obtain ⟨⟨θ,t⟩,⟨L,l⟩⟩ := limits
  refine ⟨θ,L,t,l,HahnSeries.ext ?_⟩
  funext n
  have lt := jacCoeffEventually (t.pow 4) n
  have lr := jacCoeffEventually l n
  obtain ⟨N,h₁,h₂,large⟩ := (lt.and (lr.and (eventually_ge_atTop n.toNat))).exists
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  change ((jacLaurent (jacThetaUnsigned N)) ^ 4).coeff n =
    (jacLaurent (jacLambertUnsigned N)).coeff n
  by_cases hn : n < 0
  · exact noNegative n hn N
  · have e : n = ↑n.toNat := (Int.toNat_of_nonneg (le_of_not_gt hn)).symm
    rw [e, thetaCoeffAt _ _ large, lambertCoeffAt _ _ large,h]

theorem solution : Audit.A3345.claim_11 ↔ Audit.A3345s11.claim_1 := by
  constructor
  · exact fun h => compareAtLimit h
  · exact fun h => fromCoeffs h

end Sub.S3345s11
