import Mathlib
import Audit.A3345
import Audit.A3345s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s10

open Audit.A3345 Audit.A3345s10 Filter Finset
open scoped Topology LaurentSeries PowerSeries WithZero

private noncomputable def packSeries (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (a n : ℚ))

private theorem coeffPack (a : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (packSeries a) = (a n : ℚ) := PowerSeries.coeff_mk n _

private theorem asProduct (a b : ℕ → ℤ) :
    packSeries (psMul a b) = packSeries a * packSeries b := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (packSeries a) * PowerSeries.coeff j (packSeries b))]
  simp [coeffPack,psMul]

private theorem factorInverse (j : ℕ) (hj : 0 < j) :
    packSeries (psFactorInv j) * (1 + PowerSeries.X ^ j) = 1 - PowerSeries.X ^ j := by
  ext n
  rw [mul_add,mul_one,map_add,map_sub,PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow,PowerSeries.coeff_one]
  rcases lt_trichotomy n j with lt | rfl | gt
  · have nd : n ≠ 0 → ¬ j ∣ n := fun hn hd =>
      lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    by_cases e : n = 0
    · simp [coeffPack,psFactorInv,lt.not_ge,lt.ne,e,hj.ne,hj.ne']
    · simp [coeffPack,psFactorInv,nd e, e, lt.ne, lt.not_ge]
  · simp [coeffPack,psFactorInv,hj.ne',Nat.div_self hj] <;> norm_num
  · have div : n / j = (n-j)/j + 1 := by
      simpa only [Nat.sub_add_cancel gt.le] using Nat.add_div_right (n-j) hj
    have dv := Nat.dvd_sub_iff_left gt.le (dvd_refl j)
    have nz := Nat.sub_pos_of_lt gt
    simp only [if_pos gt.le, if_neg gt.ne',if_neg (hj.trans gt).ne', coeffPack,
      psFactorInv, if_neg nz.ne',dv]
    split
    · rw [div,pow_succ]
      push_cast
      ring
    · simp

private theorem stable (n N : ℕ) (le : n ≤ N) :
    PowerSeries.coeff n (packSeries (HInvSeries N)) = (HInfinityInv n : ℚ) := by
  induction N,le using Nat.le_induction with
  | base => exact coeffPack _ _
  | succ k hk ih =>
    let a := packSeries (HInvSeries k)
    let b := packSeries (psFactorInv (k+1))
    have e : HInvSeries (k + 1) = psMul (HInvSeries k) (psFactorInv (k+1)) := rfl
    rw [e,asProduct,← ih]
    have q : a * b * (1 + PowerSeries.X ^ (k+1)) = a * (1 - PowerSeries.X ^ (k+1)) := by
      rw [mul_assoc,factorInverse (k+1) (by omega)]
    have key := congrArg (PowerSeries.coeff n) q
    rw [mul_add,mul_one,mul_sub,mul_one,map_add,map_sub,
      PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_mul_X_pow',
      if_neg (by omega : ¬k+1 ≤ n),if_neg (by omega : ¬k+1 ≤ n),add_zero,sub_zero] at key
    exact key

private theorem powerToLaurent (N : ℕ) :
    HahnSeries.ofPowerSeries ℤ ℚ (packSeries (HInvSeries N)) = (jacLaurent (jacH N))⁻¹ := by
  let ps := HahnSeries.ofPowerSeries ℤ ℚ
  have hx : ps PowerSeries.X = jacLaurent jacQ := by
    rw [jacLaurent_X]; exact HahnSeries.ofPowerSeries_X
  induction N with
  | zero =>
    have b : packSeries (HInvSeries 0) = 1 := by
      ext n
      rw [coeffPack,PowerSeries.coeff_one]
      change (psOne n : ℚ) = _
      simp [psOne]
    simp [b,jacH]
  | succ N ih =>
    have e : HInvSeries (N+1) = psMul (HInvSeries N) (psFactorInv (N+1)) := rfl
    have d := congrArg ps (factorInverse (N+1) (by omega))
    simp only [map_mul,map_add,map_sub,map_pow,map_one,hx] at d
    have nz : (1 + (jacLaurent jacQ) ^ (N+1)) ≠ 0 := by
      rw [← map_pow, ← map_one jacLaurent, ← map_add]
      exact (map_ne_zero jacLaurent).mpr (jac_plus _)
    rw [e,asProduct,map_mul,ih,jacH_succ,map_mul,map_div₀,map_add,map_sub,map_one,
        map_pow,mul_inv,inv_div]
    exact congrArg _ ((eq_div_iff nz).mpr d)

private noncomputable def thetaPol (N : ℕ) : PowerSeries ℚ :=
  ∑ i : jacSquareIndex N, PowerSeries.C ((-1 : ℚ) ^ jacIndexDegree i) *
    (PowerSeries.X ^ jacIndexDegree i)

private theorem thetaToLaurent (N : ℕ) :
    HahnSeries.ofPowerSeries ℤ ℚ (thetaPol N) = jacLaurent (jacTheta N) := by
  let ps := HahnSeries.ofPowerSeries ℤ ℚ
  have hx : ps PowerSeries.X = jacLaurent jacQ := by
    rw [jacLaurent_X]; exact HahnSeries.ofPowerSeries_X
  have hh (n : ℕ) :
      ps (PowerSeries.C ((-1 : ℚ) ^ n) * PowerSeries.X ^ n) = jacLaurent ((-jacQ) ^ n) := by
    rw [map_mul,map_pow ps PowerSeries.X,hx,map_pow jacLaurent,map_neg jacLaurent,← neg_one_mul (jacLaurent jacQ),mul_pow]
    simp
  unfold thetaPol
  rw [map_sum]
  trans ∑ i : jacSquareIndex N, jacLaurent ((-jacQ) ^ jacIndexDegree i)
  · exact sum_congr rfl fun i _ => hh _
  rw [← map_sum]
  apply congrArg jacLaurent
  have z : jacIndexDegree (none : jacSquareIndex N) = 0 := by simp [jacIndexDegree,jacIndexValue]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [z,pow_zero,jacIndexDegree_some,Fintype.sum_bool,jacTheta]
  simp_rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-jacQ) ^ ((k + 1) ^ 2))]
  rw [← Finset.sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => (two_mul _).symm

private theorem signedCoeff (N n : ℕ) (large : n ≤ N) :
    PowerSeries.coeff n (thetaPol N) = (JacobiSumSeries n : ℚ) := by
  let f := fun k : ℤ => if k*k = (n : ℤ) then (-1:ℚ)^n else 0
  have cast (i : jacSquareIndex N) :
      (jacIndexDegree i = n) ↔ (jacIndexValue i) * (jacIndexValue i) = (n : ℤ) := by
    rw [← pow_two,← jacIndexDegree_cast]
    norm_cast
  have terms (i : jacSquareIndex N) :
      PowerSeries.coeff n (PowerSeries.C ((-1:ℚ) ^ jacIndexDegree i) *
        PowerSeries.X ^ jacIndexDegree i) = f (jacIndexValue i) := by
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
    unfold f
    simp only [← cast]
    by_cases equal : jacIndexDegree i = n
    · simp [equal]
    · simp [equal,Ne.symm equal]
  have inBox (i : jacSquareIndex N) : jacIndexValue i ∈ Icc (-(N:ℤ)) (N:ℤ) := by
    rw [mem_Icc]
    rcases i with _ | ⟨b,i⟩
    · simp [jacIndexValue]
    · cases b <;> simp only [jacIndexValue] <;> omega
  have reindex : ∑ i : jacSquareIndex N, f (jacIndexValue i) =
      ∑ k ∈ Icc (-(N:ℤ)) (N:ℤ), f k := by
    apply sum_bij (fun i _ => jacIndexValue i) (fun i _ => inBox i)
      (fun i _ j _ e => jacIndexValue_inj N e) _ (fun _ _ => rfl)
    intro k hk
    rw [mem_Icc] at hk
    obtain ⟨i,rfl⟩ := jacIndexValue_surj N k (by omega)
    exact ⟨i,mem_univ _,rfl⟩
  unfold thetaPol
  rw [map_sum, sum_congr rfl (fun i _ => terms i),reindex]
  have sub : Icc (-(n:ℤ)) (n:ℤ) ⊆ Icc (-(N:ℤ)) (N:ℤ) := by
    intro k hk
    rw [mem_Icc] at hk ⊢
    omega
  rw [← sum_subset sub (fun k hk out => by
    apply if_neg
    intro eq
    have s : k.natAbs ^ 2 = n := by
      have z : (k.natAbs : ℤ) ^ 2 = (n : ℤ) := by rw [Int.natAbs_sq,pow_two,eq]
      exact_mod_cast z
    have b := (Nat.le_self_pow (by decide : 2 ≠ 0) k.natAbs).trans s.le
    exact out (mem_Icc.mpr (by omega)))]
  simp [JacobiSumSeries,f]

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

private theorem thetaLimit :
    ∃ g, Tendsto (fun n => jacLaurent (jacTheta n)) atTop (𝓝 g) := by
  haveI := ultra
  have small : Valued.v (-jacLaurent jacQ) < 1 := by rw [Valuation.map_neg]; exact jacV_small
  have p := (Valued.tendsto_zero_pow_of_v_lt_one small).comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 1))
  have t : Summable (fun k : ℕ => jacLaurent (2 * (-jacQ) ^ ((k + 1) ^ 2))) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,Nat.cofinite_eq_atTop]
    simp only [map_mul,map_pow,map_neg]
    simpa only [Function.comp_def, mul_zero] using p.const_mul (jacLaurent 2)
  refine ⟨1 + ∑' k : ℕ, jacLaurent (2 * (-jacQ) ^ ((k + 1) ^ 2)),?_⟩
  simpa only [jacTheta,map_add,map_one,map_sum] using
    t.tendsto_sum_tsum_nat.const_add (1 : LaurentSeries ℚ)

private theorem coeffInv (n N : ℕ) (le : n ≤ N) :
    ((jacLaurent (jacH N))⁻¹).coeff (n : ℤ) = (HInfinityInv n : ℚ) := by
  rw [← powerToLaurent,HahnSeries.ofPowerSeries_apply_coeff,stable n N le]

private theorem coeffTheta (n N : ℕ) (le : n ≤ N) :
    (jacLaurent (jacTheta N)).coeff (n : ℤ) = (JacobiSumSeries n : ℚ) := by
  rw [← thetaToLaurent,HahnSeries.ofPowerSeries_apply_coeff,signedCoeff N n le]

theorem solution : Audit.A3345.claim_10 ↔ Audit.A3345s10.claim_1 := by
  constructor
  · rintro ⟨h,ne,lim,theta⟩ n
    have inv := lim.inv₀ ne
    have l := jacCoeffEventually theta (n : ℤ)
    have r := jacCoeffEventually inv (n : ℤ)
    obtain ⟨N,h₁,h₂,large⟩ := (l.and (r.and (eventually_ge_atTop n))).exists
    have eq : (JacobiSumSeries n : ℚ) = (HInfinityInv n : ℚ) := by
      rw [← coeffTheta n N large,← coeffInv n N large]
      exact h₁.trans h₂.symm
    exact_mod_cast eq
  · intro H
    obtain ⟨g,theta⟩ := thetaLimit
    obtain ⟨h,ne,lim⟩ := jacH_limit jacLaurent jacV_small
    have eq : g = h⁻¹ := by
      apply HahnSeries.ext
      funext n
      have l := jacCoeffEventually theta n
      have r := jacCoeffEventually (lim.inv₀ ne) n
      obtain ⟨N,h₁,h₂,large⟩ := (l.and (r.and (eventually_ge_atTop n.toNat))).exists
      refine h₁.symm.trans (Eq.trans ?_ h₂)
      change (jacLaurent (jacTheta N)).coeff n = ((jacLaurent (jacH N))⁻¹).coeff n
      by_cases neg : n < 0
      · have zero (f : LaurentSeries ℚ) (p : PowerSeries ℚ)
            (hz : HahnSeries.ofPowerSeries ℤ ℚ p = f) : f.coeff n = 0 := by
          apply LaurentSeries.coeff_zero_of_lt_valuation ℚ _ neg
          rw [neg_zero,WithZero.exp_zero]
          exact (LaurentSeries.val_le_one_iff_eq_coe ℚ f).mpr ⟨p,hz⟩
        exact (zero _ _ (thetaToLaurent N)).trans (zero _ _ (powerToLaurent N)).symm
      · have en : n = ↑n.toNat := (Int.toNat_of_nonneg (le_of_not_gt neg)).symm
        rw [en, coeffTheta _ _ large,coeffInv _ _ large,H]
    exact ⟨h, ne, lim, eq ▸ theta⟩

end Sub.S3345s10
