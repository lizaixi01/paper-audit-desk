import Mathlib
import Audit.A3268
import Audit.A3268s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3268s19

open Filter Finset
open scoped Topology

private noncomputable def peerProduct (l : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  ∏ n ∈ Finset.Icc 1 m, (m : ℂ) ^ (-(l : ℂ)⁻¹) * (1 + z / (n : ℂ)) *
    (1 + ((l : ℂ)⁻¹ - z) / (n : ℂ))

private theorem product_agrees (l : ℝ) (z : ℂ) (m : ℕ) :
    Audit.A3268.prodOne (fun n => (m : ℂ)^(-Audit.A3268.param l) * Audit.A3268.twoLin l z n) m =
      peerProduct l z m := by
  have h : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext n
    rw [Finset.mem_Icc, Finset.mem_Ico]
    exact and_congr_right fun _ => Nat.lt_succ_iff.symm
  unfold peerProduct Audit.A3268.prodOne
  rw [h, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  apply Finset.prod_congr rfl
  intro n _
  rw [Nat.add_comm 1 n]
  unfold Audit.A3268.twoLin Audit.A3268.linG Audit.A3268.param
  rw [mul_assoc]

private theorem coefficient_agrees (l : ℝ) (z : ℂ) :
    Audit.A3268.dCoef l z = (l : ℂ)^z * z * ((l : ℂ)⁻¹ - z) * Complex.Gamma ((l : ℂ)⁻¹) := by
  unfold Audit.A3268.dCoef Audit.A3268.param
  rw [mul_right_comm ((l : ℂ)^z) (Complex.Gamma ((l : ℂ)⁻¹)) z,
    mul_right_comm ((l : ℂ)^z * z) (Complex.Gamma ((l : ℂ)⁻¹)) ((l : ℂ)⁻¹ - z)]

private theorem reciprocal_agrees (l : ℝ) (z : ℂ) :
    (Audit.A3268.dgamma l z)⁻¹ =
      1 / ((l : ℂ)^(-z) * Complex.Gamma z * Complex.Gamma ((l : ℂ)⁻¹ - z) /
        Complex.Gamma ((l : ℂ)⁻¹)) := by
  unfold Audit.A3268.dgamma Audit.A3268.param
  rw [one_div, mul_assoc]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3268.claim_19 ↔ Audit.A3268s19.claim_1 := by
  unfold Audit.A3268.claim_19 Audit.A3268s19.claim_1
  constructor
  · intro first l hl hu z hz hp
    have hReg := (Audit.A3268.regD_iff l z).mpr ⟨hz,hp⟩
    have hc := Audit.A3268.dCoef_ne hl hReg
    let L := (Audit.A3268.dCoef l z)⁻¹ * (Audit.A3268.dgamma l z)⁻¹
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (Audit.A3268.dCoef l z)⁻¹) atTop
      (nhds (Audit.A3268.dCoef l z)⁻¹)).mul (first l ⟨hl,hu⟩ z hReg)
    have hf : (fun m : ℕ => (Audit.A3268.dCoef l z)⁻¹ * (Audit.A3268.dCoef l z *
          Audit.A3268.prodOne (fun n => (m : ℂ)^(-Audit.A3268.param l) * Audit.A3268.twoLin l z n) m)) =
          peerProduct l z := by
      funext m
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul, product_agrees]
    rw [hf] at h
    refine ⟨L,h,?_⟩
    rw [← reciprocal_agrees, ← coefficient_agrees]
    unfold L
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · intro second l hl z hReg
    obtain ⟨hz,hp⟩ := (Audit.A3268.regD_iff l z).mp hReg
    obtain ⟨L,h,hEq⟩ := second l hl.1 hl.2 z hz hp
    rw [← reciprocal_agrees, ← coefficient_agrees] at hEq
    have hT := (tendsto_const_nhds : Tendsto (fun _ : ℕ => Audit.A3268.dCoef l z) atTop
      (nhds (Audit.A3268.dCoef l z))).mul h
    rw [← hEq] at hT
    have hf : (fun m : ℕ => Audit.A3268.dCoef l z *
          Audit.A3268.prodOne (fun n => (m : ℂ)^(-Audit.A3268.param l) * Audit.A3268.twoLin l z n) m) =
          (fun m => Audit.A3268.dCoef l z * peerProduct l z m) :=
      funext fun m => congrArg (Audit.A3268.dCoef l z * ·) (product_agrees l z m)
    rw [hf]
    exact hT

end Sub.S3268s19
