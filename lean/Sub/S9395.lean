import Audit.A6051

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9395

open Audit.A6051

theorem solution : ¬ Audit.A6051.claim_29 := by
  rintro ⟨_, C, _, hC, H⟩
  let e := C + 2
  have he : 0 < e := by unfold e; linarith
  have h1 : 1 ≤ e^2 := by unfold e; nlinarith
  have h2 : C ≤ e^2 := by unfold e; nlinarith
  obtain ⟨p, f, _, _, _, _, _, hunb, h⟩ := H (1/2) e (by norm_num) (by norm_num) he
  obtain ⟨i, hi⟩ := hunb 1
  let d := f i
  have hf : 0 < d.folding := (h i).1.2.2.2.1
  have hN : 1 ≤ (d.length : ℝ) := by exact_mod_cast hi
  have hsmall : d.length < d.q := by
    have hdiv : d.length ≤ d.q - 1 := Nat.div_le_self _ _
    change 1 ≤ d.length at hi
    omega
  have hbig : d.length < d.q ^ d.folding :=
    hsmall.trans_le (Nat.le_self_pow (by omega) _)
  have hupper : (↑(d.q ^ d.folding) : ℝ) ≤ (d.length : ℝ) := by
    calc
      _ ≤ ((d.length:ℝ)/e^2)^(C/e^2) := (h i).2.2.1
      _ ≤ (d.length:ℝ)^(C/e^2) := Real.rpow_le_rpow (by positivity)
        (div_le_self (by positivity) h1) (by positivity)
      _ ≤ (d.length:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN
        ((div_le_one (by positivity)).mpr h2)
      _ = _ := Real.rpow_one _
  exact (not_le_of_gt hbig) (by exact_mod_cast hupper)

end Sub.S9395
