import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Audit.A2710

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4588

open Audit.A2710

lemma radiusLower {m : ℕ} (P : UData m) (η : ℝ) : Real.log m ≤ Ur P η := by
  let i : Fin m := ⟨0, by have := P.size; omega⟩
  have hn : 0 ≤ Unorm P (fun j => Real.log (P.a j)) := by
    unfold Unorm
    exact (abs_nonneg (Real.log (P.a i))).trans
      (Finset.le_sup' (f := fun j => |Real.log (P.a j)|) (Finset.mem_univ i))
  exact (le_max_left _ _).trans (le_add_of_nonneg_left (hn.trans (le_max_left _ _)))

lemma scaleUpper {m : ℕ} (P : UData m) (S T τ M B ε : ℝ)
    (ht : P.τ = τ) (hm : UMass P = M) (hs : Us P ≤ S)
    (hr : Ut P ≤ T * Real.log m) (hl : 1 ≤ Real.log m)
    (he : ε ≤ 1) (hp : 0 < M) (hS : 0 < S)
    (hb : B = max (max (S+T) 2) (max (4/τ) (4*M/τ))) :
    Uu P ε ≤ B * Real.log m := by
  have hτ : 0 < τ := ht ▸ P.pt
  have hL : 0 ≤ Real.log m := (Uln P).le
  unfold Uu
  rw [ht,hm,hb]
  simp only [max_mul_of_nonneg _ _ hL]
  refine max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_)
  · rw [add_mul]
    exact add_le_add (hs.trans (le_mul_of_one_le_right hS.le hl)) hr
  · exact mul_le_mul_of_nonneg_left (he.trans hl) (by norm_num)
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) he) hL) hτ.le
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) he) hp.le) hL) hτ.le

-- Evaluate the uniform radius estimate once at a fixed tolerance.
lemma costLower {m : ℕ} (P : UData m) (R B t : ℝ)
    (hr : 0 < R) (hb : 0 < B) (ht : 0 < t) (hc : 0 < UC P)
    (hu : Uu P t ≤ B * Real.log m)
    (hw : Ur P (t / Uu P t) ≤ R * (1 / (t / Uu P t) * UC P)) :
    t / (R * B) ≤ UC P := by
  have h := (radiusLower P _).trans hw
  rw [one_div, inv_div] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu ht.le) hc.le) hr.le)
  rw [div_le_iff₀ (mul_pos hr hb)]
  apply le_of_mul_le_mul_left _ (Uln P)
  field_simp at h'
  linarith only [h']

lemma logLower {c C L ε : ℝ} (hc : 0 < c) (hl : 1 ≤ L)
    (h : c ≤ C) (he : 0 < ε) (he' : ε ≤ c / Real.exp 1) :
    1 ≤ Real.log C + Real.log L + Real.log (1 / ε) := by
  have hC := hc.trans_le h
  have h1 : Real.exp 1 ≤ C / ε := by
    rw [le_div_iff₀ he, mul_comm]
    exact ((le_div_iff₀ (Real.exp_pos _)).mp he').trans h
  have a := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp, Real.log_div hC.ne' he.ne'] at a
  rw [Real.log_div one_ne_zero he.ne', Real.log_one]
  linarith only [a,Real.log_nonneg hl]

lemma logUpper {R B c C L ε U r τ D A : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hc : 0 < c) (hC : c ≤ C)
    (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hu : 0 < U) (hu' : U ≤ B * L) (hr : 0 < r)
    (hr' : r ≤ R * (1 / (ε / U) * C))
    (hd : D = Real.log C + Real.log L + Real.log (1 / ε)) (hd' : 1 ≤ D)
    (ha : A = 4 + |Real.log (8 * R) + Real.log (τ * (τ + 1)) +
        3 * (Real.log B - Real.log c)|) :
    Real.log (8 * (ε / U) * r) + Real.log (τ * (τ + 1)) +
      3 * Real.log (U / ε) ≤ A * D := by
  have hp := hc.trans_le hC
  have hl := zero_lt_one.trans_le hL
  have a : 8 * (ε/U) * r ≤ (8*R) * C := by
    refine (mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 8 * (ε/U))).trans_eq ?_
    field_simp
  have x := Real.log_le_log (by positivity) a
  rw [Real.log_mul (by positivity) hp.ne'] at x
  have y := Real.log_le_log hu hu'
  rw [Real.log_mul hB.ne' hl.ne'] at y
  have z : Real.log C ≤ D := by
    rw [hd]
    have p : 1 ≤ 1 / ε := (le_div_iff₀ he).mpr (by simpa using he')
    linarith only [Real.log_nonneg hL, Real.log_nonneg p]
  have w : Real.log (U / ε) ≤ D + Real.log B - Real.log c := by
    rw [hd, Real.log_div hu.ne' he.ne', Real.log_div one_ne_zero he.ne', Real.log_one]
    linarith only [Real.log_le_log hc hC,y]
  rw [ha,add_mul]
  refine le_trans ?_ (add_le_add le_rfl
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hd')))
  linarith only [x,z,w]

lemma stopUpper {m : ℕ} (P : UData m) (ε τ B A D : ℝ)
    (ht : P.τ = τ) (hb : 0 < B) (ha : 0 < A) (hd : 1 ≤ D)
    (hl : 1 ≤ Real.log m) (he : 0 < ε) (he' : ε ≤ 1)
    (hu : Uu P ε ≤ B * Real.log m)
    (hg : Real.log (8 * (ε / Uu P ε) * Ur P (ε / Uu P ε)) +
      Real.log (τ * (τ + 1)) + 3 * Real.log (Uu P ε / ε) ≤ A * D) :
    1 + (Ustop P ε : ℝ) ≤ ((τ*B+1)*A + 2) * (Real.log m / ε * D) := by
  have hp : 0 < τ := ht ▸ P.pt
  have hd' := zero_lt_one.trans_le hd
  have hw : 1 ≤ Real.log m / ε := by
    rw [le_div_iff₀ he,one_mul]
    exact he'.trans hl
  have hw' := one_le_mul_of_one_le_of_one_le hw hd
  have hx : τ * Uu P ε / ε + 1 ≤ (τ*B+1) * (Real.log m / ε) := by
    rw [add_mul,one_mul,← mul_div_assoc, mul_assoc τ]
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp.le) he.le) hw
  have hk : Uk P ε ≤ (τ*B+1)*A * (Real.log m / ε * D) := by
    unfold Uk
    dsimp only
    rw [ht]
    refine (mul_le_mul_of_nonneg_left hg
      (by have := Uupos P he; positivity : 0 ≤ τ * Uu P ε / ε + 1)).trans ?_
    exact (mul_le_mul_of_nonneg_right hx (mul_pos ha hd').le).trans_eq (by ring)
  have n : 0 ≤ (τ*B+1)*A * (Real.log m / ε * D) :=
    mul_nonneg (by positivity) (zero_le_one.trans hw')
  unfold Ustop
  split
  · rw [Nat.cast_zero]
    linarith only [n,hw']
  · rename_i h
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (le_of_not_gt h),hk,hw']

theorem solution : Audit.A2710.claim_3 := by
  intro F α β τ sizes rst
  obtain ⟨hα,hβ,hτ,spec⟩ := sizes
  obtain ⟨⟨R,NR,dR,hR,pR,r⟩,⟨S,NS,dS,hS,pS,s⟩,⟨T,NT,dT,hT,pT,t⟩⟩ := rst
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp 1)
  let M := α + β
  have hM : 0 < M := add_pos hα hβ
  let B := max (max (S+T) 2) (max (4/τ) (4*M/τ))
  have hB : 0 < B := (add_pos hS hT).trans_le ((le_max_left ..).trans (le_max_left ..))
  let u := min (min dR dS) (min dT 1)
  have pu : 0 < u := lt_min (lt_min pR pS) (lt_min pT zero_lt_one)
  have ur : u ≤ dR := (min_le_left ..).trans (min_le_left ..)
  have us : u ≤ dS := (min_le_left ..).trans (min_le_right ..)
  have ut : u ≤ dT := (min_le_right ..).trans (min_le_left ..)
  have u1 : u ≤ 1 := (min_le_right ..).trans (min_le_right ..)
  let c := u / (R*B)
  have pc : 0 < c := div_pos pu (mul_pos hR hB)
  let A := 4 + |Real.log (8 * R) + Real.log (τ * (τ + 1)) +
        3 * (Real.log B - Real.log c)|
  have pA : 0 < A := add_pos_of_pos_of_nonneg (by norm_num) (abs_nonneg _)
  refine ⟨((τ*B+1)*A + 2) / (τ*M), max (max NR NS) (max NT N),
    min u (c / Real.exp 1), by positivity, lt_min pu (by positivity), ?_⟩
  intro m h hm ε he he'
  let P := F m h
  obtain ⟨hτ',ha,hb,hC⟩ := spec m h
  have mass : UMass P = M := by unfold UMass M P; rw [ha,hb]
  obtain ⟨hnr,hns⟩ := max_le_iff.mp (max_le_iff.mp hm).1
  obtain ⟨hnt,hn⟩ := max_le_iff.mp (max_le_iff.mp hm).2
  have hl : 1 ≤ Real.log m := by
    have h1 : Real.exp 1 ≤ m := hN.trans (by exact_mod_cast hn)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hs : Us P ≤ S := by simpa only [mul_one] using s m h hns u pu us
  have hu := scaleUpper P S T τ M B
  have huv : ∀ x : ℝ, x ≤ 1 → Uu P x ≤ B * Real.log m :=
    fun x hx => hu x hτ' mass hs (t m h hnt u pu ut) hl hx hM hS rfl
  have hc : c ≤ UC P :=
    costLower P R B u hR hB pu hC (huv u u1) (r m h hnr u pu ur)
  obtain ⟨heu,hec⟩ := le_min_iff.mp he'
  have he1 := heu.trans u1
  let D := Real.log (UC P) + Real.log (Real.log m) + Real.log (1 / ε)
  have hd : 1 ≤ D := logLower pc hl hc he hec
  have hrad := (Uln P).trans_le (radiusLower P (ε / Uu P ε))
  have hg := logUpper (τ := τ) (D := D) (A := A) hR hB pc hc hl he he1 (Uupos P he)
    (huv ε he1) hrad (r m h hnr ε he (heu.trans ur)) rfl hd rfl
  have hk := stopUpper P ε τ B A D hτ' hB pA hd hl he he1 (huv ε he1) hg
  refine (mul_le_mul_of_nonneg_right hk (sq_nonneg (m : ℝ))).trans_eq ?_
  change _ = ((τ*B+1)*A + 2) / (τ*M) * (τ*M*(m:ℝ)^2/ε * Real.log m * D)
  field_simp

end Sub.S4588
