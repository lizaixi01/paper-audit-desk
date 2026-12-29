import Mathlib
import Audit.A3526

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11044

open Audit.A3526 Finset Filter Topology
open scoped Classical

-- A direct fractional rounding proof. Each step takes a disjoint edge or passes, then grows surviving weights.
-- The penalty on squared excess degrees controls loss from crowded vertices.
abbrev JtE := Finset ℕ

noncomputable def jtD (H : Finset JtE) (w : JtE → ℝ) (v : ℕ) : ℝ :=
  ∑ f ∈ H with v ∈ f, w f

noncomputable def jtC (H : Finset JtE) (w : JtE → ℝ) (v u : ℕ) : ℝ :=
  ∑ f ∈ H with v ∈ f ∧ u ∈ f, w f

noncomputable def jtB (H : Finset JtE) (w : JtE → ℝ) (f : JtE) : ℝ :=
  ∑ e ∈ H with ¬ Disjoint f e, w e

noncomputable def jtZ (H : Finset JtE) (w : JtE → ℝ) (f : JtE) : ℝ :=
  ∑ v ∈ f, max 0 (jtD H w v - 1)

noncomputable def jtL (H : Finset JtE) (w : JtE → ℝ) (f : JtE) : ℝ :=
  max 0 (jtB H w f - 1 - jtZ H w f)

noncomputable def jtNext (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) (e f : JtE) : ℝ :=
  if Disjoint f e then w f * (1 + jtL H w f / R) else 0

noncomputable def jtV (H : Finset JtE) (w : JtE → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ v ∈ S, (max 0 (jtD H w v - 1))^2

noncomputable def jtAvg (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) : (JtE → ℝ) →ₗ[ℝ] ℝ where
  toFun g := (∑ e ∈ H, w e * g e) + (R - ∑ e ∈ H, w e) * g ∅
  map_add' g h := by simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
  map_smul' a g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring

noncomputable def jtP (s R : ℝ) := s / (s + R)

noncomputable def jtErr (B u L D ε : ℝ) := B*u + B^3*ε + L*D*(8*B^3*ε)

theorem jtDouble (k : ℕ) (S : Finset ℕ) (H : Finset JtE) (w : JtE → ℝ)
    (hu : ∀ f ∈ H, f ⊆ S ∧ f.card = k) :
    ∑ v ∈ S, jtD H w v = (k : ℝ) * ∑ f ∈ H, w f := by
  simp only [jtD, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [← sum_filter, show S.filter (fun v => v ∈ f) = f from by
    ext i; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hi => (hu f hf).1 hi]
  simp [(hu f hf).2]

theorem jtAvgI (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) (g h : JtE → ℝ)
    (hw : ∀ f ∈ H, 0 ≤ w f) (hR : ∑ f ∈ H, w f ≤ R)
    (hle : ∀ e ∈ insert ∅ H, g e ≤ h e) : jtAvg H w R g ≤ jtAvg H w R h := by
  refine add_le_add (sum_le_sum fun e he => mul_le_mul_of_nonneg_left
    (hle _ (mem_insert_of_mem he)) (hw _ he)) ?_
  exact mul_le_mul_of_nonneg_left (hle _ (mem_insert_self ..)) (sub_nonneg.mpr hR)

theorem jtAvgC (H : Finset JtE) (w : JtE → ℝ) (R a : ℝ) :
    jtAvg H w R (fun _ => a) = R*a := by
  change (∑ e ∈ H, w e * a) + (R - ∑ e ∈ H, w e)*a = _
  rw [← sum_mul]; ring

theorem jtSum (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) {α : Type} (S : Finset α)
    (g : JtE → α → ℝ) :
    jtAvg H w R (fun e => ∑ f ∈ S, g e f) = ∑ f ∈ S, jtAvg H w R (fun e => g e f) := by
  rw [← map_sum]
  congr 1
  ext
  simp

theorem jtNextAvg (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) (f : JtE) :
    jtAvg H w R (fun e => jtNext H w R e f) =
      (R - jtB H w f)*(w f * (1 + jtL H w f / R)) := by
  change (∑ e ∈ H, w e * jtNext H w R e f) + (R - ∑ e ∈ H, w e)*jtNext H w R ∅ f = _
  simp only [jtNext, disjoint_empty_right, ite_true, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  have he := sum_filter_add_sum_filter_not H (fun e => Disjoint f e) w
  unfold jtB
  rw [← he]
  ring

theorem jtSurv (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) (v : ℕ) (a : ℝ) :
    jtAvg H w R (fun e => if v ∈ e then 0 else a) = (R - jtD H w v)*a := by
  change (∑ e ∈ H, w e * (if v ∈ e then 0 else a)) + (R - ∑ e ∈ H, w e)*(if v ∈ (∅:JtE) then 0 else a) = _
  simp only [notMem_empty, ite_false, show ∀ e : JtE, (if v ∈ e then (0:ℝ) else a) = if v ∉ e then a else 0 from fun e => by rw [ite_not], mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  have he := sum_filter_add_sum_filter_not H (fun e => v ∈ e) w
  unfold jtD
  rw [← he]
  ring

theorem jtLocal (H : Finset JtE) (w : JtE → ℝ) (k : ℕ) (A : ℝ)
    (hw : ∀ f ∈ H, 0 ≤ w f) (f : JtE) (hf : f.card = k)
    (hd : ∀ v ∈ f, jtD H w v ≤ A) :
    jtB H w f ≤ k*A ∧ jtL H w f ≤ k ∧
    ∀ v ∈ f, jtD H w v + jtL H w f ≤ jtB H w f := by
  have hsum : jtB H w f ≤ ∑ v ∈ f, jtD H w v := by
    simp only [jtB, jtD, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun e he => ?_
    have hn : ∀ v ∈ f, 0 ≤ if v ∈ e then w e else 0 := by
      intro v hv
      split
      · exact hw e he
      · exact le_rfl
    by_cases h : ¬ Disjoint f e
    · obtain ⟨v, hv, hve⟩ := Finset.not_disjoint_iff.mp h
      rw [ite_eq_left h]
      simpa only [ite_eq_left hve] using single_le_sum hn hv
    · rw [ite_eq_right h]
      exact sum_nonneg hn
  refine ⟨?_, ?_, ?_⟩
  · exact hsum.trans ((sum_le_sum hd).trans_eq (by simp [hf]))
  · have hb : jtB H w f ≤ k + jtZ H w f := by
      calc
        _ ≤ ∑ v ∈ f, jtD H w v := hsum
        _ ≤ ∑ v ∈ f, (1 + max 0 (jtD H w v - 1)) := by
          refine sum_le_sum fun v _ => ?_
          linarith only [le_max_right (0 : ℝ) (jtD H w v - 1)]
        _ = _ := by simp [jtZ, sum_add_distrib, hf]
    exact max_le (by positivity) (by linarith only [hb])
  · intro v hv
    have hdb : jtD H w v ≤ jtB H w f := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨heH, hve⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨heH, Finset.not_disjoint_iff.mpr ⟨v, hv, hve⟩⟩
      · intro e he _
        exact hw e (mem_filter.mp he).1
    have hdz : jtD H w v - 1 ≤ jtZ H w f := by
      refine (le_max_right 0 _).trans ?_
      exact single_le_sum (fun x _ => le_max_left 0 (jtD H w x - 1)) hv
    rw [jtL, add_comm, ← le_sub_iff_add_le]
    exact max_le (sub_nonneg.mpr hdb) (by linarith only [hdz])

theorem jtAvgX (H : Finset JtE) (w : JtE → ℝ) (R B : ℝ) (v : ℕ)
    (hw : ∀ f ∈ H, 0 ≤ w f) (hB : 1 ≤ B) (hR : B ≤ R) (hd : jtD H w v ≤ B)
    (hb : ∀ f ∈ H, jtB H w f ≤ B) (_hl : ∀ f ∈ H, jtL H w f ≤ B) :
    let x := fun e : JtE => jtD H (jtNext H w R e) v - (if v ∈ e then 0 else jtD H w v);
    -2*B^2 ≤ jtAvg H w R x ∧ jtAvg H w R x ≤ 0 := by
  intro x
  have hp : 0 < R := by linarith
  have dp : 0 ≤ jtD H w v := sum_nonneg fun f hf => hw f (mem_filter.mp hf).1
  have hx : jtAvg H w R x =
      ∑ f ∈ H with v ∈ f, ((R-jtB H w f)*(w f*(1+jtL H w f/R)) - (R-jtD H w v)*w f) := by
    change jtAvg H w R ((fun e => jtD H (jtNext H w R e) v) - fun e => if v ∈ e then 0 else jtD H w v) = _
    rw [map_sub, jtSurv, sum_sub_distrib, ← mul_sum]
    simp only [jtD, jtSum H w R _ (fun e f => jtNext H w R e f), jtNextAvg]
  rw [hx]
  have hlocal : ∀ f ∈ H, ∀ i ∈ f, jtD H w i + jtL H w f ≤ jtB H w f := by
    intro f _
    refine (jtLocal H w f.card (∑ e ∈ H, w e) hw f rfl ?_).2.2
    exact fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e he _ => hw e he
  constructor
  · calc
      _ ≤ (-2*B)*jtD H w v := by nlinarith
      _ = ∑ f ∈ H with v ∈ f, (-2*B)*w f := by rw [← mul_sum]; rfl
      _ ≤ _ := by
        refine sum_le_sum fun f hf => ?_
        obtain ⟨h, _⟩ := mem_filter.mp hf
        have h₀ := hw f h
        have hl₀ : 0 ≤ jtL H w f := le_max_left ..
        have h1 := mul_le_mul_of_nonneg_left
          (show w f ≤ w f*(1+jtL H w f/R) by nlinarith [mul_nonneg h₀ (div_nonneg hl₀ hp.le)])
          (sub_nonneg.mpr ((hb f h).trans hR))
        nlinarith [mul_le_mul_of_nonneg_right (hb f h) h₀, mul_nonneg dp h₀]
  · refine sum_nonpos fun f hf => ?_
    obtain ⟨h, hv⟩ := mem_filter.mp hf
    have h₀ := hw f h
    have hl₀ : 0 ≤ jtL H w f := le_max_left ..
    have h1 := hlocal f h v hv
    have hr : R*(jtL H w f/R) = jtL H w f := by field_simp
    have ht : (R-jtB H w f)*(1+jtL H w f/R) ≤ R-jtD H w v := by
      nlinarith [mul_nonneg (show 0 ≤ jtB H w f by linarith) (div_nonneg hl₀ hp.le)]
    nlinarith [mul_le_mul_of_nonneg_left ht h₀]

theorem jtVarLoss (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) (v : ℕ) (e : JtE)
    (hw : ∀ f ∈ H, 0 ≤ w f) (hR : 0 < R) :
    jtD H w v ≤ jtD H (jtNext H w R e) v + ∑ u ∈ e, jtC H w v u := by
  have hC : ∀ u, jtC H w v u = ∑ f ∈ H with v ∈ f, if u ∈ f then w f else 0 := by
    intro u
    rw [jtC, ← sum_filter, filter_filter]
  simp_rw [hC]
  rw [sum_comm, jtD, jtD, ← sum_add_distrib]
  refine sum_le_sum fun f hf => ?_
  have hf0 := hw f (mem_filter.mp hf).1
  have hf1 : ∀ u ∈ e, 0 ≤ (if u ∈ f then w f else 0) := by
    intro u _
    split <;> first | exact hf0 | exact le_rfl
  by_cases hfe : Disjoint f e
  · rw [jtNext, ite_eq_left hfe, mul_add, mul_one]
    have hl : 0 ≤ jtL H w f := le_max_left _ _
    exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (mul_nonneg hf0 (div_nonneg hl hR.le))) (sum_nonneg hf1)
  · obtain ⟨u, huf, hue⟩ := not_disjoint_iff.mp hfe
    rw [jtNext, ite_eq_right hfe, zero_add]
    simpa only [ite_eq_left huf] using single_le_sum hf1 hue

theorem jtVarGain (H : Finset JtE) (w : JtE → ℝ) (k : ℕ) (R B A : ℝ) (v : ℕ) (e : JtE)
    (hw : ∀ f ∈ H, 0 ≤ w f) (hB : (k : ℝ)*A ≤ B) (hR : 0 < R)
    (hd : jtD H w v ≤ A) (hl : ∀ f ∈ H, jtL H w f ≤ k) :
    jtD H (jtNext H w R e) v - jtD H w v ≤ B / R := by
  have hh : jtD H (jtNext H w R e) v ≤ jtD H w v * (1 + k/R) := by
    rw [jtD, jtD, sum_mul]
    refine sum_le_sum fun f hf => ?_
    have hfH := (mem_filter.mp hf).1
    have hf0 := hw f hfH
    rw [jtNext]
    split
    · exact mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_div_of_nonneg_right (hl f hfH) hR.le) _) hf0
    · positivity
  calc
    _ ≤ jtD H w v * (1 + k/R) - jtD H w v := sub_le_sub_right hh _
    _ = ((k : ℝ)*jtD H w v)/R := by ring
    _ ≤ B/R := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k)).trans hB) hR.le

theorem jtVarSquare (z t x l g : ℝ) (hg : 0 ≤ g)
    (hlo : -l ≤ x) (hhi : x ≤ g) (ht : t ≤ z + x) :
    (max 0 t)^2 ≤ z^2 + (g+l)*g + (2*z-l)*x := by
  have h₁ : (max 0 t)^2 ≤ (z+x)^2 := by
    rcases le_total t 0 with h | h
    · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_right h]
      exact pow_le_pow_left₀ h ht _
  have h₂ := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ x+l by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hhi hg
  nlinarith only [h₁, h₂, h₃]

theorem jtVarError (B R ε z y : ℝ)
    (hB : 1 ≤ B) (hR : B ≤ R) (he : 1/R ≤ ε) (hz : 0 ≤ z)
    (hy : -2*B^2 ≤ y ∧ y ≤ 0) :
    R * (z^2 + (B/R + B*ε)*(B/R)) + (2*z - B*ε)*y ≤ R*z^2 + 8*B^3*ε := by
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hR0 : 0 < R := hB0.trans_le hR
  have he0 : 0 ≤ ε := (by positivity : 0 ≤ 1/R).trans he
  have hy' : (2*z - B*ε)*y ≤ 2*B^3*ε := by
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hz hy.2
    have h₂ := mul_le_mul_of_nonneg_left hy.1 (mul_nonneg hB0.le he0)
    nlinarith only [h₁, h₂]
  have he' : B/R ≤ B*ε := by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left he hB0.le
  have h₁ : R * ((B/R + B*ε)*(B/R)) ≤ 2*B^2*ε := by
    calc
      _ = (B/R + B*ε) * B := by field_simp
      _ ≤ (B*ε + B*ε) * B := mul_le_mul_of_nonneg_right (add_le_add_left he' _) hB0.le
      _ = _ := by ring
  have h₂ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B^2*ε by positivity)
  nlinarith only [hy', h₁, h₂, show 0 ≤ B^3*ε by positivity]

theorem jtVar (S : Finset ℕ) (H : Finset JtE) (w : JtE → ℝ) (k : ℕ) (R B A ε : ℝ)
    (hu : ∀ f ∈ H, f ⊆ S ∧ f.card = k)
    (hw : ∀ f ∈ H, 0 ≤ w f) (ht : ∑ f ∈ H, w f ≤ R)
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : (k : ℝ)*A ≤ B) (hR : B ≤ R) (he : 1/R ≤ ε)
    (hd : ∀ v ∈ S, jtD H w v ≤ A)
    (hc : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → jtC H w v u ≤ A*ε)
    (hb : ∀ f ∈ H, jtB H w f ≤ B) (hl : ∀ f ∈ H, jtL H w f ≤ k) :
    jtAvg H w R (fun e => jtV H (jtNext H w R e) S) ≤
      R * jtV H w S + S.card * (8*B^3*ε) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkB : (k : ℝ) ≤ B := (le_mul_of_one_le_right (by positivity) hA).trans hB
  have hAB : A ≤ B := (le_mul_of_one_le_left (zero_le_one.trans hA) hk1).trans hB
  have hB1 := hk1.trans hkB
  have hB0 := zero_lt_one.trans_le hB1
  have hR0 := hB0.trans_le hR
  have he0 : 0 ≤ ε := (by positivity : 0 ≤ 1/R).trans he
  have hvsum : (fun e => jtV H (jtNext H w R e) S) =
      ∑ v ∈ S, (fun e => (max 0 (jtD H (jtNext H w R e) v - 1))^2) := by
    funext e
    simp only [jtV, Finset.sum_apply]
  rw [hvsum, map_sum, jtV, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  let z := max 0 (jtD H w v - 1)
  let x := fun e : JtE => jtD H (jtNext H w R e) v - (if v ∈ e then 0 else jtD H w v)
  have hz : 0 ≤ z := le_max_left _ _
  have hav : -2*B^2 ≤ jtAvg H w R x ∧ jtAvg H w R x ≤ 0 :=
    jtAvgX H w R B v hw hB1 hR ((hd v hv).trans hAB) hb (fun f hf => (hl f hf).trans hkB)
  let bound := (fun _ : JtE => z^2 + (B/R + B*ε)*(B/R)) + (2*z - B*ε) • x
  refine le_trans (b := jtAvg H w R bound) (jtAvgI H w R _ bound hw ht ?_) ?_
  · intro e heH
    change (max 0 (jtD H (jtNext H w R e) v - 1))^2 ≤
      z^2 + (B/R + B*ε)*(B/R) + (2*z - B*ε)*x e
    by_cases hve : v ∈ e
    · have hzero : jtD H (jtNext H w R e) v = 0 := by
        refine sum_eq_zero fun f hf => ?_
        have hn : ¬Disjoint f e := not_disjoint_iff.mpr ⟨v, (mem_filter.mp hf).2, hve⟩
        rw [jtNext, ite_eq_right hn]
      have hx : x e = 0 := by simp only [x, hzero, ite_eq_left hve, sub_zero]
      rw [hzero, hx, mul_zero, add_zero, max_eq_left (by norm_num : (0 : ℝ)-1 ≤ 0)]
      rw [zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hs : (∑ u ∈ e, jtC H w v u) ≤ B*ε := by
        rcases mem_insert.mp heH with rfl | heH
        · rw [sum_empty]
          positivity
        calc
          _ ≤ ∑ _u ∈ e, A*ε := sum_le_sum fun u hu' =>
            hc v hv u ((hu e heH).1 hu') (fun heq => hve (heq.symm ▸ hu'))
          _ = (k : ℝ)*A*ε := by rw [sum_const, (hu e heH).2, nsmul_eq_mul, mul_assoc]
          _ ≤ B*ε := mul_le_mul_of_nonneg_right hB he0
      have hlo : -(B*ε) ≤ x e := by
        simp only [x, ite_eq_right hve]
        linarith only [hs, jtVarLoss H w R v e hw hR0]
      refine jtVarSquare z _ (x e) (B*ε) (B/R) (by positivity) hlo ?_ ?_
      · simp only [x, ite_eq_right hve]
        exact jtVarGain H w k R B A v e hw hB hR0 (hd v hv) hl
      · simp only [x, ite_eq_right hve]
        linarith only [show jtD H w v - 1 ≤ z from le_max_right _ _]
  · unfold bound
    rw [map_add, map_smul, smul_eq_mul, jtAvgC]
    exact jtVarError B R ε z _ hB1 hR he hz hav

theorem jtWtEdge (H : Finset JtE) (w : JtE → ℝ) (R B ε : ℝ) (f : JtE)
    (hw : 0 ≤ w f) (hB : 0 ≤ B) (hR : 0 < R) (he : 1/R ≤ ε)
    (hb : jtB H w f ≤ B) (hl : jtL H w f ≤ B) :
    w f * (R - 1 - B^2*ε) - w f * jtZ H w f ≤
      jtAvg H w R (fun e => jtNext H w R e f) := by
  have hprod : jtB H w f * jtL H w f / R ≤ B^2*ε := by
    rw [div_eq_mul_one_div, sq]
    exact mul_le_mul (mul_le_mul hb hl (le_max_left ..) hB) he (by positivity) (by positivity)
  have hlow : jtB H w f - 1 - jtZ H w f ≤ jtL H w f := le_max_right ..
  rw [jtNextAvg, ← mul_sub]
  calc
    _ ≤ w f * (R - jtB H w f + jtL H w f - jtB H w f * jtL H w f / R) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlow, hprod]) hw
    _ = _ := by field_simp; ring

theorem jtWtSumZ (S : Finset ℕ) (H : Finset JtE) (w : JtE → ℝ) (hu : ∀ f ∈ H, f ⊆ S) :
    ∑ f ∈ H, w f * jtZ H w f = ∑ v ∈ S, jtD H w v * max 0 (jtD H w v - 1) := by
  let z (v : ℕ) := max 0 (jtD H w v - 1)
  change (∑ f ∈ H, w f * ∑ v ∈ f, z v) = ∑ v ∈ S, (∑ f ∈ H with v ∈ f, w f) * z v
  simp only [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  rw [← sum_filter, show S.filter (fun v => v ∈ f) = f from by
    ext i; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hi => hu f hf hi]
  exact mul_sum _ _ _

theorem jtWtBoundZ (S : Finset ℕ) (H : Finset JtE) (w : JtE → ℝ) (B u : ℝ)
    (hu : ∀ f ∈ H, f ⊆ S) (hB : 0 ≤ B) (hu' : 0 < u)
    (hd : ∀ v ∈ S, jtD H w v ≤ B) :
    ∑ f ∈ H, w f * jtZ H w f ≤ B*u*S.card + B/u*jtV H w S := by
  rw [jtWtSumZ S H w hu]
  calc
    _ ≤ ∑ v ∈ S, (B*u + B/u * (max 0 (jtD H w v - 1))^2) := by
      refine sum_le_sum fun v hv => ?_
      let x := max 0 (jtD H w v - 1)
      calc
        _ ≤ B*x := mul_le_mul_of_nonneg_right (hd v hv) (le_max_left ..)
        _ ≤ B*(u + x^2/u) := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          rw [← sub_le_iff_le_add', le_div_iff₀ hu']
          nlinarith [sq_nonneg (x-u)]
        _ = B*u + B/u*x^2 := by ring
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ), ← mul_sum, jtV]

theorem jtWeight (S : Finset ℕ) (H : Finset JtE) (w : JtE → ℝ) (R B u ε : ℝ)
    (hu : ∀ f ∈ H, f ⊆ S)
    (hw : ∀ f ∈ H, 0 ≤ w f) (ht : ∑ f ∈ H, w f ≤ B*S.card)
    (hB : 1 ≤ B) (hR : B ≤ R) (he : 1/R ≤ ε) (hu' : 0 < u)
    (hd : ∀ v ∈ S, jtD H w v ≤ B)
    (hb : ∀ f ∈ H, jtB H w f ≤ B) (hl : ∀ f ∈ H, jtL H w f ≤ B) :
    (R-1)*(∑ f ∈ H, w f) - (B*u+B^3*ε)*S.card - B/u*jtV H w S ≤
      jtAvg H w R (fun e => ∑ f ∈ H, jtNext H w R e f) := by
  have hB' := lt_of_lt_of_le zero_lt_one hB
  have hR' := lt_of_lt_of_le hB' hR
  have he' := lt_of_lt_of_le (one_div_pos.mpr hR') he
  have hz := jtWtBoundZ S H w B u hu hB'.le hu' hd
  have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ B^2*ε by positivity)
  rw [jtSum H w R H (jtNext H w R)]
  calc
    _ ≤ ∑ f ∈ H, (w f * (R - 1 - B^2*ε) - w f * jtZ H w f) := by
      rw [sum_sub_distrib, ← sum_mul]
      linarith only [ht', hz]
    _ ≤ _ := sum_le_sum fun f hf => jtWtEdge H w R B ε f (hw f hf) hB'.le hR' he (hb f hf) (hl f hf)

theorem jtBound (S : Finset ℕ) (H : Finset JtE) (w₀ : JtE → ℝ) (k : ℕ) (B A ε L : ℝ)
    (hu : ∀ f ∈ H, f ⊆ S ∧ f.card = k)
    (hw₀ : ∀ f ∈ H, 0 ≤ w₀ f) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hB : (k : ℝ)*A ≤ B)
    (hd : ∀ v ∈ S, jtD H w₀ v ≤ 1)
    (hc : ∀ v ∈ S, ∀ t ∈ S, v ≠ t → jtC H w₀ v t ≤ ε)
    (hAL : A = Real.exp (k*L)) (q : ℝ) (hq : 0 ≤ q)
    (w : JtE → ℝ) (hw : ∀ f ∈ H, 0 ≤ w f)
    (hcap : ∀ f ∈ H, w f ≤ Real.exp (k*(L-q))*w₀ f) :

    (∑ f ∈ H, w f) ≤ B*S.card ∧
    (∀ v ∈ S, jtD H w v ≤ A) ∧
    (∀ v ∈ S, ∀ t ∈ S, v ≠ t → jtC H w v t ≤ A*ε) ∧
    (∀ f ∈ H, jtB H w f ≤ B) ∧ (∀ f ∈ H, jtL H w f ≤ k) := by
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hab : A ≤ B := (le_mul_of_one_le_left ha hk').trans hB
  have hexp : Real.exp (k*(L-q)) ≤ A := by
    rw [hAL, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hq) (by positivity)
  have hs : ∀ T : Finset JtE, T ⊆ H →
      (∑ f ∈ T, w f) ≤ A * ∑ f ∈ T, w₀ f := by
    intro T ht
    rw [mul_sum]
    refine sum_le_sum fun f hf => ?_
    exact (hcap f (ht hf)).trans (mul_le_mul_of_nonneg_right hexp (hw₀ f (ht hf)))
  have hd' : ∀ v ∈ S, jtD H w v ≤ A := by
    intro v hv
    calc
      _ ≤ A * jtD H w₀ v := hs _ (filter_subset _ _)
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (hd v hv) ha
      _ = _ := mul_one _
  have hloc : ∀ f ∈ H, jtB H w f ≤ B ∧ jtL H w f ≤ k := by
    intro f hf
    obtain ⟨hbf, hlf, _⟩ := jtLocal H w k A hw f (hu f hf).2
      (fun v hv => hd' v ((hu f hf).1 hv))
    exact ⟨hbf.trans hB, hlf⟩
  refine ⟨?_, hd', ?_, fun f hf => (hloc f hf).1, fun f hf => (hloc f hf).2⟩
  · calc
      _ ≤ (k : ℝ) * ∑ f ∈ H, w f := le_mul_of_one_le_left (sum_nonneg hw) hk'
      _ = ∑ v ∈ S, jtD H w v := (jtDouble k S H w hu).symm
      _ ≤ ∑ _v ∈ S, B := sum_le_sum fun v hv => (hd' v hv).trans hab
      _ = _ := by simp [mul_comm]
  · intro v hv t ht hvt
    calc
      _ ≤ A * jtC H w₀ v t := hs _ (filter_subset _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc v hv t ht hvt) ha

theorem jtGrow (H : Finset JtE) (w₀ w : JtE → ℝ) (k : ℕ) (L s R : ℝ)
    (hw₀ : ∀ f ∈ H, 0 ≤ w₀ f) (hw : ∀ f ∈ H, 0 ≤ w f)
    (hcap : ∀ f ∈ H, w f ≤ Real.exp (k*(L-(s+1)/R))*w₀ f)
    (hl : ∀ f ∈ H, jtL H w f ≤ k) (hR : 0 < R) (e : JtE) :
    (∀ f ∈ H, 0 ≤ jtNext H w R e f) ∧
    (∀ f ∈ H, jtNext H w R e f ≤ Real.exp (k*(L-s/R))*w₀ f) ∧
    ∀ f ∈ H, 0 < jtNext H w R e f → 0 < w f ∧ Disjoint f e := by
  have hfactor (f : JtE) : 0 ≤ 1 + jtL H w f / R :=
    add_nonneg zero_le_one (div_nonneg (le_max_left ..) hR.le)
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    exact ite_nonneg (mul_nonneg (hw f hf) (hfactor f)) le_rfl
  · intro f hf
    unfold jtNext
    split
    · have hstep : 1 + jtL H w f / R ≤ Real.exp (k/R) := by
        rw [add_comm]
        exact (add_le_add_left (div_le_div_of_nonneg_right (hl f hf) hR.le) 1).trans
          (Real.add_one_le_exp _)
      calc
        _ ≤ Real.exp (k*(L-(s+1)/R))*w₀ f * Real.exp (k/R) :=
          mul_le_mul (hcap f hf) hstep (hfactor f) ((hw f hf).trans (hcap f hf))
        _ = _ := by
          rw [mul_right_comm, ← Real.exp_add, show (k:ℝ)*(L-(s+1)/R)+k/R = k*(L-s/R) by ring]
    · exact mul_nonneg (Real.exp_pos _).le (hw₀ f hf)
  · intro f hf h
    unfold jtNext at h
    split at h
    · rename_i hdis
      refine ⟨lt_of_le_of_ne (hw f hf) ?_, hdis⟩
      intro hz
      rw [← hz, zero_mul] at h
      exact lt_irrefl _ h
    · exact False.elim (lt_irrefl _ h)

theorem jtStep (s R B u L D ε N W W' V V' : ℝ) (hs : 0 ≤ s) (hL : s/R ≤ L)
    (hR : 1 ≤ R) (hB : 1 ≤ B) (hu : 0 < u) (he : 0 ≤ ε) (hD : D = B/u)
    (hN : 0 ≤ N) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hW' : (R-1)*W - (B*u+B^3*ε)*N - B/u*V ≤ W')
    (hV' : V' ≤ R*V + N*(8*B^3*ε)) :
    R*(jtP (s+1) R*W - (s+1)/R*D*V - jtErr B u L D ε*N/R) ≤
      W + jtP s R*W' - s/R*D*V' := by
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hd : 0 < D := hD.symm ▸ div_pos hb hu
  have hp : 0 ≤ jtP s R := div_nonneg hs (by positivity)
  have hp1 : jtP s R ≤ 1 := (div_le_one (by positivity : 0 < s+R)).mpr (by linarith)
  have hstep : R*jtP (s+1) R ≤ 1+(R-1)*jtP s R := by
    unfold jtP
    rw [← mul_div_assoc]
    calc
      R*(s+1)/(s+1+R) ≤ R*(s+1)/(s+R) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp; ring
  rw [← hD] at hW'
  have hcost := mul_le_mul_of_nonneg_right hp1
    (by positivity : 0 ≤ (B*u+B^3*ε)*N + D*V)
  have hvar := mul_le_mul_of_nonneg_right hL
    (by positivity : 0 ≤ D*N*(8*B^3*ε))
  have h1 := mul_le_mul_of_nonneg_right hstep hW
  have h2 := mul_le_mul_of_nonneg_left hW' hp
  have h3 := mul_le_mul_of_nonneg_left hV' (by positivity : 0 ≤ s/R*D)
  rw [mul_sub, mul_div_cancel₀ _ hr.ne', mul_sub, ← mul_assoc R _ V,
    ← mul_assoc R _ D, mul_div_cancel₀ _ hr.ne']
  unfold jtErr
  have hc : s/R*D*(R*V) = s*D*V := by field_simp
  linarith only [hcost, hvar, h1, h2, h3, hc]

theorem jtIns (H : Finset JtE) (w : JtE → ℝ) (e : JtE)
    (ha : e = ∅ ∨ (e ∈ H ∧ 0 < w e)) (M : Finset JtE) (hM : M ⊆ H)
    (hm : ∀ i ∈ M, 0 < w i ∧ Disjoint i e)
    (hp : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint i j) :
    ∃ N ⊆ H, (∀ i ∈ N, 0 < w i) ∧ (∀ i ∈ N, ∀ j ∈ N, i ≠ j → Disjoint i j) ∧
    (N.card : ℝ) = (M.card : ℝ) + if e = ∅ then 0 else 1 := by
  by_cases he : e = ∅
  · exact ⟨M, hM, fun i hi => (hm i hi).1, hp, by simp [he]⟩
  obtain ⟨heH, hwe⟩ := ha.resolve_left he
  have heM : e ∉ M := fun h => he (disjoint_self.mp (hm e h).2)
  refine ⟨insert e M, insert_subset heH hM, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hwe
    · exact (hm i hi).1
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hiM <;> rcases mem_insert.mp hj with rfl | hjM
    · exact (hij rfl).elim
    · exact (hm j hjM).2.symm
    · exact (hm i hiM).2
    · exact hp i hiM j hjM hij
  · simp [card_insert_of_notMem heM, he]

theorem jtChoice (H : Finset JtE) (w g : JtE → ℝ) (R a : ℝ)
    (hw : ∀ f ∈ H, 0 ≤ w f) (ht : ∑ f ∈ H, w f ≤ R)
    (hr : 0 < R) (h : R*a ≤ jtAvg H w R g) :
    ∃ e : JtE, (e = ∅ ∨ (e ∈ H ∧ 0 < w e)) ∧ a ≤ g e := by
  by_contra! he
  have hp := he ∅ (Or.inl rfl)
  have hle : ∀ f ∈ H, w f * g f ≤ w f * a := by
    intro f hf
    rcases (hw f hf).eq_or_lt with hz|hz
    · rw [← hz]; simp
    exact mul_le_mul_of_nonneg_left (he f (Or.inr ⟨hf,hz⟩)).le hz.le
  change _ ≤ (∑ f ∈ H, w f * g f) + (R-∑ f ∈ H, w f)*g ∅ at h
  rcases ht.eq_or_lt with ha|ha
  · obtain ⟨i,hi,hip⟩ : ∃ i ∈ H, 0 < w i := by
      by_contra! hn
      linarith [sum_nonpos hn]
    have hh := sum_lt_sum hle ⟨i,hi,mul_lt_mul_of_pos_left (he i (Or.inr ⟨hi,hip⟩)) hip⟩
    rw [← sum_mul, ha] at hh
    rw [ha, sub_self, zero_mul, add_zero] at h
    exact hh.not_ge h
  · have hh := sum_le_sum hle
    rw [← sum_mul] at hh
    linarith [mul_lt_mul_of_pos_left hp (sub_pos.mpr ha)]

theorem jtTakeAvg (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) (h0 : ∀ e ∈ H, e ≠ ∅) :
    jtAvg H w R (fun e => if e = ∅ then 0 else 1) = ∑ f ∈ H, w f := by
  change (∑ e ∈ H, w e * (if e = ∅ then 0 else 1)) + _ = _
  simp only [ite_true, mul_zero, add_zero]
  exact sum_congr rfl fun e he => by rw [ite_eq_right (h0 e he), mul_one]

theorem jtLinear (H : Finset JtE) (w : JtE → ℝ) (R : ℝ) (p q : ℝ)
    (F G : JtE → ℝ) (h0 : ∀ e ∈ H, e ≠ ∅) :
    jtAvg H w R (fun e => (if e = ∅ then 0 else 1) + p*F e - q*G e) =
      (∑ f ∈ H, w f) + p*jtAvg H w R F - q*jtAvg H w R G := by
  change jtAvg H w R (((fun e => if e = ∅ then 0 else 1) + p • F) - q • G) = _
  rw [map_sub, map_add, map_smul, map_smul, jtTakeAvg H w R h0]
  rfl

theorem jtInd (S : Finset ℕ) (H : Finset JtE) (w₀ : JtE → ℝ) (k : ℕ) (R B A ε u L D : ℝ)
    (hu : ∀ f ∈ H, f ⊆ S ∧ f.card = k)
    (hw₀ : ∀ f ∈ H, 0 ≤ w₀ f) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hB : (k : ℝ)*A ≤ B) (hR : B ≤ R) (he : 1/R ≤ ε)
    (hd : ∀ v ∈ S, jtD H w₀ v ≤ 1)
    (hc : ∀ v ∈ S, ∀ t ∈ S, v ≠ t → jtC H w₀ v t ≤ ε)
    (hAll : B*S.card ≤ R) (hu' : 0 < u) (hD : D = B/u)
    (hAL : A = Real.exp (k*L)) (s : ℕ) (hs : (s:ℝ)/R ≤ L)
    (w : JtE → ℝ) (hw : ∀ f ∈ H, 0 ≤ w f)
    (hcap : ∀ f ∈ H, w f ≤ Real.exp (k*(L-(s:ℝ)/R))*w₀ f) :
    ∃ M ⊆ H, (∀ i ∈ M, 0 < w i) ∧ (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint i j) ∧
      jtP s R * (∑ f ∈ H, w f) - (s:ℝ)/R*D*jtV H w S ≤
        (M.card : ℝ) + (s:ℝ)/R*jtErr B u L D ε*S.card := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hAB : A ≤ B := le_trans (by nlinarith) hB
  have hkB : (k:ℝ) ≤ B := le_trans (by nlinarith) hB
  have hB1 := hA.trans hAB
  have hR1 := hB1.trans hR
  have hp : 0 < R := by linarith
  have hε := (show 0 ≤ 1/R by positivity).trans he
  have h0 : ∀ e ∈ H, e ≠ ∅ := by
    intro e he he0
    have hf := (hu e he).2
    rw [he0, card_empty] at hf
    omega
  induction s generalizing w with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp, by simp [jtP]⟩
  | succ s ih =>
    rw [Nat.cast_succ] at hs hcap ⊢
    have hs' : (s:ℝ)/R ≤ L := le_trans (div_le_div_of_nonneg_right (by linarith) hp.le) hs
    obtain ⟨ht,hd',hc',hb,hl⟩ := jtBound S H w₀ k B A ε L hu hw₀ hk hA hB hd hc hAL
      (((s:ℝ)+1)/R) (by positivity) w hw hcap
    have htR := ht.trans hAll
    have hv := jtVar S H w k R B A ε hu hw htR hk hA hB hR he hd' hc' hb hl
    have hwt := jtWeight S H w R B u ε (fun f hf => (hu f hf).1) hw ht hB1 hR he hu'
      (fun v hv => (hd' v hv).trans hAB) hb (fun f hf => (hl f hf).trans hkB)
    have ha := jtStep s R B u L D ε S.card (∑ f ∈ H, w f) _ (jtV H w S) _
      (by positivity) hs' hR1 hB1 hu' hε hD (by positivity) (sum_nonneg hw)
      (sum_nonneg fun i _ => sq_nonneg _) hwt hv
    let F := fun e => ∑ f ∈ H, jtNext H w R e f
    let G := fun e => jtV H (jtNext H w R e) S
    rw [← jtLinear H w R (jtP s R) ((s:ℝ)/R*D) F G h0] at ha
    obtain ⟨e, he, hm⟩ := jtChoice H w _ R _ hw htR hp ha
    obtain ⟨hw', hcap', hpos⟩ := jtGrow H w₀ w k L s R hw₀ hw hcap hl hp e
    obtain ⟨M,hM,hpM,hdis,hval⟩ := ih hs' (jtNext H w R e) hw' hcap'
    obtain ⟨N,hN,hpN,hdN,hcard⟩ := jtIns H w e he M hM
      (fun i hi => hpos i (hM hi) (hpM i hi)) hdis
    refine ⟨N,hN,hpN,hdN,?_⟩
    rw [hcard]
    dsimp only [F, G] at hm
    simp only [div_eq_mul_inv] at hm hval ⊢
    linarith only [hm, hval]

theorem jtScErr (B L η : ℝ) (hB : 0 < B) (hL : 0 < L) (hη : 0 < η) :
    ∃ u D ε : ℝ, 0 < u ∧ D = B/u ∧ 0 < ε ∧ L * jtErr B u L D ε = η/2 := by
  let u := η/(4*L*B)
  have hu : 0 < u := by unfold u; positivity
  let D := B/u
  have hD : 0 < D := div_pos hB hu
  let T := B^3 + L*D*(8*B^3)
  have hT : 0 < T := by unfold T; positivity
  let ε := η/(4*L*T)
  refine ⟨u, D, ε, hu, rfl, by unfold ε; positivity, ?_⟩
  calc
    L * jtErr B u L D ε = L * B * u + L * T * ε := by unfold jtErr T; ring
    _ = η/2 := by unfold u ε; field_simp; ring

theorem jtMatch (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : Finset ℕ) (H : Finset JtE) (w : JtE → ℝ),
    (∀ f ∈ H, f ⊆ S ∧ f.card = k) → (∀ f ∈ H, 0 ≤ w f) →
    (∀ v ∈ S, jtD H w v ≤ 1) → (∀ v ∈ S, ∀ u ∈ S, v ≠ u → jtC H w v u ≤ ε) →
    ∃ M ⊆ H, (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint i j) ∧
      (∑ f ∈ H, w f) ≤ (M.card : ℝ) + η*S.card := by
  obtain ⟨l, hl⟩ := exists_nat_gt (2/η)
  let L : ℝ := l
  have hL : 0 < L := lt_trans (by positivity : 0 < 2/η) hl
  have hfrac : 1/(L+1) ≤ η/2 := by
    apply (div_le_iff₀ (by positivity : 0 < L+1)).mpr
    linarith only [(div_lt_iff₀ hη).mp (show 2/η < L from hl), hη]
  let A := Real.exp (k*L)
  have hA : 1 ≤ A := Real.one_le_exp_iff.mpr (by positivity)
  let B := (k : ℝ)*A
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : 0 < B := mul_pos (by linarith) (by linarith)
  obtain ⟨u, D, ε, hu, hD, hε, herr⟩ := jtScErr B L η hB hL hη
  refine ⟨ε, hε, ?_⟩
  intro S H w hun hw hd hc
  obtain ⟨r, hr⟩ := exists_nat_gt (max B (max (1/ε) (B*S.card)))
  let R : ℝ := r
  obtain ⟨hBR, hr'⟩ := max_le_iff.mp hr.le
  obtain ⟨heR, hall⟩ := max_le_iff.mp hr'
  have hR : 0 < R := hB.trans_le hBR
  have he : 1/R ≤ ε := by
    rw [div_le_iff₀ hR, mul_comm]
    exact (div_le_iff₀ hε).mp heR
  let s := l*r
  have hs' : (s : ℝ) = L*R := Nat.cast_mul l r
  have hs : (s : ℝ)/R = L := by rw [hs', mul_div_cancel_right₀ _ hR.ne']
  have hcap : ∀ f ∈ H, w f ≤ Real.exp (k*(L-(s:ℝ)/R))*w f := by
    intro f hf
    simp [hs]
  obtain ⟨M, hM, _, hdis, hbound⟩ :=
    jtInd S H w k R B A ε u L D hun hw hk hA le_rfl hBR he hd hc hall hu hD rfl
      s hs.le w hw hcap
  refine ⟨M, hM, hdis, ?_⟩
  have hz : jtV H w S = 0 := by
    apply sum_eq_zero
    intro v hv
    simp [max_eq_left (sub_nonpos.mpr (hd v hv))]
  have hp : jtP s R = 1 - 1/(L+1) := by
    unfold jtP
    rw [hs']
    field_simp
    ring
  have hW : (∑ f ∈ H, w f) ≤ (S.card : ℝ) := by
    calc
      _ ≤ (k : ℝ) * ∑ f ∈ H, w f := le_mul_of_one_le_left (sum_nonneg hw) hk'
      _ = ∑ v ∈ S, jtD H w v := (jtDouble k S H w hun).symm
      _ ≤ ∑ _v ∈ S, (1 : ℝ) := sum_le_sum hd
      _ = _ := by simp
  rw [hp, hs, hz, herr] at hbound
  linarith only [hbound, mul_le_mul hfrac hW (sum_nonneg hw) (by positivity)]

-- Integral and fractional Dirac thresholds. Ban pairs of accumulated codegree at least one, and average many fractional matchings.
-- A light independent d-set and a small adjustment of an LP cover protect the minimum-degree hypothesis.
abbrev JuE := Finset ℕ

def juOK (N : ℕ → JuE) (f : JuE) : Prop := ∀ v ∈ f, ∀ u ∈ f, u ∉ N v

noncomputable def juBad (V S T : JuE) (N : ℕ → JuE) (k : ℕ) :=
  (V.powersetCard k).filter (fun f => S ⊆ f ∧ (¬ juOK N f ∨ ¬ Disjoint (f \ S) T))

noncomputable def juI (k d : ℕ) (x : ℝ) (n : ℕ) :=
  (diracMaxR n k d (x*n) : ℝ) / Nat.choose (n-d) (k-d)

noncomputable def juF (k d : ℕ) (x : ℝ) (n : ℕ) :=
  (diracFracMaxR n k d (x*n) : ℝ) / Nat.choose (n-d) (k-d)

-- Finite LP lemmas reused from Audit.A3526 lines 4113-4436 with fresh names, as the original helpers are private.
theorem juLP_isFracMatching_zero (n : ℕ) (F : Finset (Finset ℕ)) :
    isFracMatching n F (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, fun i _ => ?_⟩
  simp

theorem juLP_fracMatchNum_set_nonempty (n : ℕ) (F : Finset (Finset ℕ)) :
    {t : ℝ | ∃ w, isFracMatching n F w ∧ t = ∑ A ∈ F, w A}.Nonempty :=
  ⟨0, fun _ => 0, juLP_isFracMatching_zero n F, by simp⟩

theorem juLP_fracMatchNum_set_bddAbove (n : ℕ) (F : Finset (Finset ℕ)) :
    BddAbove {t : ℝ | ∃ w, isFracMatching n F w ∧ t = ∑ A ∈ F, w A} := by
  refine ⟨(F.card : ℝ), ?_⟩
  rintro t ⟨w, hw, rfl⟩
  calc ∑ A ∈ F, w A ≤ ∑ _A ∈ F, (1 : ℝ) := Finset.sum_le_sum (fun A hA => (hw.1 A hA).2)
    _ = (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem juLP_sum_le_fracMatchNum {n : ℕ} {F : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (hw : isFracMatching n F w) : ∑ A ∈ F, w A ≤ fracMatchNum n F :=
  le_csSup (juLP_fracMatchNum_set_bddAbove n F) ⟨w, hw, rfl⟩

theorem juLP_fracMatchNum_nonneg (n : ℕ) (F : Finset (Finset ℕ)) :
    0 ≤ fracMatchNum n F := by
  have h := juLP_sum_le_fracMatchNum (juLP_isFracMatching_zero n F)
  simpa using h

theorem juLP_fracMatchNum_le_of_cover {n : ℕ} {F : Finset (Finset ℕ)}
    (hFsub : ∀ A ∈ F, A ⊆ Finset.Icc 1 n)
    {y : ℕ → ℝ} (hy0 : ∀ i ∈ Finset.Icc 1 n, 0 ≤ y i)
    (hycov : ∀ A ∈ F, 1 ≤ ∑ i ∈ A, y i) :
    fracMatchNum n F ≤ ∑ i ∈ Finset.Icc 1 n, y i := by
  apply csSup_le (juLP_fracMatchNum_set_nonempty n F)
  rintro t ⟨w, hw, rfl⟩
  have h1 : ∑ A ∈ F, w A ≤ ∑ A ∈ F, w A * (∑ i ∈ A, y i) := by
    apply Finset.sum_le_sum
    intro A hA
    have hnn : 0 ≤ w A := (hw.1 A hA).1
    nlinarith [hycov A hA]
  have hswap : ∑ A ∈ F, w A * (∑ i ∈ A, y i) =
      ∑ i ∈ Finset.Icc 1 n, y i * (∑ A ∈ F.filter (fun A => i ∈ A), w A) := by
    have hA_eq : ∀ A ∈ F, w A * (∑ i ∈ A, y i) =
        ∑ i ∈ Finset.Icc 1 n, if i ∈ A then y i * w A else 0 := by
      intro A hA
      rw [Finset.mul_sum, ← Finset.sum_subset (hFsub A hA) (fun i _ hiA => ite_eq_right hiA)]
      apply Finset.sum_congr rfl
      intro i hiA; rw [ite_eq_left hiA]; ring
    rw [Finset.sum_congr rfl hA_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_filter]
  have h2 : ∑ i ∈ Finset.Icc 1 n, y i * (∑ A ∈ F.filter (fun A => i ∈ A), w A) ≤
      ∑ i ∈ Finset.Icc 1 n, y i := by
    apply Finset.sum_le_sum
    intro i hi
    have hload := hw.2.2 i hi
    have hyn := hy0 i hi
    nlinarith
  linarith

/-- Finite LP duality via Hahn-Banach separation: nu*(F) < t implies a fractional vertex cover of total weight < t. -/
theorem juLP_exists_fracVertexCover_of_fracMatchNum_lt {n : ℕ} {F : Finset (Finset ℕ)}
    (hFsub : ∀ A ∈ F, A ⊆ Finset.Icc 1 n ∧ A.Nonempty)
    {t : ℝ} (ht : fracMatchNum n F < t) :
    ∃ y : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 n, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ A ∈ F, 1 ≤ ∑ i ∈ A, y i) ∧
      (∑ i ∈ Finset.Icc 1 n, y i) < t := by
  have htpos : 0 < t := lt_of_le_of_lt (juLP_fracMatchNum_nonneg n F) ht
  by_cases hFe : F = ∅
  · subst hFe
    refine ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, fun A hA => (Finset.notMem_empty A hA).elim, ?_⟩
    simpa using htpos
  · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
    -- Work in Fin n → ℝ directly
    let L : (↥F → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w i => ∑ e : ↥F, if (i.1 + 1) ∈ e.1 then w e else 0
        map_add' := fun w1 w2 => by
          ext i; simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
        map_smul' := fun c w => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring }
    let Δ : Set (↥F → ℝ) := {w | (∀ e : ↥F, 0 ≤ w e) ∧ ∑ e : ↥F, w e = t}
    let K : Set (Fin n → ℝ) := L '' Δ
    let Q : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i : Fin n, x i ≤ 1}
    have hΔ_conv : Convex ℝ Δ := by
      intro w1 hw1 w2 hw2 a b ha hb hab
      refine ⟨fun e => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hw1.1 e, hw2.1 e], ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hw1.2, hw2.2]
      nlinarith
    have hΔ_compact : IsCompact Δ := by
      have hbox : IsCompact (Set.pi Set.univ (fun _ : ↥F => Set.Icc (0 : ℝ) t)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hsub : Δ ⊆ Set.pi Set.univ (fun _ : ↥F => Set.Icc (0 : ℝ) t) := by
        intro w hw e _
        refine ⟨hw.1 e, ?_⟩
        have hle : w e ≤ ∑ e' : ↥F, w e' :=
          Finset.single_le_sum (fun e' _ => hw.1 e') (Finset.mem_univ e)
        linarith [hw.2]
      have hclosed : IsClosed Δ := by
        have h1 : IsClosed {w : ↥F → ℝ | ∀ e : ↥F, 0 ≤ w e} := by
          rw [show {w : ↥F → ℝ | ∀ e : ↥F, 0 ≤ w e} = ⋂ e : ↥F, {w | 0 ≤ w e} by ext; simp]
          exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
        have hsum_cont : Continuous (fun w : ↥F → ℝ => ∑ e : ↥F, w e) := by
          have hgen : ∀ s : Finset ↥F, Continuous (fun w : ↥F → ℝ => ∑ e ∈ s, w e) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simpa using continuous_const
            | cons a s ha ih =>
              simp_rw [Finset.sum_cons]
              exact (continuous_apply a).add ih
          exact hgen Finset.univ
        have h2 : IsClosed {w : ↥F → ℝ | ∑ e : ↥F, w e = t} :=
          isClosed_eq hsum_cont continuous_const
        exact h1.inter h2
      exact hbox.of_isClosed_subset hclosed hsub
    have hL_cont : Continuous L := L.continuous_of_finiteDimensional
    have hK_conv : Convex ℝ K := hΔ_conv.linear_image L
    have hK_compact : IsCompact K := hΔ_compact.image hL_cont
    have hQ_conv : Convex ℝ Q := by
      intro x hx y hy a b ha hb hab i
      dsimp only [Q] at hx hy ⊢
      change a * x i + b * y i ≤ 1
      nlinarith [hx i, hy i]
    have hQ_closed : IsClosed Q := by
      rw [show Q = ⋂ i : Fin n, {x : Fin n → ℝ | x i ≤ 1} by ext; simp [Q]]
      exact isClosed_iInter (fun i => isClosed_le (continuous_apply i) continuous_const)
    have hdisj : Disjoint K Q := by
      rw [Set.disjoint_left]
      rintro x ⟨w, hwΔ, rfl⟩ hxQ
      let wf : Finset ℕ → ℝ := fun A => if hA : A ∈ F then w ⟨A, hA⟩ else 0
      have hwf_sum : ∑ A ∈ F, wf A = t := by
        have h1 : ∑ A ∈ F, wf A = ∑ e : ↥F, w e := by
          rw [← Finset.sum_coe_sort F wf]
          apply Finset.sum_congr rfl
          intro e _; simp [wf, e.2]
        rw [h1, hwΔ.2]
      have hwf_load : ∀ i ∈ Finset.Icc 1 n, (∑ A ∈ F.filter (fun A => i ∈ A), wf A) ≤ 1 := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        let idx : Fin n := ⟨i - 1, by omega⟩
        have hidx_eq : idx.1 + 1 = i := by dsimp [idx]; omega
        have hEq : ∑ A ∈ F.filter (fun A => i ∈ A), wf A = L w idx := by
          rw [Finset.sum_filter, ← Finset.sum_coe_sort F]
          apply Finset.sum_congr rfl
          intro e _
          dsimp only [wf]
          rw [dite_eq_left e.2, hidx_eq]
        rw [hEq]
        exact hxQ idx
      have hwf_match : isFracMatching n F wf := by
        refine ⟨?_, fun A hA => dite_eq_right hA, hwf_load⟩
        intro A hA
        have hnn : 0 ≤ wf A := by simp [wf, hA, hwΔ.1 ⟨A, hA⟩]
        obtain ⟨a, haA⟩ := (hFsub A hA).2
        have haIcc : a ∈ Finset.Icc 1 n := (hFsub A hA).1 haA
        have hle1 : wf A ≤ ∑ B ∈ F.filter (fun B => a ∈ B), wf B :=
          Finset.single_le_sum (fun B hB => by
            have hBF := (Finset.mem_filter.mp hB).1
            simp [wf, hBF, hwΔ.1 ⟨B, hBF⟩]) (Finset.mem_filter.mpr ⟨hA, haA⟩)
        exact ⟨hnn, le_trans hle1 (hwf_load a haIcc)⟩
      have hle_sup := juLP_sum_le_fracMatchNum hwf_match
      linarith
    obtain ⟨f, u, v, hfK, huv, hfQ⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_compact hQ_conv hQ_closed hdisj
    -- Extract coordinates y0 i = - f (Pi.single i 1)
    let y0 : Fin n → ℝ := fun i => - f (Pi.single i (1 : ℝ))
    have hf_eval : ∀ x : Fin n → ℝ, f x = - ∑ i : Fin n, y0 i * x i := by
      intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [y0]; ring
    have hy0_nn : ∀ i : Fin n, 0 ≤ y0 i := by
      intro i
      by_contra hneg
      push Not at hneg
      have hMpos : 0 < (|v| + 1) / (- y0 i) := div_pos (by positivity) (by linarith)
      let M : ℝ := (|v| + 1) / (- y0 i)
      let x : Fin n → ℝ := (-M) • Pi.single i (1 : ℝ)
      have hMpos' : 0 < M := hMpos
      have hxQ : x ∈ Q := by
        intro j
        change ((-M) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j ≤ 1
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp [Pi.single_eq_same]; linarith
        · simp [Pi.single_eq_of_ne hji]
      have hgt := hfQ x hxQ
      rw [hf_eval] at hgt
      have hsum : ∑ j : Fin n, y0 j * x j = - M * y0 i := by
        have hpt : ∀ j : Fin n, y0 j * x j = if j = i then - M * y0 i else 0 := by
          intro j
          change y0 j * (((-M) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j) = _
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; simp [Pi.single_eq_same]; ring
          · simp [Pi.single_eq_of_ne hji, hji]
        simp [hpt]
      rw [hsum] at hgt
      have hcalc : M * y0 i = -(|v| + 1) := by
        dsimp only [M]
        have hne : y0 i ≠ 0 := by linarith
        field_simp
      have hle : -|v| ≤ v := neg_abs_le v
      have hnegM : - (- M * y0 i) = M * y0 i := by ring
      linarith
    -- All-ones vector is in Q => ∑ y0 i < -v < -u
    have honesQ : (fun _ : Fin n => (1 : ℝ)) ∈ Q := fun _ => le_rfl
    have hsum_y0_lt : ∑ i : Fin n, y0 i < -v := by
      have hgt := hfQ (fun _ => 1) honesQ
      rw [hf_eval] at hgt
      simp only [mul_one] at hgt
      linarith
    have hnegv_pos : 0 < -v := by
      have hnn : 0 ≤ ∑ i : Fin n, y0 i := Finset.sum_nonneg (fun i _ => hy0_nn i)
      linarith
    have hnegu_pos : 0 < -u := by linarith
    -- For every A ∈ F, putting weight t on A gives -u < t * ∑_{i ∈ A} y0
    have hedge_gt : ∀ A ∈ F, -u < t * ∑ i : Fin n, if (i.1 + 1) ∈ A then y0 i else 0 := by
      intro A hA
      let wA : ↥F → ℝ := fun e => if e = ⟨A, hA⟩ then t else 0
      have hwA : wA ∈ Δ := by
        refine ⟨fun e => by dsimp only [wA]; split_ifs <;> linarith, ?_⟩
        dsimp only [wA]; simp
      have hlt := hfK (L wA) ⟨wA, hwA, rfl⟩
      rw [hf_eval] at hlt
      have hLw : ∀ i : Fin n, L wA i = if (i.1 + 1) ∈ A then t else 0 := by
        intro i
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, wA]
        have hpt : ∀ e : ↥F, (if i.1 + 1 ∈ e.1 then (if e = ⟨A, hA⟩ then t else 0) else 0) =
            if e = ⟨A, hA⟩ then (if i.1 + 1 ∈ A then t else 0) else 0 := by
          intro e
          by_cases he : e = ⟨A, hA⟩
          · subst he; simp
          · simp [he]
        simp [hpt]
      have hsum_eq : ∑ i : Fin n, y0 i * L wA i =
          t * ∑ i : Fin n, if (i.1 + 1) ∈ A then y0 i else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; rw [hLw i]; split_ifs <;> ring
      rw [hsum_eq] at hlt
      linarith
    -- Rescale and cap at 1 via yRaw
    let yRaw : ℕ → ℝ := fun j =>
      if hj : 1 ≤ j ∧ j ≤ n then (t / (-u)) * y0 ⟨j - 1, by omega⟩ else 0
    have hyRaw_nn : ∀ j, 0 ≤ yRaw j := by
      intro j; dsimp only [yRaw]
      split_ifs with hj
      · exact mul_nonneg (div_nonneg (le_of_lt htpos) (le_of_lt hnegu_pos)) (hy0_nn _)
      · exact le_rfl
    let y : ℕ → ℝ := fun j => min (yRaw j) 1
    have hyRaw_eval : ∀ i : Fin n, yRaw (i.1 + 1) = (t / (-u)) * y0 i := by
      intro i
      have hcond : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by have := i.2; omega⟩
      dsimp only [yRaw]
      rw [dite_eq_left hcond]
      have hfin : (⟨i.1 + 1 - 1, by have := i.2; omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_cancel i.1 1)
      rw [hfin]
    refine ⟨y, ?_, ?_, ?_⟩
    · intro j _
      exact ⟨le_min (hyRaw_nn j) zero_le_one, min_le_right _ _⟩
    · intro A hA
      by_cases hex : ∃ j ∈ A, 1 ≤ yRaw j
      · rcases hex with ⟨j, hjA, hjge⟩
        have h1 : y j = 1 := min_eq_right hjge
        have hle : y j ≤ ∑ i ∈ A, y i :=
          Finset.single_le_sum (fun i _ => le_min (hyRaw_nn i) zero_le_one) hjA
        linarith
      · push Not at hex
        have hsum_y : ∑ j ∈ A, y j = (t / (-u)) * ∑ i : Fin n, if (i.1 + 1) ∈ A then y0 i else 0 := by
          have hA_eq : ∑ j ∈ A, y j = ∑ j ∈ Finset.Icc 1 n, if j ∈ A then yRaw j else 0 := by
            rw [← Finset.sum_subset (hFsub A hA).1 (fun j _ hjA => ite_eq_right hjA)]
            apply Finset.sum_congr rfl
            intro j hjA
            rw [ite_eq_left hjA]
            exact min_eq_left (le_of_lt (hex j hjA))
          have hbij : (∑ j ∈ Finset.Icc 1 n, if j ∈ A then yRaw j else 0) =
              ∑ i : Fin n, if (i.1 + 1) ∈ A then (t / (-u)) * y0 i else 0 := by
            symm
            refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩
            · intro i1 _ i2 _ hEq; exact Fin.ext (by omega)
            · intro j hj
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
              exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hj1⟩
            · intro i _
              rw [hyRaw_eval i]
          rw [hA_eq, hbij, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _; split_ifs <;> ring
        rw [hsum_y]
        have hg := hedge_gt A hA
        have hstep : (t / (-u)) * ∑ i : Fin n, (if i.1 + 1 ∈ A then y0 i else 0) =
            (t * ∑ i : Fin n, (if i.1 + 1 ∈ A then y0 i else 0)) / (-u) := by ring
        rw [hstep, le_div_iff₀ hnegu_pos]
        linarith
    · have hle_raw : ∑ j ∈ Finset.Icc 1 n, y j ≤ (t / (-u)) * ∑ i : Fin n, y0 i := by
        have hbij : (∑ i : Fin n, (t / (-u)) * y0 i) = ∑ j ∈ Finset.Icc 1 n, yRaw j := by
          refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩
          · intro i1 _ i2 _ hEq; exact Fin.ext (by omega)
          · intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
            exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hj1⟩
          · intro i _; exact (hyRaw_eval i).symm
        rw [Finset.mul_sum, hbij]
        exact Finset.sum_le_sum (fun j _ => min_le_left _ _)
      have hlt_t : (t / (-u)) * ∑ i : Fin n, y0 i < t := by
        have h1 : (t / (-u)) * ∑ i : Fin n, y0 i < (t / (-u)) * (-u) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos htpos hnegu_pos)
        have hu_ne : u ≠ 0 := by linarith
        have h2 : (t / (-u)) * (-u) = t := by field_simp
        linarith
      linarith

theorem juCtWitness (S T f : JuE) (N : ℕ → JuE) (hok : juOK N S)
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) (hir : ∀ i, i ∉ N i)
    (hbad : ¬ juOK N f ∨ ¬ Disjoint (f \ S) T) :
    ∃ i ∈ f \ S, i ∈ T ∨ ∃ j ∈ f, j ≠ i ∧ i ∈ N j := by
  rcases hbad with h | h
  · unfold juOK at h
    push Not at h
    obtain ⟨v, hv, u, hu, huv⟩ := h
    have hne : u ≠ v := by rintro rfl; exact hir _ huv
    by_cases huS : u ∈ S
    · have hvS : v ∉ S := fun hvS => hok v hvS u huS huv
      exact ⟨v, mem_sdiff.mpr ⟨hv, hvS⟩, Or.inr ⟨u, hu, hne, (hsym u v).mp huv⟩⟩
    · exact ⟨u, mem_sdiff.mpr ⟨hu, huS⟩, Or.inr ⟨v, hv, hne.symm, huv⟩⟩
  · obtain ⟨i, hi, hiT⟩ := not_disjoint_iff.mp h
    exact ⟨i, hi, Or.inl hiT⟩

theorem juCount (V S T : JuE) (N : ℕ → JuE) (k d D : ℕ)
    (hS : S ⊆ V) (_hT : T ⊆ V) (hs : S.card = d) (ht : T.card = d)
    (hd : d < k) (_hk : k ≤ V.card) (hok : juOK N S)
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) (hir : ∀ i, i ∉ N i)
    (hD : ∀ i ∈ V, (N i).card ≤ D) :
    (juBad V S T N k).card ≤ Nat.choose (V.card - d) (k-d-1) * (d + k*D) := by
  let R := (V \ S).powersetCard (k-d-1)
  let G (X : JuE) := (T ∪ (S ∪ X).biUnion N).image (fun i => insert i X ∪ S)
  have hcover : juBad V S T N k ⊆ R.biUnion G := by
    intro f hf
    obtain ⟨hf, hSf, hbad⟩ := mem_filter.mp hf
    obtain ⟨hfV, hfk⟩ := mem_powersetCard.mp hf
    obtain ⟨i, hi, hiBad⟩ := juCtWitness S T f N hok hsym hir hbad
    let X := (f \ S).erase i
    have hX : X ∈ R := by
      refine mem_powersetCard.mpr ⟨(erase_subset i _).trans (sdiff_subset_sdiff_left S hfV), ?_⟩
      rw [card_erase_of_mem hi, card_sdiff_of_subset hSf, hfk, hs]
    refine mem_biUnion.mpr ⟨X, hX, mem_image.mpr ⟨i, mem_union.mpr ?_, ?_⟩⟩
    · refine hiBad.imp_right ?_
      rintro ⟨j, hj, hji, hij⟩
      refine mem_biUnion.mpr ⟨j, mem_union.mpr ?_, hij⟩
      exact or_iff_not_imp_left.mpr fun hjS => mem_erase.mpr ⟨hji, mem_sdiff.mpr ⟨hj, hjS⟩⟩
    · exact (congrArg (· ∪ S) (insert_erase hi)).trans (sdiff_union_of_subset hSf)
  have hG : ∀ X ∈ R, (G X).card ≤ d + k*D := by
    intro X hX
    obtain ⟨hXV, hx⟩ := mem_powersetCard.mp hX
    have hsub : S ∪ X ⊆ V := union_subset hS (hXV.trans sdiff_subset)
    have hsize : (S ∪ X).card ≤ k := (card_union_le S X).trans (by omega)
    have hN := card_biUnion_le_card_mul (S ∪ X) N D (fun i hi => hD i (hsub hi))
    exact card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add ht.le (hN.trans (Nat.mul_le_mul_right D hsize))))
  refine (card_le_card hcover).trans ((card_biUnion_le_card_mul R G (d + k*D) hG).trans ?_)
  unfold R
  rw [card_powersetCard, card_sdiff_of_subset hS, hs]

theorem juLight (V : JuE) (N : ℕ → JuE) (d D : ℕ) (y : ℕ → ℝ)
    (hy : ∀ v ∈ V, 0 ≤ y v ∧ y v ≤ 1)
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) (hir : ∀ i, i ∉ N i)
    (hD : ∀ i ∈ V, (N i).card ≤ D) (hn : d*(D+1) ≤ V.card) :
    ∃ S ⊆ V, S.card = d ∧ juOK N S ∧ ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      (∀ i ∈ S, y i ≤ a) ∧
      (∑ i ∈ V, max a (y i)) ≤ (∑ i ∈ V, y i) + (d : ℝ)*(D+1) := by
  induction d generalizing V with
  | zero =>
    refine ⟨∅, empty_subset _, card_empty, by simp [juOK], 0, le_rfl, zero_le_one, by simp, ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact sum_le_sum fun i hi => max_le (hy i hi).1 le_rfl
  | succ d ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨i, hi, hmin⟩ := exists_min_image V y (card_pos.mp (by omega))
    let U := V \ insert i (N i)
    have hU : U ⊆ V := sdiff_subset
    have hc : (V \ U).card ≤ D+1 := by
      have hsub : V \ U ⊆ insert i (N i) := by
        intro j hj
        obtain ⟨hjV, hjU⟩ := mem_sdiff.mp hj
        exact by_contra fun h => hjU (mem_sdiff.mpr ⟨hjV, h⟩)
      exact (card_le_card hsub).trans
        ((card_insert_le i (N i)).trans (Nat.add_le_add_right (hD i hi) 1))
    have hn' : d*(D+1) ≤ U.card := by
      have h := card_sdiff_add_card_eq_card hU
      omega
    obtain ⟨S, hS, hcard, hok, a, ha0, ha1, hya, hsum⟩ :=
      ih U (fun j hj => hy j (hU hj)) (fun j hj => hD j (hU hj)) hn'
    have hfree (j) (hj : j ∈ S) : j ∉ insert i (N i) := (mem_sdiff.mp (hS hj)).2
    have hiS : i ∉ S := fun h => hfree i h (mem_insert_self _ _)
    have hnbr (j) (hj : j ∈ S) : j ∉ N i := fun h => hfree j hj (mem_insert_of_mem h)
    let b := max a (y i)
    have hb1 : b ≤ 1 := max_le ha1 (hy i hi).2
    refine ⟨insert i S, insert_subset hi (hS.trans hU), ?_, ?_, b,
      ha0.trans (le_max_left _ _), hb1, ?_, ?_⟩
    · rw [card_insert_of_notMem hiS, hcard]
    · intro j hj k hk
      rcases mem_insert.mp hj with rfl | hjS <;> rcases mem_insert.mp hk with rfl | hkS
      · exact hir _
      · exact hnbr _ hkS
      · exact fun h => hnbr _ hjS ((hsym _ _).mp h)
      · exact hok _ hjS _ hkS
    · intro j hj
      rcases mem_insert.mp hj with rfl | hjS
      · exact le_max_right _ _
      · exact (hya j hjS).trans (le_max_left _ _)
    · have he : (∑ j ∈ U, max b (y j)) = ∑ j ∈ U, max a (y j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [show b = max a (y i) from rfl, max_assoc, max_eq_right (hmin j (hU hj))]
      have hrest : (∑ j ∈ V \ U, max b (y j)) ≤ (D : ℝ)+1 := by
        calc
          _ ≤ ∑ _j ∈ V \ U, (1 : ℝ) :=
            sum_le_sum fun j hj => max_le hb1 (hy j (mem_sdiff.mp hj).1).2
          _ = ((V \ U).card : ℝ) := by simp
          _ ≤ _ := by exact_mod_cast hc
      have hnonneg : 0 ≤ ∑ j ∈ V \ U, y j :=
        sum_nonneg fun j hj => (hy j (mem_sdiff.mp hj).1).1
      rw [← sum_sdiff (f := fun j => max b (y j)) hU, ← sum_sdiff (f := y) hU, he,
        Nat.cast_succ]
      linarith only [hsum, hrest, hnonneg]

theorem juSwitch (n k d : ℕ) (H : Finset JuE) (N : ℕ → JuE)
    (S T : JuE) (y : ℕ → ℝ) (a : ℝ) (hH : H ⊆ kSubsets n k)
    (hT : T ∈ kSubsets n d) (hs : S.card = d) (hy : ∀ i ∈ S, y i ≤ a)
    (hc : ∀ f ∈ H, juOK N f → 1 ≤ ∑ i ∈ f, y i) :
    let G := (kSubsets n k).filter fun f => 1 ≤ ∑ i ∈ f, max a (y i)
    (H.filter fun f => S ⊆ f).card ≤ (G.filter fun f => T ⊆ f).card +
      (juBad (Icc 1 n) S T N k).card := by
  intro G
  let U := H.filter (fun f => S ⊆ f)
  let B := juBad (Icc 1 n) S T N k
  let φ := fun f : JuE => (f \ S) ∪ T
  have hgood (f) (hf : f ∈ U \ B) :
      f ∈ H ∧ S ⊆ f ∧ juOK N f ∧ Disjoint (f \ S) T := by
    obtain ⟨hfU, hfB⟩ := mem_sdiff.mp hf
    obtain ⟨hfH, hSf⟩ := mem_filter.mp hfU
    refine ⟨hfH, hSf, ?_, ?_⟩
    · exact by_contra fun h => hfB (mem_filter.mpr ⟨hH hfH, hSf, Or.inl h⟩)
    · exact by_contra fun h => hfB (mem_filter.mpr ⟨hH hfH, hSf, Or.inr h⟩)
  have hrec (f) (hf : f ∈ U \ B) : (φ f \ T) ∪ S = f := by
    obtain ⟨_, hSf, _, hdis⟩ := hgood f hf
    have he : φ f \ T = f \ S := by
      ext j
      constructor
      · intro hj
        obtain ⟨hj', hjT⟩ := mem_sdiff.mp hj
        exact (mem_union.mp hj').resolve_right hjT
      · intro hj
        exact mem_sdiff.mpr ⟨mem_union_left _ hj, disjoint_left.mp hdis hj⟩
    rw [he, sdiff_union_of_subset hSf]
  have hle : U.card ≤ (U \ B).card + B.card := by
    refine (card_le_card ?_).trans (card_union_le (U \ B) B)
    intro f hf
    by_cases hfB : f ∈ B
    · exact mem_union_right _ hfB
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hf, hfB⟩)
  refine hle.trans (Nat.add_le_add_right ?_ _)
  refine card_le_card_of_injOn φ ?_ ?_
  · intro f hf
    obtain ⟨hfH, hSf, hok, hdis⟩ := hgood f hf
    obtain ⟨hfV, hfk⟩ := mem_powersetCard.mp (hH hfH)
    obtain ⟨hTV, hTd⟩ := mem_powersetCard.mp hT
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (sdiff_subset.trans hfV) hTV, ?_⟩, ?_⟩, subset_union_right⟩
    · rw [show φ f = (f \ S) ∪ T from rfl, card_union_of_disjoint hdis,
        hTd, ← hs, card_sdiff_add_card_eq_card hSf, hfk]
    · refine (hc f hfH hok).trans ?_
      rw [show φ f = (f \ S) ∪ T from rfl, sum_union hdis, ← sum_sdiff (f := y) hSf]
      refine add_le_add (sum_le_sum fun i _ => le_max_right _ _) ?_
      calc
        _ ≤ ∑ _i ∈ S, a := sum_le_sum hy
        _ = ∑ _i ∈ T, a := by rw [sum_const, sum_const, hs, hTd]
        _ ≤ _ := sum_le_sum fun i _ => le_max_left _ _
  · intro f hf g hg he
    exact (hrec f hf).symm.trans ((congrArg (fun u => (u \ T) ∪ S) he).trans (hrec g hg))

theorem juCtMinLe (n d : ℕ) (H : Finset JuE) (S : JuE) (hS : S ∈ kSubsets n d) :
    minDeg n d H ≤ (H.filter fun f => S ⊆ f).card := by
  have hne : (kSubsets n d).Nonempty := ⟨S, hS⟩
  rw [minDeg, dite_eq_left hne]
  exact inf'_le (fun U : JuE => (H.filter fun f => U ⊆ f).card) hS

theorem juCtMinAt (n d : ℕ) (G : Finset JuE) (hne : (kSubsets n d).Nonempty) :
    ∃ T ∈ kSubsets n d, minDeg n d G = (G.filter fun f => T ⊆ f).card := by
  rw [minDeg, dite_eq_left hne]
  exact exists_mem_eq_inf' hne (fun T : JuE => (G.filter fun f => T ⊆ f).card)

theorem juMin (n k d D : ℕ) (H : Finset JuE) (N : ℕ → JuE) (y : ℕ → ℝ)
    (hH : H ⊆ kSubsets n k) (hd : d < k) (hk : k ≤ n)
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) (hir : ∀ i, i ∉ N i)
    (hD : ∀ i ∈ Icc 1 n, (N i).card ≤ D) (hn : d*(D+1) ≤ n)
    (hy : ∀ i ∈ Icc 1 n, 0 ≤ y i ∧ y i ≤ 1)
    (hc : ∀ f ∈ H, juOK N f → 1 ≤ ∑ i ∈ f, y i) :
    ∃ a : ℝ, 0 ≤ a ∧
      (∑ i ∈ Icc 1 n, max a (y i)) ≤ (∑ i ∈ Icc 1 n, y i) + (d : ℝ)*(D+1) ∧
      minDeg n d H ≤ minDeg n d ((kSubsets n k).filter fun f => 1 ≤ ∑ i ∈ f, max a (y i)) +
        Nat.choose (n-d) (k-d-1) * (d+k*D) := by
  have hV : (Icc 1 n).card = n := by simp
  obtain ⟨S, hS, hs, hok, a, ha, _, hya, hsum⟩ :=
    juLight (Icc 1 n) N d D y hy hsym hir hD (by rwa [hV])
  refine ⟨a, ha, hsum, ?_⟩
  let G := (kSubsets n k).filter fun f => 1 ≤ ∑ i ∈ f, max a (y i)
  have hSd : S ∈ kSubsets n d := mem_powersetCard.mpr ⟨hS, hs⟩
  obtain ⟨T, hT, hmin⟩ := juCtMinAt n d G ⟨S, hSd⟩
  obtain ⟨hTV, ht⟩ := mem_powersetCard.mp hT
  have hbad := juCount (Icc 1 n) S T N k d D hS hTV hs ht hd (by rwa [hV]) hok hsym hir hD
  rw [hV] at hbad
  calc
    minDeg n d H ≤ (H.filter fun f => S ⊆ f).card := juCtMinLe n d H S hSd
    _ ≤ (G.filter fun f => T ⊆ f).card + (juBad (Icc 1 n) S T N k).card :=
      juSwitch n k d H N S T y a hH hT hs hya hc
    _ ≤ minDeg n d G + Nat.choose (n-d) (k-d-1) * (d+k*D) := Nat.add_le_add hmin.ge hbad

theorem juSafe (n k d D : ℕ) (H : Finset JuE) (t r : ℝ)
    (hH : H ⊆ kSubsets n k) (hd : d < k) (hk : k ≤ n)
    (hn : d*(D+1) ≤ n) (ht : t + (d:ℝ)*(D+1) ≤ r)
    (h : diracFracMaxR n k d r + Nat.choose (n-d) (k-d-1)*(d+k*D) < minDeg n d H)
    (N : ℕ → JuE) (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i) (hir : ∀ i, i ∉ N i)
    (hD : ∀ i ∈ Icc 1 n, (N i).card ≤ D) :
    ∃ z, isFracMatching n H z ∧ (∀ f ∈ H, ¬ juOK N f → z f = 0) ∧
      t ≤ ∑ f ∈ H, z f := by
  let J := H.filter (juOK N)
  have hJ : ∀ f ∈ J, f ⊆ Icc 1 n ∧ f.Nonempty := by
    intro f hf
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hH (mem_filter.mp hf).1)
    exact ⟨hs, card_pos.mp (by omega)⟩
  have hsum : ∀ z, isFracMatching n J z → ∀ P : JuE → Prop, ∀ [DecidablePred P],
      (∑ f ∈ H with P f, z f) = ∑ f ∈ J with P f, z f := by
    intro z hz P _
    symm
    refine sum_subset (filter_subset_filter P (filter_subset (juOK N) H)) ?_
    exact fun f hf hj => hz.2.1 _ fun hfj => hj (mem_filter.mpr ⟨hfj,(mem_filter.mp hf).2⟩)
  by_cases hb : ∃ z, isFracMatching n J z ∧ t ≤ ∑ f ∈ J, z f
  · obtain ⟨z,hz,htz⟩ := hb
    refine ⟨z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro f _
      by_cases hj : f ∈ J
      · exact hz.1 f hj
      · rw [hz.2.1 f hj]; simp
    · exact fun f hf => hz.2.1 f fun hj => hf (mem_filter.mp hj).1
    · intro v hv
      rw [hsum z hz (fun f => v ∈ f)]
      exact hz.2.2 v hv
    · exact fun f _ hf => hz.2.1 f fun hj => hf (mem_filter.mp hj).2
    · exact htz.trans_eq (by simpa using (hsum z hz (fun _ => True)).symm)
  have hf : fracMatchNum n J ≤ t := by
    apply csSup_le (juLP_fracMatchNum_set_nonempty n J)
    rintro u ⟨z,hz,rfl⟩
    exact le_of_not_ge fun hh => hb ⟨z,hz,hh⟩
  obtain ⟨y,hy,hc,hs⟩ := juLP_exists_fracVertexCover_of_fracMatchNum_lt hJ
    (lt_add_of_le_of_pos hf zero_lt_one)
  obtain ⟨a,ha,hcost,hdeg⟩ := juMin n k d D H N y hH hd hk hsym hir hD hn hy
    (fun f hf hok => hc f (mem_filter.mpr ⟨hf,hok⟩))
  let G := (kSubsets n k).filter fun f => 1 ≤ ∑ i ∈ f, max a (y i)
  have hG : G ⊆ kSubsets n k := filter_subset _ _
  have hcov : fracMatchNum n G ≤ ∑ i ∈ Icc 1 n, max a (y i) :=
    juLP_fracMatchNum_le_of_cover (fun i hi => (mem_powersetCard.mp (hG hi)).1)
      (fun i _ => ha.trans (le_max_left ..)) (fun i hi => (mem_filter.mp hi).2)
  have hbnd : minDeg n d G ≤ diracFracMaxR n k d r := by
    unfold diracFracMaxR
    exact le_sup (f := minDeg n d) (mem_filter.mpr ⟨mem_powerset.mpr hG, by linarith⟩)
  exact (h.not_ge (hdeg.trans (Nat.add_le_add_right hbnd _))).elim

theorem juSumD (H : Finset JuE) (v : ℕ) (w z : JuE → ℝ) :
    jtD H (fun f => w f + z f) v = jtD H w v + jtD H z v := by
  simp only [jtD, sum_add_distrib]

theorem juSumC (H : Finset JuE) (v u : ℕ) (w z : JuE → ℝ) :
    jtC H (fun f => w f + z f) v u = jtC H w v u + jtC H z v u := by
  simp only [jtC, sum_add_distrib]

theorem juDeg (H : Finset JuE) (V : JuE) (k j : ℕ) (v : ℕ) (w : JuE → ℝ)
    (hu : ∀ f ∈ H, f ⊆ V ∧ f.card = k)
    (hw : ∀ f ∈ H, 0 ≤ w f) (hd : jtD H w v ≤ j) :
    (V.filter (fun u => v ≠ u ∧ 1 ≤ jtC H w v u)).card ≤ k*j := by
  let T := V.filter (fun u => v ≠ u ∧ 1 ≤ jtC H w v u)
  suffices (T.card:ℝ) ≤ (k:ℝ)*j by exact_mod_cast this
  calc
    _ = ∑ _u ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ u ∈ T, jtC H w v u :=
      sum_le_sum fun u hu' => (mem_filter.mp hu').2.2
    _ ≤ (k:ℝ) * jtD H w v := by
      simp only [jtC, jtD, sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun f hf => ?_
      by_cases h : v ∈ f
      · simp only [h, true_and, ite_true, ← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hw _ hf)
        exact_mod_cast (card_le_card (show T.filter (fun i => i ∈ f) ⊆ f from
          fun i hi => (mem_filter.mp hi).2)).trans (hu f hf).2.le
      · simp [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem juPack (n k D : ℕ) (H : Finset JuE) (t : ℝ)
    (hu : ∀ f ∈ H, f ⊆ Icc 1 n ∧ f.card = k)
    (h : ∀ N : ℕ → JuE, (∀ i j, i ∈ N j ↔ j ∈ N i) → (∀ i, i ∉ N i) →
      (∀ i ∈ Icc 1 n, (N i).card ≤ k*D) →
      ∃ z, isFracMatching n H z ∧ (∀ f ∈ H, ¬ juOK N f → z f = 0) ∧
      t ≤ ∑ f ∈ H, z f) (j : ℕ) (hj : j ≤ D) :
    ∃ w, (∀ f ∈ H, 0 ≤ w f) ∧ (∀ v ∈ Icc 1 n, jtD H w v ≤ j) ∧
      (∀ v ∈ Icc 1 n, ∀ u ∈ Icc 1 n, v ≠ u → jtC H w v u ≤ 2) ∧
      j*t ≤ ∑ f ∈ H, w f := by
  induction j with
  | zero => exact ⟨fun _ => 0, by simp [jtD, jtC]⟩
  | succ j ih =>
    obtain ⟨w,hw,hd,hc,ht⟩ := ih (by omega)
    let N := fun v => (Icc 1 n).filter fun u => v ∈ Icc 1 n ∧ v ≠ u ∧ 1 ≤ jtC H w v u
    have hn : ∀ i j, i ∈ N j ↔ j ∈ N i := by
      intro i j
      have he : jtC H w i j = jtC H w j i := by simp only [jtC, and_comm]
      simp only [N, mem_filter, he, ne_eq]; tauto
    have hn' : ∀ i, i ∉ N i := by simp [N]
    have hn'' : ∀ i ∈ Icc 1 n, (N i).card ≤ k*D := by
      intro i hi
      simpa only [N, hi, true_and] using (juDeg H _ k j i w hu hw (hd i hi)).trans
        (Nat.mul_le_mul_left k (by omega : j ≤ D))
    obtain ⟨z,hz,hs,htz⟩ := h N hn hn' hn''
    refine ⟨fun f => w f + z f, fun f hf => add_nonneg (hw f hf) (hz.1 f hf).1, ?_, ?_, ?_⟩
    · intro v hv
      rw [juSumD, Nat.cast_succ]
      exact add_le_add (hd v hv) (hz.2.2 v hv)
    · intro v hv u hu' hne
      rw [juSumC]
      by_cases h1 : 1 ≤ jtC H w v u
      · have hi : u ∈ N v := mem_filter.mpr ⟨hu',hv,hne,h1⟩
        have hz0 : jtC H z v u = 0 := by
          refine sum_eq_zero fun f hf => ?_
          obtain ⟨hf, hvf, huf⟩ := mem_filter.mp hf
          exact hs f hf fun hf' => hf' v hvf u huf hi
        rw [hz0, add_zero]; exact hc v hv u hu' hne
      · have hle : jtC H z v u ≤ jtD H z v := by
          exact sum_le_sum_of_subset_of_nonneg
            (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.1⟩)
            fun i hi _ => (hz.1 i (mem_filter.mp hi).1).1
        linarith [hle.trans (hz.2.2 v hv)]
    · rw [Nat.cast_succ, add_mul, one_mul, sum_add_distrib]
      exact add_le_add ht htz

theorem juRound (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∀ (n : ℕ) (H : Finset JuE) (t : ℝ),
    H ⊆ kSubsets n k →
    (∀ N : ℕ → JuE, (∀ i j, i ∈ N j ↔ j ∈ N i) → (∀ i, i ∉ N i) →
      (∀ i ∈ Icc 1 n, (N i).card ≤ k*D) →
      ∃ z, isFracMatching n H z ∧ (∀ f ∈ H, ¬ juOK N f → z f = 0) ∧
      t ≤ ∑ f ∈ H, z f) →
    t ≤ (matchNum H : ℝ) + η*n := by
  obtain ⟨ε, hε, hmatch⟩ := jtMatch k η hk hη
  obtain ⟨D, hD⟩ := exists_nat_gt (2/ε)
  have hD0 : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hsmall : 2 / (D : ℝ) ≤ ε := by
    rw [div_le_iff₀ hD0, mul_comm]
    exact (div_le_iff₀ hε).mp hD.le
  refine ⟨D, by exact_mod_cast hD0, ?_⟩
  intro n H t hH h
  have hu : ∀ f ∈ H, f ⊆ Icc 1 n ∧ f.card = k :=
    fun f hf => mem_powersetCard.mp (hH hf)
  obtain ⟨w, hw, hd, hc, ht⟩ := juPack n k D H t hu h D le_rfl
  let z := fun f => w f / D
  have hz : ∀ f ∈ H, 0 ≤ z f := fun f hf => div_nonneg (hw f hf) hD0.le
  have hdz : ∀ v ∈ Icc 1 n, jtD H z v ≤ 1 := by
    intro v hv
    simp only [jtD, z, ← sum_div]
    exact (div_le_one hD0).mpr (hd v hv)
  have hcz : ∀ v ∈ Icc 1 n, ∀ u ∈ Icc 1 n, v ≠ u → jtC H z v u ≤ ε := by
    intro v hv u hu' hne
    simp only [jtC, z, ← sum_div]
    exact (div_le_div_of_nonneg_right (hc v hv u hu' hne) hD0.le).trans hsmall
  obtain ⟨M, hMH, hm, hsum⟩ := hmatch (Icc 1 n) H z hu hz hdz hcz
  have hnum : M.card ≤ matchNum H := by
    unfold matchNum
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hMH, hm⟩)
  have htz : t ≤ ∑ f ∈ H, z f := by
    simp only [z, ← sum_div]
    rw [le_div_iff₀ hD0, mul_comm]
    exact ht
  rw [show (Icc 1 n).card = n by simp [Nat.card_Icc]] at hsum
  exact htz.trans (hsum.trans (add_le_add_left (Nat.cast_le.mpr hnum) _))

theorem juError (k d D : ℕ) (δ : ℝ) (hd : d < k) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.choose (n-d) (k-d-1) : ℝ) * (d + (k : ℝ)*D) ≤
        δ * Nat.choose (n-d) (k-d) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((d : ℝ) + k*D) * ((k-d : ℕ) : ℝ) / δ)
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  have hg : (N : ℝ) ≤ ((n-d-(k-d-1) : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ n-d-(k-d-1) by omega)
  have hbound := (div_le_iff₀ hδ).mp (hN.le.trans hg)
  have hrel : (Nat.choose (n-d) (k-d) : ℝ) * ((k-d : ℕ) : ℝ) =
      (Nat.choose (n-d) (k-d-1) : ℝ) * ((n-d-(k-d-1) : ℕ) : ℝ) := by
    have h := Nat.choose_succ_right_eq (n-d) (k-d-1)
    rw [show k-d-1+1 = k-d by omega] at h
    exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < ((k-d : ℕ) : ℝ) by
    exact_mod_cast Nat.sub_pos_of_lt hd)
  rw [mul_assoc, mul_assoc δ, hrel, mul_comm δ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

theorem juFin (n k d D : ℕ) (x y δ η : ℝ)
    (hk : k ≤ n) (hd : d < k)
    (hn : d*(k*D+1) ≤ n)
    (herr : (Nat.choose (n-d) (k-d-1) : ℝ) * (d + (k : ℝ)*(↑(k*D):ℝ)) ≤
        δ * Nat.choose (n-d) (k-d))
    (hy : x*n + 1 + η*n + (d:ℝ)*((↑(k*D):ℝ)+1) ≤ y*n)
    (hr : ∀ (H : Finset JuE) (t : ℝ), H ⊆ kSubsets n k →
    (∀ N : ℕ → JuE, (∀ i j, i ∈ N j ↔ j ∈ N i) → (∀ i, i ∉ N i) →
      (∀ i ∈ Icc 1 n, (N i).card ≤ k*D) →
      ∃ z, isFracMatching n H z ∧ (∀ f ∈ H, ¬ juOK N f → z f = 0) ∧
      t ≤ ∑ f ∈ H, z f) →
    t ≤ (matchNum H : ℝ) + η*n) :
    juI k d x n ≤ juF k d y n + δ := by
  have hmax : diracMaxR n k d (x*n) ≤ diracFracMaxR n k d (y*n) +
      Nat.choose (n-d) (k-d-1)*(d+k*(k*D)) := by
    unfold diracMaxR
    apply Finset.sup_le_iff.mpr
    intro H hH
    obtain ⟨hpow, hsmall⟩ := mem_filter.mp hH
    have hsub := mem_powerset.mp hpow
    by_contra! h
    have ht := hr H (x*n+1+η*n) hsub
      (juSafe n k d (k*D) H _ (y*n) hsub hd hk hn hy h)
    exact (not_le.mpr (add_lt_add_left hsmall (η*n))) ht
  have hp : (0 : ℝ) < Nat.choose (n-d) (k-d) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hk d)
  unfold juI juF
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  refine le_trans ?_ (add_le_add_right herr _)
  exact_mod_cast hmax

theorem juUpper (k d : ℕ) (x y δ : ℝ) (hk : 1 ≤ k) (hd : d < k)
    (_hx : 0 ≤ x) (hxy : x < y) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, juI k d x n ≤ juF k d y n + δ := by
  let η := (y-x)/2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨D,_,hr⟩ := juRound k η hk hη
  let C : ℝ := 1 + (d:ℝ)*((↑(k*D):ℝ)+1)
  obtain ⟨n₀,hn⟩ := exists_nat_gt (C/η)
  filter_upwards [juError k d (k*D) δ hd hδ, eventually_ge_atTop k,
      eventually_ge_atTop (d*(k*D+1)), eventually_ge_atTop n₀] with n he hk' hd' hn'
  have hc : C ≤ (n:ℝ)*η := by
    apply (div_le_iff₀ hη).mp
    exact hn.le.trans (by exact_mod_cast hn')
  refine juFin n k d D x y δ η hk' hd hd' he ?_ (hr n)
  unfold C η at *
  linarith

-- [REPAIR] L551 gives only the upper bound on x. L530-531 use maxima whose admissible families eventually vanish for negative x. The frozen claim takes the meaningful range x ≥ 0 as in L666. With the convention sup of no naturals is zero the missing range also holds, proved here.
theorem juNegative (k d : ℕ) (x : ℝ) (hx : x < 0) : cStar k d x = cInt k d x := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / -x)
  unfold cStar cInt
  apply limsup_congr
  filter_upwards [eventually_ge_atTop m] with n hn
  have ht : x*n + 1 ≤ 0 := by
    have hl := (div_lt_iff₀ (by linarith : 0 < -x)).mp
      (hm.trans_le (show (m:ℝ) ≤ n by exact_mod_cast hn))
    linarith
  have h1 : diracFracMaxR n k d (x*n) = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold diracFracMaxR
    refine Finset.sup_le_iff.mpr fun F hF => ?_
    exact ((juLP_fracMatchNum_nonneg n F).not_gt ((mem_filter.mp hF).2.trans_le ht)).elim
  have h2 : diracMaxR n k d (x*n) = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold diracMaxR
    refine Finset.sup_le_iff.mpr fun F hF => ?_
    exact ((Nat.cast_nonneg (α := ℝ) (matchNum F)).not_gt ((mem_filter.mp hF).2.trans_le ht)).elim
  rw [h1,h2]

theorem juLmMatch (n : ℕ) (F : Finset JuE) :
    (matchNum F : ℝ) ≤ fracMatchNum n F := by
  let Ms := F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hne : Ms.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨M, hm, heq⟩ := exists_mem_eq_sup Ms hne Finset.card
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hm
  have hmf := mem_powerset.mp hsub
  let w : JuE → ℝ := fun A => if A ∈ M then 1 else 0
  have hw : isFracMatching n F w := by
    refine ⟨fun A _ => by unfold w; split <;> simp, ?_, ?_⟩
    · exact fun A ha => ite_eq_right (fun ham => ha (hmf ham))
    · intro i _
      unfold w
      rw [sum_boole]
      norm_cast
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha', ham⟩ := mem_filter.mp ha
      obtain ⟨hb', hbm⟩ := mem_filter.mp hb
      by_contra hne'
      exact disjoint_left.mp (hdis A ham B hbm hne') (mem_filter.mp ha').2 (mem_filter.mp hb').2
  have hsum : (matchNum F : ℝ) = ∑ A ∈ F, w A := by
    have hfilter : F.filter (· ∈ M) = M := by
      ext A
      exact mem_filter.trans ⟨And.right, fun h => ⟨hmf h, h⟩⟩
    change ((Ms.sup Finset.card : ℕ) : ℝ) = _
    unfold w
    rw [heq, sum_boole, hfilter]
  unfold fracMatchNum
  refine le_csSup ?_ ⟨w, hw, hsum⟩
  refine ⟨(F.card : ℝ), ?_⟩
  rintro t ⟨z, hz, rfl⟩
  calc
    _ ≤ ∑ _A ∈ F, (1 : ℝ) := sum_le_sum fun A h => (hz.1 A h).2
    _ = _ := by simp

theorem juLmDeg (n k d : ℕ) (F : Finset JuE) (hf : F ⊆ kSubsets n k) :
    minDeg n d F ≤ Nat.choose (n-d) (k-d) := by
  unfold minDeg
  split
  next h =>
    obtain ⟨S, hs⟩ := h
    obtain ⟨hsv, hsd⟩ := mem_powersetCard.mp hs
    calc
      _ ≤ (F.filter (fun A => S ⊆ A)).card := inf'_le _ hs
      _ ≤ ((Icc 1 n \ S).powersetCard (k-d)).card := by
        apply card_le_card_of_injOn (fun A => A \ S)
        · intro A ha
          obtain ⟨haf, hsa⟩ := mem_filter.mp ha
          obtain ⟨hav, hak⟩ := mem_powersetCard.mp (hf haf)
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hav (Subset.refl _),
            by rw [card_sdiff_of_subset hsa, hak, hsd]⟩
        · intro A ha B hb he
          change A \ S = B \ S at he
          rw [← sdiff_union_of_subset (mem_filter.mp ha).2,
            ← sdiff_union_of_subset (mem_filter.mp hb).2, he]
      _ = _ := by rw [card_powersetCard, card_sdiff_of_subset hsv, hsd]; simp
  next => exact Nat.zero_le _

theorem juLow (k d : ℕ) (x : ℝ) (n : ℕ) :
    juF k d x n ≤ juI k d x n ∧ juI k d x n ≤ 1 := by
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    unfold diracFracMaxR diracMaxR
    apply Finset.sup_mono
    intro F hf
    obtain ⟨hpow, hfrac⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hpow, (juLmMatch n F).trans_lt hfrac⟩
  · unfold juI
    by_cases hz : Nat.choose (n-d) (k-d) = 0
    · simp [hz]
    have hp : (0 : ℝ) < Nat.choose (n-d) (k-d) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply (div_le_one hp).mpr
    apply Nat.cast_le.mpr
    unfold diracMaxR
    exact Finset.sup_le_iff.mpr fun F hf => juLmDeg n k d F (mem_powerset.mp (mem_filter.mp hf).1)

-- [REPAIR] L551-553: k positive, 0 ≤ x < 1/k as in L666 because L530-L531 would otherwise eventually maximize over the empty family. juNegative proves equality for negative x as well with the zero-supremum convention.
-- The cutoff is strictly less than x*n + 1 on both sides. We use the proved continuity lemma, without relying on the random decomposition.
theorem prove_claim_18 : claim_18 := by
  intro k d x hk hd hx hxk
  have hdk : d < k := by omega
  have hb : IsBoundedUnder (· ≤ ·) atTop (juI k d x) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => (juLow k d x n).2)⟩
  have hco : IsCoboundedUnder (· ≤ ·) atTop (juF k d x) :=
    isCoboundedUnder_le_of_le atTop (fun n => by unfold juF; positivity)
  change limsup (juF k d x) atTop = limsup (juI k d x) atTop
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall fun n => (juLow k d x n).1) hco hb) ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨r, hr, hcont⟩ := Metric.continuousOn_iff.mp (prove_claim_23 k d hk hdk).2
    x ⟨hx, hxk⟩ (ε/3) he
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hxk (show x < x+r by linarith))
  have hdist : dist y x < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
    linarith [(lt_min_iff.mp hy).2]
  have hc := hcont y ⟨hx.trans hxy.le, (lt_min_iff.mp hy).1⟩ hdist
  rw [Real.dist_eq, abs_lt] at hc
  have hlim : limsup (juF k d y) atTop - limsup (juF k d x) atTop < ε/3 := hc.2
  have hby : IsBoundedUnder (· ≤ ·) atTop (juF k d y) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n =>
      (juLow k d y n).1.trans (juLow k d y n).2)⟩
  have hev : ∀ᶠ n in atTop, juF k d y n < limsup (juF k d y) atTop + ε/3 :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he) hby
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => by unfold juI; positivity))
  filter_upwards [juUpper k d x y (ε/3) hk hdk hx hxy he, hev] with n hi hf
  linarith only [hlim, hi, hf]

end Sub.S11044
