import Mathlib
import Audit.A3526

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11038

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

theorem jtAppCount (H : Multiset JtE) (p : JtE → Prop) [DecidablePred p] (D : ℝ) :
    (∑ f ∈ H.toFinset with p f, (H.count f : ℝ) / D) = ((H.filter p).card : ℝ) / D := by
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h : (∑ f ∈ H.toFinset with p f, H.count f) = (H.filter p).card := by
    rw [← Multiset.toFinset_sum_count_eq (H.filter p), Multiset.toFinset_filter]
    exact sum_congr rfl fun f hf => (Multiset.count_filter_of_pos (mem_filter.mp hf).2).symm
  rw [h]

-- [NOTE] Theorem 29, L656-660. k and n are positive integers. Multiplicities affect both degrees and codegrees. A matching uses at most one copy of any nonempty edge.
-- The positive ratio forces nonzero maximum degree. No regularity or edge-coloring theorem is assumed.
theorem prove_claim_22 : claim_22 := by
  intro k δ hk hδ
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  obtain ⟨ε, hε, hmatch⟩ := jtMatch k (δ / k) hk (div_pos hδ hk')
  refine ⟨1, ε, hε, ?_⟩
  intro n H c _ hn hH hc hratio hcodeg
  let S := Finset.Icc 1 n
  let D : ℝ := multiMaxDeg n H
  let w := fun f : JtE => (H.count f : ℝ) / D
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hD : 0 < D := by
    refine lt_of_le_of_ne (by unfold D; positivity) ?_
    intro hz
    change multiAvgDeg n H / D = c at hratio
    rw [← hz, div_zero] at hratio
    exact hc.ne hratio
  have hu : ∀ f ∈ H.toFinset, f ⊆ S ∧ f.card = k :=
    fun f hf => mem_powersetCard.mp (hH f (Multiset.mem_toFinset.mp hf))
  have hw : ∀ f ∈ H.toFinset, 0 ≤ w f := fun f _ => div_nonneg (Nat.cast_nonneg _) hD.le
  have hd (v : ℕ) : jtD H.toFinset w v = (multiDeg H v : ℝ) / D :=
    jtAppCount H (fun f => v ∈ f) D
  have hdmax : ∀ v ∈ S, jtD H.toFinset w v ≤ 1 := by
    intro v hv
    rw [hd, div_le_iff₀ hD, one_mul]
    exact Nat.cast_le.mpr (Finset.le_sup (f := multiDeg H) hv)
  have hco : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → jtC H.toFinset w v u ≤ ε := by
    intro v hv u hu' hne
    have heq : jtC H.toFinset w v u = (multiCodeg H v u : ℝ) / D :=
      jtAppCount H (fun f => v ∈ f ∧ u ∈ f) D
    rw [heq, div_le_iff₀ hD]
    exact hcodeg v hv u hu' hne
  obtain ⟨M, hM, hdisj, hsize⟩ := hmatch S H.toFinset w hu hw hdmax hco
  refine ⟨M, fun f hf => Multiset.mem_toFinset.mp (hM hf), hdisj, ?_⟩
  have hcard : (M.biUnion id).card = M.card * k := by
    rw [Finset.card_biUnion (show (M : Set JtE).PairwiseDisjoint id from hdisj)]
    exact Finset.sum_const_nat fun f hf => (hu f (hM hf)).2
  have htotal : (k : ℝ) * ∑ f ∈ H.toFinset, w f = c * n := by
    rw [← jtDouble k S H.toFinset w hu]
    simp_rw [hd]
    rw [← Finset.sum_div, ← hratio, multiAvgDeg, div_right_comm, div_mul_cancel₀ _ hn'.ne']
  have hS : S.card = n := by simp [S]
  rw [hS] at hsize
  have hbound := mul_le_mul_of_nonneg_left hsize hk'.le
  rw [htotal, mul_add, ← mul_assoc, mul_div_cancel₀ _ hk'.ne'] at hbound
  rw [le_div_iff₀ hn', hcard, Nat.cast_mul, sub_mul, sub_le_iff_le_add, mul_comm (M.card : ℝ)]
  exact hbound

end Sub.S11038
