import Mathlib
import Audit.A2424

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6517

/-
  Proof of Audit.A2424.claim_3 (arXiv:1311.4147, Gan-Loh-Sudakov Theorem 1.2):
  For d <= n / 2, 3 <= t, and any simple graph G on Fin n with minimum degree >= d,
  countIndependent G t <= countIndependent K_{d, n - d} t, with uniqueness when t <= d.
-/
lemma hasDerivAt_finset_prod_linear (s : Finset ℕ) (y : ℝ) : HasDerivAt (fun x : ℝ => ∏ i ∈ s, (x - (i : ℝ))) (∑ j ∈ s, ∏ i ∈ s.erase j, (y - (i : ℝ))) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const y (1 : ℝ)
  | @insert a s ha ih =>
    have h1 : HasDerivAt (fun x : ℝ => x - (a : ℝ)) 1 y :=
      (hasDerivAt_id' y).sub_const (a : ℝ)
    have hfun : (fun x : ℝ => ∏ i ∈ insert a s, (x - (i : ℝ))) =
        (fun x : ℝ => (x - (a : ℝ)) * ∏ i ∈ s, (x - (i : ℝ))) := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    convert h1.mul ih using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : a ≠ j := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
lemma secant_strict_of_strictMono_deriv {h h' : ℝ → ℝ} {a x y z : ℝ} (hax : a ≤ x) (hxy : x < y) (hyz : y < z) (hcont : ContinuousOn h (Set.Ici a)) (hderiv : ∀ w, a < w → HasDerivAt h (h' w) w) (hmono : StrictMonoOn h' (Set.Ioi a)) : h y < h x + ((h z - h x) / (z - x)) * (y - x) := by
  rcases exists_hasDerivAt_eq_slope h h' hxy
    (hcont.mono (fun _ hw => le_trans hax hw.1))
    (fun w hw => hderiv w (lt_of_le_of_lt hax hw.1)) with ⟨c1, ⟨hxc1, hc1y⟩, hc1⟩
  rcases exists_hasDerivAt_eq_slope h h' hyz
    (hcont.mono (fun _ hw => le_trans (le_of_lt (lt_of_le_of_lt hax hxy)) hw.1))
    (fun w hw => hderiv w (lt_of_le_of_lt (le_of_lt (lt_of_le_of_lt hax hxy)) hw.1)) with ⟨c2, ⟨hyc2, _⟩, hc2⟩
  have hlt : h' c1 < h' c2 :=
    hmono (lt_of_le_of_lt hax hxc1) (lt_of_le_of_lt (le_of_lt (lt_of_le_of_lt hax hxy)) hyc2)
      (lt_trans hc1y hyc2)
  rw [hc1, hc2] at hlt
  have hcross := (div_lt_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mp hlt
  have hdiv : h y - h x < ((h z - h x) / (z - x)) * (y - x) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr (lt_trans hxy hyz))]; nlinarith
  linarith
lemma piecewise_strict_mono_above {h h' : ℝ → ℝ} {a x y : ℝ} (hax : a ≤ x) (hxy : x < y) (hcont : ContinuousOn h (Set.Ici a)) (hderiv : ∀ w, a < w → HasDerivAt h (h' w) w) (hpos : ∀ w, a < w → 0 < h' w) : h x < h y := by
  rcases exists_hasDerivAt_eq_slope h h' hxy
    (hcont.mono (fun _ hw => le_trans hax hw.1))
    (fun w hw => hderiv w (lt_of_le_of_lt hax hw.1)) with ⟨c, ⟨hxc, _⟩, hc⟩
  have hc_pos : 0 < (h y - h x) / (y - x) := hc ▸ hpos c (lt_of_le_of_lt hax hxc)
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hc_pos]
lemma piecewise_secant_strict {h h' : ℝ → ℝ} {a L x M : ℝ} (hLx : L < x) (hxM : x < M) (haM : a < M) (hzero : ∀ w, w ≤ a → h w = 0) (hcont : ContinuousOn h (Set.Ici a)) (hderiv : ∀ w, a < w → HasDerivAt h (h' w) w) (hmono : StrictMonoOn h' (Set.Ioi a)) (hpos : ∀ w, a < w → 0 < h' w) : h x < h L + ((h M - h L) / (M - L)) * (x - L) := by
  by_cases hLa : a ≤ L
  · exact secant_strict_of_strictMono_deriv hLa hLx hxM hcont hderiv hmono
  · push_neg at hLa
    have hL0 : h L = 0 := hzero L (le_of_lt hLa)
    have ha0 : h a = 0 := hzero a le_rfl
    have hM_pos : 0 < h M := by linarith [piecewise_strict_mono_above le_rfl haM hcont hderiv hpos]
    rw [hL0, sub_zero, zero_add]
    by_cases hxa : x ≤ a
    · rw [hzero x hxa]; exact mul_pos (div_pos hM_pos (sub_pos.mpr (lt_trans hLx hxM))) (sub_pos.mpr hLx)
    · push_neg at hxa
      have hsec := secant_strict_of_strictMono_deriv le_rfl hxa hxM hcont hderiv hmono
      rw [ha0, sub_zero, zero_add] at hsec
      have hratio : (x - a) / (M - a) < (x - L) / (M - L) := by
        rw [div_lt_div_iff₀ (sub_pos.mpr haM) (sub_pos.mpr (lt_trans hLx hxM))]; nlinarith
      calc h x < (h M / (M - a)) * (x - a) := hsec
        _ = h M * ((x - a) / (M - a)) := by ring
        _ < h M * ((x - L) / (M - L)) := mul_lt_mul_of_pos_left hratio hM_pos
        _ = (h M / (M - L)) * (x - L) := by ring
lemma piecewise_secant_le {h h' : ℝ → ℝ} {a L x M : ℝ} (hLx : L ≤ x) (hxM : x ≤ M) (hLM : L < M) (hzero : ∀ w, w ≤ a → h w = 0) (hcont : ContinuousOn h (Set.Ici a)) (hderiv : ∀ w, a < w → HasDerivAt h (h' w) w) (hmono : StrictMonoOn h' (Set.Ioi a)) (hpos : ∀ w, a < w → 0 < h' w) : h x ≤ h L + ((h M - h L) / (M - L)) * (x - L) := by
  rcases eq_or_lt_of_le hLx with rfl | hLx'
  · simp
  · rcases eq_or_lt_of_le hxM with rfl | hxM'
    · exact le_of_eq (by field_simp [sub_ne_zero.mpr (ne_of_gt hLM)]; ring)
    · by_cases haM : a < M
      · exact le_of_lt (piecewise_secant_strict hLx' hxM' haM hzero hcont hderiv hmono hpos)
      · push_neg at haM
        rw [hzero x (le_trans hxM haM), hzero L (le_trans (le_of_lt hLM) haM), hzero M haM]; simp
lemma realChoose_nat (n k : ℕ) : Audit.A2424.realChoose (n : ℝ) k = (n.choose k : ℝ) := by
  unfold Audit.A2424.realChoose
  have hprod : (∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ))) = (n.descFactorial k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hkn : k ≤ n
      · push_cast [Nat.cast_sub hkn]; ring
      · have hgt : n < k := Nat.lt_of_not_le hkn
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
lemma realChoose_two (x : ℝ) : Audit.A2424.realChoose x 2 = x * (x - 1) / 2 := by
  unfold Audit.A2424.realChoose
  rw [Finset.prod_range_succ, Finset.prod_range_one]; norm_num
lemma realChoose_pascal (x : ℝ) {r : ℕ} (hr : 1 ≤ r) : Audit.A2424.realChoose (x - 1) r + Audit.A2424.realChoose (x - 1) (r - 1) = Audit.A2424.realChoose x r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; unfold Audit.A2424.realChoose
  have hshift : ∏ i ∈ Finset.range m, (x - 1 - (i : ℝ)) =
      ∏ i ∈ Finset.range m, (x - ((i + 1 : ℕ) : ℝ)) :=
    Finset.prod_congr rfl fun _ _ => by push_cast; ring
  rw [Finset.prod_range_succ, Finset.prod_range_succ', ← hshift, Nat.factorial_succ]
  simp only [Nat.cast_zero, sub_zero]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hm, hm1]; ring
lemma u_realChoose_two {x : ℝ} (hx : 1 ≤ x) : Audit.A2424.u (Audit.A2424.realChoose x 2) = x := by
  unfold Audit.A2424.u; rw [realChoose_two]
  have hsq : 1 + 8 * (x * (x - 1) / 2) = (2 * x - 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]; ring
lemma realChoose_two_u {m : ℝ} (hm : 0 ≤ m) : Audit.A2424.realChoose (Audit.A2424.u m) 2 = m := by
  unfold Audit.A2424.u; rw [realChoose_two]
  have hsq : Real.sqrt (1 + 8 * m) ^ 2 = 1 + 8 * m := Real.sq_sqrt (by linarith)
  nlinarith
lemma u_strictMonoOn : StrictMonoOn Audit.A2424.u (Set.Ici 0) := fun x hx y _ hxy => by
  unfold Audit.A2424.u
  have hlt := Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hx]) (by linarith : 1 + 8 * x < 1 + 8 * y)
  linarith
lemma f_zero_of_le {t : ℕ} (ht : 4 ≤ t) {x : ℝ} (hx : x ≤ Audit.A2424.realChoose ((t : ℝ) - 2) 2) : Audit.A2424.f t x = 0 := by
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  unfold Audit.A2424.f
  by_cases hx0 : 0 ≤ x
  · have ha_eq := u_realChoose_two (show (1 : ℝ) ≤ (t : ℝ) - 2 by linarith)
    have ha0 : 0 ≤ Audit.A2424.realChoose ((t : ℝ) - 2) 2 := by rw [realChoose_two]; nlinarith
    rcases eq_or_lt_of_le hx with rfl | hlt
    · rw [ha_eq, if_neg (lt_irrefl _)]
      unfold Audit.A2424.realChoose
      have h0 : ∏ i ∈ Finset.range (t - 1), (((t : ℝ) - 2) - (i : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : t - 2 < t - 1)) (by
          rw [Nat.cast_sub (by omega)]; norm_num)
      rw [h0, zero_div]
    · exact if_pos (ha_eq ▸ u_strictMonoOn hx0 ha0 hlt)
  · have hu1 : Audit.A2424.u x ≤ 1 := by
      unfold Audit.A2424.u
      have := Real.sqrt_le_sqrt (show 1 + 8 * x ≤ 1 by linarith)
      rw [Real.sqrt_one] at this; linarith
    exact if_pos (by linarith)
lemma f_eq_realChoose_of_ge {t : ℕ} (ht : 4 ≤ t) {x : ℝ} (hx : Audit.A2424.realChoose ((t : ℝ) - 2) 2 ≤ x) : Audit.A2424.f t x = Audit.A2424.realChoose (Audit.A2424.u x) (t - 1) := by
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ha_eq := u_realChoose_two (show (1 : ℝ) ≤ (t : ℝ) - 2 by linarith)
  have ha0 : 0 ≤ Audit.A2424.realChoose ((t : ℝ) - 2) 2 := by rw [realChoose_two]; nlinarith
  unfold Audit.A2424.f
  refine if_neg (not_lt.mpr ?_)
  rw [← ha_eq]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (u_strictMonoOn ha0 (le_trans ha0 hx) hlt)
lemma f_nat_choose_two {t : ℕ} (ht : 4 ≤ t) (m : ℕ) : Audit.A2424.f t (m.choose 2 : ℝ) = (m.choose (t - 1) : ℝ) := by
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  by_cases hmt : m ≤ t - 2
  · have hm' : (m : ℝ) ≤ (t : ℝ) - 2 := by
      have : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← this]; exact_mod_cast hmt
    rw [f_zero_of_le ht (by rw [← realChoose_nat, realChoose_two, realChoose_two]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]),
      Nat.choose_eq_zero_of_lt (by omega)]; simp
  · push_neg at hmt
    have hm' : (t : ℝ) - 2 ≤ (m : ℝ) := by
      have : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← this]; exact_mod_cast (show t - 2 ≤ m by omega)
    rw [← realChoose_nat, f_eq_realChoose_of_ge ht (by rw [realChoose_two, realChoose_two]; nlinarith),
      u_realChoose_two (by linarith), realChoose_nat]
lemma f_continuousOn {t : ℕ} (ht : 4 ≤ t) : ContinuousOn (Audit.A2424.f t) (Set.Ici (Audit.A2424.realChoose ((t : ℝ) - 2) 2)) := by
  have hcont : Continuous (fun x : ℝ => Audit.A2424.realChoose (Audit.A2424.u x) (t - 1)) := by
    unfold Audit.A2424.realChoose Audit.A2424.u; fun_prop
  exact hcont.continuousOn.congr (fun _ hx => f_eq_realChoose_of_ge ht hx)
lemma pair_div_strictMono {p q : ℕ} (hpq : p < q) : StrictMonoOn (fun y : ℝ => (y - (p : ℝ)) * (y - (q : ℝ)) / (2 * y - 1)) (Set.Ioi (q : ℝ)) := by
  intro y1 hy1 y2 hy2 hlt
  have hy1' : (q : ℝ) < y1 := hy1
  have hy2' : (q : ℝ) < y2 := hy2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hident : (y2 - (p : ℝ)) * (y2 - (q : ℝ)) * (2 * y1 - 1) -
      (y1 - (p : ℝ)) * (y1 - (q : ℝ)) * (2 * y2 - 1) =
      (y2 - y1) * (2 * (y1 - (q : ℝ)) * (y2 - (q : ℝ)) +
        (2 * (q : ℝ) - 1) * ((y1 - (q : ℝ)) + (y2 - (q : ℝ))) +
        ((q : ℝ) - (p : ℝ)) * (2 * (q : ℝ) - 1)) := by ring
  have hpos : 0 < 2 * (y1 - (q : ℝ)) * (y2 - (q : ℝ)) +
      (2 * (q : ℝ) - 1) * ((y1 - (q : ℝ)) + (y2 - (q : ℝ))) +
      ((q : ℝ) - (p : ℝ)) * (2 * (q : ℝ) - 1) := by nlinarith
  nlinarith
lemma f_deriv_props {t : ℕ} (ht : 4 ≤ t) : let a := Audit.A2424.realChoose ((t : ℝ) - 2) 2
    let f' : ℝ → ℝ := fun x =>
      (2 / ((t - 1).factorial : ℝ)) *
        ∑ j ∈ Finset.range (t - 1),
          (∏ i ∈ (Finset.range (t - 1)).erase j, (Audit.A2424.u x - (i : ℝ))) /
            (2 * Audit.A2424.u x - 1)
    (∀ x, a < x → HasDerivAt (Audit.A2424.f t) (f' x) x) ∧
    StrictMonoOn f' (Set.Ioi a) ∧ (∀ x, a < x → 0 < f' x) := by
  intro a f'
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ha0 : 0 ≤ a := by dsimp only [a]; rw [realChoose_two]; nlinarith
  have ha_u : Audit.A2424.u a = (t : ℝ) - 2 := u_realChoose_two (by linarith)
  have hu_gt : ∀ x, a < x → (t : ℝ) - 2 < Audit.A2424.u x := fun x hx =>
    ha_u ▸ u_strictMonoOn ha0 (le_trans ha0 (le_of_lt hx)) hx
  have hcast_t2 : ∀ i, i < t - 1 → (i : ℝ) ≤ (t : ℝ) - 2 := fun i hi => by
    have h1 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← h1]; exact_mod_cast (show i ≤ t - 2 by omega)
  have hterm_pos : ∀ j ∈ Finset.range (t - 1), ∀ y : ℝ, (t : ℝ) - 2 < y →
      0 < (∏ i ∈ (Finset.range (t - 1)).erase j, (y - (i : ℝ))) / (2 * y - 1) := fun _ _ y hy =>
    div_pos (Finset.prod_pos fun i hi => by
      linarith [hcast_t2 i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))]) (by linarith)
  have hterm_mono : ∀ j ∈ Finset.range (t - 1),
      StrictMonoOn (fun y : ℝ =>
        (∏ i ∈ (Finset.range (t - 1)).erase j, (y - (i : ℝ))) / (2 * y - 1))
        (Set.Ioi ((t : ℝ) - 2)) := by
    intro j hj y1 hy1 y2 hy2 hlt
    dsimp only
    set S := (Finset.range (t - 1)).erase j
    have hne1 : S.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj, Finset.card_range]; omega)
    set p := S.min' hne1
    have hpS : p ∈ S := Finset.min'_mem S hne1
    have hne2 : (S.erase p).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hpS, Finset.card_erase_of_mem hj, Finset.card_range]; omega)
    set q := (S.erase p).min' hne2
    have hqSp : q ∈ S.erase p := Finset.min'_mem (S.erase p) hne2
    have hqS : q ∈ S := Finset.mem_of_mem_erase hqSp
    have hpq : p < q := lt_of_le_of_ne (Finset.min'_le S q hqS) (Finset.ne_of_mem_erase hqSp).symm
    have hq_le : (q : ℝ) ≤ (t : ℝ) - 2 := hcast_t2 q (Finset.mem_range.mp (Finset.mem_of_mem_erase hqS))
    have hsplit : ∀ y : ℝ, (∏ i ∈ S, (y - (i : ℝ))) / (2 * y - 1) =
        ((y - (p : ℝ)) * (y - (q : ℝ)) / (2 * y - 1)) * ∏ i ∈ (S.erase p).erase q, (y - (i : ℝ)) := fun y => by
      rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase (S.erase p) _ hqSp]; ring
    rw [hsplit y1, hsplit y2]
    have h1 := pair_div_strictMono hpq (lt_of_le_of_lt hq_le hy1) (lt_of_le_of_lt hq_le hy2) hlt
    have h1_pos : 0 < (y1 - (p : ℝ)) * (y1 - (q : ℝ)) / (2 * y1 - 1) := by
      have hp_lt : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
      have hy1q : (q : ℝ) < y1 := lt_of_le_of_lt hq_le hy1
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hsub_pos : ∀ i ∈ (S.erase p).erase q, 0 < y1 - (i : ℝ) := fun i hi => by
      have hilt := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
      linarith [hcast_t2 i hilt, Set.mem_Ioi.mp hy1]
    have h2_le : ∏ i ∈ (S.erase p).erase q, (y1 - (i : ℝ)) ≤ ∏ i ∈ (S.erase p).erase q, (y2 - (i : ℝ)) := by
      have hgen : ∀ T : Finset ℕ, (∀ i ∈ T, 0 < y1 - (i : ℝ)) →
          ∏ i ∈ T, (y1 - (i : ℝ)) ≤ ∏ i ∈ T, (y2 - (i : ℝ)) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T' ha ihT =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha1 : 0 < y1 - (a : ℝ) := hT a (Finset.mem_insert_self a T')
          have hT1 : 0 ≤ ∏ i ∈ T', (y1 - (i : ℝ)) :=
            Finset.prod_nonneg fun i hi => le_of_lt (hT i (Finset.mem_insert_of_mem hi))
          have hih := ihT (fun i hi => hT i (Finset.mem_insert_of_mem hi))
          nlinarith
      exact hgen _ hsub_pos
    have h2_pos : 0 < ∏ i ∈ (S.erase p).erase q, (y1 - (i : ℝ)) := Finset.prod_pos hsub_pos
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h8pos : 0 < 1 + 8 * x := by linarith
    have hu_deriv : HasDerivAt Audit.A2424.u (2 / (2 * Audit.A2424.u x - 1)) x := by
      have hlin : HasDerivAt (fun w : ℝ => 1 + 8 * w) 8 x := by
        have h := ((hasDerivAt_id' x).const_mul (8 : ℝ)).const_add (1 : ℝ)
        simpa [mul_one] using h
      have hsq := (Real.hasDerivAt_sqrt (ne_of_gt h8pos)).comp x hlin
      have hu' : HasDerivAt Audit.A2424.u (1 / (2 * Real.sqrt (1 + 8 * x)) * 8 / 2) x :=
        (hsq.const_add (1 : ℝ)).div_const 2
      have hEq : 1 / (2 * Real.sqrt (1 + 8 * x)) * 8 / 2 = 2 / (2 * Audit.A2424.u x - 1) := by
        have hsq_eq : 2 * Audit.A2424.u x - 1 = Real.sqrt (1 + 8 * x) := by unfold Audit.A2424.u; ring
        rw [hsq_eq]; field_simp [ne_of_gt (Real.sqrt_pos.mpr h8pos)]; ring
      rwa [hEq] at hu'
    have hrc_deriv : HasDerivAt (fun w => Audit.A2424.realChoose (Audit.A2424.u w) (t - 1)) (f' x) x := by
      have hd := ((hasDerivAt_finset_prod_linear (Finset.range (t - 1)) (Audit.A2424.u x)).comp x hu_deriv).div_const
        ((t - 1).factorial : ℝ)
      have heq : ((∑ j ∈ Finset.range (t - 1), ∏ i ∈ (Finset.range (t - 1)).erase j,
          (Audit.A2424.u x - (i : ℝ))) * (2 / (2 * Audit.A2424.u x - 1))) / ((t - 1).factorial : ℝ) = f' x := by
        dsimp only [f']; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [← heq]; exact hd
    exact hrc_deriv.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with w hw; exact f_eq_realChoose_of_ge ht (le_of_lt hw))
  · intro x1 hx1 x2 hx2 hlt
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr (by omega)) fun j hj =>
        hterm_mono j hj (hu_gt x1 hx1) (hu_gt x2 hx2)
          (u_strictMonoOn (le_trans ha0 (le_of_lt hx1)) (le_trans ha0 (le_of_lt hx2)) hlt))
      (by positivity)
  · intro x hx
    exact mul_pos (by positivity) (Finset.sum_pos
      (fun j hj => hterm_pos j hj (Audit.A2424.u x) (hu_gt x hx))
      (Finset.nonempty_range_iff.mpr (by omega)))
lemma f_secant_le {t : ℕ} (ht : 4 ≤ t) {L x M : ℝ} (hLx : L ≤ x) (hxM : x ≤ M) (hLM : L < M) : Audit.A2424.f t x ≤ Audit.A2424.f t L + ((Audit.A2424.f t M - Audit.A2424.f t L) / (M - L)) * (x - L) :=
  have ⟨hd, hm, hp⟩ := f_deriv_props ht
  piecewise_secant_le hLx hxM hLM (fun _ hw => f_zero_of_le ht hw) (f_continuousOn ht) hd hm hp
lemma f_secant_strict {t : ℕ} (ht : 4 ≤ t) {L x M : ℝ} (hLx : L < x) (hxM : x < M) (haM : Audit.A2424.realChoose ((t : ℝ) - 2) 2 < M) : Audit.A2424.f t x < Audit.A2424.f t L + ((Audit.A2424.f t M - Audit.A2424.f t L) / (M - L)) * (x - L) :=
  have ⟨hd, hm, hp⟩ := f_deriv_props ht
  piecewise_secant_strict hLx hxM haM (fun _ hw => f_zero_of_le ht hw) (f_continuousOn ht) hd hm hp
lemma f_mono {t : ℕ} (ht : 4 ≤ t) {x y : ℝ} (hxy : x ≤ y) : Audit.A2424.f t x ≤ Audit.A2424.f t y := by
  have ⟨hd, _, hp⟩ := f_deriv_props ht
  set a := Audit.A2424.realChoose ((t : ℝ) - 2) 2
  by_cases hya : y ≤ a
  · rw [f_zero_of_le ht (le_trans hxy hya), f_zero_of_le ht hya]
  · push_neg at hya
    by_cases hxa : x ≤ a
    · rw [f_zero_of_le ht hxa]
      have hfa : Audit.A2424.f t a = 0 := f_zero_of_le ht le_rfl
      linarith [piecewise_strict_mono_above le_rfl hya (f_continuousOn ht) hd hp]
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (piecewise_strict_mono_above (le_of_lt (not_le.mp hxa)) hlt (f_continuousOn ht) hd hp)
noncomputable def cFun (r : ℕ) (x : ℝ) : ℝ :=
  if x < (r : ℝ) - 2 then 0 else Audit.A2424.realChoose x (r - 1)
lemma cFun_nat {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : cFun r (n : ℝ) = (n.choose (r - 1) : ℝ) := by
  unfold cFun
  by_cases hlt : (n : ℝ) < (r : ℝ) - 2
  · rw [if_pos hlt]
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← hcast] at hlt
    have : n < r - 2 := by exact_mod_cast hlt
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [if_neg hlt, realChoose_nat]
lemma cFun_secant_le {r : ℕ} (hr : 3 ≤ r) {L x M : ℝ} (hLx : L ≤ x) (hxM : x ≤ M) (hLM : L < M) : cFun r x ≤ cFun r L + ((cFun r M - cFun r L) / (M - L)) * (x - L) := by
  set a : ℝ := (r : ℝ) - 2
  have hcast : ((r - 2 : ℕ) : ℝ) = a := by dsimp only [a]; rw [Nat.cast_sub (by omega)]; norm_num
  have hzero : ∀ w, w ≤ a → cFun r w = 0 := fun w hw => by
    unfold cFun
    rcases eq_or_lt_of_le hw with rfl | hlt
    · rw [if_neg (lt_irrefl _)]
      unfold Audit.A2424.realChoose
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : r - 2 < r - 1)) (by rw [hcast, sub_self]),
        zero_div]
    · exact if_pos hlt
  have hcont : ContinuousOn (cFun r) (Set.Ici a) :=
    (show Continuous (fun w : ℝ => Audit.A2424.realChoose w (r - 1)) by unfold Audit.A2424.realChoose; fun_prop)
      |>.continuousOn.congr (fun _ hw => by unfold cFun; exact if_neg (not_lt.mpr hw))
  set c' : ℝ → ℝ := fun w =>
    (∑ j ∈ Finset.range (r - 1), ∏ i ∈ (Finset.range (r - 1)).erase j, (w - (i : ℝ))) /
      ((r - 1).factorial : ℝ)
  have hderiv : ∀ w, a < w → HasDerivAt (cFun r) (c' w) w := fun w hw =>
    ((hasDerivAt_finset_prod_linear (Finset.range (r - 1)) w).div_const _).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hw] with z hz; unfold cFun; exact if_neg (not_lt.mpr (le_of_lt hz)))
  have hile : ∀ i, i < r - 1 → (i : ℝ) ≤ a := fun i hi => by
    rw [← hcast]; exact_mod_cast (show i ≤ r - 2 by omega)
  have hmono : StrictMonoOn c' (Set.Ioi a) := fun w1 hw1 w2 hw2 hlt => by
    refine div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr (by omega)) fun j hj => ?_) (by positivity)
    have hne : ((Finset.range (r - 1)).erase j).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj, Finset.card_range]; omega)
    have hprod_lt : ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, (i : ℝ) ≤ a) →
        ∏ i ∈ s, (w1 - (i : ℝ)) < ∏ i ∈ s, (w2 - (i : ℝ)) := by
      intro s hs hle
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert k s' hks ih =>
        rw [Finset.prod_insert hks, Finset.prod_insert hks]
        have hk1 : 0 < w1 - (k : ℝ) := by linarith [hle k (Finset.mem_insert_self k s'), Set.mem_Ioi.mp hw1]
        by_cases hs' : s'.Nonempty
        · have hsub := ih hs' (fun i hi => hle i (Finset.mem_insert_of_mem hi))
          have hs1 : 0 < ∏ i ∈ s', (w1 - (i : ℝ)) :=
            Finset.prod_pos fun i hi => by linarith [hle i (Finset.mem_insert_of_mem hi), Set.mem_Ioi.mp hw1]
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs']; simp; linarith
    exact hprod_lt _ hne (fun i hi => hile i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)))
  have hpos : ∀ w, a < w → 0 < c' w := fun w hw =>
    div_pos (Finset.sum_pos (fun _ _ => Finset.prod_pos fun i hi => by
      linarith [hile i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))])
      (Finset.nonempty_range_iff.mpr (by omega))) (by positivity)
  exact piecewise_secant_le hLx hxM hLM hzero hcont hderiv hmono hpos
lemma countCliques_congr {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) : Audit.A2424.countCliques G t = Audit.A2424.countCliques H t := by
  classical
  unfold Audit.A2424.countCliques
  refine Finset.card_bij (fun s _ => s.map e.toEquiv.toEmbedding) ?_
    (fun _ _ _ _ h => Finset.map_injective e.toEquiv.toEmbedding h) ?_
  · intro s hs; rw [SimpleGraph.mem_cliqueFinset_iff] at hs ⊢
    refine ⟨fun u hu v hv huv => ?_, by rw [Finset.card_map, hs.2]⟩
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
    exact e.map_rel_iff.mpr (hs.1 hu' hv' (fun h => huv (congrArg e h)))
  · intro s hs; rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    refine ⟨s.map e.symm.toEquiv.toEmbedding, ?_, by
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => by rw [← h, e.apply_symm_apply]; exact ha,
        fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩⟩
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨fun u hu v hv huv => ?_, by rw [Finset.card_map, hs.2]⟩
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
    exact e.symm.map_rel_iff.mpr (hs.1 hu' hv' (fun h => huv (congrArg e.symm h)))
lemma countCliques_le_choose {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) : Audit.A2424.countCliques G t ≤ (Fintype.card V).choose t := by
  classical
  unfold Audit.A2424.countCliques
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  exact Finset.card_le_card fun s hs =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (SimpleGraph.mem_cliqueFinset_iff.mp hs).2⟩
lemma card_cliqueFinset_eq_countCliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : (G.cliqueFinset r).card = Audit.A2424.countCliques G r := by
  classical
  unfold Audit.A2424.countCliques
  congr 1; ext s; simp [SimpleGraph.mem_cliqueFinset_iff]
lemma card_edgeFinset_eq_countEdges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : G.edgeFinset.card = Audit.A2424.countEdges G := by
  classical
  unfold Audit.A2424.countEdges
  congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
lemma degree_eq_vertexDegree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : G.degree v = Audit.A2424.vertexDegree G v := by
  classical
  unfold Audit.A2424.vertexDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
lemma countCliques_top {V : Type} [Fintype V] (t : ℕ) : Audit.A2424.countCliques (⊤ : SimpleGraph V) t = (Fintype.card V).choose t := by
  classical
  unfold Audit.A2424.countCliques
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  congr 1; ext s
  simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, and_iff_right_iff_imp]
  intro _ _ _ _ _ huv; exact huv
lemma countCliques_eq_choose_iff_top {V : Type} [Fintype V] (G : SimpleGraph V) {t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ Fintype.card V) : Audit.A2424.countCliques G t = (Fintype.card V).choose t ↔ G = ⊤ := by
  classical
  refine ⟨fun heq => ?_, fun h => h ▸ countCliques_top t⟩
  unfold Audit.A2424.countCliques at heq
  have hfull : G.cliqueFinset t = Finset.univ.powersetCard t :=
    Finset.eq_of_subset_of_card_le
      (fun s hs => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (SimpleGraph.mem_cliqueFinset_iff.mp hs).2⟩)
      (by rw [Finset.card_powersetCard, Finset.card_univ, heq])
  ext u v; simp only [SimpleGraph.top_adj]
  refine ⟨fun h => G.ne_of_adj h, fun huv => ?_⟩
  have hrem : t - 2 ≤ ((Finset.univ.erase u).erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  obtain ⟨w, hwsub, hwcard⟩ := Finset.exists_subset_card_eq hrem
  have hv_not : v ∉ w := fun h => (Finset.mem_erase.mp (hwsub h)).1 rfl
  have hu_not : u ∉ insert v w := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨huv, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hwsub h)).2).1 rfl⟩
  have hsmem : insert u (insert v w) ∈ G.cliqueFinset t := by
    rw [hfull]
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not, hwcard]; omega
  exact (SimpleGraph.mem_cliqueFinset_iff.mp hsmem).1 (Finset.mem_insert_self u _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) huv
lemma countEdges_le_choose {V : Type} [Fintype V] (G : SimpleGraph V) : Audit.A2424.countEdges G ≤ (Fintype.card V).choose 2 := by
  classical
  unfold Audit.A2424.countEdges
  have h2 := (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
  have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc (G.neighborFinset v).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card fun u hu =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)).symm, Finset.mem_univ u⟩
      _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hsum : ∑ v : V, G.degree v ≤ Fintype.card V * (Fintype.card V - 1) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun v _ => hdeg v
  rw [Nat.choose_two_right]; omega
lemma countCliques_zero_of_lt_edges {V : Type} [Fintype V] (G : SimpleGraph V) {r : ℕ} (hlt : Audit.A2424.countEdges G < r.choose 2) : Audit.A2424.countCliques G r = 0 := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [SimpleGraph.mem_cliqueFinset_iff] at hs
  have hle : r.choose 2 ≤ Audit.A2424.countEdges G := by
    unfold Audit.A2424.countEdges
    rw [← hs.2, ← Finset.card_powersetCard]
    have hne_s : s.Nonempty := Finset.card_pos.mp (by
      have h1 : r.choose 2 ≠ 0 := by omega
      have h2 : 2 ≤ r := by by_contra h; exact h1 (Nat.choose_eq_zero_of_lt (by omega))
      have h3 : s.card = r := hs.2
      omega)
    rcases hne_s with ⟨v0, _⟩
    refine Finset.card_le_card_of_injOn
      (fun p => if h : ∃ u v, p = {u, v} ∧ u ≠ v then s(h.choose, h.choose_spec.choose) else s(v0, v0)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_powersetCard] at hp
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp.2
      have hex : ∃ a b, ({u, v} : Finset V) = {a, b} ∧ a ≠ b := ⟨u, v, rfl, huv⟩
      dsimp only
      rw [dif_pos hex, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      have hsp := hex.choose_spec.choose_spec
      have hm1 : hex.choose ∈ ({u, v} : Finset V) := by
        have h : hex.choose ∈ ({hex.choose, hex.choose_spec.choose} : Finset V) := by simp
        rwa [← hsp.1] at h
      have hm2 : hex.choose_spec.choose ∈ ({u, v} : Finset V) := by
        have h : hex.choose_spec.choose ∈ ({hex.choose, hex.choose_spec.choose} : Finset V) := by simp
        rwa [← hsp.1] at h
      exact hs.1 (hp.1 hm1) (hp.1 hm2) hsp.2
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hp1 hp2
      obtain ⟨u1, v1, hne1, rfl⟩ := Finset.card_eq_two.mp hp1.2
      obtain ⟨u2, v2, hne2, rfl⟩ := Finset.card_eq_two.mp hp2.2
      have hex1 : ∃ a b, ({u1, v1} : Finset V) = {a, b} ∧ a ≠ b := ⟨u1, v1, rfl, hne1⟩
      have hex2 : ∃ a b, ({u2, v2} : Finset V) = {a, b} ∧ a ≠ b := ⟨u2, v2, rfl, hne2⟩
      dsimp only at heq
      rw [dif_pos hex1, dif_pos hex2] at heq
      set a1 := hex1.choose; set b1 := hex1.choose_spec.choose
      set a2 := hex2.choose; set b2 := hex2.choose_spec.choose
      rw [hex1.choose_spec.choose_spec.1, hex2.choose_spec.choose_spec.1]
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg₂ (fun x y => ({x, y} : Finset V)) h1 h2
      · rw [Finset.pair_comm a2 b2]; exact congrArg₂ (fun x y => ({x, y} : Finset V)) h1 h2
  omega
lemma countCliques_zero_of_maxDeg_lt {V : Type} [Fintype V] (G : SimpleGraph V) {d t : ℕ} (hdeg : ∀ v, Audit.A2424.vertexDegree G v ≤ d) (ht : d + 1 < t) : Audit.A2424.countCliques G t = 0 := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [SimpleGraph.mem_cliqueFinset_iff] at hs
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
  have hc := Finset.card_le_card (show s.erase v ⊆ G.neighborFinset v from fun u hu =>
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (hs.1 hv (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm))
  rw [Finset.card_erase_of_mem hv, hs.2, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have := hdeg v; unfold Audit.A2424.vertexDegree at this; omega
lemma induce_ne_card {V : Type} [Fintype V] [DecidableEq V] (v : V) : Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype]
  simp only [Set.mem_setOf_eq, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
lemma induce_adj_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Fintype.card {w : V | G.Adj v w} = Audit.A2424.vertexDegree G v := by
  rw [Fintype.card_subtype, ← degree_eq_vertexDegree G v, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
lemma induce_ne_maxDeg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {d : ℕ} (hdeg : ∀ w, Audit.A2424.vertexDegree G w ≤ d) : ∀ u : {w : V | w ≠ v}, Audit.A2424.vertexDegree (G.induce {w : V | w ≠ v}) u ≤ d := by
  intro u
  rw [← degree_eq_vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((G.induce {w : V | w ≠ v}).neighborFinset u).card
      ≤ (G.neighborFinset u.1).card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun x hx => Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G u.1 x.1).mpr
            ((SimpleGraph.mem_neighborFinset (G.induce {w : V | w ≠ v}) u x).mp (Finset.mem_coe.mp hx))))
          (fun _ _ _ _ h => Subtype.ext h)
    _ = Audit.A2424.vertexDegree G u.1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, degree_eq_vertexDegree]
    _ ≤ d := hdeg u.1
lemma countEdges_delete_vertex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Audit.A2424.countEdges G = Audit.A2424.countEdges (G.induce {w : V | w ≠ v}) + Audit.A2424.vertexDegree G v := by
  rw [← card_edgeFinset_eq_countEdges G, ← card_edgeFinset_eq_countEdges, ← degree_eq_vertexDegree G v]
  have hpart := (Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => v ∉ e)).symm
  simp only [not_not] at hpart
  have h1 : (G.edgeFinset.filter (fun e => v ∉ e)).card = (G.induce {w : V | w ≠ v}).edgeFinset.card := by
    refine (Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_
      (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h) ?_).symm
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ x y =>
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he,
          by simp [Sym2.mem_iff, x.2.symm, y.2.symm]⟩
    · intro e he; rcases Finset.mem_filter.mp he with ⟨hmem, hnv⟩
      rw [SimpleGraph.mem_edgeFinset] at hmem
      induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.mem_iff, not_or] at hnv
        exact ⟨s(⟨x, Ne.symm hnv.1⟩, ⟨y, Ne.symm hnv.2⟩), SimpleGraph.mem_edgeFinset.mpr hmem, rfl⟩
  have h2 : (G.edgeFinset.filter (fun e => v ∈ e)).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun u _ => s(v, u))
      (fun u hu => Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hu), by simp⟩)
      (fun _ _ _ _ h => by rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl) ?_).symm
    intro e he; rcases Finset.mem_filter.mp he with ⟨hmem, hv⟩
    rw [SimpleGraph.mem_edgeFinset] at hmem
    induction e using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨y, (SimpleGraph.mem_neighborFinset G _ _).mpr hmem, rfl⟩
      · exact ⟨x, (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hmem), Sym2.eq_swap⟩
  omega
lemma countCliques_filter_notMem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (r : ℕ) : ((G.cliqueFinset r).filter (fun s => v ∉ s)).card = Audit.A2424.countCliques (G.induce {w : V | w ≠ v}) r := by
  rw [← card_cliqueFinset_eq_countCliques]
  refine (Finset.card_bij (fun s _ => s.map ⟨Subtype.val, Subtype.val_injective⟩) ?_
    (fun _ _ _ _ h => Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h) ?_).symm
  · intro s hs; rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, by rw [Finset.card_map, hs.2]⟩, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
      exact hs.1 hx' hy' (fun h => hxy (congrArg Subtype.val h))
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx; exact x.2 hx
  · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hmem, hnv⟩
    rw [SimpleGraph.mem_cliqueFinset_iff] at hmem
    refine ⟨s.attach.map ⟨fun x => ⟨x.1, fun h => hnv (h ▸ x.2)⟩,
      fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩, ?_, by
        ext x; constructor
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp ha with ⟨b, _, hb⟩
          simp only [Function.Embedding.coeFn_mk] at hb ⊢
          rw [← Subtype.mk.inj hb]; exact b.2
        · intro hx
          exact Finset.mem_map.mpr ⟨⟨x, fun h => hnv (h ▸ hx)⟩,
            Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩⟩
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, by rw [Finset.card_map, Finset.card_attach, hmem.2]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      Function.Embedding.coeFn_mk, true_and] at hx hy
    rcases hx with ⟨x', rfl⟩; rcases hy with ⟨y', rfl⟩
    exact hmem.1 x'.2 y'.2 (fun h => hxy (Subtype.ext h))
lemma countCliques_filter_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {r : ℕ} (hr : 1 ≤ r) : ((G.cliqueFinset r).filter (fun s => v ∈ s)).card = Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (r - 1) := by
  rw [← card_cliqueFinset_eq_countCliques]
  refine (Finset.card_bij (fun s _ => insert v (s.map ⟨Subtype.val, Subtype.val_injective⟩)) ?_ ?_ ?_).symm
  · intro s hs; rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    have hnv : v ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx; have h2 := x.2; rw [hx] at h2; exact G.loopless.irrefl v h2
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨?_, by rw [Finset.card_insert_of_notMem hnv, Finset.card_map, hs.2]; omega⟩, Finset.mem_insert_self v _⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
    · exact absurd rfl hxy
    · exact y'.2
    · exact G.adj_symm x'.2
    · exact hs.1 hx' hy' (fun h => hxy (congrArg Subtype.val h))
  · intro s1 _ s2 _ h
    have hnv : ∀ s : Finset {w : V | G.Adj v w}, v ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := fun s => by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx; have h2 := x.2; rw [hx] at h2; exact G.loopless.irrefl v h2
    have h' := congrArg (fun t => t.erase v) h
    rw [Finset.erase_insert (hnv s1), Finset.erase_insert (hnv s2)] at h'
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h'
  · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hmem, hv⟩
    rw [SimpleGraph.mem_cliqueFinset_iff] at hmem
    refine ⟨(s.erase v).attach.map ⟨fun x =>
        ⟨x.1, hmem.1 hv (Finset.mem_of_mem_erase x.2) (Finset.ne_of_mem_erase x.2).symm⟩,
      fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩, ?_, ?_⟩
    · rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨?_, by rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hv, hmem.2]⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        Function.Embedding.coeFn_mk, true_and] at hx hy
      rcases hx with ⟨x', rfl⟩; rcases hy with ⟨y', rfl⟩
      exact hmem.1 (Finset.mem_of_mem_erase x'.2) (Finset.mem_of_mem_erase y'.2) (fun h => hxy (Subtype.ext h))
    · ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_attach,
        Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro (rfl | ⟨⟨y, hy⟩, ⟨⟨z, hz⟩, h1⟩, rfl⟩)
        · exact hv
        · have hz2 := (Finset.mem_erase.mp hz).2
          have hyz : z = y := Subtype.mk.inj h1
          exact hyz ▸ hz2
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          exact ⟨⟨x, hmem.1 hv hx (Ne.symm hxv)⟩, ⟨⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩, rfl⟩, rfl⟩
lemma countCliques_delete_vertex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {r : ℕ} (hr : 1 ≤ r) : Audit.A2424.countCliques G r = Audit.A2424.countCliques (G.induce {w : V | w ≠ v}) r + Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (r - 1) := by
  rw [← card_cliqueFinset_eq_countCliques G r, ← countCliques_filter_notMem G v r, ← countCliques_filter_mem G v hr]
  have h := (Finset.card_filter_add_card_filter_not (s := G.cliqueFinset r) (p := fun s => v ∉ s)).symm
  simpa using h
lemma countEdges_eq_countCliques_two {V : Type} [Fintype V] (G : SimpleGraph V) : Audit.A2424.countEdges G = Audit.A2424.countCliques G 2 := by
  classical
  unfold Audit.A2424.countEdges Audit.A2424.countCliques
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he; rw [SimpleGraph.mem_edgeFinset] at he; rw [SimpleGraph.mem_cliqueFinset_iff]
    induction e using Sym2.ind with | _ u v =>
      have htf : (s(u, v) : Sym2 V).toFinset = {u, v} := by ext x; simp
      rw [htf]
      refine ⟨fun a ha b hb hab => ?_, Finset.card_pair (G.ne_of_adj he)⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact he
      · exact G.adj_symm he
      · exact absurd rfl hab
  · intro e1 he1 e2 he2 h; rw [SimpleGraph.mem_edgeFinset] at he1 he2
    induction e1 using Sym2.ind with | _ u1 v1 =>
      induction e2 using Sym2.ind with | _ u2 v2 =>
        have h1 : (s(u1, v1) : Sym2 V).toFinset = {u1, v1} := by ext x; simp
        have h2 : (s(u2, v2) : Sym2 V).toFinset = {u2, v2} := by ext x; simp
        rw [h1, h2] at h
        have hu1 : u1 ∈ ({u2, v2} : Finset V) := by rw [← h]; simp
        have hv1 : v1 ∈ ({u2, v2} : Finset V) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
        have hne1 := G.ne_of_adj he1
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
  · intro s hs; rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (hs.1 (by simp) (by simp) huv), by ext x; simp⟩
lemma sum_neighborhood_cliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) : ∑ v : V, Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) = t * Audit.A2424.countCliques G t := by
  rw [← card_cliqueFinset_eq_countCliques G t]
  simp_rw [← countCliques_filter_mem G _ ht, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ s ∈ G.cliqueFinset t, (∑ v : V, if v ∈ s then 1 else 0) = t := fun s hs => by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (SimpleGraph.mem_cliqueFinset_iff.mp hs).2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
lemma sum_neighborhood_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ∑ v : V, Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) = 3 * Audit.A2424.countCliques G 3 := by
  simp_rw [countEdges_eq_countCliques_two]; exact sum_neighborhood_cliques G (t := 3) (by omega)
lemma countCliques_cliqueWith {a b : ℕ} (H : SimpleGraph (Fin b)) {t : ℕ} (ht : 1 ≤ t) : Audit.A2424.countCliques (Audit.A2424.cliqueWith (a := a) H) t =
      a.choose t + Audit.A2424.countCliques H t := by
  classical
  set K := Audit.A2424.cliqueWith (a := a) H
  rw [← card_cliqueFinset_eq_countCliques K t, ← card_cliqueFinset_eq_countCliques H t]
  set embL : Finset (Fin a) ↪ Finset (Fin a ⊕ Fin b) :=
    ⟨fun s => s.map ⟨Sum.inl, Sum.inl_injective⟩, fun _ _ h => Finset.map_injective _ h⟩
  set embR : Finset (Fin b) ↪ Finset (Fin a ⊕ Fin b) :=
    ⟨fun s => s.map ⟨Sum.inr, Sum.inr_injective⟩, fun _ _ h => Finset.map_injective _ h⟩
  set SL := (Finset.univ.powersetCard t).map embL
  set SR := (H.cliqueFinset t).map embR
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro s hsL hsR
    rcases Finset.mem_map.mp hsL with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_map.mp hsR with ⟨s2, _, h2⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs1).2]; omega)
    have hmem : (Sum.inl i : Fin a ⊕ Fin b) ∈ embR s2 := h2 ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
  have hunion : K.cliqueFinset t = SL ∪ SR := by
    ext s
    simp only [Finset.mem_union, SL, SR, Finset.mem_map, SimpleGraph.mem_cliqueFinset_iff,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcl, hcard⟩
      by_cases hex : ∃ i : Fin a, Sum.inl i ∈ s
      · left
        have hall : ∀ x ∈ s, x.isLeft := fun y hy => by
          rcases hex with ⟨i, hi⟩
          by_cases hiy : Sum.inl i = y
          · subst hiy; rfl
          · have hadj := hcl hi hy hiy; cases y <;> simp_all [K, Audit.A2424.cliqueWith]
        refine ⟨Finset.univ.filter (fun i => Sum.inl i ∈ s), ?_, ?_⟩
        · have hbi : (Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ s)).card = s.card :=
            Finset.card_bij (fun i _ => Sum.inl i) (fun _ hi => (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => Sum.inl.inj h)
              (fun x hx => by cases x with | inl i => exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩ | inr j => exact absurd (hall _ hx) (by simp))
          omega
        · ext x; cases x with
          | inl i =>
            change Sum.inl i ∈ (Finset.univ.filter (fun k => Sum.inl k ∈ s)).map ⟨Sum.inl, Sum.inl_injective⟩ ↔ _
            rw [Finset.mem_map]; simp [Finset.mem_filter]
          | inr j =>
            change Sum.inr j ∈ (Finset.univ.filter (fun k => Sum.inl k ∈ s)).map ⟨Sum.inl, Sum.inl_injective⟩ ↔ _
            rw [Finset.mem_map]
            simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_iff]
            exact fun h => absurd (hall _ h) (by simp)
      · right
        have hall : ∀ x ∈ s, x.isRight := fun y hy => by
          cases y with | inl i => exact absurd ⟨i, hy⟩ hex | inr j => rfl
        refine ⟨Finset.univ.filter (fun j => Sum.inr j ∈ s), ⟨?_, ?_⟩, ?_⟩
        · intro u hu v hv huv
          exact hcl (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (fun h => huv (Sum.inr.inj h))
        · have hbi : (Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ s)).card = s.card :=
            Finset.card_bij (fun j _ => Sum.inr j) (fun _ hj => (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => Sum.inr.inj h)
              (fun x hx => by cases x with | inr j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩ | inl i => exact absurd (hall _ hx) (by simp))
          omega
        · ext x; cases x with
          | inr j =>
            change Sum.inr j ∈ (Finset.univ.filter (fun k => Sum.inr k ∈ s)).map ⟨Sum.inr, Sum.inr_injective⟩ ↔ _
            rw [Finset.mem_map]; simp [Finset.mem_filter]
          | inl i =>
            change Sum.inl i ∈ (Finset.univ.filter (fun k => Sum.inr k ∈ s)).map ⟨Sum.inr, Sum.inr_injective⟩ ↔ _
            rw [Finset.mem_map]
            simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_iff]
            exact fun h => absurd (hall _ h) (by simp)
    · rintro (⟨s1, hc, rfl⟩ | ⟨s2, ⟨hcl, hc⟩, rfl⟩)
      · change (Audit.A2424.cliqueWith (a := a) H).IsNClique t (s1.map ⟨Sum.inl, Sum.inl_injective⟩)
        refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map, hc]⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
        exact fun h => hxy (congrArg Sum.inl h)
      · change (Audit.A2424.cliqueWith (a := a) H).IsNClique t (s2.map ⟨Sum.inr, Sum.inr_injective⟩)
        refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map, hc]⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
        exact hcl hi hj (fun h => hxy (congrArg Sum.inr h))
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
lemma clique_kruskal_katona_aux {r : ℕ} (hr : 3 ≤ r) : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n → ∀ (G : SimpleGraph V) [DecidableRel G.Adj], (Audit.A2424.countCliques G r : ℝ) ≤ Audit.A2424.f (r + 1) (Audit.A2424.countEdges G : ℝ) := by
  intro n
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  induction n with
  | zero =>
    intro V _ _ hcard G _
    have hc0 : Audit.A2424.countCliques G r = 0 := by
      have := countCliques_le_choose G r; rw [hcard, Nat.choose_eq_zero_of_lt (by omega)] at this; omega
    have he0 : Audit.A2424.countEdges G = 0 := by
      have := countEdges_le_choose G; rw [hcard] at this; simp at this; omega
    rw [hc0, he0, Nat.cast_zero, f_zero_of_le (by omega) (by rw [realChoose_two]; push_cast; nlinarith)]
  | succ n ih =>
    intro V _ _ hcard G _
    set m : ℕ := Audit.A2424.countEdges G
    by_cases hm_lt : m < r.choose 2
    · rw [countCliques_zero_of_lt_edges G hm_lt, Nat.cast_zero]
      have hf0 : Audit.A2424.f (r + 1) 0 = 0 :=
        f_zero_of_le (by omega) (by rw [realChoose_two]; push_cast; nlinarith)
      rw [← hf0]; exact f_mono (by omega) (Nat.cast_nonneg m)
    · push_neg at hm_lt
      set x : ℝ := Audit.A2424.u (m : ℝ)
      have hx_ge_r : (r : ℝ) ≤ x := by
        have hm_r : Audit.A2424.realChoose (r : ℝ) 2 ≤ (m : ℝ) := by rw [realChoose_nat]; exact_mod_cast hm_lt
        rw [← u_realChoose_two (x := (r : ℝ)) (by linarith)]
        change _ ≤ Audit.A2424.u (m : ℝ)
        rcases eq_or_lt_of_le hm_r with h | h
        · rw [h]
        · exact le_of_lt (u_strictMonoOn (Set.mem_Ici.mpr (by rw [realChoose_two]; nlinarith))
            (Set.mem_Ici.mpr (Nat.cast_nonneg m)) h)
      have hx_le_n : x ≤ (n + 1 : ℝ) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hm_le : (m : ℝ) ≤ Audit.A2424.realChoose (n + 1 : ℝ) 2 := by
          have h1 := countEdges_le_choose G; rw [hcard] at h1
          have h2 : Audit.A2424.realChoose ((n + 1 : ℕ) : ℝ) 2 = ((n + 1).choose 2 : ℝ) := realChoose_nat (n + 1) 2
          push_cast at h2; rw [h2]; exact_mod_cast h1
        rw [← u_realChoose_two (x := (n + 1 : ℝ)) (by linarith)]
        change Audit.A2424.u (m : ℝ) ≤ _
        rcases eq_or_lt_of_le hm_le with h | h
        · rw [h]
        · exact le_of_lt (u_strictMonoOn (Set.mem_Ici.mpr (Nat.cast_nonneg m))
            (Set.mem_Ici.mpr (by rw [realChoose_two]; nlinarith)) h)
      have hm_eq : (m : ℝ) = x * (x - 1) / 2 := by
        have := realChoose_two_u (Nat.cast_nonneg m); rw [realChoose_two] at this; exact this.symm
      have hmin_deg : ∃ v : V, (Audit.A2424.vertexDegree G v : ℝ) ≤ x - 1 := by
        by_contra hall; push_neg at hall
        have hsum_gt : ((n + 1 : ℕ) : ℝ) * (x - 1) < ∑ v : V, (Audit.A2424.vertexDegree G v : ℝ) := by
          have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset V))
            (f := fun _ => x - 1) (g := fun v => (Audit.A2424.vertexDegree G v : ℝ))
            (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))) (fun v _ => hall v)
          rwa [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h1
        have hhs : ∑ v : V, (Audit.A2424.vertexDegree G v : ℝ) = 2 * (m : ℝ) := by
          have hnat : ∑ v : V, Audit.A2424.vertexDegree G v = 2 * m := by
            simp_rw [← degree_eq_vertexDegree G]
            rw [SimpleGraph.sum_degrees_eq_twice_card_edges G, card_edgeFinset_eq_countEdges G]
          exact_mod_cast hnat
        push_cast at hsum_gt; nlinarith
      rcases hmin_deg with ⟨v, hv_deg⟩
      set δ : ℕ := Audit.A2424.vertexDegree G v
      set G' := G.induce {w : V | w ≠ v}
      have hcard' : Fintype.card {w : V | w ≠ v} = n := by rw [induce_ne_card, hcard]; omega
      have hG'_b := ih {w : V | w ≠ v} hcard' G'
      have hNv_b : (Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (r - 1) : ℝ) ≤ cFun r (δ : ℝ) := by
        rw [cFun_nat hr δ]
        have h1 := countCliques_le_choose (G.induce {w : V | G.Adj v w}) (r - 1)
        rw [induce_adj_card] at h1; exact_mod_cast h1
      have hm'_cast : (Audit.A2424.countEdges G' : ℝ) = (m : ℝ) - (δ : ℝ) := by
        have : (Audit.A2424.countEdges G' : ℝ) + (δ : ℝ) = (m : ℝ) := by
          exact_mod_cast (countEdges_delete_vertex G v).symm
        linarith
      have hc_cast : (Audit.A2424.countCliques G r : ℝ) =
          (Audit.A2424.countCliques G' r : ℝ) +
          (Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (r - 1) : ℝ) := by
        exact_mod_cast countCliques_delete_vertex G v (by omega)
      have hmL_eq : (m : ℝ) - (x - 1) = Audit.A2424.realChoose (x - 1) 2 := by rw [hm_eq, realChoose_two]; ring
      have hsec_f := f_secant_le (t := r + 1) (by omega) (by linarith : (m : ℝ) - (x - 1) ≤ (m : ℝ) - (δ : ℝ))
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ (δ : ℝ))] : (m : ℝ) - (δ : ℝ) ≤ (m : ℝ)) (by linarith)
      have hsec_c := cFun_secant_le hr (Nat.cast_nonneg δ) hv_deg (by linarith)
      have hc0 : cFun r 0 = 0 := by unfold cFun; exact if_pos (by linarith)
      have hcx1 : cFun r (x - 1) = Audit.A2424.realChoose (x - 1) (r - 1) := by
        unfold cFun; exact if_neg (not_lt.mpr (by linarith))
      have hfm : Audit.A2424.f (r + 1) (m : ℝ) = Audit.A2424.realChoose x r := by
        rw [f_eq_realChoose_of_ge (by omega) (by rw [hm_eq, realChoose_two]; push_cast; nlinarith)]
        simp only [Nat.add_sub_cancel]; rfl
      have hfmL : Audit.A2424.f (r + 1) ((m : ℝ) - (x - 1)) = Audit.A2424.realChoose (x - 1) r := by
        rw [f_eq_realChoose_of_ge (by omega) (by rw [hmL_eq, realChoose_two, realChoose_two]; push_cast; nlinarith),
          hmL_eq, u_realChoose_two (by linarith)]
        simp only [Nat.add_sub_cancel]
      have hc_eq : cFun r (x - 1) = Audit.A2424.f (r + 1) (m : ℝ) -
          Audit.A2424.f (r + 1) ((m : ℝ) - (x - 1)) := by
        rw [hcx1, hfm, hfmL]; linarith [realChoose_pascal x (show 1 ≤ r by omega)]
      have hne : x - 1 ≠ 0 := by linarith
      rw [show (m : ℝ) - ((m : ℝ) - (x - 1)) = x - 1 by ring] at hsec_f
      rw [hc0, sub_zero, sub_zero, zero_add, hc_eq] at hsec_c
      have hcomb : Audit.A2424.f (r + 1) ((m : ℝ) - (x - 1)) +
            ((Audit.A2424.f (r + 1) (m : ℝ) - Audit.A2424.f (r + 1) ((m : ℝ) - (x - 1))) / (x - 1)) *
              ((m : ℝ) - (δ : ℝ) - ((m : ℝ) - (x - 1))) +
            ((Audit.A2424.f (r + 1) (m : ℝ) - Audit.A2424.f (r + 1) ((m : ℝ) - (x - 1))) / (x - 1)) * (δ : ℝ) =
          Audit.A2424.f (r + 1) (m : ℝ) := by field_simp [hne]; ring
      rw [hm'_cast] at hG'_b
      linarith
lemma clique_kruskal_katona {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) : (Audit.A2424.countCliques G r : ℝ) ≤ Audit.A2424.f (r + 1) (Audit.A2424.countEdges G : ℝ) :=
  clique_kruskal_katona_aux hr (Fintype.card V) V rfl G
lemma extend_cliqueWith_both {V : Type} [Fintype V] [DecidableEq V] {d b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, Audit.A2424.vertexDegree G v ≤ d) (v : V) (H' : SimpleGraph (Fin b)) (e : G.induce {w : V | w ≠ v} ≃g Audit.A2424.cliqueWith (a := d + 1) H') :
    (∃ H : SimpleGraph (Fin (b + 1)), Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) H)) ∧
    (∀ {t : ℕ}, 3 ≤ t → t ≤ b + 1 →
      Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) = b.choose (t - 1) →
      Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) (b := b + 1) ⊤)) := by
  classical
  have hno_left : ∀ i : Fin (d + 1), ¬ G.Adj v (e.symm (Sum.inl i)).1 := by
    intro i hadj; set u := (e.symm (Sum.inl i)).1
    have hsub : (Finset.univ.erase i).map
        ⟨fun j => (e.symm (Sum.inl j)).1, fun _ _ h => Sum.inl.inj (e.symm.injective (Subtype.ext h))⟩ ⊆
        (G.neighborFinset u).erase v := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨j, hji, rfl⟩
      exact Finset.mem_erase.mpr ⟨(e.symm (Sum.inl j)).2,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (e.symm.map_rel_iff.mpr hji.symm)⟩
    have hv_in : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.adj_symm hadj)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem hv_in, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hpos : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_in⟩
    have := hdeg u; rw [← degree_eq_vertexDegree G u] at this; omega
  let toSum : V → Fin (d + 1) ⊕ Fin (b + 1) := fun w =>
    if hw : w = v then Sum.inr (Fin.last b)
    else match e ⟨w, hw⟩ with | Sum.inl i => Sum.inl i | Sum.inr j => Sum.inr j.castSucc
  let fromSum : Fin (d + 1) ⊕ Fin (b + 1) → V := fun x => match x with
    | Sum.inl i => (e.symm (Sum.inl i)).1
    | Sum.inr j => if hj : j.1 < b then (e.symm (Sum.inr ⟨j.1, hj⟩)).1 else v
  have hli : Function.LeftInverse fromSum toSum := fun w => by
    dsimp only [toSum, fromSum]; split_ifs with hw
    · simp [hw]
    · cases he : e ⟨w, hw⟩ with
      | inl i =>
        have : e.symm (Sum.inl i) = ⟨w, hw⟩ := by rw [← he, e.symm_apply_apply]
        simp [this]
      | inr j =>
        dsimp only
        have hj : j.castSucc.1 < b := j.2
        have h1 : e.symm (Sum.inr ⟨j.castSucc.1, hj⟩) = ⟨w, hw⟩ := by
          rw [show (⟨j.castSucc.1, hj⟩ : Fin b) = j from Fin.ext rfl, ← he, e.symm_apply_apply]
        rw [dif_pos hj, h1]
  have hri : Function.RightInverse fromSum toSum := fun x => by
    cases x with
    | inl i =>
      dsimp only [toSum, fromSum]
      have hne := (e.symm (Sum.inl i)).2; rw [dif_neg hne]
      have : e ⟨(e.symm (Sum.inl i)).1, hne⟩ = Sum.inl i := e.apply_symm_apply _
      rw [this]
    | inr j =>
      dsimp only [toSum, fromSum]
      by_cases hj : j.1 < b
      · rw [dif_pos hj]
        have hne := (e.symm (Sum.inr ⟨j.1, hj⟩)).2; rw [dif_neg hne]
        have : e ⟨(e.symm (Sum.inr ⟨j.1, hj⟩)).1, hne⟩ = Sum.inr ⟨j.1, hj⟩ := e.apply_symm_apply _
        rw [this]; congr 1
      · rw [dif_neg hj, dif_pos rfl]; congr 1
        exact Fin.ext (by simp only [Fin.val_last]; have := j.2; omega)
  let eqv : V ≃ Fin (d + 1) ⊕ Fin (b + 1) := ⟨toSum, fromSum, hli, hri⟩
  let H : SimpleGraph (Fin (b + 1)) := {
    Adj := fun i j => G.Adj (fromSum (Sum.inr i)) (fromSum (Sum.inr j))
    symm := ⟨fun _ _ h => G.adj_symm h⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩
  }
  have hiso : G ≃g Audit.A2424.cliqueWith (a := d + 1) H := {
    toEquiv := eqv
    map_rel_iff' := fun {x y} => by
      have hback : ∀ a c : Fin (d + 1) ⊕ Fin (b + 1),
          (Audit.A2424.cliqueWith (a := d + 1) H).Adj a c ↔ G.Adj (fromSum a) (fromSum c) := fun a c => by
        cases a with
        | inl i =>
          cases c with
          | inl j => exact (e.symm.map_rel_iff (a := Sum.inl i) (b := Sum.inl j)).symm
          | inr j =>
            dsimp only [fromSum]; split_ifs with hj
            · exact (e.symm.map_rel_iff (a := Sum.inl i) (b := Sum.inr ⟨j.1, hj⟩)).symm
            · exact ⟨False.elim, fun h => hno_left i (G.adj_symm h)⟩
        | inr i =>
          cases c with
          | inl j =>
            dsimp only [fromSum]; split_ifs with hi
            · exact (e.symm.map_rel_iff (a := Sum.inr ⟨i.1, hi⟩) (b := Sum.inl j)).symm
            · exact ⟨False.elim, hno_left j⟩
          | inr j => rfl
      simpa [eqv, hli x, hli y] using hback (eqv x) (eqv y)
  }
  refine ⟨⟨H, ⟨hiso⟩⟩, fun {t} ht htb hNv => ?_⟩
  set inrSet : Finset V := Finset.univ.map
    ⟨fun j : Fin b => (e.symm (Sum.inr j)).1, fun _ _ h => Sum.inr.inj (e.symm.injective (Subtype.ext h))⟩
  have hsub : G.neighborFinset v ⊆ inrSet := fun w hw => by
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    cases he : e ⟨w, (G.ne_of_adj hadj).symm⟩ with
    | inl i =>
      have h1 : (e.symm (Sum.inl i)).1 = w := by
        have := congrArg (fun x => (e.symm x).1) he
        rw [e.symm_apply_apply] at this; exact this.symm
      exact absurd (h1.symm ▸ hadj) (hno_left i)
    | inr j =>
      have h1 : (e.symm (Sum.inr j)).1 = w := by
        have := congrArg (fun x => (e.symm x).1) he
        rw [e.symm_apply_apply] at this; exact this.symm
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, h1⟩
  have hinr_card : inrSet.card = b := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hv_le : Audit.A2424.vertexDegree G v ≤ b := by
    rw [← degree_eq_vertexDegree G v, ← SimpleGraph.card_neighborFinset_eq_degree, ← hinr_card]
    exact Finset.card_le_card hsub
  have hv_eq : Audit.A2424.vertexDegree G v = b := by
    have hle := countCliques_le_choose (G.induce {w : V | G.Adj v w}) (t - 1)
    rw [induce_adj_card, hNv] at hle
    by_contra hne
    have hlt : Audit.A2424.vertexDegree G v < b := lt_of_le_of_ne hv_le hne
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hc1 : (Audit.A2424.vertexDegree G v).choose (t - 1) ≤ m.choose (t - 1) :=
      Nat.choose_le_choose (t - 1) (by omega)
    have hc2 : (m + 1).choose (t - 1) = m.choose (t - 2) + m.choose (t - 1) := by
      have := Nat.choose_succ_succ m (t - 2)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show t - 2 + 1 = t - 1 by omega] at this; exact this
    have hc3 : 0 < m.choose (t - 2) := Nat.choose_pos (by omega)
    omega
  have hN_eq : G.neighborFinset v = inrSet := Finset.eq_of_subset_of_card_le hsub (by
    rw [hinr_card, SimpleGraph.card_neighborFinset_eq_degree, degree_eq_vertexDegree G v]; exact hv_eq.symm.le)
  have hv_adj : ∀ j : Fin b, G.Adj v (e.symm (Sum.inr j)).1 := fun j =>
    (SimpleGraph.mem_neighborFinset _ _ _).mp (hN_eq ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have htop_Nv : G.induce {w : V | G.Adj v w} = ⊤ :=
    (countCliques_eq_choose_iff_top (G.induce {w : V | G.Adj v w}) (t := t - 1) (by omega)
      (by rw [induce_adj_card, hv_eq]; omega)).mp (by rw [induce_adj_card, hv_eq, hNv])
  have hH_top : H = ⊤ := by
    ext i j; simp only [SimpleGraph.top_adj]; change G.Adj (fromSum (Sum.inr i)) (fromSum (Sum.inr j)) ↔ i ≠ j
    dsimp only [fromSum]
    by_cases hi : i.1 < b <;> by_cases hj : j.1 < b
    · rw [dif_pos hi, dif_pos hj]
      refine ⟨fun h heq => by subst heq; exact G.loopless.irrefl _ h, fun hij => ?_⟩
      have hne' : (⟨(e.symm (Sum.inr ⟨i.1, hi⟩)).1, hv_adj ⟨i.1, hi⟩⟩ : {w : V | G.Adj v w}) ≠
          ⟨(e.symm (Sum.inr ⟨j.1, hj⟩)).1, hv_adj ⟨j.1, hj⟩⟩ := fun h => by
        have h2 : (⟨i.1, hi⟩ : Fin b) = ⟨j.1, hj⟩ := Sum.inr.inj (e.symm.injective (Subtype.ext (Subtype.mk.inj h)))
        exact hij (Fin.ext (congrArg (@Fin.val b) h2))
      have h1 : (G.induce {w : V | G.Adj v w}).Adj
          ⟨(e.symm (Sum.inr ⟨i.1, hi⟩)).1, hv_adj ⟨i.1, hi⟩⟩
          ⟨(e.symm (Sum.inr ⟨j.1, hj⟩)).1, hv_adj ⟨j.1, hj⟩⟩ := by
        rw [htop_Nv]; exact hne'
      exact h1
    · rw [dif_pos hi, dif_neg hj]
      exact ⟨fun _ heq => by subst heq; exact hj hi, fun _ => G.adj_symm (hv_adj ⟨i.1, hi⟩)⟩
    · rw [dif_neg hi, dif_pos hj]
      exact ⟨fun _ heq => by subst heq; exact hi hj, fun _ => hv_adj ⟨j.1, hj⟩⟩
    · rw [dif_neg hi, dif_neg hj]
      exact ⟨fun h => absurd h (G.loopless.irrefl v), fun hij => absurd (Fin.ext (by omega : i.1 = j.1)) hij⟩
  exact ⟨hH_top ▸ hiso⟩
lemma cliqueExtremal_step_of_low_vertex {t b' d : ℕ} (ht : 3 ≤ t) (htd : t ≤ d + 1) {V : Type} [Fintype V] [DecidableEq V] (hcard : Fintype.card V = d + 1 + (b' + 1)) (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, Audit.A2424.vertexDegree G v ≤ d) (v : V) (hNv_le : Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) ≤ b'.choose (t - 1)) (hih : 1 ≤ b' → let G' := G.induce {w : V | w ≠ v}
      Audit.A2424.countCliques G' t ≤ (d + 1).choose t + b'.choose t ∧
      (t ≤ b' → Audit.A2424.countCliques G' t = (d + 1).choose t + b'.choose t →
        Nonempty (G' ≃g Audit.A2424.cliqueWith (a := d + 1) (b := b') ⊤)) ∧
      (b' < t → t ≤ d + 1 →
        (Audit.A2424.countCliques G' t = (d + 1).choose t + b'.choose t ↔
          ∃ H : SimpleGraph (Fin b'), Nonempty (G' ≃g Audit.A2424.cliqueWith (a := d + 1) H)))) :
    Audit.A2424.countCliques G t ≤ (d + 1).choose t + (b' + 1).choose t ∧
    (t ≤ b' + 1 → Audit.A2424.countCliques G t = (d + 1).choose t + (b' + 1).choose t →
      Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) (b := b' + 1) ⊤)) ∧
    (b' + 1 < t → t ≤ d + 1 →
      (Audit.A2424.countCliques G t = (d + 1).choose t + (b' + 1).choose t ↔
        ∃ H : SimpleGraph (Fin (b' + 1)), Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) H))) := by
  set G' := G.induce {w : V | w ≠ v}
  have hcard' : Fintype.card {w : V | w ≠ v} = d + 1 + b' := by rw [induce_ne_card, hcard]; omega
  have hdel : Audit.A2424.countCliques G t =
      Audit.A2424.countCliques G' t + Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) :=
    countCliques_delete_vertex G v (by omega : 1 ≤ t)
  have hback : ∀ (hb : b' + 1 < t),
      (∃ H : SimpleGraph (Fin (b' + 1)), Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) H)) →
      Audit.A2424.countCliques G t = (d + 1).choose t + (b' + 1).choose t := by
    rintro hb ⟨H, ⟨iso⟩⟩
    have hcc := countCliques_congr iso t
    rw [countCliques_cliqueWith H (by omega)] at hcc
    have hH0 : Audit.A2424.countCliques H t = 0 := by
      have := countCliques_le_choose H t; rw [Fintype.card_fin, Nat.choose_eq_zero_of_lt hb] at this; omega
    rw [hcc, hH0, Nat.choose_eq_zero_of_lt hb]
  cases b' with
  | zero =>
    have hNv0 : Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) = 0 := by
      have : (0 : ℕ).choose (t - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega); omega
    have hG'_le : Audit.A2424.countCliques G' t ≤ (d + 1).choose t := by
      have := countCliques_le_choose G' t; simpa [hcard'] using this
    have h1c : (0 + 1).choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    refine ⟨by omega, fun htb => by omega, fun hlt _ => ⟨fun heq => ?_, hback hlt⟩⟩
    have hG'_eq : Audit.A2424.countCliques G' t = (d + 1).choose t := by omega
    have htop : G' = ⊤ := (countCliques_eq_choose_iff_top G' (t := t) (by omega) (by rw [hcard']; omega)).mp
      (by rw [hcard', hG'_eq])
    have eqv' : {w : V | w ≠ v} ≃ Fin (d + 1) := Fintype.equivFinOfCardEq (by simpa using hcard')
    let e0 : G' ≃g Audit.A2424.cliqueWith (a := d + 1) (⊥ : SimpleGraph (Fin 0)) := {
      toEquiv := eqv'.trans (Equiv.sumEmpty (Fin (d + 1)) (Fin 0)).symm
      map_rel_iff' := fun {x y} => by
        change eqv' x ≠ eqv' y ↔ G'.Adj x y
        rw [htop]; exact ⟨fun h heq => h (congrArg eqv' heq), fun h heq => h (eqv'.injective heq)⟩
    }
    exact (extend_cliqueWith_both G hdeg v ⊥ e0).1
  | succ b'' =>
    have ⟨hih_le, hih_uniq, hih_small⟩ := hih (by omega)
    have hpascal : (b'' + 1).choose t + (b'' + 1).choose (t - 1) = (b'' + 1 + 1).choose t := by
      have := Nat.choose_succ_succ (b'' + 1) (t - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ t)] at this
      linarith [this]
    refine ⟨by omega, fun htb heq => ?_, fun hbt _ => ⟨fun heq => ?_, hback hbt⟩⟩
    · have hG'_eq : Audit.A2424.countCliques G' t = (d + 1).choose t + (b'' + 1).choose t := by omega
      have hNv_eq : Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) =
          (b'' + 1).choose (t - 1) := by omega
      have hcw : ∃ H' : SimpleGraph (Fin (b'' + 1)), Nonempty (G' ≃g Audit.A2424.cliqueWith (a := d + 1) H') :=
        if ht' : t ≤ b'' + 1 then ⟨⊤, hih_uniq ht' hG'_eq⟩ else (hih_small (by omega) htd).mp hG'_eq
      rcases hcw with ⟨H', ⟨e⟩⟩
      exact (extend_cliqueWith_both G hdeg v H' e).2 ht htb hNv_eq
    · have hG'_eq : Audit.A2424.countCliques G' t = (d + 1).choose t + (b'' + 1).choose t := by
        rw [Nat.choose_eq_zero_of_lt hbt] at heq
        have h1 : (b'' + 1).choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : (b'' + 1).choose (t - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        omega
      obtain ⟨H', ⟨e⟩⟩ := (hih_small (by omega) htd).mp hG'_eq
      exact (extend_cliqueWith_both G hdeg v H' e).1
lemma triangle_cherry_double_count {V : Type} [Fintype V] (G : SimpleGraph V) : ∑ v : V, Audit.A2424.vertexDegree G v * (Fintype.card V - 1 - Audit.A2424.vertexDegree G v) ≤ 2 * ((Fintype.card V).choose 3 - Audit.A2424.countCliques G 3) := by
  classical
  set T : Finset (Finset V) := Finset.univ.powersetCard 3
  let bad : Finset V → Finset V := fun s =>
    s.filter (fun v => ∃ u ∈ s, ∃ w ∈ s, u ≠ v ∧ w ≠ v ∧ G.Adj v u ∧ ¬ G.Adj v w)
  have hbad_le : ∀ s ∈ T, (bad s).card ≤ if s ∈ G.cliqueFinset 3 then 0 else 2 := fun s hs => by
    have hcard : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    by_cases hcl : s ∈ G.cliqueFinset 3
    · rw [if_pos hcl, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨hvs, _, _, w, hws, _, hwv, _, hna⟩
        exact hna ((SimpleGraph.mem_cliqueFinset_iff.mp hcl).1 hvs hws hwv.symm))]
    · rw [if_neg hcl]; obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      by_contra hgt
      have heq : bad {a, b, c} = {a, b, c} := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; omega)
      have hstep : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → x ∈ bad {x, y, z} → (G.Adj x y ↔ ¬ G.Adj x z) := by
        intro x y z hxy hxz hyz hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu, w, hw, hux, hwx, hadj, hna⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl
        · exact absurd rfl hux
        · rcases hw with rfl | rfl | rfl
          · exact absurd rfl hwx
          · exact absurd hadj hna
          · exact ⟨fun _ => hna, fun _ => hadj⟩
        · rcases hw with rfl | rfl | rfl
          · exact absurd rfl hwx
          · exact ⟨fun h => absurd h hna, fun h => absurd hadj h⟩
          · exact absurd hadj hna
      have h1 := hstep a b c hab hac hbc (by rw [heq]; simp)
      have h2 := hstep b a c hab.symm hbc hac (by
        have : ({a, b, c} : Finset V) = {b, a, c} := by ext x; simp; tauto
        rw [← this, heq]; simp)
      have h3 := hstep c a b hac.symm hbc.symm hab (by
        have : ({a, b, c} : Finset V) = {c, a, b} := by ext x; simp; tauto
        rw [← this, heq]; simp)
      have : (G.Adj b a ↔ G.Adj a b) ∧ (G.Adj c a ↔ G.Adj a c) ∧ (G.Adj c b ↔ G.Adj b c) :=
        ⟨⟨G.adj_symm, G.adj_symm⟩, ⟨G.adj_symm, G.adj_symm⟩, ⟨G.adj_symm, G.adj_symm⟩⟩
      tauto
  have hsum_upper : ∑ s ∈ T, (bad s).card ≤ 2 * ((Fintype.card V).choose 3 - Audit.A2424.countCliques G 3) := by
    calc ∑ s ∈ T, (bad s).card
        ≤ ∑ s ∈ T, (if s ∈ G.cliqueFinset 3 then 0 else 2) := Finset.sum_le_sum hbad_le
      _ = 2 * (T.filter (fun s => s ∉ G.cliqueFinset 3)).card := by
          rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      _ = 2 * ((Fintype.card V).choose 3 - Audit.A2424.countCliques G 3) := by
          congr 1
          have hsub : G.cliqueFinset 3 ⊆ T := fun s hs =>
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (SimpleGraph.mem_cliqueFinset_iff.mp hs).2⟩
          have hpart := Finset.card_filter_add_card_filter_not (s := T) (p := fun s => s ∈ G.cliqueFinset 3)
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Finset.card_powersetCard,
            Finset.card_univ] at hpart
          unfold Audit.A2424.countCliques; omega
  have hsum_lower : ∑ v : V, Audit.A2424.vertexDegree G v *
        (Fintype.card V - 1 - Audit.A2424.vertexDegree G v) = ∑ s ∈ T, (bad s).card := by
    have hswap : ∑ s ∈ T, (bad s).card = ∑ v : V, (T.filter (fun s => v ∈ bad s)).card := by
      simp_rw [Finset.card_eq_sum_ones]
      have h1 : ∀ s ∈ T, ∑ _x ∈ bad s, 1 = ∑ v : V, if v ∈ bad s then 1 else 0 := fun s _ => by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_one]; rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun v _ => ?_
    set N := G.neighborFinset v
    set M := (Finset.univ.erase v) \ N
    have hN : N.card = Audit.A2424.vertexDegree G v := SimpleGraph.card_neighborFinset_eq_degree G v
    have hM : M.card = Fintype.card V - 1 - Audit.A2424.vertexDegree G v := by
      rw [Finset.card_sdiff_of_subset (fun u hu => Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)).symm, Finset.mem_univ u⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hN]
    rw [← hM, ← hN, ← Finset.card_product]
    refine Finset.card_bij (fun p _ => ({v, p.1, p.2} : Finset V)) ?_ ?_ ?_
    · rintro ⟨u, w⟩ hmem; rcases Finset.mem_product.mp hmem with ⟨hu, hw⟩
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      have hwv := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
      have hna : ¬ G.Adj v w := fun h => (Finset.mem_sdiff.mp hw).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨by simp, u, by simp, w, by simp, (G.ne_of_adj hadj).symm, hwv, hadj, hna⟩⟩
      have huw : u ≠ w := fun h => hna (by rwa [← h])
      rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hadj, hwv.symm]), Finset.card_pair huw]
    · rintro ⟨u1, w1⟩ h1 ⟨u2, w2⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hu1, hw1⟩; rcases Finset.mem_product.mp h2 with ⟨hu2, hw2⟩
      have hadj1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu1
      have hadj2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu2
      have hna1 : ¬ G.Adj v w1 := fun h => (Finset.mem_sdiff.mp hw1).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
      have hna2 : ¬ G.Adj v w2 := fun h => (Finset.mem_sdiff.mp hw2).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
      have hu1_in : u1 ∈ ({v, u2, w2} : Finset V) := by rw [← heq]; simp
      have hw1_in : w1 ∈ ({v, u2, w2} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in hw1_in
      refine Prod.ext ?_ ?_
      · rcases hu1_in with h | h | h
        · exact absurd h (G.ne_of_adj hadj1).symm
        · exact h
        · exact absurd (h ▸ hadj1) hna2
      · rcases hw1_in with h | h | h
        · exact absurd h (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw1).1).1
        · exact absurd (h ▸ hadj2) hna1
        · exact h
    · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsT, hvb⟩
      rcases Finset.mem_filter.mp hvb with ⟨hvs, u, hus, w, hws, huv, hwv, hadj, hna⟩
      have huw : u ≠ w := fun h => hna (by rwa [← h])
      refine ⟨(u, w), Finset.mem_product.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj,
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩,
          fun h => hna ((SimpleGraph.mem_neighborFinset _ _ _).mp h)⟩⟩,
        Finset.eq_of_subset_of_card_le (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (by rw [(Finset.mem_powersetCard.mp hsT).2,
          Finset.card_insert_of_notMem (by simp [huv.symm, hwv.symm]), Finset.card_pair huw])⟩
  omega
lemma claim_1_nat_ineq {b d : ℕ} (hb1 : 1 ≤ b) (hbd : b ≤ d) : 2 * ((d + 1 + b).choose 3) < 2 * ((d + 1).choose 3 + b.choose 3) + (d + 1 + b) * b * d := by
  have hreal : (2 : ℝ) * (((d + 1 + b).choose 3 : ℕ) : ℝ) <
      2 * ((((d + 1).choose 3 : ℕ) : ℝ) + ((b.choose 3 : ℕ) : ℝ)) +
        ((d + 1 + b : ℕ) : ℝ) * (b : ℝ) * (d : ℝ) := by
    have hc : ∀ m : ℕ, ((m.choose 3 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := fun m => by
      rw [← realChoose_nat]; unfold Audit.A2424.realChoose
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
    rw [hc, hc, hc]; push_cast
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have : (b : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbd
    nlinarith
  exact_mod_cast hreal
lemma cliqueExtremal_strict_case {t b d : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V) (hlt : Audit.A2424.countCliques G t < (d + 1).choose t + b.choose t) (ht : 1 ≤ t) : Audit.A2424.countCliques G t ≤ (d + 1).choose t + b.choose t ∧ (t ≤ b → Audit.A2424.countCliques G t = (d + 1).choose t + b.choose t → Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) (b := b) ⊤)) ∧
    (b < t → t ≤ d + 1 →
      (Audit.A2424.countCliques G t = (d + 1).choose t + b.choose t ↔
        ∃ H : SimpleGraph (Fin b), Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) H))) :=
  ⟨le_of_lt hlt, fun _ heq => absurd heq (ne_of_lt hlt), fun hbt _ =>
    ⟨fun heq => absurd heq (ne_of_lt hlt), by
      rintro ⟨H, ⟨iso⟩⟩
      have hcc := countCliques_congr iso t
      rw [countCliques_cliqueWith H ht] at hcc
      have hH0 : Audit.A2424.countCliques H t = 0 := by
        have := countCliques_le_choose H t; rw [Fintype.card_fin, Nat.choose_eq_zero_of_lt hbt] at this; omega
      have : b.choose t = 0 := Nat.choose_eq_zero_of_lt hbt; omega⟩⟩
lemma cliqueExtremal_three_type : ∀ (b d : ℕ), 1 ≤ b → b ≤ d + 1 → ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = d + 1 + b → ∀ (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, Audit.A2424.vertexDegree G v ≤ d) → Audit.A2424.countCliques G 3 ≤ (d + 1).choose 3 + b.choose 3 ∧ (3 ≤ b → Audit.A2424.countCliques G 3 = (d + 1).choose 3 + b.choose 3 → Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) (b := b) ⊤)) ∧
          (b < 3 → 3 ≤ d + 1 →
            (Audit.A2424.countCliques G 3 = (d + 1).choose 3 + b.choose 3 ↔
              ∃ H : SimpleGraph (Fin b), Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) H))) := by
  intro b
  induction b with
  | zero => intro _ h; omega
  | succ b' ih =>
    intro d hb1 hbd V _ _ hcard G _ hdeg
    by_cases htd : d + 1 < 3
    · have h0 := countCliques_zero_of_maxDeg_lt G hdeg htd
      have h1 : (d + 1).choose 3 = 0 := Nat.choose_eq_zero_of_lt htd
      have h2 : (b' + 1).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      exact ⟨by omega, fun h => by omega, fun _ h => by omega⟩
    · push_neg at htd
      by_cases hall : ∀ v : V, b' + 1 ≤ Audit.A2424.vertexDegree G v
      · refine cliqueExtremal_strict_case G ?_ (by omega)
        have hle_d : b' + 1 ≤ d := by
          obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
          exact le_trans (hall v) (hdeg v)
        have hdc := triangle_cherry_double_count G; rw [hcard] at hdc
        have hsum : (d + 1 + (b' + 1)) * ((b' + 1) * d) ≤
            ∑ v : V, Audit.A2424.vertexDegree G v * (d + 1 + (b' + 1) - 1 - Audit.A2424.vertexDegree G v) := by
          calc _ = ∑ _v : V, (b' + 1) * d := by simp [Finset.sum_const, Finset.card_univ, hcard]
            _ ≤ _ := Finset.sum_le_sum fun v _ => by
                have h1 := hall v; have h2 := hdeg v
                rw [show d + 1 + (b' + 1) - 1 - Audit.A2424.vertexDegree G v =
                  d + (b' + 1) - Audit.A2424.vertexDegree G v by omega]
                zify [show Audit.A2424.vertexDegree G v ≤ d + (b' + 1) by omega]; nlinarith
        have hcl1 := claim_1_nat_ineq (b := b' + 1) (d := d) (by omega) hle_d
        have hle_ch : Audit.A2424.countCliques G 3 ≤ (d + 1 + (b' + 1)).choose 3 := by
          have := countCliques_le_choose G 3; rwa [hcard] at this
        have hmul : (d + 1 + (b' + 1)) * (b' + 1) * d = (d + 1 + (b' + 1)) * ((b' + 1) * d) := by ring
        omega
      · push_neg at hall; rcases hall with ⟨v, hv_lt⟩
        have hNv_le : Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) 2 ≤ b'.choose 2 :=
          le_trans (induce_adj_card G v ▸ countCliques_le_choose _ 2)
            (Nat.choose_le_choose 2 (Nat.lt_succ_iff.mp hv_lt))
        exact cliqueExtremal_step_of_low_vertex (by omega) htd hcard G hdeg v hNv_le
          (fun hb' => ih d hb' (by omega) {w : V | w ≠ v} (by rw [induce_ne_card, hcard]; omega)
            (G.induce {w : V | w ≠ v}) (induce_ne_maxDeg G v hdeg))
lemma cliqueExtremal_ge_four_type {t : ℕ} (ht : 4 ≤ t) : ∀ (b d : ℕ), 1 ≤ b → b ≤ d + 1 → ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = d + 1 + b → ∀ (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, Audit.A2424.vertexDegree G v ≤ d) → Audit.A2424.countCliques G t ≤ (d + 1).choose t + b.choose t ∧ (t ≤ b → Audit.A2424.countCliques G t = (d + 1).choose t + b.choose t → Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) (b := b) ⊤)) ∧
          (b < t → t ≤ d + 1 →
            (Audit.A2424.countCliques G t = (d + 1).choose t + b.choose t ↔
              ∃ H : SimpleGraph (Fin b), Nonempty (G ≃g Audit.A2424.cliqueWith (a := d + 1) H))) := by
  intro b
  induction b with
  | zero => intro _ h; omega
  | succ b' ih =>
    intro d hb1 hbd V _ _ hcard G _ hdeg
    by_cases htd : d + 1 < t
    · have h0 := countCliques_zero_of_maxDeg_lt G hdeg htd
      have h1 : (d + 1).choose t = 0 := Nat.choose_eq_zero_of_lt htd
      have h2 : (b' + 1).choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
      exact ⟨by omega, fun h => by omega, fun _ h => by omega⟩
    · push_neg at htd
      by_cases hall : ∀ v : V, b'.choose 2 < Audit.A2424.countEdges (G.induce {w : V | G.Adj v w})
      · refine cliqueExtremal_strict_case G ?_ (by omega)
        set L : ℝ := (b'.choose 2 : ℝ); set M : ℝ := (d.choose 2 : ℝ)
        have hxv_le : ∀ v : V, (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) ≤ M := fun v => by
          have h1 := countEdges_le_choose (G.induce {w : V | G.Adj v w}); rw [induce_adj_card] at h1
          dsimp only [M]; exact_mod_cast le_trans h1 (Nat.choose_le_choose 2 (hdeg v))
        have hxv_gt : ∀ v : V, L < (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) := fun v => by
          dsimp only [L]; exact_mod_cast hall v
        have hLM : L < M := by
          obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
          exact lt_of_lt_of_le (hxv_gt v) (hxv_le v)
        have hsum_k3 : ∑ v : V, (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) ≤
            ((d + 1 : ℕ) : ℝ) * M + ((b' + 1 : ℕ) : ℝ) * L := by
          have hsum_nat := sum_neighborhood_edges G
          have hk3 := (cliqueExtremal_three_type (b' + 1) d hb1 hbd V hcard G hdeg).1
          have h3d : 3 * (d + 1).choose 3 = (d + 1) * d.choose 2 := by linarith [Nat.add_one_mul_choose_eq d 2]
          have h3b : 3 * (b' + 1).choose 3 = (b' + 1) * b'.choose 2 := by linarith [Nat.add_one_mul_choose_eq b' 2]
          dsimp only [M, L]
          exact_mod_cast (show ∑ v : V, Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) ≤
            (d + 1) * d.choose 2 + (b' + 1) * b'.choose 2 by omega)
        have hex_lt : ∃ v0 : V, (Audit.A2424.countEdges (G.induce {w : V | G.Adj v0 w}) : ℝ) < M := by
          by_contra hno; push_neg at hno
          have hge : ((d + 1 + (b' + 1) : ℕ) : ℝ) * M ≤
              ∑ v : V, (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) := by
            simpa [Finset.sum_const, Finset.card_univ, hcard] using
              Finset.sum_le_sum (s := Finset.univ) fun v _ => hno v
          push_cast at hge hsum_k3; nlinarith
        rcases hex_lt with ⟨v0, hv0_lt⟩
        have haM : Audit.A2424.realChoose ((t : ℝ) - 2) 2 < M := by
          dsimp only [M]; rw [← realChoose_nat, realChoose_two, realChoose_two]
          have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          have hd' : (t : ℝ) - 1 ≤ (d : ℝ) := by
            have hc : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            rw [← hc]; exact_mod_cast (show t - 1 ≤ d by omega)
          nlinarith
        have hkk_sum : ((t : ℕ) : ℝ) * (Audit.A2424.countCliques G t : ℝ) ≤
            ∑ v : V, Audit.A2424.f t (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) := by
          have hsn : ((t : ℕ) : ℝ) * (Audit.A2424.countCliques G t : ℝ) =
              ∑ v : V, (Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) : ℝ) := by
            exact_mod_cast (sum_neighborhood_cliques G (by omega)).symm
          rw [hsn]; refine Finset.sum_le_sum fun v _ => ?_
          have hkk := clique_kruskal_katona (G.induce {w : V | G.Adj v w}) (r := t - 1) (by omega)
          rwa [show t - 1 + 1 = t by omega] at hkk
        have hf_lt : ∑ v : V, Audit.A2424.f t (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) <
            ∑ v : V, (Audit.A2424.f t L + ((Audit.A2424.f t M - Audit.A2424.f t L) / (M - L)) *
              ((Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) - L)) :=
          Finset.sum_lt_sum (fun v _ => f_secant_le ht (le_of_lt (hxv_gt v)) (hxv_le v) hLM)
            ⟨v0, Finset.mem_univ v0, f_secant_strict ht (hxv_gt v0) hv0_lt haM⟩
        have hrhs_le : ∑ v : V, (Audit.A2424.f t L + ((Audit.A2424.f t M - Audit.A2424.f t L) / (M - L)) *
              ((Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) - L)) ≤
            ((d + 1 : ℕ) : ℝ) * Audit.A2424.f t M + ((b' + 1 : ℕ) : ℝ) * Audit.A2424.f t L := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          have hslope : 0 ≤ (Audit.A2424.f t M - Audit.A2424.f t L) / (M - L) :=
            div_nonneg (sub_nonneg.mpr (f_mono ht (le_of_lt hLM))) (sub_nonneg.mpr (le_of_lt hLM))
          have hsub : (∑ v : V, (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ)) -
              ((d + 1 + (b' + 1) : ℕ) : ℝ) * L ≤ ((d + 1 : ℕ) : ℝ) * (M - L) := by
            push_cast at hsum_k3 ⊢; linarith
          have hmul := mul_le_mul_of_nonneg_left hsub hslope
          have hsimp : ((Audit.A2424.f t M - Audit.A2424.f t L) / (M - L)) * (((d + 1 : ℕ) : ℝ) * (M - L)) =
              ((d + 1 : ℕ) : ℝ) * (Audit.A2424.f t M - Audit.A2424.f t L) := by
            field_simp [ne_of_gt (sub_pos.mpr hLM)]
          push_cast at hsimp hmul ⊢; linarith
        have hrhs_eq : ((d + 1 : ℕ) : ℝ) * Audit.A2424.f t M + ((b' + 1 : ℕ) : ℝ) * Audit.A2424.f t L =
            ((t : ℕ) : ℝ) * (((d + 1).choose t + (b' + 1).choose t : ℕ) : ℝ) := by
          rw [f_nat_choose_two ht d, f_nat_choose_two ht b']
          have h1 : t * (d + 1).choose t = (d + 1) * d.choose (t - 1) := by
            have := Nat.add_one_mul_choose_eq d (t - 1); rw [show t - 1 + 1 = t by omega] at this; linarith
          have h2 : t * (b' + 1).choose t = (b' + 1) * b'.choose (t - 1) := by
            have := Nat.add_one_mul_choose_eq b' (t - 1); rw [show t - 1 + 1 = t by omega] at this; linarith
          exact_mod_cast (show (d + 1) * d.choose (t - 1) + (b' + 1) * b'.choose (t - 1) =
            t * ((d + 1).choose t + (b' + 1).choose t) by linarith [h1, h2])
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        exact_mod_cast (show (Audit.A2424.countCliques G t : ℝ) <
          (((d + 1).choose t + (b' + 1).choose t : ℕ) : ℝ) by nlinarith)
      · push_neg at hall; rcases hall with ⟨v, hv_edges⟩
        have hNv_le : Audit.A2424.countCliques (G.induce {w : V | G.Adj v w}) (t - 1) ≤ b'.choose (t - 1) := by
          have hkk := clique_kruskal_katona (G.induce {w : V | G.Adj v w}) (r := t - 1) (by omega)
          rw [show t - 1 + 1 = t by omega] at hkk
          have hfm := f_mono ht (by exact_mod_cast hv_edges :
            (Audit.A2424.countEdges (G.induce {w : V | G.Adj v w}) : ℝ) ≤ (b'.choose 2 : ℝ))
          rw [f_nat_choose_two ht b'] at hfm
          exact_mod_cast le_trans hkk hfm
        exact cliqueExtremal_step_of_low_vertex (by omega) htd hcard G hdeg v hNv_le
          (fun hb' => ih d hb' (by omega) {w : V | w ≠ v} (by rw [induce_ne_card, hcard]; omega)
            (G.induce {w : V | w ≠ v}) (induce_ne_maxDeg G v hdeg))
lemma countIndependent_eq_countCliques_compl {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) : Audit.A2424.countIndependent G t = Audit.A2424.countCliques Gᶜ t := by
  classical
  unfold Audit.A2424.countIndependent Audit.A2424.countCliques
  congr 1; ext s
  simp only [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.mem_cliqueFinset_iff,
    SimpleGraph.isNIndepSet_iff, SimpleGraph.isNClique_iff, SimpleGraph.isIndepSet_iff, SimpleGraph.isClique_iff]
  exact ⟨fun ⟨hi, hc⟩ => ⟨fun _ hu _ hv huv => ⟨huv, hi hu hv huv⟩, hc⟩,
    fun ⟨hcl, hc⟩ => ⟨fun _ hu _ hv huv => (hcl hu hv huv).2, hc⟩⟩
def compl_completeBipartite_iso (a b : ℕ) : (completeBipartiteGraph (Fin b) (Fin a))ᶜ ≃g Audit.A2424.cliqueWith (a := a) (b := b) ⊤ where
  toEquiv := Equiv.sumComm (Fin b) (Fin a)
  map_rel_iff' := fun {u v} => by cases u <;> cases v <;> simp [Audit.A2424.cliqueWith, completeBipartiteGraph]
theorem solution : Audit.A2424.claim_3 := by
  classical
  intro n d t hd ht G hmin
  set K := completeBipartiteGraph (Fin d) (Fin (n - d))
  by_cases hd0 : d = 0
  · subst hd0
    have hK_bot : K = ⊥ := by
      ext u v; cases u with | inl i => exact Fin.elim0 i | inr _ =>
        cases v with | inl j => exact Fin.elim0 j | inr _ => simp [K, completeBipartiteGraph]
    have hK_cnt : Audit.A2424.countIndependent K t = n.choose t := by
      rw [countIndependent_eq_countCliques_compl, hK_bot,
        show (⊥ : SimpleGraph (Fin 0 ⊕ Fin (n - 0)))ᶜ = ⊤ by ext _ _; simp, countCliques_top]; simp
    refine ⟨?_, fun _ => by omega⟩
    rw [countIndependent_eq_countCliques_compl, hK_cnt]
    simpa using countCliques_le_choose Gᶜ t
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    set Δ := n - 1 - d
    have hcard : Fintype.card (Fin n) = Δ + 1 + d := by rw [Fintype.card_fin]; omega
    have hdeg_compl : ∀ v : Fin n, Audit.A2424.vertexDegree Gᶜ v ≤ Δ := fun v => by
      classical
      have hsum : Audit.A2424.vertexDegree G v + Audit.A2424.vertexDegree Gᶜ v = n - 1 := by
        rw [← degree_eq_vertexDegree G v, ← degree_eq_vertexDegree Gᶜ v,
          ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => ((SimpleGraph.mem_neighborFinset _ _ _).mp h2).2
            ((SimpleGraph.mem_neighborFinset _ _ _).mp h1)
        have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
          ext u
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
            Finset.mem_univ, and_true, SimpleGraph.compl_adj]
          exact ⟨fun h => by rcases h with h | ⟨hne, _⟩; exact (G.ne_of_adj h).symm; exact hne.symm,
            fun hne => if h : G.Adj v u then Or.inl h else Or.inr ⟨hne.symm, h⟩⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have := hmin v; omega
    have hK_cnt : Audit.A2424.countIndependent K t = (Δ + 1).choose t + d.choose t := by
      rw [countIndependent_eq_countCliques_compl,
        countCliques_congr (compl_completeBipartite_iso (n - d) d) t,
        countCliques_cliqueWith ⊤ (by omega), countCliques_top, Fintype.card_fin]
      congr 1; congr 1; omega
    have hmain : Audit.A2424.countCliques Gᶜ t ≤ (Δ + 1).choose t + d.choose t ∧
        (t ≤ d → Audit.A2424.countCliques Gᶜ t = (Δ + 1).choose t + d.choose t →
          Nonempty (Gᶜ ≃g Audit.A2424.cliqueWith (a := Δ + 1) (b := d) ⊤)) := by
      rcases eq_or_lt_of_le ht with rfl | ht4
      · have ⟨h1, h2, _⟩ := cliqueExtremal_three_type d Δ hd1 (by omega) (Fin n) hcard Gᶜ hdeg_compl
        exact ⟨h1, h2⟩
      · have ⟨h1, h2, _⟩ := cliqueExtremal_ge_four_type ht4 d Δ hd1 (by omega) (Fin n) hcard Gᶜ hdeg_compl
        exact ⟨h1, h2⟩
    dsimp only
    rw [countIndependent_eq_countCliques_compl, hK_cnt]
    refine ⟨hmain.1, fun htd heq => ?_⟩
    obtain ⟨iso1⟩ := hmain.2 htd heq
    let eCast : Audit.A2424.cliqueWith (a := Δ + 1) (b := d) ⊤ ≃g
        Audit.A2424.cliqueWith (a := n - d) (b := d) ⊤ := {
      toEquiv := Equiv.sumCongr (finCongr (by omega)) (Equiv.refl (Fin d))
      map_rel_iff' := fun {u v} => by cases u <;> cases v <;> simp [Audit.A2424.cliqueWith]
    }
    let isoCompl : Gᶜ ≃g Kᶜ := (iso1.trans eCast).trans (compl_completeBipartite_iso (n - d) d).symm
    exact ⟨{
      toEquiv := isoCompl.toEquiv
      map_rel_iff' := fun {u v} => by
        by_cases huv : u = v
        · subst huv; simp
        · have hne : isoCompl u ≠ isoCompl v := fun h => huv (isoCompl.injective h)
          have h := isoCompl.map_rel_iff (a := u) (b := v)
          simp only [SimpleGraph.compl_adj, huv, hne, ne_eq, not_false_eq_true, true_and] at h
          exact not_iff_not.mp h
    }⟩

end Sub.S6517
