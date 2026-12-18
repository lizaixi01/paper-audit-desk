import Mathlib
import Audit.A2372

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6586

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by have ⟨t, ht⟩ := Nat.even_mul_pred_self (k + 1); simp only [Nat.add_sub_cancel] at ht; rw [mul_comm] at ht; omega
private lemma two_mul_tri' (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by have ⟨t, ht⟩ := Nat.even_mul_pred_self k; omega
private lemma list_all_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]
private lemma list_sum_map_range (N : ℕ) (g : ℕ → ℕ) : ((List.range N).map g).sum = ∑ k ∈ Finset.range N, g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
private lemma length_filter_flatten_map {α β : Type*} (l : List α) (g : α → List β) (P : β → Bool) : ((l.map g).flatten.filter P).length = (l.map fun a => ((g a).filter P).length).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.sum_cons, ih]
private lemma prod_Icc_rev {R : Type*} [CommMonoid R] (M : ℕ) (f : ℕ → R) : ∏ j ∈ Finset.range M, f (M - j) = ∏ k ∈ Finset.Icc 1 M, f k := by
  refine Finset.prod_bij (fun j _ => M - j)
    (fun j hj => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
    (fun j₁ hj₁ j₂ hj₂ h => by rw [Finset.mem_range] at hj₁ hj₂; omega)
    (fun k hk => ⟨M - k, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ => rfl)
private lemma prod_Icc_shift {R : Type*} [CommMonoid R] (M : ℕ) (f : ℕ → R) : ∏ j ∈ Finset.range M, f (j + 1) = ∏ k ∈ Finset.Icc 1 M, f k := by
  refine Finset.prod_bij (fun j _ => j + 1)
    (fun j hj => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
    (fun _ _ _ _ h => by omega)
    (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ => rfl)
private lemma mem_anti {n : ℕ} {p : ℕ × ℕ} : p ∈ Finset.HasAntidiagonal.antidiagonal n ↔ p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal
private lemma coeff_X_pow_mul (a : ℕ) (f : PowerSeries ℤ) (s : ℕ) : PowerSeries.coeff s (PowerSeries.X ^ a * f) = if a ≤ s then PowerSeries.coeff (s - a) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases h : a ≤ s
  · rw [if_pos h, Finset.sum_eq_single (a, s - a)]
    · simp
    · intro p hp hne; rw [mem_anti] at hp; rw [PowerSeries.coeff_X_pow]
      split_ifs with hpa
      · exfalso; apply hne; ext <;> [exact hpa; (dsimp; omega)]
      · simp
    · intro hnot; exfalso; exact hnot (mem_anti.mpr (by omega))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_anti] at hp; rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
private lemma coeff_mul_X_pow (a : ℕ) (f : PowerSeries ℤ) (s : ℕ) : PowerSeries.coeff s (f * PowerSeries.X ^ a) = if a ≤ s then PowerSeries.coeff (s - a) f else 0 := by rw [mul_comm, coeff_X_pow_mul]
private lemma coeff_int_mul (c : ℤ) (f : PowerSeries ℤ) (s : ℕ) : PowerSeries.coeff s (PowerSeries.C c * f) = c * PowerSeries.coeff s f := PowerSeries.coeff_C_mul s f c
private lemma coeff_eq_of_mul_congr {N : ℕ} {f g h : PowerSeries ℤ}
    (hfg : ∀ s ≤ N, PowerSeries.coeff s f = PowerSeries.coeff s g) :
    ∀ s ≤ N, PowerSeries.coeff s (f * h) = PowerSeries.coeff s (g * h) := by
  intro s hs; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_anti] at hp; rw [hfg p.1 (by omega)]
private lemma coeff_eq_of_mul_congr_right {N : ℕ} {f g h : PowerSeries ℤ}
    (hgh : ∀ s ≤ N, PowerSeries.coeff s g = PowerSeries.coeff s h) :
    ∀ s ≤ N, PowerSeries.coeff s (f * g) = PowerSeries.coeff s (f * h) := by
  intro s hs; rw [mul_comm f g, mul_comm f h]; exact coeff_eq_of_mul_congr hgh s hs
private lemma choices_mem_bounds : ∀ (m s : ℕ) (p : List (ℕ × Bool)), p ∈ Audit.A2372.choices m s → (∀ x ∈ p, 1 ≤ x.1 ∧ x.1 ≤ m) ∧ (p.map Prod.fst).sum = s := by
  intro m; induction m with
  | zero =>
    intro s p hp; unfold Audit.A2372.choices at hp; split_ifs at hp with hs
    · simp only [List.mem_singleton] at hp; subst hp
      have hs0 : s = 0 := by simpa using hs
      exact ⟨by simp, by simp [hs0]⟩
    · simp at hp
  | succ m ih =>
    intro s p hp; unfold Audit.A2372.choices at hp; rw [List.mem_flatten] at hp; rcases hp with ⟨l, hl, hpl⟩; rw [List.mem_map] at hl; rcases hl with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk; have hks : k * (m + 1) ≤ s := Nat.mul_le_of_le_div (m + 1) k s (Nat.lt_succ_iff.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.sub_zero] at hpl
      have ⟨hb, hsum⟩ := ih s p hpl; exact ⟨fun x hx => ⟨(hb x hx).1, Nat.le_succ_of_le (hb x hx).2⟩, hsum⟩
    · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hpl
      rcases hpl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have ⟨hb, hsum⟩ := ih (s - k * (m + 1)) t ht
        refine ⟨fun x hx => ?_, by simp [List.map_append, List.sum_append, List.map_replicate, hsum]; omega⟩
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; exact ⟨Nat.succ_pos m, le_rfl⟩
        · exact ⟨(hb x hx).1, Nat.le_succ_of_le (hb x hx).2⟩
      · have ⟨hb, hsum⟩ := ih (s - k * (m + 1)) t ht
        have h1 : (m + 1) + (k - 1) * (m + 1) = k * (m + 1) := by
          cases k with | zero => exact absurd rfl hk0 | succ k' => simp [Nat.succ_mul]; omega
        refine ⟨fun x hx => ?_, by simp [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_replicate, hsum]; omega⟩
        simp only [List.mem_cons, List.mem_append] at hx; rcases hx with rfl | hx | hx
        · exact ⟨Nat.succ_pos m, le_rfl⟩
        · rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; exact ⟨Nat.succ_pos m, le_rfl⟩
        · exact ⟨(hb x hx).1, Nat.le_succ_of_le (hb x hx).2⟩
private def cntValid (e m s curE : ℕ) : ℕ := ((Audit.A2372.choices m s).filter fun p =>
    Audit.A2372.valid p && ((p.filter fun v => v.1 % 2 == 0).length == curE) &&
    p.all (fun (v, _) => if v % 2 == 0 then v % 4 == 2 else v < 2 * e)).length
private lemma filter_length_eq_sum_range {α : Type*} (l : List α) (f : α → ℕ) (P : α → Bool)
    (N : ℕ) (hbound : ∀ x ∈ l, P x = true → f x < N) :
    (l.filter P).length = ∑ e ∈ Finset.range N, (l.filter fun x => P x && (f x == e)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht : ∀ x ∈ t, P x = true → f x < N := fun x hx => hbound x (List.mem_cons_of_mem a hx); rw [List.filter_cons]
    by_cases hPa : P a = true
    · have hfa : f a < N := hbound a List.mem_cons_self hPa
      simp only [hPa, ↓reduceIte, List.length_cons, ih ht]
      have hterm : ∀ e ∈ Finset.range N, ((a :: t).filter fun x => P x && (f x == e)).length = (if f a = e then 1 else 0) + (t.filter fun x => P x && (f x == e)).length := by
        intro e _; rw [List.filter_cons]; simp only [hPa, Bool.true_and]
        by_cases hfe : f a = e
        · subst hfe; simp; omega
        · simp [beq_false_of_ne hfe, hfe]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hfa)]; omega
    · have hPaf : P a = false := Bool.eq_false_iff.mpr hPa
      simp only [hPaf, Bool.false_eq_true, ↓reduceIte, ih ht]; exact Finset.sum_congr rfl fun e _ => by rw [List.filter_cons]; simp [hPaf]
private lemma two_mul_even_le_sum (p : List (ℕ × Bool)) (hb : ∀ x ∈ p, 1 ≤ x.1) : 2 * (p.filter fun v => v.1 % 2 == 0).length ≤ (p.map Prod.fst).sum := by
  induction p with
  | nil => simp
  | cons a t ih =>
    have h1 := hb a List.mem_cons_self; have h2 := ih fun x hx => hb x (List.mem_cons_of_mem a hx); rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases ha : a.1 % 2 = 0
    · simp only [ha, beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]; omega
private lemma second_eq_sum_cntValid (n : ℕ) : Audit.A2372.second (2 * n) = ∑ e ∈ Finset.range (n + 1), cntValid e (2 * n) (2 * n) e := by
  unfold Audit.A2372.second; have hbound : ∀ p ∈ Audit.A2372.choices (2 * n) (2 * n), (let even := (p.filter fun v => v.1 % 2 == 0).length
       Audit.A2372.valid p && p.all (fun (v, _) => if v % 2 == 0 then v % 4 == 2 else v < 2 * even)) = true →
      (p.filter fun v => v.1 % 2 == 0).length < n + 1 := by
    intro p hp _; have ⟨hb, hsum⟩ := choices_mem_bounds (2 * n) (2 * n) p hp; have := two_mul_even_le_sum p fun x hx => (hb x hx).1; omega
  rw [filter_length_eq_sum_range _ (fun p => (p.filter fun v => v.1 % 2 == 0).length) _ (n + 1) hbound]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold cntValid; congr 1
  refine List.filter_congr fun p _ => ?_
  by_cases he : (p.filter fun v => v.1 % 2 == 0).length = e
  · simp [he]
  · simp [beq_false_of_ne he]
private lemma valid_append_fresh (v : ℕ) (t : List (ℕ × Bool))
    (ht : ∀ x ∈ t, x.1 < v) (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 = v) :
    Audit.A2372.valid (l ++ t) = (Audit.A2372.valid l && Audit.A2372.valid t) := by
  unfold Audit.A2372.valid; rw [List.all_append]; congr 1
  · refine list_all_congr_mem fun ⟨u, b⟩ hx => ?_
    have hxv : u = v := hl (u, b) hx; dsimp only; split_ifs with h2
    · rfl
    · have hfilt : (t.filter fun x => u == x.1 && b == x.2) = [] := List.filter_eq_nil_iff.mpr fun x hx' => by have := ht x hx'; simp [beq_false_of_ne (by omega : u ≠ x.1)]
      rw [List.filter_append, hfilt, List.append_nil]
  · refine list_all_congr_mem fun ⟨u, b⟩ hx => ?_
    have hxv : u < v := ht (u, b) hx; dsimp only; split_ifs with h2
    · rfl
    · have hfilt : (l.filter fun x => u == x.1 && b == x.2) = [] := List.filter_eq_nil_iff.mpr fun x hx' => by have := hl x hx'; simp [beq_false_of_ne (by omega : u ≠ x.1)]
      rw [List.filter_append, hfilt, List.nil_append]
private lemma valid_replicate_false (v k : ℕ) : Audit.A2372.valid (List.replicate k (v, false)) = (if v % 2 == 0 then true else decide (k ≤ 1)) := by
  unfold Audit.A2372.valid
  cases k with
  | zero => simp
  | succ k' =>
    by_cases hv : v % 2 = 0
    · simp [hv]
    · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, List.all_replicate, Nat.succ_ne_zero]
      have hfl : ((List.replicate (k' + 1) (v, false)).filter fun u => v == u.1 && false == u.2) = List.replicate (k' + 1) (v, false) := List.filter_eq_self.mpr fun x hx => by rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; simp
      rw [hfl, List.length_replicate]
private lemma valid_bar_replicate (v k : ℕ) (hk : 1 ≤ k) : Audit.A2372.valid ((v, true) :: List.replicate (k - 1) (v, false)) = (if v % 2 == 0 then false else decide (k ≤ 2)) := by
  unfold Audit.A2372.valid
  by_cases hv : v % 2 = 0
  · simp [hv]
  · have hvb : (v % 2 == 0) = false := beq_false_of_ne hv
    have hfl1 : ((List.replicate (k - 1) (v, false)).filter fun u => v == u.1 && true == u.2) = [] := List.filter_eq_nil_iff.mpr fun x hx => by rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; simp
    simp only [List.all_cons, hvb, Bool.false_eq_true, ↓reduceIte, List.filter_cons, beq_self_eq_true, Bool.and_self, hfl1, List.length_cons, List.length_nil, Nat.zero_add, le_refl, decide_true, Bool.true_and]
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => simp
      | succ k'' =>
        have hfl2 : (((v, true) :: List.replicate (k'' + 1) (v, false)).filter fun u => v == u.1 && false == u.2) = List.replicate (k'' + 1) (v, false) := by
          rw [List.filter_cons]; simp only [beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact List.filter_eq_self.mpr fun x hx => by rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; simp
        simp only [Nat.add_sub_cancel, List.all_replicate, Nat.succ_ne_zero, ↓reduceIte, hvb, Bool.false_eq_true, hfl2, List.length_replicate]
        by_cases hk'' : k'' = 0
        · subst hk''; simp
        · simp [show ¬ (k'' + 1 ≤ 1) by omega, show ¬ (k'' + 2 ≤ 2) by omega]
private lemma cntValid_zero (e s curE : ℕ) : cntValid e 0 s curE = if s = 0 ∧ curE = 0 then 1 else 0 := by
  unfold cntValid Audit.A2372.choices
  by_cases hs : s = 0
  · subst hs; by_cases hc : curE = 0
    · subst hc; simp [Audit.A2372.valid]
    · simp [Audit.A2372.valid, beq_false_of_ne (Ne.symm hc), hc]
  · simp [beq_false_of_ne hs, hs]
private lemma cntValid_succ_step (e m s curE : ℕ) : cntValid e (m + 1) s curE = ∑ k ∈ Finset.range (s / (m + 1) + 1), if k = 0 then cntValid e m s curE
        else if (m + 1) % 2 = 0 then
          if (m + 1) % 4 = 2 ∧ k ≤ curE then cntValid e m (s - k * (m + 1)) (curE - k) else 0
        else if m + 1 < 2 * e then
          if k = 1 then 2 * cntValid e m (s - (m + 1)) curE
          else if k = 2 then cntValid e m (s - 2 * (m + 1)) curE else 0
        else 0 := by
  unfold cntValid; conv_lhs => unfold Audit.A2372.choices; rw [length_filter_flatten_map, list_sum_map_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hkb : (k == 0) = false := beq_false_of_ne hk0
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0; simp only [hkb, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.length_append, List.filter_map, List.length_map, hk0]
    have hlt_m : ∀ t ∈ Audit.A2372.choices m (s - k * (m + 1)), ∀ x ∈ t, x.1 < m + 1 := fun t ht x hx =>
      Nat.lt_succ_of_le ((choices_mem_bounds m (s - k * (m + 1)) t ht).1 x hx).2
    let pred (c : ℕ) (t : List (ℕ × Bool)) : Bool := Audit.A2372.valid t && ((t.filter fun v => v.1 % 2 == 0).length == c) &&
        t.all fun x => if x.1 % 2 == 0 then x.1 % 4 == 2 else x.1 < 2 * e
    have hrep_b : ∀ x ∈ List.replicate k (m + 1, false), x.1 = m + 1 := fun x hx =>
      congrArg Prod.fst (List.mem_replicate.mp hx).2
    have hpref_b : ∀ x ∈ ((m + 1, true) :: List.replicate (k - 1) (m + 1, false)), x.1 = m + 1 := fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => congrArg Prod.fst h) fun h => congrArg Prod.fst (List.mem_replicate.mp h).2
    have hbr_eval : ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 = m + 1) → ∀ t ∈ Audit.A2372.choices m (s - k * (m + 1)), pred curE (l ++ t) = (Audit.A2372.valid l &&
              l.all (fun x => if x.1 % 2 == 0 then x.1 % 4 == 2 else x.1 < 2 * e) &&
              decide ((l.filter fun v => v.1 % 2 == 0).length ≤ curE) &&
              pred (curE - (l.filter fun v => v.1 % 2 == 0).length) t) := by
      intro l hl t ht; simp only [pred]; rw [valid_append_fresh (m + 1) t (hlt_m t ht) l hl, List.filter_append, List.length_append, List.all_append]; set a := (l.filter fun v => v.1 % 2 == 0).length; set b := (t.filter fun v => v.1 % 2 == 0).length
      by_cases hale : a ≤ curE
      · have hbeq : (a + b == curE) = (b == curE - a) := by
          by_cases h : b = curE - a
          · rw [beq_iff_eq.mpr (by omega : a + b = curE), beq_iff_eq.mpr h]
          · rw [beq_false_of_ne (by omega : a + b ≠ curE), beq_false_of_ne h]
        rw [decide_eq_true hale, hbeq]; cases Audit.A2372.valid l <;> cases Audit.A2372.valid t <;>
          cases l.all _ <;> cases t.all _ <;> cases (b == curE - a) <;> rfl
      · rw [decide_eq_false hale, beq_false_of_ne (by omega : a + b ≠ curE)]
        cases Audit.A2372.valid l <;> cases Audit.A2372.valid t <;> cases l.all _ <;> cases t.all _ <;> rfl
    have hfilt_len : ∀ (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 = m + 1), ((Audit.A2372.choices m (s - k * (m + 1))).filter (fun t => pred curE (l ++ t))).length = if Audit.A2372.valid l &&
            l.all (fun x => if x.1 % 2 == 0 then x.1 % 4 == 2 else x.1 < 2 * e) &&
            decide ((l.filter fun v => v.1 % 2 == 0).length ≤ curE) then
            cntValid e m (s - k * (m + 1)) (curE - (l.filter fun v => v.1 % 2 == 0).length)
          else 0 := by
      intro l hl
      have hcongr : (Audit.A2372.choices m (s - k * (m + 1))).filter (fun t => pred curE (l ++ t)) = (Audit.A2372.choices m (s - k * (m + 1))).filter (fun t =>
            (Audit.A2372.valid l &&
              l.all (fun x => if x.1 % 2 == 0 then x.1 % 4 == 2 else x.1 < 2 * e) &&
              decide ((l.filter fun v => v.1 % 2 == 0).length ≤ curE)) &&
            pred (curE - (l.filter fun v => v.1 % 2 == 0).length) t) :=
        List.filter_congr fun t ht => hbr_eval l hl t ht
      rw [hcongr]
      cases hflag : Audit.A2372.valid l &&
          l.all (fun x => if x.1 % 2 == 0 then x.1 % 4 == 2 else x.1 < 2 * e) &&
          decide ((l.filter fun v => v.1 % 2 == 0).length ≤ curE)
      · simp
      · simp [cntValid, pred]
    have h1eq := hfilt_len (List.replicate k (m + 1, false)) hrep_b; have h2eq := hfilt_len ((m + 1, true) :: List.replicate (k - 1) (m + 1, false)) hpref_b
    change ((Audit.A2372.choices m (s - k * (m + 1))).filter (fun t => pred curE (List.replicate k (m + 1, false) ++ t))).length + ((Audit.A2372.choices m (s - k * (m + 1))).filter (fun t => pred curE (((m + 1, true) :: List.replicate (k - 1) (m + 1, false)) ++ t))).length = _
    rw [h1eq, h2eq, valid_replicate_false, valid_bar_replicate _ _ hk1]
    by_cases hev : (m + 1) % 2 = 0
    · have hf1 : ((List.replicate k (m + 1, false)).filter fun v => v.1 % 2 == 0).length = k := by
        rw [List.filter_eq_self.mpr fun x hx => by rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; simp [hev], List.length_replicate]
      simp only [hev, beq_self_eq_true, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.add_zero, List.all_replicate, hk0, Bool.true_and, hf1]
      by_cases hcond : (m + 1) % 4 = 2 ∧ k ≤ curE
      · simp [cntValid, hcond.1, hcond.2, beq_iff_eq]
      · by_cases h4 : (m + 1) % 4 = 2
        · have hle : ¬ k ≤ curE := fun h => hcond ⟨h4, h⟩
          simp [h4, hle, hcond]
        · simp [beq_false_of_ne h4, h4, hcond]
    · have hevb : ((m + 1) % 2 == 0) = false := beq_false_of_ne hev
      have hf1 : ((List.replicate k (m + 1, false)).filter fun v => v.1 % 2 == 0).length = 0 := by rw [List.filter_eq_nil_iff.mpr fun x hx => by rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; simp [hevb]]; rfl
      have hf2 : (((m + 1, true) :: List.replicate (k - 1) (m + 1, false)).filter fun v => v.1 % 2 == 0).length = 0 := by rw [List.filter_eq_nil_iff.mpr fun x hx => by simp [hpref_b x hx, hevb]]; rfl
      simp only [hev, hevb, Bool.false_eq_true, ↓reduceIte, List.all_replicate, List.all_cons, hk0, hf1, hf2, Nat.zero_le, decide_true, Bool.and_true, Nat.sub_zero]
      by_cases hlt : m + 1 < 2 * e
      · simp only [hlt, decide_true, Bool.and_true, ↓reduceIte, Bool.true_and]
        by_cases hk1' : k = 1
        · subst hk1'; simp [cntValid]; ring
        · by_cases hk2' : k = 2
          · subst hk2'; simp [cntValid, show ¬ (2 ≤ 1) by omega, show (2 : ℕ) ≠ 1 by omega]
          · have : ¬ k ≤ 1 := by omega
            have : ¬ k ≤ 2 := by omega
            simp [hk1', hk2', *]
      · simp [hlt]
private noncomputable def cntGF (e m curE : ℕ) : PowerSeries ℤ := PowerSeries.mk fun s => (cntValid e m s curE : ℤ)
private noncomputable def evenGF : ℕ → ℕ → PowerSeries ℤ
  | 0, curE => if curE = 0 then 1 else 0
  | m + 1, curE =>
    if (m + 1) % 4 = 2 then
      ∑ k ∈ Finset.range (curE + 1), PowerSeries.X ^ (k * (m + 1)) * evenGF m (curE - k)
    else evenGF m curE
private noncomputable def oddPoly (e : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | m + 1 =>
    if (m + 1) % 2 = 1 ∧ m + 1 < 2 * e then
      oddPoly e m * (1 + 2 * PowerSeries.X ^ (m + 1) + PowerSeries.X ^ (2 * (m + 1)))
    else oddPoly e m
private lemma cntGF_eq_evenGF_mul_oddPoly (e m : ℕ) : ∀ curE, cntGF e m curE = evenGF m curE * oddPoly e m := by
  induction m with
  | zero =>
    intro curE; ext s; simp only [cntGF, PowerSeries.coeff_mk, cntValid_zero, evenGF, oddPoly, mul_one]
    by_cases hc : curE = 0
    · subst hc; simp only [↓reduceIte, and_true, PowerSeries.coeff_one]; split_ifs <;> simp
    · simp [hc]
  | succ m ih =>
    intro curE; ext s; simp only [cntGF, PowerSeries.coeff_mk, cntValid_succ_step, Nat.cast_sum]
    by_cases hev : (m + 1) % 2 = 0
    · have hodd_eq : oddPoly e (m + 1) = oddPoly e m := by
        dsimp only [oddPoly]; rw [if_neg (by omega)]
      by_cases h4 : (m + 1) % 4 = 2
      · rw [hodd_eq, show evenGF (m + 1) curE = ∑ k ∈ Finset.range (curE + 1), PowerSeries.X ^ (k * (m + 1)) * evenGF m (curE - k) by simp [evenGF, h4], Finset.sum_mul, map_sum]
        have hL : ∑ k ∈ Finset.range (s / (m + 1) + 1), ((if k = 0 then cntValid e m s curE
                else if (m + 1) % 2 = 0 then
                  if (m + 1) % 4 = 2 ∧ k ≤ curE then cntValid e m (s - k * (m + 1)) (curE - k) else 0
                else if m + 1 < 2 * e then
                  if k = 1 then 2 * cntValid e m (s - (m + 1)) curE
                  else if k = 2 then cntValid e m (s - 2 * (m + 1)) curE else 0
                else 0 : ℕ) : ℤ) =
            ∑ k ∈ (Finset.range (s / (m + 1) + 1)).filter (· ≤ curE), (cntValid e m (s - k * (m + 1)) (curE - k) : ℤ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk0 : k = 0 <;> simp [hk0, hev, h4]
        have hR : ∑ k ∈ Finset.range (curE + 1), PowerSeries.coeff s (PowerSeries.X ^ (k * (m + 1)) * evenGF m (curE - k) * oddPoly e m) = ∑ k ∈ (Finset.range (curE + 1)).filter (fun k => k * (m + 1) ≤ s), (cntValid e m (s - k * (m + 1)) (curE - k) : ℤ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, coeff_X_pow_mul, ← ih (curE - k)]; simp [cntGF]
        rw [hL, hR]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, Nat.mul_le_of_le_div (m + 1) k s (by omega)⟩, fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr h2), by omega⟩⟩
      · rw [hodd_eq, show evenGF (m + 1) curE = evenGF m curE by simp [evenGF, h4], ← ih curE, Finset.sum_eq_single 0]
        · simp [cntGF]
        · intro k _ hk0; simp [hk0, hev, h4]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · have hodd : (m + 1) % 2 = 1 := by omega
      rw [show evenGF (m + 1) curE = evenGF m curE by simp [evenGF, show (m + 1) % 4 ≠ 2 by omega]]
      by_cases hlt : m + 1 < 2 * e
      · rw [show oddPoly e (m + 1) = oddPoly e m * (1 + 2 * PowerSeries.X ^ (m + 1) + PowerSeries.X ^ (2 * (m + 1))) by
            simp [oddPoly, hodd, hlt], ← mul_assoc, ← ih curE]
        have hrhs : PowerSeries.coeff s (cntGF e m curE * (1 + 2 * PowerSeries.X ^ (m + 1) + PowerSeries.X ^ (2 * (m + 1)))) = (cntValid e m s curE : ℤ) + (if m + 1 ≤ s then 2 * (cntValid e m (s - (m + 1)) curE : ℤ) else 0) + (if 2 * (m + 1) ≤ s then (cntValid e m (s - 2 * (m + 1)) curE : ℤ) else 0) := by
          have hmul : cntGF e m curE * (1 + 2 * PowerSeries.X ^ (m + 1) + PowerSeries.X ^ (2 * (m + 1))) = cntGF e m curE + PowerSeries.C 2 * (cntGF e m curE * PowerSeries.X ^ (m + 1)) + cntGF e m curE * PowerSeries.X ^ (2 * (m + 1)) := by have : PowerSeries.C (2 : ℤ) = 2 := rfl; rw [this]; ring
          rw [hmul, map_add, map_add, coeff_int_mul, coeff_mul_X_pow, coeff_mul_X_pow]; simp only [cntGF, PowerSeries.coeff_mk]; split_ifs <;> ring
        rw [hrhs]
        have hterm : ∀ k, ((if k = 0 then cntValid e m s curE
              else if (m + 1) % 2 = 0 then
                if (m + 1) % 4 = 2 ∧ k ≤ curE then cntValid e m (s - k * (m + 1)) (curE - k) else 0
              else if m + 1 < 2 * e then
                if k = 1 then 2 * cntValid e m (s - (m + 1)) curE
                else if k = 2 then cntValid e m (s - 2 * (m + 1)) curE else 0
              else 0 : ℕ) : ℤ) =
            (if k = 0 then (cntValid e m s curE : ℤ) else 0) +
            (if k = 1 then 2 * (cntValid e m (s - (m + 1)) curE : ℤ) else 0) +
            (if k = 2 then (cntValid e m (s - 2 * (m + 1)) curE : ℤ) else 0) := by
          intro k; by_cases hk0 : k = 0
          · subst hk0; simp
          · by_cases hk1 : k = 1
            · subst hk1; simp [hev, hlt]
            · by_cases hk2 : k = 2
              · subst hk2; simp [hev, hlt]
              · simp [hk0, hk1, hk2, hev, hlt]
        rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos _))]
        have h1 : (1 ∈ Finset.range (s / (m + 1) + 1)) ↔ m + 1 ≤ s := by rw [Finset.mem_range]; have := Nat.le_div_iff_mul_le (k := m + 1) (x := 1) (y := s) (Nat.succ_pos m); omega
        have h2 : (2 ∈ Finset.range (s / (m + 1) + 1)) ↔ 2 * (m + 1) ≤ s := by rw [Finset.mem_range]; have := Nat.le_div_iff_mul_le (k := m + 1) (x := 2) (y := s) (Nat.succ_pos m); omega
        by_cases ha : m + 1 ≤ s <;> by_cases hb : 2 * (m + 1) ≤ s <;>
          simp [h1.mpr, mt h1.mp, h2.mpr, mt h2.mp, ha, hb]
      · rw [show oddPoly e (m + 1) = oddPoly e m by simp [oddPoly, hodd, hlt], ← ih curE, Finset.sum_eq_single 0]
        · simp [cntGF]
        · intro k _ hk0; simp [hk0, hev, hlt]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
private noncomputable def substX2 (f : PowerSeries ℤ) : PowerSeries ℤ := PowerSeries.mk fun s => if s % 2 = 0 then PowerSeries.coeff (s / 2) f else 0
private lemma coeff_substX2_even (f : PowerSeries ℤ) (n : ℕ) : PowerSeries.coeff (2 * n) (substX2 f) = PowerSeries.coeff n f := by simp [substX2]
private lemma coeff_substX2_odd (f : PowerSeries ℤ) (n : ℕ) : PowerSeries.coeff (2 * n + 1) (substX2 f) = 0 := by simp [substX2]
private lemma substX2_one : substX2 1 = 1 := by
  ext s; simp only [substX2, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hs : s = 0
  · subst hs; simp
  · by_cases he : s % 2 = 0
    · simp [he, hs, show s / 2 ≠ 0 by omega]
    · simp [he, hs]
private lemma substX2_zero : substX2 0 = 0 := by ext s; simp [substX2]
private lemma substX2_add (f g : PowerSeries ℤ) : substX2 (f + g) = substX2 f + substX2 g := by ext s; simp only [substX2, PowerSeries.coeff_mk, map_add]; split_ifs <;> ring
private lemma substX2_X_pow (k : ℕ) : substX2 (PowerSeries.X ^ k) = PowerSeries.X ^ (2 * k) := by
  ext s; simp only [substX2, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases he : s % 2 = 0
  · simp [he, show s / 2 = k ↔ s = 2 * k by omega]
  · simp [he, show s ≠ 2 * k by omega]
private lemma substX2_mul (f g : PowerSeries ℤ) : substX2 (f * g) = substX2 f * substX2 g := by
  ext s; simp only [substX2, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hs : s % 2 = 0
  · rw [ite_eq_left hs]
    have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (if p.1 % 2 = 0 then PowerSeries.coeff (p.1 / 2) f else 0) * (if p.2 % 2 = 0 then PowerSeries.coeff (p.2 / 2) g else 0) = ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 % 2 = 0 ∧ p.2 % 2 = 0),
          PowerSeries.coeff (p.1 / 2) f * PowerSeries.coeff (p.2 / 2) g := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : p.1 % 2 = 0 <;> by_cases h2 : p.2 % 2 = 0 <;> simp [h1, h2]
    rw [hsplit]
    refine Finset.sum_bij (fun p _ => (2 * p.1, 2 * p.2))
      (fun p hp => by rw [mem_anti] at hp; rw [Finset.mem_filter, mem_anti]; omega)
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; ext <;> omega)
      (fun p hp => by
        rw [Finset.mem_filter, mem_anti] at hp; exact ⟨(p.1 / 2, p.2 / 2), mem_anti.mpr (by omega), by ext <;> dsimp <;> omega⟩)
      (fun _ _ => by simp)
  · rw [if_neg hs]; symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_anti] at hp
    by_cases h1 : p.1 % 2 = 0
    · simp [h1, show p.2 % 2 ≠ 0 by omega]
    · simp [h1]
private lemma substX2_sum {ι : Type*} (S : Finset ι) (f : ι → PowerSeries ℤ) : substX2 (∑ i ∈ S, f i) = ∑ i ∈ S, substX2 (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [substX2_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, substX2_add, ih, Finset.sum_insert ha]
private noncomputable def evenQ : ℕ → ℕ → PowerSeries ℤ
  | 0, curE => if curE = 0 then 1 else 0
  | M + 1, curE =>
    ∑ k ∈ Finset.range (curE + 1), PowerSeries.X ^ (k * (2 * M + 1)) * evenQ M (curE - k)
private lemma evenGF_eq_substX2_evenQ (m : ℕ) : ∀ curE, evenGF m curE = substX2 (evenQ ((m + 2) / 4) curE) := by
  induction m with
  | zero => intro curE; simp only [Nat.zero_add, show 2 / 4 = 0 by decide, evenGF, evenQ]; split_ifs <;> simp [substX2_one, substX2_zero]
  | succ m ih =>
    intro curE
    by_cases h4 : (m + 1) % 4 = 2
    · have hdiv : (m + 1 + 2) / 4 = (m + 2) / 4 + 1 := by omega
      have hm1 : m + 1 = 2 * (2 * ((m + 2) / 4) + 1) := by omega
      simp only [evenGF, h4, ↓reduceIte, hdiv, evenQ, substX2_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [substX2_mul, substX2_X_pow, ← ih (curE - k), hm1]; congr 2; ring
    · simp only [evenGF, h4, ↓reduceIte, show (m + 1 + 2) / 4 = (m + 2) / 4 by omega]; exact ih curE
private noncomputable def oddQ (e : ℕ) : PowerSeries ℤ := ∏ i ∈ Finset.range e, (1 + PowerSeries.X ^ (2 * i + 1))
private lemma oddPoly_eq_prod (e m : ℕ) (hm : 2 * e ≤ m + 1) : oddPoly e m = ∏ i ∈ Finset.range e, (1 + 2 * PowerSeries.X ^ (2 * i + 1) + PowerSeries.X ^ (2 * (2 * i + 1))) := by
  have hgen : ∀ k, oddPoly e k = ∏ i ∈ (Finset.range e).filter (fun i => 2 * i + 1 ≤ k), (1 + 2 * PowerSeries.X ^ (2 * i + 1) + PowerSeries.X ^ (2 * (2 * i + 1))) := by
    intro k; induction k with
    | zero => simp [oddPoly]
    | succ k ihk =>
      unfold oddPoly; by_cases hc : (k + 1) % 2 = 1 ∧ k + 1 < 2 * e
      · rw [if_pos hc, ihk]
        have hflt : (Finset.range e).filter (fun i => 2 * i + 1 ≤ k + 1) = insert (k / 2) ((Finset.range e).filter (fun i => 2 * i + 1 ≤ k)) := by ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
        rw [hflt, Finset.prod_insert (by simp; omega), mul_comm, show 2 * (k / 2) + 1 = k + 1 by omega]
      · rw [if_neg hc, ihk]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hgen m]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
private lemma prod_odd_mod4 (e : ℕ) : ∃ R S : PowerSeries ℤ, (∀ k, PowerSeries.coeff (2 * k) R = 0) ∧ (∏ i ∈ Finset.range e, (1 + 2 * PowerSeries.X ^ (2 * i + 1) + PowerSeries.X ^ (2 * (2 * i + 1)))) = substX2 (oddQ e) + 2 * R + 4 * S := by
  induction e with
  | zero => exact ⟨0, 0, by simp, by simp [oddQ, substX2_one]⟩
  | succ e ih =>
    rcases ih with ⟨R, S, hR, heq⟩; let A : PowerSeries ℤ := 1 + PowerSeries.X ^ (2 * (2 * e + 1)); let B : PowerSeries ℤ := PowerSeries.X ^ (2 * e + 1)
    refine ⟨A * R + B * substX2 (oddQ e), B * R + (A + 2 * B) * S, ?_, ?_⟩
    · intro k; rw [map_add]
      have hAR : PowerSeries.coeff (2 * k) (A * R) = 0 := by
        simp only [A, add_mul, one_mul, map_add, coeff_X_pow_mul, hR]; split_ifs with hle
        · rw [show 2 * k - 2 * (2 * e + 1) = 2 * (k - (2 * e + 1)) by omega, hR, zero_add]
        · simp
      have hBQ : PowerSeries.coeff (2 * k) (B * substX2 (oddQ e)) = 0 := by
        simp only [B, coeff_X_pow_mul]; split_ifs with hle
        · rw [show 2 * k - (2 * e + 1) = 2 * (k - e - 1) + 1 by omega, coeff_substX2_odd]
        · rfl
      rw [hAR, hBQ, add_zero]
    · rw [Finset.prod_range_succ, heq]
      have hQ : substX2 (oddQ (e + 1)) = A * substX2 (oddQ e) := by rw [oddQ, Finset.prod_range_succ, mul_comm, substX2_mul, substX2_add, substX2_one, substX2_X_pow]; rfl
      rw [hQ, show 1 + 2 * PowerSeries.X ^ (2 * e + 1) + PowerSeries.X ^ (2 * (2 * e + 1)) = A + 2 * B by
        simp only [A, B]; ring]
      ring
private lemma coeff_even_mul_oddPoly_mod4 (n e : ℕ) (he : e ≤ n) : PowerSeries.coeff (2 * n) (cntGF e (2 * n) e) % 4 = PowerSeries.coeff n (evenQ ((2 * n + 2) / 4) e * oddQ e) % 4 := by
  rw [cntGF_eq_evenGF_mul_oddPoly, evenGF_eq_substX2_evenQ, oddPoly_eq_prod e (2 * n) (by omega)]; rcases prod_odd_mod4 e with ⟨R, S, hR, hdecomp⟩; rw [hdecomp]
  have hmul : substX2 (evenQ ((2 * n + 2) / 4) e) * (substX2 (oddQ e) + 2 * R + 4 * S) = substX2 (evenQ ((2 * n + 2) / 4) e * oddQ e) + PowerSeries.C 2 * (substX2 (evenQ ((2 * n + 2) / 4) e) * R) + PowerSeries.C 4 * (substX2 (evenQ ((2 * n + 2) / 4) e) * S) := by
    have h2 : PowerSeries.C (2 : ℤ) = 2 := rfl; have h4 : PowerSeries.C (4 : ℤ) = 4 := rfl; rw [h2, h4, substX2_mul]; ring
  rw [hmul, map_add, map_add, coeff_substX2_even, coeff_int_mul, coeff_int_mul]
  have hR0 : PowerSeries.coeff (2 * n) (substX2 (evenQ ((2 * n + 2) / 4) e) * R) = 0 := by
    rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_anti] at hp
    by_cases hp1 : p.1 % 2 = 0
    · rw [show p.2 = 2 * (p.2 / 2) by omega, hR, mul_zero]
    · rw [show p.1 = 2 * (p.1 / 2) + 1 by omega, coeff_substX2_odd, zero_mul]
  rw [hR0, mul_zero, add_zero]; omega
private noncomputable def geom (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun m => if k ∣ m then 1 else 0
private lemma one_sub_X_pow_mul_geom (k : ℕ) (hk : 1 ≤ k) : (1 - PowerSeries.X ^ k) * geom k = 1 := by
  ext m; rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, PowerSeries.coeff_one]; simp only [geom, PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0; simp [show ¬ k ≤ 0 by omega]
  · rw [if_neg hm0]
    by_cases hkm : k ≤ m
    · rw [if_pos hkm]
      have hdvd : k ∣ m ↔ k ∣ (m - k) := ⟨fun h => Nat.dvd_sub h (dvd_refl k), fun h => by rw [show m = (m - k) + k by omega]; exact dvd_add h (dvd_refl k)⟩
      by_cases h : k ∣ m <;> simp [h, hdvd.mp, mt hdvd.mpr]
    · rw [if_neg hkm]
      have hndvd : ¬ k ∣ m := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h; omega
      simp [hndvd]
private lemma evenQ_zero_right (M : ℕ) : evenQ M 0 = 1 := by
  induction M with | zero => simp [evenQ] | succ M ih => simp [evenQ, ih]
private lemma evenQ_left_peel (M : ℕ) : ∀ e, evenQ (M + 1) (e + 1) - PowerSeries.X * evenQ (M + 1) e = PowerSeries.X ^ (2 * (e + 1)) * evenQ M (e + 1) := by
  induction M with
  | zero =>
    intro e
    have h1 : ∀ k, evenQ 1 k = PowerSeries.X ^ k := fun k => by
      simp only [evenQ]; rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hne; simp [show k - j ≠ 0 by rw [Finset.mem_range] at hj; omega]
      · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
    rw [h1 (e + 1), h1 e]; simp only [evenQ, Nat.succ_ne_zero, ↓reduceIte, mul_zero]; ring
  | succ M ih =>
    intro e
    conv_lhs => rw [evenQ, evenQ]
    rw [Finset.sum_range_succ, Nat.sub_self, evenQ_zero_right, mul_one, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hstep : ∀ k ∈ Finset.range (e + 1), PowerSeries.X ^ (k * (2 * (M + 1) + 1)) * evenQ (M + 1) (e + 1 - k) -
          PowerSeries.X * (PowerSeries.X ^ (k * (2 * (M + 1) + 1)) * evenQ (M + 1) (e - k)) =
        PowerSeries.X ^ (2 * (e + 1)) * (PowerSeries.X ^ (k * (2 * M + 1)) * evenQ M (e + 1 - k)) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hsub : e + 1 - k = (e - k) + 1 := by omega
      calc PowerSeries.X ^ (k * (2 * (M + 1) + 1)) * evenQ (M + 1) (e + 1 - k) -
            PowerSeries.X * (PowerSeries.X ^ (k * (2 * (M + 1) + 1)) * evenQ (M + 1) (e - k))
          = PowerSeries.X ^ (k * (2 * (M + 1) + 1)) * (evenQ (M + 1) ((e - k) + 1) - PowerSeries.X * evenQ (M + 1) (e - k)) := by rw [hsub]; ring
        _ = PowerSeries.X ^ (k * (2 * (M + 1) + 1)) * (PowerSeries.X ^ (2 * ((e - k) + 1)) * evenQ M (e + 1 - k)) := by rw [ih (e - k), ← hsub]
        _ = PowerSeries.X ^ (2 * (e + 1)) * (PowerSeries.X ^ (k * (2 * M + 1)) * evenQ M (e + 1 - k)) := by rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]; congr 2; zify [show k ≤ e by omega]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hlast : PowerSeries.X ^ ((e + 1) * (2 * (M + 1) + 1)) = PowerSeries.X ^ (2 * (e + 1)) * (PowerSeries.X ^ ((e + 1) * (2 * M + 1)) * evenQ M (e + 1 - (e + 1))) := by rw [Nat.sub_self, evenQ_zero_right, mul_one, ← pow_add]; congr 1; ring
    rw [hlast, ← mul_add, ← Finset.sum_range_succ]; rfl
private lemma evenQ_succ_coeff (M e s : ℕ) (hs : s < 2 * M + 1) : PowerSeries.coeff s (evenQ (M + 1) e) = PowerSeries.coeff s (evenQ M e) := by
  simp only [evenQ, map_sum]; rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; rw [coeff_X_pow_mul]
    have : 1 * (2 * M + 1) ≤ k * (2 * M + 1) := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hk0); simp [show ¬ k * (2 * M + 1) ≤ s by omega]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
private lemma evenQ_coeff_eq_geom (M e : ℕ) : ∀ s ≤ 2 * M, PowerSeries.coeff s (evenQ M e) = PowerSeries.coeff s (PowerSeries.X ^ e * ∏ i ∈ Finset.Icc 1 e, geom (2 * i)) := by
  induction e with
  | zero => intro s _; simp [evenQ_zero_right]
  | succ e ihe =>
    intro s hs
    have hrel : ∀ t ≤ 2 * M, PowerSeries.coeff t ((1 - PowerSeries.X ^ (2 * (e + 1))) * evenQ M (e + 1)) = PowerSeries.coeff t (PowerSeries.X * evenQ M e) := by
      intro t ht; have hpeel := congrArg (PowerSeries.coeff t) (evenQ_left_peel M e); rw [map_sub, evenQ_succ_coeff M (e + 1) t (by omega)] at hpeel
      have hX : PowerSeries.coeff t (PowerSeries.X * evenQ (M + 1) e) = PowerSeries.coeff t (PowerSeries.X * evenQ M e) := by
        rw [show PowerSeries.X = PowerSeries.X ^ 1 from (pow_one _).symm, coeff_X_pow_mul, coeff_X_pow_mul]; split_ifs with h1
        · exact evenQ_succ_coeff M e (t - 1) (by omega)
        · rfl
      rw [hX] at hpeel; rw [sub_mul, one_mul, map_sub]; linarith
    have hmul := coeff_eq_of_mul_congr hrel s hs (h := geom (2 * (e + 1))); rw [mul_right_comm, one_sub_X_pow_mul_geom (2 * (e + 1)) (by omega), one_mul] at hmul; rw [hmul, mul_assoc, coeff_eq_of_mul_congr_right (fun t ht => coeff_eq_of_mul_congr ihe t ht) s hs]
    congr 1; rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ e + 1), pow_succ]; ring
private noncomputable def aTerm (e : ℕ) : PowerSeries ℤ := ∏ i ∈ Finset.Icc 1 e, (1 + PowerSeries.X ^ (2 * i - 1)) * geom (2 * i)
private lemma aTerm_succ (e : ℕ) : (1 - PowerSeries.X ^ (2 * (e + 1))) * aTerm (e + 1) = (1 + PowerSeries.X ^ (2 * e + 1)) * aTerm e := by
  unfold aTerm; rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ e + 1), show 2 * (e + 1) - 1 = 2 * e + 1 by omega]
  calc (1 - PowerSeries.X ^ (2 * (e + 1))) * ((∏ i ∈ Finset.Icc 1 e, (1 + PowerSeries.X ^ (2 * i - 1)) * geom (2 * i)) * ((1 + PowerSeries.X ^ (2 * e + 1)) * geom (2 * (e + 1))))
      = ((1 - PowerSeries.X ^ (2 * (e + 1))) * geom (2 * (e + 1))) * ((1 + PowerSeries.X ^ (2 * e + 1)) * ∏ i ∈ Finset.Icc 1 e, (1 + PowerSeries.X ^ (2 * i - 1)) * geom (2 * i)) := by ring
    _ = _ := by rw [one_sub_X_pow_mul_geom (2 * (e + 1)) (by omega), one_mul]
private noncomputable def qSum (N m : ℕ) : PowerSeries ℤ := ∑ e ∈ Finset.range (N + 1), PowerSeries.X ^ (e * (2 * m + 1)) * aTerm e
private lemma qSum_func_eq (N m : ℕ) : (1 - PowerSeries.X ^ (2 * m + 1)) * qSum N m - (1 + PowerSeries.X ^ (2 * m + 2)) * qSum N (m + 1) = -(PowerSeries.X ^ ((N + 1) * (2 * m + 1)) * (1 + PowerSeries.X ^ (2 * N + 1)) * aTerm N) := by
  have hdiff : qSum N m - qSum N (m + 1) = ∑ e ∈ Finset.range N, PowerSeries.X ^ ((e + 1) * (2 * m + 1)) * ((1 + PowerSeries.X ^ (2 * e + 1)) * aTerm e) := by
    unfold qSum; rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']; simp only [Nat.zero_mul, pow_zero, one_mul, sub_self, add_zero]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show (e + 1) * (2 * (m + 1) + 1) = (e + 1) * (2 * m + 1) + 2 * (e + 1) by ring, pow_add]
    calc PowerSeries.X ^ ((e + 1) * (2 * m + 1)) * aTerm (e + 1) -
          PowerSeries.X ^ ((e + 1) * (2 * m + 1)) * PowerSeries.X ^ (2 * (e + 1)) * aTerm (e + 1)
        = PowerSeries.X ^ ((e + 1) * (2 * m + 1)) * ((1 - PowerSeries.X ^ (2 * (e + 1))) * aTerm (e + 1)) := by ring
      _ = _ := by rw [aTerm_succ]
  have hrhs : ∑ e ∈ Finset.range N, PowerSeries.X ^ ((e + 1) * (2 * m + 1)) * ((1 + PowerSeries.X ^ (2 * e + 1)) * aTerm e) = PowerSeries.X ^ (2 * m + 1) * (qSum N m - PowerSeries.X ^ (N * (2 * m + 1)) * aTerm N) + PowerSeries.X ^ (2 * m + 2) * (qSum N (m + 1) - PowerSeries.X ^ (N * (2 * (m + 1) + 1)) * aTerm N) := by
    unfold qSum; rw [Finset.sum_range_succ, add_sub_cancel_right, Finset.sum_range_succ, add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    calc PowerSeries.X ^ ((e + 1) * (2 * m + 1)) * ((1 + PowerSeries.X ^ (2 * e + 1)) * aTerm e)
        = PowerSeries.X ^ ((2 * m + 1) + e * (2 * m + 1)) * aTerm e + PowerSeries.X ^ ((2 * m + 2) + e * (2 * (m + 1) + 1)) * aTerm e := by
            rw [show (e + 1) * (2 * m + 1) = (2 * m + 1) + e * (2 * m + 1) by ring, show (2 * m + 2) + e * (2 * (m + 1) + 1) = ((2 * m + 1) + e * (2 * m + 1)) + (2 * e + 1) by ring, pow_add]; ring
      _ = _ := by rw [pow_add, pow_add]; ring
  have hcomb := hdiff.trans hrhs
  calc (1 - PowerSeries.X ^ (2 * m + 1)) * qSum N m - (1 + PowerSeries.X ^ (2 * m + 2)) * qSum N (m + 1)
      = (qSum N m - qSum N (m + 1)) - (PowerSeries.X ^ (2 * m + 1) * qSum N m + PowerSeries.X ^ (2 * m + 2) * qSum N (m + 1)) := by ring
    _ = -(PowerSeries.X ^ (2 * m + 1) * (PowerSeries.X ^ (N * (2 * m + 1)) * aTerm N) + PowerSeries.X ^ (2 * m + 2) * (PowerSeries.X ^ (N * (2 * (m + 1) + 1)) * aTerm N)) := by rw [hcomb]; ring
    _ = _ := by rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, show (2 * m + 1) + N * (2 * m + 1) = (N + 1) * (2 * m + 1) by ring, show (2 * m + 2) + N * (2 * (m + 1) + 1) = (N + 1) * (2 * m + 1) + (2 * N + 1) by ring, pow_add]; ring
private lemma qSum_coeff_eq_prod (N : ℕ) : ∀ s ≤ N, PowerSeries.coeff s (qSum N 0) = PowerSeries.coeff s (∏ k ∈ Finset.Icc 1 (N + 1), (1 + PowerSeries.X ^ (2 * k)) * geom (2 * k - 1)) := by
  have hstep : ∀ m s, s ≤ N → PowerSeries.coeff s (qSum N m) = PowerSeries.coeff s ((1 + PowerSeries.X ^ (2 * m + 2)) * geom (2 * m + 1) * qSum N (m + 1)) := by
    intro m s hs
    have hcongr : ∀ t ≤ N, PowerSeries.coeff t ((1 - PowerSeries.X ^ (2 * m + 1)) * qSum N m) = PowerSeries.coeff t ((1 + PowerSeries.X ^ (2 * m + 2)) * qSum N (m + 1)) := by
      intro t ht; have h := congrArg (PowerSeries.coeff t) (qSum_func_eq N m); rw [map_sub, map_neg, mul_assoc, coeff_X_pow_mul] at h; have : N + 1 ≤ (N + 1) * (2 * m + 1) := Nat.le_mul_of_pos_right _ (by omega); rw [if_neg (by omega), neg_zero] at h; linarith
    have hm := coeff_eq_of_mul_congr hcongr s hs (h := geom (2 * m + 1)); rw [mul_right_comm, one_sub_X_pow_mul_geom (2 * m + 1) (by omega), one_mul] at hm; rw [hm]; congr 1; ring
  have hiter : ∀ j ≤ N + 1, ∀ s ≤ N, PowerSeries.coeff s (qSum N 0) = PowerSeries.coeff s ((∏ m ∈ Finset.range j, (1 + PowerSeries.X ^ (2 * m + 2)) * geom (2 * m + 1)) * qSum N j) := by
    intro j; induction j with
    | zero => intro _ s _; simp
    | succ j ih =>
      intro hj s hs; rw [ih (by omega) s hs, Finset.prod_range_succ, mul_assoc]; exact coeff_eq_of_mul_congr_right (hstep j) s hs
  intro s hs; rw [hiter (N + 1) le_rfl s hs]
  have htail : ∀ t ≤ N, PowerSeries.coeff t (qSum N (N + 1)) = PowerSeries.coeff t 1 := by
    intro t ht; unfold qSum; rw [map_sum, Finset.sum_eq_single 0]
    · simp [aTerm]
    · intro e _ he0; rw [coeff_X_pow_mul]
      have : 1 * (2 * (N + 1) + 1) ≤ e * (2 * (N + 1) + 1) := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero he0); simp [show ¬ e * (2 * (N + 1) + 1) ≤ t by omega]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  rw [coeff_eq_of_mul_congr_right htail s hs, mul_one]; congr 1; rw [← prod_Icc_shift (N + 1) (fun k => (1 + PowerSeries.X ^ (2 * k)) * geom (2 * k - 1))]
  refine Finset.prod_congr rfl fun m _ => by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
private noncomputable def qbin (q : PowerSeries ℤ) : ℕ → ℕ → PowerSeries ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => qbin q m (r + 1) + q ^ (m - r) * qbin q m r
private lemma qbin_eq_zero_of_lt (q : PowerSeries ℤ) : ∀ m r, m < r → qbin q m r = 0 := by
  intro m; induction m with
  | zero => intro r hr; cases r with | zero => omega | succ r => rfl
  | succ m ih => intro r hr; cases r with | zero => omega | succ r => simp [qbin, ih (r + 1) (by omega), ih r (by omega)]
private lemma qbin_self (q : PowerSeries ℤ) : ∀ m, qbin q m m = 1 := by intro m; induction m with | zero => rfl | succ m ih => simp [qbin, qbin_eq_zero_of_lt q m (m + 1) (by omega), ih]
private noncomputable def qPoch (q : PowerSeries ℤ) (m : ℕ) : PowerSeries ℤ := ∏ i ∈ Finset.Icc 1 m, (1 - q ^ i)
private lemma qPoch_succ (q : PowerSeries ℤ) (m : ℕ) : qPoch q (m + 1) = qPoch q m * (1 - q ^ (m + 1)) := Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1) _
private lemma qbin_prod (q : PowerSeries ℤ) : ∀ m r, r ≤ m → qbin q m r * qPoch q r * qPoch q (m - r) = qPoch q m := by
  intro m; induction m with
  | zero => intro r hr; rw [show r = 0 by omega]; simp [qbin, qPoch]
  | succ m ih =>
    intro r hr; cases r with
    | zero => simp [qbin, qPoch]
    | succ r =>
      by_cases hrm : r = m
      · subst hrm; simp [qbin_self, qPoch]
      · rw [qbin, show m + 1 - (r + 1) = m - r by omega]
        have hA : qbin q m (r + 1) * qPoch q (r + 1) * qPoch q (m - r) = qPoch q m * (1 - q ^ (m - r)) := by
          have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
          have hps : qPoch q (m - r) = qPoch q (m - (r + 1)) * (1 - q ^ (m - r)) := by
            conv_lhs => rw [hsub2, qPoch_succ]
            rw [← hsub2]
          calc qbin q m (r + 1) * qPoch q (r + 1) * qPoch q (m - r)
              = (qbin q m (r + 1) * qPoch q (r + 1) * qPoch q (m - (r + 1))) * (1 - q ^ (m - r)) := by rw [hps]; ring
            _ = qPoch q m * (1 - q ^ (m - r)) := by rw [ih (r + 1) (by omega)]
        have hB : q ^ (m - r) * qbin q m r * qPoch q (r + 1) * qPoch q (m - r) = q ^ (m - r) * (1 - q ^ (r + 1)) * qPoch q m := by
          rw [qPoch_succ q r]
          calc q ^ (m - r) * qbin q m r * (qPoch q r * (1 - q ^ (r + 1))) * qPoch q (m - r)
              = q ^ (m - r) * (1 - q ^ (r + 1)) * (qbin q m r * qPoch q r * qPoch q (m - r)) := by ring
            _ = _ := by rw [ih r (by omega)]
        calc (qbin q m (r + 1) + q ^ (m - r) * qbin q m r) * qPoch q (r + 1) * qPoch q (m - r)
            = qbin q m (r + 1) * qPoch q (r + 1) * qPoch q (m - r) + q ^ (m - r) * qbin q m r * qPoch q (r + 1) * qPoch q (m - r) := by ring
          _ = qPoch q m * (1 - q ^ (m - r) * q ^ (r + 1)) := by rw [hA, hB]; ring
          _ = qPoch q (m + 1) := by rw [← pow_add, show (m - r) + (r + 1) = m + 1 by omega]; exact (qPoch_succ q m).symm
private lemma homog_qbinom (q a b : PowerSeries ℤ) : ∀ M, ∏ j ∈ Finset.range M, (a + b * q ^ j) = ∑ r ∈ Finset.range (M + 1), a ^ (M - r) * b ^ r * q ^ (r * (r - 1) / 2) * qbin q M r := by
  intro M; induction M with
  | zero => simp [qbin]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ r ∈ Finset.range (M + 1), a ^ (M - r) * b ^ r * q ^ (r * (r - 1) / 2) * qbin q M r * a = ∑ r ∈ Finset.range (M + 2), a ^ (M + 1 - r) * b ^ r * q ^ (r * (r - 1) / 2) * qbin q M r := by
      conv_rhs => rw [Finset.sum_range_succ]
      rw [qbin_eq_zero_of_lt q M (M + 1) (by omega), mul_zero, add_zero]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr; rw [show M + 1 - r = (M - r) + 1 by omega, pow_succ]; ring
    have h2 : ∑ r ∈ Finset.range (M + 1), a ^ (M - r) * b ^ r * q ^ (r * (r - 1) / 2) * qbin q M r * (b * q ^ M) = ∑ r ∈ Finset.range (M + 2), if r = 0 then 0 else
          a ^ (M + 1 - r) * b ^ r * q ^ (r * (r - 1) / 2) * (q ^ (M - (r - 1)) * qbin q M (r - 1)) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hexp : r * (r - 1) / 2 + M = (r + 1) * r / 2 + (M - r) := by
        have h1 := two_mul_tri' r
        have h2 : 2 * ((r + 1) * r / 2) = (r + 1) * r := by rw [mul_comm (r + 1) r]; exact two_mul_tri r
        have h3 : (r + 1) * r = r * (r - 1) + 2 * r := by
          cases r with | zero => simp | succ r' => simp only [Nat.add_sub_cancel]; ring
        omega
      calc a ^ (M - r) * b ^ r * q ^ (r * (r - 1) / 2) * qbin q M r * (b * q ^ M)
          = a ^ (M - r) * (b ^ r * b) * (q ^ (r * (r - 1) / 2) * q ^ M) * qbin q M r := by ring
        _ = a ^ (M - r) * b ^ (r + 1) * (q ^ ((r + 1) * r / 2) * q ^ (M - r)) * qbin q M r := by rw [← pow_succ, ← pow_add, hexp, pow_add q]
        _ = a ^ (M + 1 - (r + 1)) * b ^ (r + 1) * q ^ ((r + 1) * r / 2) * (q ^ (M - r) * qbin q M r) := by rw [Nat.add_sub_add_right]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by cases r with | zero => simp [qbin] | succ r => simp [qbin]; ring
private lemma coeff_qPoch_stable (d a b s : ℕ) (hd : 1 ≤ d) (ha : s < d * (a + 1)) (hab : a ≤ b) : PowerSeries.coeff s (qPoch (PowerSeries.X ^ d) b) = PowerSeries.coeff s (qPoch (PowerSeries.X ^ d) a) := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · rw [qPoch_succ, mul_sub, mul_one, map_sub, ← pow_mul, coeff_mul_X_pow]
      have : d * (a + 1) ≤ d * (b + 1) := Nat.mul_le_mul_left d (by omega); rw [if_neg (by omega), sub_zero, ih (by omega)]
private lemma coeff_qbin_mul_qPoch (d N r s : ℕ) (hd : 1 ≤ d) (hr : r ≤ 2 * N)
    (hs1 : s < d * (r + 1)) (hs2 : s < d * (2 * N - r + 1)) :
    PowerSeries.coeff s (qPoch (PowerSeries.X ^ d) N * qbin (PowerSeries.X ^ d) (2 * N) r) = PowerSeries.coeff s 1 := by
  let M : ℕ := s / d
  have hM_lt : s < d * (M + 1) := by
    have := Nat.lt_div_mul_add (a := s) (b := d) (by omega : 0 < d)
    have hcomm : s / d * d + d = d * (M + 1) := by dsimp only [M]; ring
    omega
  have hMr : M ≤ r := by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hs1); omega
  have hM2r : M ≤ 2 * N - r := by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hs2); omega
  have hMN : M ≤ N := by omega
  have hstep : ∀ t ≤ s, PowerSeries.coeff t ((qPoch (PowerSeries.X ^ d) M * qbin (PowerSeries.X ^ d) (2 * N) r) * qPoch (PowerSeries.X ^ d) M) = PowerSeries.coeff t (1 * qPoch (PowerSeries.X ^ d) M) := by
    intro t ht; have h1 : ∀ u ≤ t, PowerSeries.coeff u (qPoch (PowerSeries.X ^ d) M) = PowerSeries.coeff u (qPoch (PowerSeries.X ^ d) r) := fun u hu => (coeff_qPoch_stable d M r u hd (by omega) hMr).symm
    have h2 : ∀ u ≤ t, PowerSeries.coeff u (qPoch (PowerSeries.X ^ d) M) = PowerSeries.coeff u (qPoch (PowerSeries.X ^ d) (2 * N - r)) := fun u hu => (coeff_qPoch_stable d M (2 * N - r) u hd (by omega) hM2r).symm
    have h3 := (coeff_eq_of_mul_congr (fun u hu => coeff_eq_of_mul_congr h1 u hu) t le_rfl (h := qPoch (PowerSeries.X ^ d) M)).trans
      (coeff_eq_of_mul_congr_right h2 t le_rfl (f := qPoch (PowerSeries.X ^ d) r * qbin (PowerSeries.X ^ d) (2 * N) r))
    rw [h3, mul_comm (qPoch (PowerSeries.X ^ d) r), qbin_prod (PowerSeries.X ^ d) (2 * N) r hr, one_mul]; exact coeff_qPoch_stable d M (2 * N) t hd (by omega) (by omega)
  let invM : PowerSeries ℤ := ∏ i ∈ Finset.Icc 1 M, geom (d * i)
  have hinv : qPoch (PowerSeries.X ^ d) M * invM = 1 := by
    unfold qPoch; dsimp only [invM]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i hi => by
      rw [Finset.mem_Icc] at hi; rw [← pow_mul]; exact one_sub_X_pow_mul_geom (d * i) (Nat.mul_pos hd hi.1)
  have hmul := coeff_eq_of_mul_congr hstep s le_rfl (h := invM); rw [mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at hmul; exact (coeff_eq_of_mul_congr (fun u hu => coeff_qPoch_stable d M N u hd (by omega) hMN) s le_rfl).trans hmul
private noncomputable def phiNegQ2 : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk fun s =>
    if s = 0 then 1
    else if ∃ k : ℕ, 1 ≤ k ∧ 2 * k ^ 2 = s then if Even (Nat.sqrt (s / 2)) then 2 else -2
    else 0
private noncomputable def psiQ : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk fun s => if ∃ k : ℕ, k * (k + 1) / 2 = s then 1 else 0
private lemma coeff_phiNegQ2_eq_sum (N s : ℕ) (hs : s < 2 * N) : PowerSeries.coeff s phiNegQ2 = ∑ r ∈ Finset.range (2 * N + 1), if 2 * (Int.natAbs ((r : ℤ) - N)) ^ 2 = s then (-1 : ℤ) ^ (Int.natAbs ((r : ℤ) - N)) else 0 := by
  simp only [phiNegQ2, PowerSeries.coeff_mk]
  by_cases hs0 : s = 0
  · subst hs0; rw [if_pos rfl, Finset.sum_eq_single N]
    · simp
    · intro r _ hne; have : 0 < Int.natAbs ((r : ℤ) - N) := Int.natAbs_pos.mpr (by omega)
      simp [show 2 * (Int.natAbs ((r : ℤ) - N)) ^ 2 ≠ 0 by positivity]
    · intro hN; exact absurd (Finset.mem_range.mpr (by omega)) hN
  · rw [if_neg hs0]
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ 2 * k ^ 2 = s
    · rw [if_pos hex]; rcases hex with ⟨k, hk1, hks⟩
      have hklt : k < N := by nlinarith
      have hsqrt : Nat.sqrt (s / 2) = k := by
        have : s / 2 = k * k := by have : k ^ 2 = k * k := sq k; omega
        rw [this, Nat.sqrt_eq]
      rw [hsqrt]
      have hpair : (Finset.range (2 * N + 1)).filter (fun r : ℕ => 2 * (Int.natAbs ((r : ℤ) - N)) ^ 2 = s) = ({N - k, N + k} : Finset ℕ) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, heq⟩ => ?_, ?_⟩
        · have hsq : (Int.natAbs ((r : ℤ) - N)) ^ 2 = k ^ 2 := by omega
          have habs : Int.natAbs ((r : ℤ) - N) = k := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
          omega
        · rintro (rfl | rfl) <;> refine ⟨by omega, ?_⟩
          · rw [show Int.natAbs (((N - k : ℕ) : ℤ) - N) = k by omega]; exact hks
          · rw [show Int.natAbs (((N + k : ℕ) : ℤ) - N) = k by omega]; exact hks
      have hsum : ∑ r ∈ Finset.range (2 * N + 1), (if 2 * (Int.natAbs ((r : ℤ) - N)) ^ 2 = s then (-1 : ℤ) ^ (Int.natAbs ((r : ℤ) - N)) else 0) = (-1 : ℤ) ^ k + (-1 : ℤ) ^ k := by
        rw [← Finset.sum_filter, hpair, Finset.sum_pair (by omega : N - k ≠ N + k), show Int.natAbs (((N - k : ℕ) : ℤ) - N) = k by omega, show Int.natAbs (((N + k : ℕ) : ℤ) - N) = k by omega]
      rw [hsum]
      by_cases hev : Even k
      · rw [if_pos hev, hev.neg_one_pow]; norm_num
      · rw [if_neg hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
    · rw [if_neg hex]; symm; refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with heq
      · exfalso; apply hex; refine ⟨Int.natAbs ((r : ℤ) - N), ?_, heq⟩
        by_contra h0; rw [show Int.natAbs ((r : ℤ) - N) = 0 by omega] at heq; omega
      · rfl
private lemma phiNegQ2_prod_coeff (M s : ℕ) (hs : s < 2 * M) : PowerSeries.coeff s
      (∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j)) * (1 - PowerSeries.X ^ (4 * j - 2)) ^ 2) =
    PowerSeries.coeff s phiNegQ2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · omega
  · have hhom := homog_qbinom (PowerSeries.X ^ 4) (PowerSeries.X ^ (4 * M - 2)) (-1) (2 * M)
    have hLHS : ∏ j ∈ Finset.range (2 * M), (PowerSeries.X ^ (4 * M - 2) + (-1 : PowerSeries ℤ) * (PowerSeries.X ^ 4) ^ j) = (-1 : PowerSeries ℤ) ^ M * PowerSeries.X ^ (6 * M ^ 2 - 4 * M) * ∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j - 2)) ^ 2 := by
      rw [show 2 * M = M + M from by ring, Finset.prod_range_add]
      have hP1 : ∏ j ∈ Finset.range M, (PowerSeries.X ^ (4 * M - 2) + (-1 : PowerSeries ℤ) * (PowerSeries.X ^ 4) ^ j) = (-1 : PowerSeries ℤ) ^ M * PowerSeries.X ^ (2 * M * (M - 1)) * ∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j - 2)) := by
        have hstep : ∀ j ∈ Finset.range M, PowerSeries.X ^ (4 * M - 2) + (-1 : PowerSeries ℤ) * (PowerSeries.X ^ 4) ^ j = (-1 : PowerSeries ℤ) * PowerSeries.X ^ (4 * j) * (1 - PowerSeries.X ^ (4 * (M - j) - 2)) := fun j hj => by
          rw [Finset.mem_range] at hj; rw [← pow_mul, show 4 * M - 2 = 4 * j + (4 * (M - j) - 2) by omega, pow_add]; ring
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum, prod_Icc_rev M (fun k => (1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * k - 2))]; congr 3; rw [← Finset.mul_sum, Finset.sum_range_id]
        calc 4 * (M * (M - 1) / 2) = 2 * (2 * (M * (M - 1) / 2)) := by ring
          _ = 2 * (M * (M - 1)) := by rw [two_mul_tri' M]
          _ = 2 * M * (M - 1) := by ring
      have hP2 : ∏ j ∈ Finset.range M, (PowerSeries.X ^ (4 * M - 2) + (-1 : PowerSeries ℤ) * (PowerSeries.X ^ 4) ^ (M + j)) = PowerSeries.X ^ (M * (4 * M - 2)) * ∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j - 2)) := by
        have hstep : ∀ j ∈ Finset.range M, PowerSeries.X ^ (4 * M - 2) + (-1 : PowerSeries ℤ) * (PowerSeries.X ^ 4) ^ (M + j) = PowerSeries.X ^ (4 * M - 2) * (1 - PowerSeries.X ^ (4 * (j + 1) - 2)) := fun j _ => by
          rw [← pow_mul, show 4 * (M + j) = (4 * M - 2) + (4 * (j + 1) - 2) by omega, pow_add]; ring
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm (4 * M - 2), prod_Icc_shift M (fun k => (1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * k - 2))]
      rw [hP1, hP2]
      have hexp : 2 * M * (M - 1) + M * (4 * M - 2) = 6 * M ^ 2 - 4 * M := by zify [hM, show 2 ≤ 4 * M by omega, show 4 * M ≤ 6 * M ^ 2 by nlinarith]; ring
      have hsq : (∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j - 2))) * (∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j - 2))) = ∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j - 2)) ^ 2 := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
      calc _ = (-1 : PowerSeries ℤ) ^ M * (PowerSeries.X ^ (2 * M * (M - 1)) * PowerSeries.X ^ (M * (4 * M - 2))) * ((∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j - 2))) * ∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j - 2))) := by ring
        _ = _ := by rw [← pow_add, hexp, hsq]
    have hRHS : ∑ r ∈ Finset.range (2 * M + 1), (PowerSeries.X ^ (4 * M - 2)) ^ (2 * M - r) * (-1 : PowerSeries ℤ) ^ r * (PowerSeries.X ^ 4) ^ (r * (r - 1) / 2) * qbin (PowerSeries.X ^ 4) (2 * M) r = (-1 : PowerSeries ℤ) ^ M * PowerSeries.X ^ (6 * M ^ 2 - 4 * M) *
          ∑ r ∈ Finset.range (2 * M + 1), (-1 : PowerSeries ℤ) ^ (Int.natAbs ((r : ℤ) - M)) * PowerSeries.X ^ (2 * (Int.natAbs ((r : ℤ) - M)) ^ 2) * qbin (PowerSeries.X ^ 4) (2 * M) r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr; rw [← pow_mul, ← pow_mul]
      have hsign : (-1 : PowerSeries ℤ) ^ r = (-1 : PowerSeries ℤ) ^ M * (-1 : PowerSeries ℤ) ^ (Int.natAbs ((r : ℤ) - M)) := by
        rcases le_total M r with hMr | hrM
        · rw [show Int.natAbs ((r : ℤ) - M) = r - M by omega, ← pow_add, Nat.add_sub_of_le hMr]
        · rw [show Int.natAbs ((r : ℤ) - M) = M - r by omega, ← pow_add, show M + (M - r) = r + 2 * (M - r) by omega, pow_add, pow_mul]; norm_num
      have hexp : (4 * M - 2) * (2 * M - r) + 4 * (r * (r - 1) / 2) = (6 * M ^ 2 - 4 * M) + 2 * (Int.natAbs ((r : ℤ) - M)) ^ 2 := by
        set t := r * (r - 1) / 2; set a := Int.natAbs ((r : ℤ) - M)
        have htri := two_mul_tri' r
        have hrr : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) ^ 2 - r := by cases r with | zero => simp | succ r' => push_cast; ring
        have habs_sq : (a : ℤ) ^ 2 = ((r : ℤ) - M) ^ 2 := Int.natAbs_sq _
        have htriZ : 2 * (t : ℤ) = (r : ℤ) ^ 2 - r := by rw [← hrr]; exact_mod_cast htri
        zify [show 2 ≤ 4 * M by omega, show r ≤ 2 * M by omega, show 4 * M ≤ 6 * M ^ 2 by nlinarith]
        linear_combination 2 * htriZ - 2 * habs_sq
      rw [hsign]
      calc _ = (-1 : PowerSeries ℤ) ^ M * PowerSeries.X ^ ((4 * M - 2) * (2 * M - r) + 4 * (r * (r - 1) / 2)) * ((-1 : PowerSeries ℤ) ^ Int.natAbs ((r : ℤ) - M) * qbin (PowerSeries.X ^ 4) (2 * M) r) := by rw [pow_add]; ring
        _ = _ := by rw [hexp, pow_add]; ring
    rw [hLHS, hRHS] at hhom; have hcancel := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero M (by norm_num)) (pow_ne_zero _ PowerSeries.X_ne_zero)) hhom; have hmul := congrArg (fun f => qPoch (PowerSeries.X ^ 4) M * f) hcancel
    have hLprod : qPoch (PowerSeries.X ^ 4) M * ∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j - 2)) ^ 2 = ∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j)) * (1 - PowerSeries.X ^ (4 * j - 2)) ^ 2 := by unfold qPoch; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by rw [← pow_mul]
    rw [hLprod, Finset.mul_sum] at hmul; rw [congrArg (PowerSeries.coeff s) hmul, map_sum, coeff_phiNegQ2_eq_sum M s hs]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr; set k := Int.natAbs ((r : ℤ) - M)
    have hrearr : qPoch (PowerSeries.X ^ 4) M * ((-1 : PowerSeries ℤ) ^ k * PowerSeries.X ^ (2 * k ^ 2) * qbin (PowerSeries.X ^ 4) (2 * M) r) = PowerSeries.C ((-1 : ℤ) ^ k) * (PowerSeries.X ^ (2 * k ^ 2) * (qPoch (PowerSeries.X ^ 4) M * qbin (PowerSeries.X ^ 4) (2 * M) r)) := by
      rw [show ((-1 : PowerSeries ℤ) ^ k) = PowerSeries.C ((-1 : ℤ) ^ k) by simp]; ring
    rw [hrearr, coeff_int_mul, coeff_X_pow_mul]
    by_cases hle : 2 * k ^ 2 ≤ s
    · rw [if_pos hle]
      have hklt : k < M := by nlinarith
      have hMkr : M - k ≤ r := by dsimp only [k]; omega
      have hMk2r : M - k ≤ 2 * M - r := by dsimp only [k]; omega
      have hquad : 2 * M < 4 * (M - k + 1) + 2 * k ^ 2 := by zify [le_of_lt hklt]; nlinarith
      have hs1 : s - 2 * k ^ 2 < 4 * (r + 1) := by omega
      have hs2 : s - 2 * k ^ 2 < 4 * (2 * M - r + 1) := by omega
      rw [coeff_qbin_mul_qPoch 4 M r (s - 2 * k ^ 2) (by omega) (by omega) hs1 hs2, PowerSeries.coeff_one]
      by_cases heq : 2 * k ^ 2 = s <;> simp [heq, show (s - 2 * k ^ 2 = 0) ↔ 2 * k ^ 2 = s by omega]
    · rw [if_neg hle, mul_zero, if_neg (by omega)]
private lemma psiQ_prod_coeff (N s : ℕ) (hs : s < N) : PowerSeries.coeff s (∏ k ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ k) * (1 + PowerSeries.X ^ k) ^ 2) = PowerSeries.coeff s psiQ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · omega
  · have h2N : 2 * (N * (3 * N - 1) / 2) = N * (3 * N - 1) := by
      have hdvd : 2 ∣ N * (3 * N - 1) := by
        rcases Nat.even_or_odd N with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (3 * (t + t) - 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 1), by rw [show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring⟩
      exact Nat.mul_div_cancel' hdvd
    have hhom := homog_qbinom PowerSeries.X (PowerSeries.X ^ N) 1 (2 * N)
    have hLHS : ∏ j ∈ Finset.range (2 * N), (PowerSeries.X ^ N + (1 : PowerSeries ℤ) * PowerSeries.X ^ j) = 2 * PowerSeries.X ^ (N * (3 * N - 1) / 2) * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2 := by
      rw [show 2 * N = N + N from by ring, Finset.prod_range_add]
      have hP1 : ∏ j ∈ Finset.range N, (PowerSeries.X ^ N + (1 : PowerSeries ℤ) * PowerSeries.X ^ j) = PowerSeries.X ^ (N * (N - 1) / 2) * ∏ k ∈ Finset.Icc 1 N, (1 + PowerSeries.X ^ k) := by
        have hstep : ∀ j ∈ Finset.range N, PowerSeries.X ^ N + (1 : PowerSeries ℤ) * PowerSeries.X ^ j = PowerSeries.X ^ j * (1 + PowerSeries.X ^ (N - j)) := fun j hj => by
          rw [Finset.mem_range] at hj
          calc PowerSeries.X ^ N + (1 : PowerSeries ℤ) * PowerSeries.X ^ j
              = PowerSeries.X ^ (j + (N - j)) + PowerSeries.X ^ j := by rw [show j + (N - j) = N by omega, one_mul]
            _ = PowerSeries.X ^ j * (1 + PowerSeries.X ^ (N - j)) := by rw [pow_add]; ring
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, prod_Icc_rev N (fun k => (1 : PowerSeries ℤ) + PowerSeries.X ^ k)]
      have hP2 : ∏ j ∈ Finset.range N, (PowerSeries.X ^ N + (1 : PowerSeries ℤ) * PowerSeries.X ^ (N + j)) = 2 * PowerSeries.X ^ (N ^ 2) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) := by
        have hstep : ∀ j ∈ Finset.range N, PowerSeries.X ^ N + (1 : PowerSeries ℤ) * PowerSeries.X ^ (N + j) = PowerSeries.X ^ N * (1 + PowerSeries.X ^ j) := fun j _ => by rw [pow_add]; ring
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, show N * N = N ^ 2 from (sq N).symm]
        cases N with | zero => omega | succ N' =>
          rw [Finset.prod_range_succ', pow_zero, Nat.add_sub_cancel, show (1 : PowerSeries ℤ) + 1 = 2 by ring, prod_Icc_shift N' (fun k => (1 : PowerSeries ℤ) + PowerSeries.X ^ k)]; ring
      have hpeelN : ∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) + PowerSeries.X ^ k) = (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k)) * (1 + PowerSeries.X ^ N) := by
        cases N with | zero => omega | succ N' => exact Finset.prod_Icc_succ_top (by omega) _
      have hexp : N * (N - 1) / 2 + N ^ 2 = N * (3 * N - 1) / 2 := by
        have h1 := two_mul_tri' N
        have h3 : N * (N - 1) + 2 * N ^ 2 = N * (3 * N - 1) := by zify [hN, show 1 ≤ 3 * N by omega]; ring
        omega
      have hsq : (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k)) * (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k)) = ∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k) ^ 2 := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
      rw [hP1, hP2, hpeelN]
      calc _ = 2 * (PowerSeries.X ^ (N * (N - 1) / 2) * PowerSeries.X ^ N ^ 2) * (1 + PowerSeries.X ^ N) * ((∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k)) * ∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k)) := by ring
        _ = _ := by rw [← pow_add, hexp, hsq]
    have hRHS : ∑ r ∈ Finset.range (2 * N + 1), (PowerSeries.X ^ N) ^ (2 * N - r) * (1 : PowerSeries ℤ) ^ r * PowerSeries.X ^ (r * (r - 1) / 2) * qbin PowerSeries.X (2 * N) r = PowerSeries.X ^ (N * (3 * N - 1) / 2) * ∑ r ∈ Finset.range (2 * N + 1),
            PowerSeries.X ^ (if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2) * qbin PowerSeries.X (2 * N) r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr; rw [one_pow, mul_one, ← pow_mul, ← pow_add, ← mul_assoc, ← pow_add]; congr 2
      set tr := r * (r - 1) / 2; set tN := N * (3 * N - 1) / 2
      have h2rZ : 2 * (tr : ℤ) = (r : ℤ) ^ 2 - r := by
        have hrr : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) ^ 2 - r := by cases r with | zero => simp | succ r' => push_cast; ring
        rw [← hrr]; exact_mod_cast two_mul_tri' r
      have h2NZ : 2 * (tN : ℤ) = (N : ℤ) * (3 * N - 1) := by
        have h1 : ((N * (3 * N - 1) : ℕ) : ℤ) = (N : ℤ) * (3 * N - 1) := by zify [show 1 ≤ 3 * N by omega]
        rw [← h1]; exact_mod_cast h2N
      split_ifs with hrN
      · set tk := (N - r) * (N - r + 1) / 2
        have h2tZ : 2 * (tk : ℤ) = ((N : ℤ) - r) * ((N : ℤ) - r + 1) := by
          have h1 : (((N - r) * (N - r + 1) : ℕ) : ℤ) = ((N : ℤ) - r) * ((N : ℤ) - r + 1) := by zify [hrN]
          rw [← h1]; exact_mod_cast two_mul_tri (N - r)
        zify [show r ≤ 2 * N by omega]
        have h2 : 2 * ((N : ℤ) * (2 * (N : ℤ) - (r : ℤ)) + (tr : ℤ)) = 2 * ((tN : ℤ) + (tk : ℤ)) := by linear_combination h2rZ - h2NZ - h2tZ
        linarith
      · set tk := (r - N - 1) * (r - N) / 2
        have h2tZ : 2 * (tk : ℤ) = ((r : ℤ) - N - 1) * ((r : ℤ) - N) := by
          have h1 : (((r - N - 1) * (r - N) : ℕ) : ℤ) = ((r : ℤ) - N - 1) * ((r : ℤ) - N) := by
            have hN1 : N + 1 ≤ r := by omega
            zify [show N ≤ r by omega, show 1 ≤ r - N by omega]
          rw [← h1]; exact_mod_cast (show 2 * ((r - N - 1) * (r - N) / 2) = (r - N - 1) * (r - N) by
            rw [mul_comm (r - N - 1)]; exact two_mul_tri' (r - N))
        zify [show r ≤ 2 * N by omega]
        have h2 : 2 * ((N : ℤ) * (2 * (N : ℤ) - (r : ℤ)) + (tr : ℤ)) = 2 * ((tN : ℤ) + (tk : ℤ)) := by linear_combination h2rZ - h2NZ - h2tZ
        linarith
    rw [hLHS, hRHS] at hhom
    have hcancel : 2 * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2 = ∑ r ∈ Finset.range (2 * N + 1), PowerSeries.X ^ (if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2) * qbin PowerSeries.X (2 * N) r := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) (by
        calc PowerSeries.X ^ (N * (3 * N - 1) / 2) * _ = 2 * PowerSeries.X ^ (N * (3 * N - 1) / 2) * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2 := by ring
          _ = _ := hhom)
    have hmul := congrArg (fun f => PowerSeries.coeff s (qPoch PowerSeries.X N * f)) hcancel
    have hL : PowerSeries.coeff s (qPoch PowerSeries.X N * (2 * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2)) = 2 * PowerSeries.coeff s (∏ k ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ k) * (1 + PowerSeries.X ^ k) ^ 2) := by
      have hpeel : ∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) + PowerSeries.X ^ k) ^ 2 = (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k) ^ 2) * (1 + PowerSeries.X ^ N) ^ 2 := by
        cases N with | zero => omega | succ N' => exact Finset.prod_Icc_succ_top (by omega) _
      rw [Finset.prod_mul_distrib, hpeel]
      have h1 : qPoch PowerSeries.X N * (2 * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2) = PowerSeries.C 2 * (qPoch PowerSeries.X N * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2) := by have : PowerSeries.C (2 : ℤ) = 2 := rfl; rw [this]; ring
      rw [h1, coeff_int_mul]; congr 1
      have h2 : (∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ k)) * ((∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k) ^ 2) * (1 + PowerSeries.X ^ N) ^ 2) = (qPoch PowerSeries.X N * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2) +
            (qPoch PowerSeries.X N * (1 + PowerSeries.X ^ N) * ∏ k ∈ Finset.Icc 1 (N - 1), (1 + PowerSeries.X ^ k) ^ 2) * PowerSeries.X ^ N := by
        unfold qPoch; ring
      rw [h2, map_add, coeff_mul_X_pow, if_neg (by omega), add_zero]
    have hR : PowerSeries.coeff s (qPoch PowerSeries.X N * ∑ r ∈ Finset.range (2 * N + 1), PowerSeries.X ^ (if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2) * qbin PowerSeries.X (2 * N) r) = 2 * PowerSeries.coeff s psiQ := by
      rw [Finset.mul_sum, map_sum]
      have hterm : ∀ r ∈ Finset.range (2 * N + 1), PowerSeries.coeff s (qPoch PowerSeries.X N * (PowerSeries.X ^ (if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2) * qbin PowerSeries.X (2 * N) r)) = if (if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2) = s then 1 else 0 := by
        intro r hr; rw [Finset.mem_range] at hr; set e := if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2; rw [show qPoch PowerSeries.X N * (PowerSeries.X ^ e * qbin PowerSeries.X (2 * N) r) = PowerSeries.X ^ e * (qPoch PowerSeries.X N * qbin PowerSeries.X (2 * N) r) by ring, coeff_X_pow_mul]
        by_cases hle : e ≤ s
        · rw [if_pos hle]
          have htri_le : ∀ m : ℕ, m ≤ m * (m + 1) / 2 := fun m => by
            have h1 := two_mul_tri m; have h2 : m ≤ m * m := Nat.le_mul_self m
            have : 2 * m ≤ m * (m + 1) := by linarith [show m * (m + 1) = m * m + m by ring]
            omega
          have h1 : s - e < 1 * (r + 1) := by
            dsimp only [e] at hle ⊢; split_ifs at hle ⊢ with hrN
            · have := htri_le (N - r); omega
            · omega
          have h2 : s - e < 1 * (2 * N - r + 1) := by
            dsimp only [e] at hle ⊢; split_ifs at hle ⊢ with hrN
            · omega
            · have := htri_le (r - N - 1); rw [show r - N - 1 + 1 = r - N by omega] at this; omega
          have hq1 := coeff_qbin_mul_qPoch 1 N r (s - e) le_rfl (by omega) h1 h2; simp only [pow_one] at hq1; rw [hq1, PowerSeries.coeff_one]
          by_cases heq : e = s <;> simp [heq, show (s - e = 0) ↔ e = s by omega]
        · rw [if_neg hle, if_neg (by omega)]
      rw [Finset.sum_congr rfl hterm]
      have hsplit : Finset.range (2 * N + 1) = insert 0 (Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N)) := by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_union (by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega)]
      have h0 : (if (if (0 : ℕ) ≤ N then (N - 0) * (N - 0 + 1) / 2 else (0 - N - 1) * (0 - N) / 2) = s then (1 : ℤ) else 0) = 0 := by
        have : 2 * N ≤ N * (N + 1) := by nlinarith
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rw [if_neg (by omega)]
      have hA : ∑ r ∈ Finset.Icc 1 N, (if (if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2) = s then (1 : ℤ) else 0) = ∑ k ∈ Finset.range N, if k * (k + 1) / 2 = s then (1 : ℤ) else 0 := Finset.sum_bij (fun r _ => N - r)
          (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
          (fun r₁ h₁ r₂ h₂ h => by rw [Finset.mem_Icc] at h₁ h₂; omega)
          (fun k hk => ⟨N - k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by rw [Finset.mem_range] at hk; omega⟩)
          (fun r hr => by rw [Finset.mem_Icc] at hr; rw [if_pos hr.2])
      have hB : ∑ r ∈ Finset.Icc (N + 1) (2 * N), (if (if r ≤ N then (N - r) * (N - r + 1) / 2 else (r - N - 1) * (r - N) / 2) = s then (1 : ℤ) else 0) = ∑ k ∈ Finset.range N, if k * (k + 1) / 2 = s then (1 : ℤ) else 0 := Finset.sum_bij (fun r _ => r - N - 1)
          (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
          (fun r₁ h₁ r₂ h₂ h => by rw [Finset.mem_Icc] at h₁ h₂; omega)
          (fun k hk => ⟨N + 1 + k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by omega⟩)
          (fun r hr => by
            rw [Finset.mem_Icc] at hr; rw [if_neg (show ¬ r ≤ N by omega), show r - N - 1 + 1 = r - N by omega])
      rw [h0, zero_add, hA, hB]
      have hpsi : ∑ k ∈ Finset.range N, (if k * (k + 1) / 2 = s then (1 : ℤ) else 0) = PowerSeries.coeff s psiQ := by
        simp only [psiQ, PowerSeries.coeff_mk]
        by_cases hex : ∃ k : ℕ, k * (k + 1) / 2 = s
        · rw [if_pos hex]; rcases hex with ⟨k, hks⟩
          have hklt : k < N := by
            by_contra hge
            have h1 := two_mul_tri k; have h2 : N * (N + 1) ≤ k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
            have h3 : 2 * N ≤ N * (N + 1) := by nlinarith
            omega
          rw [Finset.sum_eq_single k (fun j _ hne => if_neg fun hjs => hne (by have := two_mul_tri j; have := two_mul_tri k; nlinarith))
            (fun hk => absurd (Finset.mem_range.mpr hklt) hk), if_pos hks]
        · rw [if_neg hex]; exact Finset.sum_eq_zero fun k _ => if_neg fun h => hex ⟨k, h⟩
      rw [hpsi]; ring
    rw [hL, hR] at hmul; linarith
private noncomputable def b4Prod (N : ℕ) : PowerSeries ℤ := ∏ k ∈ Finset.Icc 1 (N + 1), (1 + PowerSeries.X ^ (2 * k)) * geom (2 * k - 1)
private lemma b4Prod_mul_phiNegQ2_coeff (n s : ℕ) (hs : s ≤ n) : PowerSeries.coeff s (b4Prod (2 * n + 1) * phiNegQ2) = PowerSeries.coeff s psiQ := by
  let M : ℕ := n + 1; rw [coeff_eq_of_mul_congr_right (fun t ht => (phiNegQ2_prod_coeff M t (by omega)).symm) s le_rfl]
  have hb4_eq : ∀ t ≤ s, PowerSeries.coeff t (b4Prod (2 * n + 1)) = PowerSeries.coeff t ((∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j))) * ∏ k ∈ Finset.Icc 1 (2 * M), geom k) := by
    intro t ht; unfold b4Prod; rw [show 2 * n + 1 + 1 = 2 * M by omega]
    have hfac : ∏ k ∈ Finset.Icc 1 (2 * M), (1 + PowerSeries.X ^ (2 * k)) * geom (2 * k - 1) = (∏ k ∈ Finset.Icc 1 (2 * M), (1 - PowerSeries.X ^ (4 * k))) * ∏ k ∈ Finset.Icc 1 (2 * M), geom (2 * k) * geom (2 * k - 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hdiff : (1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * k) = (1 + PowerSeries.X ^ (2 * k)) * (1 - PowerSeries.X ^ (2 * k)) := by rw [show 4 * k = 2 * k + 2 * k by ring, pow_add]; ring
      rw [hdiff]
      calc (1 + PowerSeries.X ^ (2 * k)) * geom (2 * k - 1)
          = (1 + PowerSeries.X ^ (2 * k)) * ((1 - PowerSeries.X ^ (2 * k)) * geom (2 * k)) * geom (2 * k - 1) := by rw [one_sub_X_pow_mul_geom (2 * k) (by omega), mul_one]
        _ = _ := by ring
    have hgsplit : ∀ L, ∏ k ∈ Finset.Icc 1 L, geom (2 * k) * geom (2 * k - 1) = ∏ m ∈ Finset.Icc 1 (2 * L), geom m := fun L => by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ L + 1), ih, show 2 * (L + 1) = (2 * L + 1) + 1 by ring, Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * L + 2), Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * L + 1), show 2 * L + 1 + 1 - 1 = 2 * L + 1 by omega]; ring
    rw [hfac, hgsplit (2 * M), show 2 * (2 * M) = 4 * M by ring]
    have htrim1 : ∀ u ≤ t, PowerSeries.coeff u (∏ k ∈ Finset.Icc 1 (2 * M), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * k))) = PowerSeries.coeff u (∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j))) := fun u hu => by
      have hq : ∀ L, ∏ k ∈ Finset.Icc 1 L, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * k)) = qPoch (PowerSeries.X ^ 4) L := fun L =>
        Finset.prod_congr rfl fun _ _ => by rw [← pow_mul]
      rw [hq (2 * M), hq M]; exact coeff_qPoch_stable 4 M (2 * M) u (by omega) (by omega) (by omega)
    have htrim2 : ∀ u ≤ t, PowerSeries.coeff u (∏ m ∈ Finset.Icc 1 (4 * M), geom m) = PowerSeries.coeff u (∏ m ∈ Finset.Icc 1 (2 * M), geom m) := fun u hu => by
      have hstep : ∀ L, 2 * M ≤ L → PowerSeries.coeff u (∏ m ∈ Finset.Icc 1 L, geom m) = PowerSeries.coeff u (∏ m ∈ Finset.Icc 1 (2 * M), geom m) := fun L => by
        induction L with
        | zero => intro h; omega
        | succ L ih =>
          intro hL; by_cases heq : 2 * M = L + 1
          · rw [heq]
          · rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ L + 1)]
            have hg1 : ∀ v ≤ u, PowerSeries.coeff v (geom (L + 1)) = PowerSeries.coeff v 1 := fun v hv => by
              simp only [geom, PowerSeries.coeff_mk, PowerSeries.coeff_one]
              by_cases hv0 : v = 0
              · subst hv0; simp
              · rw [if_neg hv0, if_neg (fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hd; omega)]
            rw [coeff_eq_of_mul_congr_right hg1 u le_rfl, mul_one]; exact ih (by omega)
      exact hstep (4 * M) (by omega)
    exact (coeff_eq_of_mul_congr htrim1 t le_rfl).trans (coeff_eq_of_mul_congr_right htrim2 t le_rfl)
  rw [coeff_eq_of_mul_congr hb4_eq s le_rfl]
  have hsplit2 : ∀ L, ∏ k ∈ Finset.Icc 1 (2 * L), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (2 * k)) = (∏ j ∈ Finset.Icc 1 L, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j))) * ∏ j ∈ Finset.Icc 1 L, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j - 2)) := fun L => by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show 2 * (L + 1) = (2 * L + 1) + 1 by ring, Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * L + 2), Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * L + 1), Finset.prod_Icc_succ_top (by omega : 1 ≤ L + 1), Finset.prod_Icc_succ_top (by omega : 1 ≤ L + 1), ih,
        show 2 * (2 * L + 1) = 4 * (L + 1) - 2 by omega, show 2 * (2 * L + 1 + 1) = 4 * (L + 1) by omega]; ring
  have halg : (∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j))) * (∏ k ∈ Finset.Icc 1 (2 * M), geom k) * (∏ j ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (4 * j)) * (1 - PowerSeries.X ^ (4 * j - 2)) ^ 2) = ∏ k ∈ Finset.Icc 1 (2 * M), (1 - PowerSeries.X ^ k) * (1 + PowerSeries.X ^ k) ^ 2 := by
    have hsq2 : (∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j))) * (∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j)) * (1 - PowerSeries.X ^ (4 * j - 2)) ^ 2) = ∏ k ∈ Finset.Icc 1 (2 * M), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (2 * k)) ^ 2 := by
      conv_rhs => rw [Finset.prod_pow, hsplit2 M, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]; ring
    calc _ = (∏ k ∈ Finset.Icc 1 (2 * M), geom k) * ((∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j))) * ∏ j ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (4 * j)) * (1 - PowerSeries.X ^ (4 * j - 2)) ^ 2) := by ring
      _ = ∏ k ∈ Finset.Icc 1 (2 * M), geom k * ((1 : PowerSeries ℤ) - PowerSeries.X ^ (2 * k)) ^ 2 := by rw [hsq2, Finset.prod_mul_distrib]
      _ = _ := Finset.prod_congr rfl fun k hk => by
        rw [Finset.mem_Icc] at hk
        have hdiff : (1 : PowerSeries ℤ) - PowerSeries.X ^ (2 * k) = (1 - PowerSeries.X ^ k) * (1 + PowerSeries.X ^ k) := by rw [show 2 * k = k + k by ring, pow_add]; ring
        rw [hdiff]
        calc geom k * ((1 - PowerSeries.X ^ k) * (1 + PowerSeries.X ^ k)) ^ 2
            = ((1 - PowerSeries.X ^ k) * geom k) * ((1 - PowerSeries.X ^ k) * (1 + PowerSeries.X ^ k) ^ 2) := by ring
          _ = _ := by rw [one_sub_X_pow_mul_geom k hk.1, one_mul]
  rw [halg]; exact psiQ_prod_coeff (2 * M) s (by omega)
private lemma phiNegQ2_sq_mod4 (s : ℕ) : PowerSeries.coeff s (phiNegQ2 * phiNegQ2) % 4 = PowerSeries.coeff s 1 % 4 := by
  classical
  let T : PowerSeries ℤ := PowerSeries.mk fun k =>
    if k = 0 then 0 else if ∃ j : ℕ, 1 ≤ j ∧ 2 * j ^ 2 = k then if Even (Nat.sqrt (k / 2)) then 1 else -1 else 0
  have hT : phiNegQ2 = 1 + PowerSeries.C 2 * T := by
    ext k; rw [map_add, coeff_int_mul, PowerSeries.coeff_one]; simp only [phiNegQ2, T, PowerSeries.coeff_mk]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, zero_add]; split_ifs <;> norm_num
  rw [hT, show (1 + PowerSeries.C 2 * T) * (1 + PowerSeries.C 2 * T) = 1 + PowerSeries.C 4 * (T + T * T) by
    have h2 : PowerSeries.C (2 : ℤ) = 2 := rfl; have h4 : PowerSeries.C (4 : ℤ) = 4 := rfl; rw [h2, h4]; ring,
    map_add, coeff_int_mul]; omega
private lemma second_mod4_eq_psi_mul_phi (n : ℕ) : ((Audit.A2372.second (2 * n) : ℤ) % 4) = PowerSeries.coeff n (psiQ * phiNegQ2) % 4 := by
  rw [second_eq_sum_cntValid n, Nat.cast_sum]
  have hsum_mod : (∑ e ∈ Finset.range (n + 1), (cntValid e (2 * n) (2 * n) e : ℤ)) % 4 = (∑ e ∈ Finset.range (n + 1), PowerSeries.coeff n (evenQ ((2 * n + 2) / 4) e * oddQ e)) % 4 := by
    rw [Finset.sum_int_mod]; conv_rhs => rw [Finset.sum_int_mod]
    congr 1; refine Finset.sum_congr rfl fun e he => ?_
    have h1 := coeff_even_mul_oddPoly_mod4 n e (by rw [Finset.mem_range] at he; omega); simpa [cntGF] using h1
  rw [hsum_mod]
  have hsum_eq : ∑ e ∈ Finset.range (n + 1), PowerSeries.coeff n (evenQ ((2 * n + 2) / 4) e * oddQ e) = PowerSeries.coeff n (qSum (2 * n + 1) 0) := by
    unfold qSum; rw [map_sum]
    have hsplit : Finset.range (2 * n + 1 + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (2 * n + 2) := by ext e; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hzero : ∑ e ∈ Finset.Ico (n + 1) (2 * n + 2), PowerSeries.coeff n (PowerSeries.X ^ (e * (2 * 0 + 1)) * aTerm e) = 0 := Finset.sum_eq_zero fun e he => by
        rw [Finset.mem_Ico] at he; rw [show e * (2 * 0 + 1) = e by ring, coeff_X_pow_mul, if_neg (by omega)]
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega), hzero, add_zero]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show e * (2 * 0 + 1) = e by ring, coeff_eq_of_mul_congr (fun s hs => evenQ_coeff_eq_geom ((2 * n + 2) / 4) e s (by omega)) n le_rfl]; congr 1; unfold aTerm oddQ; rw [Finset.prod_mul_distrib, ← prod_Icc_shift e (fun k => (1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k - 1))]
    have hsh : ∏ j ∈ Finset.range e, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * (j + 1) - 1)) = ∏ i ∈ Finset.range e, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * i + 1)) := Finset.prod_congr rfl fun j _ => by simp only [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    rw [hsh]; ring
  rw [hsum_eq, qSum_coeff_eq_prod (2 * n + 1) n (by omega)]; change PowerSeries.coeff n (b4Prod (2 * n + 1)) % 4 = _
  have h1 : PowerSeries.coeff n (b4Prod (2 * n + 1)) % 4 = PowerSeries.coeff n (b4Prod (2 * n + 1) * (phiNegQ2 * phiNegQ2)) % 4 := by
    rw [PowerSeries.coeff_mul, Finset.sum_int_mod]
    have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 (b4Prod (2 * n + 1)) * PowerSeries.coeff p.2 (phiNegQ2 * phiNegQ2) % 4 = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 (b4Prod (2 * n + 1)) * PowerSeries.coeff p.2 1 % 4 :=
      Finset.sum_congr rfl fun p _ => by rw [Int.mul_emod, phiNegQ2_sq_mod4 p.2, ← Int.mul_emod]
    rw [h2, ← Finset.sum_int_mod, ← PowerSeries.coeff_mul, mul_one]
  rw [h1, ← mul_assoc, PowerSeries.coeff_mul, PowerSeries.coeff_mul]; congr 1
  refine Finset.sum_congr rfl fun p hp => by rw [mem_anti] at hp; rw [b4Prod_mul_phiNegQ2_coeff n p.1 (by omega)]
private def inQ1 (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im
private instance : DecidablePred inQ1 := fun z => inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))
private def q1Set (m : ℕ) : Finset GaussianInt := ((Finset.Icc (1 : ℤ) (m : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (m : ℤ))).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))
    |>.filter (fun z => z.norm = (m : ℤ))
private lemma mem_q1Set {m : ℕ} {z : GaussianInt} : z ∈ q1Set m ↔ inQ1 z ∧ z.norm = (m : ℤ) := by
  unfold q1Set inQ1; rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨⟨p, hp, hpeq⟩, hn⟩ => by
      subst hpeq; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp; exact ⟨⟨hp.1.1, hp.2.1⟩, hn⟩,
    fun ⟨⟨hre, him⟩, hn⟩ => ⟨⟨(z.re, z.im), ?_, by cases z; rfl⟩, hn⟩⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have : z.re ^ 2 + z.im ^ 2 = (m : ℤ) := by simp only [Zsqrtd.norm_def] at hn; linarith
  exact ⟨⟨hre, by nlinarith⟩, ⟨him, by nlinarith⟩⟩
private def q1Count (m : ℕ) : ℕ := (q1Set m).card
private lemma norm_nonneg_gi (z : GaussianInt) : 0 ≤ z.norm := by simp [Zsqrtd.norm_def]; nlinarith
private lemma isUnit_of_norm_eq_one {z : GaussianInt} (h : z.norm = 1) : IsUnit z := Zsqrtd.norm_eq_one_iff.mp (by rw [h]; norm_num)
private lemma norm_eq_one_of_unit (u : GaussianIntˣ) : (u : GaussianInt).norm = 1 := by have h1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit; have h2 := norm_nonneg_gi (u : GaussianInt); omega
private lemma norm_dvd_of_dvd {a b : GaussianInt} (h : a ∣ b) : a.norm ∣ b.norm := by rcases h with ⟨c, rfl⟩; rw [Zsqrtd.norm_mul]; exact dvd_mul_right _ _
private lemma unit_cases_gi (u : GaussianIntˣ) : (u : GaussianInt) = 1 ∨ (u : GaussianInt) = -1 ∨ (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have hun := norm_eq_one_of_unit u
  have h2 : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by simp [Zsqrtd.norm_def] at hun; linarith
  have hre : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := abs_le.mp (by nlinarith [sq_abs (u : GaussianInt).re]); have him : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := abs_le.mp (by nlinarith [sq_abs (u : GaussianInt).im])
  have hr : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨ (u : GaussianInt).re = 1 := by omega
  have hi : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨ (u : GaussianInt).im = 1 := by omega
  rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi
  · nlinarith
  · right; left; ext <;> simp [hr, hi]
  · nlinarith
  · right; right; right; ext <;> simp [hr, hi]
  · nlinarith
  · right; right; left; ext <;> simp [hr, hi]
  · nlinarith
  · left; ext <;> simp [hr, hi]
  · nlinarith
private lemma exists_unique_q1_associate (z : GaussianInt) (hz : z ≠ 0) : ∃! w : GaussianInt, inQ1 w ∧ Associated w z := by
  have hnot0 : z.re ≠ 0 ∨ z.im ≠ 0 := by by_contra h; apply hz; ext <;> [exact not_or.mp h |>.1 |> not_not.mp; exact not_or.mp h |>.2 |> not_not.mp]
  have u1 : IsUnit (⟨0, 1⟩ : GaussianInt) := isUnit_of_norm_eq_one (by decide); have u2 : IsUnit (-1 : GaussianInt) := isUnit_of_norm_eq_one (by decide); have u3 : IsUnit (⟨0, -1⟩ : GaussianInt) := isUnit_of_norm_eq_one (by decide)
  have hex : ∃ w : GaussianInt, inQ1 w ∧ Associated w z := by
    by_cases hre : 0 < z.re
    · by_cases him : 0 ≤ z.im
      · exact ⟨z, ⟨hre, him⟩, Associated.refl z⟩
      · exact ⟨⟨-z.im, z.re⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ⟨u3.unit, by ext <;> simp [u3]⟩⟩
    · by_cases hre' : z.re < 0
      · by_cases him : z.im ≤ 0
        · exact ⟨-z, ⟨by simp; omega, by simp; omega⟩, ⟨u2.unit, by ext <;> simp [u2]⟩⟩
        · exact ⟨⟨z.im, -z.re⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ⟨u1.unit, by ext <;> simp [u1]⟩⟩
      · have hre0 : z.re = 0 := by omega
        have him0 : z.im ≠ 0 := hnot0.elim (fun h => absurd hre0 h) id
        by_cases him : 0 < z.im
        · exact ⟨⟨z.im, 0⟩, ⟨him, le_rfl⟩, ⟨u1.unit, by ext <;> simp [u1, hre0]⟩⟩
        · exact ⟨⟨-z.im, 0⟩, ⟨by dsimp; omega, le_rfl⟩, ⟨u3.unit, by ext <;> simp [u3, hre0]⟩⟩
  rcases hex with ⟨w, hw1, hwa⟩
  refine ⟨w, ⟨hw1, hwa⟩, ?_⟩
  rintro w' ⟨hw'1, hw'a⟩
  rcases hw'a.trans hwa.symm with ⟨u, hu⟩; rcases unit_cases_gi u with h | h | h | h
  · rw [h, mul_one] at hu; exact hu
  · have : w.re = -w'.re := by rw [← hu, h]; simp
    linarith [hw1.1, hw'1.1]
  · have : w.re = -w'.im := by rw [← hu, h]; simp
    linarith [hw1.1, hw'1.2]
  · have : w.im = -w'.re := by rw [← hu, h]; simp
    linarith [hw1.2, hw'1.1]
private noncomputable def canonQ1 (z : GaussianInt) : GaussianInt := if hz : z = 0 then 0 else Classical.choose (exists_unique_q1_associate z hz)
private lemma canonQ1_spec {z : GaussianInt} (hz : z ≠ 0) : inQ1 (canonQ1 z) ∧ Associated (canonQ1 z) z := by simp only [canonQ1, dif_neg hz]; exact (Classical.choose_spec (exists_unique_q1_associate z hz)).1
private lemma canonQ1_eq_of_inQ1_associated {z w : GaussianInt} (hz : z ≠ 0) (hw : inQ1 w) (ha : Associated w z) : canonQ1 z = w := by simp only [canonQ1, dif_neg hz]; exact ((Classical.choose_spec (exists_unique_q1_associate z hz)).2 w ⟨hw, ha⟩).symm
private lemma canonQ1_norm {z : GaussianInt} (hz : z ≠ 0) : (canonQ1 z).norm = z.norm := by
  rcases (canonQ1_spec hz).2 with ⟨u, hu⟩
  conv_rhs => rw [← hu]
  rw [Zsqrtd.norm_mul, norm_eq_one_of_unit u, mul_one]
private lemma isCoprime_of_norm_coprime {a b : GaussianInt} (hcop : Nat.Coprime a.norm.toNat b.norm.toNat) : IsCoprime a b := by
  have hg : IsUnit (EuclideanDomain.gcd a b) := by
    apply isUnit_of_norm_eq_one; have hnn := norm_nonneg_gi (EuclideanDomain.gcd a b); have hna := norm_nonneg_gi a; have hnb := norm_nonneg_gi b
    have h1 : (EuclideanDomain.gcd a b).norm.toNat ∣ a.norm.toNat := Int.ofNat_dvd.mp (by rw [Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg hna]; exact norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left a b))
    have h2 : (EuclideanDomain.gcd a b).norm.toNat ∣ b.norm.toNat := Int.ofNat_dvd.mp (by rw [Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg hnb]; exact norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right a b)); have h3 := Nat.dvd_gcd h1 h2; rw [hcop.gcd_eq_one, Nat.dvd_one] at h3; omega
  rcases isUnit_iff_exists_inv.mp hg with ⟨u, hu⟩
  refine ⟨u * EuclideanDomain.gcdA a b, u * EuclideanDomain.gcdB a b, ?_⟩
  calc _ = u * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
    _ = u * EuclideanDomain.gcd a b := by rw [← EuclideanDomain.gcd_eq_gcd_ab a b]
    _ = 1 := by rw [mul_comm, hu]
private lemma q1Count_mul {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : Nat.Coprime m₁ m₂) : q1Count (m₁ * m₂) = q1Count m₁ * q1Count m₂ := by
  unfold q1Count; rw [← Finset.card_product]; symm
  refine Finset.card_bij (fun p _ => canonQ1 (p.1 * p.2)) ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_product, mem_q1Set, mem_q1Set] at hp
    have hnz : p.1 * p.2 ≠ 0 := fun h0 => by
      have := congrArg Zsqrtd.norm h0; rw [Zsqrtd.norm_mul, hp.1.2, hp.2.2] at this; simp at this; omega
    rw [mem_q1Set]; exact ⟨(canonQ1_spec hnz).1, by rw [canonQ1_norm hnz, Zsqrtd.norm_mul, hp.1.2, hp.2.2, Nat.cast_mul]⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product, mem_q1Set, mem_q1Set] at hp₁ hp₂
    have hnz1 : p₁.1 * p₁.2 ≠ 0 := fun h0 => by have := congrArg Zsqrtd.norm h0; rw [Zsqrtd.norm_mul, hp₁.1.2, hp₁.2.2] at this; simp at this; omega
    have hnz2 : p₂.1 * p₂.2 ≠ 0 := fun h0 => by have := congrArg Zsqrtd.norm h0; rw [Zsqrtd.norm_mul, hp₂.1.2, hp₂.2.2] at this; simp at this; omega
    have hass : Associated (p₁.1 * p₁.2) (p₂.1 * p₂.2) := by have h1 := (canonQ1_spec hnz1).2; rw [heq] at h1; exact h1.symm.trans (canonQ1_spec hnz2).2
    have hcop12 : IsCoprime p₁.1 p₂.2 := isCoprime_of_norm_coprime (by rw [hp₁.1.2, hp₂.2.2]; simpa using hcop); rcases hcop12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right p₁.1 p₁.2) hass.dvd) with ⟨c, hc⟩
    have hcn : c.norm = 1 := by
      have h := congrArg Zsqrtd.norm hc; rw [Zsqrtd.norm_mul, hp₁.1.2, hp₂.1.2] at h
      have : (0 : ℤ) < m₁ := by exact_mod_cast hm₁
      nlinarith
    have hp1_nz : p₁.1 ≠ 0 := fun h0 => by have := hp₁.1.2; rw [h0] at this; simp at this; omega
    have heq1 : p₁.1 = p₂.1 := (canonQ1_eq_of_inQ1_associated hp1_nz hp₁.1.1 (Associated.refl _)).symm.trans
        (canonQ1_eq_of_inQ1_associated hp1_nz hp₂.1.1 (Associated.symm ⟨(isUnit_of_norm_eq_one hcn).unit, by simpa using hc.symm⟩))
    rw [heq1] at hass
    have hass2 : Associated p₁.2 p₂.2 := by
      rcases hass with ⟨u, hu⟩; exact ⟨u, mul_left_cancel₀ (heq1 ▸ hp1_nz) (by calc p₂.1 * (p₁.2 * (u : GaussianInt)) = p₂.1 * p₁.2 * (u : GaussianInt) := by ring
        _ = p₂.1 * p₂.2 := hu)⟩
    have hp12_nz : p₁.2 ≠ 0 := fun h0 => by have := hp₁.2.2; rw [h0] at this; simp at this; omega
    have heq2 : p₁.2 = p₂.2 := (canonQ1_eq_of_inQ1_associated hp12_nz hp₁.2.1 (Associated.refl _)).symm.trans
        (canonQ1_eq_of_inQ1_associated hp12_nz hp₂.2.1 hass2.symm)
    exact Prod.ext heq1 heq2
  · intro z hz; rw [mem_q1Set] at hz
    let g₁ := EuclideanDomain.gcd z (m₁ : GaussianInt); let g₂ := EuclideanDomain.gcd z (m₂ : GaussianInt)
    have hcopM : IsCoprime (m₁ : GaussianInt) (m₂ : GaussianInt) := by rcases Nat.isCoprime_iff_coprime.mpr hcop with ⟨u, v, huv⟩; exact ⟨(u : GaussianInt), (v : GaussianInt), by simpa using congrArg (fun x : ℤ => (x : GaussianInt)) huv⟩
    have hz_dvd : z ∣ (m₁ : GaussianInt) * (m₂ : GaussianInt) := by
      refine ⟨star z, ?_⟩
      have hzs : z * star z = (z.norm : GaussianInt) := by ext <;> simp [Zsqrtd.norm_def] <;> ring
      rw [hzs, hz.2]; push_cast; rfl
    have hg_cop : IsCoprime g₁ g₂ := by rcases hcopM with ⟨a, b, hab⟩; rcases EuclideanDomain.gcd_dvd_right z (m₁ : GaussianInt) with ⟨c₁, hc₁⟩; rcases EuclideanDomain.gcd_dvd_right z (m₂ : GaussianInt) with ⟨c₂, hc₂⟩; exact ⟨a * c₁, b * c₂, by rw [hc₁, hc₂] at hab; linear_combination hab⟩
    have hz_dvd_prod : z ∣ g₁ * g₂ := by
      dsimp only [g₁, g₂]; rw [EuclideanDomain.gcd_eq_gcd_ab z (m₁ : GaussianInt), EuclideanDomain.gcd_eq_gcd_ab z (m₂ : GaussianInt)]
      have hexp : (z * EuclideanDomain.gcdA z (m₁ : GaussianInt) + (m₁ : GaussianInt) * EuclideanDomain.gcdB z (m₁ : GaussianInt)) * (z * EuclideanDomain.gcdA z (m₂ : GaussianInt) + (m₂ : GaussianInt) * EuclideanDomain.gcdB z (m₂ : GaussianInt)) =
          z * (z * EuclideanDomain.gcdA z (m₁ : GaussianInt) * EuclideanDomain.gcdA z (m₂ : GaussianInt) + (m₁ : GaussianInt) * EuclideanDomain.gcdB z (m₁ : GaussianInt) * EuclideanDomain.gcdA z (m₂ : GaussianInt) +
            (m₂ : GaussianInt) * EuclideanDomain.gcdA z (m₁ : GaussianInt) * EuclideanDomain.gcdB z (m₂ : GaussianInt)) +
          ((m₁ : GaussianInt) * (m₂ : GaussianInt)) * (EuclideanDomain.gcdB z (m₁ : GaussianInt) * EuclideanDomain.gcdB z (m₂ : GaussianInt)) := by ring
      rw [hexp]; exact dvd_add (dvd_mul_right z _) (dvd_mul_of_dvd_left hz_dvd _)
    have hass := associated_of_dvd_dvd (hg_cop.mul_dvd (EuclideanDomain.gcd_dvd_left z _) (EuclideanDomain.gcd_dvd_left z _)) hz_dvd_prod
    have hprod_norm : g₁.norm * g₂.norm = (m₁ : ℤ) * (m₂ : ℤ) := by rcases hass with ⟨u, hu⟩; have hn := congrArg Zsqrtd.norm hu; rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_eq_one_of_unit u, mul_one, hz.2] at hn; push_cast at hn; exact hn
    have hnn1 := norm_nonneg_gi g₁; have hnn2 := norm_nonneg_gi g₂
    have hg1_dvd_m1sq : g₁.norm.toNat ∣ m₁ ^ 2 := Int.ofNat_dvd.mp (by
      rw [Int.toNat_of_nonneg hnn1, Nat.cast_pow]; have h := norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (m₁ : GaussianInt))
      rwa [show ((m₁ : GaussianInt).norm) = (m₁ : ℤ) ^ 2 by simp [Zsqrtd.norm_def, sq]] at h)
    have hg2_dvd_m2sq : g₂.norm.toNat ∣ m₂ ^ 2 := Int.ofNat_dvd.mp (by
      rw [Int.toNat_of_nonneg hnn2, Nat.cast_pow]; have h := norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (m₂ : GaussianInt))
      rwa [show ((m₂ : GaussianInt).norm) = (m₂ : ℤ) ^ 2 by simp [Zsqrtd.norm_def, sq]] at h)
    have hprod_nat : g₁.norm.toNat * g₂.norm.toNat = m₁ * m₂ := by
      have hz : ((g₁.norm.toNat * g₂.norm.toNat : ℕ) : ℤ) = ((m₁ * m₂ : ℕ) : ℤ) := by push_cast; rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2]; exact hprod_norm
      exact_mod_cast hz
    have hm1_dvd_g1 : m₁ ∣ g₁.norm.toNat := ((hcop.symm.pow_left 2).coprime_dvd_left hg2_dvd_m2sq).symm.dvd_of_dvd_mul_right ⟨m₂, hprod_nat⟩
    have hg1_dvd_m1 : g₁.norm.toNat ∣ m₁ := ((hcop.pow_left 2).coprime_dvd_left hg1_dvd_m1sq).dvd_of_dvd_mul_right ⟨g₂.norm.toNat, hprod_nat.symm⟩
    have hg1_norm : g₁.norm = (m₁ : ℤ) := by have := Nat.dvd_antisymm hg1_dvd_m1 hm1_dvd_g1; omega
    have hg2_norm : g₂.norm = (m₂ : ℤ) := by
      have hm1pos : (0 : ℤ) < m₁ := by exact_mod_cast hm₁
      nlinarith
    have hg1_nz : g₁ ≠ 0 := fun h0 => by rw [h0] at hg1_norm; simp at hg1_norm; omega
    have hg2_nz : g₂ ≠ 0 := fun h0 => by rw [h0] at hg2_norm; simp at hg2_norm; omega
    have hz_nz : z ≠ 0 := fun h0 => by have := hz.2; rw [h0] at this; simp at this; have := Nat.mul_pos hm₁ hm₂; omega
    have hass_prod := (Associated.mul_mul (canonQ1_spec hg1_nz).2 (canonQ1_spec hg2_nz).2).trans hass; have hprod_nz : canonQ1 g₁ * canonQ1 g₂ ≠ 0 := fun h0 => hz_nz (zero_dvd_iff.mp (h0 ▸ hass_prod.dvd))
    exact ⟨(canonQ1 g₁, canonQ1 g₂), Finset.mem_product.mpr ⟨mem_q1Set.mpr ⟨(canonQ1_spec hg1_nz).1, by rw [canonQ1_norm hg1_nz, hg1_norm]⟩, mem_q1Set.mpr ⟨(canonQ1_spec hg2_nz).1, by rw [canonQ1_norm hg2_nz, hg2_norm]⟩⟩, canonQ1_eq_of_inQ1_associated hprod_nz hz.1 hass_prod.symm⟩
private def chi4 (d : ℕ) : ℤ := if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1
private def chi4Sum (m : ℕ) : ℤ := ∑ d ∈ m.divisors, chi4 d
private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have hmul : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have h2a : a % 2 = (a % 4) % 2 := by omega
  have h2b : b % 2 = (b % 4) % 2 := by omega
  have h2ab : (a * b) % 2 = ((a * b) % 4) % 2 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> simp [h2a, h2b, h2ab, hmul, ha, hb]
private lemma chi4Sum_mul {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) : chi4Sum (m₁ * m₂) = chi4Sum m₁ * chi4Sum m₂ := by
  unfold chi4Sum; rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · simp
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · simp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2)
    (fun p hp => by
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp; exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂; have h1 : p₁.1 ∣ p₂.1 := (hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
      have h2 : p₂.1 ∣ p₁.1 := (hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right ⟨p₂.2, heq⟩; have ha : p₁.1 = p₂.1 := Nat.dvd_antisymm h1 h2; have ha0 : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.1 hm₁; exact Prod.ext ha (Nat.eq_of_mul_eq_mul_left ha0 (ha ▸ heq)))
    (fun d hd => by
      rw [Nat.mem_divisors] at hd
      have hmul : Nat.gcd d m₁ * Nat.gcd d m₂ = d := by rw [← Nat.Coprime.gcd_mul _ hcop, Nat.gcd_eq_left hd.1]
      exact ⟨(Nat.gcd d m₁, Nat.gcd d m₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩, hmul⟩)
    (fun p _ => (chi4_mul p.1 p.2).symm)
private lemma chi4Sum_prime_pow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) : chi4Sum (p ^ e) = ∑ j ∈ Finset.range (e + 1), (chi4 p) ^ j := by
  have hpow : ∀ k, chi4 (p ^ k) = (chi4 p) ^ k := fun k => by
    induction k with
    | zero => simp [chi4]
    | succ k ih => rw [pow_succ, chi4_mul, ih, pow_succ]
  unfold chi4Sum; rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => by simpa using hpow j
private lemma q1Count_one : q1Count 1 = 1 := by
  unfold q1Count
  have h : q1Set 1 = {1} := by
    ext z; rw [mem_q1Set, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hre, him⟩, hn⟩ => ?_, fun h => h ▸ ⟨⟨by norm_num, le_rfl⟩, by simp⟩⟩
    simp [Zsqrtd.norm_def] at hn; ext <;> simp <;> nlinarith
  rw [h, Finset.card_singleton]
private lemma q1Count_prime_pow_mod3 {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) : ∀ e, (q1Count (p ^ e) : ℤ) = chi4Sum (p ^ e) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hchi : chi4 p = -1 := by unfold chi4; simp [show p % 2 ≠ 0 by omega, hp3]
  have hdvd_ab : ∀ a b : ℤ, (p : ℤ) ∣ a ^ 2 + b ^ 2 → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
    intro a b hab; by_contra h
    have hnsq : ¬ IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff, not_not]; exact hp3
    have hzero : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).mpr hab
    rcases not_and_or.mp h with hna | hnb
    · have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hna
      apply hnsq; refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩; have h1 := eq_neg_of_add_eq_zero_right hzero
      have h2 : ((b : ZMod p) * (a : ZMod p)⁻¹) * ((b : ZMod p) * (a : ZMod p)⁻¹) = (b : ZMod p) ^ 2 * ((a : ZMod p) ^ 2)⁻¹ := by ring
      rw [h2, h1]; field_simp [ha0]
    · have hb0 : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hnb
      apply hnsq; refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩; have h1 := eq_neg_of_add_eq_zero_left hzero
      have h2 : ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) = (a : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by ring
      rw [h2, h1]; field_simp [hb0]
  intro e; induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [chi4Sum_prime_pow hp, hchi]
    match e with
    | 0 => simp [q1Count_one]
    | 1 =>
      have h0 : q1Set p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
        rw [mem_q1Set] at hz
        have hnsq : z.re ^ 2 + z.im ^ 2 = (p : ℤ) := by have := hz.2; simp [Zsqrtd.norm_def] at this; linarith
        rcases hdvd_ab z.re z.im ⟨1, by linarith⟩ with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩; rw [ha', hb'] at hnsq; have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        have : (p : ℤ) * (a' ^ 2 + b' ^ 2) = 1 := by nlinarith
        have : 1 ≤ a' ^ 2 + b' ^ 2 := by nlinarith
        nlinarith
      simp [q1Count, h0, Finset.sum_range_succ, pow_one]
    | e' + 2 =>
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hpn : ((p : GaussianInt).norm) = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
      have hbij : q1Count (p ^ (e' + 2)) = q1Count (p ^ e') := by
        unfold q1Count; symm
        refine Finset.card_bij (fun z _ => (p : GaussianInt) * z)
          (fun z hz => by rw [mem_q1Set] at hz ⊢; refine ⟨⟨by simp; nlinarith [hz.1.1], by simp; nlinarith [hz.1.2]⟩, ?_⟩
                          rw [Zsqrtd.norm_mul, hpn, hz.2]; push_cast; ring)
          (fun _ _ _ _ heq => mul_left_cancel₀ (fun h => by have := congrArg Zsqrtd.re h; simp at this; omega) heq)
          (fun z hz => by
            rw [mem_q1Set] at hz
            have hnsq : z.re ^ 2 + z.im ^ 2 = (p : ℤ) ^ (e' + 2) := by have := hz.2; simp [Zsqrtd.norm_def] at this; push_cast at this; linarith
            rcases hdvd_ab z.re z.im (by rw [hnsq]; exact dvd_pow_self (p : ℤ) (by omega)) with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩; let w : GaussianInt := ⟨a', b'⟩
            have hpw : (p : GaussianInt) * w = z := by ext <;> simp [w, ha', hb']
            refine ⟨w, mem_q1Set.mpr ⟨⟨by nlinarith [hz.1.1], by nlinarith [hz.1.2]⟩, ?_⟩, hpw⟩
            have hn := congrArg Zsqrtd.norm hpw; rw [Zsqrtd.norm_mul, hpn, hz.2] at hn; push_cast at hn ⊢; exact mul_left_cancel₀ (ne_of_gt (by positivity : (0 : ℤ) < (p : ℤ) ^ 2)) (by rw [hn]; ring))
      rw [hbij, ih e' (by omega), chi4Sum_prime_pow hp, hchi]
      conv_rhs => rw [show e' + 2 + 1 = (e' + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [pow_succ (-1 : ℤ) (e' + 1)]; ring
private lemma prime_of_norm_prime {p : ℕ} (hp : Nat.Prime p) {π : GaussianInt} (hπn : π.norm = (p : ℤ)) : Irreducible π ∧ Prime π := by
  have hirr : Irreducible π := ⟨fun hu => by have := Zsqrtd.norm_eq_one_iff.mpr hu; have := hp.two_le; omega, fun x y hxy => by
      have hn := congrArg Zsqrtd.norm hxy; rw [hπn, Zsqrtd.norm_mul] at hn; have hnx := norm_nonneg_gi x; have hny := norm_nonneg_gi y
      have hnat : x.norm.toNat * y.norm.toNat = p := by apply Int.ofNat.inj; simp only [Int.ofNat_eq_coe, Nat.cast_mul, Int.toNat_of_nonneg hnx, Int.toNat_of_nonneg hny]; exact hn.symm
      rcases hp.eq_one_or_self_of_dvd x.norm.toNat ⟨y.norm.toNat, hnat.symm⟩ with hx1 | hxp
      · exact Or.inl (isUnit_of_norm_eq_one (by omega))
      · exact Or.inr (isUnit_of_norm_eq_one (by
          have hy1 : y.norm.toNat = 1 := by have := hp.pos; rw [hxp] at hnat; nlinarith
          omega))⟩
  exact ⟨hirr, UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr⟩
private lemma q1Count_prime_pow_mod1 {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) (e : ℕ) : (q1Count (p ^ e) : ℤ) = chi4Sum (p ^ e) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hchi : chi4 p = 1 := by unfold chi4; simp [show p % 2 ≠ 0 by omega, hp1]
  rw [chi4Sum_prime_pow hp, hchi]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3); let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hπn : π.norm = (p : ℤ) := by simp only [π, Zsqrtd.norm_def]; zify at hab; linarith
  have hπs : (star π).norm = (p : ℤ) := by simp [π, Zsqrtd.norm_def]; zify at hab; linarith
  have ⟨hπ_irr, hπ_prime⟩ := prime_of_norm_prime hp hπn; have ⟨hπs_irr, hπs_prime⟩ := prime_of_norm_prime hp hπs
  have hπ_mul : π * star π = (p : GaussianInt) := by
    ext <;> simp [π]
    · zify at hab; linarith
    · ring
  have hcop : IsCoprime π (star π) := hπ_irr.coprime_iff_not_dvd.mpr fun hd => by
    rcases hd with ⟨c, hc⟩
    have hcn : c.norm = 1 := by
      have h1 := congrArg Zsqrtd.norm hc; rw [Zsqrtd.norm_mul, hπn, hπs] at h1
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      nlinarith
    have ha0 : a ≠ 0 := fun h0 => by subst h0; exact hp.not_isSquare ⟨b, by linarith⟩
    have hb0 : b ≠ 0 := fun h0 => by subst h0; exact hp.not_isSquare ⟨a, by linarith⟩
    have hab_ne : a ≠ b := fun h0 => by subst h0; omega
    have hu := unit_cases_gi (isUnit_of_norm_eq_one hcn).unit; simp only [IsUnit.unit_spec] at hu; have hre := congrArg Zsqrtd.re hc; have him := congrArg Zsqrtd.im hc; rcases hu with h | h | h | h <;> rw [h] at hre him <;> simp [π] at hre him <;> omega
  have norm_pow_gi : ∀ (z : GaussianInt) (k : ℕ), (z ^ k).norm = z.norm ^ k := fun z k => by
    induction k with | zero => simp | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  suffices hcard : q1Count (p ^ e) = e + 1 by exact_mod_cast hcard
  unfold q1Count; rw [← Finset.card_range (e + 1)]; symm
  refine Finset.card_bij (fun j _ => canonQ1 (π ^ j * (star π) ^ (e - j))) ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj
    have hnz : π ^ j * (star π) ^ (e - j) ≠ 0 := mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπs_prime.ne_zero)
    rw [mem_q1Set]; exact ⟨(canonQ1_spec hnz).1, by
      rw [canonQ1_norm hnz, Zsqrtd.norm_mul, norm_pow_gi, norm_pow_gi, hπn, hπs, ← pow_add, Nat.add_sub_of_le (by omega), Nat.cast_pow]⟩
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂
    have hnz1 : π ^ j₁ * (star π) ^ (e - j₁) ≠ 0 := mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπs_prime.ne_zero); have hnz2 : π ^ j₂ * (star π) ^ (e - j₂) ≠ 0 := mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπs_prime.ne_zero)
    have hass : Associated (π ^ j₁ * (star π) ^ (e - j₁)) (π ^ j₂ * (star π) ^ (e - j₂)) := by have h1 := (canonQ1_spec hnz1).2; rw [heq] at h1; exact h1.symm.trans (canonQ1_spec hnz2).2
    have hle : ∀ a b, Associated (π ^ a * (star π) ^ (e - a)) (π ^ b * (star π) ^ (e - b)) → a ≤ b := fun a b ha => by
      by_contra hlt
      have hdvd : π ^ (b + 1) ∣ π ^ b * (star π) ^ (e - b) := dvd_trans (pow_dvd_pow π (by omega)) (dvd_trans (dvd_mul_right _ _) ha.dvd); rw [pow_succ] at hdvd; rcases hdvd with ⟨c, hc⟩; have hdvd' : π ∣ (star π) ^ (e - b) := ⟨c, mul_left_cancel₀ (pow_ne_zero b hπ_prime.ne_zero) (by rw [hc, mul_assoc])⟩
      rcases hcop.pow_right (n := e - b) with ⟨u, v, huv⟩; rcases hdvd' with ⟨d, hd⟩; exact hπ_prime.not_unit (isUnit_of_dvd_one ⟨u + v * d, by rw [← huv, hd]; ring⟩)
    exact le_antisymm (hle j₁ j₂ hass) (hle j₂ j₁ hass.symm)
  · intro z hz; rw [mem_q1Set] at hz
    have hz_dvd : z ∣ π ^ e * (star π) ^ e := by
      rw [← mul_pow, hπ_mul]; refine ⟨star z, ?_⟩
      have hzs : z * star z = (z.norm : GaussianInt) := by ext <;> simp [Zsqrtd.norm_def] <;> ring
      rw [hzs, hz.2]; push_cast; rfl
    have hpow_dvd : ∀ (q : GaussianInt), Irreducible q → Prime q → ∀ m (u : GaussianInt), u ∣ q ^ m → ∃ l ≤ m, Associated (q ^ l) u := fun q hqi hqp m => by
      induction m with
      | zero => intro u hu; rw [pow_zero] at hu; exact ⟨0, le_rfl, (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hu)).symm⟩
      | succ m ih =>
        intro u hu; by_cases hd : q ∣ u
        · rcases hd with ⟨u', rfl⟩
          rcases ih u' (by rcases hu with ⟨c, hc⟩; exact ⟨c, mul_left_cancel₀ hqp.ne_zero (by rw [pow_succ'] at hc; rw [← mul_assoc]; exact hc)⟩) with ⟨l, hl, ha⟩; exact ⟨l + 1, by omega, by rw [pow_succ']; exact Associated.mul_left q ha⟩
        · rcases ih u ((hqi.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left (by rw [pow_succ'] at hu; exact hu)) with ⟨l, hl, ha⟩
          exact ⟨l, by omega, ha⟩
    have hfact : ∀ k (w : GaussianInt), w ∣ π ^ k * (star π) ^ e → ∃ j ≤ k, ∃ l ≤ e, Associated (π ^ j * (star π) ^ l) w := fun k => by
      induction k with
      | zero => intro w hw; rw [pow_zero, one_mul] at hw
                rcases hpow_dvd (star π) hπs_irr hπs_prime e w hw with ⟨l, hl, ha⟩; exact ⟨0, le_rfl, l, hl, by simpa using ha⟩
      | succ k ih =>
        intro w hw; by_cases hd : π ∣ w
        · rcases hd with ⟨w', rfl⟩
          have hw' : w' ∣ π ^ k * (star π) ^ e := by
            rcases hw with ⟨c, hc⟩
            refine ⟨c, mul_left_cancel₀ hπ_prime.ne_zero ?_⟩
            rw [pow_succ', mul_assoc] at hc
            calc π * (π ^ k * star π ^ e) = π * w' * c := hc
              _ = π * (w' * c) := mul_assoc _ _ _
          rcases ih w' hw' with ⟨j, hj, l, hl, ha⟩; exact ⟨j + 1, by omega, l, hl, by rw [pow_succ', mul_assoc]; exact Associated.mul_left π ha⟩
        · rcases ih w ((hπ_irr.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left (by rw [pow_succ', mul_assoc] at hw; exact hw)) with ⟨j, hj, l, hl, ha⟩
          exact ⟨j, by omega, l, hl, ha⟩
    rcases hfact e z hz_dvd with ⟨j, hj, l, hl, ha⟩
    have hjl : j + l = e := by rcases ha with ⟨u, hu⟩; have hn := congrArg Zsqrtd.norm hu; rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_pow_gi, norm_pow_gi, hπn, hπs, norm_eq_one_of_unit u, mul_one, ← pow_add, hz.2] at hn; exact Nat.pow_right_injective hp.two_le (by exact_mod_cast hn)
    rw [show l = e - j by omega] at ha; have hnz : π ^ j * (star π) ^ (e - j) ≠ 0 := mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπs_prime.ne_zero); exact ⟨j, Finset.mem_range.mpr (by omega), canonQ1_eq_of_inQ1_associated hnz hz.1 ha.symm⟩
private lemma q1Count_eq_chi4Sum_of_odd : ∀ m : ℕ, m % 2 = 1 → (q1Count m : ℤ) = chi4Sum m := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hodd; by_cases hm1 : m = 1
    · subst hm1; simp [q1Count_one, chi4Sum, chi4]
    · let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega); have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left fun h => by have : 2 ∣ m := h ▸ hpdvd; omega
      let e := m.factorization p; have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) hpdvd; let m' := m / p ^ e; have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm; have hcop : Nat.Coprime (p ^ e) m' := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left e
      have hm'_pos : 0 < m' := by
        by_contra h0; have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
        have hmpos : 0 < m := by omega
        rw [hm'0, mul_zero] at hm_eq; omega
      have hm'_lt : m' < m := by have := one_lt_pow₀ hp.one_lt (by omega : e ≠ 0); nlinarith
      have hm'_odd : m' % 2 = 1 := by
        have hpe_odd : p ^ e % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; simp
        have hmod : m % 2 = ((p ^ e % 2) * (m' % 2)) % 2 := by rw [hm_eq, Nat.mul_mod]
        rw [hpe_odd, one_mul] at hmod; omega
      rw [hm_eq, q1Count_mul (pow_pos hp.pos e) hm'_pos hcop, Nat.cast_mul, chi4Sum_mul hcop, ih m' hm'_lt hm'_odd]; congr 1; rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · exact q1Count_prime_pow_mod1 hp hp1 e
      · exact q1Count_prime_pow_mod3 hp hp3 e
private lemma coeff_psi_mul_phi_mod4_eq_q1Count (n : ℕ) : PowerSeries.coeff n (psiQ * phiNegQ2) % 4 = (q1Count (8 * n + 1) : ℤ) % 4 := by
  classical
  let S := (Finset.range (n + 1) ×ˢ Finset.Icc 1 (n + 1)).filter (fun p => p.1 * (p.1 + 1) / 2 + 2 * p.2 ^ 2 = n)
  have hA : PowerSeries.coeff n (psiQ * phiNegQ2) % 4 = ((if ∃ j : ℕ, j * (j + 1) / 2 = n then (1 : ℤ) else 0) + 2 * (S.card : ℤ)) % 4 := by
    rw [PowerSeries.coeff_mul, Finset.sum_int_mod]
    have hsplit : Finset.HasAntidiagonal.antidiagonal n = insert (n, 0) ((Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.2 ≠ 0)) := by ext p; simp only [mem_anti, Finset.mem_insert, Finset.mem_filter, Prod.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : (PowerSeries.coeff n psiQ * PowerSeries.coeff 0 phiNegQ2) % 4 = (if ∃ j : ℕ, j * (j + 1) / 2 = n then (1 : ℤ) else 0) % 4 := by simp [psiQ, phiNegQ2]
    have htail : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.2 ≠ 0), PowerSeries.coeff p.1 psiQ * PowerSeries.coeff p.2 phiNegQ2 % 4) % 4 = (2 * (S.card : ℤ)) % 4 := by
      have hterm : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.2 ≠ 0), (PowerSeries.coeff p.1 psiQ * PowerSeries.coeff p.2 phiNegQ2) % 4 = if (∃ j : ℕ, j * (j + 1) / 2 = p.1) ∧ (∃ k : ℕ, 1 ≤ k ∧ 2 * k ^ 2 = p.2) then (2 : ℤ) else 0 := fun p hp => by
        rw [Finset.mem_filter] at hp; simp only [psiQ, phiNegQ2, PowerSeries.coeff_mk, hp.2, ↓reduceIte]
        by_cases h1 : ∃ j : ℕ, j * (j + 1) / 2 = p.1
        · by_cases h2 : ∃ k : ℕ, 1 ≤ k ∧ 2 * k ^ 2 = p.2
          · simp only [h1, h2, and_self, ↓reduceIte, one_mul]; split_ifs <;> norm_num
          · simp [h1, h2]
        · simp [h1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 2; exact_mod_cast (Finset.card_bij (fun (p : ℕ × ℕ) _ => (p.1 * (p.1 + 1) / 2, 2 * p.2 ^ 2))
        (fun p hp => by
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp; rw [Finset.mem_filter, Finset.mem_filter, mem_anti]; have hk1 : 1 ≤ p.2 := hp.1.2.1; exact ⟨⟨hp.2, by nlinarith⟩, ⟨p.1, rfl⟩, ⟨p.2, hk1, rfl⟩⟩)
        (fun p₁ _ p₂ _ heq => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq; have := two_mul_tri p₁.1; have := two_mul_tri p₂.1; exact Prod.ext (by nlinarith) (by nlinarith))
        (fun q hq => by
          rw [Finset.mem_filter, Finset.mem_filter, mem_anti] at hq; rcases hq.2.1 with ⟨j, hj⟩; rcases hq.2.2 with ⟨k, hk1, hk⟩
          have : 2 * j ≤ j * (j + 1) := by have := Nat.le_mul_self j; linarith [show j * (j + 1) = j * j + j by ring]
          have htri := two_mul_tri j; exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hk1, by nlinarith⟩⟩, by rw [hj, hk]; exact hq.1.1⟩, Prod.ext hj hk⟩)).symm
    rw [Int.add_emod, h0, htail, Int.emod_emod, ← Int.add_emod]
  have hB : (q1Count (8 * n + 1) : ℤ) = (if ∃ j : ℕ, j * (j + 1) / 2 = n then (1 : ℤ) else 0) + 2 * (S.card : ℤ) := by
    unfold q1Count
    have hpart : q1Set (8 * n + 1) = (q1Set (8 * n + 1)).filter (fun z => z.im = 0) ∪
        ((q1Set (8 * n + 1)).filter (fun z => 0 < z.im ∧ z.re % 2 = 1) ∪
         (q1Set (8 * n + 1)).filter (fun z => 0 < z.im ∧ z.re % 2 = 0)) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hz => by
          have := (mem_q1Set.mp hz).1.2
          by_cases h0 : z.im = 0
          · exact Or.inl ⟨hz, h0⟩
          · by_cases h1 : z.re % 2 = 1
            · exact Or.inr (Or.inl ⟨hz, by omega, h1⟩)
            · exact Or.inr (Or.inr ⟨hz, by omega, by omega⟩),
        fun h => by rcases h with h | h | h <;> exact h.1⟩
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => by simp at h1 h2; rcases h2 with h | h <;> omega), Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => by simp at h1 h2; omega)]
    have hsq_card : (((q1Set (8 * n + 1)).filter (fun z => z.im = 0)).card : ℤ) = if ∃ j : ℕ, j * (j + 1) / 2 = n then (1 : ℤ) else 0 := by
      by_cases hex : ∃ j : ℕ, j * (j + 1) / 2 = n
      · rw [if_pos hex]; rcases hex with ⟨j, hj⟩; have htri := two_mul_tri j
        have hset : (q1Set (8 * n + 1)).filter (fun z => z.im = 0) = {⟨(2 * j + 1 : ℤ), 0⟩} := by
          ext z; rw [Finset.mem_filter, mem_q1Set, Finset.mem_singleton]
          refine ⟨fun ⟨⟨⟨hre, _⟩, hn⟩, him0⟩ => by
              simp [Zsqrtd.norm_def, him0] at hn; ext <;> [nlinarith; exact him0],
            fun h => h ▸ ⟨⟨⟨by dsimp; omega, le_rfl⟩, by
              have h1 : 8 * (j * (j + 1) / 2) + 1 = (2 * j + 1) * (2 * j + 1) := by linarith [htri, show (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 by ring]
              rw [← hj, h1]; simp [Zsqrtd.norm_def]⟩, rfl⟩⟩
        rw [hset, Finset.card_singleton]; rfl
      · rw [if_neg hex]
        have hset : (q1Set (8 * n + 1)).filter (fun z => z.im = 0) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
            rw [Finset.mem_filter, mem_q1Set] at hz
            have hnsq : z.re ^ 2 = (8 * n + 1 : ℤ) := by have := hz.1.2; simp [Zsqrtd.norm_def, hz.2] at this; linarith
            have hodd : z.re % 2 = 1 := by
              have hsq2 : (z.re ^ 2) % 2 = 1 := by rw [hnsq]; omega
              have hmod : (z.re ^ 2) % 2 = ((z.re % 2) * (z.re % 2)) % 2 := by rw [sq, Int.mul_emod]
              rcases (by omega : z.re % 2 = 0 ∨ z.re % 2 = 1) with h | h
              · rw [hsq2, h] at hmod; norm_num at hmod
              · exact h
            let j : ℕ := ((z.re - 1) / 2).toNat
            have hjre : z.re = 2 * (j : ℤ) + 1 := by have := hz.1.1.1; omega
            have htri := two_mul_tri j; apply hex; refine ⟨j, ?_⟩; rw [hjre] at hnsq; zify at htri ⊢; nlinarith
        rw [hset, Finset.card_empty]; rfl
    have hswap : ((q1Set (8 * n + 1)).filter (fun z => 0 < z.im ∧ z.re % 2 = 0)).card = ((q1Set (8 * n + 1)).filter (fun z => 0 < z.im ∧ z.re % 2 = 1)).card := Finset.card_bij (fun z _ => (⟨z.im, z.re⟩ : GaussianInt))
        (fun z hz => by
          rw [Finset.mem_filter, mem_q1Set] at hz ⊢
          have hnsq : z.re ^ 2 + z.im ^ 2 = (8 * n + 1 : ℤ) := by have := hz.1.2; simp [Zsqrtd.norm_def] at this; linarith
          have hre_ev : (z.re ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, hz.2.2]; norm_num
          have hsq2 : (z.im ^ 2) % 2 = 1 := by omega
          have hmod : (z.im ^ 2) % 2 = ((z.im % 2) * (z.im % 2)) % 2 := by rw [sq, Int.mul_emod]
          have him_odd : z.im % 2 = 1 := by
            rcases (by omega : z.im % 2 = 0 ∨ z.im % 2 = 1) with h | h
            · rw [hsq2, h] at hmod; norm_num at hmod
            · exact h
          exact ⟨⟨⟨hz.2.1, le_of_lt hz.1.1.1⟩, by simp only [Zsqrtd.norm_def]; dsimp; linarith⟩, hz.1.1.1, him_odd⟩)
        (fun _ _ _ _ heq => by ext <;> [exact congrArg Zsqrtd.im heq; exact congrArg Zsqrtd.re heq])
        (fun w hw => by
          rw [Finset.mem_filter, mem_q1Set] at hw
          have hnsq : w.re ^ 2 + w.im ^ 2 = (8 * n + 1 : ℤ) := by have := hw.1.2; simp [Zsqrtd.norm_def] at this; linarith
          have hre_odd : (w.re ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hw.2.2]; norm_num
          have hsq2 : (w.im ^ 2) % 2 = 0 := by omega
          have hmod : (w.im ^ 2) % 2 = ((w.im % 2) * (w.im % 2)) % 2 := by rw [sq, Int.mul_emod]
          have him_ev : w.im % 2 = 0 := by
            rcases (by omega : w.im % 2 = 0 ∨ w.im % 2 = 1) with h | h
            · exact h
            · rw [hsq2, h] at hmod; norm_num at hmod
          exact ⟨⟨w.im, w.re⟩, Finset.mem_filter.mpr ⟨mem_q1Set.mpr ⟨⟨hw.2.1, le_of_lt hw.1.1.1⟩,
            by simp only [Zsqrtd.norm_def]; dsimp; linarith⟩, hw.1.1.1, him_ev⟩, by cases w; rfl⟩)
    have hodd_card : ((q1Set (8 * n + 1)).filter (fun z => 0 < z.im ∧ z.re % 2 = 1)).card = S.card := by
      symm
      refine Finset.card_bij (fun p _ => (⟨2 * (p.1 : ℤ) + 1, 4 * (p.2 : ℤ)⟩ : GaussianInt))
        (fun p hp => by
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp; rw [Finset.mem_filter, mem_q1Set]; have htri := two_mul_tri p.1
          refine ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by simp only [Zsqrtd.norm_def]; dsimp; zify at htri hp; nlinarith [hp.2, htri]⟩, by dsimp; omega, by dsimp; omega⟩)
        (fun _ _ _ _ heq => by have h1 := congrArg Zsqrtd.re heq; have h2 := congrArg Zsqrtd.im heq; simp at h1 h2; ext <;> omega)
        (fun z hz => by
          rw [Finset.mem_filter, mem_q1Set] at hz
          have hnsq : z.re ^ 2 + z.im ^ 2 = (8 * n + 1 : ℤ) := by have := hz.1.2; simp [Zsqrtd.norm_def] at this; linarith
          let j : ℕ := ((z.re - 1) / 2).toNat
          have hjre : z.re = 2 * (j : ℤ) + 1 := by have := hz.1.1.1; have := hz.2.2; omega
          have htri := two_mul_tri j
          have hj8 : z.re ^ 2 % 8 = 1 := by
            have : (2 * (j : ℤ) + 1) ^ 2 = 8 * (j * (j + 1) / 2 : ℕ) + 1 := by zify at htri ⊢; nlinarith
            rw [hjre, this]; omega
          have him4 : 4 ∣ z.im := by
            rcases (by omega : z.im % 4 = 0 ∨ z.im % 4 = 1 ∨ z.im % 4 = 2 ∨ z.im % 4 = 3) with h | h | h | h
            · exact Int.dvd_of_emod_eq_zero h
            · exfalso
              have hsq4 : (z.im ^ 2) % 4 = 1 := by rw [sq, Int.mul_emod, h]; norm_num
              omega
            · exfalso
              have h2 : z.im = 4 * (z.im / 4) + 2 := by omega
              have hsq8 : z.im ^ 2 = 8 * (2 * (z.im / 4) ^ 2 + 2 * (z.im / 4)) + 4 := by
                conv_lhs => rw [h2]
                ring
              have hsq8m : (z.im ^ 2) % 8 = 4 := by rw [hsq8]; omega
              omega
            · exfalso
              have hsq4 : (z.im ^ 2) % 4 = 1 := by rw [sq, Int.mul_emod, h]; norm_num
              omega
          let k : ℕ := (z.im / 4).toNat
          have hkim : z.im = 4 * (k : ℤ) := by
            rcases him4 with ⟨t, ht⟩
            have htpos : 0 < t := by nlinarith [hz.2.1]
            dsimp only [k]; omega
          have heq_n : j * (j + 1) / 2 + 2 * k ^ 2 = n := by rw [hjre, hkim] at hnsq; zify at htri ⊢; nlinarith
          have hj2 : 2 * j ≤ j * (j + 1) := by have := Nat.le_mul_self j; linarith [show j * (j + 1) = j * j + j by ring]
          exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨by have := hz.2.1; omega, by nlinarith⟩⟩, heq_n⟩, by ext <;> [exact hjre.symm; exact hkim.symm]⟩)
    push_cast; rw [hsq_card, hswap, hodd_card]; ring
  rw [hA, hB]
private lemma chi4Sum_mod4_eq_sigma_mod4 (n : ℕ) : chi4Sum (8 * n + 1) % 4 = ((Audit.A2372.sigma (8 * n + 1) : ℤ) % 4) := by
  have hsig : Audit.A2372.sigma (8 * n + 1) = ∑ d ∈ (8 * n + 1).divisors, d := by
    unfold Audit.A2372.sigma
    have hnd : (((List.range (8 * n + 1)).map (· + 1)).filter fun d => (8 * n + 1) % d == 0).Nodup := List.Nodup.filter _ (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)
    rw [show (((List.range (8 * n + 1)).map (· + 1)).filter fun d => (8 * n + 1) % d == 0).sum = ∑ d ∈ (((List.range (8 * n + 1)).map (· + 1)).filter fun d => (8 * n + 1) % d == 0).toFinset, d by
      simpa using (List.sum_toFinset id hnd).symm]; congr 1; ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq, Nat.mem_divisors]
    exact ⟨fun ⟨⟨k, _, hk⟩, hmod⟩ => ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩, fun ⟨hdvd, _⟩ => ⟨⟨d - 1, by have := Nat.pos_of_dvd_of_pos hdvd (by omega); have := Nat.le_of_dvd (by omega) hdvd; omega,
        by have := Nat.pos_of_dvd_of_pos hdvd (by omega); omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩⟩
  rw [hsig, Nat.cast_sum]; unfold chi4Sum; rw [Finset.sum_int_mod]; conv_rhs => rw [Finset.sum_int_mod]
  congr 1; refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hdodd : d % 2 = 1 := by by_contra h; have : 2 ∣ 8 * n + 1 := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hdvd; omega
  unfold chi4; rw [if_neg (by omega)]; rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with h1 | h3
  · rw [if_pos h1]; have h1z : (d : ℤ) % 4 = 1 := by exact_mod_cast h1
    omega
  · rw [if_neg (by omega)]; have h3z : (d : ℤ) % 4 = 3 := by exact_mod_cast h3
    omega
theorem solution : Audit.A2372.claim_2 := by
  intro n
  have hint : ((Audit.A2372.second (2 * n) : ℤ) % 4) = ((Audit.A2372.sigma (8 * n + 1) : ℤ) % 4) := by rw [second_mod4_eq_psi_mul_phi n, coeff_psi_mul_phi_mod4_eq_q1Count n, q1Count_eq_chi4Sum_of_odd (8 * n + 1) (by omega), chi4Sum_mod4_eq_sigma_mod4 n]
  exact_mod_cast hint

end Sub.S6586
