import Mathlib
import Audit.A2717

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6270

open Audit.A2717

-- ============================================================
-- Section A: 2D Orientation Algebra, Convex Hulls, and Shear
-- ============================================================

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma orient_swap₂₃ (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by
  unfold orient; ring

private lemma orient_swap₁₂ (a b c : ℝ × ℝ) : orient b a c = -orient a b c := by
  unfold orient; ring

private lemma orient_cycle (a b c : ℝ × ℝ) : orient b c a = orient a b c := by
  unfold orient; ring

private lemma orient_self₁₂ (a b : ℝ × ℝ) : orient a a b = 0 := by
  unfold orient; ring

private lemma orient_self₂₃ (a b : ℝ × ℝ) : orient a b b = 0 := by
  unfold orient; ring

private lemma orient_self₁₃ (a b : ℝ × ℝ) : orient a b a = 0 := by
  unfold orient; ring

private lemma orient_affine_right (a b p q : ℝ × ℝ) (t : ℝ) :
    orient a b (t • p + (1 - t) • q) = t * orient a b p + (1 - t) * orient a b q := by
  unfold orient
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

private lemma orient_sum_4 (a b c p : ℝ × ℝ) :
    orient a b c = orient p b c + orient a p c + orient a b p := by
  unfold orient; ring

private lemma orient_plucker (a b c d e : ℝ × ℝ) :
    orient a b c * orient a d e - orient a b d * orient a c e + orient a b e * orient a c d = 0 := by
  unfold orient; ring

private lemma orient_ne_zero_of_genPos {P : Finset (ℝ × ℝ)} (hP : GenPos P)
    {a b c : ℝ × ℝ} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : orient a b c ≠ 0 := by
  intro h0
  apply hP a ha b hb c hc hab hbc hac
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  by_cases h1 : b.1 - a.1 = 0
  · by_cases h2 : b.2 - a.2 = 0
    · exfalso; apply hab; ext <;> linarith
    · refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(p.2 - a.2) / (b.2 - a.2), ?_⟩
        unfold orient at h0
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h0
        have hc1 : p.1 - a.1 = 0 := (mul_eq_zero.mp h0).resolve_left h2
        ext
        · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, vadd_eq_add, Prod.fst_add]
          rw [h1, mul_zero, zero_add]; linarith
        · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, vadd_eq_add, Prod.snd_add]
          field_simp [h2]
          ring
  · refine ⟨b - a, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_⟩
      unfold orient at h0
      ext
      · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, vadd_eq_add, Prod.fst_add]
        field_simp [h1]
        ring
      · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, vadd_eq_add, Prod.snd_add]
        field_simp [h1]
        nlinarith

private lemma convex_orient_nonneg (u v : ℝ × ℝ) :
    Convex ℝ {x : ℝ × ℝ | 0 ≤ orient u v x} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ orient u v (a • x + b • y)
  have hb' : b = 1 - a := by linarith
  rw [hb', orient_affine_right]
  have hx' : 0 ≤ orient u v x := hx
  have hy' : 0 ≤ orient u v y := hy
  nlinarith

private lemma not_mem_convexHull_of_orient_sep {T : Finset (ℝ × ℝ)} {u v p : ℝ × ℝ}
    (hp : orient u v p < 0) (hT : ∀ q ∈ T, 0 ≤ orient u v q) :
    p ∉ convexHull ℝ (T : Set (ℝ × ℝ)) := by
  intro hmem
  have hsub : convexHull ℝ (T : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | 0 ≤ orient u v x} :=
    convexHull_min (fun q hq => hT q (Finset.mem_coe.mp hq)) (convex_orient_nonneg u v)
  have hle : 0 ≤ orient u v p := hsub hmem
  linarith

private lemma not_mem_convexHull_of_orient_sep_pos {T : Finset (ℝ × ℝ)} {u v p : ℝ × ℝ}
    (hp : 0 < orient u v p) (hT : ∀ q ∈ T, orient u v q ≤ 0) :
    p ∉ convexHull ℝ (T : Set (ℝ × ℝ)) := by
  apply not_mem_convexHull_of_orient_sep (u := v) (v := u)
  · rw [orient_swap₁₂]; linarith
  · intro q hq; rw [orient_swap₁₂]; linarith [hT q hq]

private lemma mem_convexHull_triple_iff {a b c p : ℝ × ℝ} (habc : 0 < orient a b c) :
    p ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ↔
      0 ≤ orient p b c ∧ 0 ≤ orient a p c ∧ 0 ≤ orient a b p := by
  constructor
  · intro hmem
    refine ⟨?_, ?_, ?_⟩
    · have hsub : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ⊆ {x | 0 ≤ orient b c x} := by
        apply convexHull_min _ (convex_orient_nonneg b c)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hqa | hqb | hqc
        · rw [hqa]; change 0 ≤ orient b c a; rw [orient_cycle]; linarith
        · rw [hqb]; change 0 ≤ orient b c b; rw [orient_self₁₃]
        · rw [hqc]; change 0 ≤ orient b c c; rw [orient_self₂₃]
      have h1 : 0 ≤ orient b c p := hsub hmem
      rwa [orient_cycle] at h1
    · have hsub : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ⊆ {x | 0 ≤ orient c a x} := by
        apply convexHull_min _ (convex_orient_nonneg c a)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hqa | hqb | hqc
        · rw [hqa]; change 0 ≤ orient c a a; rw [orient_self₂₃]
        · rw [hqb]; change 0 ≤ orient c a b; rw [orient_cycle, orient_cycle]; linarith
        · rw [hqc]; change 0 ≤ orient c a c; rw [orient_self₁₃]
      have h1 : 0 ≤ orient c a p := hsub hmem
      rwa [orient_cycle, orient_cycle] at h1
    · have hsub : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ⊆ {x | 0 ≤ orient a b x} := by
        apply convexHull_min _ (convex_orient_nonneg a b)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hqa | hqb | hqc
        · rw [hqa]; change 0 ≤ orient a b a; rw [orient_self₁₃]
        · rw [hqb]; change 0 ≤ orient a b b; rw [orient_self₂₃]
        · rw [hqc]; change 0 ≤ orient a b c; linarith
      exact hsub hmem
  · rintro ⟨h1, h2, h3⟩
    set D := orient a b c
    set w1 := orient p b c / D
    set w2 := orient a p c / D
    set w3 := orient a b p / D
    have hw1 : 0 ≤ w1 := div_nonneg h1 habc.le
    have hw2 : 0 ≤ w2 := div_nonneg h2 habc.le
    have hw3 : 0 ≤ w3 := div_nonneg h3 habc.le
    have hDne : D ≠ 0 := ne_of_gt habc
    have hsum : w1 + w2 + w3 = 1 := by
      simp only [w1, w2, w3]
      rw [← add_div, ← add_div, ← orient_sum_4, div_self hDne]
    have hcomb : w1 • a + w2 • b + w3 • c = p := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, w1, w2, w3]
        field_simp [hDne]
        unfold D orient
        ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, w1, w2, w3]
        field_simp [hDne]
        unfold D orient
        ring
    rw [← hcomb]
    have hcvx := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    by_cases hw12 : w1 + w2 = 0
    · have hw1z : w1 = 0 := by linarith
      have hw2z : w2 = 0 := by linarith
      have hw3o : w3 = 1 := by linarith
      rw [hw1z, hw2z, hw3o, zero_smul, zero_smul, one_smul, add_zero, zero_add]
      exact hc
    · have hw12pos : 0 < w1 + w2 := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
      have hab_mem : (w1 / (w1 + w2)) • a + (w2 / (w1 + w2)) • b ∈
          convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        hcvx ha hb (div_nonneg hw1 hw12pos.le) (div_nonneg hw2 hw12pos.le)
          (by rw [← add_div, div_self hw12])
      have htot := hcvx hab_mem hc hw12pos.le hw3 (by linarith)
      convert htot using 1
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        field_simp [hw12]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [hw12]

private lemma not_mem_triple_of_same_side {p q r s : ℝ × ℝ}
    (hqr : orient q r s ≠ 0) (hsame : 0 < orient p q r * orient p q s) :
    p ∉ convexHull ℝ ({q, r, s} : Set (ℝ × ℝ)) := by
  intro hmem
  rcases lt_or_gt_of_ne hqr with hneg | hpos
  · have hpos' : 0 < orient q s r := by rw [orient_swap₂₃]; linarith
    have hmem' : p ∈ convexHull ℝ ({q, s, r} : Set (ℝ × ℝ)) := by
      convert hmem using 2; ext x; simp; tauto
    rw [mem_convexHull_triple_iff hpos'] at hmem'
    have h1 : 0 ≤ orient q p r := hmem'.2.1
    have h2 : 0 ≤ orient q s p := hmem'.2.2
    have h1' : orient p q r ≤ 0 := by rw [orient_swap₁₂]; linarith
    have h2' : 0 ≤ orient p q s := by
      have : orient q s p = orient p q s := by rw [orient_cycle, orient_cycle]
      linarith
    nlinarith
  · rw [mem_convexHull_triple_iff hpos] at hmem
    have h1 : 0 ≤ orient q p s := hmem.2.1
    have h2 : 0 ≤ orient q r p := hmem.2.2
    have h1' : orient p q s ≤ 0 := by rw [orient_swap₁₂]; linarith
    have h2' : 0 ≤ orient p q r := by
      have : orient q r p = orient p q r := by rw [orient_cycle, orient_cycle]
      linarith
    nlinarith

private lemma convexPos_four_iff {a b c d : ℝ × ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ConvexPos ({a, b, c, d} : Finset (ℝ × ℝ)) ↔
      a ∉ convexHull ℝ ({b, c, d} : Set (ℝ × ℝ)) ∧
      b ∉ convexHull ℝ ({a, c, d} : Set (ℝ × ℝ)) ∧
      c ∉ convexHull ℝ ({a, b, d} : Set (ℝ × ℝ)) ∧
      d ∉ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  have he1 : (({a, b, c, d} : Finset (ℝ × ℝ)).erase a : Set (ℝ × ℝ)) = {b, c, d} := by
    ext x; simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hac.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), had.symm⟩
  have he2 : (({a, b, c, d} : Finset (ℝ × ℝ)).erase b : Set (ℝ × ℝ)) = {a, c, d} := by
    ext x; simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbc.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hbd.symm⟩
  have he3 : (({a, b, c, d} : Finset (ℝ × ℝ)).erase c : Set (ℝ × ℝ)) = {a, b, d} := by
    ext x; simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hac⟩
      · exact ⟨Or.inr (Or.inl rfl), hbc⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hcd.symm⟩
  have he4 : (({a, b, c, d} : Finset (ℝ × ℝ)).erase d : Set (ℝ × ℝ)) = {a, b, c} := by
    ext x; simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, had⟩
      · exact ⟨Or.inr (Or.inl rfl), hbd⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hcd⟩
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← he1]; exact h a (by simp)
    · rw [← he2]; exact h b (by simp)
    · rw [← he3]; exact h c (by simp)
    · rw [← he4]; exact h d (by simp)
  · rintro ⟨ha, hb, hc, hd⟩ p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rwa [he1]
    · rwa [he2]
    · rwa [he3]
    · rwa [he4]

private lemma mem_triple_iff_sign {a b c x : ℝ × ℝ} (habc : orient a b c ≠ 0) :
    x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ↔
      (0 < orient a b c ∧ 0 ≤ orient x b c ∧ 0 ≤ orient a x c ∧ 0 ≤ orient a b x) ∨
      (orient a b c < 0 ∧ orient x b c ≤ 0 ∧ orient a x c ≤ 0 ∧ orient a b x ≤ 0) := by
  rcases lt_or_gt_of_ne habc with hneg | hpos
  · have hpos' : 0 < orient a c b := by rw [orient_swap₂₃]; linarith
    have hset : ({a, b, c} : Set (ℝ × ℝ)) = {a, c, b} := by ext z; simp; tauto
    rw [hset, mem_convexHull_triple_iff hpos']
    have e1 : orient x c b = -orient x b c := orient_swap₂₃ x b c
    have e2 : orient a x b = -orient a b x := orient_swap₂₃ a b x
    have e3 : orient a c x = -orient a x c := orient_swap₂₃ a x c
    constructor
    · intro ⟨h1, h2, h3⟩; right; refine ⟨hneg, by linarith, by linarith, by linarith⟩
    · rintro (⟨hp, _⟩ | ⟨_, h1, h2, h3⟩)
      · linarith
      · exact ⟨by linarith, by linarith, by linarith⟩
  · rw [mem_convexHull_triple_iff hpos]
    constructor
    · intro h; left; exact ⟨hpos, h⟩
    · rintro (⟨_, h⟩ | ⟨hn, _⟩)
      · exact h
      · linarith

private lemma convexPos_four_of_same_region {a b c x y : ℝ × ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x)
    (hay : a ≠ y) (hby : b ≠ y) (hcy : c ≠ y)
    (habc : orient a b c ≠ 0)
    (h1 : 0 < orient a b x * orient a b y)
    (h2 : 0 < orient b c x * orient b c y)
    (h3 : 0 < orient c a x * orient c a y)
    (hconv : ConvexPos ({a, b, c, x} : Finset (ℝ × ℝ))) :
    ConvexPos ({a, b, c, y} : Finset (ℝ × ℝ)) := by
  rw [convexPos_four_iff hab hac hax hbc hbx hcx] at hconv
  rw [convexPos_four_iff hab hac hay hbc hby hcy]
  have habx : orient a b x ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl 0 h1
  have hbcx : orient b c x ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl 0 h2
  have hcax : orient c a x ≠ 0 := fun h => by rw [h, zero_mul] at h3; exact lt_irrefl 0 h3
  have haby : orient a b y ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
  have hbcy : orient b c y ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl 0 h2
  have hcay : orient c a y ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact lt_irrefl 0 h3
  have hcy_a : orient b c y ≠ 0 := hbcy
  have hcy_b : orient a c y ≠ 0 := by rw [orient_swap₁₂]; exact neg_ne_zero.mpr hcay
  have hcy_c : orient a b y ≠ 0 := haby
  have hcx_a : orient b c x ≠ 0 := hbcx
  have hcx_b : orient a c x ≠ 0 := by rw [orient_swap₁₂]; exact neg_ne_zero.mpr hcax
  have hcx_c : orient a b x ≠ 0 := habx
  have sgn : ∀ u v : ℝ, 0 < u * v → (0 ≤ u ↔ 0 ≤ v) ∧ (u ≤ 0 ↔ v ≤ 0) := by
    intro u v huv; constructor <;> constructor <;> intro h <;> nlinarith
  have s1 := sgn _ _ h1
  have s2 := sgn _ _ h2
  have s3 := sgn _ _ h3
  have e_xb : orient x b c = orient b c x := (orient_cycle x b c).symm
  have e_yb : orient y b c = orient b c y := (orient_cycle y b c).symm
  have e_ax : orient a x c = orient c a x := by rw [orient_cycle, orient_cycle]
  have e_ay : orient a y c = orient c a y := by rw [orient_cycle, orient_cycle]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    apply hconv.1
    rw [mem_triple_iff_sign hcy_a] at hm
    rw [mem_triple_iff_sign hcx_a]
    have e1 : orient a c y = -orient c a y := orient_swap₁₂ c a y
    have e2 : orient a c x = -orient c a x := orient_swap₁₂ c a x
    have e3 : orient b a y = -orient a b y := orient_swap₁₂ a b y
    have e4 : orient b a x = -orient a b x := orient_swap₁₂ a b x
    have e5 : orient b c a = orient a b c := orient_cycle a b c
    rcases hm with ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩
    · left
      refine ⟨lt_of_le_of_ne (s2.1.mpr p1.le) hbcx.symm, ?_, ?_, ?_⟩
      · rw [e2]; rw [e1] at p2; have := s3.2.mpr (by linarith); linarith
      · rw [e4]; rw [e3] at p3; have := s1.2.mpr (by linarith); linarith
      · exact p4
    · right
      refine ⟨lt_of_le_of_ne (s2.2.mpr p1.le) hbcx, ?_, ?_, ?_⟩
      · rw [e2]; rw [e1] at p2; have := s3.1.mpr (by linarith); linarith
      · rw [e4]; rw [e3] at p3; have := s1.1.mpr (by linarith); linarith
      · exact p4
  · intro hm
    apply hconv.2.1
    rw [mem_triple_iff_sign hcy_b] at hm
    rw [mem_triple_iff_sign hcx_b]
    have e1 : orient a c y = -orient c a y := orient_swap₁₂ c a y
    have e2 : orient a c x = -orient c a x := orient_swap₁₂ c a x
    have e3 : orient b c y = orient b c y := rfl
    have e4 : orient a b y = orient a b y := rfl
    have e5 : orient a c b = -orient a b c := orient_swap₂₃ a b c
    rcases hm with ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩
    · left
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e2]; rw [e1] at p1; have := s3.2.mpr (by linarith); exact lt_of_le_of_ne (by linarith) (by intro h; apply hcax; linarith)
      · exact s2.1.mpr p2
      · exact s1.1.mpr p3
      · exact p4
    · right
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e2]; rw [e1] at p1; have := s3.1.mpr (by linarith); exact lt_of_le_of_ne (by linarith) (by intro h; apply hcax; linarith)
      · exact s2.2.mpr p2
      · exact s1.2.mpr p3
      · exact p4
  · intro hm
    apply hconv.2.2.1
    rw [mem_triple_iff_sign hcy_c] at hm
    rw [mem_triple_iff_sign hcx_c]
    have e1 : orient c b y = -orient b c y := orient_swap₁₂ b c y
    have e2 : orient c b x = -orient b c x := orient_swap₁₂ b c x
    have e3 : orient a c y = -orient c a y := orient_swap₁₂ c a y
    have e4 : orient a c x = -orient c a x := orient_swap₁₂ c a x
    rcases hm with ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩
    · left
      refine ⟨lt_of_le_of_ne (s1.1.mpr p1.le) habx.symm, ?_, ?_, ?_⟩
      · rw [e2]; rw [e1] at p2; have := s2.2.mpr (by linarith); linarith
      · rw [e4]; rw [e3] at p3; have := s3.2.mpr (by linarith); linarith
      · exact p4
    · right
      refine ⟨lt_of_le_of_ne (s1.2.mpr p1.le) habx, ?_, ?_, ?_⟩
      · rw [e2]; rw [e1] at p2; have := s2.1.mpr (by linarith); linarith
      · rw [e4]; rw [e3] at p3; have := s3.1.mpr (by linarith); linarith
      · exact p4
  · intro hm
    apply hconv.2.2.2
    rw [mem_triple_iff_sign habc] at hm
    rw [mem_triple_iff_sign habc]
    rw [e_yb, e_ay] at hm
    rw [e_xb, e_ax]
    rcases hm with ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩
    · left; exact ⟨p1, s2.1.mpr p2, s3.1.mpr p3, s1.1.mpr p4⟩
    · right; exact ⟨p1, s2.2.mpr p2, s3.2.mpr p3, s1.2.mpr p4⟩

private lemma convexPos_subset {X Y : Finset (ℝ × ℝ)} (hY : ConvexPos Y) (hXY : X ⊆ Y) :
    ConvexPos X := by
  intro p hp hmem
  apply hY p (hXY hp)
  have hsub : ((X.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      ((Y.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_erase] at hq ⊢
    exact ⟨hq.1, hXY hq.2⟩
  exact convexHull_mono hsub hmem

private lemma genPos_subset {X Y : Finset (ℝ × ℝ)} (hY : GenPos Y) (hXY : X ⊆ Y) :
    GenPos X :=
  fun a ha b hb c hc => hY a (hXY ha) b (hXY hb) c (hXY hc)

private def shearEquiv (t : ℝ) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + t * p.2, p.2)
  invFun p := (p.1 - t * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  linear :=
    { toFun := fun p => (p.1 + t * p.2, p.2)
      invFun := fun p => (p.1 - t * p.2, p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun p q => by ext <;> simp; ring
      map_smul' := fun r p => by ext <;> simp; ring }
  map_vadd' p v := by ext <;> simp; ring

private lemma orient_shear (t : ℝ) (a b c : ℝ × ℝ) :
    orient (shearEquiv t a) (shearEquiv t b) (shearEquiv t c) = orient a b c := by
  unfold orient shearEquiv
  simp only [AffineEquiv.coe_mk, Equiv.coe_fn_mk]
  ring

private lemma collinear_image_affineEquiv (f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) {a b c : ℝ × ℝ}
    (hcol : Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    Collinear ℝ ({f a, f b, f c} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
  rw [collinear_iff_of_mem (Set.mem_insert (f a) _)]
  obtain ⟨v, hv⟩ := hcol
  refine ⟨f.linear v, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hmem : f.symm p ∈ ({a, b, c} : Set (ℝ × ℝ)) := by
    rcases hp with rfl | rfl | rfl <;> simp
  obtain ⟨r, hr⟩ := hv (f.symm p) hmem
  refine ⟨r, ?_⟩
  have h1 := congrArg f hr
  rw [AffineEquiv.apply_symm_apply, f.map_vadd, LinearEquiv.map_smul] at h1
  exact h1

private lemma genPos_shear_iff (t : ℝ) (P : Finset (ℝ × ℝ)) :
    GenPos (P.image (shearEquiv t)) ↔ GenPos P := by
  constructor
  · intro h a ha b hb c hc hab hbc hac hcol
    exact h (shearEquiv t a) (Finset.mem_image_of_mem _ ha)
      (shearEquiv t b) (Finset.mem_image_of_mem _ hb)
      (shearEquiv t c) (Finset.mem_image_of_mem _ hc)
      ((shearEquiv t).injective.ne hab) ((shearEquiv t).injective.ne hbc)
      ((shearEquiv t).injective.ne hac)
      (collinear_image_affineEquiv (shearEquiv t) hcol)
  · intro h a' ha' b' hb' c' hc' hab' hbc' hac' hcol
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    apply h a ha b hb c hc (fun e => hab' (congrArg _ e))
      (fun e => hbc' (congrArg _ e)) (fun e => hac' (congrArg _ e))
    have h1 := collinear_image_affineEquiv (shearEquiv t).symm hcol
    simpa using h1

private lemma convexPos_shear_iff (t : ℝ) (X : Finset (ℝ × ℝ)) :
    ConvexPos (X.image (shearEquiv t)) ↔ ConvexPos X := by
  have himg : ∀ (S : Finset (ℝ × ℝ)) (p : ℝ × ℝ),
      shearEquiv t p ∈ convexHull ℝ ((S.image (shearEquiv t) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ↔
      p ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := by
    intro S p
    have hcoe : ((S.image (shearEquiv t) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
        (shearEquiv t).toAffineMap '' (S : Set (ℝ × ℝ)) := by
      ext x; simp
    rw [hcoe, ← AffineMap.image_convexHull]
    exact (shearEquiv t).injective.mem_set_image
  have herase : ∀ (p : ℝ × ℝ),
      (X.image (shearEquiv t)).erase (shearEquiv t p) = (X.erase p).image (shearEquiv t) := by
    intro p
    ext q
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, x, hx, rfl⟩
      exact ⟨x, ⟨fun h => hne (congrArg _ h), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
      exact ⟨(shearEquiv t).injective.ne hne, x, hx, rfl⟩
  constructor
  · intro h p hp hmem
    apply h (shearEquiv t p) (Finset.mem_image_of_mem _ hp)
    rw [herase, himg]
    exact hmem
  · intro h p' hp' hmem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    rw [herase, himg] at hmem
    exact h p hp hmem

private lemma exists_shear_xDistinct (P : Finset (ℝ × ℝ)) :
    ∃ t : ℝ, XDistinct (P.image (shearEquiv t)) := by
  set bad : Finset ℝ :=
    (P ×ˢ P).image (fun pq => if pq.1.2 = pq.2.2 then 0 else -(pq.1.1 - pq.2.1) / (pq.1.2 - pq.2.2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, ?_⟩
  intro a' ha' b' hb' hne hxeq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  have hab : a ≠ b := fun h => hne (congrArg _ h)
  have hx' : a.1 + t * a.2 = b.1 + t * b.2 := hxeq
  by_cases hy : a.2 = b.2
  · rw [hy] at hx'
    apply hab; ext <;> linarith
  · apply ht
    apply Finset.mem_image.mpr
    refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    simp only [hy, ↓reduceIte]
    have hsub : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr hy
    field_simp [hsub]
    linarith

-- ============================================================
-- Section B: Transitive 3-Colorings and Classical Erdos-Szekeres
-- ============================================================

private def IsTrans3 {N : ℕ} (c : Fin N → Fin N → Fin N → Bool) : Prop :=
  ∀ i1 i2 i3 i4 : Fin N, i1 < i2 → i2 < i3 → i3 < i4 →
    ∀ b : Bool, c i1 i2 i3 = b → c i2 i3 i4 = b → c i1 i2 i4 = b ∧ c i1 i3 i4 = b

private def IsMonoClique {N : ℕ} (c : Fin N → Fin N → Fin N → Bool) (b : Bool)
    (S : Finset (Fin N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → c x y z = b

private lemma isMonoClique_of_card_le_two {N : ℕ} {c : Fin N → Fin N → Fin N → Bool}
    {b : Bool} {S : Finset (Fin N)} (hS : S.card ≤ 2) : IsMonoClique c b S := by
  intro x hx y hy z hz hxy hyz
  exfalso
  have hsub : ({x, y, z} : Finset (Fin N)) ⊆ S := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt hyz]
    · simp [ne_of_lt hxy, ne_of_lt (lt_trans hxy hyz)]
  have := Finset.card_le_card hsub
  omega

private lemma monoClique_insert_max {N : ℕ} {c : Fin N → Fin N → Fin N → Bool}
    (hc : IsTrans3 c) {b : Bool} {S : Finset (Fin N)} (hS : IsMonoClique c b S)
    {w x y : Fin N} (hw : w ∈ S) (hx : x ∈ S)
    (hwx : w < x) (hxy : x < y)
    (hmax : ∀ u ∈ S, u ≤ x)
    (hsecond : ∀ u ∈ S, u < x → u ≤ w)
    (hwxy : c w x y = b) :
    IsMonoClique c b (insert y S) := by
  have h_uxy : ∀ u ∈ S, u < x → c u x y = b := by
    intro u hu hux
    rcases lt_or_eq_of_le (hsecond u hu hux) with huw | rfl
    · exact (hc u w x y huw hwx hxy b (hS u hu w hw x hx huw hwx) hwxy).2
    · exact hwxy
  intro p hp q hq r hr hpq hqr
  simp only [Finset.mem_insert] at hp hq hr
  rcases hr with rfl | hrS
  · rcases hq with rfl | hqS
    · exact absurd hqr (lt_irrefl _)
    · rcases hp with rfl | hpS
      · exact absurd (lt_trans hpq hqr) (lt_irrefl _)
      · rcases lt_or_eq_of_le (hmax q hqS) with hqx | rfl
        · exact (hc p q x r hpq hqx hxy b (hS p hpS q hqS x hx hpq hqx) (h_uxy q hqS hqx)).1
        · exact h_uxy p hpS hpq
  · have hrx : r ≤ x := hmax r hrS
    have hpy : p ≠ y := ne_of_lt (lt_of_lt_of_le (lt_trans hpq hqr) (le_trans hrx hxy.le) |>.trans_le le_rfl)
    have hqy : q ≠ y := ne_of_lt (lt_of_lt_of_le hqr hrx |>.trans hxy)
    rcases hp with rfl | hpS
    · exact absurd rfl hpy
    · rcases hq with rfl | hqS
      · exact absurd rfl hqy
      · exact hS p hpS q hqS r hrS hpq hqr

private lemma monoClique_insert_min {N : ℕ} {c : Fin N → Fin N → Fin N → Bool}
    (hc : IsTrans3 c) {b : Bool} {T : Finset (Fin N)} (hT : IsMonoClique c b T)
    {w x y : Fin N} (hx : x ∈ T) (hy : y ∈ T)
    (hwx : w < x) (hxy : x < y)
    (hmin : ∀ u ∈ T, x ≤ u)
    (hsecond : ∀ u ∈ T, x < u → y ≤ u)
    (hwxy : c w x y = b) :
    IsMonoClique c b (insert w T) := by
  have h_wxu : ∀ u ∈ T, x < u → c w x u = b := by
    intro u hu hxu
    rcases lt_or_eq_of_le (hsecond u hu hxu) with hyu | rfl
    · exact (hc w x y u hwx hxy hyu b hwxy (hT x hx y hy u hu hxy hyu)).1
    · exact hwxy
  intro p hp q hq r hr hpq hqr
  simp only [Finset.mem_insert] at hp hq hr
  rcases hp with rfl | hpT
  · rcases hq with rfl | hqT
    · exact absurd hpq (lt_irrefl _)
    · rcases hr with rfl | hrT
      · exact absurd (lt_trans hpq hqr) (lt_irrefl _)
      · rcases lt_or_eq_of_le (hmin q hqT) with hxq | rfl
        · exact (hc p x q r hwx hxq hqr b (h_wxu q hqT hxq) (hT x hx q hqT r hrT hxq hqr)).2
        · exact h_wxu r hrT hqr
  · have hxp : x ≤ p := hmin p hpT
    have hqw : q ≠ w := ne_of_gt (lt_trans hwx (lt_of_le_of_lt hxp hpq))
    have hrw : r ≠ w := ne_of_gt (lt_trans hwx (lt_of_le_of_lt hxp (lt_trans hpq hqr)))
    rcases hq with rfl | hqT
    · exact absurd rfl hqw
    · rcases hr with rfl | hrT
      · exact absurd rfl hrw
      · exact hT p hpT q hqT r hrT hpq hqr

private lemma transitive_ramsey_aux :
    ∀ s : ℕ, ∀ k l N : ℕ, k + l = s → 2 ≤ k → 2 ≤ l →
      (k + l - 4).choose (k - 2) < N →
      ∀ c : Fin N → Fin N → Fin N → Bool, IsTrans3 c →
      (∃ S : Finset (Fin N), S.card = k ∧ IsMonoClique c true S) ∨
      (∃ S : Finset (Fin N), S.card = l ∧ IsMonoClique c false S) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l N hkl hk hl hN c hc
    by_cases hk2 : k = 2
    · left
      subst hk2
      have hN2 : 2 ≤ (Finset.univ : Finset (Fin N)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; simp at hN; omega
      obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hN2
      exact ⟨S, hScard, isMonoClique_of_card_le_two (by omega)⟩
    · by_cases hl2 : l = 2
      · right
        subst hl2
        have hN2 : 2 ≤ (Finset.univ : Finset (Fin N)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have : (k + 2 - 4).choose (k - 2) = 1 := by
            rw [show k + 2 - 4 = k - 2 by omega, Nat.choose_self]
          omega
        obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hN2
        exact ⟨S, hScard, isMonoClique_of_card_le_two (by omega)⟩
      · have hk3 : 3 ≤ k := by omega
        have hl3 : 3 ≤ l := by omega
        classical
        set A : Finset (Fin N) := Finset.univ.filter (fun x =>
          ∃ S : Finset (Fin N), S.card = k - 1 ∧ x ∈ S ∧ (∀ u ∈ S, u ≤ x) ∧
            IsMonoClique c true S)
        set B : Finset (Fin N) := Finset.univ \ A
        have hAB : A.card + B.card = N := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
          change B.card + A.card = (Finset.univ : Finset (Fin N)).card at h1
          rw [Finset.card_univ, Fintype.card_fin] at h1
          omega
        have hpascal : (k + l - 4).choose (k - 2) =
            (k - 1 + l - 4).choose (k - 1 - 2) + (k + (l - 1) - 4).choose (k - 2) := by
          have e1 : k + l - 4 = (k + l - 5) + 1 := by omega
          have e2 : k - 2 = (k - 3) + 1 := by omega
          rw [e1, e2, Nat.choose_succ_succ]
          have e3 : k - 1 + l - 4 = k + l - 5 := by omega
          have e4 : k - 1 - 2 = k - 3 := by omega
          have e5 : k + (l - 1) - 4 = k + l - 5 := by omega
          rw [e3, e4, e5]
        by_cases hB : (k - 1 + l - 4).choose (k - 1 - 2) < B.card
        · let emb := B.orderEmbOfFin rfl
          let cB : Fin B.card → Fin B.card → Fin B.card → Bool :=
            fun i j m => c (emb i) (emb j) (emb m)
          have hcB : IsTrans3 cB := fun i1 i2 i3 i4 h12 h23 h34 b =>
            hc _ _ _ _ (emb.strictMono h12) (emb.strictMono h23) (emb.strictMono h34) b
          rcases ih (k - 1 + l) (by omega) (k - 1) l B.card rfl (by omega) hl hB cB hcB with
            ⟨S, hScard, hSmono⟩ | ⟨S, hScard, hSmono⟩
          · exfalso
            have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            set S' : Finset (Fin N) := S.image emb
            have hS'card : S'.card = k - 1 := by
              rw [Finset.card_image_of_injective _ emb.injective, hScard]
            have hS'ne : S'.Nonempty := hSne.image emb
            set xmax := S'.max' hS'ne
            have hxmax_mem : xmax ∈ S' := Finset.max'_mem S' hS'ne
            have hxmax_B : xmax ∈ B := by
              obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxmax_mem
              rw [← hi]
              exact Finset.orderEmbOfFin_mem B rfl i
            have hS'mono : IsMonoClique c true S' := by
              intro p hp q hq r hr hpq hqr
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
              exact hSmono i hi j hj m hm (emb.lt_iff_lt.mp hpq) (emb.lt_iff_lt.mp hqr)
            have hxmax_A : xmax ∈ A := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, S', hS'card, hxmax_mem,
                fun u hu => Finset.le_max' S' u hu, hS'mono⟩
            exact (Finset.mem_sdiff.mp hxmax_B).2 hxmax_A
          · right
            refine ⟨S.image emb, by rw [Finset.card_image_of_injective _ emb.injective, hScard], ?_⟩
            intro p hp q hq r hr hpq hqr
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
            exact hSmono i hi j hj m hm (emb.lt_iff_lt.mp hpq) (emb.lt_iff_lt.mp hqr)
        · have hA : (k + (l - 1) - 4).choose (k - 2) < A.card := by omega
          let emb := A.orderEmbOfFin rfl
          let cA : Fin A.card → Fin A.card → Fin A.card → Bool :=
            fun i j m => c (emb i) (emb j) (emb m)
          have hcA : IsTrans3 cA := fun i1 i2 i3 i4 h12 h23 h34 b =>
            hc _ _ _ _ (emb.strictMono h12) (emb.strictMono h23) (emb.strictMono h34) b
          rcases ih (k + (l - 1)) (by omega) k (l - 1) A.card rfl hk (by omega) hA cA hcA with
            ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
          · left
            refine ⟨S.image emb, by rw [Finset.card_image_of_injective _ emb.injective, hScard], ?_⟩
            intro p hp q hq r hr hpq hqr
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
            exact hSmono i hi j hj m hm (emb.lt_iff_lt.mp hpq) (emb.lt_iff_lt.mp hqr)
          · set T' : Finset (Fin N) := T.image emb
            have hT'card : T'.card = l - 1 := by
              rw [Finset.card_image_of_injective _ emb.injective, hTcard]
            have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
            have hT'mono : IsMonoClique c false T' := by
              intro p hp q hq r hr hpq hqr
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
              exact hTmono i hi j hj m hm (emb.lt_iff_lt.mp hpq) (emb.lt_iff_lt.mp hqr)
            set x := T'.min' hT'ne
            have hxT' : x ∈ T' := Finset.min'_mem T' hT'ne
            have hxA : x ∈ A := by
              obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxT'
              rw [← hi]
              exact Finset.orderEmbOfFin_mem A rfl i
            obtain ⟨-, S', hS'card, hxS', hS'max, hS'mono⟩ := Finset.mem_filter.mp hxA
            have hS'er_ne : (S'.erase x).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hxS']; omega
            set w := (S'.erase x).max' hS'er_ne
            have hw_er : w ∈ S'.erase x := Finset.max'_mem _ hS'er_ne
            have hwS' : w ∈ S' := Finset.mem_of_mem_erase hw_er
            have hwx : w < x := lt_of_le_of_ne (hS'max w hwS') (Finset.ne_of_mem_erase hw_er)
            have hS'sec : ∀ u ∈ S', u < x → u ≤ w := fun u hu hux =>
              Finset.le_max' _ u (Finset.mem_erase.mpr ⟨ne_of_lt hux, hu⟩)
            have hT'er_ne : (T'.erase x).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hxT']; omega
            set y := (T'.erase x).min' hT'er_ne
            have hy_er : y ∈ T'.erase x := Finset.min'_mem _ hT'er_ne
            have hyT' : y ∈ T' := Finset.mem_of_mem_erase hy_er
            have hxy : x < y := lt_of_le_of_ne (Finset.min'_le T' y hyT') (Ne.symm (Finset.ne_of_mem_erase hy_er))
            have hT'sec : ∀ u ∈ T', x < u → y ≤ u := fun u hu hxu =>
              Finset.min'_le _ u (Finset.mem_erase.mpr ⟨ne_of_gt hxu, hu⟩)
            cases hcol : c w x y
            · right
              have hw_notT' : w ∉ T' := fun hwT' =>
                not_lt_of_ge (Finset.min'_le T' w hwT') hwx
              refine ⟨insert w T', ?_, monoClique_insert_min hc hT'mono hxT' hyT' hwx hxy
                (fun u hu => Finset.min'_le T' u hu) hT'sec hcol⟩
              rw [Finset.card_insert_of_notMem hw_notT', hT'card]; omega
            · left
              have hy_notS' : y ∉ S' := fun hyS' =>
                not_lt_of_ge (hS'max y hyS') hxy
              refine ⟨insert y S', ?_, monoClique_insert_max hc hS'mono hwS' hxS' hwx hxy
                hS'max hS'sec hcol⟩
              rw [Finset.card_insert_of_notMem hy_notS', hS'card]; omega

private lemma transitive_ramsey {k l N : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hN : (k + l - 4).choose (k - 2) < N)
    (c : Fin N → Fin N → Fin N → Bool) (hc : IsTrans3 c) :
    (∃ S : Finset (Fin N), S.card = k ∧ IsMonoClique c true S) ∨
    (∃ S : Finset (Fin N), S.card = l ∧ IsMonoClique c false S) :=
  transitive_ramsey_aux (k + l) k l N rfl hk hl hN c hc

private lemma transColor_of_star_pos {N : ℕ} (base : ℝ × ℝ) (pts : Fin N → ℝ × ℝ)
    (hstar : ∀ i j : Fin N, i < j → 0 < orient base (pts i) (pts j))
    (hneq : ∀ i j m : Fin N, i < j → j < m → orient (pts i) (pts j) (pts m) ≠ 0) :
    IsTrans3 (fun i j m => decide (0 < orient (pts i) (pts j) (pts m))) := by
  intro i1 i2 i3 i4 h12 h23 h34 b h123 h234
  have h13 : i1 < i3 := lt_trans h12 h23
  have h14 : i1 < i4 := lt_trans h13 h34
  have h24 : i2 < i4 := lt_trans h23 h34
  have s12 : 0 < orient base (pts i1) (pts i2) := hstar i1 i2 h12
  have s13 : 0 < orient base (pts i1) (pts i3) := hstar i1 i3 h13
  have s23 : 0 < orient base (pts i2) (pts i3) := hstar i2 i3 h23
  have s24 : 0 < orient base (pts i2) (pts i4) := hstar i2 i4 h24
  have s34 : 0 < orient base (pts i3) (pts i4) := hstar i3 i4 h34
  have pl2 : orient (pts i1) (pts i2) (pts i3) * orient base (pts i2) (pts i4) +
      orient base (pts i1) (pts i2) * orient (pts i2) (pts i3) (pts i4) =
      orient (pts i1) (pts i2) (pts i4) * orient base (pts i2) (pts i3) := by
    unfold orient; ring
  have pl3 : orient (pts i1) (pts i2) (pts i3) * orient base (pts i3) (pts i4) +
      orient base (pts i1) (pts i3) * orient (pts i2) (pts i3) (pts i4) =
      orient (pts i1) (pts i3) (pts i4) * orient base (pts i2) (pts i3) := by
    unfold orient; ring
  cases b
  · simp only [decide_eq_false_iff_not, not_lt] at h123 h234 ⊢
    have h123' : orient (pts i1) (pts i2) (pts i3) < 0 := lt_of_le_of_ne h123 (hneq i1 i2 i3 h12 h23)
    have h234' : orient (pts i2) (pts i3) (pts i4) < 0 := lt_of_le_of_ne h234 (hneq i2 i3 i4 h23 h34)
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [decide_eq_true_eq] at h123 h234 ⊢
    exact ⟨by nlinarith, by nlinarith⟩

private lemma convexPos_four_of_orient_mono {p1 p2 p3 p4 : ℝ × ℝ}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hcheck : (0 < orient p1 p2 p3 ∧ 0 < orient p1 p2 p4 ∧ 0 < orient p1 p3 p4 ∧ 0 < orient p2 p3 p4) ∨
      (orient p1 p2 p3 < 0 ∧ orient p1 p2 p4 < 0 ∧ orient p1 p3 p4 < 0 ∧ orient p2 p3 p4 < 0)) :
    ConvexPos ({p1, p2, p3, p4} : Finset (ℝ × ℝ)) := by
  rw [convexPos_four_iff h12 h13 h14 h23 h24 h34]
  have hne_bcd : orient p2 p3 p4 ≠ 0 := by rcases hcheck with h | h <;> linarith
  have hne_acd : orient p1 p3 p4 ≠ 0 := by rcases hcheck with h | h <;> linarith
  have hne_abd : orient p1 p2 p4 ≠ 0 := by rcases hcheck with h | h <;> linarith
  have hne_abc : orient p1 p2 p3 ≠ 0 := by rcases hcheck with h | h <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_mem_triple_of_same_side hne_bcd (by rcases hcheck with ⟨a1, a2, _, _⟩ | ⟨a1, a2, _, _⟩ <;> nlinarith)
  · apply not_mem_triple_of_same_side hne_acd
    rw [orient_swap₁₂ p1 p2 p3, orient_swap₁₂ p1 p2 p4]
    rcases hcheck with ⟨a1, a2, _, _⟩ | ⟨a1, a2, _, _⟩ <;> nlinarith
  · have hset : ({p1, p2, p4} : Set (ℝ × ℝ)) = {p4, p1, p2} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have e1 : orient p3 p4 p1 = orient p1 p3 p4 := by unfold orient; ring
    have e2 : orient p3 p4 p2 = orient p2 p3 p4 := by unfold orient; ring
    have e3 : orient p4 p1 p2 = orient p1 p2 p4 := by unfold orient; ring
    apply not_mem_triple_of_same_side (by rw [e3]; exact hne_abd)
    rw [e1, e2]
    rcases hcheck with ⟨_, _, a3, a4⟩ | ⟨_, _, a3, a4⟩ <;> nlinarith
  · have hset : ({p1, p2, p3} : Set (ℝ × ℝ)) = {p3, p1, p2} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have e1 : orient p4 p3 p1 = -orient p1 p3 p4 := by unfold orient; ring
    have e2 : orient p4 p3 p2 = -orient p2 p3 p4 := by unfold orient; ring
    have e3 : orient p3 p1 p2 = orient p1 p2 p3 := by unfold orient; ring
    apply not_mem_triple_of_same_side (by rw [e3]; exact hne_abc)
    rw [e1, e2]
    rcases hcheck with ⟨_, _, a3, a4⟩ | ⟨_, _, a3, a4⟩ <;> nlinarith

private lemma convexPos_of_mono_orient {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hinj : Function.Injective pts)
    {S : Finset (Fin N)} (hgen : GenPos (S.image pts))
    (hmono : (∀ i ∈ S, ∀ j ∈ S, ∀ m ∈ S, i < j → j < m → 0 < orient (pts i) (pts j) (pts m)) ∨
             (∀ i ∈ S, ∀ j ∈ S, ∀ m ∈ S, i < j → j < m → orient (pts i) (pts j) (pts m) < 0)) :
    ConvexPos (S.image pts) := by
  apply prove_claim_2 _ hgen
  intro Q hQsub hQcard
  have hQsub' : ∃ T ⊆ S, T.card = 4 ∧ T.image pts = Q := by
    classical
    have himg : (S.filter (fun i => pts i ∈ Q)).image pts = Q := by
      ext p; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨-, hiQ⟩, rfl⟩; exact hiQ
      · intro hpQ
        obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (hQsub hpQ)
        exact ⟨i, ⟨hiS, hpQ⟩, rfl⟩
    refine ⟨S.filter (fun i => pts i ∈ Q), Finset.filter_subset _ _, ?_, himg⟩
    have hcard_eq : (S.filter (fun i => pts i ∈ Q)).card = Q.card := by
      rw [← Finset.card_image_of_injective _ hinj, himg]
    omega
  obtain ⟨T, hTS, hTcard, rfl⟩ := hQsub'
  let emb := T.orderEmbOfFin hTcard
  set a := emb 0; set b := emb 1; set c := emb 2; set d := emb 3
  have haT : a ∈ T := Finset.orderEmbOfFin_mem T hTcard 0
  have hbT : b ∈ T := Finset.orderEmbOfFin_mem T hTcard 1
  have hcT : c ∈ T := Finset.orderEmbOfFin_mem T hTcard 2
  have hdT : d ∈ T := Finset.orderEmbOfFin_mem T hTcard 3
  have hab : a < b := emb.strictMono (by decide)
  have hbc : b < c := emb.strictMono (by decide)
  have hcd : c < d := emb.strictMono (by decide)
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  have hTset : T = {a, b, c, d} := by
    ext x
    constructor
    · intro hx
      have hsub : ({a, b, c, d} : Finset (Fin N)) ⊆ T := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({a, b, c, d} : Finset (Fin N)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt hcd]
        · simp [ne_of_lt hbc, ne_of_lt hbd]
        · simp [ne_of_lt hab, ne_of_lt hac, ne_of_lt had]
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      rwa [heq]
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rw [hTset]
  simp only [Finset.image_insert, Finset.image_singleton]
  have hpab : pts a ≠ pts b := hinj.ne (ne_of_lt hab)
  have hpac : pts a ≠ pts c := hinj.ne (ne_of_lt hac)
  have hpad : pts a ≠ pts d := hinj.ne (ne_of_lt had)
  have hpbc : pts b ≠ pts c := hinj.ne (ne_of_lt hbc)
  have hpbd : pts b ≠ pts d := hinj.ne (ne_of_lt hbd)
  have hpcd : pts c ≠ pts d := hinj.ne (ne_of_lt hcd)
  apply convexPos_four_of_orient_mono hpab hpac hpad hpbc hpbd hpcd
  rcases hmono with hp | hn
  · left; exact ⟨hp a (hTS haT) b (hTS hbT) c (hTS hcT) hab hbc,
      hp a (hTS haT) b (hTS hbT) d (hTS hdT) hab hbd,
      hp a (hTS haT) c (hTS hcT) d (hTS hdT) hac hcd,
      hp b (hTS hbT) c (hTS hcT) d (hTS hdT) hbc hcd⟩
  · right; exact ⟨hn a (hTS haT) b (hTS hbT) c (hTS hcT) hab hbc,
      hn a (hTS haT) b (hTS hbT) d (hTS hdT) hab hbd,
      hn a (hTS haT) c (hTS hcT) d (hTS hdT) hac hcd,
      hn b (hTS hbT) c (hTS hcT) d (hTS hdT) hbc hcd⟩

private lemma exists_convex_of_four_pow {P : Finset (ℝ × ℝ)} {m : ℕ}
    (hgen : GenPos P) (hm : 2 ≤ m) (hcard : 4 ^ m ≤ P.card) :
    ∃ S ⊆ P, S.card = m ∧ ConvexPos S := by
  obtain ⟨t, ht⟩ := exists_shear_xDistinct P
  set P' := P.image (shearEquiv t)
  have hP'gen : GenPos P' := (genPos_shear_iff t P).mpr hgen
  have hP'card : P'.card = P.card := Finset.card_image_of_injective P (shearEquiv t).injective
  have hchoose : (m + m - 4).choose (m - 2) < P'.card := by
    have h1 : (m + m - 4).choose (m - 2) ≤ 2 ^ (m + m - 4) := prove_claim_6 _ _
    have h2 : 2 ^ (m + m - 4) < 4 ^ m := by
      have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  set xs : Finset ℝ := P'.image Prod.fst
  have hxs_inj : Set.InjOn Prod.fst (P' : Set (ℝ × ℝ)) := by
    intro a ha b hb hab
    by_contra hne
    exact ht a ha b hb hne hab
  have hxs_card : xs.card = P'.card := Finset.card_image_of_injOn hxs_inj
  let xemb := xs.orderEmbOfFin hxs_card
  have hpts_ex : ∀ i : Fin P'.card, ∃ p ∈ P', p.1 = xemb i := by
    intro i
    have hmem : xemb i ∈ xs := Finset.orderEmbOfFin_mem xs hxs_card i
    exact Finset.mem_image.mp hmem
  choose pts hpts_mem hpts_x using hpts_ex
  have hpts_xlt : ∀ i j : Fin P'.card, i < j → (pts i).1 < (pts j).1 := by
    intro i j hij; rw [hpts_x i, hpts_x j]; exact xemb.strictMono hij
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exfalso; have := hpts_xlt i j h; rw [hij] at this; exact lt_irrefl _ this
    · rfl
    · exfalso; have := hpts_xlt j i h; rw [hij] at this; exact lt_irrefl _ this
  let col : Fin P'.card → Fin P'.card → Fin P'.card → Bool :=
    fun i j r => decide (0 < orient (pts i) (pts j) (pts r))
  have hcol : IsTrans3 col := by
    intro i1 i2 i3 i4 h12 h23 h34 b h123 h234
    have h13 : i1 < i3 := lt_trans h12 h23
    have h14 : i1 < i4 := lt_trans h13 h34
    have h24 : i2 < i4 := lt_trans h23 h34
    have x12 : 0 < (pts i2).1 - (pts i1).1 := sub_pos.mpr (hpts_xlt i1 i2 h12)
    have x23 : 0 < (pts i3).1 - (pts i2).1 := sub_pos.mpr (hpts_xlt i2 i3 h23)
    have x34 : 0 < (pts i4).1 - (pts i3).1 := sub_pos.mpr (hpts_xlt i3 i4 h34)
    have id1 : orient (pts i1) (pts i2) (pts i3) * ((pts i4).1 - (pts i2).1) +
        orient (pts i2) (pts i3) (pts i4) * ((pts i2).1 - (pts i1).1) =
        orient (pts i1) (pts i2) (pts i4) * ((pts i3).1 - (pts i2).1) := by
      unfold orient; ring
    have id2 : orient (pts i1) (pts i2) (pts i3) * ((pts i4).1 - (pts i3).1) +
        orient (pts i2) (pts i3) (pts i4) * ((pts i3).1 - (pts i1).1) =
        orient (pts i1) (pts i3) (pts i4) * ((pts i3).1 - (pts i2).1) := by
      unfold orient; ring
    have hne123 : orient (pts i1) (pts i2) (pts i3) ≠ 0 :=
      orient_ne_zero_of_genPos hP'gen (hpts_mem i1) (hpts_mem i2) (hpts_mem i3)
        (hpts_inj.ne (ne_of_lt h12)) (hpts_inj.ne (ne_of_lt h23)) (hpts_inj.ne (ne_of_lt h13))
    have hne234 : orient (pts i2) (pts i3) (pts i4) ≠ 0 :=
      orient_ne_zero_of_genPos hP'gen (hpts_mem i2) (hpts_mem i3) (hpts_mem i4)
        (hpts_inj.ne (ne_of_lt h23)) (hpts_inj.ne (ne_of_lt h34)) (hpts_inj.ne (ne_of_lt h24))
    cases b
    · simp only [col, decide_eq_false_iff_not, not_lt] at h123 h234 ⊢
      have o1 : orient (pts i1) (pts i2) (pts i3) < 0 := lt_of_le_of_ne h123 hne123
      have o2 : orient (pts i2) (pts i3) (pts i4) < 0 := lt_of_le_of_ne h234 hne234
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [col, decide_eq_true_eq] at h123 h234 ⊢
      exact ⟨by nlinarith, by nlinarith⟩
  rcases transitive_ramsey hm hm hchoose col hcol with ⟨S, hScard, hSmono⟩ | ⟨S, hScard, hSmono⟩
  · have hSsub : S.image pts ⊆ P' := by
      intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact hpts_mem i
    have hSconv : ConvexPos (S.image pts) := by
      apply convexPos_of_mono_orient hpts_inj (genPos_subset hP'gen hSsub)
      left
      intro i hi j hj r hr hij hjr
      have := hSmono i hi j hj r hr hij hjr
      simpa [col] using this
    set S0 := (S.image pts).image (shearEquiv t).symm
    have hS0sub : S0 ⊆ P := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hSsub hq)
      simpa using hr
    have hS0card : S0.card = m := by
      rw [Finset.card_image_of_injective _ (shearEquiv t).symm.injective,
          Finset.card_image_of_injective _ hpts_inj, hScard]
    have hS0conv : ConvexPos S0 := by
      rw [← convexPos_shear_iff t S0]
      convert hSconv using 1
      ext p; simp [S0]
    exact ⟨S0, hS0sub, hS0card, hS0conv⟩
  · have hSsub : S.image pts ⊆ P' := by
      intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact hpts_mem i
    have hSconv : ConvexPos (S.image pts) := by
      apply convexPos_of_mono_orient hpts_inj (genPos_subset hP'gen hSsub)
      right
      intro i hi j hj r hr hij hjr
      have h1 := hSmono i hi j hj r hr hij hjr
      simp only [col, decide_eq_false_iff_not, not_lt] at h1
      have hne := orient_ne_zero_of_genPos hP'gen (hpts_mem i) (hpts_mem j) (hpts_mem r)
        (hpts_inj.ne (ne_of_lt hij)) (hpts_inj.ne (ne_of_lt hjr)) (hpts_inj.ne (ne_of_lt (lt_trans hij hjr)))
      exact lt_of_le_of_ne h1 hne
    set S0 := (S.image pts).image (shearEquiv t).symm
    have hS0sub : S0 ⊆ P := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hSsub hq)
      simpa using hr
    have hS0card : S0.card = m := by
      rw [Finset.card_image_of_injective _ (shearEquiv t).symm.injective,
          Finset.card_image_of_injective _ hpts_inj, hScard]
    have hS0conv : ConvexPos S0 := by
      rw [← convexPos_shear_iff t S0]
      convert hSconv using 1
      ext p; simp [S0]
    exact ⟨S0, hS0sub, hS0card, hS0conv⟩

-- ============================================================
-- Section C: Canonical Counterclockwise Ordering of Convex Polygons
-- ============================================================

private def lexLt (p q : ℝ × ℝ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private lemma lexLt_irrefl (p : ℝ × ℝ) : ¬ lexLt p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

private lemma lexLt_trans {p q r : ℝ × ℝ} (hpq : lexLt p q) (hqr : lexLt q r) : lexLt p r := by
  rcases hpq with h1 | ⟨e1, h1⟩ <;> rcases hqr with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

private lemma lexLt_total (p q : ℝ × ℝ) (hne : p ≠ q) : lexLt p q ∨ lexLt q p := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exfalso; exact hne (Prod.ext h h2)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

private lemma exists_unique_lexMin {Y : Finset (ℝ × ℝ)} (hY : Y.Nonempty) :
    ∃ y0 ∈ Y, ∀ p ∈ Y, p ≠ y0 → lexLt y0 p := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp at hY
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      intro p hp hne; simp at hp; exact absurd hp hne
    · obtain ⟨y0, hy0, hmin⟩ := ih hs
      have hay0 : a ≠ y0 := fun h => ha (h ▸ hy0)
      rcases lexLt_total a y0 hay0 with hlt | hlt
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro p hp hne
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact absurd rfl hne
        · by_cases hpy : p = y0
          · rwa [hpy]
          · exact lexLt_trans hlt (hmin p hps hpy)
      · refine ⟨y0, Finset.mem_insert_of_mem hy0, ?_⟩
        intro p hp hne
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact hlt
        · exact hmin p hps hne

private noncomputable def lexMinPt (Y : Finset (ℝ × ℝ)) : ℝ × ℝ :=
  if h : Y.Nonempty then Classical.choose (exists_unique_lexMin h) else (0, 0)

private lemma lexMinPt_mem {Y : Finset (ℝ × ℝ)} (hY : Y.Nonempty) : lexMinPt Y ∈ Y := by
  simp only [lexMinPt, hY, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_lexMin hY)).1

private lemma lexMinPt_lt {Y : Finset (ℝ × ℝ)} (hY : Y.Nonempty) {p : ℝ × ℝ}
    (hp : p ∈ Y) (hne : p ≠ lexMinPt Y) : lexLt (lexMinPt Y) p := by
  simp only [lexMinPt, hY, ↓reduceDIte] at hne ⊢
  exact (Classical.choose_spec (exists_unique_lexMin hY)).2 p hp hne

private lemma lexMinPt_eq_of_subset {X Y : Finset (ℝ × ℝ)} (hY : Y.Nonempty)
    (hXY : X ⊆ Y) (hmin : lexMinPt Y ∈ X) : lexMinPt X = lexMinPt Y := by
  have hX : X.Nonempty := ⟨lexMinPt Y, hmin⟩
  by_contra hne
  have h1 := lexMinPt_lt hX hmin (Ne.symm hne)
  have h2 := lexMinPt_lt hY (hXY (lexMinPt_mem hX)) hne
  exact lexLt_irrefl _ (lexLt_trans h1 h2)

private lemma orient_trans_of_lexLt {y0 p q r : ℝ × ℝ}
    (hp : lexLt y0 p) (hq : lexLt y0 q) (hr : lexLt y0 r)
    (hpq : 0 < orient y0 p q) (hqr : 0 < orient y0 q r) :
    0 < orient y0 p r := by
  unfold orient at hpq hqr ⊢
  rcases hq with hq1 | ⟨hq1, hq2⟩
  · have hqpos : 0 < q.1 - y0.1 := sub_pos.mpr hq1
    have id : (q.1 - y0.1) * ((p.1 - y0.1) * (r.2 - y0.2) - (p.2 - y0.2) * (r.1 - y0.1)) =
        (r.1 - y0.1) * ((p.1 - y0.1) * (q.2 - y0.2) - (p.2 - y0.2) * (q.1 - y0.1)) +
        (p.1 - y0.1) * ((q.1 - y0.1) * (r.2 - y0.2) - (q.2 - y0.2) * (r.1 - y0.1)) := by ring
    have hp1 : 0 ≤ p.1 - y0.1 := by rcases hp with h | ⟨h, _⟩ <;> linarith
    have hr1 : 0 ≤ r.1 - y0.1 := by rcases hr with h | ⟨h, _⟩ <;> linarith
    rcases eq_or_lt_of_le hp1 with hpz | hppos
    · rcases hp with h | ⟨_, hp2⟩
      · linarith
      · have : (p.1 - y0.1) * (q.2 - y0.2) - (p.2 - y0.2) * (q.1 - y0.1) =
            -(p.2 - y0.2) * (q.1 - y0.1) := by rw [← hpz]; ring
        nlinarith
    · nlinarith
  · have hq2pos : 0 < q.2 - y0.2 := sub_pos.mpr hq2
    have hq1z : q.1 - y0.1 = 0 := by linarith
    rw [hq1z] at hqr
    have hr1 : 0 ≤ r.1 - y0.1 := by rcases hr with h | ⟨h, _⟩ <;> linarith
    nlinarith

private lemma exists_sort_finset {α : Type*} [DecidableEq α] (lt : α → α → Prop)
    (_hirrefl : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htrich : ∀ a b, a ≠ b → lt a b ∨ lt b a) :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∃ e : Fin n ≃ S, ∀ i j : Fin n, i < j → lt (e i).1 (e j).1 := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    exact ⟨⟨fun i => Fin.elim0 i, fun x => absurd x.2 (Finset.notMem_empty _),
      fun i => Fin.elim0 i, fun x => absurd x.2 (Finset.notMem_empty _)⟩,
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hex_min : ∃ x ∈ S, ∀ y ∈ S, y ≠ x → lt x y := by
      clear ih hS
      induction S using Finset.induction_on with
      | empty => simp at hSne
      | insert a s ha ihs =>
        rcases s.eq_empty_or_nonempty with rfl | hs
        · refine ⟨a, Finset.mem_singleton_self a, fun y hy hne => ?_⟩
          simp at hy; exact absurd hy hne
        · obtain ⟨x, hx, hmin⟩ := ihs hs
          have hax : a ≠ x := fun h => ha (h ▸ hx)
          rcases htrich a x hax with h | h
          · refine ⟨a, Finset.mem_insert_self a s, fun y hy hne => ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hys
            · exact absurd rfl hne
            · by_cases hyx : y = x
              · rwa [hyx]
              · exact htrans a x y h (hmin y hys hyx)
          · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy hne => ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hys
            · exact h
            · exact hmin y hys hne
    obtain ⟨x, hxS, hxmin⟩ := hex_min
    have her_card : (S.erase x).card = n := by rw [Finset.card_erase_of_mem hxS, hS]; omega
    obtain ⟨e', he'⟩ := ih (S.erase x) her_card
    let toF : Fin (n + 1) → S := fun i =>
      if h : i.1 = 0 then ⟨x, hxS⟩
      else ⟨(e' ⟨i.1 - 1, by omega⟩).1, Finset.mem_of_mem_erase (e' ⟨i.1 - 1, by omega⟩).2⟩
    have htoF_inj : Function.Injective toF := by
      intro i j hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · exfalso; simp only [toF, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
        exact Finset.ne_of_mem_erase (e' ⟨j.1 - 1, by omega⟩).2 hij.symm
      · exfalso; simp only [toF, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
        exact Finset.ne_of_mem_erase (e' ⟨i.1 - 1, by omega⟩).2 hij
      · simp only [toF, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
        have h1 : e' ⟨i.1 - 1, by omega⟩ = e' ⟨j.1 - 1, by omega⟩ := Subtype.ext hij
        have h2 : i.1 - 1 = j.1 - 1 := congrArg Fin.val (e'.injective h1)
        exact Fin.ext (by omega)
    have hcard_eq : Fintype.card (Fin (n + 1)) = Fintype.card S := by
      rw [Fintype.card_fin, Fintype.card_coe, hS]
    let e : Fin (n + 1) ≃ S :=
      Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩)
    refine ⟨e, ?_⟩
    intro i j hij
    by_cases hi : i.1 = 0
    · have hj : j.1 ≠ 0 := by omega
      have hei : (e i).1 = x := by simp only [e, Equiv.ofBijective_apply, toF, hi, ↓reduceDIte]
      have hej : (e j).1 = (e' ⟨j.1 - 1, by omega⟩).1 := by simp only [e, Equiv.ofBijective_apply, toF, hj, ↓reduceDIte]
      rw [hei, hej]
      exact hxmin _ (Finset.mem_of_mem_erase (e' ⟨j.1 - 1, by omega⟩).2)
        (Finset.ne_of_mem_erase (e' ⟨j.1 - 1, by omega⟩).2)
    · have hj : j.1 ≠ 0 := by omega
      have hei : (e i).1 = (e' ⟨i.1 - 1, by omega⟩).1 := by simp only [e, Equiv.ofBijective_apply, toF, hi, ↓reduceDIte]
      have hej : (e j).1 = (e' ⟨j.1 - 1, by omega⟩).1 := by simp only [e, Equiv.ofBijective_apply, toF, hj, ↓reduceDIte]
      rw [hei, hej]
      exact he' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by simp only [Fin.mk_lt_mk]; omega)

private lemma exists_ccw_enum {Y : Finset (ℝ × ℝ)} {m : ℕ}
    (hgen : GenPos Y) (hconv : ConvexPos Y) (hcard : Y.card = m) (hm : 1 ≤ m) :
    ∃ e : Fin m ≃ Y,
      (e ⟨0, by omega⟩ : ℝ × ℝ) = lexMinPt Y ∧
      ∀ i j l : Fin m, i < j → j < l → orient (e i) (e j) (e l) > 0 := by
  classical
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  set y0 := lexMinPt Y
  have hy0 : y0 ∈ Y := lexMinPt_mem hYne
  set rest := Y.erase y0
  have hrest_card : rest.card = m - 1 := by rw [Finset.card_erase_of_mem hy0, hcard]
  let ltR : ℝ × ℝ → ℝ × ℝ → Prop := fun p q =>
    if hp : p ∈ rest then if hq : q ∈ rest then 0 < orient y0 p q else False else False
  have hltR_sub : ∀ p ∈ rest, ∀ q ∈ rest, ltR p q ↔ 0 < orient y0 p q := by
    intro p hp q hq; simp [ltR, hp, hq]
  have hex_rest : ∃ eRest : Fin (m - 1) ≃ rest,
      ∀ a b : Fin (m - 1), a < b → 0 < orient y0 (eRest a).1 (eRest b).1 := by
    let ltSub : rest → rest → Prop := fun p q => 0 < orient y0 p.1 q.1
    have hirrefl : ∀ p : rest, ¬ ltSub p p := fun p => by simp [ltSub, orient_self₂₃]
    have htrans : ∀ p q r : rest, ltSub p q → ltSub q r → ltSub p r := fun p q r hpq hqr =>
      orient_trans_of_lexLt
        (lexMinPt_lt hYne (Finset.mem_of_mem_erase p.2) (Finset.ne_of_mem_erase p.2))
        (lexMinPt_lt hYne (Finset.mem_of_mem_erase q.2) (Finset.ne_of_mem_erase q.2))
        (lexMinPt_lt hYne (Finset.mem_of_mem_erase r.2) (Finset.ne_of_mem_erase r.2))
        hpq hqr
    have htrich : ∀ p q : rest, p ≠ q → ltSub p q ∨ ltSub q p := by
      intro p q hpq
      have hne : orient y0 p.1 q.1 ≠ 0 :=
        orient_ne_zero_of_genPos hgen hy0 (Finset.mem_of_mem_erase p.2) (Finset.mem_of_mem_erase q.2)
          (Ne.symm (Finset.ne_of_mem_erase p.2)) (Subtype.coe_ne_coe.mpr hpq)
          (Ne.symm (Finset.ne_of_mem_erase q.2))
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · right; change 0 < orient y0 q.1 p.1; rw [orient_swap₂₃]; linarith
      · left; exact hpos
    have hcard_u : (Finset.univ : Finset rest).card = m - 1 := by
      rw [Finset.card_univ, Fintype.card_coe, hrest_card]
    obtain ⟨eU, heU⟩ := exists_sort_finset ltSub hirrefl htrans htrich (m - 1) Finset.univ hcard_u
    let eFinUniv : (Finset.univ : Finset rest) ≃ rest :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, Finset.mem_univ z⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨eU.trans eFinUniv, fun a b hab => heU a b hab⟩
  obtain ⟨eRest, heRest_lt⟩ := hex_rest
  let toFun : Fin m → Y := fun i =>
    if h : i.1 = 0 then ⟨y0, hy0⟩
    else
      let r := eRest ⟨i.1 - 1, by omega⟩
      ⟨r.1, Finset.mem_of_mem_erase r.2⟩
  have htoFun_inj : Function.Injective toFun := by
    intro i j hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [toFun, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      exact Finset.ne_of_mem_erase (eRest ⟨j.1 - 1, by omega⟩).2 hij.symm
    · exfalso
      simp only [toFun, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      exact Finset.ne_of_mem_erase (eRest ⟨i.1 - 1, by omega⟩).2 hij
    · simp only [toFun, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hsub : eRest ⟨i.1 - 1, by omega⟩ = eRest ⟨j.1 - 1, by omega⟩ := Subtype.ext hij
      have hfin := eRest.injective hsub
      have hval : i.1 - 1 = j.1 - 1 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (Fin m) = Fintype.card Y := by
    rw [Fintype.card_fin, Fintype.card_coe, hcard]
  let e : Fin m ≃ Y := Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨htoFun_inj, hcard_eq⟩)
  refine ⟨e, ?_, ?_⟩
  · simp [e, toFun]
  · intro i j l hij hjl
    by_cases hi : i.1 = 0
    · have hj : j.1 ≠ 0 := by omega
      have hl : l.1 ≠ 0 := by omega
      have hlt_rest : 0 < orient y0 (eRest ⟨j.1 - 1, by omega⟩).1 (eRest ⟨l.1 - 1, by omega⟩).1 :=
        heRest_lt ⟨j.1 - 1, by omega⟩ ⟨l.1 - 1, by omega⟩ (by simp only [Fin.mk_lt_mk]; omega)
      have hei : (e i).1 = y0 := by simp [e, toFun, hi]
      have hej : (e j).1 = (eRest ⟨j.1 - 1, by omega⟩).1 := by simp [e, toFun, hj]
      have hel : (e l).1 = (eRest ⟨l.1 - 1, by omega⟩).1 := by simp [e, toFun, hl]
      rw [hei, hej, hel]
      exact hlt_rest
    · have hj : j.1 ≠ 0 := by omega
      have hl : l.1 ≠ 0 := by omega
      have hei : (e i).1 = (eRest ⟨i.1 - 1, by omega⟩).1 := by simp [e, toFun, hi]
      have hej : (e j).1 = (eRest ⟨j.1 - 1, by omega⟩).1 := by simp [e, toFun, hj]
      have hel : (e l).1 = (eRest ⟨l.1 - 1, by omega⟩).1 := by simp [e, toFun, hl]
      have h0i : 0 < orient y0 (e i).1 (e j).1 := by
        rw [hei, hej]
        exact heRest_lt ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by simp only [Fin.mk_lt_mk]; omega)
      have h0j : 0 < orient y0 (e j).1 (e l).1 := by
        rw [hej, hel]
        exact heRest_lt ⟨j.1 - 1, by omega⟩ ⟨l.1 - 1, by omega⟩ (by simp only [Fin.mk_lt_mk]; omega)
      have h0il : 0 < orient y0 (e i).1 (e l).1 := by
        rw [hei, hel]
        exact heRest_lt ⟨i.1 - 1, by omega⟩ ⟨l.1 - 1, by omega⟩ (by simp only [Fin.mk_lt_mk]; omega)
      have hne : orient (e i).1 (e j).1 (e l).1 ≠ 0 :=
        orient_ne_zero_of_genPos hgen (e i).2 (e j).2 (e l).2
          (Subtype.coe_ne_coe.mpr (e.injective.ne (ne_of_lt hij)))
          (Subtype.coe_ne_coe.mpr (e.injective.ne (ne_of_lt hjl)))
          (Subtype.coe_ne_coe.mpr (e.injective.ne (ne_of_lt (lt_trans hij hjl))))
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exfalso
        have hmem_tri : (e j).1 ∈ convexHull ℝ ({y0, (e i).1, (e l).1} : Set (ℝ × ℝ)) := by
          rw [mem_convexHull_triple_iff h0il]
          refine ⟨?_, h0j.le, h0i.le⟩
          have : orient (e j).1 (e i).1 (e l).1 = -orient (e i).1 (e j).1 (e l).1 :=
            orient_swap₁₂ _ _ _
          linarith
        have hsub : ({y0, (e i).1, (e l).1} : Set (ℝ × ℝ)) ⊆ ((Y.erase (e j).1 : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          simp only [Finset.mem_coe, Finset.mem_erase]
          rcases hq with rfl | rfl | rfl
          · exact ⟨by
              have h0e : (e ⟨0, by omega⟩ : ℝ × ℝ) = y0 := by simp [e, toFun]
              rw [← h0e]
              have h0nej : (⟨0, by omega⟩ : Fin m) ≠ j := by
                intro h; have hv := congrArg Fin.val h; simp at hv; exact hj hv.symm
              exact Subtype.coe_ne_coe.mpr (e.injective.ne h0nej), hy0⟩
          · exact ⟨Subtype.coe_ne_coe.mpr (e.injective.ne (ne_of_lt hij)), (e i).2⟩
          · exact ⟨Subtype.coe_ne_coe.mpr (e.injective.ne (ne_of_gt hjl)), (e l).2⟩
        exact hconv (e j).1 (e j).2 (convexHull_mono hsub hmem_tri)
      · exact hpos

private lemma ccw_enum_unique {Y : Finset (ℝ × ℝ)} {m : ℕ}
    (e1 e2 : Fin m ≃ Y)
    (h10 : ∀ hm : 0 < m, (e1 ⟨0, hm⟩ : ℝ × ℝ) = lexMinPt Y)
    (h20 : ∀ hm : 0 < m, (e2 ⟨0, hm⟩ : ℝ × ℝ) = lexMinPt Y)
    (h1 : ∀ i j l : Fin m, i < j → j < l → orient (e1 i) (e1 j) (e1 l) > 0)
    (h2 : ∀ i j l : Fin m, i < j → j < l → orient (e2 i) (e2 j) (e2 l) > 0) :
    e1 = e2 := by
  by_cases hm : m = 0
  · subst hm; exact Equiv.ext fun i => Fin.elim0 i
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have h0 : e1 ⟨0, hmpos⟩ = e2 ⟨0, hmpos⟩ := Subtype.ext ((h10 hmpos).trans (h20 hmpos).symm)
    let f : Fin m ≃ Fin m := e1.trans e2.symm
    have hf0 : f ⟨0, hmpos⟩ = ⟨0, hmpos⟩ := by
      simp [f, h0]
    have hzero_le : ∀ x : Fin m, (⟨0, hmpos⟩ : Fin m) ≤ x := fun x => Nat.zero_le x.1
    have hf_mono : StrictMono f := by
      intro i j hij
      by_cases hi0 : i = ⟨0, hmpos⟩
      · subst hi0
        rw [hf0]
        have hne : f j ≠ ⟨0, hmpos⟩ := by
          intro h; exact ne_of_lt hij (f.injective (hf0.trans h.symm))
        exact lt_of_le_of_ne (hzero_le _) (Ne.symm hne)
      · have hi_pos : (⟨0, hmpos⟩ : Fin m) < i :=
          lt_of_le_of_ne (hzero_le _) (Ne.symm hi0)
        have hfi_pos : (⟨0, hmpos⟩ : Fin m) < f i := by
          have hne : f i ≠ ⟨0, hmpos⟩ := fun h => hi0 (f.injective (h.trans hf0.symm))
          exact lt_of_le_of_ne (hzero_le _) (Ne.symm hne)
        have hfj_pos : (⟨0, hmpos⟩ : Fin m) < f j := by
          have hne : f j ≠ ⟨0, hmpos⟩ := fun h =>
            ne_of_gt (lt_trans hi_pos hij) (f.injective (h.trans hf0.symm))
          exact lt_of_le_of_ne (hzero_le _) (Ne.symm hne)
        have ho1 : orient (e1 ⟨0, hmpos⟩) (e1 i) (e1 j) > 0 := h1 _ _ _ hi_pos hij
        have he1 : e2 (f i) = e1 i := by simp [f]
        have he2 : e2 (f j) = e1 j := by simp [f]
        rcases lt_trichotomy (f i) (f j) with hlt | heq | hgt
        · exact hlt
        · exact absurd (f.injective heq) (ne_of_lt hij)
        · exfalso
          have ho2 : orient (e2 ⟨0, hmpos⟩) (e2 (f j)) (e2 (f i)) > 0 := h2 _ _ _ hfj_pos hgt
          rw [← h0, he1, he2, orient_swap₂₃] at ho2
          linarith
    have hfid : ∀ i : Fin m, f i = i := by
      have hmono_le : ∀ k : ℕ, (hk : k < m) → k ≤ (f ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hk' : k < m := by omega
          have hlt : (f ⟨k, hk'⟩).1 < (f ⟨k + 1, hk⟩).1 :=
            hf_mono (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ by simp)
          have hle := ih hk'
          omega
      have hsymm_mono : StrictMono f.symm := by
        intro a b hab
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact ne_of_lt hab (f.symm.injective heq.symm)
        · have := hf_mono hlt
          simp at this
          exact not_lt_of_gt hab this
      have hsymm_le : ∀ k : ℕ, (hk : k < m) → k ≤ (f.symm ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hk' : k < m := by omega
          have hlt : (f.symm ⟨k, hk'⟩).1 < (f.symm ⟨k + 1, hk⟩).1 :=
            hsymm_mono (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ by simp)
          have hle := ih hk'
          omega
      intro i
      have h1' : i.1 ≤ (f i).1 := hmono_le i.1 i.2
      have h2' : (f i).1 ≤ (f.symm (f i)).1 := hsymm_le (f i).1 (f i).2
      simp at h2'
      exact Fin.ext (by omega)
    exact Equiv.ext fun i => by
      have hi : f i = i := hfid i
      have he := congrArg e2 hi
      simpa [f] using he

-- Cyclic order on ZMod k
private def CycLt {k : ℕ} [NeZero k] (a b c : ZMod k) : Prop :=
  0 < (b - a).val ∧ (b - a).val < (c - a).val

private lemma cycLt_rot {k : ℕ} [NeZero k] {a b c : ZMod k} (h : CycLt a b c) :
    CycLt b c a := by
  have hk : 0 < k := NeZero.pos k
  obtain ⟨h1, h2⟩ := h
  have hba_lt : (b - a).val < k := ZMod.val_lt _
  have hca_lt : (c - a).val < k := ZMod.val_lt _
  have hcb : (c - b).val = (c - a).val - (b - a).val := by
    have heq : (c - b : ZMod k) = (c - a) - (b - a) := by ring
    rw [heq]
    have hmod : ((c - a).val - (b - a).val : ℕ) < k := by omega
    have hcast : (((c - a).val - (b - a).val : ℕ) : ZMod k) = (c - a) - (b - a) := by
      rw [Nat.cast_sub (le_of_lt h2), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt hmod]
  have hab : (a - b).val = k - (b - a).val := by
    have heq : (a - b : ZMod k) = -(b - a) := by ring
    rw [heq]
    have hmod : k - (b - a).val < k := by omega
    have hcast : ((k - (b - a).val : ℕ) : ZMod k) = -(b - a) := by
      rw [Nat.cast_sub (le_of_lt hba_lt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [← hcast, ZMod.val_natCast_of_lt hmod]
  exact ⟨by omega, by omega⟩

private lemma orient_pos_of_cycLt {k : ℕ} [NeZero k] {x : ZMod k → ℝ × ℝ}
    (hccw : ∀ i j l : Fin k, i < j → j < l → 0 < orient (x (i.1 : ZMod k)) (x (j.1 : ZMod k)) (x (l.1 : ZMod k)))
    {a b c : ZMod k} (h : CycLt a b c) :
    0 < orient (x a) (x b) (x c) := by
  have hcast : ∀ z : ZMod k, ((z.val : ℕ) : ZMod k) = z := ZMod.natCast_zmod_val
  have hfin : ∀ u v w : ZMod k, u.val < v.val → v.val < w.val → 0 < orient (x u) (x v) (x w) := by
    intro u v w huv hvw
    have hu := ZMod.val_lt u; have hv := ZMod.val_lt v; have hw := ZMod.val_lt w
    have := hccw ⟨u.val, hu⟩ ⟨v.val, hv⟩ ⟨w.val, hw⟩ huv hvw
    simpa [hcast] using this
  have hval_sub : ∀ p q : ZMod k,
      (q - p).val = if p.val ≤ q.val then q.val - p.val else k + q.val - p.val := by
    intro p q
    have hp := ZMod.val_lt p; have hq := ZMod.val_lt q
    split_ifs with hpq
    · have hmod : q.val - p.val < k := by omega
      have hc : ((q.val - p.val : ℕ) : ZMod k) = q - p := by
        rw [Nat.cast_sub hpq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hc, ZMod.val_natCast_of_lt hmod]
    · have hmod : k + q.val - p.val < k := by omega
      have hc : ((k + q.val - p.val : ℕ) : ZMod k) = q - p := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hc, ZMod.val_natCast_of_lt hmod]
  have ha := ZMod.val_lt a; have hb := ZMod.val_lt b; have hc := ZMod.val_lt c
  obtain ⟨h1, h2⟩ := h
  rw [hval_sub a b] at h1 h2
  rw [hval_sub a c] at h2
  split_ifs at h1 h2 with hab hac
  · exact hfin a b c (by omega) (by omega)
  · rw [show orient (x a) (x b) (x c) = orient (x c) (x a) (x b) by unfold orient; ring]
    exact hfin c a b (by omega) (by omega)
  · omega
  · rw [show orient (x a) (x b) (x c) = orient (x b) (x c) (x a) by unfold orient; ring]
    exact hfin b c a (by omega) (by omega)

-- ============================================================
-- Section D: Spikes and Convex Clusterings (HMPT Theorem 2.3)
-- ============================================================

private def inSpike {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (p : ℝ × ℝ) : Prop :=
  orient (x i) (x (i + 1)) p < 0 ∧
  0 < orient (x (i - 1)) (x i) p ∧
  0 < orient (x (i + 1)) (x (i + 2)) p

private lemma line_param_of_orient_zero {u v q : ℝ × ℝ} (huv : u ≠ v) (h0 : orient u v q = 0) :
    ∃ s : ℝ, q = s • u + (1 - s) • v := by
  by_cases h1 : u.1 = v.1
  · have h2 : u.2 ≠ v.2 := fun h => huv (Prod.ext h1 h)
    have h2ne : u.2 - v.2 ≠ 0 := sub_ne_zero.mpr h2
    refine ⟨(q.2 - v.2) / (u.2 - v.2), ?_⟩
    unfold orient at h0
    have hq1 : q.1 = v.1 := by
      have : (v.1 - u.1) = 0 := by linarith
      rw [this, zero_mul, zero_sub, neg_eq_zero] at h0
      have hne : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr h2.symm
      have hqa : q.1 - u.1 = 0 := (mul_eq_zero.mp h0).resolve_left hne
      linarith
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      rw [h1, hq1]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp [h2ne]; ring
  · have h1ne : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr h1
    refine ⟨(q.1 - v.1) / (u.1 - v.1), ?_⟩
    unfold orient at h0
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      field_simp [h1ne]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp [h1ne]; nlinarith

private lemma cycLt_consecutive_three {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : ZMod k) :
    CycLt (i - 1) i (i + 1) ∧ CycLt i (i + 1) (i + 2) ∧
    CycLt (i - 1) i (i + 2) ∧ CycLt (i - 1) (i + 1) (i + 2) := by
  have h1 : ((1 : ℕ) : ZMod k).val = 1 := ZMod.val_natCast_of_lt (by omega)
  have h2 : ((2 : ℕ) : ZMod k).val = 2 := ZMod.val_natCast_of_lt (by omega)
  have h3 : ((3 : ℕ) : ZMod k).val = 3 := ZMod.val_natCast_of_lt (by omega)
  have e1 : (i - (i - 1) : ZMod k) = ((1 : ℕ) : ZMod k) := by push_cast; ring
  have e2 : ((i + 1) - (i - 1) : ZMod k) = ((2 : ℕ) : ZMod k) := by push_cast; ring
  have e3 : ((i + 2) - (i - 1) : ZMod k) = ((3 : ℕ) : ZMod k) := by push_cast; ring
  have e4 : ((i + 1) - i : ZMod k) = ((1 : ℕ) : ZMod k) := by push_cast; ring
  have e5 : ((i + 2) - i : ZMod k) = ((2 : ℕ) : ZMod k) := by push_cast; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e1, h1]; omega
  · rw [e1, e2, h1, h2]; omega
  · rw [e4, h1]; omega
  · rw [e4, e5, h1, h2]; omega
  · rw [e1, h1]; omega
  · rw [e1, e3, h1, h3]; omega
  · rw [e2, h2]; omega
  · rw [e2, e3, h2, h3]; omega

private lemma cycLt_edge_other {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i j : ZMod k)
    (hj1 : j ≠ i) (hj2 : j ≠ i + 1) : CycLt i (i + 1) j := by
  have h1 : ((i + 1) - i : ZMod k).val = 1 := by
    have e : ((i + 1) - i : ZMod k) = ((1 : ℕ) : ZMod k) := by push_cast; ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
  have hj0 : (j - i).val ≠ 0 := by
    intro h
    have : j - i = 0 := (ZMod.val_eq_zero _).mp h
    exact hj1 (sub_eq_zero.mp this)
  have hj1' : (j - i).val ≠ 1 := by
    intro h
    have hc : (((j - i).val : ℕ) : ZMod k) = ((1 : ℕ) : ZMod k) := by rw [h]
    rw [ZMod.natCast_zmod_val, Nat.cast_one] at hc
    exact hj2 (by linear_combination hc)
  exact ⟨by omega, by omega⟩

private lemma cross_open_seg_of_spike {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p z : ℝ × ℝ} (hp : inSpike x i p)
    (hz1 : 0 < orient (x i) (x (i + 1)) z)
    (hz2 : 0 ≤ orient (x (i - 1)) (x i) z)
    (hz3 : 0 ≤ orient (x (i + 1)) (x (i + 2)) z) :
    ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      t • p + (1 - t) • z = s • x i + (1 - s) • x (i + 1) := by
  have hcon := cycLt_consecutive_three hk i
  have ho1 : 0 < orient (x (i - 1)) (x i) (x (i + 1)) := hcyc _ _ _ hcon.1
  have ho2 : 0 < orient (x (i + 1)) (x (i + 2)) (x i) := by
    rw [orient_cycle]; exact hcyc _ _ _ hcon.2.1
  have huv : x i ≠ x (i + 1) := by
    intro h; rw [h, orient_self₂₃] at ho1; exact lt_irrefl 0 ho1
  set D := orient (x i) (x (i + 1)) z - orient (x i) (x (i + 1)) p
  have hD : 0 < D := by linarith [hp.1]
  set t := orient (x i) (x (i + 1)) z / D
  have ht0 : 0 < t := div_pos hz1 hD
  have ht1 : t < 1 := by rw [div_lt_one hD]; linarith [hp.1]
  set q := t • p + (1 - t) • z
  have hq0 : orient (x i) (x (i + 1)) q = 0 := by
    rw [orient_affine_right]
    have hDne : D ≠ 0 := ne_of_gt hD
    simp only [t]; field_simp [hDne]; unfold D; ring
  obtain ⟨s, hs⟩ := line_param_of_orient_zero huv hq0
  have hqa : 0 < orient (x (i - 1)) (x i) q := by
    rw [orient_affine_right]; nlinarith [hp.2.1]
  have hqb : 0 < orient (x (i + 1)) (x (i + 2)) q := by
    rw [orient_affine_right]; nlinarith [hp.2.2]
  have hqa' : orient (x (i - 1)) (x i) q = (1 - s) * orient (x (i - 1)) (x i) (x (i + 1)) := by
    rw [hs, orient_affine_right, orient_self₂₃, mul_zero, zero_add]
  have hqb' : orient (x (i + 1)) (x (i + 2)) q = s * orient (x (i + 1)) (x (i + 2)) (x i) := by
    rw [hs, orient_affine_right, orient_self₁₃, mul_zero, add_zero]
  have hs1 : s < 1 := by nlinarith
  have hs0 : 0 < s := by nlinarith
  exact ⟨t, s, ht0, ht1, hs0, hs1, hs⟩

private lemma orient_edge_nonneg_vertex {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    (i m : ZMod k) : 0 ≤ orient (x i) (x (i + 1)) (x m) := by
  by_cases h1 : m = i
  · rw [h1, orient_self₁₃]
  · by_cases h2 : m = i + 1
    · rw [h2, orient_self₂₃]
    · exact (hcyc _ _ _ (cycLt_edge_other hk i m h1 h2)).le

private lemma orient_edge_pos_of_inSpike_ne {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i j : ZMod k} {p : ℝ × ℝ} (hp : inSpike x i p) (hij : j ≠ i) :
    0 < orient (x j) (x (j + 1)) p := by
  by_cases h1 : j = i - 1
  · subst h1; simpa using hp.2.1
  · by_cases h2 : j = i + 1
    · subst h2; rw [show (i + 1) + 1 = i + 2 by ring]; exact hp.2.2
    · have hj_ne1 : j ≠ i := hij
      have hj_ne2 : j ≠ i + 1 := h2
      have hzj : 0 < orient (x i) (x (i + 1)) (x j) :=
        hcyc _ _ _ (cycLt_edge_other hk i j hj_ne1 hj_ne2)
      have hz2 : 0 ≤ orient (x (i - 1)) (x i) (x j) := by
        simpa [sub_add_cancel] using orient_edge_nonneg_vertex hk hcyc (i - 1) j
      have hz3 : 0 ≤ orient (x (i + 1)) (x (i + 2)) (x j) := by
        rw [show i + 2 = (i + 1) + 1 by ring]
        exact orient_edge_nonneg_vertex hk hcyc (i + 1) j
      obtain ⟨t, s, ht0, ht1, hs0, hs1, hq⟩ := cross_open_seg_of_spike hk hcyc hp hzj hz2 hz3
      have hi_ne_j : i ≠ j := hij.symm
      have hi_ne_j1 : i ≠ j + 1 := fun h => h1 (by linear_combination -h)
      have hi1_ne_j : i + 1 ≠ j := fun h => h2 h.symm
      have hi1_ne_j1 : i + 1 ≠ j + 1 := fun h => hij (by linear_combination -h)
      have ho_i : 0 < orient (x j) (x (j + 1)) (x i) :=
        hcyc _ _ _ (cycLt_edge_other hk j i hi_ne_j hi_ne_j1)
      have ho_i1 : 0 < orient (x j) (x (j + 1)) (x (i + 1)) :=
        hcyc _ _ _ (cycLt_edge_other hk j (i + 1) hi1_ne_j hi1_ne_j1)
      have hcomb := congrArg (orient (x j) (x (j + 1))) hq
      rw [orient_affine_right, orient_affine_right, orient_self₁₃, mul_zero, add_zero] at hcomb
      nlinarith

private lemma inSpike_unique {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i j : ZMod k} {p : ℝ × ℝ} (hi : inSpike x i p) (hj : inSpike x j p) : i = j := by
  by_contra hne
  have h1 := orient_edge_pos_of_inSpike_ne hk hcyc hi (Ne.symm hne)
  linarith [hj.1]

private lemma inSpike_not_vertex {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i m : ZMod k} : ¬ inSpike x i (x m) := by
  intro hp
  have hge := orient_edge_nonneg_vertex hk hcyc i m
  linarith [hp.1]

private lemma orient_base_pos_of_inSpike {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p : ℝ × ℝ} (hp : inSpike x i p) :
    0 < orient (x (i + 2)) (x (i - 1)) p := by
  have hcon := cycLt_consecutive_three hk i
  have hz1 : 0 < orient (x i) (x (i + 1)) (x (i + 2)) := hcyc _ _ _ hcon.2.1
  have hz2 : 0 ≤ orient (x (i - 1)) (x i) (x (i + 2)) := by
    simpa [sub_add_cancel] using orient_edge_nonneg_vertex hk hcyc (i - 1) (i + 2)
  have hz3 : 0 ≤ orient (x (i + 1)) (x (i + 2)) (x (i + 2)) := by rw [orient_self₂₃]
  obtain ⟨t, s, ht0, ht1, hs0, hs1, hq⟩ := cross_open_seg_of_spike hk hcyc hp hz1 hz2 hz3
  have ho_i : 0 < orient (x (i + 2)) (x (i - 1)) (x i) := by
    rw [show orient (x (i + 2)) (x (i - 1)) (x i) = orient (x (i - 1)) (x i) (x (i + 2)) by unfold orient; ring]
    exact hcyc _ _ _ hcon.2.2.1
  have ho_i1 : 0 < orient (x (i + 2)) (x (i - 1)) (x (i + 1)) := by
    rw [show orient (x (i + 2)) (x (i - 1)) (x (i + 1)) = orient (x (i - 1)) (x (i + 1)) (x (i + 2)) by unfold orient; ring]
    exact hcyc _ _ _ hcon.2.2.2
  have hcomb := congrArg (orient (x (i + 2)) (x (i - 1))) hq
  rw [orient_affine_right, orient_affine_right, orient_self₁₃, mul_zero, add_zero] at hcomb
  nlinarith

private lemma cycLt_far_between {k : ℕ} [NeZero k] (hk : 6 ≤ k) {i m : ZMod k}
    (h1 : m ≠ i - 1) (h2 : m ≠ i) (h3 : m ≠ i + 1) (h4 : m ≠ i + 2) :
    CycLt (i + 2) m (i - 1) := by
  have hval_sub : ∀ d : ℕ, d < k → (((d : ℕ) : ZMod k)).val = d := fun d hd => ZMod.val_natCast_of_lt hd
  set d := (m - i).val
  have hd_lt : d < k := ZMod.val_lt _
  have hd0 : d ≠ 0 := fun h => h2 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
  have hd1 : d ≠ 1 := fun h => h3 (by
    have hc : ((d : ℕ) : ZMod k) = 1 := by rw [h]; simp
    rw [ZMod.natCast_zmod_val] at hc; linear_combination hc)
  have hd2 : d ≠ 2 := fun h => h4 (by
    have hc : ((d : ℕ) : ZMod k) = 2 := by rw [h]; simp
    rw [ZMod.natCast_zmod_val] at hc; linear_combination hc)
  have hdk1 : d ≠ k - 1 := fun h => h1 (by
    have hc : ((d : ℕ) : ZMod k) = ((k - 1 : ℕ) : ZMod k) := by rw [h]
    rw [ZMod.natCast_zmod_val, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub] at hc
    linear_combination hc)
  have hd_range : 3 ≤ d ∧ d ≤ k - 2 := by omega
  have hmi2 : (m - (i + 2)).val = d - 2 := by
    have heq : m - (i + 2) = ((d - 2 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; push_cast; ring
    rw [heq, hval_sub (d - 2) (by omega)]
  have hi1i2 : ((i - 1) - (i + 2)).val = k - 3 := by
    have heq : (i - 1) - (i + 2) = ((k - 3 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    rw [heq, hval_sub (k - 3) (by omega)]
  exact ⟨by omega, by omega⟩

private lemma orient_base_neg_of_inSpike_far {k : ℕ} [NeZero k] (hk : 6 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i j : ZMod k} {p : ℝ × ℝ} (hp : inSpike x j p)
    (hj1 : j ≠ i - 1) (hj2 : j ≠ i) (hj3 : j ≠ i + 1) :
    orient (x (i + 2)) (x (i - 1)) p < 0 := by
  have hk4 : 4 ≤ k := by omega
  have hbase_le : ∀ m : ZMod k, m ≠ i → m ≠ i + 1 → orient (x (i + 2)) (x (i - 1)) (x m) ≤ 0 := by
    intro m hm1 hm2
    by_cases hm3 : m = i - 1
    · rw [hm3, orient_self₂₃]
    · by_cases hm4 : m = i + 2
      · rw [hm4, orient_self₁₃]
      · have hc := hcyc _ _ _ (cycLt_far_between hk hm3 hm1 hm2 hm4)
        rw [orient_swap₂₃]; linarith
  by_cases hj4 : j = i + 2
  · subst hj4
    have hne1 : i - 1 ≠ i + 2 := by
      intro h
      have h3 : ((3 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination -h
      have := congrArg ZMod.val h3
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have hne2 : i - 1 ≠ (i + 2) + 1 := by
      intro h
      have h4 : ((4 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination -h
      have := congrArg ZMod.val h4
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have hz1 : 0 < orient (x (i + 2)) (x ((i + 2) + 1)) (x (i - 1)) :=
      hcyc _ _ _ (cycLt_edge_other hk4 (i + 2) (i - 1) hne1 hne2)
    have hz2 : 0 ≤ orient (x ((i + 2) - 1)) (x (i + 2)) (x (i - 1)) := by
      simpa [sub_add_cancel] using orient_edge_nonneg_vertex hk4 hcyc ((i + 2) - 1) (i - 1)
    have hz3 : 0 ≤ orient (x ((i + 2) + 1)) (x ((i + 2) + 2)) (x (i - 1)) := by
      rw [show (i + 2) + 2 = ((i + 2) + 1) + 1 by ring]
      exact orient_edge_nonneg_vertex hk4 hcyc ((i + 2) + 1) (i - 1)
    obtain ⟨t, s, ht0, ht1, hs0, hs1, hq⟩ := cross_open_seg_of_spike hk4 hcyc hp hz1 hz2 hz3
    have h3ne1 : (i + 2) + 1 ≠ i - 1 := hne2.symm
    have h3ne2 : (i + 2) + 1 ≠ i := by
      intro h
      have h3 : ((3 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination h
      have := congrArg ZMod.val h3
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have h3ne3 : (i + 2) + 1 ≠ i + 1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination h
      have := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have h3ne4 : (i + 2) + 1 ≠ i + 2 := by
      intro h
      have h1 : ((1 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination h
      have := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have ho_neg : orient (x (i + 2)) (x (i - 1)) (x ((i + 2) + 1)) < 0 := by
      have hc := hcyc _ _ _ (cycLt_far_between hk h3ne1 h3ne2 h3ne3 h3ne4)
      rw [orient_swap₂₃]; linarith
    have hcomb := congrArg (orient (x (i + 2)) (x (i - 1))) hq
    rw [orient_affine_right, orient_affine_right, orient_self₂₃, orient_self₁₃,
        mul_zero, mul_zero, add_zero, zero_add] at hcomb
    nlinarith
  · have hne1 : i + 2 ≠ j := fun h => hj4 h.symm
    have hne2 : i + 2 ≠ j + 1 := fun h => hj3 (by linear_combination -h)
    have hz1 : 0 < orient (x j) (x (j + 1)) (x (i + 2)) :=
      hcyc _ _ _ (cycLt_edge_other hk4 j (i + 2) hne1 hne2)
    have hz2 : 0 ≤ orient (x (j - 1)) (x j) (x (i + 2)) := by
      simpa [sub_add_cancel] using orient_edge_nonneg_vertex hk4 hcyc (j - 1) (i + 2)
    have hz3 : 0 ≤ orient (x (j + 1)) (x (j + 2)) (x (i + 2)) := by
      rw [show j + 2 = (j + 1) + 1 by ring]
      exact orient_edge_nonneg_vertex hk4 hcyc (j + 1) (i + 2)
    obtain ⟨t, s, ht0, ht1, hs0, hs1, hq⟩ := cross_open_seg_of_spike hk4 hcyc hp hz1 hz2 hz3
    have ho_j : orient (x (i + 2)) (x (i - 1)) (x j) < 0 := by
      have hc := hcyc _ _ _ (cycLt_far_between hk hj1 hj2 hj3 hj4)
      rw [orient_swap₂₃]; linarith
    have hj1_ne_i : j + 1 ≠ i := fun h => hj1 (by linear_combination h)
    have hj1_ne_i1 : j + 1 ≠ i + 1 := fun h => hj2 (by linear_combination h)
    have ho_j1 : orient (x (i + 2)) (x (i - 1)) (x (j + 1)) ≤ 0 := hbase_le (j + 1) hj1_ne_i hj1_ne_i1
    have hcomb := congrArg (orient (x (i + 2)) (x (i - 1))) hq
    rw [orient_affine_right, orient_affine_right, orient_self₁₃, mul_zero, add_zero] at hcomb
    nlinarith

-- Double counting lemma for Theorem 2.3
private lemma mul_choose_ge_pow_choose {N M r : ℕ} (hNM : M ≤ N) :
    N ^ r * M.choose r ≤ M ^ r * N.choose r := by
  have hfact : 0 < r.factorial := Nat.factorial_pos r
  suffices h : N ^ r * (r.factorial * M.choose r) ≤ M ^ r * (r.factorial * N.choose r) by
    have h1 : N ^ r * M.choose r * r.factorial ≤ M ^ r * N.choose r * r.factorial := by
      linarith
    exact Nat.le_of_mul_le_mul_right h1 hfact
  rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
  clear hfact
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : N * (M - r) ≤ M * (N - r) := by
      by_cases hr : r ≤ M
      · zify [hr, le_trans hr hNM]
        nlinarith
      · have h0 : M - r = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0, mul_zero]
        exact Nat.zero_le _
    calc N ^ r * N * ((M - r) * M.descFactorial r)
        = (N * (M - r)) * (N ^ r * M.descFactorial r) := by ring
      _ ≤ (M * (N - r)) * (M ^ r * N.descFactorial r) := Nat.mul_le_mul hstep ih
      _ = M ^ r * M * ((N - r) * N.descFactorial r) := by ring

private lemma choose_mul_choose_eq {N M r : ℕ} (hNM : M ≤ N) (hrM : r ≤ M) :
    N.choose M * M.choose r = N.choose r * (N - r).choose (M - r) := by
  have hpos : 0 < r.factorial * (M - r).factorial * (N - M).factorial := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (M - r)))
      (Nat.factorial_pos (N - M))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial hNM
  have h2 := Nat.choose_mul_factorial_mul_factorial hrM
  have h3 := Nat.choose_mul_factorial_mul_factorial (le_trans hrM hNM)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show M - r ≤ N - r by omega)
  have hsub : N - r - (M - r) = N - M := by omega
  rw [hsub] at h4
  calc N.choose M * M.choose r * (r.factorial * (M - r).factorial * (N - M).factorial)
      = N.choose M * (M.choose r * r.factorial * (M - r).factorial) * (N - M).factorial := by ring
    _ = N.choose M * M.factorial * (N - M).factorial := by rw [h2]
    _ = N.factorial := h1
    _ = N.choose r * r.factorial * (N - r).factorial := h3.symm
    _ = N.choose r * r.factorial * ((N - r).choose (M - r) * (M - r).factorial * (N - M).factorial) := by
        rw [h4]
    _ = N.choose r * (N - r).choose (M - r) * (r.factorial * (M - r).factorial * (N - M).factorial) := by ring

private noncomputable def spikeSet {k : ℕ} [NeZero k] (P : Finset (ℝ × ℝ))
    (x : ZMod k → ℝ × ℝ) (i : ZMod k) : Finset (ℝ × ℝ) := by
  classical
  exact P.filter (inSpike x i)

private lemma mem_spikeSet {k : ℕ} [NeZero k] {P : Finset (ℝ × ℝ)}
    {x : ZMod k → ℝ × ℝ} {i : ZMod k} {p : ℝ × ℝ} :
    p ∈ spikeSet P x i ↔ p ∈ P ∧ inSpike x i p := by
  classical
  simp [spikeSet]

private lemma exists_spike_cluster {P : Finset (ℝ × ℝ)} {k : ℕ} [NeZero k]
    (hgen : GenPos P) (hk : 6 ≤ k) (hN : 4 ^ (2 * k) ≤ P.card) :
    ∃ x : ZMod k → ℝ × ℝ,
      (∀ i : ZMod k, x i ∈ P) ∧
      (∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c)) ∧
      P.card ^ k ≤ 2 ^ (8 * k ^ 2) * ∏ i : ZMod k, (spikeSet P x i).card := by
  classical
  set N := P.card
  set M := 4 ^ (2 * k)
  set r := 2 * k
  set Conv2k : Finset (Finset (ℝ × ℝ)) := (P.powersetCard r).filter ConvexPos
  set Convk : Finset (Finset (ℝ × ℝ)) := (P.powersetCard k).filter ConvexPos
  -- Step 1: Double count pairs (R, Q) with R ∈ Conv2k, Q ∈ P.powersetCard M, R ⊆ Q
  have hdc : N.choose M ≤ Conv2k.card * (N - r).choose (M - r) := by
    have h1 : ∀ Q ∈ P.powersetCard M, ∃ R ∈ Conv2k, R ⊆ Q := by
      intro Q hQ
      obtain ⟨hQP, hQcard⟩ := Finset.mem_powersetCard.mp hQ
      have hQr : 4 ^ r ≤ Q.card := by rw [hQcard]
      obtain ⟨R, hRQ, hRcard, hRconv⟩ :=
        exists_convex_of_four_pow (genPos_subset hgen hQP) (by omega : 2 ≤ r) hQr
      exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRQ.trans hQP, hRcard⟩, hRconv⟩, hRQ⟩
    have hsum1 : (P.powersetCard M).card ≤
        ∑ Q ∈ P.powersetCard M, (Conv2k.filter (fun R => R ⊆ Q)).card := by
      calc (P.powersetCard M).card
          = ∑ _Q ∈ P.powersetCard M, 1 := by simp
        _ ≤ ∑ Q ∈ P.powersetCard M, (Conv2k.filter (fun R => R ⊆ Q)).card := by
            apply Finset.sum_le_sum
            intro Q hQ
            obtain ⟨R, hR, hRQ⟩ := h1 Q hQ
            exact Finset.card_pos.mpr ⟨R, Finset.mem_filter.mpr ⟨hR, hRQ⟩⟩
    have hswap : ∑ Q ∈ P.powersetCard M, (Conv2k.filter (fun R => R ⊆ Q)).card =
        ∑ R ∈ Conv2k, ((P.powersetCard M).filter (fun Q => R ⊆ Q)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have hfiber : ∀ R ∈ Conv2k, ((P.powersetCard M).filter (fun Q => R ⊆ Q)).card =
        (N - r).choose (M - r) := by
      intro R hR
      obtain ⟨hRP, hRcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1
      have hbij : ((P.powersetCard M).filter (fun Q => R ⊆ Q)).card =
          ((P \ R).powersetCard (M - r)).card := by
        apply Finset.card_bij (fun Q _ => Q \ R)
        · intro Q hQ
          obtain ⟨hQM, hRQ⟩ := Finset.mem_filter.mp hQ
          obtain ⟨hQP, hQcard⟩ := Finset.mem_powersetCard.mp hQM
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.sdiff_subset_sdiff hQP Finset.Subset.rfl, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRQ, hQcard, hRcard]
        · intro Q1 hQ1 Q2 hQ2 heq
          have h1R := (Finset.mem_filter.mp hQ1).2
          have h2R := (Finset.mem_filter.mp hQ2).2
          rw [← Finset.sdiff_union_of_subset h1R, ← Finset.sdiff_union_of_subset h2R, heq]
        · intro T hT
          obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
          have hdisj : Disjoint T R := Finset.disjoint_of_subset_left hTsub Finset.sdiff_disjoint
          have hMr : r ≤ M := by
            have : 2 * k ≤ 2 ^ (2 * k) := Nat.le_of_lt Nat.lt_two_pow_self
            have h4 : 2 ^ (2 * k) ≤ 4 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
            omega
          refine ⟨T ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩, ?_⟩
          · exact Finset.union_subset (hTsub.trans Finset.sdiff_subset) hRP
          · rw [Finset.card_union_of_disjoint hdisj, hTcard, hRcard]; omega
          · exact Finset.union_sdiff_cancel_right hdisj
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hRP, hRcard]
    rw [Finset.card_powersetCard] at hsum1
    rw [hswap] at hsum1
    have hsum2 : ∑ R ∈ Conv2k, ((P.powersetCard M).filter (fun Q => R ⊆ Q)).card =
        Conv2k.card * (N - r).choose (M - r) := by
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    rw [hsum2] at hsum1
    exact hsum1
  have hrM : r ≤ M := by
    have : 2 * k ≤ 2 ^ (2 * k) := Nat.le_of_lt Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * k) ≤ 4 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
    omega
  have hConv2k_lb : N ^ r ≤ Conv2k.card * M ^ r := by
    have hch_id : N.choose M * M.choose r = N.choose r * (N - r).choose (M - r) :=
      choose_mul_choose_eq hN hrM
    have h1 : N.choose r * (N - r).choose (M - r) ≤
        Conv2k.card * M.choose r * (N - r).choose (M - r) := by
      calc N.choose r * (N - r).choose (M - r)
          = N.choose M * M.choose r := hch_id.symm
        _ ≤ Conv2k.card * (N - r).choose (M - r) * M.choose r := Nat.mul_le_mul_right _ hdc
        _ = Conv2k.card * M.choose r * (N - r).choose (M - r) := by ring
    have hpos1 : 0 < (N - r).choose (M - r) := Nat.choose_pos (by omega)
    have h2 : N.choose r ≤ Conv2k.card * M.choose r := Nat.le_of_mul_le_mul_right h1 hpos1
    have h3 := mul_choose_ge_pow_choose (r := r) hN
    have h4 : N ^ r * M.choose r ≤ Conv2k.card * M ^ r * M.choose r := by
      calc N ^ r * M.choose r
          ≤ M ^ r * N.choose r := h3
        _ ≤ M ^ r * (Conv2k.card * M.choose r) := Nat.mul_le_mul_left _ h2
        _ = Conv2k.card * M ^ r * M.choose r := by ring
    have hpos2 : 0 < M.choose r := Nat.choose_pos hrM
    exact Nat.le_of_mul_le_mul_right h4 hpos2
  -- Step 2: Canonical CCW enumeration for every X ∈ Convk and Y ∈ Conv2k
  have hexX : ∀ X : Finset (ℝ × ℝ), X ∈ Convk →
      ∃ e : Fin k ≃ X, (e ⟨0, by omega⟩ : ℝ × ℝ) = lexMinPt X ∧
        ∀ i j l : Fin k, i < j → j < l → orient (e i) (e j) (e l) > 0 := by
    intro X hX
    obtain ⟨hXP, hXcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1
    exact exists_ccw_enum (genPos_subset hgen hXP) (Finset.mem_filter.mp hX).2 hXcard (by omega)
  let xMap (X : Finset (ℝ × ℝ)) (hX : X ∈ Convk) : ZMod k → ℝ × ℝ :=
    fun i => ((Classical.choose (hexX X hX)) ⟨i.val, ZMod.val_lt i⟩).1
  have hxMap_mem : ∀ X (hX : X ∈ Convk) (i : ZMod k), xMap X hX i ∈ P := by
    intro X hX i
    have hXP := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).1
    exact hXP ((Classical.choose (hexX X hX)) ⟨i.val, ZMod.val_lt i⟩).2
  have hxMap_cyc : ∀ X (hX : X ∈ Convk) (a b c : ZMod k),
      CycLt a b c → 0 < orient (xMap X hX a) (xMap X hX b) (xMap X hX c) := by
    intro X hX a b c habc
    apply orient_pos_of_cycLt _ habc
    intro i j l hij hjl
    have hspec := (Classical.choose_spec (hexX X hX)).2 i j l hij hjl
    have hi : ((i.1 : ZMod k).val) = i.1 := ZMod.val_natCast_of_lt i.2
    have hj : ((j.1 : ZMod k).val) = j.1 := ZMod.val_natCast_of_lt j.2
    have hl : ((l.1 : ZMod k).val) = l.1 := ZMod.val_natCast_of_lt l.2
    simpa [xMap, hi, hj, hl] using hspec
  -- Map each Y ∈ Conv2k to X = even vertices ∈ Convk and check odd vertices lie in spikes of xMap X
  have hexY : ∀ Y : Finset (ℝ × ℝ), Y ∈ Conv2k →
      ∃ e : Fin r ≃ Y, (e ⟨0, by omega⟩ : ℝ × ℝ) = lexMinPt Y ∧
        ∀ i j l : Fin r, i < j → j < l → orient (e i) (e j) (e l) > 0 := by
    intro Y hY
    obtain ⟨hYP, hYcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1
    exact exists_ccw_enum (genPos_subset hgen hYP) (Finset.mem_filter.mp hY).2 hYcard (by omega)
  let evenOf (Y : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
    if hY : Y ∈ Conv2k then
      Finset.univ.image (fun i : Fin k => ((Classical.choose (hexY Y hY)) ⟨2 * i.1, by omega⟩).1)
    else ∅
  let oddOf (Y : Finset (ℝ × ℝ)) : ZMod k → ℝ × ℝ :=
    if hY : Y ∈ Conv2k then
      fun i => ((Classical.choose (hexY Y hY)) ⟨2 * i.val + 1, by have := ZMod.val_lt i; omega⟩).1
    else fun _ => (0, 0)
  have heven_mem : ∀ Y (hY : Y ∈ Conv2k), evenOf Y ∈ Convk := by
    intro Y hY
    set eY := Classical.choose (hexY Y hY)
    have hYP := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).1
    have hYconv := (Finset.mem_filter.mp hY).2
    have hsubY : evenOf Y ⊆ Y := by
      intro p hp
      simp only [evenOf, hY, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hp
      obtain ⟨i, rfl⟩ := hp
      exact (eY ⟨2 * i.1, by omega⟩).2
    have hinj : Function.Injective (fun i : Fin k => (eY ⟨2 * i.1, by omega⟩).1) := by
      intro i j hij
      have h1 : eY ⟨2 * i.1, by omega⟩ = eY ⟨2 * j.1, by omega⟩ := Subtype.ext hij
      have h2 := congrArg Fin.val (eY.injective h1)
      simp at h2; exact Fin.ext (by omega)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨hsubY.trans hYP, ?_⟩, convexPos_subset hYconv hsubY⟩
    simp only [evenOf, hY, ↓reduceDIte]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have heven_xMap : ∀ Y (hY : Y ∈ Conv2k) (i : ZMod k),
      xMap (evenOf Y) (heven_mem Y hY) i =
      ((Classical.choose (hexY Y hY)) ⟨2 * i.val, by have := ZMod.val_lt i; omega⟩).1 := by
    intro Y hY i
    set eY := Classical.choose (hexY Y hY)
    have heYspec := Classical.choose_spec (hexY Y hY)
    set X := evenOf Y
    have hX := heven_mem Y hY
    set eX := Classical.choose (hexX X hX)
    have heXspec := Classical.choose_spec (hexX X hX)
    have hXsubY : X ⊆ Y := by
      intro p hp
      simp only [X, evenOf, hY, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hp
      obtain ⟨j, rfl⟩ := hp
      exact (eY ⟨2 * j.1, by omega⟩).2
    have hYne : Y.Nonempty := by
      have hYc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).2
      exact Finset.card_pos.mp (by omega)
    have hmin_in_X : lexMinPt Y ∈ X := by
      rw [← heYspec.1]
      simp only [X, evenOf, hY, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, by omega⟩, by simp⟩
    have hmin_eq : lexMinPt X = lexMinPt Y := lexMinPt_eq_of_subset hYne hXsubY hmin_in_X
    -- Build the explicit equivalence Fin k ≃ X sending j ↦ eY (2*j)
    let f : Fin k → X := fun j =>
      ⟨(eY ⟨2 * j.1, by omega⟩).1, by
        simp only [X, evenOf, hY, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨j, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 : (eY ⟨2 * a.1, by omega⟩).1 = (eY ⟨2 * b.1, by omega⟩).1 :=
        congrArg (fun z : X => z.1) hab
      have h2 := congrArg Fin.val (eY.injective (Subtype.ext h1))
      simp at h2; exact Fin.ext (by omega)
    have hXcard : X.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2
    let e2 : Fin k ≃ X := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_coe, hXcard]⟩)
    have heq : eX = e2 := ccw_enum_unique eX e2
      (fun _ => heXspec.1)
      (fun _ => by
        change (eY ⟨2 * 0, by omega⟩).1 = lexMinPt X
        rw [hmin_eq]
        exact heYspec.1)
      heXspec.2
      (fun a b c hab hbc => heYspec.2 ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩ ⟨2 * c.1, by omega⟩
        (by simp; omega) (by simp; omega))
    have hval := congrArg (fun g : Fin k ≃ X => (g ⟨i.val, ZMod.val_lt i⟩).1) heq
    exact hval
  have hodd_inSpike : ∀ Y (hY : Y ∈ Conv2k) (i : ZMod k),
      oddOf Y i ∈ spikeSet P (xMap (evenOf Y) (heven_mem Y hY)) i := by
    intro Y hY i
    let eY := Classical.choose (hexY Y hY)
    have heYspec : (eY ⟨0, by omega⟩ : ℝ × ℝ) = lexMinPt Y ∧
        ∀ i j l : Fin r, i < j → j < l → orient (eY i) (eY j) (eY l) > 0 :=
      Classical.choose_spec (hexY Y hY)
    have hYP := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).1
    have hne2k : NeZero (2 * k) := ⟨by omega⟩
    let yZ : ZMod (2 * k) → ℝ × ℝ := fun z => (eY ⟨z.val, ZMod.val_lt z⟩).1
    have hyZ_cyc : ∀ a b c : ZMod (2 * k), CycLt a b c → 0 < orient (yZ a) (yZ b) (yZ c) := by
      intro a b c habc
      apply orient_pos_of_cycLt _ habc
      intro u v w huv hvw
      have hu : ((u.1 : ZMod (2 * k)).val) = u.1 := ZMod.val_natCast_of_lt u.2
      have hv : ((v.1 : ZMod (2 * k)).val) = v.1 := ZMod.val_natCast_of_lt v.2
      have hw : ((w.1 : ZMod (2 * k)).val) = w.1 := ZMod.val_natCast_of_lt w.2
      have hspec := heYspec.2 u v w huv hvw
      simp only [yZ, hu, hv, hw]
      exact hspec
    have h2 : ∀ j : ZMod k, xMap (evenOf Y) (heven_mem Y hY) j = yZ ((2 * j.val : ℕ) : ZMod (2 * k)) := by
      intro j
      rw [heven_xMap Y hY j]
      have hlt : 2 * j.val < 2 * k := by have := ZMod.val_lt j; omega
      simp only [yZ, ZMod.val_natCast_of_lt hlt, eY]
    have hodd_eq : oddOf Y i = yZ ((2 * i.val + 1 : ℕ) : ZMod (2 * k)) := by
      have hlt : 2 * i.val + 1 < 2 * k := by have := ZMod.val_lt i; omega
      simp only [oddOf, hY, ↓reduceDIte, yZ, ZMod.val_natCast_of_lt hlt, eY]
    have hmemP : oddOf Y i ∈ P := by
      simp only [oddOf, hY, ↓reduceDIte]
      exact hYP (eY _).2
    rw [mem_spikeSet]
    refine ⟨hmemP, ?_, ?_, ?_⟩
    · rw [h2 i, h2 (i + 1), hodd_eq]
      set z : ZMod (2 * k) := ((2 * i.val : ℕ) : ZMod (2 * k))
      have hz1 : ((2 * i.val + 1 : ℕ) : ZMod (2 * k)) = z + 1 := by simp [z]
      have hz2 : ((2 * (i + 1).val : ℕ) : ZMod (2 * k)) = z + 2 := by
        have hlt := ZMod.val_lt i
        by_cases hlast : i.val + 1 = k
        · have hi1 : (i + 1).val = 0 := by
            have heq : i + 1 = ((i.val + 1 : ℕ) : ZMod k) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            rw [heq, hlast, ZMod.natCast_self, ZMod.val_zero]
          rw [hi1]; simp only [mul_zero, Nat.cast_zero]
          have h2k : z + 2 = ((2 * k : ℕ) : ZMod (2 * k)) := by
            simp only [z]; rw [show 2 * k = 2 * i.val + 2 by omega]; push_cast; ring
          rw [h2k, ZMod.natCast_self]
        · have hi1 : (i + 1).val = i.val + 1 := by
            have heq : i + 1 = ((i.val + 1 : ℕ) : ZMod k) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          rw [hi1]; simp only [z]; push_cast; ring
      rw [hz1, hz2, orient_swap₂₃]
      have hc := hyZ_cyc z (z + 1) (z + 2) (cycLt_consecutive_three (by omega : 4 ≤ 2 * k) z).2.1
      linarith
    · rw [h2 (i - 1), h2 i, hodd_eq]
      set z : ZMod (2 * k) := ((2 * i.val : ℕ) : ZMod (2 * k))
      have hz1 : ((2 * i.val + 1 : ℕ) : ZMod (2 * k)) = z + 1 := by simp [z]
      have hzm2 : ((2 * (i - 1).val : ℕ) : ZMod (2 * k)) = z - 2 := by
        have hlt := ZMod.val_lt i
        by_cases hzero : i.val = 0
        · have hi0 : i = 0 := (ZMod.val_eq_zero _).mp hzero
          have him1 : (i - 1).val = k - 1 := by
            rw [hi0, zero_sub]
            have heq : (-1 : ZMod k) = ((k - 1 : ℕ) : ZMod k) := by
              rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          rw [him1]; simp only [z, hzero, mul_zero, Nat.cast_zero, zero_sub]
          have heq : ((2 * (k - 1) : ℕ) : ZMod (2 * k)) = ((2 * k - 2 : ℕ) : ZMod (2 * k)) := by
            congr 1; omega
          rw [heq, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; norm_num
        · have him1 : (i - 1).val = i.val - 1 := by
            have heq : i - 1 = ((i.val - 1 : ℕ) : ZMod k) := by
              rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          rw [him1]
          have heq : 2 * (i.val - 1) = 2 * i.val - 2 := by omega
          rw [heq, Nat.cast_sub (by omega)]; simp only [z]; push_cast; ring
      rw [hz1, hzm2]
      apply hyZ_cyc
      have h1 : (z - (z - 2) : ZMod (2 * k)).val = 2 := by
        have e : (z - (z - 2) : ZMod (2 * k)) = ((2 : ℕ) : ZMod (2 * k)) := by push_cast; ring
        rw [e, ZMod.val_natCast_of_lt (by omega)]
      have h2' : ((z + 1) - (z - 2) : ZMod (2 * k)).val = 3 := by
        have e : ((z + 1) - (z - 2) : ZMod (2 * k)) = ((3 : ℕ) : ZMod (2 * k)) := by push_cast; ring
        rw [e, ZMod.val_natCast_of_lt (by omega)]
      exact ⟨by omega, by omega⟩
    · rw [h2 (i + 1), h2 (i + 2), hodd_eq]
      set z : ZMod (2 * k) := ((2 * i.val : ℕ) : ZMod (2 * k))
      have hz1 : ((2 * i.val + 1 : ℕ) : ZMod (2 * k)) = z + 1 := by simp [z]
      have hz_step : ∀ j : ZMod k, ((2 * (j + 1).val : ℕ) : ZMod (2 * k)) =
          ((2 * j.val : ℕ) : ZMod (2 * k)) + 2 := by
        intro j
        have hlt := ZMod.val_lt j
        by_cases hlast : j.val + 1 = k
        · have hj1 : (j + 1).val = 0 := by
            have heq : j + 1 = ((j.val + 1 : ℕ) : ZMod k) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            rw [heq, hlast, ZMod.natCast_self, ZMod.val_zero]
          rw [hj1]; simp only [mul_zero, Nat.cast_zero]
          have h2k : ((2 * j.val : ℕ) : ZMod (2 * k)) + 2 = ((2 * k : ℕ) : ZMod (2 * k)) := by
            rw [show 2 * k = 2 * j.val + 2 by omega]; push_cast; ring
          rw [h2k, ZMod.natCast_self]
        · have hj1 : (j + 1).val = j.val + 1 := by
            have heq : j + 1 = ((j.val + 1 : ℕ) : ZMod k) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          rw [hj1]; push_cast; ring
      have hz2 : ((2 * (i + 1).val : ℕ) : ZMod (2 * k)) = z + 2 := hz_step i
      have hz4 : ((2 * (i + 2).val : ℕ) : ZMod (2 * k)) = z + 4 := by
        rw [show i + 2 = (i + 1) + 1 by ring, hz_step (i + 1), hz2]; ring
      rw [hz1, hz2, hz4, orient_cycle]
      apply hyZ_cyc
      have h1 : ((z + 2) - (z + 1) : ZMod (2 * k)).val = 1 := by
        have e : ((z + 2) - (z + 1) : ZMod (2 * k)) = ((1 : ℕ) : ZMod (2 * k)) := by push_cast; ring
        rw [e, ZMod.val_natCast_of_lt (by omega)]
      have h2' : ((z + 4) - (z + 1) : ZMod (2 * k)).val = 3 := by
        have e : ((z + 4) - (z + 1) : ZMod (2 * k)) = ((3 : ℕ) : ZMod (2 * k)) := by push_cast; ring
        rw [e, ZMod.val_natCast_of_lt (by omega)]
      exact ⟨by omega, by omega⟩
  -- Step 3: Fiber bound over X ∈ Convk
  have hfiber_bound : ∀ X (hX : X ∈ Convk),
      (Conv2k.filter (fun Y => evenOf Y = X)).card ≤
      ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card := by
    intro X hX
    have hcard_pi : (Fintype.piFinset (fun i : ZMod k => spikeSet P (xMap X hX) i)).card =
        ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card := Fintype.card_piFinset _
    rw [← hcard_pi]
    apply Finset.card_le_card_of_injOn oddOf
    · intro Y hY
      obtain ⟨hY2k, hYX⟩ := Finset.mem_filter.mp hY
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hmem := hodd_inSpike Y hY2k i
      subst hYX
      exact hmem
    · intro Y1 hY1 Y2 hY2 hodd_eq
      obtain ⟨hY1_2k, hY1X⟩ := Finset.mem_filter.mp hY1
      obtain ⟨hY2_2k, hY2X⟩ := Finset.mem_filter.mp hY2
      have hrecon : ∀ Y (hY : Y ∈ Conv2k), Y = evenOf Y ∪ Finset.univ.image (oddOf Y) := by
        intro Y hY
        set eY := Classical.choose (hexY Y hY)
        ext p
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          evenOf, oddOf, hY, ↓reduceDIte]
        constructor
        · intro hpY
          set idx := eY.symm ⟨p, hpY⟩
          have hidx_lt : idx.1 < 2 * k := idx.2
          have hidx_eq : (eY idx).1 = p := congrArg Subtype.val (eY.apply_symm_apply ⟨p, hpY⟩)
          by_cases hev : idx.1 % 2 = 0
          · left
            refine ⟨⟨idx.1 / 2, by omega⟩, ?_⟩
            have : (⟨2 * (idx.1 / 2), by omega⟩ : Fin r) = idx := Fin.ext (by dsimp only; omega)
            rw [this, hidx_eq]
          · right
            refine ⟨((idx.1 / 2 : ℕ) : ZMod k), ?_⟩
            have hv : (((idx.1 / 2 : ℕ) : ZMod k)).val = idx.1 / 2 :=
              ZMod.val_natCast_of_lt (by omega)
            have : (⟨2 * (((idx.1 / 2 : ℕ) : ZMod k)).val + 1, by
                have := ZMod.val_lt (((idx.1 / 2 : ℕ) : ZMod k)); omega⟩ : Fin r) = idx :=
              Fin.ext (by dsimp only; rw [hv]; omega)
            rw [this, hidx_eq]
        · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · exact (eY _).2
          · exact (eY _).2
      rw [hrecon Y1 hY1_2k, hrecon Y2 hY2_2k, hY1X, hY2X, hodd_eq]
  have hsum_Conv2k : Conv2k.card ≤
      ∑ X ∈ Convk.attach, ∏ i : ZMod k, (spikeSet P (xMap X.1 X.2) i).card := by
    have hpart : Conv2k.card = ∑ X ∈ Convk, (Conv2k.filter (fun Y => evenOf Y = X)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext Y
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hY => ⟨evenOf Y, heven_mem Y hY, hY, rfl⟩, fun ⟨_, _, hY, _⟩ => hY⟩
      · intro X1 _ X2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro Y h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, ← Finset.sum_attach Convk]
    apply Finset.sum_le_sum
    intro X _
    exact hfiber_bound X.1 X.2
  have hConv2k_pos : 0 < Conv2k.card := by
    have hNpos : 0 < N ^ r := Nat.pow_pos (by omega)
    by_contra h0
    have hz : Conv2k.card = 0 := by omega
    rw [hz, zero_mul] at hConv2k_lb
    omega
  have hConvk_ne : Convk.attach.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_Conv2k
    omega
  obtain ⟨⟨X, hX⟩, -, hmax⟩ := Finset.exists_max_image Convk.attach
    (fun Z => ∏ i : ZMod k, (spikeSet P (xMap Z.1 Z.2) i).card) hConvk_ne
  have hbound1 : Conv2k.card ≤ Convk.card * ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card := by
    calc Conv2k.card
        ≤ ∑ Z ∈ Convk.attach, ∏ i : ZMod k, (spikeSet P (xMap Z.1 Z.2) i).card := hsum_Conv2k
      _ ≤ ∑ _Z ∈ Convk.attach, ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card :=
          Finset.sum_le_sum (fun Z hZ => hmax Z hZ)
      _ = Convk.card * ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card := by
          rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
  have hConvk_le : Convk.card ≤ N ^ k := by
    have h1 : Convk.card ≤ N.choose k := by
      calc Convk.card ≤ (P.powersetCard k).card := Finset.card_filter_le _ _
        _ = N.choose k := Finset.card_powersetCard k P
    have h2 : N.choose k ≤ N ^ k := by
      have h3 : N.descFactorial k = k.factorial * N.choose k :=
        Nat.descFactorial_eq_factorial_mul_choose N k
      have h4 : N.descFactorial k ≤ N ^ k := Nat.descFactorial_le_pow N k
      have h5 : 1 ≤ k.factorial := Nat.factorial_pos k
      calc N.choose k = 1 * N.choose k := (one_mul _).symm
        _ ≤ k.factorial * N.choose k := Nat.mul_le_mul_right _ h5
        _ = N.descFactorial k := h3.symm
        _ ≤ N ^ k := h4
    exact le_trans h1 h2
  have hMr_eq : M ^ r = 2 ^ (8 * k ^ 2) := by
    simp only [M, r]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1; ring
  have hfinal : N ^ k * N ^ k ≤ N ^ k * (2 ^ (8 * k ^ 2) * ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card) := by
    calc N ^ k * N ^ k
        = N ^ r := by simp only [r, ← pow_add, two_mul]
      _ ≤ Conv2k.card * M ^ r := hConv2k_lb
      _ ≤ (Convk.card * ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card) * 2 ^ (8 * k ^ 2) := by
          rw [← hMr_eq]; exact Nat.mul_le_mul_right _ hbound1
      _ ≤ (N ^ k * ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card) * 2 ^ (8 * k ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hConvk_le)
      _ = N ^ k * (2 ^ (8 * k ^ 2) * ∏ i : ZMod k, (spikeSet P (xMap X hX) i).card) := by ring
  have hNk_pos : 0 < N ^ k := Nat.pow_pos (by omega)
  exact ⟨xMap X hX, hxMap_mem X hX, hxMap_cyc X hX, Nat.le_of_mul_le_mul_left hfinal hNk_pos⟩

-- ============================================================
-- Section E: Vertical & Horizontal Orders, Mirsky, Separation
-- ============================================================

private def vLt {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (p q : ℝ × ℝ) : Prop :=
  0 < orient (x (i + 2)) p q ∧ orient (x (i - 1)) p q < 0

private def hLt {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (p q : ℝ × ℝ) : Prop :=
  0 < orient (x (i + 2)) p q ∧ 0 < orient (x (i - 1)) p q

private lemma vLt_irrefl {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (p : ℝ × ℝ) :
    ¬ vLt x i p p := fun h => by simp [vLt, orient_self₂₃] at h

private lemma hLt_irrefl {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (p : ℝ × ℝ) :
    ¬ hLt x i p p := fun h => by simp [hLt, orient_self₂₃] at h

private lemma orient_star_trans {a b p q r : ℝ × ℝ}
    (hbap : 0 < orient b a p) (hbaq : 0 < orient b a q) (hbar : 0 < orient b a r)
    (hpq : 0 < orient b p q) (hqr : 0 < orient b q r) :
    0 < orient b p r := by
  have pl := orient_plucker b a p q r
  have e1 : orient b a q * orient b p r = orient b a p * orient b q r + orient b a r * orient b p q := by
    linarith
  nlinarith

private lemma vLt_trans {k : ℕ} [NeZero k] (hk : 4 ≤ k) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p q r : ℝ × ℝ}
    (hp : inSpike x i p) (hq : inSpike x i q) (hr : inSpike x i r)
    (hpq : vLt x i p q) (hqr : vLt x i q r) : vLt x i p r := by
  have hbp := orient_base_pos_of_inSpike hk hcyc hp
  have hbq := orient_base_pos_of_inSpike hk hcyc hq
  have hbr := orient_base_pos_of_inSpike hk hcyc hr
  constructor
  · exact orient_star_trans hbp hbq hbr hpq.1 hqr.1
  · have pl := orient_plucker (x (i - 1)) (x (i + 2)) p q r
    have hap : orient (x (i - 1)) (x (i + 2)) p < 0 := by rw [orient_swap₁₂]; linarith
    have haq : orient (x (i - 1)) (x (i + 2)) q < 0 := by rw [orient_swap₁₂]; linarith
    have har : orient (x (i - 1)) (x (i + 2)) r < 0 := by rw [orient_swap₁₂]; linarith
    nlinarith [hpq.2, hqr.2]

private lemma hLt_trans {k : ℕ} [NeZero k] (hk : 4 ≤ k) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p q r : ℝ × ℝ}
    (hp : inSpike x i p) (hq : inSpike x i q) (hr : inSpike x i r)
    (hpq : hLt x i p q) (hqr : hLt x i q r) : hLt x i p r := by
  have hbp := orient_base_pos_of_inSpike hk hcyc hp
  have hbq := orient_base_pos_of_inSpike hk hcyc hq
  have hbr := orient_base_pos_of_inSpike hk hcyc hr
  constructor
  · exact orient_star_trans hbp hbq hbr hpq.1 hqr.1
  · have pl := orient_plucker (x (i - 1)) (x (i + 2)) p q r
    have hap : orient (x (i - 1)) (x (i + 2)) p < 0 := by rw [orient_swap₁₂]; linarith
    have haq : orient (x (i - 1)) (x (i + 2)) q < 0 := by rw [orient_swap₁₂]; linarith
    have har : orient (x (i - 1)) (x (i + 2)) r < 0 := by rw [orient_swap₁₂]; linarith
    nlinarith [hpq.2, hqr.2]

private lemma vLt_or_hLt_of_ne {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {P : Finset (ℝ × ℝ)} (hgen : GenPos P)
    {x : ZMod k → ℝ × ℝ} (hxP : ∀ j, x j ∈ P)
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p q : ℝ × ℝ} (hpP : p ∈ P) (hqP : q ∈ P)
    (hp : inSpike x i p) (hq : inSpike x i q) (hpq : p ≠ q) :
    vLt x i p q ∨ vLt x i q p ∨ hLt x i p q ∨ hLt x i q p := by
  have hpb : x (i + 2) ≠ p := fun h => inSpike_not_vertex hk hcyc (h ▸ hp)
  have hqb : x (i + 2) ≠ q := fun h => inSpike_not_vertex hk hcyc (h ▸ hq)
  have hpa : x (i - 1) ≠ p := fun h => inSpike_not_vertex hk hcyc (h ▸ hp)
  have hqa : x (i - 1) ≠ q := fun h => inSpike_not_vertex hk hcyc (h ▸ hq)
  have hob : orient (x (i + 2)) p q ≠ 0 :=
    orient_ne_zero_of_genPos hgen (hxP _) hpP hqP hpb hpq hqb
  have hoa : orient (x (i - 1)) p q ≠ 0 :=
    orient_ne_zero_of_genPos hgen (hxP _) hpP hqP hpa hpq hqa
  rcases lt_or_gt_of_ne hob with hb_neg | hb_pos <;> rcases lt_or_gt_of_ne hoa with ha_neg | ha_pos
  · right; right; right
    exact ⟨by rw [orient_swap₂₃]; linarith, by rw [orient_swap₂₃]; linarith⟩
  · right; left
    exact ⟨by rw [orient_swap₂₃]; linarith, by rw [orient_swap₂₃]; linarith⟩
  · left; exact ⟨hb_pos, ha_neg⟩
  · right; right; left; exact ⟨hb_pos, ha_pos⟩

-- Direct Mirsky product lemma for any strict poset order on a Finset
private def IsStrictChain {α : Type*} (r : α → α → Prop) (C : Finset α) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → r a b ∨ r b a

private def IsStrictAntichain {α : Type*} (r : α → α → Prop) (A : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ r a b

private lemma strict_mirsky_aux {α : Type*} [DecidableEq α] (r : α → α → Prop)
    (hirrefl : ∀ a, ¬ r a a) :
    ∀ m : ℕ, ∀ S : Finset α,
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c) →
      (∀ C ⊆ S, IsStrictChain r C → C.card ≤ m) →
      ∃ A ⊆ S, IsStrictAntichain r A ∧ S.card ≤ A.card * m := by
  intro m
  induction m with
  | zero =>
    intro S _ hno
    refine ⟨∅, Finset.empty_subset S, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha⟩ := hS
      have h1 := hno {a} (Finset.singleton_subset_iff.mpr ha) (fun u hu v hv huv => by
        simp at hu hv; exact absurd (hu.trans hv.symm) huv)
      simp at h1
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp [hS]
  | succ m ih =>
    intro S htrans hno
    classical
    set M := S.filter (fun x => ∀ y ∈ S, ¬ r y x)
    have hMsub : M ⊆ S := Finset.filter_subset _ _
    have hManti : IsStrictAntichain r M := by
      intro a ha b hb hrab
      exact (Finset.mem_filter.mp hb).2 a (hMsub ha) hrab
    have hno' : ∀ C ⊆ S \ M, IsStrictChain r C → C.card ≤ m := by
      intro C hCsub hCch
      by_contra hgt
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      -- Find minimum element of chain C
      have hex_min : ∃ c ∈ C, ∀ z ∈ C, z ≠ c → r c z := by
        have htrC : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, r a b → r b c → r a c :=
          fun a ha b hb c hc => htrans a (Finset.sdiff_subset (hCsub ha))
            b (Finset.sdiff_subset (hCsub hb)) c (Finset.sdiff_subset (hCsub hc))
        clear hno hgt hCsub ih
        induction C using Finset.induction_on with
        | empty => simp at hCne
        | insert a s ha ihs =>
          rcases s.eq_empty_or_nonempty with rfl | hs
          · refine ⟨a, Finset.mem_singleton_self a, fun z hz hne => ?_⟩
            simp at hz; exact absurd hz hne
          · have hsch : IsStrictChain r s := fun u hu v hv =>
              hCch u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
            have hstr : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, r u v → r v w → r u w :=
              fun u hu v hv w hw => htrC u (Finset.mem_insert_of_mem hu)
                v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw)
            obtain ⟨c, hc, hcmin⟩ := ihs hsch hs hstr
            have hac : a ≠ c := fun h => ha (h ▸ hc)
            rcases hCch a (Finset.mem_insert_self a s) c (Finset.mem_insert_of_mem hc) hac with h | h
            · refine ⟨a, Finset.mem_insert_self a s, fun z hz hne => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hzs
              · exact absurd rfl hne
              · by_cases hzc : z = c
                · rwa [hzc]
                · exact htrC a (Finset.mem_insert_self a s) c (Finset.mem_insert_of_mem hc)
                    z (Finset.mem_insert_of_mem hzs) h (hcmin z hzs hzc)
            · refine ⟨c, Finset.mem_insert_of_mem hc, fun z hz hne => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hzs
              · exact h
              · exact hcmin z hzs hne
      obtain ⟨c, hcC, hcmin⟩ := hex_min
      have hcSM := hCsub hcC
      have hcS : c ∈ S := (Finset.mem_sdiff.mp hcSM).1
      have hcnotM : c ∉ M := (Finset.mem_sdiff.mp hcSM).2
      have hex_y : ∃ y ∈ S, r y c := by
        by_contra hall
        push Not at hall
        exact hcnotM (Finset.mem_filter.mpr ⟨hcS, hall⟩)
      obtain ⟨y, hyS, hryc⟩ := hex_y
      have hy_notC : y ∉ C := by
        intro hyC
        by_cases hyc : y = c
        · rw [hyc] at hryc; exact hirrefl c hryc
        · have hrcy := hcmin y hyC hyc
          exact hirrefl y (htrans y hyS c hcS y hyS hryc hrcy)
      have hC'sub : insert y C ⊆ S := Finset.insert_subset hyS (hCsub.trans Finset.sdiff_subset)
      have hC'ch : IsStrictChain r (insert y C) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haC <;>
        rcases Finset.mem_insert.mp hb with rfl | hbC
        · exact absurd rfl hab
        · left
          by_cases hbc : b = c
          · rwa [hbc]
          · exact htrans a hyS c hcS b (Finset.sdiff_subset (hCsub hbC)) hryc (hcmin b hbC hbc)
        · right
          by_cases hac : a = c
          · rwa [hac]
          · exact htrans b hyS c hcS a (Finset.sdiff_subset (hCsub haC)) hryc (hcmin a haC hac)
        · exact hCch a haC b hbC hab
      have hbig := hno (insert y C) hC'sub hC'ch
      rw [Finset.card_insert_of_notMem hy_notC] at hbig
      omega
    obtain ⟨A', hA'sub, hA'anti, hA'card⟩ := ih (S \ M)
      (fun a ha b hb c hc => htrans a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb) c (Finset.sdiff_subset hc))
      hno'
    have hsplit : S.card = M.card + (S \ M).card := by
      have := Finset.card_sdiff_add_card_eq_card hMsub; omega
    by_cases hcmp : M.card ≤ A'.card
    · refine ⟨A', hA'sub.trans Finset.sdiff_subset, hA'anti, ?_⟩
      calc S.card = M.card + (S \ M).card := hsplit
        _ ≤ A'.card + A'.card * m := by omega
        _ = A'.card * (m + 1) := by ring
    · refine ⟨M, hMsub, hManti, ?_⟩
      have h1 : A'.card * m ≤ M.card * m := Nat.mul_le_mul_right m (by omega)
      calc S.card = M.card + (S \ M).card := hsplit
        _ ≤ M.card + A'.card * m := by omega
        _ ≤ M.card + M.card * m := by omega
        _ = M.card * (m + 1) := by ring

-- Vertical Separation (HMPT Observation 3.3)
private lemma vertical_separation_uv {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p q : ℝ × ℝ} (hp : inSpike x i p) (hq : inSpike x i q)
    (hpq : vLt x i p q) :
    orient p q (x i) < 0 ∧ 0 < orient p q (x (i + 1)) := by
  set a := x (i - 1); set u := x i; set v := x (i + 1); set b := x (i + 2)
  have hcon := cycLt_consecutive_three hk i
  have ho_auv : 0 < orient a u v := hcyc _ _ _ hcon.1
  have ho_uvb : 0 < orient u v b := hcyc _ _ _ hcon.2.1
  have ho_aub : 0 < orient a u b := hcyc _ _ _ hcon.2.2.1
  have ho_vba : 0 < orient v b a := by
    rw [show orient v b a = orient a v b by unfold orient; ring]
    exact hcyc _ _ _ hcon.2.2.2
  have ho_uva : 0 < orient u v a := by rw [orient_cycle]; exact ho_auv
  have ho_bap : 0 < orient b a p := orient_base_pos_of_inSpike hk hcyc hp
  have ho_baq : 0 < orient b a q := orient_base_pos_of_inSpike hk hcyc hq
  have ho_bpq : 0 < orient b p q := hpq.1
  have ho_apq : orient a p q < 0 := hpq.2
  have hbaq_sum : orient b a q = -orient a p q + orient b p q + orient b a p := by
    unfold orient; ring
  have hD : 0 < orient b p q - orient a p q := by linarith
  set D := orient b p q - orient a p q
  set t := orient b p q / D
  have ht0 : 0 < t := div_pos ho_bpq hD
  have ht1 : t < 1 := by rw [div_lt_one hD]; linarith
  set w := t • a + (1 - t) • b
  set μ := orient b a p / orient b a q
  have hμ0 : 0 < μ := div_pos ho_bap ho_baq
  have hμ1 : μ < 1 := by rw [div_lt_one ho_baq]; linarith
  -- Cramer's rule: p = μ • q + (1 - μ) • w
  have hp_eq : p = μ • q + (1 - μ) • w := by
    have hDne : D ≠ 0 := ne_of_gt hD
    have hQne : orient b a q ≠ 0 := ne_of_gt ho_baq
    have h1m : 1 - μ = D / orient b a q := by
      simp only [μ, D]; field_simp [hQne]; linarith
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, w, t]
      rw [h1m]
      simp only [μ]
      field_simp [hDne, hQne]
      unfold D orient; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, w, t]
      rw [h1m]
      simp only [μ]
      field_simp [hDne, hQne]
      unfold D orient; ring
  have huv_w : 0 < orient u v w := by
    rw [orient_affine_right]; nlinarith
  have hau_w : 0 < orient a u w := by
    rw [orient_affine_right, orient_self₁₃, mul_zero, zero_add]; nlinarith
  have hvb_w : 0 < orient v b w := by
    rw [orient_affine_right, orient_self₂₃, mul_zero, add_zero]; nlinarith
  set E := orient u v w - orient u v p
  have hE : 0 < E := by linarith [hp.1]
  set α := (-orient u v p) / E
  have hα0 : 0 < α := div_pos (by linarith [hp.1]) hE
  have hα1 : α < 1 := by rw [div_lt_one hE]; linarith
  set z := α • w + (1 - α) • p
  have huz0 : orient u v z = 0 := by
    rw [orient_affine_right]
    have hEne : E ≠ 0 := ne_of_gt hE
    simp only [α]; field_simp [hEne]; unfold E; ring
  have huv_ne : u ≠ v := by intro h; rw [h, orient_self₂₃] at ho_auv; exact lt_irrefl 0 ho_auv
  obtain ⟨s, hs⟩ := line_param_of_orient_zero huv_ne huz0
  have hau_z : 0 < orient a u z := by
    rw [orient_affine_right]; nlinarith [hp.2.1]
  have hvb_z : 0 < orient v b z := by
    rw [orient_affine_right]; nlinarith [hp.2.2]
  have hs1 : s < 1 := by
    have : orient a u z = (1 - s) * orient a u v := by
      rw [hs, orient_affine_right, orient_self₂₃, mul_zero, zero_add]
    nlinarith
  have hs0 : 0 < s := by
    have : orient v b z = s * orient v b u := by
      rw [hs, orient_affine_right, orient_self₁₃, mul_zero, add_zero]
    have h1 : orient v b u = orient u v b := orient_cycle u v b
    nlinarith
  -- Express q - p as a positive multiple of p - z
  set c := (1 - μ) / (μ * α)
  have hc0 : 0 < c := div_pos (by linarith) (mul_pos hμ0 hα0)
  have hqp_rel : ∀ r : ℝ × ℝ, orient p q r = c * orient z p r := by
    intro r
    have hμne : μ ≠ 0 := ne_of_gt hμ0
    have hαne : α ≠ 0 := ne_of_gt hα0
    have hq_sub : q.1 - p.1 = c * (p.1 - z.1) ∧ q.2 - p.2 = c * (p.2 - z.2) := by
      have hp1 := congrArg Prod.fst hp_eq
      have hp2 := congrArg Prod.snd hp_eq
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp1 hp2
      have hz1 : p.1 - z.1 = α * (p.1 - w.1) := by
        simp only [z, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
      have hz2 : p.2 - z.2 = α * (p.2 - w.2) := by
        simp only [z, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
      have hpw1 : μ * (q.1 - p.1) = (1 - μ) * (p.1 - w.1) := by linarith
      have hpw2 : μ * (q.2 - p.2) = (1 - μ) * (p.2 - w.2) := by linarith
      constructor
      · rw [hz1]; simp only [c]; field_simp [hμne, hαne]; linarith
      · rw [hz2]; simp only [c]; field_simp [hμne, hαne]; linarith
    unfold orient
    rw [hq_sub.1, hq_sub.2]; ring
  have hzpu : orient z p u = (1 - s) * orient u v p := by
    have h1 : orient z p u = orient p u z := (orient_cycle z p u).symm
    rw [h1, hs, orient_affine_right, orient_self₂₃, mul_zero, zero_add]
    have h2 : orient p u v = orient u v p := by unfold orient; ring
    rw [h2]
  have hzpv : orient z p v = -s * orient u v p := by
    have h1 : orient z p v = orient p v z := (orient_cycle z p v).symm
    rw [h1, hs, orient_affine_right, orient_self₂₃, mul_zero, add_zero]
    have h2 : orient p v u = -orient u v p := by unfold orient; ring
    rw [h2]; ring
  rw [hqp_rel u, hqp_rel v, hzpu, hzpv]
  have hc1s : 0 < c * (1 - s) := mul_pos hc0 (by linarith)
  have hcs : 0 < c * s := mul_pos hc0 hs0
  exact ⟨by nlinarith [hp.1], by nlinarith [hp.1]⟩

private lemma vertical_separation_left {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p q r : ℝ × ℝ}
    (hp : inSpike x i p) (hq : inSpike x i q) (hr : inSpike x (i - 1) r)
    (hpq : vLt x i p q) :
    orient p q r < 0 := by
  have huv := vertical_separation_uv hk hcyc hp hq hpq
  have ha : orient p q (x (i - 1)) < 0 := by
    rw [show orient p q (x (i - 1)) = orient (x (i - 1)) p q by unfold orient; ring]; exact hpq.2
  have hcon := cycLt_consecutive_three hk i
  have hz1 : 0 < orient (x (i - 1)) (x ((i - 1) + 1)) (x (i + 1)) := by
    simpa [sub_add_cancel] using hcyc _ _ _ hcon.1
  have hz2 : 0 ≤ orient (x ((i - 1) - 1)) (x (i - 1)) (x (i + 1)) := by
    simpa [sub_add_cancel] using orient_edge_nonneg_vertex hk hcyc ((i - 1) - 1) (i + 1)
  have hz3 : 0 ≤ orient (x ((i - 1) + 1)) (x ((i - 1) + 2)) (x (i + 1)) := by
    rw [show (i - 1) + 2 = ((i - 1) + 1) + 1 by ring]
    exact orient_edge_nonneg_vertex hk hcyc ((i - 1) + 1) (i + 1)
  obtain ⟨t, s, ht0, ht1, hs0, hs1, hm⟩ := cross_open_seg_of_spike hk hcyc hr hz1 hz2 hz3
  have hcomb := congrArg (orient p q) hm
  simp only [sub_add_cancel] at hcomb
  rw [orient_affine_right, orient_affine_right] at hcomb
  nlinarith [huv.1, huv.2]

private lemma vertical_separation_right {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {p q r : ℝ × ℝ}
    (hp : inSpike x i p) (hq : inSpike x i q) (hr : inSpike x (i + 1) r)
    (hpq : vLt x i p q) :
    0 < orient p q r := by
  have huv := vertical_separation_uv hk hcyc hp hq hpq
  have hb : 0 < orient p q (x (i + 2)) := by
    rw [show orient p q (x (i + 2)) = orient (x (i + 2)) p q by unfold orient; ring]; exact hpq.1
  have hcon := cycLt_consecutive_three hk i
  have hz1 : 0 < orient (x (i + 1)) (x ((i + 1) + 1)) (x i) := by
    rw [show (i + 1) + 1 = i + 2 by ring, orient_cycle]
    exact hcyc _ _ _ hcon.2.1
  have hz2 : 0 ≤ orient (x ((i + 1) - 1)) (x (i + 1)) (x i) := by
    simpa [sub_add_cancel] using orient_edge_nonneg_vertex hk hcyc ((i + 1) - 1) i
  have hz3 : 0 ≤ orient (x ((i + 1) + 1)) (x ((i + 1) + 2)) (x i) := by
    rw [show (i + 1) + 2 = ((i + 1) + 1) + 1 by ring]
    exact orient_edge_nonneg_vertex hk hcyc ((i + 1) + 1) i
  obtain ⟨t, s, ht0, ht1, hs0, hs1, hm⟩ := cross_open_seg_of_spike hk hcyc hr hz1 hz2 hz3
  have hcomb := congrArg (orient p q) hm
  rw [show (i + 1) + 1 = i + 2 by ring] at hcomb
  rw [orient_affine_right, orient_affine_right] at hcomb
  nlinarith [huv.1, huv.2]

-- Horizontal Separation (HMPT Observation 3.4)
private lemma horizontal_separation {k : ℕ} [NeZero k] (hk : 6 ≤ k)
    {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i j : ZMod k} {p q r : ℝ × ℝ}
    (hp : inSpike x i p) (hr : inSpike x j r)
    (hj1 : j ≠ i - 1) (hj2 : j ≠ i) (hj3 : j ≠ i + 1)
    (hpq : hLt x i p q) :
    0 < orient p q r := by
  have hk4 : 4 ≤ k := by omega
  set a := x (i - 1); set u := x i; set v := x (i + 1); set b := x (i + 2)
  have hcon := cycLt_consecutive_three hk4 i
  have ho_aub : 0 < orient a u b := hcyc _ _ _ hcon.2.2.1
  have ho_vba : 0 < orient v b a := by
    rw [show orient v b a = orient a v b by unfold orient; ring]
    exact hcyc _ _ _ hcon.2.2.2
  have hba_ne : b ≠ a := by intro h; rw [h, orient_self₁₃] at ho_aub; exact lt_irrefl 0 ho_aub
  have hbp : 0 < orient b a p := orient_base_pos_of_inSpike hk4 hcyc hp
  have hbr : orient b a r < 0 := orient_base_neg_of_inSpike_far hk hcyc hr hj1 hj2 hj3
  have hrau : 0 < orient a u r := by
    have h := orient_edge_pos_of_inSpike_ne hk4 hcyc hr (Ne.symm hj1)
    simpa [sub_add_cancel] using h
  have hrvb : 0 < orient v b r := by
    have h := orient_edge_pos_of_inSpike_ne hk4 hcyc hr (Ne.symm hj3)
    rw [show (i + 1) + 1 = i + 2 by ring] at h
    exact h
  set D := orient b a p - orient b a r
  have hD : 0 < D := by linarith
  set t := orient b a p / D
  have ht0 : 0 < t := div_pos hbp hD
  have ht1 : t < 1 := by rw [div_lt_one hD]; linarith
  set w := t • r + (1 - t) • p
  have hw0 : orient b a w = 0 := by
    rw [orient_affine_right]
    have hDne : D ≠ 0 := ne_of_gt hD
    simp only [t]; field_simp [hDne]; unfold D; ring
  obtain ⟨s, hs⟩ := line_param_of_orient_zero hba_ne hw0
  have hau_w : 0 < orient a u w := by rw [orient_affine_right]; nlinarith [hp.2.1]
  have hvb_w : 0 < orient v b w := by rw [orient_affine_right]; nlinarith [hp.2.2]
  have hs0 : 0 < s := by
    have : orient a u w = s * orient a u b := by
      rw [hs, orient_affine_right, orient_self₁₃, mul_zero, add_zero]
    nlinarith
  have hs1 : s < 1 := by
    have : orient v b w = (1 - s) * orient v b a := by
      rw [hs, orient_affine_right, orient_self₂₃, mul_zero, zero_add]
    nlinarith
  have hcomb := congrArg (orient p q) hs
  rw [orient_affine_right, orient_affine_right, orient_self₁₃, mul_zero, add_zero] at hcomb
  have hpqa : 0 < orient p q a := by
    rw [show orient p q a = orient a p q by unfold orient; ring]; exact hpq.2
  have hpqb : 0 < orient p q b := by
    rw [show orient p q b = orient b p q by unfold orient; ring]; exact hpq.1
  nlinarith

-- ============================================================
-- Section F: Vertical/Horizontal Convex Chains and Gluing
-- ============================================================

-- Ordered chain helpers
private lemma isStrictChain_enum {α : Type*} [DecidableEq α] (r : α → α → Prop)
    (hirrefl : ∀ a, ¬ r a a) {S : Finset α}
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (hch : IsStrictChain r S) :
    ∃ e : Fin S.card ≃ S, ∀ i j : Fin S.card, i < j → r (e i).1 (e j).1 := by
  let rSub : S → S → Prop := fun a b => r a.1 b.1
  have hir : ∀ a : S, ¬ rSub a a := fun a => hirrefl a.1
  have htr : ∀ a b c : S, rSub a b → rSub b c → rSub a c :=
    fun a b c => htrans a.1 a.2 b.1 b.2 c.1 c.2
  have htri : ∀ a b : S, a ≠ b → rSub a b ∨ rSub b a :=
    fun a b hab => hch a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab)
  have hcu : (Finset.univ : Finset S).card = S.card := by rw [Finset.card_univ, Fintype.card_coe]
  obtain ⟨eU, heU⟩ := exists_sort_finset rSub hir htr htri S.card Finset.univ hcu
  let eFinUniv : (Finset.univ : Finset S) ≃ S :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, Finset.mem_univ z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨eU.trans eFinUniv, fun i j hij => heU i j hij⟩

-- Vertical Left/Right convex chains
private def IsVRight {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (R : Finset (ℝ × ℝ)) : Prop :=
  IsStrictChain (vLt x i) R ∧
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, vLt x i a b → vLt x i b c → 0 < orient a b c

private def IsVLeft {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (L : Finset (ℝ × ℝ)) : Prop :=
  IsStrictChain (vLt x i) L ∧
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, vLt x i a b → vLt x i b c → orient a b c < 0

private lemma convexPos_of_isVRight {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {P : Finset (ℝ × ℝ)} (hgen : GenPos P) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {R : Finset (ℝ × ℝ)} (hRP : R ⊆ P)
    (hRspike : ∀ p ∈ R, inSpike x i p) (hR : IsVRight x i R) :
    ConvexPos R := by
  obtain ⟨e, he⟩ := isStrictChain_enum (vLt x i) (vLt_irrefl x i)
    (fun a ha b hb c hc => vLt_trans hk hcyc (hRspike a ha) (hRspike b hb) (hRspike c hc)) hR.1
  let pts : Fin R.card → ℝ × ℝ := fun j => (e j).1
  have hinj : Function.Injective pts := fun a b hab => e.injective (Subtype.ext hab)
  have himg : (Finset.univ : Finset (Fin R.card)).image pts = R := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, pts]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
  rw [← himg]
  apply convexPos_of_mono_orient hinj (by rw [himg]; exact genPos_subset hgen hRP)
  left
  intro a _ b _ c _ hab hbc
  exact hR.2 (e a).1 (e a).2 (e b).1 (e b).2 (e c).1 (e c).2 (he a b hab) (he b c hbc)

private lemma convexPos_of_isVLeft {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {P : Finset (ℝ × ℝ)} (hgen : GenPos P) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {L : Finset (ℝ × ℝ)} (hLP : L ⊆ P)
    (hLspike : ∀ p ∈ L, inSpike x i p) (hL : IsVLeft x i L) :
    ConvexPos L := by
  obtain ⟨e, he⟩ := isStrictChain_enum (vLt x i) (vLt_irrefl x i)
    (fun a ha b hb c hc => vLt_trans hk hcyc (hLspike a ha) (hLspike b hb) (hLspike c hc)) hL.1
  let pts : Fin L.card → ℝ × ℝ := fun j => (e j).1
  have hinj : Function.Injective pts := fun a b hab => e.injective (Subtype.ext hab)
  have himg : (Finset.univ : Finset (Fin L.card)).image pts = L := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, pts]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
  rw [← himg]
  apply convexPos_of_mono_orient hinj (by rw [himg]; exact genPos_subset hgen hLP)
  right
  intro a _ b _ c _ hab hbc
  exact hL.2 (e a).1 (e a).2 (e b).1 (e b).2 (e c).1 (e c).2 (he a b hab) (he b c hbc)

private lemma convexPos_triple_with_base {a p q r : ℝ × ℝ}
    (hap : a ≠ p) (haq : a ≠ q) (har : a ≠ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : 0 < orient p q a) (h2 : 0 < orient q r a) (h3 : 0 < orient p r a)
    (h4 : 0 < orient p q r) :
    ConvexPos ({p, q, r, a} : Finset (ℝ × ℝ)) := by
  rw [convexPos_four_iff hpq hpr hap.symm hqr haq.symm har.symm]
  have hne1 : orient q r a ≠ 0 := ne_of_gt h2
  have hne2 : orient p r a ≠ 0 := ne_of_gt h3
  have hne3 : orient p q a ≠ 0 := ne_of_gt h1
  have hne4 : orient p q r ≠ 0 := ne_of_gt h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_mem_triple_of_same_side hne1 (by nlinarith)
  · apply not_mem_triple_of_same_side hne2
    rw [orient_swap₁₂ p q r, orient_swap₁₂ p q a]; nlinarith
  · have hset : ({p, q, a} : Set (ℝ × ℝ)) = {a, p, q} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have e1 : orient r a p = orient p r a := by unfold orient; ring
    have e2 : orient r a q = orient q r a := by unfold orient; ring
    have e3 : orient a p q = orient p q a := by unfold orient; ring
    apply not_mem_triple_of_same_side (by rw [e3]; exact hne3)
    rw [e1, e2]; nlinarith
  · have hset : ({p, q, r} : Set (ℝ × ℝ)) = {r, p, q} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have e1 : orient a r p = -orient p r a := by unfold orient; ring
    have e2 : orient a r q = -orient q r a := by unfold orient; ring
    have e3 : orient r p q = orient p q r := by unfold orient; ring
    apply not_mem_triple_of_same_side (by rw [e3]; exact hne4)
    rw [e1, e2]; nlinarith

private lemma convexPos_triple_with_base_neg {a p q r : ℝ × ℝ}
    (hap : a ≠ p) (haq : a ≠ q) (har : a ≠ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : orient p q a < 0) (h2 : orient q r a < 0) (h3 : orient p r a < 0)
    (h4 : orient p q r < 0) :
    ConvexPos ({p, q, r, a} : Finset (ℝ × ℝ)) := by
  rw [convexPos_four_iff hpq hpr hap.symm hqr haq.symm har.symm]
  have hne1 : orient q r a ≠ 0 := ne_of_lt h2
  have hne2 : orient p r a ≠ 0 := ne_of_lt h3
  have hne3 : orient p q a ≠ 0 := ne_of_lt h1
  have hne4 : orient p q r ≠ 0 := ne_of_lt h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_mem_triple_of_same_side hne1 (by nlinarith)
  · apply not_mem_triple_of_same_side hne2
    rw [orient_swap₁₂ p q r, orient_swap₁₂ p q a]; nlinarith
  · have hset : ({p, q, a} : Set (ℝ × ℝ)) = {a, p, q} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have e1 : orient r a p = orient p r a := by unfold orient; ring
    have e2 : orient r a q = orient q r a := by unfold orient; ring
    have e3 : orient a p q = orient p q a := by unfold orient; ring
    apply not_mem_triple_of_same_side (by rw [e3]; exact hne3)
    rw [e1, e2]; nlinarith
  · have hset : ({p, q, r} : Set (ℝ × ℝ)) = {r, p, q} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have e1 : orient a r p = -orient p r a := by unfold orient; ring
    have e2 : orient a r q = -orient q r a := by unfold orient; ring
    have e3 : orient r p q = orient p q r := by unfold orient; ring
    apply not_mem_triple_of_same_side (by rw [e3]; exact hne4)
    rw [e1, e2]; nlinarith

-- Helper to sort a 3-element chain
private lemma chain_three_sorted {α : Type*} [DecidableEq α] {r : α → α → Prop} {S : Finset α}
    (hch : IsStrictChain r S) {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htrans : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, r u v → r v w → r u w) :
    ∃ p q t : α, ({p, q, t} : Finset α) = {a, b, c} ∧ p ∈ S ∧ q ∈ S ∧ t ∈ S ∧
      r p q ∧ r q t ∧ r p t := by
  have hmk : ∀ p q t : α, ({p, q, t} : Finset α) = {a, b, c} → p ∈ S → q ∈ S → t ∈ S →
      r p q → r q t →
      ∃ p' q' t' : α, ({p', q', t'} : Finset α) = {a, b, c} ∧ p' ∈ S ∧ q' ∈ S ∧ t' ∈ S ∧
        r p' q' ∧ r q' t' ∧ r p' t' :=
    fun p q t hset hp hq ht hpq hqt => ⟨p, q, t, hset, hp, hq, ht, hpq, hqt, htrans p hp q hq t ht hpq hqt⟩
  rcases hch a ha b hb hab with h1 | h1 <;>
  rcases hch b hb c hc hbc with h2 | h2 <;>
  rcases hch a ha c hc hac with h3 | h3
  · exact hmk a b c rfl ha hb hc h1 h2
  · exact hmk a b c rfl ha hb hc h1 h2
  · exact hmk a c b (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) ha hc hb h3 h2
  · exact hmk c a b (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hc ha hb h3 h1
  · exact hmk b a c (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hb ha hc h1 h3
  · exact hmk b c a (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hb hc ha h2 h3
  · exact hmk c b a (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hc hb ha h2 h1
  · exact hmk c b a (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hc hb ha h2 h1

-- HMPT Observation 3.5: Joining a right vertical chain in P_i and left vertical chain in P_{i+1}
private lemma joining_verticals {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {P : Finset (ℝ × ℝ)} (hgen : GenPos P) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {R L : Finset (ℝ × ℝ)}
    (hRP : R ⊆ P) (hLP : L ⊆ P)
    (hRspike : ∀ p ∈ R, inSpike x i p)
    (hLspike : ∀ p ∈ L, inSpike x (i + 1) p)
    (hR : IsVRight x i R) (hL : IsVLeft x (i + 1) L) :
    ConvexPos (R ∪ L) := by
  have hRLgen : GenPos (R ∪ L) := genPos_subset hgen (Finset.union_subset hRP hLP)
  have hdisj : Disjoint R L := by
    rw [Finset.disjoint_left]
    intro p hpR hpL
    have heq := inSpike_unique hk hcyc (hRspike p hpR) (hLspike p hpL)
    have h1 : (1 : ZMod k) = 0 := by linear_combination -heq
    have hv := congrArg ZMod.val h1
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  apply prove_claim_2 _ hRLgen
  intro Q hQsub hQcard
  set QR := Q ∩ R
  set QL := Q ∩ L
  have hQunion : QR ∪ QL = Q := by
    ext p; simp only [QR, QL, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hp => (Finset.mem_union.mp (hQsub hp)).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)⟩
  have hQRQL_disj : Disjoint QR QL :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  have hsum : QR.card + QL.card = 4 := by
    rw [← Finset.card_union_of_disjoint hQRQL_disj, hQunion, hQcard]
  have hcases : QR.card = 4 ∨ QL.card = 4 ∨ (QR.card = 2 ∧ QL.card = 2) ∨
      (QR.card = 3 ∧ QL.card = 1) ∨ (QR.card = 1 ∧ QL.card = 3) := by omega
  rcases hcases with h40 | h04 | ⟨h2, h2'⟩ | ⟨h3, h1⟩ | ⟨h1, h3⟩
  · have hQR : Q ⊆ R := by
      have : QR = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]; exact Finset.inter_subset_right
    exact convexPos_subset (convexPos_of_isVRight hk hgen hcyc hRP hRspike hR) hQR
  · have hQL : Q ⊆ L := by
      have : QL = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]; exact Finset.inter_subset_right
    exact convexPos_subset (convexPos_of_isVLeft hk hgen hcyc hLP hLspike hL) hQL
  · obtain ⟨r1, r2, hr12, hQR_eq⟩ := Finset.card_eq_two.mp h2
    obtain ⟨l1, l2, hl12, hQL_eq⟩ := Finset.card_eq_two.mp h2'
    have hr1QR : r1 ∈ QR := by rw [hQR_eq]; simp
    have hr2QR : r2 ∈ QR := by rw [hQR_eq]; simp
    have hl1QL : l1 ∈ QL := by rw [hQL_eq]; simp
    have hl2QL : l2 ∈ QL := by rw [hQL_eq]; simp
    have hr1R : r1 ∈ R := Finset.inter_subset_right hr1QR
    have hr2R : r2 ∈ R := Finset.inter_subset_right hr2QR
    have hl1L : l1 ∈ L := Finset.inter_subset_right hl1QL
    have hl2L : l2 ∈ L := Finset.inter_subset_right hl2QL
    have hQeq : Q = {r1, r2, l1, l2} := by
      rw [← hQunion, hQR_eq, hQL_eq]; ext z; simp; tauto
    have hrl11 : r1 ≠ l1 := fun h => Finset.disjoint_left.mp hdisj hr1R (h ▸ hl1L)
    have hrl12 : r1 ≠ l2 := fun h => Finset.disjoint_left.mp hdisj hr1R (h ▸ hl2L)
    have hrl21 : r2 ≠ l1 := fun h => Finset.disjoint_left.mp hdisj hr2R (h ▸ hl1L)
    have hrl22 : r2 ≠ l2 := fun h => Finset.disjoint_left.mp hdisj hr2R (h ▸ hl2L)
    rw [hQeq, convexPos_four_iff hr12 hrl11 hrl12 hrl21 hrl22 hl12]
    have hRsep : 0 < orient r1 r2 l1 * orient r1 r2 l2 := by
      rcases hR.1 r1 hr1R r2 hr2R hr12 with hlt | hlt
      · have s1 := vertical_separation_right hk hcyc (hRspike r1 hr1R) (hRspike r2 hr2R) (hLspike l1 hl1L) hlt
        have s2 := vertical_separation_right hk hcyc (hRspike r1 hr1R) (hRspike r2 hr2R) (hLspike l2 hl2L) hlt
        nlinarith
      · have s1 := vertical_separation_right hk hcyc (hRspike r2 hr2R) (hRspike r1 hr1R) (hLspike l1 hl1L) hlt
        have s2 := vertical_separation_right hk hcyc (hRspike r2 hr2R) (hRspike r1 hr1R) (hLspike l2 hl2L) hlt
        have e1 : orient r1 r2 l1 = -orient r2 r1 l1 := orient_swap₁₂ r2 r1 l1
        have e2 : orient r1 r2 l2 = -orient r2 r1 l2 := orient_swap₁₂ r2 r1 l2
        rw [e1, e2]; nlinarith
    have hLsep : 0 < orient l1 l2 r1 * orient l1 l2 r2 := by
      have hsp1 : inSpike x ((i + 1) - 1) r1 := by simpa using hRspike r1 hr1R
      have hsp2 : inSpike x ((i + 1) - 1) r2 := by simpa using hRspike r2 hr2R
      rcases hL.1 l1 hl1L l2 hl2L hl12 with hlt | hlt
      · have s1 := vertical_separation_left hk hcyc (hLspike l1 hl1L) (hLspike l2 hl2L) hsp1 hlt
        have s2 := vertical_separation_left hk hcyc (hLspike l1 hl1L) (hLspike l2 hl2L) hsp2 hlt
        nlinarith
      · have s1 := vertical_separation_left hk hcyc (hLspike l2 hl2L) (hLspike l1 hl1L) hsp1 hlt
        have s2 := vertical_separation_left hk hcyc (hLspike l2 hl2L) (hLspike l1 hl1L) hsp2 hlt
        have e1 : orient l1 l2 r1 = -orient l2 l1 r1 := orient_swap₁₂ l2 l1 r1
        have e2 : orient l1 l2 r2 = -orient l2 l1 r2 := orient_swap₁₂ l2 l1 r2
        rw [e1, e2]; nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact not_mem_triple_of_same_side
        (orient_ne_zero_of_genPos hgen (hRP hr2R) (hLP hl1L) (hLP hl2L) hrl21 hl12 hrl22) hRsep
    · apply not_mem_triple_of_same_side
        (orient_ne_zero_of_genPos hgen (hRP hr1R) (hLP hl1L) (hLP hl2L) hrl11 hl12 hrl12)
      rw [orient_swap₁₂ r1 r2 l1, orient_swap₁₂ r1 r2 l2]; linarith
    · have hset : ({r1, r2, l2} : Set (ℝ × ℝ)) = {l2, r1, r2} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      exact not_mem_triple_of_same_side
        (orient_ne_zero_of_genPos hgen (hLP hl2L) (hRP hr1R) (hRP hr2R) hrl12.symm hr12 hrl22.symm) hLsep
    · have hset : ({r1, r2, l1} : Set (ℝ × ℝ)) = {l1, r1, r2} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      apply not_mem_triple_of_same_side
        (orient_ne_zero_of_genPos hgen (hLP hl1L) (hRP hr1R) (hRP hr2R) hrl11.symm hr12 hrl21.symm)
      rw [orient_swap₁₂ l1 l2 r1, orient_swap₁₂ l1 l2 r2]; linarith
  · obtain ⟨a, b, c, hab, hac, hbc, hQR_eq⟩ := Finset.card_eq_three.mp h3
    obtain ⟨l, hQL_eq⟩ := Finset.card_eq_one.mp h1
    have haQR : a ∈ QR := by rw [hQR_eq]; simp
    have hbQR : b ∈ QR := by rw [hQR_eq]; simp
    have hcQR : c ∈ QR := by rw [hQR_eq]; simp
    have hlQL : l ∈ QL := by rw [hQL_eq]; simp
    have haR : a ∈ R := Finset.inter_subset_right haQR
    have hbR : b ∈ R := Finset.inter_subset_right hbQR
    have hcR : c ∈ R := Finset.inter_subset_right hcQR
    have hlL : l ∈ L := Finset.inter_subset_right hlQL
    obtain ⟨p1, p2, p3, hset3, hp1R, hp2R, hp3R, h12, h23, h13⟩ :=
      chain_three_sorted hR.1 haR hbR hcR hab hac hbc
        (fun u hu v hv w hw => vLt_trans hk hcyc (hRspike u hu) (hRspike v hv) (hRspike w hw))
    have hQeq : Q = {p1, p2, p3, l} := by
      rw [← hQunion, hQR_eq, hQL_eq, ← hset3]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hQeq]
    have hp12 : p1 ≠ p2 := fun h => vLt_irrefl x i p1 (h ▸ h12)
    have hp13 : p1 ≠ p3 := fun h => vLt_irrefl x i p1 (h ▸ h13)
    have hp23 : p2 ≠ p3 := fun h => vLt_irrefl x i p2 (h ▸ h23)
    have hlp1 : l ≠ p1 := fun h => Finset.disjoint_left.mp hdisj hp1R (h ▸ hlL)
    have hlp2 : l ≠ p2 := fun h => Finset.disjoint_left.mp hdisj hp2R (h ▸ hlL)
    have hlp3 : l ≠ p3 := fun h => Finset.disjoint_left.mp hdisj hp3R (h ▸ hlL)
    exact convexPos_triple_with_base hlp1 hlp2 hlp3 hp12 hp13 hp23
      (vertical_separation_right hk hcyc (hRspike p1 hp1R) (hRspike p2 hp2R) (hLspike l hlL) h12)
      (vertical_separation_right hk hcyc (hRspike p2 hp2R) (hRspike p3 hp3R) (hLspike l hlL) h23)
      (vertical_separation_right hk hcyc (hRspike p1 hp1R) (hRspike p3 hp3R) (hLspike l hlL) h13)
      (hR.2 p1 hp1R p2 hp2R p3 hp3R h12 h23)
  · obtain ⟨r, hQR_eq⟩ := Finset.card_eq_one.mp h1
    obtain ⟨a, b, c, hab, hac, hbc, hQL_eq⟩ := Finset.card_eq_three.mp h3
    have hrQR : r ∈ QR := by rw [hQR_eq]; simp
    have haQL : a ∈ QL := by rw [hQL_eq]; simp
    have hbQL : b ∈ QL := by rw [hQL_eq]; simp
    have hcQL : c ∈ QL := by rw [hQL_eq]; simp
    have hrR : r ∈ R := Finset.inter_subset_right hrQR
    have haL : a ∈ L := Finset.inter_subset_right haQL
    have hbL : b ∈ L := Finset.inter_subset_right hbQL
    have hcL : c ∈ L := Finset.inter_subset_right hcQL
    obtain ⟨p1, p2, p3, hset3, hp1L, hp2L, hp3L, h12, h23, h13⟩ :=
      chain_three_sorted hL.1 haL hbL hcL hab hac hbc
        (fun u hu v hv w hw => vLt_trans hk hcyc (hLspike u hu) (hLspike v hv) (hLspike w hw))
    have hQeq : Q = {p1, p2, p3, r} := by
      rw [← hQunion, hQR_eq, hQL_eq, ← hset3]; ext z; simp; tauto
    rw [hQeq]
    have hp12 : p1 ≠ p2 := fun h => vLt_irrefl x (i + 1) p1 (h ▸ h12)
    have hp13 : p1 ≠ p3 := fun h => vLt_irrefl x (i + 1) p1 (h ▸ h13)
    have hp23 : p2 ≠ p3 := fun h => vLt_irrefl x (i + 1) p2 (h ▸ h23)
    have hrp1 : r ≠ p1 := fun h => Finset.disjoint_left.mp hdisj hrR (h ▸ hp1L)
    have hrp2 : r ≠ p2 := fun h => Finset.disjoint_left.mp hdisj hrR (h ▸ hp2L)
    have hrp3 : r ≠ p3 := fun h => Finset.disjoint_left.mp hdisj hrR (h ▸ hp3L)
    have hspr : inSpike x ((i + 1) - 1) r := by simpa using hRspike r hrR
    exact convexPos_triple_with_base_neg hrp1 hrp2 hrp3 hp12 hp13 hp23
      (vertical_separation_left hk hcyc (hLspike p1 hp1L) (hLspike p2 hp2L) hspr h12)
      (vertical_separation_left hk hcyc (hLspike p2 hp2L) (hLspike p3 hp3L) hspr h23)
      (vertical_separation_left hk hcyc (hLspike p1 hp1L) (hLspike p3 hp3L) hspr h13)
      (hL.2 p1 hp1L p2 hp2L p3 hp3L h12 h23)

-- Horizontal Inner/Outer convex chains
private def IsHInner {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (A : Finset (ℝ × ℝ)) : Prop :=
  IsStrictChain (hLt x i) A ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, hLt x i a b → hLt x i b c → 0 < orient a b c

private def IsHOuter {k : ℕ} [NeZero k] (x : ZMod k → ℝ × ℝ) (i : ZMod k) (B : Finset (ℝ × ℝ)) : Prop :=
  IsStrictChain (hLt x i) B ∧
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, hLt x i a b → hLt x i b c → orient a b c < 0

private lemma convexPos_of_isHInner {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {P : Finset (ℝ × ℝ)} (hgen : GenPos P) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {A : Finset (ℝ × ℝ)} (hAP : A ⊆ P)
    (hAspike : ∀ p ∈ A, inSpike x i p) (hA : IsHInner x i A) :
    ConvexPos A := by
  obtain ⟨e, he⟩ := isStrictChain_enum (hLt x i) (hLt_irrefl x i)
    (fun a ha b hb c hc => hLt_trans hk hcyc (hAspike a ha) (hAspike b hb) (hAspike c hc)) hA.1
  let pts : Fin A.card → ℝ × ℝ := fun j => (e j).1
  have hinj : Function.Injective pts := fun a b hab => e.injective (Subtype.ext hab)
  have himg : (Finset.univ : Finset (Fin A.card)).image pts = A := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, pts]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
  rw [← himg]
  apply convexPos_of_mono_orient hinj (by rw [himg]; exact genPos_subset hgen hAP)
  left
  intro a _ b _ c _ hab hbc
  exact hA.2 (e a).1 (e a).2 (e b).1 (e b).2 (e c).1 (e c).2 (he a b hab) (he b c hbc)

private lemma convexPos_of_isHOuter {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {P : Finset (ℝ × ℝ)} (hgen : GenPos P) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    {i : ZMod k} {B : Finset (ℝ × ℝ)} (hBP : B ⊆ P)
    (hBspike : ∀ p ∈ B, inSpike x i p) (hB : IsHOuter x i B) :
    ConvexPos B := by
  obtain ⟨e, he⟩ := isStrictChain_enum (hLt x i) (hLt_irrefl x i)
    (fun a ha b hb c hc => hLt_trans hk hcyc (hBspike a ha) (hBspike b hb) (hBspike c hc)) hB.1
  let pts : Fin B.card → ℝ × ℝ := fun j => (e j).1
  have hinj : Function.Injective pts := fun a b hab => e.injective (Subtype.ext hab)
  have himg : (Finset.univ : Finset (Fin B.card)).image pts = B := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, pts]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
  rw [← himg]
  apply convexPos_of_mono_orient hinj (by rw [himg]; exact genPos_subset hgen hBP)
  right
  intro a _ b _ c _ hab hbc
  exact hB.2 (e a).1 (e a).2 (e b).1 (e b).2 (e c).1 (e c).2 (he a b hab) (he b c hbc)

-- HMPT Observation 3.7: Joining inner horizontal chains across non-adjacent spikes
private lemma joining_horizontals {k : ℕ} [NeZero k] (hk : 6 ≤ k)
    {P : Finset (ℝ × ℝ)} (hgen : GenPos P) {x : ZMod k → ℝ × ℝ}
    (hcyc : ∀ a b c : ZMod k, CycLt a b c → 0 < orient (x a) (x b) (x c))
    (I : Finset (ZMod k))
    (hnonadj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ≠ i - 1 ∧ j ≠ i + 1)
    (A : ZMod k → Finset (ℝ × ℝ))
    (hAP : ∀ i ∈ I, A i ⊆ P)
    (hAspike : ∀ i ∈ I, ∀ p ∈ A i, inSpike x i p)
    (hAinner : ∀ i ∈ I, IsHInner x i (A i)) :
    ConvexPos (I.biUnion A) := by
  have hk4 : 4 ≤ k := by omega
  have hUsub : I.biUnion A ⊆ P := Finset.biUnion_subset.mpr hAP
  apply prove_claim_2 _ (genPos_subset hgen hUsub)
  intro Q hQsub hQcard p hpQ hmem
  obtain ⟨i, hiI, hpAi⟩ := Finset.mem_biUnion.mp (hQsub hpQ)
  set Qi := Q ∩ A i
  have hpQi : p ∈ Qi := Finset.mem_inter.mpr ⟨hpQ, hpAi⟩
  have hQi_le : Qi.card ≤ 4 := by rw [← hQcard]; exact Finset.card_le_card Finset.inter_subset_left
  have hQi_pos : 1 ≤ Qi.card := Finset.card_pos.mpr ⟨p, hpQi⟩
  have hcases : Qi.card = 4 ∨ Qi.card = 3 ∨ Qi.card = 2 ∨ Qi.card = 1 := by omega
  rcases hcases with h4 | h3 | h2 | h1
  · have hQsubAi : Q ⊆ A i := by
      have : Qi = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]; exact Finset.inter_subset_right
    exact convexPos_subset (convexPos_of_isHInner hk4 hgen hcyc (hAP i hiI) (hAspike i hiI) (hAinner i hiI))
      hQsubAi p hpQ hmem
  · -- 3 points in A i, 1 point r in A j (j ≠ i)
    obtain ⟨a, b, c, hab, hac, hbc, hQi_eq⟩ := Finset.card_eq_three.mp h3
    have hrest_card : (Q \ Qi).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, hQcard, h3]
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hrest_card
    have hrQ : r ∈ Q := (Finset.mem_sdiff.mp (by rw [hr_eq]; simp)).1
    have hrnotQi : r ∉ Qi := (Finset.mem_sdiff.mp (by rw [hr_eq]; simp)).2
    obtain ⟨j, hjI, hrAj⟩ := Finset.mem_biUnion.mp (hQsub hrQ)
    have hji : j ≠ i := fun h => hrnotQi (Finset.mem_inter.mpr ⟨hrQ, h ▸ hrAj⟩)
    have hna := hnonadj i hiI j hjI hji.symm
    have haQi : a ∈ Qi := by rw [hQi_eq]; simp
    have hbQi : b ∈ Qi := by rw [hQi_eq]; simp
    have hcQi : c ∈ Qi := by rw [hQi_eq]; simp
    have haA : a ∈ A i := Finset.inter_subset_right haQi
    have hbA : b ∈ A i := Finset.inter_subset_right hbQi
    have hcA : c ∈ A i := Finset.inter_subset_right hcQi
    obtain ⟨p1, p2, p3, hset3, hp1A, hp2A, hp3A, h12, h23, h13⟩ :=
      chain_three_sorted (hAinner i hiI).1 haA hbA hcA hab hac hbc
        (fun u hu v hv w hw => hLt_trans hk4 hcyc (hAspike i hiI u hu) (hAspike i hiI v hv) (hAspike i hiI w hw))
    have hQeq : Q = {p1, p2, p3, r} := by
      have hu : Qi ∪ (Q \ Qi) = Q := Finset.union_sdiff_of_subset Finset.inter_subset_left
      rw [← hu, hr_eq, hQi_eq, ← hset3]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hp12 : p1 ≠ p2 := fun h => hLt_irrefl x i p1 (h ▸ h12)
    have hp13 : p1 ≠ p3 := fun h => hLt_irrefl x i p1 (h ▸ h13)
    have hp23 : p2 ≠ p3 := fun h => hLt_irrefl x i p2 (h ▸ h23)
    have hrp1 : r ≠ p1 := fun h => hji (inSpike_unique hk4 hcyc (hAspike j hjI r hrAj) (h ▸ hAspike i hiI p1 hp1A))
    have hrp2 : r ≠ p2 := fun h => hji (inSpike_unique hk4 hcyc (hAspike j hjI r hrAj) (h ▸ hAspike i hiI p2 hp2A))
    have hrp3 : r ≠ p3 := fun h => hji (inSpike_unique hk4 hcyc (hAspike j hjI r hrAj) (h ▸ hAspike i hiI p3 hp3A))
    have hconv4 := convexPos_triple_with_base hrp1 hrp2 hrp3 hp12 hp13 hp23
      (horizontal_separation hk hcyc (hAspike i hiI p1 hp1A) (hAspike j hjI r hrAj) hna.1 hji hna.2 h12)
      (horizontal_separation hk hcyc (hAspike i hiI p2 hp2A) (hAspike j hjI r hrAj) hna.1 hji hna.2 h23)
      (horizontal_separation hk hcyc (hAspike i hiI p1 hp1A) (hAspike j hjI r hrAj) hna.1 hji hna.2 h13)
      ((hAinner i hiI).2 p1 hp1A p2 hp2A p3 hp3A h12 h23)
    rw [← hQeq] at hconv4
    exact hconv4 p hpQ hmem
  · -- 2 points in A i (p and q), 2 points r, s in other spikes
    have hQi_er : (Qi.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpQi, h2]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hQi_er
    have hqp : q ≠ p := (Finset.mem_erase.mp (by rw [hq_eq]; simp)).1
    have hqQi : q ∈ Qi := (Finset.mem_erase.mp (by rw [hq_eq]; simp)).2
    have hqQ : q ∈ Q := Finset.inter_subset_left hqQi
    have hqAi : q ∈ A i := Finset.inter_subset_right hqQi
    have hrest_card : (Q \ Qi).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, hQcard, h2]
    obtain ⟨r, s, hrs, hrs_eq⟩ := Finset.card_eq_two.mp hrest_card
    have hrQ : r ∈ Q := (Finset.mem_sdiff.mp (by rw [hrs_eq]; simp)).1
    have hsQ : s ∈ Q := (Finset.mem_sdiff.mp (by rw [hrs_eq]; simp)).1
    have hrnotQi : r ∉ Qi := (Finset.mem_sdiff.mp (by rw [hrs_eq]; simp)).2
    have hsnotQi : s ∉ Qi := (Finset.mem_sdiff.mp (by rw [hrs_eq]; simp)).2
    obtain ⟨jr, hjrI, hrA⟩ := Finset.mem_biUnion.mp (hQsub hrQ)
    obtain ⟨js, hjsI, hsA⟩ := Finset.mem_biUnion.mp (hQsub hsQ)
    have hjri : jr ≠ i := fun h => hrnotQi (Finset.mem_inter.mpr ⟨hrQ, h ▸ hrA⟩)
    have hjsi : js ≠ i := fun h => hsnotQi (Finset.mem_inter.mpr ⟨hsQ, h ▸ hsA⟩)
    have hnar := hnonadj i hiI jr hjrI hjri.symm
    have hnas := hnonadj i hiI js hjsI hjsi.symm
    have hQr : r ≠ q := fun h => hrnotQi (h ▸ hqQi)
    have hQs : s ≠ q := fun h => hsnotQi (h ▸ hqQi)
    have her_eq : ((Q.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = {q, r, s} := by
      have hQi2 : Qi = {p, q} := by
        have := Finset.insert_erase hpQi; rw [hq_eq] at this; exact this.symm
      have hQu : Q = {p, q, r, s} := by
        have hu : Qi ∪ (Q \ Qi) = Q := Finset.union_sdiff_of_subset Finset.inter_subset_left
        rw [← hu, hrs_eq, hQi2]; ext z; simp; tauto
      have hpr : p ≠ r := fun h => hrnotQi (h ▸ hpQi)
      have hps : p ≠ s := fun h => hsnotQi (h ▸ hpQi)
      ext z
      simp only [Finset.mem_coe, Finset.mem_erase, hQu, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hqp, Or.inr (Or.inl rfl)⟩
        · exact ⟨hpr.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hps.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [her_eq] at hmem
    have hsame : 0 < orient p q r * orient p q s := by
      rcases (hAinner i hiI).1 p hpAi q hqAi hqp.symm with hlt | hlt
      · have sr := horizontal_separation hk hcyc (hAspike i hiI p hpAi) (hAspike jr hjrI r hrA) hnar.1 hjri hnar.2 hlt
        have ss := horizontal_separation hk hcyc (hAspike i hiI p hpAi) (hAspike js hjsI s hsA) hnas.1 hjsi hnas.2 hlt
        nlinarith
      · have sr := horizontal_separation hk hcyc (hAspike i hiI q hqAi) (hAspike jr hjrI r hrA) hnar.1 hjri hnar.2 hlt
        have ss := horizontal_separation hk hcyc (hAspike i hiI q hqAi) (hAspike js hjsI s hsA) hnas.1 hjsi hnas.2 hlt
        have er : orient p q r = -orient q p r := orient_swap₁₂ q p r
        have es : orient p q s = -orient q p s := orient_swap₁₂ q p s
        rw [er, es]; nlinarith
    exact not_mem_triple_of_same_side
      (orient_ne_zero_of_genPos hgen (hAP i hiI hqAi) (hAP jr hjrI hrA) (hAP js hjsI hsA)
        hQr.symm hrs hQs.symm) hsame hmem
  · -- Only p in A i; all q ∈ Q.erase p lie in other spikes, separated by edge x i → x (i + 1)
    apply not_mem_convexHull_of_orient_sep (u := x i) (v := x (i + 1)) (hAspike i hiI p hpAi).1 _ hmem
    intro q hqer
    have hqp : q ≠ p := (Finset.mem_erase.mp hqer).1
    have hqQ : q ∈ Q := (Finset.mem_erase.mp hqer).2
    obtain ⟨j, hjI, hqAj⟩ := Finset.mem_biUnion.mp (hQsub hqQ)
    have hji : j ≠ i := by
      intro h
      have hqQi : q ∈ Qi := Finset.mem_inter.mpr ⟨hqQ, h ▸ hqAj⟩
      have hQi1 : Qi = {p} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hpQi, fun z hz => by
        by_contra hzp
        have h2 : ({p, z} : Finset (ℝ × ℝ)).card ≤ Qi.card := Finset.card_le_card (by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
        rw [Finset.card_pair (Ne.symm hzp)] at h2; omega⟩
      rw [hQi1, Finset.mem_singleton] at hqQi
      exact hqp hqQi
    exact (orient_edge_pos_of_inSpike_ne hk4 hcyc (hAspike j hjI q hqAj) hji.symm).le

-- ============================================================
-- Section G: Combining Bounds and Proving Audit.A2717.claim_1
-- ============================================================

private lemma chain_ramsey_bound {N : ℕ} (hN : 1 ≤ N)
    (c : Fin N → Fin N → Fin N → Bool) (hc : IsTrans3 c) :
    ∃ (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧
      (∃ S : Finset (Fin N), S.card = a ∧ IsMonoClique c true S) ∧
      (∃ T : Finset (Fin N), T.card = b ∧ IsMonoClique c false T) ∧
      N ≤ (a + b - 2).choose (a - 1) := by
  classical
  set Tsets := (Finset.univ : Finset (Fin N)).powerset.filter (fun S => IsMonoClique c true S)
  set Fsets := (Finset.univ : Finset (Fin N)).powerset.filter (fun S => IsMonoClique c false S)
  have h1mem : ({⟨0, by omega⟩} : Finset (Fin N)) ∈ Tsets := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, isMonoClique_of_card_le_two (by simp)⟩
  have h2mem : ({⟨0, by omega⟩} : Finset (Fin N)) ∈ Fsets := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, isMonoClique_of_card_le_two (by simp)⟩
  obtain ⟨Smax, hSmem, hSmax⟩ := Finset.exists_max_image Tsets Finset.card ⟨_, h1mem⟩
  obtain ⟨Tmax, hTmem, hTmax⟩ := Finset.exists_max_image Fsets Finset.card ⟨_, h2mem⟩
  set a := Smax.card
  set b := Tmax.card
  have ha1 : 1 ≤ a := by
    have := hSmax {⟨0, by omega⟩} h1mem; simp at this; exact this
  have hb1 : 1 ≤ b := by
    have := hTmax {⟨0, by omega⟩} h2mem; simp at this; exact this
  refine ⟨a, b, ha1, hb1, ⟨Smax, rfl, (Finset.mem_filter.mp hSmem).2⟩,
    ⟨Tmax, rfl, (Finset.mem_filter.mp hTmem).2⟩, ?_⟩
  by_contra hgt
  have hlt : ((a + 1) + (b + 1) - 4).choose ((a + 1) - 2) < N := by
    have e1 : (a + 1) + (b + 1) - 4 = a + b - 2 := by omega
    have e2 : (a + 1) - 2 = a - 1 := by omega
    rw [e1, e2]; omega
  rcases transitive_ramsey (by omega : 2 ≤ a + 1) (by omega : 2 ≤ b + 1) hlt c hc with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · have := hSmax S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSmono⟩)
    omega
  · have := hTmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hTmono⟩)
    omega

private lemma choose_le_pow_nat (m r : ℕ) : m.choose r ≤ m ^ r := by
  have h1 : m.descFactorial r = r.factorial * m.choose r := Nat.descFactorial_eq_factorial_mul_choose m r
  have h2 : m.descFactorial r ≤ m ^ r := Nat.descFactorial_le_pow m r
  have h3 : 1 ≤ r.factorial := Nat.factorial_pos r
  calc m.choose r = 1 * m.choose r := (one_mul _).symm
    _ ≤ r.factorial * m.choose r := Nat.mul_le_mul_right _ h3
    _ = m.descFactorial r := h1.symm
    _ ≤ m ^ r := h2

private lemma hmpt_nat_bound {P : Finset (ℝ × ℝ)} {n m : ℕ}
    (hgen : GenPos P) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hN : 4 ^ (2 * (2 * m)) ≤ P.card)
    (hno : ∀ S ⊆ P, S.card = n → ¬ ConvexPos S) :
    P.card ^ (2 * m) ≤ 2 ^ (8 * (2 * m) ^ 2 + (2 * m) * n) * (2 * n) ^ (2 * n) := by
  classical
  set k := 2 * m
  have hk6 : 6 ≤ k := by omega
  have hk4 : 4 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  obtain ⟨x, hxP, hcyc, hprod⟩ := exists_spike_cluster (k := k) hgen hk6 hN
  set Pi : ZMod k → Finset (ℝ × ℝ) := fun i => spikeSet P x i
  have hPi_mem : ∀ i p, p ∈ Pi i ↔ p ∈ P ∧ inSpike x i p := fun i p => mem_spikeSet
  have hPi_subP : ∀ i, Pi i ⊆ P := fun i p hp => (hPi_mem i p).mp hp |>.1
  have hPi_pos : ∀ i : ZMod k, 1 ≤ (Pi i).card := by
    intro i
    by_contra h0
    have hz : (Pi i).card = 0 := by omega
    have hprod0 : (∏ j : ZMod k, (Pi j).card) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hprod0, mul_zero] at hprod
    have hPpos : 0 < P.card := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hN
    have hNpos : 0 < P.card ^ k := Nat.pow_pos hPpos
    omega
  -- For each spike i, extract maximal vLt-chain and hLt-chain, and bound |Pi i| ≤ v_i * h_i
  have hex_vh : ∀ i : ZMod k,
      ∃ (Cv Ch : Finset (ℝ × ℝ)),
        Cv ⊆ Pi i ∧ Ch ⊆ Pi i ∧
        IsStrictChain (vLt x i) Cv ∧ IsStrictChain (hLt x i) Ch ∧
        1 ≤ Cv.card ∧ 1 ≤ Ch.card ∧
        (Pi i).card ≤ Cv.card * Ch.card := by
    intro i
    set Vchains := (Pi i).powerset.filter (fun C => IsStrictChain (vLt x i) C)
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (hPi_pos i)
    have h0mem : ({p0} : Finset (ℝ × ℝ)) ∈ Vchains := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.singleton_subset_iff.mpr hp0, fun a ha b hb hab => by
        simp at ha hb; exact absurd (ha.trans hb.symm) hab⟩
    obtain ⟨Cv, hCvmem, hCvmax⟩ := Finset.exists_max_image Vchains Finset.card ⟨_, h0mem⟩
    have hCvsub : Cv ⊆ Pi i := Finset.mem_powerset.mp (Finset.mem_filter.mp hCvmem).1
    have hCvch : IsStrictChain (vLt x i) Cv := (Finset.mem_filter.mp hCvmem).2
    have hCv1 : 1 ≤ Cv.card := by
      have h1 := hCvmax {p0} h0mem
      rw [Finset.card_singleton] at h1
      exact h1
    have hno_v : ∀ C ⊆ Pi i, IsStrictChain (vLt x i) C → C.card ≤ Cv.card :=
      fun C hC hCh => hCvmax C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC, hCh⟩)
    obtain ⟨Ch, hChsub, hChanti, hmirsky⟩ := strict_mirsky_aux (vLt x i) (vLt_irrefl x i)
      Cv.card (Pi i)
      (fun a ha b hb c hc => vLt_trans hk4 hcyc
        ((hPi_mem i a).mp ha).2 ((hPi_mem i b).mp hb).2 ((hPi_mem i c).mp hc).2)
      hno_v
    have hChch : IsStrictChain (hLt x i) Ch := by
      intro a ha b hb hab
      have haPi := hChsub ha; have hbPi := hChsub hb
      rcases vLt_or_hLt_of_ne hk4 hgen hxP hcyc
        ((hPi_mem i a).mp haPi).1 ((hPi_mem i b).mp hbPi).1
        ((hPi_mem i a).mp haPi).2 ((hPi_mem i b).mp hbPi).2 hab with
        hv | hv | hh | hh
      · exact absurd hv (hChanti a ha b hb)
      · exact absurd hv (hChanti b hb a ha)
      · exact Or.inl hh
      · exact Or.inr hh
    have hCh1 : 1 ≤ Ch.card := by
      by_contra h0
      have hz : Ch.card = 0 := by omega
      rw [hz, zero_mul] at hmirsky
      have := hPi_pos i; omega
    exact ⟨Cv, Ch, hCvsub, hChsub, hCvch, hChch, hCv1, hCh1, by rw [Nat.mul_comm]; exact hmirsky⟩
  choose Cv Ch hCvsub hChsub hCvch hChch hCv1 hCh1 hmirsky using hex_vh
  -- For each i, apply transitive Ramsey to Cv i and Ch i
  have hex_ab : ∀ i : ZMod k,
      ∃ (R L : Finset (ℝ × ℝ)),
        R ⊆ Pi i ∧ L ⊆ Pi i ∧ IsVRight x i R ∧ IsVLeft x i L ∧
        (Cv i).card ≤ 2 ^ (R.card + L.card) := by
    intro i
    obtain ⟨e, he⟩ := isStrictChain_enum (vLt x i) (vLt_irrefl x i)
      (fun a ha b hb c hc => vLt_trans hk4 hcyc
        ((hPi_mem i a).mp (hCvsub i ha)).2
        ((hPi_mem i b).mp (hCvsub i hb)).2
        ((hPi_mem i c).mp (hCvsub i hc)).2) (hCvch i)
    let pts : Fin (Cv i).card → ℝ × ℝ := fun j => (e j).1
    have hpts_inj : Function.Injective pts := fun u v huv => e.injective (Subtype.ext huv)
    let col : Fin (Cv i).card → Fin (Cv i).card → Fin (Cv i).card → Bool :=
      fun u v w => decide (0 < orient (pts u) (pts v) (pts w))
    have hcol : IsTrans3 col := transColor_of_star_pos (x (i + 2)) pts
      (fun u v huv => (he u v huv).1)
      (fun u v w huv hvw => orient_ne_zero_of_genPos hgen
        ((hPi_mem i _).mp (hCvsub i (e u).2)).1
        ((hPi_mem i _).mp (hCvsub i (e v).2)).1
        ((hPi_mem i _).mp (hCvsub i (e w).2)).1
        (hpts_inj.ne (ne_of_lt huv)) (hpts_inj.ne (ne_of_lt hvw)) (hpts_inj.ne (ne_of_lt (lt_trans huv hvw))))
    obtain ⟨b, a, hb1, ha1, ⟨Sb, hSbcard, hSbmono⟩, ⟨Sa, hSacard, hSamono⟩, hCvle⟩ :=
      chain_ramsey_bound (hCv1 i) col hcol
    set R := Sb.image pts
    set L := Sa.image pts
    have hRsub : R ⊆ Pi i := by
      intro p hp; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact hCvsub i (e u).2
    have hLsub : L ⊆ Pi i := by
      intro p hp; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact hCvsub i (e u).2
    have hRcard : R.card = b := by rw [Finset.card_image_of_injective _ hpts_inj, hSbcard]
    have hLcard : L.card = a := by rw [Finset.card_image_of_injective _ hpts_inj, hSacard]
    have hRright : IsVRight x i R := by
      refine ⟨fun p hp q hq hpq => hCvch i p (by obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact (e u).2)
        q (by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq; exact (e v).2) hpq, ?_⟩
      intro p hp q hq r hr hpq hqr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
      have huv : u < v := by
        rcases lt_trichotomy u v with h | rfl | h
        · exact h
        · exact absurd hpq (vLt_irrefl x i _)
        · exfalso
          have hvu := he v u h
          exact vLt_irrefl x i _ (vLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hCvsub i (e u).2)).2
            ((hPi_mem i _).mp (hCvsub i (e v).2)).2
            ((hPi_mem i _).mp (hCvsub i (e u).2)).2 hpq hvu)
      have hvw : v < w := by
        rcases lt_trichotomy v w with h | rfl | h
        · exact h
        · exact absurd hqr (vLt_irrefl x i _)
        · exfalso
          have hwv := he w v h
          exact vLt_irrefl x i _ (vLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hCvsub i (e v).2)).2
            ((hPi_mem i _).mp (hCvsub i (e w).2)).2
            ((hPi_mem i _).mp (hCvsub i (e v).2)).2 hqr hwv)
      have := hSbmono u hu v hv w hw huv hvw
      simpa [col] using this
    have hLleft : IsVLeft x i L := by
      refine ⟨fun p hp q hq hpq => hCvch i p (by obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact (e u).2)
        q (by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq; exact (e v).2) hpq, ?_⟩
      intro p hp q hq r hr hpq hqr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
      have huv : u < v := by
        rcases lt_trichotomy u v with h | rfl | h
        · exact h
        · exact absurd hpq (vLt_irrefl x i _)
        · exfalso
          have hvu := he v u h
          exact vLt_irrefl x i _ (vLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hCvsub i (e u).2)).2
            ((hPi_mem i _).mp (hCvsub i (e v).2)).2
            ((hPi_mem i _).mp (hCvsub i (e u).2)).2 hpq hvu)
      have hvw : v < w := by
        rcases lt_trichotomy v w with h | rfl | h
        · exact h
        · exact absurd hqr (vLt_irrefl x i _)
        · exfalso
          have hwv := he w v h
          exact vLt_irrefl x i _ (vLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hCvsub i (e v).2)).2
            ((hPi_mem i _).mp (hCvsub i (e w).2)).2
            ((hPi_mem i _).mp (hCvsub i (e v).2)).2 hqr hwv)
      have h1 := hSamono u hu v hv w hw huv hvw
      simp only [col, decide_eq_false_iff_not, not_lt] at h1
      have hne := orient_ne_zero_of_genPos hgen
        ((hPi_mem i _).mp (hCvsub i (e u).2)).1
        ((hPi_mem i _).mp (hCvsub i (e v).2)).1
        ((hPi_mem i _).mp (hCvsub i (e w).2)).1
        (hpts_inj.ne (ne_of_lt huv)) (hpts_inj.ne (ne_of_lt hvw)) (hpts_inj.ne (ne_of_lt (lt_trans huv hvw)))
      exact lt_of_le_of_ne h1 hne
    refine ⟨R, L, hRsub, hLsub, hRright, hLleft, ?_⟩
    rw [hRcard, hLcard]
    calc (Cv i).card ≤ (b + a - 2).choose (b - 1) := hCvle
      _ ≤ 2 ^ (b + a - 2) := prove_claim_6 _ _
      _ ≤ 2 ^ (b + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  choose R L hRsub hLsub hRright hLleft hCv_bound using hex_ab
  have hex_cd : ∀ i : ZMod k,
      ∃ (A : Finset (ℝ × ℝ)),
        A ⊆ Pi i ∧ IsHInner x i A ∧ (Ch i).card ≤ (2 * n) ^ A.card := by
    intro i
    obtain ⟨e, he⟩ := isStrictChain_enum (hLt x i) (hLt_irrefl x i)
      (fun a ha b hb c hc => hLt_trans hk4 hcyc
        ((hPi_mem i a).mp (hChsub i ha)).2
        ((hPi_mem i b).mp (hChsub i hb)).2
        ((hPi_mem i c).mp (hChsub i hc)).2) (hChch i)
    let pts : Fin (Ch i).card → ℝ × ℝ := fun j => (e j).1
    have hpts_inj : Function.Injective pts := fun u v huv => e.injective (Subtype.ext huv)
    let col : Fin (Ch i).card → Fin (Ch i).card → Fin (Ch i).card → Bool :=
      fun u v w => decide (0 < orient (pts u) (pts v) (pts w))
    have hcol : IsTrans3 col := transColor_of_star_pos (x (i + 2)) pts
      (fun u v huv => (he u v huv).1)
      (fun u v w huv hvw => orient_ne_zero_of_genPos hgen
        ((hPi_mem i _).mp (hChsub i (e u).2)).1
        ((hPi_mem i _).mp (hChsub i (e v).2)).1
        ((hPi_mem i _).mp (hChsub i (e w).2)).1
        (hpts_inj.ne (ne_of_lt huv)) (hpts_inj.ne (ne_of_lt hvw)) (hpts_inj.ne (ne_of_lt (lt_trans huv hvw))))
    obtain ⟨c, d, hc1, hd1, ⟨Sc, hSccard, hScmono⟩, ⟨Sd, hSdcard, hSdmono⟩, hChle⟩ :=
      chain_ramsey_bound (hCh1 i) col hcol
    set A := Sc.image pts
    set B := Sd.image pts
    have hAsub : A ⊆ Pi i := by
      intro p hp; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact hChsub i (e u).2
    have hBsub : B ⊆ Pi i := by
      intro p hp; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact hChsub i (e u).2
    have hAcard : A.card = c := by rw [Finset.card_image_of_injective _ hpts_inj, hSccard]
    have hBcard : B.card = d := by rw [Finset.card_image_of_injective _ hpts_inj, hSdcard]
    have hAinner : IsHInner x i A := by
      refine ⟨fun p hp q hq hpq => hChch i p (by obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact (e u).2)
        q (by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq; exact (e v).2) hpq, ?_⟩
      intro p hp q hq r hr hpq hqr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
      have huv : u < v := by
        rcases lt_trichotomy u v with h | rfl | h
        · exact h
        · exact absurd hpq (hLt_irrefl x i _)
        · exfalso
          exact hLt_irrefl x i _ (hLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hChsub i (e u).2)).2
            ((hPi_mem i _).mp (hChsub i (e v).2)).2
            ((hPi_mem i _).mp (hChsub i (e u).2)).2 hpq (he v u h))
      have hvw : v < w := by
        rcases lt_trichotomy v w with h | rfl | h
        · exact h
        · exact absurd hqr (hLt_irrefl x i _)
        · exfalso
          exact hLt_irrefl x i _ (hLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hChsub i (e v).2)).2
            ((hPi_mem i _).mp (hChsub i (e w).2)).2
            ((hPi_mem i _).mp (hChsub i (e v).2)).2 hqr (he w v h))
      have := hScmono u hu v hv w hw huv hvw
      simpa [col] using this
    have hBouter : IsHOuter x i B := by
      refine ⟨fun p hp q hq hpq => hChch i p (by obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact (e u).2)
        q (by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq; exact (e v).2) hpq, ?_⟩
      intro p hp q hq r hr hpq hqr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
      have huv : u < v := by
        rcases lt_trichotomy u v with h | rfl | h
        · exact h
        · exact absurd hpq (hLt_irrefl x i _)
        · exfalso
          exact hLt_irrefl x i _ (hLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hChsub i (e u).2)).2
            ((hPi_mem i _).mp (hChsub i (e v).2)).2
            ((hPi_mem i _).mp (hChsub i (e u).2)).2 hpq (he v u h))
      have hvw : v < w := by
        rcases lt_trichotomy v w with h | rfl | h
        · exact h
        · exact absurd hqr (hLt_irrefl x i _)
        · exfalso
          exact hLt_irrefl x i _ (hLt_trans hk4 hcyc
            ((hPi_mem i _).mp (hChsub i (e v).2)).2
            ((hPi_mem i _).mp (hChsub i (e w).2)).2
            ((hPi_mem i _).mp (hChsub i (e v).2)).2 hqr (he w v h))
      have h1 := hSdmono u hu v hv w hw huv hvw
      simp only [col, decide_eq_false_iff_not, not_lt] at h1
      have hne := orient_ne_zero_of_genPos hgen
        ((hPi_mem i _).mp (hChsub i (e u).2)).1
        ((hPi_mem i _).mp (hChsub i (e v).2)).1
        ((hPi_mem i _).mp (hChsub i (e w).2)).1
        (hpts_inj.ne (ne_of_lt huv)) (hpts_inj.ne (ne_of_lt hvw)) (hpts_inj.ne (ne_of_lt (lt_trans huv hvw)))
      exact lt_of_le_of_ne h1 hne
    have hA_lt : c < n := by
      by_contra hge
      obtain ⟨S, hSA, hSc⟩ := Finset.exists_subset_card_eq (show n ≤ A.card by omega)
      have hAP : A ⊆ P := hAsub.trans (hPi_subP i)
      have hAconv := convexPos_of_isHInner hk4 hgen hcyc hAP (fun p hp => ((hPi_mem i p).mp (hAsub hp)).2) hAinner
      exact hno S (hSA.trans hAP) hSc (convexPos_subset hAconv hSA)
    have hB_lt : d < n := by
      by_contra hge
      obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq (show n ≤ B.card by omega)
      have hBP : B ⊆ P := hBsub.trans (hPi_subP i)
      have hBconv := convexPos_of_isHOuter hk4 hgen hcyc hBP (fun p hp => ((hPi_mem i p).mp (hBsub hp)).2) hBouter
      exact hno S (hSB.trans hBP) hSc (convexPos_subset hBconv hSB)
    refine ⟨A, hAsub, hAinner, ?_⟩
    rw [hAcard]
    calc (Ch i).card ≤ (c + d - 2).choose (c - 1) := hChle
      _ ≤ (c + d - 2) ^ (c - 1) := choose_le_pow_nat _ _
      _ ≤ (2 * n) ^ (c - 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * n) ^ c := Nat.pow_le_pow_right (by omega) (by omega)
  choose A hAsub hAinner hCh_bound using hex_cd
  -- Bound ∑ (R i).card + (L i).card ≤ k * n via joining_verticals
  have hRL_le : ∀ i : ZMod k, (R i).card + (L (i + 1)).card ≤ n := by
    intro i
    have hRP : R i ⊆ P := (hRsub i).trans (hPi_subP i)
    have hLP : L (i + 1) ⊆ P := (hLsub (i + 1)).trans (hPi_subP (i + 1))
    have hconv := joining_verticals hk4 hgen hcyc hRP hLP
      (fun p hp => ((hPi_mem i p).mp (hRsub i hp)).2)
      (fun p hp => ((hPi_mem (i + 1) p).mp (hLsub (i + 1) hp)).2)
      (hRright i) (hLleft (i + 1))
    have hdisj : Disjoint (R i) (L (i + 1)) := by
      rw [Finset.disjoint_left]
      intro p hpR hpL
      have heq := inSpike_unique hk4 hcyc
        ((hPi_mem i p).mp (hRsub i hpR)).2 ((hPi_mem (i + 1) p).mp (hLsub (i + 1) hpL)).2
      have h1 : (1 : ZMod k) = 0 := by linear_combination -heq
      have hv := congrArg ZMod.val h1
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    by_contra hgt
    have hcard_u : n ≤ (R i ∪ L (i + 1)).card := by
      rw [Finset.card_union_of_disjoint hdisj]; omega
    obtain ⟨S, hSu, hSc⟩ := Finset.exists_subset_card_eq hcard_u
    exact hno S (hSu.trans (Finset.union_subset hRP hLP)) hSc (convexPos_subset hconv hSu)
  have hsum_RL : ∑ i : ZMod k, ((R i).card + (L i).card) ≤ k * n := by
    have hshift : ∑ i : ZMod k, (L i).card = ∑ i : ZMod k, (L (i + 1)).card := by
      apply Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) (fun i => (L i).card) |>.symm
    calc ∑ i : ZMod k, ((R i).card + (L i).card)
        = (∑ i : ZMod k, (R i).card) + (∑ i : ZMod k, (L i).card) := Finset.sum_add_distrib
      _ = (∑ i : ZMod k, (R i).card) + (∑ i : ZMod k, (L (i + 1)).card) := by rw [hshift]
      _ = ∑ i : ZMod k, ((R i).card + (L (i + 1)).card) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _i : ZMod k, n := Finset.sum_le_sum (fun i _ => hRL_le i)
      _ = k * n := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  -- Bound ∑ (A i).card ≤ 2 * n via joining_horizontals on even & odd indices
  set Ieven : Finset (ZMod k) := Finset.univ.filter (fun i : ZMod k => i.val % 2 = 0)
  set Iodd : Finset (ZMod k) := Finset.univ.filter (fun i : ZMod k => i.val % 2 = 1)
  have hnonadj_parity : ∀ (b : ℕ) (I : Finset (ZMod k)),
      (∀ i ∈ I, i.val % 2 = b) →
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ≠ i - 1 ∧ j ≠ i + 1 := by
    intro b I hI i hi j hj _
    have hbi := hI i hi; have hbj := hI j hj
    have hpar_add1 : ∀ z : ZMod k, (z + 1).val % 2 ≠ z.val % 2 := by
      intro z
      have hlt := ZMod.val_lt z
      by_cases hlast : z.val + 1 = k
      · have hz1 : (z + 1).val = 0 := by
          have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod k) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [heq, hlast, ZMod.natCast_self, ZMod.val_zero]
        rw [hz1]; omega
      · have hz1 : (z + 1).val = z.val + 1 := by
          have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod k) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
        rw [hz1]; omega
    constructor
    · intro h
      have h1 : i = j + 1 := by linear_combination -h
      have := hpar_add1 j; rw [← h1] at this; omega
    · intro h
      have := hpar_add1 i; rw [← h] at this; omega
  have hsum_I : ∀ (b : ℕ) (I : Finset (ZMod k)),
      (∀ i ∈ I, i.val % 2 = b) → ∑ i ∈ I, (A i).card ≤ n := by
    intro b I hI
    have hconv := joining_horizontals hk6 hgen hcyc I (hnonadj_parity b I hI) A
      (fun i _ => (hAsub i).trans (hPi_subP i))
      (fun i _ p hp => ((hPi_mem i p).mp (hAsub i hp)).2)
      (fun i _ => hAinner i)
    have hdisj : (I : Set (ZMod k)).PairwiseDisjoint A := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpi hpj
      exact hij (inSpike_unique hk4 hcyc
        ((hPi_mem i p).mp (hAsub i hpi)).2 ((hPi_mem j p).mp (hAsub j hpj)).2)
    have hcard_u : (I.biUnion A).card = ∑ i ∈ I, (A i).card := Finset.card_biUnion hdisj
    by_contra hgt
    obtain ⟨S, hSu, hSc⟩ := Finset.exists_subset_card_eq (show n ≤ (I.biUnion A).card by omega)
    have hUP : I.biUnion A ⊆ P := Finset.biUnion_subset.mpr (fun i _ => (hAsub i).trans (hPi_subP i))
    exact hno S (hSu.trans hUP) hSc (convexPos_subset hconv hSu)
  have hsum_A : ∑ i : ZMod k, (A i).card ≤ 2 * n := by
    have hun : Ieven ∪ Iodd = Finset.univ := by
      ext i
      simp only [Ieven, Iodd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Nat.mod_two_eq_zero_or_one i.val)
    have hdj : Disjoint Ieven Iodd := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Ieven, Iodd, Finset.mem_filter] at h1 h2; omega
    rw [← hun, Finset.sum_union hdj]
    have h1 := hsum_I 0 Ieven (fun i hi => (Finset.mem_filter.mp hi).2)
    have h2 := hsum_I 1 Iodd (fun i hi => (Finset.mem_filter.mp hi).2)
    omega
  -- Combine all product bounds
  calc P.card ^ k
      ≤ 2 ^ (8 * k ^ 2) * ∏ i : ZMod k, (Pi i).card := hprod
    _ ≤ 2 ^ (8 * k ^ 2) * ∏ i : ZMod k, ((Cv i).card * (Ch i).card) :=
        Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun i _ => hmirsky i))
    _ = 2 ^ (8 * k ^ 2) * ((∏ i : ZMod k, (Cv i).card) * (∏ i : ZMod k, (Ch i).card)) := by
        rw [Finset.prod_mul_distrib]
    _ ≤ 2 ^ (8 * k ^ 2) * ((∏ i : ZMod k, 2 ^ ((R i).card + (L i).card)) *
          (∏ i : ZMod k, (2 * n) ^ (A i).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Finset.prod_le_prod (fun i _ => hCv_bound i))
          (Finset.prod_le_prod (fun i _ => hCh_bound i)))
    _ = 2 ^ (8 * k ^ 2) * (2 ^ (∑ i : ZMod k, ((R i).card + (L i).card)) *
          (2 * n) ^ (∑ i : ZMod k, (A i).card)) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ (8 * k ^ 2) * (2 ^ (k * n) * (2 * n) ^ (2 * n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) hsum_RL)
          (Nat.pow_le_pow_right (by omega) hsum_A))
    _ = 2 ^ (8 * k ^ 2 + k * n) * (2 * n) ^ (2 * n) := by rw [← mul_assoc, ← pow_add]

-- Real asymptotic comparison for n ≥ 4096
private lemma rpow_one_sixth_ge_four {n : ℕ} (hn : 4096 ≤ n) :
    (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have hnR : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (4 : ℝ) = (4096 : ℝ) ^ ((1 : ℝ) / 6) := by
    have h4 : (4096 : ℝ) = (4 : ℝ) ^ (6 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [h1]
  exact Real.rpow_le_rpow (by norm_num) hnR (by norm_num)

private lemma logb_two_ge_twelve {n : ℕ} (hn : 4096 ≤ n) :
    (12 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hnR : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (12 : ℝ) = Real.logb 2 (4096 : ℝ) := by
    have h4 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [h1]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnR

theorem solution : Audit.A2717.claim_1 := by
  refine ⟨4096, ?_⟩
  intro n hn hn3
  set m := Nat.sqrt n
  set k := 2 * m
  have hm_ge : 64 ≤ m := by
    rw [Nat.le_sqrt]; omega
  have hm_sq_le : m * m ≤ n := Nat.sqrt_le n
  have hn_lt_succ : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hm_r : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (m : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by
      have : (m * m : ℕ) ≤ n := hm_sq_le
      have hcast : ((m * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    simpa using h2
  have hm_lb : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (m : ℝ) := by
    have h1 : (n : ℝ) ≤ (2 * (m : ℝ)) ^ (2 : ℕ) := by
      have : n ≤ (2 * m) * (2 * m) := by nlinarith
      have hcast : (n : ℝ) ≤ ((2 * m * (2 * m) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    simpa using h2
  set E : ℝ := (n : ℝ) + 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.logb 2 (n : ℝ)
  set N : ℕ := ⌊(2 : ℝ) ^ E⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : (12 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_twelve hn
  have h16_ge : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := rpow_one_sixth_ge_four hn
  have hE_ge_n : (n : ℝ) ≤ E := by
    have : 0 ≤ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.logb 2 (n : ℝ) := by positivity
    linarith
  have hN_ge_42k : 4 ^ (2 * k) ≤ N := by
    have h4k_le_n : 4 * k ≤ n := by
      have : 8 * m ≤ m * m := by nlinarith
      omega
    have h2pow : ((4 ^ (2 * k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by
      have h4 : ((4 ^ (2 * k) : ℕ) : ℝ) = (2 : ℝ) ^ ((4 * k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have : (4 : ℕ) ^ (2 * k) = 2 ^ (4 * k) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
        exact_mod_cast this
      rw [h4]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : ((4 * k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4k_le_n
      linarith
    exact Nat.le_floor h2pow
  -- Prove ESProp n N by contradiction using hmpt_nat_bound
  have hES : ESProp n N := by
    intro P hP hPcard
    by_contra hno
    push Not at hno
    have hP4 : 4 ^ (2 * (2 * m)) ≤ P.card := by rw [hPcard]; exact hN_ge_42k
    have hbound := hmpt_nat_bound hP (by omega : 3 ≤ m) hn3 hP4 hno
    rw [hPcard] at hbound
    have hboundR : ((N : ℝ)) ^ (k : ℝ) ≤
        (2 : ℝ) ^ ((8 * k ^ 2 + k * n : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ ((2 * n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      have hcast : ((N ^ k : ℕ) : ℝ) ≤ ((2 ^ (8 * k ^ 2 + k * n) * (2 * n) ^ (2 * n) : ℕ) : ℝ) := by
        exact_mod_cast hbound
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    -- Rewrite RHS as 2 ^ Rexp
    have h2n_eq : ((2 * n : ℕ) : ℝ) = (2 : ℝ) ^ (1 + Real.logb 2 (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      push_cast; rfl
    have hRHS_eq : (2 : ℝ) ^ ((8 * k ^ 2 + k * n : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ ((2 * n : ℕ) : ℝ) =
        (2 : ℝ) ^ (((8 * k ^ 2 + k * n : ℕ) : ℝ) + (2 * (n : ℝ)) * (1 + Real.logb 2 (n : ℝ))) := by
      have hpow : ((2 * n : ℕ) : ℝ) ^ ((2 * n : ℕ) : ℝ) =
          (2 : ℝ) ^ ((2 * (n : ℝ)) * (1 + Real.logb 2 (n : ℝ))) := by
        conv_lhs => arg 1; rw [h2n_eq]
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hpow, ← Real.rpow_add (by norm_num)]
    -- Lower bound LHS: N ≥ 2 ^ (E - 1), so N ^ k ≥ 2 ^ (k * (E - 1))
    have h2E_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ E := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith)
    have hN_lb : (2 : ℝ) ^ (E - 1) ≤ (N : ℝ) := by
      have hfl : (2 : ℝ) ^ E - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (2 : ℝ) ^ (E - 1) = (2 : ℝ) ^ E / 2 := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      linarith
    have hLHS_lb : (2 : ℝ) ^ ((k : ℝ) * (E - 1)) ≤ ((N : ℝ)) ^ (k : ℝ) := by
      calc (2 : ℝ) ^ ((k : ℝ) * (E - 1))
          = ((2 : ℝ) ^ (E - 1)) ^ (k : ℝ) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ ((N : ℝ)) ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) hN_lb (by positivity)
    -- Compare exponents: (8 k^2 + k n) + 2 n (1 + log2 n) < k * (E - 1)
    have hexp_lt : ((8 * k ^ 2 + k * n : ℕ) : ℝ) + (2 * (n : ℝ)) * (1 + Real.logb 2 (n : ℝ)) <
        (k : ℝ) * (E - 1) := by
      have hk_r : (k : ℝ) = 2 * (m : ℝ) := by simp [k]
      have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [hk_r]; linarith
      have hk_ge : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) := by rw [hk_r]; exact hm_lb
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hn23 : (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hn1 : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsq_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      have h8k2 : 8 * (k : ℝ) ^ 2 ≤ 32 * (n : ℝ) := by
        have h1 : (k : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by nlinarith
        have h2 : (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 4 * (n : ℝ) := by
          calc (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2
              = 4 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
            _ = 4 * (n : ℝ) := by rw [← hn1]
        linarith
      have hkn_term : (24 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
          (k : ℝ) * (6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.logb 2 (n : ℝ)) := by
        have h1 : 4 * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
          have h4n : 4 * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * ((n : ℝ) ^ ((1 : ℝ) / 2) * 4) := by
            linarith [hn1]
          rw [hn23, h4n]
          apply mul_le_mul hk_ge (mul_le_mul_of_nonneg_left h16_ge hsq_pos.le)
            (by positivity) hk_pos.le
        nlinarith
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
        have : k ≤ n := by
          have : 2 * m ≤ m * m := by nlinarith
          omega
        exact_mod_cast this
      push_cast
      simp only [E]
      nlinarith
    have hstrict : (2 : ℝ) ^ (((8 * k ^ 2 + k * n : ℕ) : ℝ) + (2 * (n : ℝ)) * (1 + Real.logb 2 (n : ℝ))) <
        (2 : ℝ) ^ ((k : ℝ) * (E - 1)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
    rw [hRHS_eq] at hboundR
    linarith
  have hes_le : esVal n ≤ N := Nat.sInf_le hES
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ E := Nat.floor_le (by positivity)
  have hes_r : (esVal n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hes_le
  exact le_trans hes_r hN_le

end Sub.S6270
