import Mathlib
import Audit.A5546
import Audit.A5546s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9076

noncomputable def extOp5546 (S : Audit.A5546.Op) (x y : ℝ) : ℝ :=
  (S (Set.projIcc (0 : ℝ) 1 zero_le_one x) (Set.projIcc (0 : ℝ) 1 zero_le_one y)).1

lemma extOp5546_eq (S : Audit.A5546.Op) (x y : Audit.A5546.U) :
    extOp5546 S x.1 y.1 = (S x y).1 := by
  unfold extOp5546
  have hx : Set.projIcc (0 : ℝ) 1 zero_le_one x.1 = x :=
    Set.projIcc_of_mem zero_le_one x.2
  have hy : Set.projIcc (0 : ℝ) 1 zero_le_one y.1 = y :=
    Set.projIcc_of_mem zero_le_one y.2
  rw [hx, hy]

lemma conorm_iff5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1) :
    Audit.A5546.Conorm S ↔ Audit.A5546s1.IsTConorm SR := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [hS ⟨x, hx⟩ ⟨y, hy⟩]
      exact (S ⟨x, hx⟩ ⟨y, hy⟩).2
    · intro x hx y hy
      rw [hS ⟨x, hx⟩ ⟨y, hy⟩, hS ⟨y, hy⟩ ⟨x, hx⟩, h.comm]
    · intro x hx y hy z hz
      have hxy : SR x y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hS ⟨x, hx⟩ ⟨y, hy⟩]; exact (S ⟨x, hx⟩ ⟨y, hy⟩).2
      have hyz : SR y z ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hS ⟨y, hy⟩ ⟨z, hz⟩]; exact (S ⟨y, hy⟩ ⟨z, hz⟩).2
      have e1 : (⟨SR x y, hxy⟩ : Audit.A5546.U) = S ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (hS ⟨x, hx⟩ ⟨y, hy⟩)
      have e2 : (⟨SR y z, hyz⟩ : Audit.A5546.U) = S ⟨y, hy⟩ ⟨z, hz⟩ :=
        Subtype.ext (hS ⟨y, hy⟩ ⟨z, hz⟩)
      rw [hS ⟨SR x y, hxy⟩ ⟨z, hz⟩, hS ⟨x, hx⟩ ⟨SR y z, hyz⟩, e1, e2, h.assoc]
    · intro x hx y hy z hz hyz
      rw [hS ⟨x, hx⟩ ⟨y, hy⟩, hS ⟨x, hx⟩ ⟨z, hz⟩]
      exact h.mono le_rfl hyz
    · intro x hx
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      rw [hS ⟨x, hx⟩ ⟨0, h0⟩]
      exact congrArg Subtype.val ((h.iden ⟨x, hx⟩).2)
  · rintro ⟨hmem, hcomm, hassoc, hmono, hid⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y z w hxz hyw
      have h1 : (S x y).1 ≤ (S x w).1 := by
        rw [← hS x y, ← hS x w]
        exact hmono x.1 x.2 y.1 y.2 w.1 w.2 hyw
      have h2 : (S x w).1 ≤ (S z w).1 := by
        rw [← hS x w, ← hS z w, hcomm x.1 x.2 w.1 w.2, hcomm z.1 z.2 w.1 w.2]
        exact hmono w.1 w.2 x.1 x.2 z.1 z.2 hxz
      exact le_trans h1 h2
    · intro x
      have hr : S x ⊥ = x := by
        apply Subtype.ext
        rw [← hS x ⊥]
        exact hid x.1 x.2
      have hl : S ⊥ x = x := by
        apply Subtype.ext
        rw [← hS ⊥ x]
        change SR 0 x.1 = x.1
        rw [hcomm 0 ⟨le_rfl, zero_le_one⟩ x.1 x.2]
        exact hid x.1 x.2
      exact ⟨hl, hr⟩
    · intro x y
      apply Subtype.ext
      rw [← hS x y, ← hS y x]
      exact hcomm x.1 x.2 y.1 y.2
    · intro x y z
      apply Subtype.ext
      rw [← hS (S x y) z, ← hS x (S y z), ← hS x y, ← hS y z]
      exact hassoc x.1 x.2 y.1 y.2 z.1 z.2

lemma cont_iff5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1) :
    Audit.A5546.Cont S ↔ Audit.A5546s1.IsContinuousOnUnitSq SR := by
  unfold Audit.A5546.Cont Audit.A5546s1.IsContinuousOnUnitSq
  constructor
  · intro h
    have hproj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    have hpair : Continuous (fun p : ℝ × ℝ =>
        (Set.projIcc (0 : ℝ) 1 zero_le_one p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2)) :=
      (hproj.comp continuous_fst).prodMk (hproj.comp continuous_snd)
    have hcont : Continuous (fun p : ℝ × ℝ => extOp5546 S p.1 p.2) :=
      continuous_subtype_val.comp (h.comp hpair)
    refine hcont.continuousOn.congr ?_
    intro p hp
    exact ((extOp5546_eq S ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩).trans (hS ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩).symm).symm
  · intro h
    apply continuous_induced_rng.mpr
    have heq : (Subtype.val ∘ Function.uncurry S) =
        (fun q : ℝ × ℝ => SR q.1 q.2) ∘ (fun p : Audit.A5546.U × Audit.A5546.U => (p.1.1, p.2.1)) := by
      funext p
      exact (hS p.1 p.2).symm
    rw [heq]
    exact h.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      (fun p => ⟨p.1.2, p.2.2⟩)

lemma reps_eq_iter5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1)
    (hc : Audit.A5546.Conorm S) (x : Audit.A5546.U) :
    ∀ n : ℕ, (Audit.A5546.reps S ⊥ x (n + 1)).1 = Audit.A5546s1.iterateTConorm SR x.1 n
  | 0 => by
      simp [Audit.A5546.reps, Audit.A5546s1.iterateTConorm, hc.unit]
  | n + 1 => by
      change (S (Audit.A5546.reps S ⊥ x (n + 1)) x).1 =
        SR (Audit.A5546s1.iterateTConorm SR x.1 n) x.1
      rw [← hS, reps_eq_iter5546 hS hc x n]

lemma arch_iff5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1)
    (hc : Audit.A5546.Conorm S) :
    Audit.A5546.Arch S ↔ Audit.A5546s1.IsArchimedean SR := by
  unfold Audit.A5546.Arch Audit.A5546s1.IsArchimedean
  constructor
  · intro h x hx y hy
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    obtain ⟨n, hn, hlt⟩ := h ⟨x, hx'⟩ hx ⟨y, hy'⟩ hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    refine ⟨m, ?_⟩
    rw [← reps_eq_iter5546 hS hc ⟨x, hx'⟩ m]
    exact hlt
  · intro h x hx y hy
    obtain ⟨m, hlt⟩ := h x.1 hx y.1 hy
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    change y.1 < (Audit.A5546.reps S ⊥ x (m + 1)).1
    rw [reps_eq_iter5546 hS hc x m]
    exact hlt

lemma linU_val5546 (a b x : Audit.A5546.U) :
    (Audit.A5546.linU a b x).1 = a.1 + (b.1 - a.1) * x.1 := by
  change a.1 * (1 - x.1) + b.1 * x.1 = a.1 + (b.1 - a.1) * x.1
  ring

lemma linU_inv5546 {a b : Audit.A5546.U} (hlt : a < b) (x : ℝ) :
    a.1 + (b.1 - a.1) * ((x - a.1) / (b.1 - a.1)) = x := by
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  field_simp [hne]
  ring

lemma div_mem_Icc5546 {a b x : ℝ} (hlt : a < b) (hx : x ∈ Set.Icc a b) :
    (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < b - a := sub_pos.mpr hlt
  constructor
  · exact div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  · exact (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)

lemma ordSum_mem_Icc5546 {SR : ℝ → ℝ → ℝ} {idx : Type}
    {fam : idx → Audit.A5546s1.OrdinalSummand}
    (hsum : Audit.A5546s1.IsOrdinalSumOf SR idx fam)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    SR x y ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hsum with ⟨_, _, hval⟩
  have hxy := hval x hx y hy
  by_cases hex : ∃ i : idx, x ∈ Set.Ioo (fam i).a (fam i).e ∧ y ∈ Set.Ioo (fam i).a (fam i).e
  · obtain ⟨i, hxi, hyi⟩ := hex
    rw [hxy.1 i ⟨hxi, hyi⟩]
    have hlt := (fam i).hlt
    have hu : (x - (fam i).a) / ((fam i).e - (fam i).a) ∈ Set.Icc (0 : ℝ) 1 :=
      div_mem_Icc5546 hlt (Set.Ioo_subset_Icc_self hxi)
    have hv : (y - (fam i).a) / ((fam i).e - (fam i).a) ∈ Set.Icc (0 : ℝ) 1 :=
      div_mem_Icc5546 hlt (Set.Ioo_subset_Icc_self hyi)
    have hSmem := (fam i).hS.1.1.1 _ hu _ hv
    have hpos : 0 ≤ (fam i).e - (fam i).a := sub_nonneg.mpr hlt.le
    constructor
    · linarith [mul_nonneg hpos hSmem.1, (fam i).ha]
    · have hmul : ((fam i).e - (fam i).a) *
        (fam i).S ((x - (fam i).a) / ((fam i).e - (fam i).a))
                  ((y - (fam i).a) / ((fam i).e - (fam i).a)) ≤ (fam i).e - (fam i).a := by
        nlinarith [hSmem.2]
      linarith [(fam i).he]
  · have hout : ∀ i : idx, ¬ (x ∈ Set.Ioo (fam i).a (fam i).e ∧ y ∈ Set.Ioo (fam i).a (fam i).e) :=
      fun i h => hex ⟨i, h⟩
    rw [hxy.2 hout]
    exact ⟨le_trans hx.1 (le_max_left x y), max_le hx.2 hy.2⟩

lemma not_mem_Ioo_of_disjoint5546 {a e a' e' : ℝ}
    (h1 : a < e) (hd : Disjoint (Set.Ioo a e) (Set.Ioo a' e')) :
    a ∉ Set.Ioo a' e' ∧ e ∉ Set.Ioo a' e' := by
  constructor
  · intro ha
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min h1 ha.2)
    have hma : m ∈ Set.Ioo a e := ⟨hm1, lt_of_lt_of_le hm2 (min_le_left _ _)⟩
    have hmb : m ∈ Set.Ioo a' e' := ⟨lt_trans ha.1 hm1, lt_of_lt_of_le hm2 (min_le_right _ _)⟩
    exact Set.disjoint_left.mp hd hma hmb
  · intro he
    obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt h1 he.1)
    have hma : m ∈ Set.Ioo a e := ⟨lt_of_le_of_lt (le_max_left _ _) hm1, hm2⟩
    have hmb : m ∈ Set.Ioo a' e' := ⟨lt_of_le_of_lt (le_max_right _ _) hm1, lt_trans hm2 he.2⟩
    exact Set.disjoint_left.mp hd hma hmb

def summandOp5546 (s : Audit.A5546s1.OrdinalSummand) : Audit.A5546.Op :=
  fun u v => ⟨s.S u.1 v.1, s.hS.1.1.1 u.1 u.2 v.1 v.2⟩

lemma summand_relScale5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1)
    {idx : Type} {fam : idx → Audit.A5546s1.OrdinalSummand}
    (hsum : Audit.A5546s1.IsOrdinalSumOf SR idx fam) (i : idx) :
    Audit.A5546.RelScale S
      ⟨(fam i).a, (fam i).ha, (fam i).hlt.le.trans (fam i).he⟩
      ⟨(fam i).e, (fam i).ha.trans (fam i).hlt.le, (fam i).he⟩
      (summandOp5546 (fam i)) := by
  rcases hsum with ⟨_, hdisj, hval⟩
  let A : Audit.A5546.Op := summandOp5546 (fam i)
  have hAeq : ∀ u v : Audit.A5546.U, (fam i).S u.1 v.1 = (A u v).1 := fun _ _ => rfl
  have hcon : Audit.A5546.Conorm A := (conorm_iff5546 hAeq).mpr (fam i).hS.1.1
  have hct : Audit.A5546.Cont A := (cont_iff5546 hAeq).mpr (fam i).hS.1.2
  have harch : Audit.A5546.Arch A := (arch_iff5546 hAeq hcon).mpr (fam i).hS.2
  refine ⟨hcon, hct, harch, ?_⟩
  let a : Audit.A5546.U := ⟨(fam i).a, (fam i).ha, (fam i).hlt.le.trans (fam i).he⟩
  let b : Audit.A5546.U := ⟨(fam i).e, (fam i).ha.trans (fam i).hlt.le, (fam i).he⟩
  have hlt : a < b := (fam i).hlt
  intro x y
  change S (Audit.A5546.linU a b x) (Audit.A5546.linU a b y) = Audit.A5546.linU a b (A x y)
  apply Subtype.ext
  rw [← hS]
  have hx_mem : (Audit.A5546.linU a b x).1 ∈ Set.Icc (0 : ℝ) 1 := (Audit.A5546.linU a b x).2
  have hy_mem : (Audit.A5546.linU a b y).1 ∈ Set.Icc (0 : ℝ) 1 := (Audit.A5546.linU a b y).2
  by_cases hx0 : x = ⊥
  · subst hx0
    rw [Audit.A5546.lin_bot, hcon.unit]
    have hout : ∀ j : idx, ¬ (a.1 ∈ Set.Ioo (fam j).a (fam j).e ∧
        (Audit.A5546.linU a b y).1 ∈ Set.Ioo (fam j).a (fam j).e) := by
      intro j hmem
      by_cases hji : j = i
      · subst hji; exact lt_irrefl _ hmem.1.1
      · exact (not_mem_Ioo_of_disjoint5546 (fam i).hlt (hdisj i j (Ne.symm hji))).1 hmem.1
    rw [(hval a.1 a.2 _ hy_mem).2 hout]
    exact max_eq_right (Audit.A5546.lin_mem hlt y).1
  · by_cases hy0 : y = ⊥
    · subst hy0
      rw [Audit.A5546.lin_bot, hcon.one]
      have hout : ∀ j : idx, ¬ ((Audit.A5546.linU a b x).1 ∈ Set.Ioo (fam j).a (fam j).e ∧
          a.1 ∈ Set.Ioo (fam j).a (fam j).e) := by
        intro j hmem
        by_cases hji : j = i
        · subst hji; exact lt_irrefl _ hmem.2.1
        · exact (not_mem_Ioo_of_disjoint5546 (fam i).hlt (hdisj i j (Ne.symm hji))).1 hmem.2
      rw [(hval _ hx_mem a.1 a.2).2 hout]
      exact max_eq_left (Audit.A5546.lin_mem hlt x).1
    · by_cases hx1 : x = ⊤
      · subst hx1
        rw [Audit.A5546.lin_top, hcon.top, Audit.A5546.lin_top]
        have hout : ∀ j : idx, ¬ (b.1 ∈ Set.Ioo (fam j).a (fam j).e ∧
            (Audit.A5546.linU a b y).1 ∈ Set.Ioo (fam j).a (fam j).e) := by
          intro j hmem
          by_cases hji : j = i
          · subst hji; exact lt_irrefl _ hmem.1.2
          · exact (not_mem_Ioo_of_disjoint5546 (fam i).hlt (hdisj i j (Ne.symm hji))).2 hmem.1
        rw [(hval b.1 b.2 _ hy_mem).2 hout]
        exact max_eq_left (Audit.A5546.lin_mem hlt y).2
      · by_cases hy1 : y = ⊤
        · subst hy1
          rw [Audit.A5546.lin_top, hcon.last, Audit.A5546.lin_top]
          have hout : ∀ j : idx, ¬ ((Audit.A5546.linU a b x).1 ∈ Set.Ioo (fam j).a (fam j).e ∧
              b.1 ∈ Set.Ioo (fam j).a (fam j).e) := by
            intro j hmem
            by_cases hji : j = i
            · subst hji; exact lt_irrefl _ hmem.2.2
            · exact (not_mem_Ioo_of_disjoint5546 (fam i).hlt (hdisj i j (Ne.symm hji))).2 hmem.2
          rw [(hval _ hx_mem b.1 b.2).2 hout]
          exact max_eq_right (Audit.A5546.lin_mem hlt x).2
        · have hxoo : x ∈ Set.Ioo (⊥ : Audit.A5546.U) ⊤ :=
            ⟨lt_of_le_of_ne bot_le (Ne.symm hx0), lt_of_le_of_ne le_top hx1⟩
          have hyoo : y ∈ Set.Ioo (⊥ : Audit.A5546.U) ⊤ :=
            ⟨lt_of_le_of_ne bot_le (Ne.symm hy0), lt_of_le_of_ne le_top hy1⟩
          have hlinx : (Audit.A5546.linU a b x).1 ∈ Set.Ioo (fam i).a (fam i).e :=
            (Audit.A5546.lin_inside hlt).mpr hxoo
          have hliny : (Audit.A5546.linU a b y).1 ∈ Set.Ioo (fam i).a (fam i).e :=
            (Audit.A5546.lin_inside hlt).mpr hyoo
          have hpos : (fam i).e - (fam i).a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (fam i).hlt)
          have hinvx : ((Audit.A5546.linU a b x).1 - (fam i).a) / ((fam i).e - (fam i).a) = x.1 := by
            rw [linU_val5546]; change ((fam i).a + ((fam i).e - (fam i).a) * x.1 - (fam i).a) / ((fam i).e - (fam i).a) = x.1
            field_simp [hpos]; ring
          have hinvy : ((Audit.A5546.linU a b y).1 - (fam i).a) / ((fam i).e - (fam i).a) = y.1 := by
            rw [linU_val5546]; change ((fam i).a + ((fam i).e - (fam i).a) * y.1 - (fam i).a) / ((fam i).e - (fam i).a) = y.1
            field_simp [hpos]; ring
          rw [(hval _ hx_mem _ hy_mem).1 i ⟨hlinx, hliny⟩, hinvx, hinvy, linU_val5546]
          rfl

lemma ordSum_to_ordRep5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1)
    {idx : Type} {fam : idx → Audit.A5546s1.OrdinalSummand}
    (hsum : Audit.A5546s1.IsOrdinalSumOf SR idx fam) :
    let toPair : idx → Audit.A5546.U × Audit.A5546.U :=
      fun i => (⟨(fam i).a, (fam i).ha, (fam i).hlt.le.trans (fam i).he⟩,
                ⟨(fam i).e, (fam i).ha.trans (fam i).hlt.le, (fam i).he⟩)
    let F : Set (Audit.A5546.U × Audit.A5546.U) := Set.range toPair
    Function.Injective toPair ∧
    Audit.A5546.OrdRep S F ∧
    (∀ p ∈ F, ∃! A, Audit.A5546.RelScale S p.1 p.2 A) := by
  intro toPair F
  rcases hsum with ⟨hcnt, hdisj, hval⟩
  have hinj : Function.Injective toPair := by
    intro i j hij
    by_contra hne
    have hdj := hdisj i j hne
    have ha : (fam i).a = (fam j).a := congrArg (fun p => p.1.1) hij
    have he : (fam i).e = (fam j).e := congrArg (fun p => p.2.1) hij
    obtain ⟨m, hm1, hm2⟩ := exists_between (fam i).hlt
    exact Set.disjoint_left.mp hdj ⟨hm1, hm2⟩ ⟨ha ▸ hm1, he ▸ hm2⟩
  have hrel : ∀ i : idx,
      Audit.A5546.RelScale S (toPair i).1 (toPair i).2 (summandOp5546 (fam i)) :=
    fun i => summand_relScale5546 hS ⟨hcnt, hdisj, hval⟩ i
  have hord : Audit.A5546.OrdRep S F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Set.countable_range toPair
    · intro p hp q hq hpq
      rcases hp with ⟨i, rfl⟩
      rcases hq with ⟨j, rfl⟩
      have hij : i ≠ j := fun h => hpq (congrArg toPair h)
      apply Set.disjoint_left.mpr
      intro x hxp hxq
      exact Set.disjoint_left.mp (hdisj i j hij) hxp hxq
    · rintro _ ⟨i, rfl⟩
      exact ⟨(fam i).hlt, _, hrel i⟩
    · intro x y hout
      apply Subtype.ext
      rw [← hS x y]
      have hout' : ∀ i : idx, ¬ (x.1 ∈ Set.Ioo (fam i).a (fam i).e ∧
          y.1 ∈ Set.Ioo (fam i).a (fam i).e) := by
        intro i hmem
        exact hout ⟨toPair i, ⟨i, rfl⟩, hmem.1, hmem.2⟩
      exact (hval x.1 x.2 y.1 y.2).2 hout'
  refine ⟨hinj, hord, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨_, hrel i, ?_⟩
  intro B hB
  exact Audit.A5546.scale_unique (fam i).hlt hB (hrel i)

lemma ordRep_to_ordSum5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1)
    {F : Set (Audit.A5546.U × Audit.A5546.U)}
    (hord : Audit.A5546.OrdRep S F) :
    ∃ fam : F → Audit.A5546s1.OrdinalSummand,
      Audit.A5546s1.IsOrdinalSumOf SR F fam ∧
      ∀ p : F, (fam p).a = p.1.1.1 ∧ (fam p).e = p.1.2.1 ∧
        Audit.A5546.RelScale S p.1.1 p.1.2 (summandOp5546 (fam p)) := by
  classical
  have htile : ∀ p : F, ∃ A, Audit.A5546.RelScale S p.1.1 p.1.2 A :=
    fun p => (hord.parts p.1 p.2).2
  let chosenA : F → Audit.A5546.Op := fun p => Classical.choose (htile p)
  have hchosenA : ∀ p : F, Audit.A5546.RelScale S p.1.1 p.1.2 (chosenA p) :=
    fun p => Classical.choose_spec (htile p)
  let fam : F → Audit.A5546s1.OrdinalSummand := fun p =>
    { a := p.1.1.1
      e := p.1.2.1
      ha := p.1.1.2.1
      he := p.1.2.2.2
      hlt := (hord.parts p.1 p.2).1
      S := extOp5546 (chosenA p)
      hS := by
        unfold Audit.A5546s1.IsContinuousArchimedeanTConorm Audit.A5546s1.IsContinuousTConorm
        have hr := hchosenA p
        have heq := extOp5546_eq (chosenA p)
        exact ⟨⟨(conorm_iff5546 heq).mp hr.1, (cont_iff5546 heq).mp hr.2.1⟩,
               (arch_iff5546 heq hr.1).mp hr.2.2.1⟩ }
  refine ⟨fam, ?_, ?_⟩
  · unfold Audit.A5546s1.IsOrdinalSumOf
    refine ⟨?_, ?_, ?_⟩
    · exact Set.countable_coe_iff.mpr hord.count
    · intro p q hpq
      have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have hdj := hord.separate p.2 q.2 hne
      apply Set.disjoint_left.mpr
      intro x hxp hxq
      have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
        Set.mem_Icc.mpr ⟨le_trans p.1.1.2.1 hxp.1.le, le_trans hxp.2.le p.1.2.2.2⟩
      exact Set.disjoint_left.mp hdj
        (show (⟨x, hx⟩ : Audit.A5546.U) ∈ Audit.A5546.spanU p.1 from hxp)
        (show (⟨x, hx⟩ : Audit.A5546.U) ∈ Audit.A5546.spanU q.1 from hxq)
    · intro x hx y hy
      constructor
      · intro p ⟨hxp, hyp⟩
        have hlt : p.1.1 < p.1.2 := (hord.parts p.1 p.2).1
        have hu : (x - p.1.1.1) / (p.1.2.1 - p.1.1.1) ∈ Set.Icc (0 : ℝ) 1 :=
          div_mem_Icc5546 hlt (Set.Ioo_subset_Icc_self hxp)
        have hv : (y - p.1.1.1) / (p.1.2.1 - p.1.1.1) ∈ Set.Icc (0 : ℝ) 1 :=
          div_mem_Icc5546 hlt (Set.Ioo_subset_Icc_self hyp)
        let u : Audit.A5546.U := ⟨(x - p.1.1.1) / (p.1.2.1 - p.1.1.1), hu⟩
        let v : Audit.A5546.U := ⟨(y - p.1.1.1) / (p.1.2.1 - p.1.1.1), hv⟩
        have hlu : Audit.A5546.linU p.1.1 p.1.2 u = ⟨x, hx⟩ := by
          apply Subtype.ext
          rw [linU_val5546]
          exact linU_inv5546 hlt x
        have hlv : Audit.A5546.linU p.1.1 p.1.2 v = ⟨y, hy⟩ := by
          apply Subtype.ext
          rw [linU_val5546]
          exact linU_inv5546 hlt y
        rw [hS ⟨x, hx⟩ ⟨y, hy⟩, ← hlu, ← hlv, (hchosenA p).2.2.2 u v, linU_val5546]
        change p.1.1.1 + (p.1.2.1 - p.1.1.1) * (chosenA p u v).1 =
          p.1.1.1 + (p.1.2.1 - p.1.1.1) * extOp5546 (chosenA p) u.1 v.1
        rw [extOp5546_eq]
      · intro hout
        rw [hS ⟨x, hx⟩ ⟨y, hy⟩]
        have hout' : ¬ ∃ q ∈ F, (⟨x, hx⟩ : Audit.A5546.U) ∈ Audit.A5546.spanU q ∧
            (⟨y, hy⟩ : Audit.A5546.U) ∈ Audit.A5546.spanU q := by
          rintro ⟨q, hq, hxq, hyq⟩
          exact hout ⟨q, hq⟩ ⟨hxq, hyq⟩
        exact congrArg Subtype.val (hord.outside ⟨x, hx⟩ ⟨y, hy⟩ hout')
  · intro p
    refine ⟨rfl, rfl, ?_⟩
    have hfun : summandOp5546 (fam p) = chosenA p := by
      funext u v
      apply Subtype.ext
      exact extOp5546_eq (chosenA p) u v
    rw [hfun]
    exact hchosenA p

lemma rep_iff5546 {S : Audit.A5546.Op} {SR : ℝ → ℝ → ℝ}
    (hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1) :
    (∃! F : Set (Audit.A5546.U × Audit.A5546.U),
      Audit.A5546.OrdRep S F ∧ ∀ i ∈ F, ∃! A, Audit.A5546.RelScale S i.1 i.2 A) ↔
    Audit.A5546s1.UniqueOrdinalSumRep SR := by
  constructor
  · rintro ⟨F, ⟨hord, hAuniq⟩, hFuniq⟩
    obtain ⟨fam, hsum, hfam⟩ := ordRep_to_ordSum5546 hS hord
    refine ⟨F, fam, hsum, ?_⟩
    intro idx' fam' hsum'
    have hres := ordSum_to_ordRep5546 hS hsum'
    let toPair : idx' → Audit.A5546.U × Audit.A5546.U :=
      fun i => (⟨(fam' i).a, (fam' i).ha, (fam' i).hlt.le.trans (fam' i).he⟩,
                ⟨(fam' i).e, (fam' i).ha.trans (fam' i).hlt.le, (fam' i).he⟩)
    have hFeq : Set.range toPair = F := hFuniq (Set.range toPair) ⟨hres.2.1, hres.2.2⟩
    let e1 : idx' ≃ Set.range toPair := Equiv.ofInjective toPair hres.1
    let e2 : Set.range toPair ≃ F :=
      { toFun := fun x => ⟨x.1, hFeq ▸ x.2⟩
        invFun := fun x => ⟨x.1, hFeq.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let σ : F ≃ idx' := (e1.trans e2).symm
    refine ⟨σ, ?_⟩
    intro p
    have hp : toPair (σ p) = p.1 := by
      have h1 : (e1.trans e2) (σ p) = p := (e1.trans e2).apply_symm_apply p
      exact congrArg Subtype.val h1
    have ha : (fam' (σ p)).a = (fam p).a := by
      rw [(hfam p).1]
      exact congrArg (fun q => q.1.1) hp
    have he : (fam' (σ p)).e = (fam p).e := by
      rw [(hfam p).2.1]
      exact congrArg (fun q => q.2.1) hp
    refine ⟨ha, he, ?_⟩
    intro u hu v hv
    have hR1 : Audit.A5546.RelScale S p.1.1 p.1.2 (summandOp5546 (fam p)) := (hfam p).2.2
    have hR2' := summand_relScale5546 hS hsum' (σ p)
    have hpa : (⟨(fam' (σ p)).a, (fam' (σ p)).ha, (fam' (σ p)).hlt.le.trans (fam' (σ p)).he⟩ :
        Audit.A5546.U) = p.1.1 := Subtype.ext (ha.trans (hfam p).1)
    have hpe : (⟨(fam' (σ p)).e, (fam' (σ p)).ha.trans (fam' (σ p)).hlt.le, (fam' (σ p)).he⟩ :
        Audit.A5546.U) = p.1.2 := Subtype.ext (he.trans (hfam p).2.1)
    have hR2 : Audit.A5546.RelScale S p.1.1 p.1.2 (summandOp5546 (fam' (σ p))) := by
      rw [← hpa, ← hpe]
      exact hR2'
    have hAeq : summandOp5546 (fam' (σ p)) = summandOp5546 (fam p) :=
      Audit.A5546.scale_unique (hord.parts p.1 p.2).1 hR2 hR1
    exact congrArg (fun f => (f ⟨u, hu⟩ ⟨v, hv⟩).1) hAeq
  · rintro ⟨idx, fam, hsum, huniq⟩
    have hres := ordSum_to_ordRep5546 hS hsum
    let toPair : idx → Audit.A5546.U × Audit.A5546.U :=
      fun i => (⟨(fam i).a, (fam i).ha, (fam i).hlt.le.trans (fam i).he⟩,
                ⟨(fam i).e, (fam i).ha.trans (fam i).hlt.le, (fam i).he⟩)
    refine ⟨Set.range toPair, ⟨hres.2.1, hres.2.2⟩, ?_⟩
    rintro F' ⟨hord', _⟩
    obtain ⟨fam', hsum', hfam'⟩ := ordRep_to_ordSum5546 hS hord'
    obtain ⟨σ, hσ⟩ := huniq F' fam' hsum'
    ext p
    constructor
    · intro hp
      let i := σ.symm ⟨p, hp⟩
      refine ⟨i, ?_⟩
      have hspec := hσ i
      have hsi : σ i = ⟨p, hp⟩ := σ.apply_symm_apply ⟨p, hp⟩
      rw [hsi] at hspec
      have h1 : (fam i).a = p.1.1 := hspec.1.symm.trans (hfam' ⟨p, hp⟩).1
      have h2 : (fam i).e = p.2.1 := hspec.2.1.symm.trans (hfam' ⟨p, hp⟩).2.1
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rintro ⟨i, rfl⟩
      have hspec := hσ i
      have h1 : (fam i).a = (σ i).1.1.1 := hspec.1.symm.trans (hfam' (σ i)).1
      have h2 : (fam i).e = (σ i).1.2.1 := hspec.2.1.symm.trans (hfam' (σ i)).2.1
      have heq : toPair i = (σ i).1 := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      rw [heq]
      exact (σ i).2

theorem solution : Audit.A5546.claim_1 ↔ Audit.A5546s1.claim_1 := by
  constructor
  · intro h SR
    by_cases hclosed : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, SR x y ∈ Set.Icc (0 : ℝ) 1
    · let S : Audit.A5546.Op := fun x y => ⟨SR x.1 y.1, hclosed x.1 x.2 y.1 y.2⟩
      have hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1 := fun _ _ => rfl
      calc Audit.A5546s1.IsContinuousTConorm SR
          ↔ Audit.A5546.Conorm S ∧ Audit.A5546.Cont S :=
            and_congr (conorm_iff5546 hS).symm (cont_iff5546 hS).symm
        _ ↔ ∃! F : Set (Audit.A5546.U × Audit.A5546.U),
              Audit.A5546.OrdRep S F ∧ ∀ i ∈ F, ∃! A, Audit.A5546.RelScale S i.1 i.2 A :=
            h S
        _ ↔ Audit.A5546s1.UniqueOrdinalSumRep SR := rep_iff5546 hS
    · constructor
      · intro hct
        exact (hclosed hct.1.1).elim
      · rintro ⟨idx, fam, hsum, _⟩
        exact (hclosed (fun x hx y hy => ordSum_mem_Icc5546 hsum hx hy)).elim
  · intro h S
    let SR := extOp5546 S
    have hS : ∀ x y : Audit.A5546.U, SR x.1 y.1 = (S x y).1 := extOp5546_eq S
    calc Audit.A5546.Conorm S ∧ Audit.A5546.Cont S
        ↔ Audit.A5546s1.IsContinuousTConorm SR :=
          and_congr (conorm_iff5546 hS) (cont_iff5546 hS)
      _ ↔ Audit.A5546s1.UniqueOrdinalSumRep SR := h SR
      _ ↔ ∃! F : Set (Audit.A5546.U × Audit.A5546.U),
            Audit.A5546.OrdRep S F ∧ ∀ i ∈ F, ∃! A, Audit.A5546.RelScale S i.1 i.2 A :=
          (rep_iff5546 hS).symm

end Sub.S9076
