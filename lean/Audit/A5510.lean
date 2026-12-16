import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5510

open Set
open scoped Classical

structure Res (L : Type) [CompleteLattice L] where
  mul : L → L → L
  imp : L → L → L
  comm : ∀ a b, mul a b = mul b a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  unit : ∀ a, mul a ⊤ = a
  adj : ∀ {a b c}, mul a b ≤ c ↔ a ≤ imp b c

variable {L X Y : Type} [CompleteLattice L]

def LOrd (r : Res L) (h : X → X → L) : Prop :=
  (∀ x, h x x = ⊤) ∧ (∀ x y z, r.mul (h x y) (h y z) ≤ h x z) ∧
  ∀ x y, h x y = ⊤ → h y x = ⊤ → x = y

def negL (r : Res L) (a : L) := r.imp a ⊥
def DoubleNeg (r : Res L) := ∀ a, negL r (negL r a) = a

theorem res_mono (r : Res L) {a b c d : L} (h : a ≤ b) (g : c ≤ d) : r.mul a c ≤ r.mul b d := by
  have h' : r.mul a c ≤ r.mul b c := r.adj.mpr (h.trans (r.adj.mp le_rfl))
  exact h'.trans (by rw [r.comm b c, r.comm b d]; exact r.adj.mpr (g.trans (r.adj.mp le_rfl)))

theorem res_eval (r : Res L) (a b : L) : r.mul (r.imp a b) a ≤ b := r.adj.mpr le_rfl

theorem res_top (r : Res L) (a b : L) : r.imp a b = ⊤ ↔ a ≤ b := by
  rw [eq_top_iff, ← r.adj, r.comm, r.unit]

theorem res_unit (r : Res L) (a : L) : r.imp ⊤ a = a := by
  apply le_antisymm
  · simpa only [r.unit] using res_eval r ⊤ a
  · exact r.adj.mp (r.unit a).le

theorem res_inc (r : Res L) {a b c : L} (h : b ≤ c) : r.imp a b ≤ r.imp a c :=
  r.adj.mp ((res_eval r a b).trans h)

theorem res_ant (r : Res L) {a b c : L} (h : a ≤ b) : r.imp b c ≤ r.imp a c :=
  r.adj.mp ((res_mono r le_rfl h).trans (res_eval r b c))

theorem res_zero (r : Res L) (a : L) : r.mul ⊥ a = ⊥ :=
  le_bot_iff.mp (r.adj.mpr bot_le)

theorem res_curry (r : Res L) (a b c : L) : r.imp (r.mul a b) c = r.imp a (r.imp b c) := by
  apply eq_of_forall_le_iff
  intro z
  rw [← r.adj, ← r.adj, ← r.adj, r.assoc]

theorem res_comm (r : Res L) (a b c : L) : r.imp a (r.imp b c) = r.imp b (r.imp a c) := by
  rw [← res_curry, ← res_curry, r.comm]

theorem res_inf (r : Res L) {J : Type} (a : L) (f : J → L) :
    r.imp a (⨅ i, f i) = ⨅ i, r.imp a (f i) := by
  apply eq_of_forall_le_iff
  intro z
  simp only [← r.adj, le_iInf_iff]

theorem res_sup (r : Res L) {J : Type} (f : J → L) (a : L) :
    r.imp (⨆ i, f i) a = ⨅ i, r.imp (f i) a := by
  apply eq_of_forall_le_iff
  intro z
  rw [← r.adj, r.comm, r.adj, iSup_le_iff, le_iInf_iff]
  exact forall_congr' fun i => by rw [← r.adj, r.comm, r.adj]


abbrev U52 := ↥unitInterval

def fp52_IsUSC (f : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, IsClosed {x : ℝ | α ≤ f x}

def fp52_levelZero (u : ℝ → ℝ) : Set ℝ :=
  closure {x : ℝ | 0 < u x}

def fp52_levelSet (u : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  {x : ℝ | α ≤ u x}

structure fp52_IsFuzzyNumber (u : ℝ → ℝ) : Prop where
  mem_Icc : ∀ x : ℝ, 0 ≤ u x ∧ u x ≤ 1
  normal : ∃ x0 : ℝ, u x0 = 1
  convex : ∀ x y lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    min (u x) (u y) ≤ u (lam * x + (1 - lam) * y)
  usc : fp52_IsUSC u
  compact_support : IsCompact (fp52_levelZero u)

def fp52_IsBoundedFuzzyNumber (M : ℝ) (u : ℝ → ℝ) : Prop :=
  fp52_IsFuzzyNumber u ∧ fp52_levelZero u ⊆ Set.Icc (-M) M

noncomputable def fp52_zeroLeft (u : ℝ → ℝ) : ℝ :=
  sInf (fp52_levelZero u)

noncomputable def fp52_zeroRight (u : ℝ → ℝ) : ℝ :=
  sSup (fp52_levelZero u)

noncomputable def fp52_levelLeft (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf (fp52_levelSet u α)

noncomputable def fp52_levelRight (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup (fp52_levelSet u α)

noncomputable def fp52_oneLeft (u : ℝ → ℝ) : ℝ :=
  fp52_levelLeft u 1

noncomputable def fp52_oneRight (u : ℝ → ℝ) : ℝ :=
  fp52_levelRight u 1

noncomputable def fp52_uLeftAt (u : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ c then u x else 1

noncomputable def fp52_uRightAt (u : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  if c ≤ x then u x else 1

noncomputable def fp52_uLeft (u : ℝ → ℝ) : ℝ → ℝ :=
  fp52_uLeftAt u (fp52_oneLeft u)

noncomputable def fp52_uRight (u : ℝ → ℝ) : ℝ → ℝ :=
  fp52_uRightAt u (fp52_oneLeft u)

noncomputable def fp52_uLeftPiecewise (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < fp52_zeroLeft u then 0
  else if x ≤ fp52_oneLeft u then u x
  else 1

noncomputable def fp52_uRightPiecewise (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < fp52_oneLeft u then 1
  else if x ≤ fp52_zeroRight u then u x
  else 0

structure fp52_IsLRPair (f g : ℝ → ℝ) : Prop where
  mem_Icc_f : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1
  mem_Icc_g : ∀ x : ℝ, 0 ≤ g x ∧ g x ≤ 1
  usc_f : fp52_IsUSC f
  usc_g : fp52_IsUSC g
  mono_f : Monotone f
  anti_g : Antitone g
  exists_zeros : ∃ x0 x1 : ℝ, f x0 = 0 ∧ g x1 = 0
  max_eq_one : ∀ x : ℝ, max (f x) (g x) = 1

theorem fp52_convex_comb_between {x y z : ℝ} (hxz : x ≤ z) (hzy : z ≤ y) (hxy : x < y) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ lam * x + (1 - lam) * y = z := by
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have hne : y - x ≠ 0 := ne_of_gt hpos
  have h1 : (y - x) / (y - x) = 1 := div_self hne
  have hsub : 1 - (y - z) / (y - x) = (z - x) / (y - x) := by
    rw [← h1, ← sub_div]
    congr 1
    ring
  refine ⟨(y - z) / (y - x), div_nonneg (sub_nonneg.mpr hzy) (le_of_lt hpos), ?_, ?_⟩
  · have hnn : 0 ≤ (z - x) / (y - x) := div_nonneg (sub_nonneg.mpr hxz) (le_of_lt hpos)
    linarith
  · rw [hsub, mul_comm ((y - z) / (y - x)) x, ← mul_div_assoc,
        mul_comm ((z - x) / (y - x)) y, ← mul_div_assoc, ← add_div]
    have hnum : x * (y - z) + y * (z - x) = z * (y - x) := by ring
    rw [hnum, mul_div_assoc, h1, mul_one]

theorem fp52_min_le_of_between {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {x y z : ℝ} (hxz : x ≤ z) (hzy : z ≤ y) :
    min (u x) (u y) ≤ u z := by
  by_cases hxy : x < y
  · obtain ⟨lam, h0, h1, hcomb⟩ := fp52_convex_comb_between hxz hzy hxy
    have hconv := hu.convex x y lam h0 h1
    rw [hcomb] at hconv
    exact hconv
  · have hyx_le : y ≤ x := not_lt.mp hxy
    have hzx : z = x := by linarith
    have hyx : y = x := by linarith
    rw [hzx, hyx, min_self]


theorem fp52_csInf_mem {s : Set ℝ} (hs : IsClosed s) (hne : s.Nonempty) (hb : BddBelow s) :
    sInf s ∈ s := by
  rw [← hs.closure_eq, Metric.mem_closure_iff, hs.closure_eq]
  intro ε hε
  have hex : ∃ y ∈ s, y < sInf s + ε := by
    by_contra h
    have hle : sInf s + ε ≤ sInf s :=
      le_csInf hne (fun y hy => not_lt.mp (fun hlt => h ⟨y, hy, hlt⟩))
    linarith
  obtain ⟨y, hy, hylt⟩ := hex
  refine ⟨y, hy, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle : sInf s ≤ y := csInf_le hb hy
  constructor <;> linarith

theorem fp52_csSup_mem {s : Set ℝ} (hs : IsClosed s) (hne : s.Nonempty) (hb : BddAbove s) :
    sSup s ∈ s := by
  rw [← hs.closure_eq, Metric.mem_closure_iff, hs.closure_eq]
  intro ε hε
  have hex : ∃ y ∈ s, sSup s - ε < y := by
    by_contra h
    have hle : sSup s ≤ sSup s - ε :=
      csSup_le hne (fun y hy => not_lt.mp (fun hlt => h ⟨y, hy, hlt⟩))
    linarith
  obtain ⟨y, hy, hylt⟩ := hex
  refine ⟨y, hy, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle : y ≤ sSup s := le_csSup hb hy
  constructor <;> linarith

theorem fp52_compact_bddBelow {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty) :
    BddBelow s := by
  obtain ⟨a, _, hmin⟩ := hs.exists_isMinOn hne (continuousOn_id : ContinuousOn (fun x : ℝ => x) s)
  exact ⟨a, fun x hx => hmin hx⟩

theorem fp52_compact_bddAbove {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty) :
    BddAbove s := by
  obtain ⟨b, _, hmax⟩ := hs.exists_isMaxOn hne (continuousOn_id : ContinuousOn (fun x : ℝ => x) s)
  exact ⟨b, fun x hx => hmax hx⟩

theorem fp52_compact_sInf_mem {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty) :
    sInf s ∈ s := by
  obtain ⟨a, ha, hmin⟩ := hs.exists_isMinOn hne (continuousOn_id : ContinuousOn (fun x : ℝ => x) s)
  have hle : ∀ x ∈ s, a ≤ x := fun x hx => hmin hx
  have heq : sInf s = a := le_antisymm (csInf_le ⟨a, hle⟩ ha) (le_csInf hne hle)
  rw [heq]
  exact ha

theorem fp52_compact_sSup_mem {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty) :
    sSup s ∈ s := by
  obtain ⟨b, hb, hmax⟩ := hs.exists_isMaxOn hne (continuousOn_id : ContinuousOn (fun x : ℝ => x) s)
  have hge : ∀ x ∈ s, x ≤ b := fun x hx => hmax hx
  have heq : sSup s = b := le_antisymm (csSup_le hne hge) (le_csSup ⟨b, hge⟩ hb)
  rw [heq]
  exact hb

theorem fp52_levelSet_nonempty {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {α : ℝ} (hα : α ≤ 1) : (fp52_levelSet u α).Nonempty := by
  obtain ⟨x0, hx0⟩ := hu.normal
  refine ⟨x0, ?_⟩
  rw [fp52_levelSet, Set.mem_ofPred_eq, hx0]
  exact hα

theorem fp52_levelSet_subset_levelZero {u : ℝ → ℝ} {α : ℝ} (hα : 0 < α) :
    fp52_levelSet u α ⊆ fp52_levelZero u := by
  intro x hx
  have hpos : x ∈ {t : ℝ | 0 < u t} := lt_of_lt_of_le hα hx
  exact subset_closure hpos

theorem fp52_levelSet_isCompact {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {α : ℝ} (hα : 0 < α) : IsCompact (fp52_levelSet u α) :=
  hu.compact_support.of_isClosed_subset (hu.usc α) (fp52_levelSet_subset_levelZero hα)

theorem fp52_levelSet_eq_Icc {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    fp52_levelSet u α = Set.Icc (fp52_levelLeft u α) (fp52_levelRight u α) := by
  have hne : (fp52_levelSet u α).Nonempty := fp52_levelSet_nonempty hu hα1
  have hcomp : IsCompact (fp52_levelSet u α) := fp52_levelSet_isCompact hu hα0
  have hbb : BddBelow (fp52_levelSet u α) := fp52_compact_bddBelow hcomp hne
  have hba : BddAbove (fp52_levelSet u α) := fp52_compact_bddAbove hcomp hne
  have hL : fp52_levelLeft u α ∈ fp52_levelSet u α := fp52_compact_sInf_mem hcomp hne
  have hR : fp52_levelRight u α ∈ fp52_levelSet u α := fp52_compact_sSup_mem hcomp hne
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le hbb hx, le_csSup hba hx⟩
  · intro hx
    have hmin : min (u (fp52_levelLeft u α)) (u (fp52_levelRight u α)) ≤ u x :=
      fp52_min_le_of_between hu hx.1 hx.2
    exact le_trans (le_min hL hR) hmin

theorem fp52_levelOne_eq_Icc {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_levelSet u 1 = Set.Icc (fp52_oneLeft u) (fp52_oneRight u) :=
  fp52_levelSet_eq_Icc hu (zero_lt_one : (0 : ℝ) < 1) (le_rfl : (1 : ℝ) ≤ 1)

theorem fp52_oneLeft_mem_levelOne {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_oneLeft u ∈ fp52_levelSet u 1 :=
  fp52_compact_sInf_mem
    (fp52_levelSet_isCompact hu (zero_lt_one : (0 : ℝ) < 1))
    (fp52_levelSet_nonempty hu (le_rfl : (1 : ℝ) ≤ 1))

theorem fp52_oneRight_mem_levelOne {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_oneRight u ∈ fp52_levelSet u 1 :=
  fp52_compact_sSup_mem
    (fp52_levelSet_isCompact hu (zero_lt_one : (0 : ℝ) < 1))
    (fp52_levelSet_nonempty hu (le_rfl : (1 : ℝ) ≤ 1))

theorem fp52_eval_oneLeft {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    u (fp52_oneLeft u) = 1 :=
  le_antisymm (hu.mem_Icc (fp52_oneLeft u)).2 (fp52_oneLeft_mem_levelOne hu)

theorem fp52_eval_oneRight {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    u (fp52_oneRight u) = 1 :=
  le_antisymm (hu.mem_Icc (fp52_oneRight u)).2 (fp52_oneRight_mem_levelOne hu)

theorem fp52_oneLeft_le_and_le_oneRight {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_oneLeft u ≤ c ∧ c ≤ fp52_oneRight u := by
  have hmem : c ∈ fp52_levelSet u 1 := le_of_eq hc.symm
  rw [fp52_levelOne_eq_Icc hu, Set.mem_Icc] at hmem
  exact hmem

theorem fp52_levelZero_nonempty {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    (fp52_levelZero u).Nonempty := by
  obtain ⟨x0, hx0⟩ := hu.normal
  have hpos : x0 ∈ {t : ℝ | 0 < u t} := by
    rw [Set.mem_ofPred_eq, hx0]
    exact zero_lt_one
  exact ⟨x0, subset_closure hpos⟩

theorem fp52_levelZero_eq_Icc {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_levelZero u = Set.Icc (fp52_zeroLeft u) (fp52_zeroRight u) := by
  have hne : (fp52_levelZero u).Nonempty := fp52_levelZero_nonempty hu
  have hcomp : IsCompact (fp52_levelZero u) := hu.compact_support
  have hbb : BddBelow (fp52_levelZero u) := fp52_compact_bddBelow hcomp hne
  have hba : BddAbove (fp52_levelZero u) := fp52_compact_bddAbove hcomp hne
  have hL : fp52_zeroLeft u ∈ fp52_levelZero u := fp52_compact_sInf_mem hcomp hne
  have hR : fp52_zeroRight u ∈ fp52_levelZero u := fp52_compact_sSup_mem hcomp hne
  ext z
  constructor
  · intro hz
    exact ⟨csInf_le hbb hz, le_csSup hba hz⟩
  · intro hz
    rcases eq_or_lt_of_le hz.1 with rfl | hLz
    · exact hL
    · rcases eq_or_lt_of_le hz.2 with rfl | hzR
      · exact hR
      · let ε : ℝ := min (z - fp52_zeroLeft u) (fp52_zeroRight u - z)
        have hε : 0 < ε := lt_min (sub_pos.mpr hLz) (sub_pos.mpr hzR)
        have hε1 : ε ≤ z - fp52_zeroLeft u := min_le_left _ _
        have hε2 : ε ≤ fp52_zeroRight u - z := min_le_right _ _
        have hL' : fp52_zeroLeft u ∈ closure {t : ℝ | 0 < u t} := hL
        have hR' : fp52_zeroRight u ∈ closure {t : ℝ | 0 < u t} := hR
        obtain ⟨x, hxpos, hxdist⟩ := Metric.mem_closure_iff.mp hL' ε hε
        obtain ⟨y, hypos, hydist⟩ := Metric.mem_closure_iff.mp hR' ε hε
        rw [Real.dist_eq, abs_lt] at hxdist hydist
        have hxz : x ≤ z := by linarith
        have hzy : z ≤ y := by linarith
        have hux : 0 < u x := hxpos
        have huy : 0 < u y := hypos
        have hmin : min (u x) (u y) ≤ u z := fp52_min_le_of_between hu hxz hzy
        have hzmem : z ∈ {t : ℝ | 0 < u t} := lt_of_lt_of_le (lt_min hux huy) hmin
        exact subset_closure hzmem

theorem fp52_endpoints_order {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_zeroLeft u ≤ fp52_oneLeft u ∧
    fp52_oneLeft u ≤ fp52_oneRight u ∧
    fp52_oneRight u ≤ fp52_zeroRight u := by
  have h1L_mem : fp52_oneLeft u ∈ fp52_levelSet u 1 := fp52_oneLeft_mem_levelOne hu
  have h1R_mem : fp52_oneRight u ∈ fp52_levelSet u 1 := fp52_oneRight_mem_levelOne hu
  have h1L_zero : fp52_oneLeft u ∈ fp52_levelZero u :=
    fp52_levelSet_subset_levelZero (zero_lt_one : (0 : ℝ) < 1) h1L_mem
  have h1R_zero : fp52_oneRight u ∈ fp52_levelZero u :=
    fp52_levelSet_subset_levelZero (zero_lt_one : (0 : ℝ) < 1) h1R_mem
  rw [fp52_levelZero_eq_Icc hu, Set.mem_Icc] at h1L_zero h1R_zero
  rw [fp52_levelOne_eq_Icc hu, Set.mem_Icc] at h1L_mem
  exact ⟨h1L_zero.1, h1L_mem.2, h1R_zero.2⟩

theorem fp52_eq_zero_of_lt_zeroLeft {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {x : ℝ} (hx : x < fp52_zeroLeft u) : u x = 0 := by
  have hle : 0 ≤ u x := (hu.mem_Icc x).1
  by_contra hne
  have hpos : x ∈ {t : ℝ | 0 < u t} := lt_of_le_of_ne hle (Ne.symm hne)
  have hmem : x ∈ fp52_levelZero u := subset_closure hpos
  rw [fp52_levelZero_eq_Icc hu, Set.mem_Icc] at hmem
  linarith

theorem fp52_eq_zero_of_zeroRight_lt {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {x : ℝ} (hx : fp52_zeroRight u < x) : u x = 0 := by
  have hle : 0 ≤ u x := (hu.mem_Icc x).1
  by_contra hne
  have hpos : x ∈ {t : ℝ | 0 < u t} := lt_of_le_of_ne hle (Ne.symm hne)
  have hmem : x ∈ fp52_levelZero u := subset_closure hpos
  rw [fp52_levelZero_eq_Icc hu, Set.mem_Icc] at hmem
  linarith

theorem fp52_isBoundedFuzzyNumber_iff {M : ℝ} {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_IsBoundedFuzzyNumber M u ↔ -M ≤ fp52_zeroLeft u ∧ fp52_zeroRight u ≤ M := by
  unfold fp52_IsBoundedFuzzyNumber
  constructor
  · rintro ⟨_, hsub⟩
    have hL : fp52_zeroLeft u ∈ Set.Icc (-M) M :=
      hsub (fp52_compact_sInf_mem hu.compact_support (fp52_levelZero_nonempty hu))
    have hR : fp52_zeroRight u ∈ Set.Icc (-M) M :=
      hsub (fp52_compact_sSup_mem hu.compact_support (fp52_levelZero_nonempty hu))
    exact ⟨hL.1, hR.2⟩
  · rintro ⟨hM1, hM2⟩
    refine ⟨hu, ?_⟩
    intro x hx
    rw [fp52_levelZero_eq_Icc hu, Set.mem_Icc] at hx
    exact ⟨le_trans hM1 hx.1, le_trans hx.2 hM2⟩

theorem fp52_mono_on_Iic_peak {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c x y : ℝ} (hc : u c = 1) (hxy : x ≤ y) (hyc : y ≤ c) :
    u x ≤ u y := by
  have hmin : min (u x) (u c) ≤ u y := fp52_min_le_of_between hu hxy hyc
  rw [hc, min_eq_left (hu.mem_Icc x).2] at hmin
  exact hmin

theorem fp52_anti_on_Ici_peak {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c x y : ℝ} (hc : u c = 1) (hcx : c ≤ x) (hxy : x ≤ y) :
    u y ≤ u x := by
  have hmin : min (u c) (u y) ≤ u x := fp52_min_le_of_between hu hcx hxy
  rw [hc, min_eq_right (hu.mem_Icc y).2] at hmin
  exact hmin

theorem fp52_eq_one_between_peaks {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c1 c2 x : ℝ} (hc1 : u c1 = 1) (hc2 : u c2 = 1) (h1 : c1 ≤ x) (h2 : x ≤ c2) :
    u x = 1 := by
  have hmin : min (u c1) (u c2) ≤ u x := fp52_min_le_of_between hu h1 h2
  rw [hc1, hc2, min_self] at hmin
  exact le_antisymm (hu.mem_Icc x).2 hmin

theorem fp52_uLeftAt_eq_uLeft {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_uLeftAt u c = fp52_uLeft u := by
  funext x
  unfold fp52_uLeft fp52_uLeftAt
  have h1L : u (fp52_oneLeft u) = 1 := fp52_eval_oneLeft hu
  have h1L_le_c : fp52_oneLeft u ≤ c := (fp52_oneLeft_le_and_le_oneRight hu hc).1
  by_cases hx1 : x ≤ fp52_oneLeft u
  · have hxc : x ≤ c := le_trans hx1 h1L_le_c
    rw [ite_eq_left hxc, ite_eq_left hx1]
  · rw [ite_eq_right hx1]
    by_cases hxc : x ≤ c
    · rw [ite_eq_left hxc]
      exact fp52_eq_one_between_peaks hu h1L hc (le_of_lt (not_le.mp hx1)) hxc
    · rw [ite_eq_right hxc]

theorem fp52_uRightAt_eq_uRight {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_uRightAt u c = fp52_uRight u := by
  funext x
  unfold fp52_uRight fp52_uRightAt
  have h1L : u (fp52_oneLeft u) = 1 := fp52_eval_oneLeft hu
  have h1L_le_c : fp52_oneLeft u ≤ c := (fp52_oneLeft_le_and_le_oneRight hu hc).1
  by_cases hcx : c ≤ x
  · have h1Lx : fp52_oneLeft u ≤ x := le_trans h1L_le_c hcx
    rw [ite_eq_left hcx, ite_eq_left h1Lx]
  · rw [ite_eq_right hcx]
    by_cases h1Lx : fp52_oneLeft u ≤ x
    · rw [ite_eq_left h1Lx]
      exact (fp52_eq_one_between_peaks hu h1L hc h1Lx (le_of_lt (not_le.mp hcx))).symm
    · rw [ite_eq_right h1Lx]

theorem fp52_uLeftPiecewise_eq_uLeft {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_uLeftPiecewise u = fp52_uLeft u := by
  funext x
  unfold fp52_uLeftPiecewise fp52_uLeft fp52_uLeftAt
  have hord := fp52_endpoints_order hu
  by_cases h0 : x < fp52_zeroLeft u
  · have h1 : x ≤ fp52_oneLeft u := le_trans (le_of_lt h0) hord.1
    rw [ite_eq_left h0, ite_eq_left h1]
    exact (fp52_eq_zero_of_lt_zeroLeft hu h0).symm
  · rw [ite_eq_right h0]

theorem fp52_uRightPiecewise_eq_uRight {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_uRightPiecewise u = fp52_uRight u := by
  funext x
  unfold fp52_uRightPiecewise fp52_uRight fp52_uRightAt
  by_cases h1 : x < fp52_oneLeft u
  · rw [ite_eq_left h1, ite_eq_right (not_le.mpr h1)]
  · have h1le : fp52_oneLeft u ≤ x := not_lt.mp h1
    rw [ite_eq_right h1, ite_eq_left h1le]
    by_cases h0 : x ≤ fp52_zeroRight u
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
      exact (fp52_eq_zero_of_zeroRight_lt hu (not_le.mp h0)).symm

theorem fp52_uLeftPiecewise_eq_uLeftAt {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_uLeftPiecewise u = fp52_uLeftAt u c :=
  (fp52_uLeftPiecewise_eq_uLeft hu).trans (fp52_uLeftAt_eq_uLeft hu hc).symm

theorem fp52_uRightPiecewise_eq_uRightAt {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_uRightPiecewise u = fp52_uRightAt u c :=
  (fp52_uRightPiecewise_eq_uRight hu).trans (fp52_uRightAt_eq_uRight hu hc).symm

theorem fp52_uLeftAt_mem_Icc {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) (c x : ℝ) :
    0 ≤ fp52_uLeftAt u c x ∧ fp52_uLeftAt u c x ≤ 1 := by
  unfold fp52_uLeftAt
  by_cases h : x ≤ c
  · rw [ite_eq_left h]
    exact hu.mem_Icc x
  · rw [ite_eq_right h]
    exact ⟨zero_le_one, le_rfl⟩

theorem fp52_uRightAt_mem_Icc {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) (c x : ℝ) :
    0 ≤ fp52_uRightAt u c x ∧ fp52_uRightAt u c x ≤ 1 := by
  unfold fp52_uRightAt
  by_cases h : c ≤ x
  · rw [ite_eq_left h]
    exact hu.mem_Icc x
  · rw [ite_eq_right h]
    exact ⟨zero_le_one, le_rfl⟩

theorem fp52_uLeftAt_monotone {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    Monotone (fp52_uLeftAt u c) := by
  intro x y hxy
  unfold fp52_uLeftAt
  by_cases hy : y ≤ c
  · have hx : x ≤ c := le_trans hxy hy
    rw [ite_eq_left hx, ite_eq_left hy]
    exact fp52_mono_on_Iic_peak hu hc hxy hy
  · rw [ite_eq_right hy]
    by_cases hx : x ≤ c
    · rw [ite_eq_left hx]
      exact (hu.mem_Icc x).2
    · rw [ite_eq_right hx]


theorem fp52_uRightAt_antitone {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    Antitone (fp52_uRightAt u c) := by
  intro x y hxy
  unfold fp52_uRightAt
  by_cases hx : c ≤ x
  · have hy : c ≤ y := le_trans hx hxy
    rw [ite_eq_left hx, ite_eq_left hy]
    exact fp52_anti_on_Ici_peak hu hc hx hxy
  · rw [ite_eq_right hx]
    by_cases hy : c ≤ y
    · rw [ite_eq_left hy]
      exact (hu.mem_Icc y).2
    · rw [ite_eq_right hy]


theorem fp52_uLeftAt_usc {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_IsUSC (fp52_uLeftAt u c) := by
  intro α
  by_cases hα : α ≤ 1
  · have hset : {x : ℝ | α ≤ fp52_uLeftAt u c x} = {x : ℝ | α ≤ u x} ∪ Set.Ici c := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici]
      unfold fp52_uLeftAt
      constructor
      · intro hx
        by_cases hxc : x ≤ c
        · rw [ite_eq_left hxc] at hx
          exact Or.inl hx
        · exact Or.inr (le_of_lt (not_le.mp hxc))
      · rintro (hx | hcx)
        · by_cases hxc : x ≤ c
          · rw [ite_eq_left hxc]
            exact hx
          · rw [ite_eq_right hxc]
            exact hα
        · by_cases hxc : x ≤ c
          · have heq : x = c := le_antisymm hxc hcx
            rw [ite_eq_left hxc, heq, hc]
            exact hα
          · rw [ite_eq_right hxc]
            exact hα
    rw [hset]
    exact (hu.usc α).union isClosed_Ici
  · have hset : {x : ℝ | α ≤ fp52_uLeftAt u c x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hle : fp52_uLeftAt u c x ≤ 1 := (fp52_uLeftAt_mem_Icc hu c x).2
      have hlt : 1 < α := not_le.mp hα
      linarith
    rw [hset]
    exact isClosed_empty

theorem fp52_uRightAt_usc {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_IsUSC (fp52_uRightAt u c) := by
  intro α
  by_cases hα : α ≤ 1
  · have hset : {x : ℝ | α ≤ fp52_uRightAt u c x} = {x : ℝ | α ≤ u x} ∪ Set.Iic c := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic]
      unfold fp52_uRightAt
      constructor
      · intro hx
        by_cases hcx : c ≤ x
        · rw [ite_eq_left hcx] at hx
          exact Or.inl hx
        · exact Or.inr (le_of_lt (not_le.mp hcx))
      · rintro (hx | hxc)
        · by_cases hcx : c ≤ x
          · rw [ite_eq_left hcx]
            exact hx
          · rw [ite_eq_right hcx]
            exact hα
        · by_cases hcx : c ≤ x
          · have heq : x = c := le_antisymm hxc hcx
            rw [ite_eq_left hcx, heq, hc]
            exact hα
          · rw [ite_eq_right hcx]
            exact hα
    rw [hset]
    exact (hu.usc α).union isClosed_Iic
  · have hset : {x : ℝ | α ≤ fp52_uRightAt u c x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hle : fp52_uRightAt u c x ≤ 1 := (fp52_uRightAt_mem_Icc hu c x).2
      have hlt : 1 < α := not_le.mp hα
      linarith
    rw [hset]
    exact isClosed_empty

theorem fp52_uLeftAt_uRightAt_exists_zeros {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    ∃ x0 x1 : ℝ, fp52_uLeftAt u c x0 = 0 ∧ fp52_uRightAt u c x1 = 0 := by
  have hc1 : c ∈ fp52_levelSet u 1 := le_of_eq hc.symm
  have hc0 : c ∈ fp52_levelZero u :=
    fp52_levelSet_subset_levelZero (zero_lt_one : (0 : ℝ) < 1) hc1
  rw [fp52_levelZero_eq_Icc hu, Set.mem_Icc] at hc0
  refine ⟨fp52_zeroLeft u - 1, fp52_zeroRight u + 1, ?_, ?_⟩
  · unfold fp52_uLeftAt
    rw [ite_eq_left (by linarith : fp52_zeroLeft u - 1 ≤ c)]
    exact fp52_eq_zero_of_lt_zeroLeft hu (by linarith)
  · unfold fp52_uRightAt
    rw [ite_eq_left (by linarith : c ≤ fp52_zeroRight u + 1)]
    exact fp52_eq_zero_of_zeroRight_lt hu (by linarith)

theorem fp52_uLeftAt_max_uRightAt {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) (x : ℝ) :
    max (fp52_uLeftAt u c x) (fp52_uRightAt u c x) = 1 := by
  unfold fp52_uLeftAt fp52_uRightAt
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [ite_eq_left (le_of_lt hlt), ite_eq_right (not_le.mpr hlt)]
    exact max_eq_right (hu.mem_Icc x).2
  · simp [hc]
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left (le_of_lt hgt)]
    exact max_eq_left (hu.mem_Icc x).2

theorem fp52_min_uLeftAt_uRightAt {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) (c x : ℝ) :
    min (fp52_uLeftAt u c x) (fp52_uRightAt u c x) = u x := by
  unfold fp52_uLeftAt fp52_uRightAt
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [ite_eq_left (le_of_lt hlt), ite_eq_right (not_le.mpr hlt)]
    exact min_eq_left (hu.mem_Icc x).2
  · simp
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left (le_of_lt hgt)]
    exact min_eq_right (hu.mem_Icc x).2

theorem fp52_min_uLeft_uRight {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) (x : ℝ) :
    min (fp52_uLeft u x) (fp52_uRight u x) = u x :=
  fp52_min_uLeftAt_uRightAt hu (fp52_oneLeft u) x

theorem fp52_levelSet_eq_inter_uLeft_uRight {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) (α : ℝ) :
    fp52_levelSet u α = {x : ℝ | α ≤ fp52_uLeft u x} ∩ {x : ℝ | α ≤ fp52_uRight u x} := by
  ext x
  simp only [fp52_levelSet, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [← fp52_min_uLeft_uRight hu x, le_min_iff]

theorem fp52_prop32_forward_at {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u)
    {c : ℝ} (hc : u c = 1) :
    fp52_IsLRPair (fp52_uLeftAt u c) (fp52_uRightAt u c) ∧
    ∀ x : ℝ, min (fp52_uLeftAt u c x) (fp52_uRightAt u c x) = u x :=
  ⟨{ mem_Icc_f := fp52_uLeftAt_mem_Icc hu c
     mem_Icc_g := fp52_uRightAt_mem_Icc hu c
     usc_f := fp52_uLeftAt_usc hu hc
     usc_g := fp52_uRightAt_usc hu hc
     mono_f := fp52_uLeftAt_monotone hu hc
     anti_g := fp52_uRightAt_antitone hu hc
     exists_zeros := fp52_uLeftAt_uRightAt_exists_zeros hu hc
     max_eq_one := fp52_uLeftAt_max_uRightAt hu hc },
   fp52_min_uLeftAt_uRightAt hu c⟩

theorem fp52_prop32_forward {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_IsLRPair (fp52_uLeft u) (fp52_uRight u) ∧
    ∀ x : ℝ, min (fp52_uLeft u x) (fp52_uRight u x) = u x :=
  fp52_prop32_forward_at hu (fp52_eval_oneLeft hu)

theorem fp52_prop32_forward_piecewise {u : ℝ → ℝ} (hu : fp52_IsFuzzyNumber u) :
    fp52_IsLRPair (fp52_uLeftPiecewise u) (fp52_uRightPiecewise u) ∧
    ∀ x : ℝ, min (fp52_uLeftPiecewise u x) (fp52_uRightPiecewise u x) = u x := by
  rw [fp52_uLeftPiecewise_eq_uLeft hu, fp52_uRightPiecewise_eq_uRight hu]
  exact fp52_prop32_forward hu

theorem fp52_eq_of_uLeft_uRight_eq {u v : ℝ → ℝ}
    (hu : fp52_IsFuzzyNumber u) (hv : fp52_IsFuzzyNumber v)
    (hL : fp52_uLeft u = fp52_uLeft v) (hR : fp52_uRight u = fp52_uRight v) :
    u = v := by
  funext x
  rw [← fp52_min_uLeft_uRight hu x, ← fp52_min_uLeft_uRight hv x, hL, hR]

theorem fp52_lrPair_exists_peak {f g : ℝ → ℝ} (hpair : fp52_IsLRPair f g) :
    ∃ c : ℝ, f c = 1 ∧ g c = 1 ∧
      (∀ x : ℝ, x < c → g x = 1) ∧
      (∀ x : ℝ, c ≤ x → f x = 1) := by
  let A : Set ℝ := {x : ℝ | 1 ≤ f x}
  let B : Set ℝ := {x : ℝ | 1 ≤ g x}
  have hA_closed : IsClosed A := hpair.usc_f 1
  have hB_closed : IsClosed B := hpair.usc_g 1
  obtain ⟨x0, x1, hx0, hx1⟩ := hpair.exists_zeros
  have hA_ne : A.Nonempty := by
    have hmax : max (f x1) (g x1) = 1 := hpair.max_eq_one x1
    rw [hx1, max_eq_left (hpair.mem_Icc_f x1).1] at hmax
    exact ⟨x1, le_of_eq hmax.symm⟩
  have hA_bdd : BddBelow A := by
    refine ⟨x0, ?_⟩
    intro a ha
    by_contra hlt
    have hle : a ≤ x0 := le_of_lt (not_le.mp hlt)
    have hfa : f a ≤ f x0 := hpair.mono_f hle
    have ha1 : 1 ≤ f a := ha
    linarith
  let c : ℝ := sInf A
  have hcA : c ∈ A := fp52_csInf_mem hA_closed hA_ne hA_bdd
  have hfc : f c = 1 := le_antisymm (hpair.mem_Icc_f c).2 hcA
  have hgy_lt : ∀ x : ℝ, x < c → g x = 1 := by
    intro x hx
    have hfx_lt : f x < 1 := by
      by_contra hge
      have hxA : x ∈ A := not_lt.mp hge
      have hcx : c ≤ x := csInf_le hA_bdd hxA
      linarith
    have hmax : max (f x) (g x) = 1 := hpair.max_eq_one x
    rcases le_total (f x) (g x) with hfg | hgf
    · rw [max_eq_right hfg] at hmax
      exact hmax
    · rw [max_eq_left hgf] at hmax
      linarith
  have hgc : g c = 1 := by
    have hcB : c ∈ B := by
      rw [← hB_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      refine ⟨c - ε / 2, ?_, ?_⟩
      · exact le_of_eq (hgy_lt (c - ε / 2) (by linarith)).symm
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    exact le_antisymm (hpair.mem_Icc_g c).2 hcB
  have hfx_ge : ∀ x : ℝ, c ≤ x → f x = 1 := by
    intro x hx
    have h1 : 1 ≤ f x := by
      rw [← hfc]
      exact hpair.mono_f hx
    exact le_antisymm (hpair.mem_Icc_f x).2 h1
  exact ⟨c, hfc, hgc, hgy_lt, hfx_ge⟩

theorem fp52_min_isFuzzyNumber {f g : ℝ → ℝ} (hpair : fp52_IsLRPair f g) :
    fp52_IsFuzzyNumber (fun x : ℝ => min (f x) (g x)) := by
  obtain ⟨c, hfc, hgc, _, _⟩ := fp52_lrPair_exists_peak hpair
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨le_min (hpair.mem_Icc_f x).1 (hpair.mem_Icc_g x).1,
      le_trans (min_le_left (f x) (g x)) (hpair.mem_Icc_f x).2⟩
  · refine ⟨c, ?_⟩

    rw [hfc, hgc, min_self]
  · intro x y lam h0 h1
    rcases le_total x y with hxy | hyx
    · have hxz : x ≤ lam * x + (1 - lam) * y := by
        have hprod : 0 ≤ (1 - lam) * (y - x) := mul_nonneg (by linarith) (by linarith)
        have heq : lam * x + (1 - lam) * y - x = (1 - lam) * (y - x) := by ring
        linarith
      have hzy : lam * x + (1 - lam) * y ≤ y := by
        have hprod : 0 ≤ lam * (y - x) := mul_nonneg h0 (by linarith)
        have heq : y - (lam * x + (1 - lam) * y) = lam * (y - x) := by ring
        linarith
      exact le_min
        (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (hpair.mono_f hxz)))
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hpair.anti_g hzy)))
    · have hyz : y ≤ lam * x + (1 - lam) * y := by
        have hprod : 0 ≤ lam * (x - y) := mul_nonneg h0 (by linarith)
        have heq : lam * x + (1 - lam) * y - y = lam * (x - y) := by ring
        linarith
      have hzx : lam * x + (1 - lam) * y ≤ x := by
        have hprod : 0 ≤ (1 - lam) * (x - y) := mul_nonneg (by linarith) (by linarith)
        have heq : x - (lam * x + (1 - lam) * y) = (1 - lam) * (x - y) := by ring
        linarith
      exact le_min
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (hpair.mono_f hyz)))
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hpair.anti_g hzx)))
  · intro α
    dsimp only
    have hset : {x : ℝ | α ≤ min (f x) (g x)} = {x : ℝ | α ≤ f x} ∩ {x : ℝ | α ≤ g x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, le_min_iff]
    rw [hset]
    exact (hpair.usc_f α).inter (hpair.usc_g α)
  · unfold fp52_levelZero
    dsimp only
    obtain ⟨x0, x1, hx0, hx1⟩ := hpair.exists_zeros
    have hsub0 : {x : ℝ | 0 < min (f x) (g x)} ⊆ Set.Icc x0 x1 := by
      intro x hx
      have hpos : 0 < min (f x) (g x) := hx
      have hfx : 0 < f x := lt_of_lt_of_le hpos (min_le_left (f x) (g x))
      have hgx : 0 < g x := lt_of_lt_of_le hpos (min_le_right (f x) (g x))
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hle : x ≤ x0 := le_of_lt (not_le.mp hlt)
        have hfx0 : f x ≤ f x0 := hpair.mono_f hle
        linarith
      · by_contra hlt
        have hle : x1 ≤ x := le_of_lt (not_le.mp hlt)
        have hgx1 : g x ≤ g x1 := hpair.anti_g hle
        linarith
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub0 isClosed_Icc)

theorem fp52_uLeft_min_eq {f g : ℝ → ℝ} (hpair : fp52_IsLRPair f g) :
    fp52_uLeft (fun x : ℝ => min (f x) (g x)) = f := by
  have hu : fp52_IsFuzzyNumber (fun x : ℝ => min (f x) (g x)) := fp52_min_isFuzzyNumber hpair
  obtain ⟨c, hfc, hgc, hgy_lt, hfx_ge⟩ := fp52_lrPair_exists_peak hpair
  have huc : (fun x : ℝ => min (f x) (g x)) c = 1 := by
    dsimp only
    rw [hfc, hgc, min_self]
  rw [← fp52_uLeftAt_eq_uLeft hu huc]
  funext x
  unfold fp52_uLeftAt
  dsimp only
  by_cases hxc : x ≤ c
  · rw [ite_eq_left hxc]
    rcases eq_or_lt_of_le hxc with rfl | hlt
    · rw [hfc, hgc, min_self]
    · rw [hgy_lt x hlt, min_eq_left (hpair.mem_Icc_f x).2]
  · rw [ite_eq_right hxc]
    exact (hfx_ge x (le_of_lt (not_le.mp hxc))).symm

theorem fp52_uRight_min_eq {f g : ℝ → ℝ} (hpair : fp52_IsLRPair f g) :
    fp52_uRight (fun x : ℝ => min (f x) (g x)) = g := by
  have hu : fp52_IsFuzzyNumber (fun x : ℝ => min (f x) (g x)) := fp52_min_isFuzzyNumber hpair
  obtain ⟨c, hfc, hgc, hgy_lt, hfx_ge⟩ := fp52_lrPair_exists_peak hpair
  have huc : (fun x : ℝ => min (f x) (g x)) c = 1 := by
    dsimp only
    rw [hfc, hgc, min_self]
  rw [← fp52_uRightAt_eq_uRight hu huc]
  funext x
  unfold fp52_uRightAt
  dsimp only
  by_cases hcx : c ≤ x
  · rw [ite_eq_left hcx, hfx_ge x hcx, min_eq_right (hpair.mem_Icc_g x).2]
  · rw [ite_eq_right hcx]
    exact (hgy_lt x (not_le.mp hcx)).symm

theorem fp52_prop32_converse {f g : ℝ → ℝ} (hpair : fp52_IsLRPair f g) :
    (∃! u : ℝ → ℝ, fp52_IsFuzzyNumber u ∧ ∀ x : ℝ, u x = min (f x) (g x)) ∧
    (∀ u : ℝ → ℝ, fp52_IsFuzzyNumber u → (∀ x : ℝ, u x = min (f x) (g x)) →
      fp52_uLeft u = f ∧ fp52_uRight u = g ∧
      fp52_uLeftPiecewise u = f ∧ fp52_uRightPiecewise u = g) := by
  constructor
  · refine ⟨fun x : ℝ => min (f x) (g x), ⟨fp52_min_isFuzzyNumber hpair, fun _ => rfl⟩, ?_⟩
    intro u' hu'
    funext x
    exact hu'.2 x
  · intro u hu hmin
    have heq : u = fun x : ℝ => min (f x) (g x) := funext hmin
    have hL : fp52_uLeft u = f := by
      rw [heq]
      exact fp52_uLeft_min_eq hpair
    have hR : fp52_uRight u = g := by
      rw [heq]
      exact fp52_uRight_min_eq hpair
    exact ⟨hL, hR,
      (fp52_uLeftPiecewise_eq_uLeft hu).trans hL,
      (fp52_uRightPiecewise_eq_uRight hu).trans hR⟩

theorem fp52_prop32_converse_unique_lr {f g : ℝ → ℝ} (hpair : fp52_IsLRPair f g) :
    ∃! u : ℝ → ℝ, fp52_IsFuzzyNumber u ∧ fp52_uLeft u = f ∧ fp52_uRight u = g := by
  refine ⟨fun x : ℝ => min (f x) (g x),
    ⟨fp52_min_isFuzzyNumber hpair, fp52_uLeft_min_eq hpair, fp52_uRight_min_eq hpair⟩, ?_⟩
  intro u' ⟨hu', hL', hR'⟩
  funext x
  rw [← fp52_min_uLeft_uRight hu' x, hL', hR']

theorem fp52_prop32_representation :
    (∀ u : ℝ → ℝ, fp52_IsFuzzyNumber u →
      fp52_IsLRPair (fp52_uLeft u) (fp52_uRight u) ∧
      (∀ x : ℝ, min (fp52_uLeft u x) (fp52_uRight u x) = u x) ∧
      fp52_uLeftPiecewise u = fp52_uLeft u ∧
      fp52_uRightPiecewise u = fp52_uRight u) ∧
    (∀ f g : ℝ → ℝ, fp52_IsLRPair f g →
      (∃! u : ℝ → ℝ, fp52_IsFuzzyNumber u ∧ ∀ x : ℝ, u x = min (f x) (g x)) ∧
      (∀ u : ℝ → ℝ, fp52_IsFuzzyNumber u → (∀ x : ℝ, u x = min (f x) (g x)) →
        fp52_uLeft u = f ∧ fp52_uRight u = g ∧
        fp52_uLeftPiecewise u = f ∧ fp52_uRightPiecewise u = g)) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have hfwd := fp52_prop32_forward hu
    exact ⟨hfwd.1, hfwd.2, fp52_uLeftPiecewise_eq_uLeft hu, fp52_uRightPiecewise_eq_uRight hu⟩
  · intro f g hpair
    exact fp52_prop32_converse hpair

theorem fzbi_imp_refl {D : Type} [CompleteLinearOrder D] (r : Res D) (a : D) :
    r.imp a a = ⊤ :=
  (res_top r a a).mpr le_rfl

theorem fzbi_imp_top {D : Type} [CompleteLinearOrder D] (r : Res D) (a : D) :
    r.imp a ⊤ = ⊤ :=
  (res_top r a ⊤).mpr le_top

theorem fzbi_imp_trans {D : Type} [CompleteLinearOrder D] (r : Res D) (a b c : D) :
    r.mul (r.imp b c) (r.imp a b) ≤ r.imp a c := by
  refine Iff.mp r.adj ?_
  rw [r.assoc]
  exact le_trans (res_mono r le_rfl (res_eval r a b)) (res_eval r b c)

theorem fzbi_imp_inf {D : Type} [CompleteLinearOrder D] (r : Res D) (a b c d : D) :
    r.imp a c ⊓ r.imp b d ≤ r.imp (a ⊓ b) (c ⊓ d) := by
  refine Iff.mp r.adj (le_inf ?_ ?_)
  · exact le_trans (res_mono r inf_le_left inf_le_left) (res_eval r a c)
  · exact le_trans (res_mono r inf_le_right inf_le_right) (res_eval r b d)

def fzbi_IsPeak {D : Type} [CompleteLinearOrder D] (u : ℝ → D) (a : ℝ) : Prop :=
  u a = ⊤ ∧ MonotoneOn u (Set.Iic a) ∧ AntitoneOn u (Set.Ici a)

noncomputable def fzbi_uLeft {D : Type} [CompleteLinearOrder D] (u : ℝ → D) (a x : ℝ) : D :=
  if x ≤ a then u x else ⊤

noncomputable def fzbi_uRight {D : Type} [CompleteLinearOrder D] (u : ℝ → D) (a x : ℝ) : D :=
  if a ≤ x then u x else ⊤

theorem fzbi_inf_uLeft_uRight {D : Type} [CompleteLinearOrder D] (u : ℝ → D) (a x : ℝ) :
    fzbi_uLeft u a x ⊓ fzbi_uRight u a x = u x := by
  dsimp only [fzbi_uLeft, fzbi_uRight]
  by_cases hxa : x ≤ a
  · by_cases hax : a ≤ x
    · rw [ite_eq_left hxa, ite_eq_left hax]
      exact le_antisymm inf_le_left (le_inf le_rfl le_rfl)
    · rw [ite_eq_left hxa, ite_eq_right hax]
      exact le_antisymm inf_le_left (le_inf le_rfl le_top)
  · have hax : a ≤ x := (le_total x a).resolve_left hxa
    rw [ite_eq_right hxa, ite_eq_left hax]
    exact le_antisymm inf_le_right (le_inf le_top le_rfl)

theorem fzbi_uLeft_eq_of_le {D : Type} [CompleteLinearOrder D] {u : ℝ → D} {a₁ a₂ : ℝ}
    (h₁ : fzbi_IsPeak u a₁) (h₂ : fzbi_IsPeak u a₂) (h12 : a₁ ≤ a₂) (x : ℝ) :
    fzbi_uLeft u a₁ x = fzbi_uLeft u a₂ x := by
  dsimp only [fzbi_uLeft]
  by_cases hx1 : x ≤ a₁
  · rw [ite_eq_left hx1, ite_eq_left (le_trans hx1 h12)]
  · rw [ite_eq_right hx1]
    by_cases hx2 : x ≤ a₂
    · rw [ite_eq_left hx2]
      have h1x : a₁ ≤ x := (le_total x a₁).resolve_left hx1
      have htop : ⊤ ≤ u x := by
        rw [← h₁.1]
        exact h₂.2.1 (Iff.mpr Set.mem_Iic h12) (Iff.mpr Set.mem_Iic hx2) h1x
      exact (le_antisymm le_top htop).symm
    · rw [ite_eq_right hx2]

theorem fzbi_uLeft_eq {D : Type} [CompleteLinearOrder D] {u : ℝ → D} {a₁ a₂ : ℝ}
    (h₁ : fzbi_IsPeak u a₁) (h₂ : fzbi_IsPeak u a₂) (x : ℝ) :
    fzbi_uLeft u a₁ x = fzbi_uLeft u a₂ x :=
  Or.elim (le_total a₁ a₂)
    (fun h12 => fzbi_uLeft_eq_of_le h₁ h₂ h12 x)
    (fun h21 => (fzbi_uLeft_eq_of_le h₂ h₁ h21 x).symm)

theorem fzbi_uRight_eq_of_le {D : Type} [CompleteLinearOrder D] {u : ℝ → D} {a₁ a₂ : ℝ}
    (h₁ : fzbi_IsPeak u a₁) (h₂ : fzbi_IsPeak u a₂) (h12 : a₁ ≤ a₂) (x : ℝ) :
    fzbi_uRight u a₁ x = fzbi_uRight u a₂ x := by
  dsimp only [fzbi_uRight]
  by_cases h2x : a₂ ≤ x
  · rw [ite_eq_left (le_trans h12 h2x), ite_eq_left h2x]
  · rw [ite_eq_right h2x]
    by_cases h1x : a₁ ≤ x
    · rw [ite_eq_left h1x]
      have hx2 : x ≤ a₂ := (le_total a₂ x).resolve_left h2x
      have htop : ⊤ ≤ u x := by
        rw [← h₂.1]
        exact h₁.2.2 (Iff.mpr Set.mem_Ici h1x) (Iff.mpr Set.mem_Ici h12) hx2
      exact le_antisymm le_top htop
    · rw [ite_eq_right h1x]

theorem fzbi_uRight_eq {D : Type} [CompleteLinearOrder D] {u : ℝ → D} {a₁ a₂ : ℝ}
    (h₁ : fzbi_IsPeak u a₁) (h₂ : fzbi_IsPeak u a₂) (x : ℝ) :
    fzbi_uRight u a₁ x = fzbi_uRight u a₂ x :=
  Or.elim (le_total a₁ a₂)
    (fun h12 => fzbi_uRight_eq_of_le h₁ h₂ h12 x)
    (fun h21 => (fzbi_uRight_eq_of_le h₂ h₁ h21 x).symm)

noncomputable def fzbi_P {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) : D :=
  iInf fun x : ℝ =>
    r.imp (fzbi_uLeft v b x) (fzbi_uLeft u a x) ⊓
    r.imp (fzbi_uRight u a x) (fzbi_uRight v b x)

noncomputable def fzbi_S {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) : D :=
  fzbi_P r u a v b ⊓ fzbi_P r v b u a

theorem fzbi_P_le {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) (x : ℝ) :
    fzbi_P r u a v b ≤
      r.imp (fzbi_uLeft v b x) (fzbi_uLeft u a x) ⊓
      r.imp (fzbi_uRight u a x) (fzbi_uRight v b x) :=
  iInf_le (fun y : ℝ =>
    r.imp (fzbi_uLeft v b y) (fzbi_uLeft u a y) ⊓
    r.imp (fzbi_uRight u a y) (fzbi_uRight v b y)) x

theorem fzbi_P_le_left {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) (x : ℝ) :
    fzbi_P r u a v b ≤ r.imp (fzbi_uLeft v b x) (fzbi_uLeft u a x) :=
  le_trans (fzbi_P_le r u a v b x) inf_le_left

theorem fzbi_P_le_right {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) (x : ℝ) :
    fzbi_P r u a v b ≤ r.imp (fzbi_uRight u a x) (fzbi_uRight v b x) :=
  le_trans (fzbi_P_le r u a v b x) inf_le_right

theorem fzbi_P_eq_of_peak {D : Type} [CompleteLinearOrder D] (r : Res D)
    {u v : ℝ → D} {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : fzbi_IsPeak u a₁) (ha₂ : fzbi_IsPeak u a₂)
    (hb₁ : fzbi_IsPeak v b₁) (hb₂ : fzbi_IsPeak v b₂) :
    fzbi_P r u a₁ v b₁ = fzbi_P r u a₂ v b₂ := by
  unfold fzbi_P
  apply congrArg (iInf : (ℝ → D) → D)
  funext x
  rw [fzbi_uLeft_eq ha₁ ha₂ x, fzbi_uLeft_eq hb₁ hb₂ x,
    fzbi_uRight_eq ha₁ ha₂ x, fzbi_uRight_eq hb₁ hb₂ x]

theorem fzbi_P_refl {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) :
    fzbi_P r u a u a = ⊤ :=
  le_antisymm le_top <| le_iInf fun x =>
    le_inf (le_of_eq (fzbi_imp_refl r (fzbi_uLeft u a x)).symm)
      (le_of_eq (fzbi_imp_refl r (fzbi_uRight u a x)).symm)

theorem fzbi_P_trans {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) (w : ℝ → D) (c : ℝ) :
    r.mul (fzbi_P r u a v b) (fzbi_P r v b w c) ≤ fzbi_P r u a w c := by
  refine le_iInf fun x => le_inf ?_ ?_
  · exact le_trans
      (res_mono r (fzbi_P_le_left r u a v b x) (fzbi_P_le_left r v b w c x))
      (fzbi_imp_trans r (fzbi_uLeft w c x) (fzbi_uLeft v b x) (fzbi_uLeft u a x))
  · rw [r.comm]
    exact le_trans
      (res_mono r (fzbi_P_le_right r v b w c x) (fzbi_P_le_right r u a v b x))
      (fzbi_imp_trans r (fzbi_uRight u a x) (fzbi_uRight v b x) (fzbi_uRight w c x))

theorem fzbi_P_sep {D : Type} [CompleteLinearOrder D] (r : Res D)
    {u v : ℝ → D} {a b : ℝ}
    (huv : fzbi_P r u a v b = ⊤) (hvu : fzbi_P r v b u a = ⊤) :
    u = v := by
  funext x
  have hvuL : fzbi_uLeft v b x ≤ fzbi_uLeft u a x :=
    (res_top r (fzbi_uLeft v b x) (fzbi_uLeft u a x)).mp
      (le_antisymm le_top (le_trans (le_of_eq huv.symm) (fzbi_P_le_left r u a v b x)))
  have huvL : fzbi_uLeft u a x ≤ fzbi_uLeft v b x :=
    (res_top r (fzbi_uLeft u a x) (fzbi_uLeft v b x)).mp
      (le_antisymm le_top (le_trans (le_of_eq hvu.symm) (fzbi_P_le_left r v b u a x)))
  have huvR : fzbi_uRight u a x ≤ fzbi_uRight v b x :=
    (res_top r (fzbi_uRight u a x) (fzbi_uRight v b x)).mp
      (le_antisymm le_top (le_trans (le_of_eq huv.symm) (fzbi_P_le_right r u a v b x)))
  have hvuR : fzbi_uRight v b x ≤ fzbi_uRight u a x :=
    (res_top r (fzbi_uRight v b x) (fzbi_uRight u a x)).mp
      (le_antisymm le_top (le_trans (le_of_eq hvu.symm) (fzbi_P_le_right r v b u a x)))
  rw [← fzbi_inf_uLeft_uRight u a x, ← fzbi_inf_uLeft_uRight v b x,
    le_antisymm huvL hvuL, le_antisymm huvR hvuR]

theorem fzbi_S_symm {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) :
    fzbi_S r u a v b = fzbi_S r v b u a :=
  le_antisymm (le_inf inf_le_right inf_le_left) (le_inf inf_le_right inf_le_left)

theorem fzbi_S_refl {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) :
    fzbi_S r u a u a = ⊤ :=
  le_antisymm le_top
    (le_inf (le_of_eq (fzbi_P_refl r u a).symm) (le_of_eq (fzbi_P_refl r u a).symm))

theorem fzbi_S_trans {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) (w : ℝ → D) (c : ℝ) :
    r.mul (fzbi_S r u a v b) (fzbi_S r v b w c) ≤ fzbi_S r u a w c := by
  refine le_inf ?_ ?_
  · exact le_trans (res_mono r inf_le_left inf_le_left) (fzbi_P_trans r u a v b w c)
  · rw [r.comm]
    exact le_trans (res_mono r inf_le_right inf_le_right) (fzbi_P_trans r w c v b u a)

theorem fzbi_S_sep {D : Type} [CompleteLinearOrder D] (r : Res D)
    {u v : ℝ → D} {a b : ℝ}
    (h : fzbi_S r u a v b = ⊤) :
    u = v :=
  fzbi_P_sep r
    (le_antisymm le_top (le_trans (le_of_eq h.symm) inf_le_left))
    (le_antisymm le_top (le_trans (le_of_eq h.symm) inf_le_right))

theorem fzbi_S_le_pointwise {D : Type} [CompleteLinearOrder D] (r : Res D)
    (u : ℝ → D) (a : ℝ) (v : ℝ → D) (b : ℝ) :
    fzbi_S r u a v b ≤ iInf fun x : ℝ => r.imp (u x) (v x) ⊓ r.imp (v x) (u x) := by
  refine le_iInf fun x => le_inf ?_ ?_
  · rw [← fzbi_inf_uLeft_uRight u a x, ← fzbi_inf_uLeft_uRight v b x]
    exact le_trans
      (le_inf (le_trans inf_le_right (fzbi_P_le_left r v b u a x))
        (le_trans inf_le_left (fzbi_P_le_right r u a v b x)))
      (fzbi_imp_inf r (fzbi_uLeft u a x) (fzbi_uRight u a x)
        (fzbi_uLeft v b x) (fzbi_uRight v b x))
  · rw [← fzbi_inf_uLeft_uRight u a x, ← fzbi_inf_uLeft_uRight v b x]
    exact le_trans
      (le_inf (le_trans inf_le_left (fzbi_P_le_left r u a v b x))
        (le_trans inf_le_right (fzbi_P_le_right r v b u a x)))
      (fzbi_imp_inf r (fzbi_uLeft v b x) (fzbi_uRight v b x)
        (fzbi_uLeft u a x) (fzbi_uRight u a x))

theorem fzbi_pointwise_le_P {D : Type} [CompleteLinearOrder D] (r : Res D)
    {u v : ℝ → D} {a b : ℝ}
    (hu : fzbi_IsPeak u a) (hv : fzbi_IsPeak v b) :
    (iInf fun y : ℝ => r.imp (u y) (v y) ⊓ r.imp (v y) (u y)) ≤ fzbi_P r u a v b := by
  have hle : ∀ y : ℝ,
      (iInf fun z : ℝ => r.imp (u z) (v z) ⊓ r.imp (v z) (u z)) ≤
        r.imp (u y) (v y) ⊓ r.imp (v y) (u y) :=
    fun y => iInf_le (fun z : ℝ => r.imp (u z) (v z) ⊓ r.imp (v z) (u z)) y
  refine le_iInf fun x => le_inf ?_ ?_
  · dsimp only [fzbi_uLeft]
    by_cases hxa : x ≤ a
    · rw [ite_eq_left hxa]
      by_cases hxb : x ≤ b
      · rw [ite_eq_left hxb]
        exact le_trans (hle x) inf_le_right
      · rw [ite_eq_right hxb, res_unit r]
        have hbx : b ≤ x := (le_total x b).resolve_left hxb
        have hba : b ≤ a := le_trans hbx hxa
        have hub : u b ≤ u x := hu.2.1 (Iff.mpr Set.mem_Iic hba) (Iff.mpr Set.mem_Iic hxa) hbx
        have hstep :
            (iInf fun z : ℝ => r.imp (u z) (v z) ⊓ r.imp (v z) (u z)) ≤ r.imp (v b) (u b) :=
          le_trans (hle b) inf_le_right
        rw [hv.1, res_unit r] at hstep
        exact le_trans hstep hub
    · rw [ite_eq_right hxa, fzbi_imp_top r]
      exact le_top
  · dsimp only [fzbi_uRight]
    by_cases hbx : b ≤ x
    · rw [ite_eq_left hbx]
      by_cases hax : a ≤ x
      · rw [ite_eq_left hax]
        exact le_trans (hle x) inf_le_left
      · rw [ite_eq_right hax, res_unit r]
        have hxa : x ≤ a := (le_total a x).resolve_left hax
        have hba : b ≤ a := le_trans hbx hxa
        have hva : v a ≤ v x := hv.2.2 (Iff.mpr Set.mem_Ici hbx) (Iff.mpr Set.mem_Ici hba) hxa
        have hstep :
            (iInf fun z : ℝ => r.imp (u z) (v z) ⊓ r.imp (v z) (u z)) ≤ r.imp (u a) (v a) :=
          le_trans (hle a) inf_le_left
        rw [hu.1, res_unit r] at hstep
        exact le_trans hstep hva
    · rw [ite_eq_right hbx, fzbi_imp_top r]
      exact le_top

theorem fzbi_S_eq {D : Type} [CompleteLinearOrder D] (r : Res D)
    {u v : ℝ → D} {a b : ℝ}
    (hua : u a = ⊤) (hum : MonotoneOn u (Set.Iic a)) (huanti : AntitoneOn u (Set.Ici a))
    (hvb : v b = ⊤) (hvm : MonotoneOn v (Set.Iic b)) (hvanti : AntitoneOn v (Set.Ici b)) :
    fzbi_S r u a v b = iInf fun x : ℝ => r.imp (u x) (v x) ⊓ r.imp (v x) (u x) := by
  have hu : fzbi_IsPeak u a := ⟨hua, hum, huanti⟩
  have hv : fzbi_IsPeak v b := ⟨hvb, hvm, hvanti⟩
  refine le_antisymm (fzbi_S_le_pointwise r u a v b) (le_inf (fzbi_pointwise_le_P r hu hv) ?_)
  have hsym :
      (iInf fun x : ℝ => r.imp (u x) (v x) ⊓ r.imp (v x) (u x)) =
        iInf fun x : ℝ => r.imp (v x) (u x) ⊓ r.imp (u x) (v x) :=
    congrArg (iInf : (ℝ → D) → D) (funext fun x =>
      le_antisymm (le_inf inf_le_right inf_le_left) (le_inf inf_le_right inf_le_left))
  rw [hsym]
  exact fzbi_pointwise_le_P r hv hu

def claim_1 : Prop :=
    (∀ u : ℝ → ℝ, fp52_IsFuzzyNumber u →
      fp52_IsLRPair (fp52_uLeft u) (fp52_uRight u) ∧
      (∀ x : ℝ, min (fp52_uLeft u x) (fp52_uRight u x) = u x) ∧
      fp52_uLeftPiecewise u = fp52_uLeft u ∧
      fp52_uRightPiecewise u = fp52_uRight u) ∧
    (∀ f g : ℝ → ℝ, fp52_IsLRPair f g →
      (∃! u : ℝ → ℝ, fp52_IsFuzzyNumber u ∧ ∀ x : ℝ, u x = min (f x) (g x)) ∧
      (∀ u : ℝ → ℝ, fp52_IsFuzzyNumber u → (∀ x : ℝ, u x = min (f x) (g x)) →
        fp52_uLeft u = f ∧ fp52_uRight u = g ∧
        fp52_uLeftPiecewise u = f ∧ fp52_uRightPiecewise u = g))

theorem prove_claim_1 : claim_1 := fp52_prop32_representation

def bImp52 (r : Res U52) (a b : U52) := r.imp a b ⊓ r.imp b a

theorem bImp52_trans (r : Res U52) (a b c : U52) :
    r.mul (bImp52 r a b) (bImp52 r b c) ≤ bImp52 r a c := by
  apply le_inf
  · rw [r.comm]
    exact (res_mono r inf_le_left inf_le_left).trans (fzbi_imp_trans r a b c)
  · exact (res_mono r inf_le_right inf_le_right).trans (fzbi_imp_trans r c b a)

def claim_2 : Prop := ∀ r : Res U52,
  (∀ x y, x ≤ y ↔ r.imp x y = ⊤) ∧
  (∀ x y z, r.mul x y ≤ z ↔ x ≤ r.imp y z) ∧
  (∀ x y z, r.mul (r.imp x y) (r.imp y z) ≤ r.imp x z) ∧
  (∀ x y z, r.mul (bImp52 r x y) (bImp52 r y z) ≤ bImp52 r x z) ∧
  (∀ y, r.imp ⊤ y = y) ∧
  (∀ x y, r.mul x (r.imp x y) ≤ y) ∧
  (∀ (I : Type) (x : I → U52) y, r.imp (⨆ i, x i) y = ⨅ i, r.imp (x i) y) ∧
  (∀ (I : Type) (y : I → U52) x, r.imp x (⨅ i, y i) = ⨅ i, r.imp x (y i))

theorem prove_claim_2 : claim_2 := by
  intro r
  exact ⟨fun x y => (res_top r x y).symm, fun _ _ _ => r.adj,
    fun x y z => by rw [r.comm]; exact fzbi_imp_trans r x y z,
    bImp52_trans r, res_unit r, fun x y => by rw [r.comm]; exact res_eval r x y,
    fun _ x y => res_sup r x y,fun _ y x => res_inf r x y⟩

abbrev FN52 := {u : ℝ → ℝ // fp52_IsFuzzyNumber u}

def val52 (u : FN52) (x : ℝ) : U52 := ⟨u.val x, u.property.mem_Icc x⟩

theorem val52_inj : Function.Injective val52 := by
  intro u v h
  exact Subtype.ext (funext fun x => congrArg Subtype.val (congrFun h x))

noncomputable def peak52 (u : FN52) : ℝ := fp52_oneLeft u.val

theorem ispeak52 (u : FN52) : fzbi_IsPeak (val52 u) (peak52 u) := by
  have hp : u.val (peak52 u) = 1 := fp52_eval_oneLeft u.property
  exact ⟨Subtype.ext hp,
    fun _ _ _ hy h => fp52_mono_on_Iic_peak u.property hp h hy,
    fun _ hx _ _ h => fp52_anti_on_Ici_peak u.property hp hx h⟩

noncomputable def P52 (r : Res U52) (u v : FN52) :=
  fzbi_P r (val52 u) (peak52 u) (val52 v) (peak52 v)

noncomputable def S52 (r : Res U52) (u v : FN52) :=
  P52 r u v ⊓ P52 r v u

def claim_3 : Prop := ∀ r : Res U52,
  LOrd r (P52 r) ∧ LOrd r (S52 r) ∧ (∀ u v, S52 r u v = S52 r v u) ∧
  (∀ u v, S52 r u v = ⊤ → u = v)

theorem prove_claim_3 : claim_3 := by
  intro r
  have hsep : ∀ u v, S52 r u v = ⊤ → u = v := fun u v h => val52_inj
    (fzbi_S_sep r (u:=val52 u) (v:=val52 v) (a:=peak52 u) (b:=peak52 v) h)
  exact ⟨⟨fun u => fzbi_P_refl r (val52 u) (peak52 u),fun u v w =>
    fzbi_P_trans r (val52 u) (peak52 u) (val52 v) (peak52 v) (val52 w) (peak52 w),
    fun u v h g => val52_inj (fzbi_P_sep r (u:=val52 u) (v:=val52 v)
      (a:=peak52 u) (b:=peak52 v) h g)⟩,
    ⟨fun u => fzbi_S_refl r (val52 u) (peak52 u),fun u v w =>
    fzbi_S_trans r (val52 u) (peak52 u) (val52 v) (peak52 v) (val52 w) (peak52 w),
    fun u v h _ => hsep u v h⟩,
    fun u v => inf_comm (P52 r u v) (P52 r v u), hsep⟩

def claim_4 : Prop := ∀ (r : Res U52) (u v : FN52),
  S52 r u v = ⨅ x : ℝ, bImp52 r (val52 u x) (val52 v x)

theorem prove_claim_4 : claim_4 := by
  intro r u v
  exact fzbi_S_eq r (ispeak52 u).1 (ispeak52 u).2.1 (ispeak52 u).2.2
    (ispeak52 v).1 (ispeak52 v).2.1 (ispeak52 v).2.2

theorem fzlim_unitInterval_coe_top : ((⊤ : ↥unitInterval) : ℝ) = 1 := by
  apply le_antisymm
  · exact (Set.mem_Icc.mp (⊤ : ↥unitInterval).2).2
  · let oneI : ↥unitInterval := ⟨(1 : ℝ), Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩⟩
    exact Subtype.coe_le_coe.mpr (le_top : oneI ≤ ⊤)

theorem fzlim_exists_lt_top {u : ↥unitInterval} (hu : u < ⊤) :
    ∃ m : ↥unitInterval, u < m ∧ m < ⊤ := by
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := (Set.mem_Icc.mp u.2).1
  have hu1 : (u : ℝ) < 1 := by
    have h := Subtype.coe_lt_coe.mpr hu
    rw [fzlim_unitInterval_coe_top] at h
    exact h
  let m : ℝ := ((u : ℝ) + 1) / 2
  have hm0 : (0 : ℝ) ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  have hum : (u : ℝ) < m := by dsimp [m]; linarith
  have hm_lt : m < 1 := by dsimp [m]; linarith
  refine ⟨⟨m, Set.mem_Icc.mpr ⟨hm0, hm1⟩⟩, ?_, ?_⟩
  · exact Subtype.coe_lt_coe.mp hum
  · apply Subtype.coe_lt_coe.mp
    rw [fzlim_unitInterval_coe_top]
    exact hm_lt

theorem fzlim_lt_inf_iff (a b c : ↥unitInterval) :
    a < b ⊓ c ↔ a < b ∧ a < c := by
  constructor
  · intro h
    exact ⟨lt_of_lt_of_le h inf_le_left, lt_of_lt_of_le h inf_le_right⟩
  · rintro ⟨hab, hac⟩
    rcases le_total b c with hbc | hcb
    · exact lt_of_lt_of_le hab (le_inf le_rfl hbc)
    · exact lt_of_lt_of_le hac (le_inf hcb le_rfl)

theorem fzlim_mul_top_left (r : Res ↥unitInterval) (a : ↥unitInterval) :
    r.mul ⊤ a = a := by
  rw [r.comm, r.unit]

theorem fzlim_mul_iSup_left (r : Res ↥unitInterval) {J : Type}
    (f : J → ↥unitInterval) (a : ↥unitInterval) :
    r.mul (⨆ i, f i) a = ⨆ i, r.mul (f i) a := by
  apply le_antisymm
  · rw [r.adj]
    refine iSup_le fun i => ?_
    rw [← r.adj]
    exact le_iSup (fun j => r.mul (f j) a) i
  · exact iSup_le fun i => res_mono r (le_iSup f i) le_rfl

theorem fzlim_mul_iSup_right (r : Res ↥unitInterval) {J : Type}
    (a : ↥unitInterval) (f : J → ↥unitInterval) :
    r.mul a (⨆ i, f i) = ⨆ i, r.mul a (f i) := by
  calc
    r.mul a (⨆ i, f i) = r.mul (⨆ i, f i) a := r.comm a (⨆ i, f i)
    _ = ⨆ i, r.mul (f i) a := fzlim_mul_iSup_left r f a
    _ = ⨆ i, r.mul a (f i) := by
          congr 1
          funext i
          exact r.comm (f i) a

theorem fzlim_directed {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D] (a b : D) :
    ∃ c : D, a ≤ c ∧ b ≤ c := by
  obtain ⟨c, hc⟩ :=
    Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop a).and (Filter.eventually_ge_atTop b))
  exact ⟨c, hc c le_rfl⟩

noncomputable def fzlim_liminf {D : Type} [Preorder D] (f : D → ↥unitInterval) : ↥unitInterval :=
  ⨆ i : D, ⨅ j : ↥(Set.Ici i), f j.val

theorem fzlim_liminf_mono {D : Type} [Preorder D] {f g : D → ↥unitInterval}
    (hfg : ∀ j : D, f j ≤ g j) :
    fzlim_liminf f ≤ fzlim_liminf g := by
  dsimp [fzlim_liminf]
  refine iSup_le fun i => ?_
  refine le_trans ?_ (le_iSup (fun i' : D => ⨅ k : ↥(Set.Ici i'), g k.val) i)
  refine le_iInf fun j => ?_
  exact le_trans (iInf_le (fun k : ↥(Set.Ici i) => f k.val) j) (hfg j.val)

theorem fzlim_liminf_const {D : Type} [Preorder D] [Nonempty D] (c : ↥unitInterval) :
    fzlim_liminf (fun _ : D => c) = c := by
  dsimp [fzlim_liminf]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    exact iInf_le (fun _ : ↥(Set.Ici i) => c) ⟨i, Set.mem_Ici.mpr le_rfl⟩
  · obtain ⟨i0⟩ := ‹Nonempty D›
    refine le_trans ?_ (le_iSup (fun i : D => ⨅ _ : ↥(Set.Ici i), c) i0)
    exact le_iInf fun _ => le_rfl

theorem fzlim_mul_liminf_left (r : Res ↥unitInterval) {D : Type} [Preorder D]
    (c : ↥unitInterval) (f : D → ↥unitInterval) :
    r.mul c (fzlim_liminf f) ≤ fzlim_liminf (fun j => r.mul c (f j)) := by
  dsimp [fzlim_liminf]
  rw [fzlim_mul_iSup_right]
  refine iSup_le fun i => ?_
  refine le_trans ?_ (le_iSup (fun i' : D => ⨅ k : ↥(Set.Ici i'), r.mul c (f k.val)) i)
  refine le_iInf fun j => ?_
  exact res_mono r le_rfl (iInf_le (fun k : ↥(Set.Ici i) => f k.val) j)

theorem fzlim_mul_liminf_right (r : Res ↥unitInterval) {D : Type} [Preorder D]
    (f : D → ↥unitInterval) (c : ↥unitInterval) :
    r.mul (fzlim_liminf f) c ≤ fzlim_liminf (fun j => r.mul (f j) c) := by
  calc
    r.mul (fzlim_liminf f) c = r.mul c (fzlim_liminf f) := r.comm _ _
    _ ≤ fzlim_liminf (fun j => r.mul c (f j)) := fzlim_mul_liminf_left r c f
    _ ≤ fzlim_liminf (fun j => r.mul (f j) c) :=
      fzlim_liminf_mono fun j => le_of_eq (r.comm c (f j))

theorem fzlim_liminf_mul (r : Res ↥unitInterval) {D : Type}
    [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (f g : D → ↥unitInterval) :
    r.mul (fzlim_liminf f) (fzlim_liminf g) ≤ fzlim_liminf (fun j => r.mul (f j) (g j)) := by
  dsimp [fzlim_liminf]
  rw [fzlim_mul_iSup_left]
  refine iSup_le fun i1 => ?_
  rw [fzlim_mul_iSup_right]
  refine iSup_le fun i2 => ?_
  obtain ⟨m, h1m, h2m⟩ := fzlim_directed i1 i2
  refine le_trans ?_ (le_iSup (fun i : D => ⨅ k : ↥(Set.Ici i), r.mul (f k.val) (g k.val)) m)
  refine le_iInf fun j => ?_
  exact res_mono r
    (iInf_le (fun k : ↥(Set.Ici i1) => f k.val)
      ⟨j.val, Set.mem_Ici.mpr (le_trans h1m (Set.mem_Ici.mp j.2))⟩)
    (iInf_le (fun k : ↥(Set.Ici i2) => g k.val)
      ⟨j.val, Set.mem_Ici.mpr (le_trans h2m (Set.mem_Ici.mp j.2))⟩)

theorem fzlim_liminf_eq_top_iff {D : Type} [Preorder D] (f : D → ↥unitInterval) :
    fzlim_liminf f = ⊤ ↔ ∀ r0 : ↥unitInterval, r0 < ⊤ → ∃ i : D, ∀ j : D, i ≤ j → r0 < f j := by
  constructor
  · intro hf r0 hr0
    by_contra hnot
    have hle : fzlim_liminf f ≤ r0 := by
      dsimp [fzlim_liminf]
      refine iSup_le fun i => ?_
      by_contra hlt
      have hgt : r0 < ⨅ k : ↥(Set.Ici i), f k.val := not_le.mp hlt
      apply hnot
      refine ⟨i, fun j hij => ?_⟩
      exact lt_of_lt_of_le hgt
        (iInf_le (fun k : ↥(Set.Ici i) => f k.val) ⟨j, Set.mem_Ici.mpr hij⟩)
    rw [hf] at hle
    exact lt_irrefl r0 (lt_of_lt_of_le hr0 hle)
  · intro hconv
    by_contra hne
    have hlt : fzlim_liminf f < ⊤ := lt_of_le_of_ne le_top hne
    obtain ⟨m, hm1, hm2⟩ := fzlim_exists_lt_top hlt
    obtain ⟨i, hi⟩ := hconv m hm2
    have hm_le : m ≤ fzlim_liminf f := by
      dsimp [fzlim_liminf]
      refine le_trans ?_ (le_iSup (fun i' : D => ⨅ k : ↥(Set.Ici i'), f k.val) i)
      exact le_iInf fun j => le_of_lt (hi j.val (Set.mem_Ici.mp j.2))
    exact lt_irrefl m (lt_of_le_of_lt hm_le hm1)

def CauchyNet {S D : Type} [Preorder D] (h : S → S → ↥unitInterval) (x : D → S) : Prop :=
  (⨆ i : D, ⨅ j : ↥(Set.Ici i), ⨅ k : ↥(Set.Ici i), h (x j.val) (x k.val)) = ⊤

def ForwardCauchyNet {S D : Type} [Preorder D] (h : S → S → ↥unitInterval) (x : D → S) : Prop :=
  (⨆ i : D, ⨅ j : ↥(Set.Ici i), ⨅ k : ↥(Set.Ici j.val), h (x j.val) (x k.val)) = ⊤

def BiLimit {S D : Type} [Preorder D] (h : S → S → ↥unitInterval) (x : D → S) (a : S) : Prop :=
  ∀ s : S,
    fzlim_liminf (fun j => h s (x j)) = h s a ∧
    fzlim_liminf (fun j => h (x j) s) = h a s

def YonedaLimit {S D : Type} [Preorder D] (h : S → S → ↥unitInterval) (x : D → S) (b : S) : Prop :=
  ∀ y : S, h b y = fzlim_liminf (fun j => h (x j) y)

def SymBallConv {S D : Type} [Preorder D] (h : S → S → ↥unitInterval) (x : D → S) (a : S) : Prop :=
  ∀ r0 : ↥unitInterval, r0 < ⊤ → ∃ i : D, ∀ j : D, i ≤ j → r0 < h a (x j) ⊓ h (x j) a

theorem fzlim_cauchy_to_forwardCauchy {S D : Type} [Preorder D]
    {h : S → S → ↥unitInterval} {x : D → S} (hc : CauchyNet h x) :
    ForwardCauchyNet h x := by
  dsimp [ForwardCauchyNet]
  dsimp [CauchyNet] at hc
  apply le_antisymm le_top
  rw [← hc]
  refine iSup_le fun i => ?_
  refine le_trans ?_
    (le_iSup
      (fun i' : D => ⨅ j' : ↥(Set.Ici i'), ⨅ k' : ↥(Set.Ici j'.val), h (x j'.val) (x k'.val)) i)
  refine le_iInf fun j => ?_
  refine le_iInf fun k => ?_
  have hik : i ≤ k.val := le_trans (Set.mem_Ici.mp j.2) (Set.mem_Ici.mp k.2)
  exact le_trans
    (iInf_le (fun j' : ↥(Set.Ici i) => ⨅ k' : ↥(Set.Ici i), h (x j'.val) (x k'.val)) j)
    (iInf_le (fun k' : ↥(Set.Ici i) => h (x j.val) (x k'.val)) ⟨k.val, Set.mem_Ici.mpr hik⟩)

theorem fzlim_iso_hom_eq (r : Res ↥unitInterval) {S : Type}
    (h : S → S → ↥unitInterval)
    (htrans : ∀ x y z : S, r.mul (h x y) (h y z) ≤ h x z)
    {a b : S} (hab : h a b = ⊤) (hba : h b a = ⊤) :
    ∀ s : S, h s a = h s b ∧ h a s = h b s := by
  intro s
  constructor
  · apply le_antisymm
    · calc
        h s a = r.mul (h s a) ⊤ := (r.unit (h s a)).symm
        _ = r.mul (h s a) (h a b) := by rw [hab]
        _ ≤ h s b := htrans s a b
    · calc
        h s b = r.mul (h s b) ⊤ := (r.unit (h s b)).symm
        _ = r.mul (h s b) (h b a) := by rw [hba]
        _ ≤ h s a := htrans s b a
  · apply le_antisymm
    · calc
        h a s = r.mul ⊤ (h a s) := (fzlim_mul_top_left r (h a s)).symm
        _ = r.mul (h b a) (h a s) := by rw [hba]
        _ ≤ h b s := htrans b a s
    · calc
        h b s = r.mul ⊤ (h b s) := (fzlim_mul_top_left r (h b s)).symm
        _ = r.mul (h a b) (h b s) := by rw [hab]
        _ ≤ h a s := htrans a b s

theorem bilimit_unique_iso {S D : Type} [Preorder D]
    (h : S → S → ↥unitInterval)
    (hrefl : ∀ s : S, h s s = ⊤)
    (x : D → S) {a b : S} (ha : BiLimit h x a) (hb : BiLimit h x b) :
    h a b = ⊤ ∧ h b a = ⊤ := by
  constructor
  · exact (hb a).1.symm.trans ((ha a).1.trans (hrefl a))
  · exact (ha b).1.symm.trans ((hb b).1.trans (hrefl b))

theorem fzlim_bilimit_of_iso (r : Res ↥unitInterval) {S D : Type} [Preorder D]
    (h : S → S → ↥unitInterval)
    (htrans : ∀ x y z : S, r.mul (h x y) (h y z) ≤ h x z)
    (x : D → S) {a b : S} (ha : BiLimit h x a) (hab : h a b = ⊤) (hba : h b a = ⊤) :
    BiLimit h x b := by
  intro s
  have hiso := fzlim_iso_hom_eq r h htrans hab hba s
  exact ⟨(ha s).1.trans hiso.1, (ha s).2.trans hiso.2⟩

theorem fzlim_bilimit_iff_liminf_top (r : Res ↥unitInterval) {S D : Type}
    [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (h : S → S → ↥unitInterval)
    (hrefl : ∀ s : S, h s s = ⊤)
    (htrans : ∀ x y z : S, r.mul (h x y) (h y z) ≤ h x z)
    (x : D → S) (a : S) :
    BiLimit h x a ↔
      (fzlim_liminf (fun j => h a (x j)) = ⊤ ∧ fzlim_liminf (fun j => h (x j) a) = ⊤) := by
  constructor
  · intro ha
    exact ⟨(ha a).1.trans (hrefl a), (ha a).2.trans (hrefl a)⟩
  · rintro ⟨hax, hxa⟩ s
    constructor
    · apply le_antisymm
      · calc
          fzlim_liminf (fun j => h s (x j))
              = r.mul (fzlim_liminf (fun j => h s (x j))) ⊤ := (r.unit _).symm
          _ = r.mul (fzlim_liminf (fun j => h s (x j))) (fzlim_liminf (fun j => h (x j) a)) := by
                rw [hxa]
          _ ≤ fzlim_liminf (fun j => r.mul (h s (x j)) (h (x j) a)) :=
                fzlim_liminf_mul r (fun j => h s (x j)) (fun j => h (x j) a)
          _ ≤ fzlim_liminf (fun _ : D => h s a) :=
                fzlim_liminf_mono fun j => htrans s (x j) a
          _ = h s a := fzlim_liminf_const (h s a)
      · calc
          h s a = r.mul (h s a) ⊤ := (r.unit (h s a)).symm
          _ = r.mul (h s a) (fzlim_liminf (fun j => h a (x j))) := by rw [hax]
          _ ≤ fzlim_liminf (fun j => r.mul (h s a) (h a (x j))) :=
                fzlim_mul_liminf_left r (h s a) (fun j => h a (x j))
          _ ≤ fzlim_liminf (fun j => h s (x j)) :=
                fzlim_liminf_mono fun j => htrans s a (x j)
    · apply le_antisymm
      · calc
          fzlim_liminf (fun j => h (x j) s)
              = r.mul ⊤ (fzlim_liminf (fun j => h (x j) s)) := (fzlim_mul_top_left r _).symm
          _ = r.mul (fzlim_liminf (fun j => h a (x j))) (fzlim_liminf (fun j => h (x j) s)) := by
                rw [hax]
          _ ≤ fzlim_liminf (fun j => r.mul (h a (x j)) (h (x j) s)) :=
                fzlim_liminf_mul r (fun j => h a (x j)) (fun j => h (x j) s)
          _ ≤ fzlim_liminf (fun _ : D => h a s) :=
                fzlim_liminf_mono fun j => htrans a (x j) s
          _ = h a s := fzlim_liminf_const (h a s)
      · calc
          h a s = r.mul ⊤ (h a s) := (fzlim_mul_top_left r (h a s)).symm
          _ = r.mul (fzlim_liminf (fun j => h (x j) a)) (h a s) := by rw [hxa]
          _ ≤ fzlim_liminf (fun j => r.mul (h (x j) a) (h a s)) :=
                fzlim_mul_liminf_right r (fun j => h (x j) a) (h a s)
          _ ≤ fzlim_liminf (fun j => h (x j) s) :=
                fzlim_liminf_mono fun j => htrans (x j) a s

theorem fzlim_liminf_top_iff_symBallConv {S D : Type}
    [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (h : S → S → ↥unitInterval) (x : D → S) (a : S) :
    (fzlim_liminf (fun j => h a (x j)) = ⊤ ∧ fzlim_liminf (fun j => h (x j) a) = ⊤) ↔
      SymBallConv h x a := by
  constructor
  · rintro ⟨hax, hxa⟩ r0 hr0
    obtain ⟨i1, hi1⟩ := (fzlim_liminf_eq_top_iff (fun j => h a (x j))).mp hax r0 hr0
    obtain ⟨i2, hi2⟩ := (fzlim_liminf_eq_top_iff (fun j => h (x j) a)).mp hxa r0 hr0
    obtain ⟨i, h1i, h2i⟩ := fzlim_directed i1 i2
    refine ⟨i, fun j hij => (fzlim_lt_inf_iff r0 (h a (x j)) (h (x j) a)).mpr ?_⟩
    exact ⟨hi1 j (le_trans h1i hij), hi2 j (le_trans h2i hij)⟩
  · intro hconv
    constructor
    · refine (fzlim_liminf_eq_top_iff (fun j => h a (x j))).mpr fun r0 hr0 => ?_
      obtain ⟨i, hi⟩ := hconv r0 hr0
      exact ⟨i, fun j hij => ((fzlim_lt_inf_iff r0 (h a (x j)) (h (x j) a)).mp (hi j hij)).1⟩
    · refine (fzlim_liminf_eq_top_iff (fun j => h (x j) a)).mpr fun r0 hr0 => ?_
      obtain ⟨i, hi⟩ := hconv r0 hr0
      exact ⟨i, fun j hij => ((fzlim_lt_inf_iff r0 (h a (x j)) (h (x j) a)).mp (hi j hij)).2⟩

theorem fzlim_cauchy_of_liminf_top (r : Res ↥unitInterval) {S D : Type}
    [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (h : S → S → ↥unitInterval)
    (htrans : ∀ x y z : S, r.mul (h x y) (h y z) ≤ h x z)
    (x : D → S) (a : S)
    (hax : fzlim_liminf (fun j => h a (x j)) = ⊤)
    (hxa : fzlim_liminf (fun j => h (x j) a) = ⊤) :
    CauchyNet h x := by
  dsimp [CauchyNet]
  apply le_antisymm le_top
  calc
    (⊤ : ↥unitInterval) = r.mul ⊤ ⊤ := (r.unit ⊤).symm
    _ = r.mul (fzlim_liminf (fun j => h (x j) a)) (fzlim_liminf (fun k => h a (x k))) := by
          rw [hxa, hax]
    _ ≤ ⨆ i : D, ⨅ j : ↥(Set.Ici i), ⨅ k : ↥(Set.Ici i), h (x j.val) (x k.val) := by
          dsimp [fzlim_liminf]
          rw [fzlim_mul_iSup_left]
          refine iSup_le fun i1 => ?_
          rw [fzlim_mul_iSup_right]
          refine iSup_le fun i2 => ?_
          obtain ⟨m, h1m, h2m⟩ := fzlim_directed i1 i2
          refine le_trans ?_
            (le_iSup
              (fun i : D => ⨅ j' : ↥(Set.Ici i), ⨅ k' : ↥(Set.Ici i), h (x j'.val) (x k'.val)) m)
          refine le_iInf fun j => ?_
          refine le_iInf fun k => ?_
          exact le_trans
            (res_mono r
              (iInf_le (fun j' : ↥(Set.Ici i1) => h (x j'.val) a)
                ⟨j.val, Set.mem_Ici.mpr (le_trans h1m (Set.mem_Ici.mp j.2))⟩)
              (iInf_le (fun k' : ↥(Set.Ici i2) => h a (x k'.val))
                ⟨k.val, Set.mem_Ici.mpr (le_trans h2m (Set.mem_Ici.mp k.2))⟩))
            (htrans (x j.val) a (x k.val))

theorem bilimit_equiv_of_cauchy (r : Res ↥unitInterval) {S D : Type}
    [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (h : S → S → ↥unitInterval)
    (hrefl : ∀ s : S, h s s = ⊤)
    (htrans : ∀ x y z : S, r.mul (h x y) (h y z) ≤ h x z)
    (x : D → S) (_hcauchy : CauchyNet h x) (a : S) :
    (BiLimit h x a ↔
      (fzlim_liminf (fun j => h a (x j)) = ⊤ ∧ fzlim_liminf (fun j => h (x j) a) = ⊤)) ∧
    ((fzlim_liminf (fun j => h a (x j)) = ⊤ ∧ fzlim_liminf (fun j => h (x j) a) = ⊤) ↔
      SymBallConv h x a) ∧
    (BiLimit h x a ↔ SymBallConv h x a) := by
  have h12 := fzlim_bilimit_iff_liminf_top r h hrefl htrans x a
  have h23 := fzlim_liminf_top_iff_symBallConv h x a
  exact ⟨h12, h23, h12.trans h23⟩

theorem yonedaLimit_iff_bilimit_of_cauchy (r : Res ↥unitInterval) {S D : Type}
    [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (h : S → S → ↥unitInterval)
    (hrefl : ∀ s : S, h s s = ⊤)
    (htrans : ∀ x y z : S, r.mul (h x y) (h y z) ≤ h x z)
    (x : D → S) (hcauchy : CauchyNet h x) (b : S) :
    YonedaLimit h x b ↔ BiLimit h x b := by
  constructor
  · intro hyon
    refine (fzlim_bilimit_iff_liminf_top r h hrefl htrans x b).mpr ?_
    constructor
    · dsimp [CauchyNet] at hcauchy
      apply le_antisymm le_top
      rw [← hcauchy]
      dsimp [fzlim_liminf]
      refine iSup_le fun i => ?_
      refine le_trans ?_ (le_iSup (fun i' : D => ⨅ j' : ↥(Set.Ici i'), h b (x j'.val)) i)
      refine le_iInf fun j => ?_
      rw [hyon (x j.val)]
      dsimp [fzlim_liminf]
      refine le_trans ?_ (le_iSup (fun i' : D => ⨅ k : ↥(Set.Ici i'), h (x k.val) (x j.val)) i)
      refine le_iInf fun k => ?_
      exact le_trans
        (iInf_le (fun k' : ↥(Set.Ici i) => ⨅ j' : ↥(Set.Ici i), h (x k'.val) (x j'.val)) k)
        (iInf_le (fun j' : ↥(Set.Ici i) => h (x k.val) (x j'.val)) j)
    · exact (hyon b).symm.trans (hrefl b)
  · intro hb y
    exact (hb y).2.symm

open Filter Topology

def Enr52 (r : Res U52) {A : Type} (h : A → A → U52) :=
  (∀ x, h x x = ⊤) ∧ ∀ x y z, r.mul (h x y) (h y z) ≤ h x z

def sep52 {A : Type} (h : A → A → U52) :=
  ∀ x y, h x y = ⊤ → h y x = ⊤ → x = y

def sym52 {A : Type} (h : A → A → U52) (x y : A) := h x y ⊓ h y x

theorem restrict52 {A : Type} {r : Res U52} {h : A → A → U52}
    (H : LOrd r h) : Enr52 r h := ⟨H.1,H.2.1⟩

theorem revEnr52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h) :
    Enr52 r (Function.swap h) := by
  refine ⟨H.1,fun x y z => ?_⟩
  rw [r.comm]
  exact H.2 z y x

theorem symEnr52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h) :
    Enr52 r (sym52 h) := by
  refine ⟨fun x => by simp [sym52,H.1],fun x y z => le_inf ?_ ?_⟩
  · exact (res_mono r inf_le_left inf_le_left).trans (H.2 x y z)
  · rw [r.comm]
    exact (res_mono r inf_le_right inf_le_right).trans (H.2 z y x)

def B52 {A : Type} (h : A → A → U52) (x : A) (t : U52) : Set A := {y | t < h x y}

abbrev ballTop52 {A : Type} (h : A → A → U52) : TopologicalSpace A where
  IsOpen U := ∀ x ∈ U, ∃ t : U52, t < ⊤ ∧ B52 h x t ⊆ U
  isOpen_univ _ _ := ⟨⊥,bot_lt_top,Set.subset_univ _⟩
  isOpen_inter U V hU hV := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨a,ha,hu⟩ := hU x hx
    obtain ⟨b,hb,hv⟩ := hV x hx'
    refine ⟨max a b,max_lt ha hb,fun y hy => ?_⟩
    have hxy := max_lt_iff.mp (show max a b < h x y from hy)
    exact ⟨hu hxy.1,hv hxy.2⟩
  isOpen_sUnion S hS := by
    intro x hx
    obtain ⟨U,hU,hu⟩ := Set.mem_sUnion.mp hx
    obtain ⟨a,ha,hb⟩ := hS U hU x hu
    exact ⟨a,ha,hb.trans (Set.subset_sUnion_of_mem hU)⟩

theorem ballOpen52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h)
    (x : A) (t : U52) : IsOpen[ballTop52 h] (B52 h x t) := by
  intro y hy
  change t < h x y at hy
  refine ⟨r.imp (h x y) t, lt_top_iff_ne_top.mpr (fun e => ?_),fun z hz => ?_⟩
  · exact hy.not_ge ((res_top _ _ _).mp e)
  · change t < h x z
    apply lt_of_lt_of_le _ (H.2 x y z)
    rw [r.comm]
    exact lt_of_not_ge (fun he => (show r.imp (h x y) t < h y z from hz).not_ge (r.adj.mp he))

def Balls52 {A : Type} (h : A → A → U52) : Set (Set A) :=
  {U | ∃ (x : A) (t : U52), t < ⊤ ∧ U = B52 h x t}

theorem ballBasis52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h) :
    @TopologicalSpace.IsTopologicalBasis A (ballTop52 h) (Balls52 h) := by
  let : TopologicalSpace A := ballTop52 h
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨x,t,_,rfl⟩
    exact ballOpen52 H x t
  · intro x U hx hU
    obtain ⟨t,ht,hb⟩ := hU x hx
    exact ⟨B52 h x t,⟨x,t,ht,rfl⟩,show t < h x x by rw [H.1]; exact ht,hb⟩

theorem compareTop52 {A : Type} (h g : A → A → U52) (hle : ∀ x y, h x y ≤ g x y) :
    ballTop52 h ≤ ballTop52 g := by
  intro U hu x hx
  obtain ⟨t,ht,hb⟩ := hu x hx
  exact ⟨t,ht,fun y hy => hb (lt_of_lt_of_le (show t < h x y from hy) (hle x y))⟩

theorem symTop52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h) :
    ballTop52 (sym52 h) = ballTop52 h ⊓ ballTop52 (Function.swap h) := by
  apply le_antisymm
  · exact le_inf (compareTop52 _ _ (fun _ _ => inf_le_left))
      (compareTop52 _ _ (fun _ _ => inf_le_right))
  · intro U hu
    let : TopologicalSpace A := ballTop52 h ⊓ ballTop52 (Function.swap h)
    change IsOpen U
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨t,ht,hb⟩ := hu x hx
    have he : B52 (sym52 h) x t = B52 h x t ∩ B52 (Function.swap h) x t := by
      ext y
      exact fzlim_lt_inf_iff t (h x y) (h y x)
    refine ⟨B52 (sym52 h) x t,hb, ?_, ?_⟩
    · rw [he]
      exact ((ballOpen52 H x t).mono inf_le_left).inter
        ((ballOpen52 (revEnr52 H) x t).mono inf_le_right)
    · change t < sym52 h x x
      rw [(symEnr52 H).1]
      exact ht

def conv52 {A D : Type} [Preorder D] (h : A → A → U52) (x : D → A) (a : A) :=
  Tendsto x atTop (@nhds A (ballTop52 h) a)

theorem topLim52 {A D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {r : Res U52} {h : A → A → U52} (H : Enr52 r h) (x : D → A) (a : A) :
    conv52 h x a ↔ fzlim_liminf (fun i => h a (x i)) = ⊤ := by
  let : TopologicalSpace A := ballTop52 h
  change Tendsto x atTop (𝓝 a) ↔ _
  rw [tendsto_nhds, fzlim_liminf_eq_top_iff]
  constructor
  · intro z t ht
    exact mem_atTop_sets.mp (z (B52 h a t) (ballOpen52 H _ _) (show t < h a a by rw [H.1]; exact ht))
  · intro z U hu ha
    obtain ⟨t,ht,hb⟩ := hu a ha
    obtain ⟨i,hi⟩ := z t ht
    exact mem_atTop_sets.mpr ⟨i,fun j hj => hb (hi j hj)⟩

def claim_5 : Prop := ∀ (A : Type) (r : Res U52) (h : A → A → U52), Enr52 r h →
  @TopologicalSpace.IsTopologicalBasis A (ballTop52 h) (Balls52 h) ∧
  Enr52 r (sym52 h) ∧
  ballTop52 (sym52 h) = ballTop52 h ⊓ ballTop52 (Function.swap h)

theorem prove_claim_5 : claim_5 := fun _ _ _ H => ⟨ballBasis52 H,symEnr52 H,symTop52 H⟩

def claim_6 : Prop := ∀ (A D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (r : Res U52) (h : A → A → U52), Enr52 r h → ∀ (x : D → A) (a : A),
    conv52 h x a ↔ (⨆ i, ⨅ j : Set.Ici i, h a (x j.val)) = ⊤

theorem prove_claim_6 : claim_6 := by
  intro A D _ _ _ r h H x a
  exact topLim52 H x a

theorem bi_sym52 {A D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {r : Res U52} {h : A → A → U52} (H : Enr52 r h) (x : D → A) (a : A) :
    BiLimit h x a ↔ conv52 (sym52 h) x a := by
  rw [topLim52 (symEnr52 H),fzlim_liminf_eq_top_iff]
  exact (fzlim_bilimit_iff_liminf_top r h H.1 H.2 x a).trans
    (fzlim_liminf_top_iff_symBallConv h x a)

theorem bi_cau52 {A D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {r : Res U52} {h : A → A → U52} (H : Enr52 r h) (x : D → A) {a : A}
    (ha : BiLimit h x a) : CauchyNet h x := by
  obtain ⟨l,m⟩ := (fzlim_bilimit_iff_liminf_top r h H.1 H.2 x a).mp ha
  exact fzlim_cauchy_of_liminf_top r h H.2 x a l m

def claim_7 : Prop := ∀ (A D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (r : Res U52) (h : A → A → U52), Enr52 r h → ∀ (x : D → A) (a : A),
    (BiLimit h x a → ∀ b, BiLimit h x b → h a b = ⊤ ∧ h b a = ⊤) ∧
    (CauchyNet h x →
      (BiLimit h x a ↔
        fzlim_liminf (fun j => h a (x j)) = ⊤ ∧ fzlim_liminf (fun j => h (x j) a) = ⊤) ∧
      (BiLimit h x a ↔ conv52 (sym52 h) x a))

theorem prove_claim_7 : claim_7 := by
  intro A D _ _ _ r h H x a
  exact ⟨fun ha b hb => bilimit_unique_iso h H.1 x ha hb,
    fun _ => ⟨fzlim_bilimit_iff_liminf_top r h H.1 H.2 x a,bi_sym52 H x a⟩⟩

def claim_8 : Prop := ∀ (A D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (r : Res U52) (h : A → A → U52), Enr52 r h → ∀ (x : D → A),
    CauchyNet h x → ∀ a, YonedaLimit h x a ↔ BiLimit h x a

theorem prove_claim_8 : claim_8 := by
  intro A D _ _ _ r h H x hx a
  exact yonedaLimit_iff_bilimit_of_cauchy r h H.1 H.2 x hx a

def Complete52 {A : Type} (h : A → A → U52) :=
  ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (x : D → A),
    CauchyNet h x → ∃ a, BiLimit h x a

def Smyth52 {A : Type} (h : A → A → U52) :=
  ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (x : D → A),
    ForwardCauchyNet h x → ∃ a, BiLimit h x a

def Yoneda52 {A : Type} (h : A → A → U52) :=
  ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (x : D → A),
    ForwardCauchyNet h x → ∃ a, YonedaLimit h x a

def Seq52 {A : Type} (h : A → A → U52) :=
  ∀ (x : ℕ → A), CauchyNet h x → ∃ a, BiLimit h x a

def SeqU52 {A : Type} (h : A → A → U52) :=
  ∀ (x : ℕ → A), CauchyNet h x → ∃! a, conv52 (sym52 h) x a

theorem uni52_not_sep : ¬ sep52 (fun _ _ : Bool => (⊤ : U52)) := by
  intro h
  exact Bool.false_ne_true (h false true rfl rfl)

theorem uni52_enr (r : Res U52) : Enr52 r (fun _ _ : Bool => ⊤) :=
  ⟨fun _ => rfl, fun _ _ _ => le_top⟩

theorem uni52_bi {D : Type} [Preorder D] [Nonempty D] (x : D → Bool) (a : Bool) :
    BiLimit (fun _ _ => ⊤) x a :=
  fun _ => ⟨fzlim_liminf_const _,fzlim_liminf_const _⟩

theorem uni52_sm : Smyth52 (fun _ _ : Bool => ⊤) := by
  intro D _ _ _ x _
  exact ⟨true,uni52_bi x true⟩

def claim_9 : Prop := ∀ (A : Type) (r : Res U52) (h : A → A → U52), Enr52 r h → Smyth52 h →
  sep52 h ∧ ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (x : D → A),
      ForwardCauchyNet h x → CauchyNet h x

def claim_10 : Prop := ∀ (A : Type) (r : Res U52) (h : A → A → U52), Enr52 r h →
    (Complete52 h ↔ SeqU52 h)

def AllFwd52 {A : Type} (h : A → A → U52) :=
  ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (x : D → A),
      ForwardCauchyNet h x → CauchyNet h x

theorem sm_implies52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h)
    (sm : Smyth52 h) : AllFwd52 h := by
  intro D _ _ _ x hx
  obtain ⟨a,ha⟩ := sm D x hx
  exact bi_cau52 H x ha

theorem sm_complete52 {A : Type} {h : A → A → U52} (sm : Smyth52 h) : Complete52 h := by
  intro D _ _ _ x hx
  exact sm D x (fzlim_cauchy_to_forwardCauchy hx)

theorem no_uni52_seq (r : Res U52) : ¬ SeqU52 (fun _ _ : Bool => ⊤) := by
  let x : ℕ → Bool := fun _ => true
  intro q
  obtain ⟨a,_,ha⟩ := q x (bi_cau52 (uni52_enr r) x (uni52_bi x true))
  have z (b : Bool) := ha b ((bi_sym52 (uni52_enr r) x b).mp (uni52_bi x b))
  exact Bool.false_ne_true ((z false).trans (z true).symm)

theorem exr_zero_val : ((0 : unitInterval) : ℝ) = 0 := rfl

theorem exr_one_val : ((1 : unitInterval) : ℝ) = 1 := rfl

theorem exr_unit_bot_eq_zero : (⊥ : unitInterval) = 0 :=
  le_antisymm bot_le (by
    change ((0 : unitInterval) : ℝ) ≤ (⊥ : unitInterval).val
    rw [exr_zero_val]
    exact (⊥ : unitInterval).2.1)

theorem exr_unit_top_eq_one : (⊤ : unitInterval) = 1 :=
  le_antisymm (by
    change (⊤ : unitInterval).val ≤ ((1 : unitInterval) : ℝ)
    rw [exr_one_val]
    exact (⊤ : unitInterval).2.2) le_top

noncomputable def gdRes : Res unitInterval where
  mul p q := p ⊓ q
  imp p q := if p ≤ q then 1 else q
  comm := inf_comm
  assoc := inf_assoc
  unit := inf_top_eq
  adj := by
    intro a b c
    split_ifs with hbc
    · refine ⟨fun _ => ?_, fun _ => le_trans inf_le_right hbc⟩
      rw [← exr_unit_top_eq_one]
      exact le_top
    · constructor
      · intro h
        rcases le_total a b with hab | hba
        · rwa [inf_eq_left.mpr hab] at h
        · rw [inf_eq_right.mpr hba] at h
          exact absurd h hbc
      · intro h
        exact le_trans inf_le_left h

noncomputable def exr_prMul (p q : unitInterval) : unitInterval :=
  ⟨p.val * q.val, mul_nonneg p.2.1 q.2.1,
    calc p.val * q.val ≤ 1 * 1 := mul_le_mul p.2.2 q.2.2 q.2.1 zero_le_one
      _ = 1 := one_mul 1⟩

noncomputable def exr_prImp (p q : unitInterval) : unitInterval :=
  if h : p ≤ q then 1
  else
    have hqp : q.val < p.val := lt_of_not_ge h
    have hp0 : 0 < p.val := lt_of_le_of_lt q.2.1 hqp
    have hle1 : q.val / p.val ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hp0
      rw [div_mul_cancel₀ q.val (ne_of_gt hp0), one_mul]
      exact le_of_lt hqp
    ⟨q.val / p.val, div_nonneg q.2.1 (le_of_lt hp0), hle1⟩

theorem exr_prImp_val (p q : unitInterval) :
    (exr_prImp p q).val = if p ≤ q then 1 else q.val / p.val := by
  by_cases h : p ≤ q
  · unfold exr_prImp
    rw [dite_eq_left h, ite_eq_left h, exr_one_val]
  · unfold exr_prImp
    rw [dite_eq_right h, ite_eq_right h]

noncomputable def prRes : Res unitInterval where
  mul := exr_prMul
  imp := exr_prImp
  comm a b := Subtype.ext (mul_comm a.val b.val)
  assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  unit a := by
    apply Subtype.ext
    change a.val * (⊤ : unitInterval).val = a.val
    rw [exr_unit_top_eq_one, exr_one_val, mul_one]
  adj := by
    intro a b c
    change a.val * b.val ≤ c.val ↔ a.val ≤ (exr_prImp b c).val
    rw [exr_prImp_val]
    by_cases hbc : b ≤ c
    · rw [ite_eq_left hbc]
      refine ⟨fun _ => a.2.2, fun _ => ?_⟩
      calc a.val * b.val ≤ 1 * b.val := mul_le_mul_of_nonneg_right a.2.2 b.2.1
        _ = b.val := one_mul b.val
        _ ≤ c.val := hbc
    · rw [ite_eq_right hbc]
      have hcb : c.val < b.val := lt_of_not_ge hbc
      have hb0 : 0 < b.val := lt_of_le_of_lt c.2.1 hcb
      constructor
      · intro h
        exact le_of_mul_le_mul_right (by rwa [div_mul_cancel₀ c.val (ne_of_gt hb0)]) hb0
      · intro h
        have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hb0)
        rwa [div_mul_cancel₀ c.val (ne_of_gt hb0)] at hmul

noncomputable def lukMul52 (a b : U52) : U52 :=
  ⟨max 0 (a.val + b.val - 1),le_max_left _ _,max_le zero_le_one (by linarith [a.property.2,b.property.2])⟩

noncomputable def lukImp52 (a b : U52) : U52 :=
  ⟨min 1 (1 - a.val + b.val), le_min zero_le_one (by linarith [a.property.2,b.property.1]),min_le_left _ _⟩

noncomputable def lukRes52 : Res U52 where
  mul := lukMul52
  imp := lukImp52
  comm a b := by apply Subtype.ext; simp [lukMul52,add_comm]
  assoc a b c := by
    apply Subtype.ext
    simp only [lukMul52,max_def]
    split_ifs <;> linarith [a.property.2,c.property.2]
  unit a := by
    apply Subtype.ext
    simp only [lukMul52,exr_unit_top_eq_one,exr_one_val,add_sub_cancel_right,max_eq_right a.property.1]
  adj := by
    intro a b c
    change max 0 (a.val + b.val - 1) ≤ c.val ↔ a.val ≤ min 1 (1 - b.val + c.val)
    rw [max_le_iff,le_min_iff,and_iff_right c.property.1,and_iff_right a.property.2]
    constructor <;> intro h <;> linarith

theorem refute_claim_9 : ¬claim_9 :=
  fun t => uni52_not_sep (t Bool gdRes _ (uni52_enr gdRes) uni52_sm).1

theorem refute_claim_10 : ¬claim_10 :=
  fun t => no_uni52_seq gdRes ((t Bool gdRes _ (uni52_enr gdRes)).mp (sm_complete52 uni52_sm))

def claim_11 : Prop :=
  (∀ (A : Type) (r : Res U52) (h : A → A → U52), Enr52 r h → Smyth52 h →
    Complete52 h ∧ AllFwd52 h) ∧
  (∀ (A : Type) (r : Res U52) (h : A → A → U52), Enr52 r h → AllFwd52 h →
    Complete52 h → Smyth52 h)

theorem prove_claim_11 : claim_11 := by
  refine ⟨fun _ _ _ H hs => ⟨sm_complete52 hs,sm_implies52 H hs⟩, ?_⟩
  intro A r h H hh hc D _ _ _ x hx
  exact hc D x (hh D x hx)

theorem cauTest52 {A D : Type} [Preorder D] (h : A → A → U52) (x : D → A) :
    CauchyNet h x ↔ ∀ a : U52, a < ⊤ → ∃ i, ∀ j, i ≤ j → ∀ k, i ≤ k → a < h (x j) (x k) := by
  unfold CauchyNet
  constructor
  · intro e a ha
    rw [← e,lt_iSup_iff] at ha
    obtain ⟨i,hi⟩ := ha
    refine ⟨i, fun j hj k hk => hi.trans_le ?_⟩
    exact iInf₂_le_of_le (⟨j,hj⟩ : Set.Ici i) (⟨k,hk⟩ : Set.Ici i) le_rfl
  · intro H
    apply eq_top_iff.mpr
    by_contra! hh
    obtain ⟨b,hb,hb'⟩ := fzlim_exists_lt_top hh
    obtain ⟨i,hi⟩ := H b hb'
    exact hb.not_ge (le_iSup_of_le i (le_iInf fun j => le_iInf fun k =>
      (hi _ j.property _ k.property).le))

theorem cauSym52 {A D : Type} [Preorder D] (h : A → A → U52) (x : D → A) :
    CauchyNet (sym52 h) x ↔ CauchyNet h x := by
  rw [cauTest52,cauTest52]
  constructor
  · intro t a ha
    obtain ⟨i,hi⟩ := t a ha
    exact ⟨i,fun j hj k hk => lt_of_lt_of_le (hi j hj k hk) inf_le_left⟩
  · intro t a ha
    obtain ⟨i,hi⟩ := t a ha
    exact ⟨i,fun j hj k hk => (fzlim_lt_inf_iff _ _ _).mpr ⟨hi j hj k hk,hi k hk j hj⟩⟩

theorem sq52 (r : Res U52) (a : U52) (ha : a < ⊤) : ∃ b : U52, b < ⊤ ∧ a < r.mul b b := by
  obtain ⟨c,hc,hc'⟩ := fzlim_exists_lt_top ha
  have hq := lt_top_iff_ne_top.mpr (fun e => hc.not_ge ((res_top r c a).mp e))
  obtain ⟨b,hb,hb'⟩ := fzlim_exists_lt_top (max_lt hc' hq)
  obtain ⟨hcb,hbc⟩ := max_lt_iff.mp hb
  exact ⟨b,hb',lt_of_not_ge (fun he => hbc.not_ge (r.adj.mp ((res_mono r le_rfl hcb.le).trans he)))⟩

theorem fwdSym52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h) :
    AllFwd52 (sym52 h) := by
  intro D _ _ _ x hx
  rw [cauTest52]
  intro a ha
  obtain ⟨b,hb,hb'⟩ := sq52 r a ha
  unfold ForwardCauchyNet at hx
  rw [← hx, lt_iSup_iff] at hb
  obtain ⟨i,hi⟩ := hb
  have h1 (j k : D) (hj : i ≤ j) (hk : j ≤ k) : b < sym52 h (x j) (x k) := by
    apply hi.trans_le
    apply iInf_le_of_le (⟨j,hj⟩ : Set.Ici i)
    exact iInf_le_of_le (⟨k,hk⟩ : Set.Ici j) le_rfl
  refine ⟨i,fun j hj k hk => ?_⟩
  obtain ⟨l,hjl,hkl⟩ := fzlim_directed j k
  have z : b < sym52 h (x l) (x k) := by
    unfold sym52
    rw [inf_comm]
    exact h1 k l hk hkl
  exact hb'.trans_le ((res_mono r (h1 j l hj hjl).le z.le).trans ((symEnr52 H).2 _ _ _))

theorem bi_sym_eq52 {A D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {r : Res U52} {h : A → A → U52} (H : Enr52 r h) (x : D → A) (a : A) :
    BiLimit (sym52 h) x a ↔ BiLimit h x a := by
  have hh : sym52 (sym52 h) = sym52 h := by
    funext x y
    change (h x y ⊓ h y x) ⊓ (h y x ⊓ h x y) = _
    rw [inf_comm (h y x) (h x y),inf_idem]
    rfl
  rw [bi_sym52 (symEnr52 H),bi_sym52 H,hh]

def claim_12 : Prop := ∀ (A : Type) (r : Res U52) (h : A → A → U52), Enr52 r h →
    (Complete52 h ↔ Smyth52 (sym52 h)) ∧ (Complete52 h ↔ Complete52 (sym52 h))

theorem prove_claim_12 : claim_12 := by
  intro A r h H
  have t : Complete52 h ↔ Complete52 (sym52 h) := by
    constructor
    · intro hc D _ _ _ x hx
      obtain ⟨a,ha⟩ := hc D x ((cauSym52 h x).mp hx)
      exact ⟨a,(bi_sym_eq52 H x a).mpr ha⟩
    · intro hc D _ _ _ x hx
      obtain ⟨a,ha⟩ := hc D x ((cauSym52 h x).mpr hx)
      exact ⟨a,(bi_sym_eq52 H x a).mp ha⟩
  exact ⟨t.trans ⟨prove_claim_11.2 A r _ (symEnr52 H) (fwdSym52 H),sm_complete52⟩, t⟩

noncomputable def theta52 (n : ℕ) : U52 :=
  ⟨1 - 1/((n:ℝ)+1),sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp)),
    sub_le_self _ (by positivity)⟩

theorem theta_lt52 (n : ℕ) : theta52 n < ⊤ := by
  change 1 - 1/((n:ℝ)+1) < ((⊤ : U52):ℝ)
  rw [exr_unit_top_eq_one,exr_one_val]
  exact sub_lt_self _ (by positivity)

theorem theta_cof52 (a : U52) (ha : a < ⊤) : ∃ n, a < theta52 n := by
  have hz := Subtype.coe_lt_coe.mpr ha
  rw [exr_unit_top_eq_one,exr_one_val] at hz
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
  exact ⟨n,show a.val < 1 - 1/((n:ℝ)+1) by linarith⟩

theorem mono_cover52 {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : ℕ → D) : ∃ v : ℕ → D, Monotone v ∧ ∀ n, u n ≤ v n := by
  choose join hj hk using (fun a b : D => fzlim_directed a b)
  let v : ℕ → D := Nat.rec (motive:=fun _ => D) (u 0) (fun n a => join a (u (n+1)))
  refine ⟨v,monotone_nat_of_le_succ fun n => hj (v n) (u (n+1)), ?_⟩
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n => exact hk (v n) (u (n+1))

theorem seq_criterion52 {A : Type} {r : Res U52} {h : A → A → U52} (H : Enr52 r h) :
    Complete52 h ↔ Seq52 h := by
  refine ⟨fun c => c ℕ, ?_⟩
  intro hs D _ _ _ x hx
  have hd := (cauTest52 (sym52 h) x).mp ((cauSym52 h x).mpr hx)
  choose u hu using fun n : ℕ => hd (theta52 n) (theta_lt52 n)
  obtain ⟨v,hv,hvu⟩ := mono_cover52 u
  have hy : CauchyNet h (x ∘ v) := by
    rw [← cauSym52,cauTest52]
    intro a ha
    obtain ⟨n,hn⟩ := theta_cof52 a ha
    exact ⟨n,fun j hj k hk => hn.trans
      (hu n _ ((hvu n).trans (hv hj)) _ ((hvu n).trans (hv hk)))⟩
  obtain ⟨z,hz⟩ := hs _ hy
  have hz' := (bi_sym52 H _ _).mp hz
  rw [topLim52 (symEnr52 H),fzlim_liminf_eq_top_iff] at hz'
  refine ⟨z,(bi_sym52 H _ _).mpr ?_⟩
  rw [topLim52 (symEnr52 H),fzlim_liminf_eq_top_iff]
  intro a ha
  obtain ⟨b,hb,hb'⟩ := sq52 r a ha
  obtain ⟨k,hk⟩ := hz' b hb
  obtain ⟨n,hn⟩ := theta_cof52 b hb
  let m := max k n
  have hm : u n ≤ v m := (hvu n).trans (hv (le_max_right k n))
  refine ⟨u n,fun i hi => ?_⟩
  have h1 : b < sym52 h z (x (v m)) := hk m (le_max_left k n)
  have h2 := hn.trans (hu n _ hm _ hi)
  exact hb'.trans_le ((res_mono r h1.le h2.le).trans ((symEnr52 H).2 _ _ _))

def claim_13 : Prop := ∀ (A : Type) (r : Res U52) (h : A → A → U52), Enr52 r h →
    (Complete52 h ↔ Seq52 h) ∧ (SeqU52 h ↔ Complete52 h ∧ sep52 h)

theorem prove_claim_13 : claim_13 := by
  intro A r h H
  refine ⟨seq_criterion52 H, ?_⟩
  constructor
  · intro hu
    constructor
    · apply (seq_criterion52 H).mpr
      intro x hx
      obtain ⟨a,ha,_⟩ := hu x hx
      exact ⟨a,(bi_sym52 H x a).mpr ha⟩
    · intro a b ha hb
      let x : ℕ → A := fun _ => a
      have conv (w : A) (h1 : h w a = ⊤) (h2 : h a w = ⊤) : conv52 (sym52 h) x w := by
        rw [topLim52 (symEnr52 H)]
        exact (fzlim_liminf_const (D:=ℕ) (sym52 h w a)).trans (by simp [sym52,h1,h2])
      have ca := conv a (H.1 a) (H.1 a)
      have hx := bi_cau52 H x ((bi_sym52 H _ _).mpr ca)
      exact (hu x hx).unique ca (conv b hb ha)
  · rintro ⟨hc,hs⟩ x hx
    obtain ⟨a,ha⟩ := hc ℕ x hx
    refine ⟨a,(bi_sym52 H x a).mp ha, fun b hb => ?_⟩
    have z := bilimit_unique_iso h H.1 x ((bi_sym52 H _ _).mpr hb) ha
    exact hs b a z.1 z.2

structure conv52_UnitFun (X : Type) where
  toFun : X → ℝ
  mem_Icc : ∀ x : X, toFun x ∈ Set.Icc (0 : ℝ) 1

lemma conv52_UnitFun_ext {X : Type} {u v : conv52_UnitFun X} (h : u.toFun = v.toFun) :
    u = v := by
  cases u
  cases v
  cases h
  rfl

lemma conv52_bddBelow_range_of_le {X : Type} {f : X → ℝ} {c : ℝ}
    (h : ∀ x : X, c ≤ f x) : BddBelow (Set.range f) := by
  refine ⟨c, ?_⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact h x

lemma conv52_bddAbove_range_of_le {X : Type} {f : X → ℝ} {c : ℝ}
    (h : ∀ x : X, f x ≤ c) : BddAbove (Set.range f) := by
  refine ⟨c, ?_⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact h x

lemma conv52_ciInf_le_const {X : Type} [hX : Nonempty X] {f : X → ℝ} {c : ℝ}
    (hb : BddBelow (Set.range f)) (hc : ∀ x : X, f x ≤ c) :
    (⨅ x : X, f x) ≤ c := by
  rcases hX with ⟨x₀⟩
  exact (ciInf_le hb x₀).trans (hc x₀)

lemma conv52_ciInf_const {X : Type} [Nonempty X] (c : ℝ) :
    (⨅ _ : X, c) = c :=
  le_antisymm
    (conv52_ciInf_le_const (conv52_bddBelow_range_of_le (fun _ => le_rfl)) (fun _ => le_rfl))
    (le_ciInf fun _ => le_rfl)

lemma conv52_div_mul_cancel {a b : ℝ} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

lemma conv52_div_le_one {a b : ℝ} (hb : 0 < b) (hab : a ≤ b) : a / b ≤ 1 := by
  have hq : a / b * b = a := conv52_div_mul_cancel (ne_of_gt hb)
  by_contra hlt
  have hpos : 0 < (a / b - 1) * b := mul_pos (by linarith [not_le.mp hlt]) hb
  linarith

lemma conv52_max_pos_of_not_both_zero {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : ¬(s = 0 ∧ t = 0)) :
    0 < max s t := by
  by_contra hle
  have hle' : max s t ≤ 0 := not_lt.mp hle
  have hs0 : s = 0 := le_antisymm ((le_max_left s t).trans hle') hs
  have ht0 : t = 0 := le_antisymm ((le_max_right s t).trans hle') ht
  exact h ⟨hs0, ht0⟩

lemma conv52_max_sub_min_eq_abs (a b : ℝ) : max a b - min a b = |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

lemma conv52_abs_sub_le_one {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |s - t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

lemma conv52_eventually_atTop {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {p : D → Prop} :
    Filter.Eventually p Filter.atTop ↔ ∃ i₀ : D, ∀ i : D, i₀ ≤ i → p i :=
  Filter.mem_atTop_sets

lemma conv52_tendsto_nhds_iff {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (f : D → ℝ) (a : ℝ) :
    Filter.Tendsto f Filter.atTop (nhds a) ↔
      ∀ ε : ℝ, 0 < ε → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → |f i - a| < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    rcases (conv52_eventually_atTop).mp (h ε hε) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have hdist := hi₀ i hi
    rw [Real.dist_eq] at hdist
    exact hdist
  · intro h ε hε
    rw [conv52_eventually_atTop]
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    rw [Real.dist_eq]
    exact hi₀ i hi

lemma conv52_tendsto_one_iff_lt {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (f : D → ℝ) (hf1 : ∀ i : D, f i ≤ 1) :
    Filter.Tendsto f Filter.atTop (nhds 1) ↔
      ∀ r : ℝ, r < 1 → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → r < f i := by
  rw [conv52_tendsto_nhds_iff]
  constructor
  · intro h r hr
    rcases h (1 - r) (by linarith) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have hlt := hi₀ i hi
    have habs : -(f i - 1) ≤ |f i - 1| := neg_le_abs (f i - 1)
    linarith
  · intro h ε hε
    rcases h (1 - ε) (by linarith) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have hlt := hi₀ i hi
    have hle := hf1 i
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma conv52_tendsto_one_iff_eps {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (f : D → ℝ) (hf1 : ∀ i : D, f i ≤ 1) :
    Filter.Tendsto f Filter.atTop (nhds 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → 1 - ε < f i := by
  rw [conv52_tendsto_one_iff_lt f hf1]
  constructor
  · intro h ε hε
    exact h (1 - ε) (by linarith)
  · intro h r hr
    rcases h (1 - r) (by linarith) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have hlt := hi₀ i hi
    linarith

lemma conv52_iInf_tendsto_one_iff_lt
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (F : D → X → ℝ)
    (h0 : ∀ i : D, ∀ x : X, 0 ≤ F i x)
    (h1 : ∀ i : D, ∀ x : X, F i x ≤ 1) :
    Filter.Tendsto (fun i => ⨅ x : X, F i x) Filter.atTop (nhds 1) ↔
      ∀ r : ℝ, r < 1 → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → ∀ x : X, r < F i x := by
  have hle1 : ∀ i : D, (⨅ x : X, F i x) ≤ 1 := fun i =>
    conv52_ciInf_le_const (conv52_bddBelow_range_of_le (h0 i)) (h1 i)
  rw [conv52_tendsto_one_iff_lt (fun i => ⨅ x : X, F i x) hle1]
  constructor
  · intro h r hr
    rcases h r hr with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    exact lt_of_lt_of_le (hi₀ i hi) (ciInf_le (conv52_bddBelow_range_of_le (h0 i)) x)
  · intro h r hr
    rcases h ((r + 1) / 2) (by linarith) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have hinf : (r + 1) / 2 ≤ ⨅ x : X, F i x :=
      le_ciInf fun x => le_of_lt (hi₀ i hi x)
    linarith

lemma conv52_iInf_tendsto_one_iff_eps
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (F : D → X → ℝ)
    (h0 : ∀ i : D, ∀ x : X, 0 ≤ F i x)
    (h1 : ∀ i : D, ∀ x : X, F i x ≤ 1) :
    Filter.Tendsto (fun i => ⨅ x : X, F i x) Filter.atTop (nhds 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → ∀ x : X, 1 - ε < F i x := by
  rw [conv52_iInf_tendsto_one_iff_lt F h0 h1]
  constructor
  · intro h ε hε
    exact h (1 - ε) (by linarith)
  · intro h r hr
    rcases h (1 - r) (by linarith) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    have hx := hi₀ i hi x
    linarith

lemma conv52_tendsto_one_of_le {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {f g : D → ℝ} (hfg : ∀ i : D, f i ≤ g i) (hg1 : ∀ i : D, g i ≤ 1)
    (hf : Filter.Tendsto f Filter.atTop (nhds 1)) :
    Filter.Tendsto g Filter.atTop (nhds 1) := by
  have hf1 : ∀ i : D, f i ≤ 1 := fun i => (hfg i).trans (hg1 i)
  rw [conv52_tendsto_one_iff_lt g hg1]
  rw [conv52_tendsto_one_iff_lt f hf1] at hf
  intro r hr
  rcases hf r hr with ⟨i₀, hi₀⟩
  exact ⟨i₀, fun i hi => lt_of_lt_of_le (hi₀ i hi) (hfg i)⟩

noncomputable def conv52_lukPt (s t : ℝ) : ℝ :=
  1 - |s - t|

noncomputable def conv52_prodPt (s t : ℝ) : ℝ :=
  @ite ℝ (s = 0 ∧ t = 0) (Classical.dec _) 1 (min s t / max s t)

noncomputable def conv52_minPt (s t : ℝ) : ℝ :=
  @ite ℝ (s = t) (Classical.dec _) 1 (min s t)

noncomputable def conv52_SLuk {X : Type} (u v : X → ℝ) : ℝ :=
  ⨅ x : X, conv52_lukPt (u x) (v x)

noncomputable def conv52_SProd {X : Type} (u v : X → ℝ) : ℝ :=
  ⨅ x : X, conv52_prodPt (u x) (v x)

noncomputable def conv52_SMin {X : Type} (u v : X → ℝ) : ℝ :=
  ⨅ x : X, conv52_minPt (u x) (v x)

noncomputable def conv52_dLuk {X : Type} (u v : X → ℝ) : ℝ :=
  1 - conv52_SLuk u v

noncomputable def conv52_supDist {X : Type} (u v : X → ℝ) : ℝ :=
  ⨆ x : X, |u x - v x|

lemma conv52_lukPt_comm (s t : ℝ) : conv52_lukPt s t = conv52_lukPt t s := by
  dsimp [conv52_lukPt]
  rw [abs_sub_comm]

lemma conv52_lukPt_self (s : ℝ) : conv52_lukPt s s = 1 := by
  dsimp [conv52_lukPt]
  rw [sub_self, abs_zero, sub_zero]

lemma conv52_lukPt_mem_Icc {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    conv52_lukPt s t ∈ Set.Icc (0 : ℝ) 1 := by
  have habs_le : |s - t| ≤ 1 := conv52_abs_sub_le_one hs ht
  have habs_nonneg : 0 ≤ |s - t| := abs_nonneg (s - t)
  dsimp [conv52_lukPt]
  exact ⟨by linarith, by linarith⟩

lemma conv52_SLuk_comm {X : Type} (u v : X → ℝ) :
    conv52_SLuk u v = conv52_SLuk v u :=
  congrArg (fun f : X → ℝ => ⨅ x : X, f x) (funext fun x => conv52_lukPt_comm (u x) (v x))

lemma conv52_SLuk_self {X : Type} [Nonempty X] (u : X → ℝ) :
    conv52_SLuk u u = 1 :=
  (congrArg (fun f : X → ℝ => ⨅ x : X, f x) (funext fun x => conv52_lukPt_self (u x))).trans
    (conv52_ciInf_const 1)

lemma conv52_SLuk_mem_Icc {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_SLuk u v ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact le_ciInf fun x => (conv52_lukPt_mem_Icc (hu x) (hv x)).1
  · exact conv52_ciInf_le_const
      (conv52_bddBelow_range_of_le fun x => (conv52_lukPt_mem_Icc (hu x) (hv x)).1)
      (fun x => (conv52_lukPt_mem_Icc (hu x) (hv x)).2)

lemma conv52_prodPt_of_zero {s t : ℝ} (hs : s = 0) (ht : t = 0) :
    conv52_prodPt s t = 1 := by
  dsimp [conv52_prodPt]
  exact ite_eq_left ⟨hs, ht⟩

lemma conv52_prodPt_of_not_zero {s t : ℝ} (h : ¬(s = 0 ∧ t = 0)) :
    conv52_prodPt s t = min s t / max s t := by
  dsimp [conv52_prodPt]
  exact ite_eq_right h

lemma conv52_prodPt_of_max_pos {s t : ℝ} (h : 0 < max s t) :
    conv52_prodPt s t = min s t / max s t := by
  apply conv52_prodPt_of_not_zero
  rintro ⟨rfl, rfl⟩
  rw [max_self] at h
  exact lt_irrefl (0 : ℝ) h

lemma conv52_prodPt_comm (s t : ℝ) : conv52_prodPt s t = conv52_prodPt t s := by
  by_cases h : s = 0 ∧ t = 0
  · rw [conv52_prodPt_of_zero h.1 h.2, conv52_prodPt_of_zero h.2 h.1]
  · have h' : ¬(t = 0 ∧ s = 0) := fun ht => h ⟨ht.2, ht.1⟩
    rw [conv52_prodPt_of_not_zero h, conv52_prodPt_of_not_zero h', min_comm, max_comm]

lemma conv52_prodPt_self (s : ℝ) : conv52_prodPt s s = 1 := by
  by_cases h : s = 0
  · exact conv52_prodPt_of_zero h h
  · have hnz : ¬(s = 0 ∧ s = 0) := fun hs => h hs.1
    rw [conv52_prodPt_of_not_zero hnz, min_self, max_self, div_self h]

lemma conv52_prodPt_mem_Icc {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    conv52_prodPt s t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : s = 0 ∧ t = 0
  · rw [conv52_prodPt_of_zero h.1 h.2]
    exact ⟨by norm_num, le_rfl⟩
  · rw [conv52_prodPt_of_not_zero h]
    have hmax : 0 < max s t := conv52_max_pos_of_not_both_zero hs.1 ht.1 h
    have hmin_nonneg : 0 ≤ min s t := le_min hs.1 ht.1
    have hmin_le_max : min s t ≤ max s t := (min_le_left s t).trans (le_max_left s t)
    exact ⟨div_nonneg hmin_nonneg (le_of_lt hmax), conv52_div_le_one hmax hmin_le_max⟩

lemma conv52_one_sub_lt_prodPt_iff {s t ε : ℝ} (hε : 0 < ε) :
    1 - ε < conv52_prodPt s t ↔ (s = 0 ∧ t = 0) ∨ 1 - ε < min s t / max s t := by
  by_cases h : s = 0 ∧ t = 0
  · rw [conv52_prodPt_of_zero h.1 h.2]
    exact ⟨fun _ => Or.inl h, fun _ => by linarith⟩
  · rw [conv52_prodPt_of_not_zero h]
    exact ⟨fun hlt => Or.inr hlt, fun hor => hor.elim (fun hz => False.elim (h hz)) id⟩

lemma conv52_SProd_comm {X : Type} (u v : X → ℝ) :
    conv52_SProd u v = conv52_SProd v u :=
  congrArg (fun f : X → ℝ => ⨅ x : X, f x) (funext fun x => conv52_prodPt_comm (u x) (v x))

lemma conv52_SProd_self {X : Type} [Nonempty X] (u : X → ℝ) :
    conv52_SProd u u = 1 :=
  (congrArg (fun f : X → ℝ => ⨅ x : X, f x) (funext fun x => conv52_prodPt_self (u x))).trans
    (conv52_ciInf_const 1)

lemma conv52_SProd_mem_Icc {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_SProd u v ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact le_ciInf fun x => (conv52_prodPt_mem_Icc (hu x) (hv x)).1
  · exact conv52_ciInf_le_const
      (conv52_bddBelow_range_of_le fun x => (conv52_prodPt_mem_Icc (hu x) (hv x)).1)
      (fun x => (conv52_prodPt_mem_Icc (hu x) (hv x)).2)

lemma conv52_minPt_of_eq {s t : ℝ} (h : s = t) :
    conv52_minPt s t = 1 := by
  dsimp [conv52_minPt]
  exact ite_eq_left h

lemma conv52_minPt_of_ne {s t : ℝ} (h : s ≠ t) :
    conv52_minPt s t = min s t := by
  dsimp [conv52_minPt]
  exact ite_eq_right h

lemma conv52_minPt_comm (s t : ℝ) : conv52_minPt s t = conv52_minPt t s := by
  by_cases h : s = t
  · rw [conv52_minPt_of_eq h, conv52_minPt_of_eq h.symm]
  · have h' : t ≠ s := fun ht => h ht.symm
    rw [conv52_minPt_of_ne h, conv52_minPt_of_ne h', min_comm]

lemma conv52_minPt_self (s : ℝ) : conv52_minPt s s = 1 :=
  conv52_minPt_of_eq rfl

lemma conv52_minPt_mem_Icc {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    conv52_minPt s t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : s = t
  · rw [conv52_minPt_of_eq h]
    exact ⟨by norm_num, le_rfl⟩
  · rw [conv52_minPt_of_ne h]
    exact ⟨le_min hs.1 ht.1, (min_le_left s t).trans hs.2⟩

lemma conv52_lt_minPt_iff {s t r : ℝ} (hr : r < 1) :
    r < conv52_minPt s t ↔ s = t ∨ r < min s t := by
  by_cases h : s = t
  · rw [conv52_minPt_of_eq h]
    exact ⟨fun _ => Or.inl h, fun _ => hr⟩
  · rw [conv52_minPt_of_ne h]
    exact ⟨fun hlt => Or.inr hlt, fun hor => hor.elim (fun heq => False.elim (h heq)) id⟩

lemma conv52_SMin_comm {X : Type} (u v : X → ℝ) :
    conv52_SMin u v = conv52_SMin v u :=
  congrArg (fun f : X → ℝ => ⨅ x : X, f x) (funext fun x => conv52_minPt_comm (u x) (v x))

lemma conv52_SMin_self {X : Type} [Nonempty X] (u : X → ℝ) :
    conv52_SMin u u = 1 :=
  (congrArg (fun f : X → ℝ => ⨅ x : X, f x) (funext fun x => conv52_minPt_self (u x))).trans
    (conv52_ciInf_const 1)

lemma conv52_SMin_mem_Icc {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_SMin u v ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact le_ciInf fun x => (conv52_minPt_mem_Icc (hu x) (hv x)).1
  · exact conv52_ciInf_le_const
      (conv52_bddBelow_range_of_le fun x => (conv52_minPt_mem_Icc (hu x) (hv x)).1)
      (fun x => (conv52_minPt_mem_Icc (hu x) (hv x)).2)

theorem conv52_dLuk_eq_supDist {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_dLuk u v = conv52_supDist u v := by
  have hbddInf : BddBelow (Set.range (fun x : X => conv52_lukPt (u x) (v x))) :=
    conv52_bddBelow_range_of_le fun x => (conv52_lukPt_mem_Icc (hu x) (hv x)).1
  have hbddSup : BddAbove (Set.range (fun x : X => |u x - v x|)) :=
    conv52_bddAbove_range_of_le fun x => conv52_abs_sub_le_one (hu x) (hv x)
  apply le_antisymm
  · have hle : 1 - conv52_supDist u v ≤ conv52_SLuk u v := by
      apply le_ciInf
      intro x
      have hx : |u x - v x| ≤ conv52_supDist u v := le_ciSup hbddSup x
      dsimp [conv52_lukPt]
      linarith
    dsimp [conv52_dLuk]
    linarith
  · apply ciSup_le
    intro x
    have hx : conv52_SLuk u v ≤ conv52_lukPt (u x) (v x) := ciInf_le hbddInf x
    dsimp [conv52_lukPt] at hx
    dsimp [conv52_dLuk]
    linarith

theorem conv52_SLuk_eq_one_sub_supDist {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_SLuk u v = 1 - conv52_supDist u v := by
  have h := conv52_dLuk_eq_supDist u v hu hv
  dsimp [conv52_dLuk] at h
  linarith

theorem conv52_dLuk_mem_Icc {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_dLuk u v ∈ Set.Icc (0 : ℝ) 1 := by
  have hS := conv52_SLuk_mem_Icc u v hu hv
  dsimp [conv52_dLuk]
  exact ⟨by linarith [hS.2], by linarith [hS.1]⟩

theorem conv52_dLuk_self {X : Type} [Nonempty X] (u : X → ℝ) :
    conv52_dLuk u u = 0 := by
  dsimp [conv52_dLuk]
  rw [conv52_SLuk_self u, sub_self]

theorem conv52_dLuk_comm {X : Type} (u v : X → ℝ) :
    conv52_dLuk u v = conv52_dLuk v u := by
  dsimp [conv52_dLuk]
  rw [conv52_SLuk_comm]

theorem conv52_dLuk_triangle {X : Type} [Nonempty X] (u v w : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ x : X, w x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_dLuk u w ≤ conv52_dLuk u v + conv52_dLuk v w := by
  rw [conv52_dLuk_eq_supDist u w hu hw,
      conv52_dLuk_eq_supDist u v hu hv,
      conv52_dLuk_eq_supDist v w hv hw]
  have hbdd1 : BddAbove (Set.range (fun x : X => |u x - v x|)) :=
    conv52_bddAbove_range_of_le fun x => conv52_abs_sub_le_one (hu x) (hv x)
  have hbdd2 : BddAbove (Set.range (fun x : X => |v x - w x|)) :=
    conv52_bddAbove_range_of_le fun x => conv52_abs_sub_le_one (hv x) (hw x)
  apply ciSup_le
  intro x
  have h1 : |u x - v x| ≤ conv52_supDist u v := le_ciSup hbdd1 x
  have h2 : |v x - w x| ≤ conv52_supDist v w := le_ciSup hbdd2 x
  have htri : |u x - w x| ≤ |u x - v x| + |v x - w x| := abs_sub_le (u x) (v x) (w x)
  linarith

theorem conv52_eq_of_dLuk_eq_zero {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1)
    (h : conv52_dLuk u v = 0) : u = v := by
  rw [conv52_dLuk_eq_supDist u v hu hv] at h
  have hbdd : BddAbove (Set.range (fun x : X => |u x - v x|)) :=
    conv52_bddAbove_range_of_le fun x => conv52_abs_sub_le_one (hu x) (hv x)
  funext x
  have hle : |u x - v x| ≤ 0 := by
    have hx : |u x - v x| ≤ conv52_supDist u v := le_ciSup hbdd x
    linarith
  have habs0 : |u x - v x| = 0 := le_antisymm hle (abs_nonneg (u x - v x))
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

theorem conv52_dLuk_eq_zero_iff {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_dLuk u v = 0 ↔ u = v :=
  ⟨conv52_eq_of_dLuk_eq_zero u v hu hv, fun h => by rw [h]; exact conv52_dLuk_self v⟩

theorem conv52_dLuk_attains_one (X : Type) [Nonempty X] :
    ∃ u v : conv52_UnitFun X, conv52_dLuk u.toFun v.toFun = 1 := by
  let u0 : conv52_UnitFun X := ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩⟩
  let u1 : conv52_UnitFun X := ⟨fun _ => 1, fun _ => ⟨by norm_num, le_rfl⟩⟩
  refine ⟨u0, u1, ?_⟩
  have hpt : ∀ x : X, conv52_lukPt (u0.toFun x) (u1.toFun x) = 0 := by
    intro _
    dsimp [u0, u1, conv52_lukPt]
    norm_num
  have hS : conv52_SLuk u0.toFun u1.toFun = 0 :=
    (congrArg (fun f : X → ℝ => ⨅ x : X, f x) (funext hpt)).trans (conv52_ciInf_const 0)
  dsimp [conv52_dLuk]
  rw [hS]
  norm_num

noncomputable abbrev conv52_lukMetricSpace (X : Type) [Nonempty X] :
    MetricSpace (conv52_UnitFun X) where
  dist := fun u v => conv52_dLuk u.toFun v.toFun
  dist_self := by
    intro u
    exact conv52_dLuk_self u.toFun
  dist_comm := by
    intro u v
    exact conv52_dLuk_comm u.toFun v.toFun
  dist_triangle := by
    intro u v w
    exact conv52_dLuk_triangle u.toFun v.toFun w.toFun u.mem_Icc v.mem_Icc w.mem_Icc
  eq_of_dist_eq_zero := by
    intro u v h
    exact conv52_UnitFun_ext (conv52_eq_of_dLuk_eq_zero u.toFun v.toFun u.mem_Icc v.mem_Icc h)

theorem conv52_luk_tendsto_iff_dLuk_tendsto_zero
    {X D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ) :
    Filter.Tendsto (fun i => conv52_SLuk u (net i)) Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun i => conv52_dLuk u (net i)) Filter.atTop (nhds 0) := by
  rw [conv52_tendsto_nhds_iff, conv52_tendsto_nhds_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have h1 := hi₀ i hi
    dsimp [conv52_dLuk]
    rw [sub_zero, abs_sub_comm]
    exact h1
  · intro h ε hε
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have h1 := hi₀ i hi
    dsimp [conv52_dLuk] at h1
    rw [sub_zero, abs_sub_comm] at h1
    exact h1

theorem conv52_luk_tendsto_iff_supDist_tendsto_zero
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun i => conv52_SLuk u (net i)) Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun i => conv52_supDist u (net i)) Filter.atTop (nhds 0) := by
  have hfun : (fun i => conv52_dLuk u (net i)) = fun i => conv52_supDist u (net i) :=
    funext fun i => conv52_dLuk_eq_supDist u (net i) hu (hnet i)
  rw [conv52_luk_tendsto_iff_dLuk_tendsto_zero, hfun]

theorem conv52_luk_tendsto_iff
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun i => conv52_SLuk u (net i)) Filter.atTop (nhds 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → ∀ x : X, |u x - net i x| < ε := by
  have h0 : ∀ i : D, ∀ x : X, 0 ≤ conv52_lukPt (u x) (net i x) :=
    fun i x => (conv52_lukPt_mem_Icc (hu x) (hnet i x)).1
  have h1 : ∀ i : D, ∀ x : X, conv52_lukPt (u x) (net i x) ≤ 1 :=
    fun i x => (conv52_lukPt_mem_Icc (hu x) (hnet i x)).2
  dsimp [conv52_SLuk]
  rw [conv52_iInf_tendsto_one_iff_eps (fun i x => conv52_lukPt (u x) (net i x)) h0 h1]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    have hx := hi₀ i hi x
    dsimp [conv52_lukPt] at hx
    linarith
  · intro h ε hε
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    have hx := hi₀ i hi x
    dsimp [conv52_lukPt]
    linarith

theorem conv52_luk_tendstoUniformly_iff
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun i => conv52_SLuk u (net i)) Filter.atTop (nhds 1) ↔
      TendstoUniformly net u Filter.atTop := by
  rw [conv52_luk_tendsto_iff u net hu hnet, Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    rw [conv52_eventually_atTop]
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    rw [Real.dist_eq]
    exact hi₀ i hi x
  · intro h ε hε
    rcases (conv52_eventually_atTop).mp (h ε hε) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    have hx := hi₀ i hi x
    rw [Real.dist_eq] at hx
    exact hx

theorem conv52_prod_tendsto_iff
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun i => conv52_SProd u (net i)) Filter.atTop (nhds 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → ∀ x : X,
        (net i x = 0 ∧ u x = 0) ∨ 1 - ε < min (net i x) (u x) / max (net i x) (u x) := by
  have h0 : ∀ i : D, ∀ x : X, 0 ≤ conv52_prodPt (u x) (net i x) :=
    fun i x => (conv52_prodPt_mem_Icc (hu x) (hnet i x)).1
  have h1 : ∀ i : D, ∀ x : X, conv52_prodPt (u x) (net i x) ≤ 1 :=
    fun i x => (conv52_prodPt_mem_Icc (hu x) (hnet i x)).2
  dsimp [conv52_SProd]
  rw [conv52_iInf_tendsto_one_iff_eps (fun i x => conv52_prodPt (u x) (net i x)) h0 h1]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    have hx := hi₀ i hi x
    rw [conv52_prodPt_comm] at hx
    exact (conv52_one_sub_lt_prodPt_iff hε).mp hx
  · intro h ε hε
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    rw [conv52_prodPt_comm]
    exact (conv52_one_sub_lt_prodPt_iff hε).mpr (hi₀ i hi x)

theorem conv52_min_tendsto_iff
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun i => conv52_SMin u (net i)) Filter.atTop (nhds 1) ↔
      ∀ r : ℝ, r < 1 → ∃ i₀ : D, ∀ i : D, i₀ ≤ i → ∀ x : X,
        net i x = u x ∨ r < min (net i x) (u x) := by
  have h0 : ∀ i : D, ∀ x : X, 0 ≤ conv52_minPt (u x) (net i x) :=
    fun i x => (conv52_minPt_mem_Icc (hu x) (hnet i x)).1
  have h1 : ∀ i : D, ∀ x : X, conv52_minPt (u x) (net i x) ≤ 1 :=
    fun i x => (conv52_minPt_mem_Icc (hu x) (hnet i x)).2
  dsimp [conv52_SMin]
  rw [conv52_iInf_tendsto_one_iff_lt (fun i x => conv52_minPt (u x) (net i x)) h0 h1]
  constructor
  · intro h r hr
    rcases h r hr with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    have hx := hi₀ i hi x
    rw [conv52_minPt_comm] at hx
    exact (conv52_lt_minPt_iff hr).mp hx
  · intro h r hr
    rcases h r hr with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi x => ?_⟩
    rw [conv52_minPt_comm]
    exact (conv52_lt_minPt_iff hr).mpr (hi₀ i hi x)

lemma conv52_minPt_le_prodPt {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    conv52_minPt a b ≤ conv52_prodPt a b := by
  by_cases h : a = b
  · rw [conv52_minPt_of_eq h, h, conv52_prodPt_self]
  · have hnz : ¬(a = 0 ∧ b = 0) := fun hab => h (hab.1.trans hab.2.symm)
    rw [conv52_minPt_of_ne h, conv52_prodPt_of_not_zero hnz]
    have hMpos : 0 < max a b := conv52_max_pos_of_not_both_zero ha.1 hb.1 hnz
    have hM1 : max a b ≤ 1 := max_le ha.2 hb.2
    have hm0 : 0 ≤ min a b := le_min ha.1 hb.1
    have hq : min a b / max a b * max a b = min a b :=
      conv52_div_mul_cancel (ne_of_gt hMpos)
    have hq0 : 0 ≤ min a b / max a b := div_nonneg hm0 (le_of_lt hMpos)
    have hmul : min a b / max a b * max a b ≤ min a b / max a b * 1 :=
      mul_le_mul_of_nonneg_left hM1 hq0
    linarith

lemma conv52_prodPt_le_lukPt {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    conv52_prodPt a b ≤ conv52_lukPt a b := by
  by_cases h : a = 0 ∧ b = 0
  · rw [conv52_prodPt_of_zero h.1 h.2]
    dsimp [conv52_lukPt]
    rw [h.1, h.2, sub_self, abs_zero, sub_zero]
  · rw [conv52_prodPt_of_not_zero h]
    dsimp [conv52_lukPt]
    rw [← conv52_max_sub_min_eq_abs]
    have hMpos : 0 < max a b := conv52_max_pos_of_not_both_zero ha.1 hb.1 h
    have hM1 : max a b ≤ 1 := max_le ha.2 hb.2
    have hmM : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
    have hq : min a b / max a b * max a b = min a b :=
      conv52_div_mul_cancel (ne_of_gt hMpos)
    have hprod : 0 ≤ (max a b - min a b) * (1 - max a b) :=
      mul_nonneg (sub_nonneg.mpr hmM) (sub_nonneg.mpr hM1)
    have hmul : 0 ≤ (1 - (max a b - min a b) - min a b / max a b) * max a b := by
      have heq :
          (1 - (max a b - min a b) - min a b / max a b) * max a b =
            (max a b - min a b) * (1 - max a b) := by
        calc
          (1 - (max a b - min a b) - min a b / max a b) * max a b
            = (1 - (max a b - min a b)) * max a b - min a b / max a b * max a b := by ring
          _ = (1 - (max a b - min a b)) * max a b - min a b := by rw [hq]
          _ = (max a b - min a b) * (1 - max a b) := by ring
      linarith
    by_contra hlt
    have hneg : 1 - (max a b - min a b) - min a b / max a b < 0 := by
      linarith [not_le.mp hlt]
    have hneg' : (1 - (max a b - min a b) - min a b / max a b) * max a b < 0 :=
      mul_neg_of_neg_of_pos hneg hMpos
    linarith

theorem conv52_SMin_le_SProd {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_SMin u v ≤ conv52_SProd u v := by
  have hbdd : BddBelow (Set.range (fun x : X => conv52_minPt (u x) (v x))) :=
    conv52_bddBelow_range_of_le fun x => (conv52_minPt_mem_Icc (hu x) (hv x)).1
  apply le_ciInf
  intro x
  exact (ciInf_le hbdd x).trans (conv52_minPt_le_prodPt (hu x) (hv x))

theorem conv52_SProd_le_SLuk {X : Type} [Nonempty X] (u v : X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x : X, v x ∈ Set.Icc (0 : ℝ) 1) :
    conv52_SProd u v ≤ conv52_SLuk u v := by
  have hbdd : BddBelow (Set.range (fun x : X => conv52_prodPt (u x) (v x))) :=
    conv52_bddBelow_range_of_le fun x => (conv52_prodPt_mem_Icc (hu x) (hv x)).1
  apply le_ciInf
  intro x
  exact (ciInf_le hbdd x).trans (conv52_prodPt_le_lukPt (hu x) (hv x))

theorem conv52_min_imp_prod
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1)
    (h : Filter.Tendsto (fun i => conv52_SMin u (net i)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun i => conv52_SProd u (net i)) Filter.atTop (nhds 1) :=
  conv52_tendsto_one_of_le
    (fun i => conv52_SMin_le_SProd u (net i) hu (hnet i))
    (fun i => (conv52_SProd_mem_Icc u (net i) hu (hnet i)).2)
    h

theorem conv52_prod_imp_luk
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1)
    (h : Filter.Tendsto (fun i => conv52_SProd u (net i)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun i => conv52_SLuk u (net i)) Filter.atTop (nhds 1) :=
  conv52_tendsto_one_of_le
    (fun i => conv52_SProd_le_SLuk u (net i) hu (hnet i))
    (fun i => (conv52_SLuk_mem_Icc u (net i) hu (hnet i)).2)
    h

theorem conv52_min_imp_luk
    {X D : Type} [Nonempty X] [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : X → ℝ) (net : D → X → ℝ)
    (hu : ∀ x : X, u x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : ∀ i : D, ∀ x : X, net i x ∈ Set.Icc (0 : ℝ) 1)
    (h : Filter.Tendsto (fun i => conv52_SMin u (net i)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun i => conv52_SLuk u (net i)) Filter.atTop (nhds 1) :=
  conv52_prod_imp_luk u net hu hnet (conv52_min_imp_prod u net hu hnet h)

theorem bi_self52 (r : Res U52) (u : U52) : bImp52 r u u = ⊤ := by
  rw [bImp52,inf_idem]
  exact (res_top r _ _).mpr le_rfl

theorem bi_comm52 (r : Res U52) (a b : U52) : bImp52 r a b = bImp52 r b a :=
  inf_comm _ _

theorem bi_lt52 (r : Res U52) {a b : U52} (h : a < b) :
    bImp52 r a b = r.imp b a := by rw [bImp52,(res_top r a b).mpr h.le,top_inf_eq]

theorem bi_luk52 (a b : U52) : (bImp52 lukRes52 a b).val = conv52_lukPt a.val b.val := by
  change min (min 1 (1 - a.val + b.val)) (min 1 (1 - b.val + a.val)) = 1 - |a.val-b.val|
  simp only [min_def,abs_eq_max_neg,max_def]
  split_ifs <;> linarith

theorem bi_gd52 (a b : U52) : (bImp52 gdRes a b).val = conv52_minPt a.val b.val := by
  have f (x y : U52) (h : x < y) : (bImp52 gdRes x y).val = conv52_minPt x.val y.val := by
    rw [bi_lt52 _ h,conv52_minPt_of_ne (Subtype.coe_lt_coe.mpr h).ne, min_eq_left (Subtype.coe_lt_coe.mpr h).le]
    change (if y ≤ x then (1 : U52) else x).val = x.val
    rw [ite_eq_right h.not_ge]
  rcases lt_trichotomy a b with h|rfl|h
  · exact f _ _ h
  · rw [bi_self52,conv52_minPt_self,exr_unit_top_eq_one,exr_one_val]
  · rw [bi_comm52,conv52_minPt_comm]
    exact f _ _ h

theorem bi_pr52 (a b : U52) : (bImp52 prRes a b).val = conv52_prodPt a.val b.val := by
  have f (x y : U52) (h : x < y) : (bImp52 prRes x y).val = conv52_prodPt x.val y.val := by
    have hh := Subtype.coe_lt_coe.mpr h
    have z := ne_of_gt (x.property.1.trans_lt hh)
    rw [bi_lt52 _ h,conv52_prodPt_of_not_zero (fun he => z he.2),min_eq_left hh.le,max_eq_right hh.le]
    exact (exr_prImp_val _ _).trans (ite_eq_right h.not_ge)
  rcases lt_trichotomy a b with h|rfl|h
  · exact f _ _ h
  · rw [bi_self52,conv52_prodPt_self,exr_unit_top_eq_one,exr_one_val]
  · rw [bi_comm52,conv52_prodPt_comm]
    exact f _ _ h

theorem coeInf52 {I : Type} [Nonempty I] (u : I → U52) :
    (⨅ i, u i).val = ⨅ i, (u i).val :=
  Set.Icc.coe_iInf (zero_le_one : (0:ℝ) ≤ 1) (S:=u)

theorem s_luk52 (u v : FN52) : (S52 lukRes52 u v).val = conv52_SLuk u.val v.val := by
  rw [prove_claim_4, coeInf52]
  exact iInf_congr fun i => bi_luk52 (val52 u i) (val52 v i)

theorem s_pr52 (u v : FN52) : (S52 prRes u v).val = conv52_SProd u.val v.val := by
  rw [prove_claim_4,coeInf52]
  exact iInf_congr fun i => bi_pr52 (val52 u i) (val52 v i)

theorem s_gd52 (u v : FN52) : (S52 gdRes u v).val = conv52_SMin u.val v.val := by
  rw [prove_claim_4,coeInf52]
  exact iInf_congr fun i => bi_gd52 (val52 u i) (val52 v i)

theorem conv_real52 {A D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {r : Res U52} {h : A → A → U52} (H : Enr52 r h) (u : D → A) (v : A) :
    conv52 h u v ↔ Tendsto (fun i => (h v (u i)).val) atTop (𝓝 1) := by
  rw [topLim52 H,fzlim_liminf_eq_top_iff,conv52_tendsto_one_iff_lt _ (fun i => (h v (u i)).property.2)]
  constructor
  · intro z s hs
    by_cases h0 : 0 ≤ s
    · let t : U52 := ⟨s,h0,hs.le⟩
      exact z t (show t < ⊤ from hs)
    · exact ⟨Classical.arbitrary D,fun i _ => (not_le.mp h0).trans_le (h v (u i)).property.1⟩
  · intro z s hs
    exact z s.val hs

def claim_14 : Prop := (∀ a b : U52,
    (lukRes52.mul a b).val = max 0 (a.val+b.val-1) ∧
    (lukRes52.imp a b).val = min 1 (1-a.val+b.val) ∧
    gdRes.mul a b = min a b ∧ gdRes.imp a b = (if a ≤ b then 1 else b) ∧
    (prRes.mul a b).val = a.val*b.val ∧
    (prRes.imp a b).val = (if a ≤ b then 1 else b.val/a.val) ∧
    (bImp52 lukRes52 a b).val = conv52_lukPt a.val b.val ∧
    (bImp52 prRes a b).val = conv52_prodPt a.val b.val ∧
    (bImp52 gdRes a b).val = conv52_minPt a.val b.val) ∧
  (∀ u v : FN52,
    (S52 lukRes52 u v).val = 1 - conv52_supDist u.val v.val ∧
    (S52 prRes u v).val = conv52_SProd u.val v.val ∧
    (S52 gdRes u v).val = conv52_SMin u.val v.val)

theorem prove_claim_14 : claim_14 :=
  ⟨fun a b => ⟨rfl,rfl,rfl,rfl,rfl,exr_prImp_val a b,bi_luk52 a b,bi_pr52 a b,bi_gd52 a b⟩,
   fun u v => ⟨(s_luk52 u v).trans (conv52_SLuk_eq_one_sub_supDist _ _ u.property.mem_Icc
      v.property.mem_Icc),s_pr52 u v,s_gd52 u v⟩⟩

theorem seqConv52 {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (r : Res U52) (u : D → FN52) (v : FN52) :
    conv52 (S52 r) u v ↔ Tendsto (fun i => (S52 r v (u i)).val) atTop (𝓝 1) :=
  conv_real52 (restrict52 (prove_claim_3 r).2.1) u v

def claim_15 : Prop := ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : D → FN52) (v : FN52),
  (conv52 (S52 lukRes52) u v ↔ TendstoUniformly (fun i => (u i).val) v.val atTop) ∧
  (conv52 (S52 lukRes52) u v ↔
    ∀ ε : ℝ, 0 < ε → ∃ i : D, ∀ j, i ≤ j → ∀ x : ℝ, |v.val x - (u j).val x| < ε) ∧
  (conv52 (S52 lukRes52) u v ↔
    Tendsto (fun i => conv52_supDist v.val (u i).val) atTop (𝓝 0))

theorem prove_claim_15 : claim_15 := by
  intro D _ _ _ u v
  rw [seqConv52]
  simp only [s_luk52]
  exact ⟨conv52_luk_tendstoUniformly_iff _ _ v.property.mem_Icc (fun i => (u i).property.mem_Icc),
    conv52_luk_tendsto_iff _ _ v.property.mem_Icc (fun i => (u i).property.mem_Icc),
    conv52_luk_tendsto_iff_supDist_tendsto_zero _ _ v.property.mem_Icc (fun i => (u i).property.mem_Icc)⟩

def claim_16 : Prop := ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : D → FN52) (v : FN52),
  conv52 (S52 prRes) u v ↔ ∀ ε : ℝ, 0 < ε → ∃ i : D, ∀ j, i ≤ j → ∀ x : ℝ,
    ((u j).val x = 0 ∧ v.val x = 0) ∨
    1 - ε < min ((u j).val x) (v.val x) / max ((u j).val x) (v.val x)

theorem prove_claim_16 : claim_16 := by
  intro D _ _ _ u v
  rw [seqConv52]
  simp only [s_pr52]
  exact conv52_prod_tendsto_iff v.val (fun i => (u i).val) v.property.mem_Icc
    (fun i => (u i).property.mem_Icc)

def claim_17 : Prop := ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (u : D → FN52) (v : FN52),
  conv52 (S52 gdRes) u v ↔ ∀ t : ℝ, t < 1 → ∃ i : D, ∀ j, i ≤ j → ∀ x : ℝ,
    (u j).val x = v.val x ∨ t < min ((u j).val x) (v.val x)

theorem prove_claim_17 : claim_17 := by
  intro D _ _ _ u v
  rw [seqConv52]
  simp only [s_gd52]
  exact conv52_min_tendsto_iff v.val (fun i => (u i).val) v.property.mem_Icc
    (fun i => (u i).property.mem_Icc)

def claim_18 : Prop :=
  (∀ u v : FN52, S52 gdRes u v ≤ S52 prRes u v ∧ S52 prRes u v ≤ S52 lukRes52 u v) ∧
  ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (u : D → FN52) (v : FN52),
    (conv52 (S52 gdRes) u v → conv52 (S52 prRes) u v) ∧
    (conv52 (S52 prRes) u v → conv52 (S52 lukRes52) u v)

theorem prove_claim_18 : claim_18 := by
  constructor
  · intro u v
    rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe (x:=(S52 prRes u v)),s_gd52,s_pr52,s_luk52]
    exact ⟨conv52_SMin_le_SProd _ _ u.property.mem_Icc v.property.mem_Icc,
      conv52_SProd_le_SLuk _ _ u.property.mem_Icc v.property.mem_Icc⟩
  · intro D _ _ _ u v
    simp only [seqConv52,s_gd52,s_pr52,s_luk52]
    exact ⟨conv52_min_imp_prod v.val (fun i => (u i).val) v.property.mem_Icc
      (fun i => (u i).property.mem_Icc),conv52_prod_imp_luk v.val (fun i => (u i).val)
      v.property.mem_Icc (fun i => (u i).property.mem_Icc)⟩

def claim_19 : Prop :=
  (∀ O, IsOpen[ballTop52 (S52 lukRes52)] O → IsOpen[ballTop52 (S52 prRes)] O) ∧
  (∀ O, IsOpen[ballTop52 (S52 prRes)] O → IsOpen[ballTop52 (S52 gdRes)] O)

theorem prove_claim_19 : claim_19 :=
  ⟨fun _ H => H.mono (compareTop52 _ _ (fun x y => (prove_claim_18.1 x y).2)),
   fun _ H => H.mono (compareTop52 _ _ (fun x y => (prove_claim_18.1 x y).1))⟩

noncomputable def ex52_u (n : ℕ) (x : ℝ) : ℝ :=
  @ite ℝ (-(n : ℝ) ≤ x ∧ x ≤ 0) (Classical.propDecidable _) (Real.exp x) 0

theorem ex52_u_of_mem {n : ℕ} {x : ℝ} (h1 : -(n : ℝ) ≤ x) (h2 : x ≤ 0) :
    ex52_u n x = Real.exp x := by
  unfold ex52_u
  rw [ite_eq_left ⟨h1, h2⟩]

theorem ex52_u_of_not_mem {n : ℕ} {x : ℝ} (h : ¬(-(n : ℝ) ≤ x ∧ x ≤ 0)) :
    ex52_u n x = 0 := by
  unfold ex52_u
  rw [ite_eq_right h]

theorem ex52_u_of_lt {n : ℕ} {x : ℝ} (h : x < -(n : ℝ)) :
    ex52_u n x = 0 :=
  ex52_u_of_not_mem (fun hx => by linarith [hx.1])

theorem ex52_u_of_pos {n : ℕ} {x : ℝ} (h : 0 < x) :
    ex52_u n x = 0 :=
  ex52_u_of_not_mem (fun hx => by linarith [hx.2])

theorem ex52_u_nonneg (n : ℕ) (x : ℝ) : 0 ≤ ex52_u n x := by
  by_cases hx : -(n : ℝ) ≤ x ∧ x ≤ 0
  · rw [ex52_u_of_mem hx.1 hx.2]
    exact (Real.exp_pos x).le
  · rw [ex52_u_of_not_mem hx]

theorem ex52_u_le_one (n : ℕ) (x : ℝ) : ex52_u n x ≤ 1 := by
  by_cases hx : -(n : ℝ) ≤ x ∧ x ≤ 0
  · rw [ex52_u_of_mem hx.1 hx.2, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hx.2
  · rw [ex52_u_of_not_mem hx]
    exact zero_le_one

theorem ex52_u_zero (n : ℕ) : ex52_u n 0 = 1 := by
  have h0 : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  rw [ex52_u_of_mem h0 le_rfl, Real.exp_zero]

theorem ex52_u_convex (n : ℕ) (x y lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    min (ex52_u n x) (ex52_u n y) ≤ ex52_u n (lam * x + (1 - lam) * y) := by
  by_cases hx : -(n : ℝ) ≤ x ∧ x ≤ 0
  · rcases hx with ⟨hx1, hx2⟩
    by_cases hy : -(n : ℝ) ≤ y ∧ y ≤ 0
    · rcases hy with ⟨hy1, hy2⟩
      have h1 : -(n : ℝ) ≤ lam * x + (1 - lam) * y := by nlinarith
      have h2 : lam * x + (1 - lam) * y ≤ 0 := by nlinarith
      rw [ex52_u_of_mem hx1 hx2, ex52_u_of_mem hy1 hy2, ex52_u_of_mem h1 h2]
      rcases le_total x y with hxy | hyx
      · refine (min_le_left _ _).trans (Real.exp_le_exp.mpr ?_)
        nlinarith
      · refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
        nlinarith
    · rw [ex52_u_of_not_mem hy]
      exact (min_le_right _ _).trans (ex52_u_nonneg n _)
  · rw [ex52_u_of_not_mem hx]
    exact (min_le_left _ _).trans (ex52_u_nonneg n _)

theorem ex52_u_usc (n : ℕ) : fp52_IsUSC (ex52_u n) := by
  intro α
  by_cases hα : α ≤ 0
  · have hset : {x : ℝ | α ≤ ex52_u n x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hα.trans (ex52_u_nonneg n x)
    rw [hset]
    exact isClosed_univ
  · have hα_pos : 0 < α := not_le.mp hα
    have hset : {x : ℝ | α ≤ ex52_u n x} =
        Set.Icc (-(n : ℝ)) 0 ∩ {x : ℝ | α ≤ Real.exp x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · intro hx
        by_cases hmem : -(n : ℝ) ≤ x ∧ x ≤ 0
        · rw [ex52_u_of_mem hmem.1 hmem.2] at hx
          exact ⟨hmem, hx⟩
        · rw [ex52_u_of_not_mem hmem] at hx
          linarith
      · rintro ⟨hmem, hexp⟩
        rw [ex52_u_of_mem hmem.1 hmem.2]
        exact hexp
    rw [hset]
    exact isClosed_Icc.inter
      (isClosed_le (continuous_const : Continuous (fun _ : ℝ => α)) Real.continuous_exp)

theorem ex52_u_pos_set (n : ℕ) :
    {x : ℝ | 0 < ex52_u n x} = Set.Icc (-(n : ℝ)) 0 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro hx
    by_cases hmem : -(n : ℝ) ≤ x ∧ x ≤ 0
    · exact hmem
    · rw [ex52_u_of_not_mem hmem] at hx
      exact absurd hx (lt_irrefl 0)
  · intro hmem
    rw [ex52_u_of_mem hmem.1 hmem.2]
    exact Real.exp_pos x

theorem ex52_u_levelZero (n : ℕ) :
    fp52_levelZero (ex52_u n) = Set.Icc (-(n : ℝ)) 0 := by
  unfold fp52_levelZero
  rw [ex52_u_pos_set n]
  exact isClosed_Icc.closure_eq

theorem ex52_u_compact_support (n : ℕ) :
    IsCompact (fp52_levelZero (ex52_u n)) := by
  rw [ex52_u_levelZero n]
  exact isCompact_Icc

theorem ex52_isFuzzyNumber (n : ℕ) : fp52_IsFuzzyNumber (ex52_u n) where
  mem_Icc := fun x => ⟨ex52_u_nonneg n x, ex52_u_le_one n x⟩
  normal := ⟨0, ex52_u_zero n⟩
  convex := ex52_u_convex n
  usc := ex52_u_usc n
  compact_support := ex52_u_compact_support n

theorem ex52_u_sub_of_mem_Ico {m n : ℕ} {x : ℝ} (h1 : -(m : ℝ) ≤ x) (h2 : x < -(n : ℝ)) :
    ex52_u m x - ex52_u n x = Real.exp x := by
  have hx0 : x ≤ 0 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [ex52_u_of_mem h1 hx0, ex52_u_of_lt h2, sub_zero]

theorem ex52_u_sub_of_not_mem_Ico {m n : ℕ} (hnm : n ≤ m) {x : ℝ}
    (hx : ¬(-(m : ℝ) ≤ x ∧ x < -(n : ℝ))) :
    ex52_u m x - ex52_u n x = 0 := by
  have hcast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
  by_cases h1 : x < -(m : ℝ)
  · have h2 : x < -(n : ℝ) := by linarith
    rw [ex52_u_of_lt h1, ex52_u_of_lt h2, sub_self]
  · have hm : -(m : ℝ) ≤ x := not_lt.mp h1
    have hn : -(n : ℝ) ≤ x := by
      by_contra hlt
      exact hx ⟨hm, not_le.mp hlt⟩
    by_cases h0 : x ≤ 0
    · rw [ex52_u_of_mem hm h0, ex52_u_of_mem hn h0, sub_self]
    · have hpos : 0 < x := not_le.mp h0
      rw [ex52_u_of_pos hpos, ex52_u_of_pos hpos, sub_self]

theorem ex52_u_sub_eq {m n : ℕ} (hnm : n ≤ m) (x : ℝ) :
    ex52_u m x - ex52_u n x =
      @ite ℝ (x ∈ Set.Ico (-(m : ℝ)) (-(n : ℝ))) (Classical.propDecidable _) (Real.exp x) 0 := by
  by_cases hx : x ∈ Set.Ico (-(m : ℝ)) (-(n : ℝ))
  · have hx' := Set.mem_Ico.mp hx
    rw [ex52_u_sub_of_mem_Ico hx'.1 hx'.2, ite_eq_left hx]
  · have hx' : ¬(-(m : ℝ) ≤ x ∧ x < -(n : ℝ)) := fun h => hx (Set.mem_Ico.mpr h)
    rw [ex52_u_sub_of_not_mem_Ico hnm hx', ite_eq_right hx]

theorem ex52_u_sub_eq_of_lt {m n : ℕ} (hnm : n < m) (x : ℝ) :
    ex52_u m x - ex52_u n x =
      @ite ℝ (x ∈ Set.Ico (-(m : ℝ)) (-(n : ℝ))) (Classical.propDecidable _) (Real.exp x) 0 :=
  ex52_u_sub_eq hnm.le x

theorem ex52_abs_sub_eq_sub {m n : ℕ} (hnm : n ≤ m) (x : ℝ) :
    |ex52_u m x - ex52_u n x| = ex52_u m x - ex52_u n x := by
  apply abs_of_nonneg
  by_cases hx : -(m : ℝ) ≤ x ∧ x < -(n : ℝ)
  · rw [ex52_u_sub_of_mem_Ico hx.1 hx.2]
    exact (Real.exp_pos x).le
  · rw [ex52_u_sub_of_not_mem_Ico hnm hx]

theorem ex52_abs_sub_le_exp {m n : ℕ} (hnm : n ≤ m) (x : ℝ) :
    |ex52_u m x - ex52_u n x| ≤ Real.exp (-(n : ℝ)) := by
  rw [ex52_abs_sub_eq_sub hnm x]
  by_cases hx : -(m : ℝ) ≤ x ∧ x < -(n : ℝ)
  · rw [ex52_u_sub_of_mem_Ico hx.1 hx.2]
    exact Real.exp_le_exp.mpr hx.2.le
  · rw [ex52_u_sub_of_not_mem_Ico hnm hx]
    exact (Real.exp_pos (-(n : ℝ))).le

theorem ex52_iSup_abs_sub_eq_exp {m n : ℕ} (hnm : n < m) :
    (⨆ x : ℝ, |ex52_u m x - ex52_u n x| : ℝ) = Real.exp (-(n : ℝ)) := by
  refine le_antisymm (ciSup_le (ex52_abs_sub_le_exp hnm.le)) ?_
  by_contra h
  let E : ℝ := Real.exp (-(n : ℝ))
  let S : ℝ := ⨆ x : ℝ, |ex52_u m x - ex52_u n x|
  have hE : 0 < E := Real.exp_pos (-(n : ℝ))
  have hS : S < E := not_le.mp h
  have hbdd : BddAbove (Set.range (fun x : ℝ => |ex52_u m x - ex52_u n x|)) := by
    refine ⟨E, ?_⟩
    rintro y ⟨x, rfl⟩
    exact ex52_abs_sub_le_exp hnm.le x
  let δ : ℝ := min 1 (((E - S) / 2) * Real.exp (n : ℝ))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (mul_pos (by linarith) (Real.exp_pos (n : ℝ)))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδE : δ * E ≤ (E - S) / 2 := by
    calc
      δ * E ≤ (((E - S) / 2) * Real.exp (n : ℝ)) * E :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hE.le
      _ = ((E - S) / 2) * (Real.exp (n : ℝ) * E) := by ring
      _ = ((E - S) / 2) * (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) := rfl
      _ = (E - S) / 2 := by
        rw [← Real.exp_add]
        have h0 : (n : ℝ) + -(n : ℝ) = 0 := by ring
        rw [h0, Real.exp_zero, mul_one]
  have hm_ge : (n : ℝ) + 1 ≤ (m : ℝ) := by
    have h1 : n + 1 ≤ m := Nat.succ_le_of_lt hnm
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
    rw [Nat.cast_add, Nat.cast_one] at h2
    exact h2
  have hx1 : -(m : ℝ) ≤ -(n : ℝ) - δ := by linarith
  have hx2 : -(n : ℝ) - δ < -(n : ℝ) := by linarith
  have hexp_ge : (1 - δ) * E ≤ Real.exp (-(n : ℝ) - δ) := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by
      have htmp := Real.add_one_le_exp (-δ)
      linarith
    have h2 : (1 - δ) * E ≤ Real.exp (-δ) * E :=
      mul_le_mul_of_nonneg_right h1 hE.le
    have h3 : Real.exp (-δ) * E = Real.exp (-(n : ℝ) - δ) := by
      change Real.exp (-δ) * Real.exp (-(n : ℝ)) = Real.exp (-(n : ℝ) - δ)
      rw [← Real.exp_add]
      congr 1
      ring
    exact h2.trans_eq h3
  have hsub : (1 - δ) * E = E - δ * E := by ring
  have hle : |ex52_u m (-(n : ℝ) - δ) - ex52_u n (-(n : ℝ) - δ)| ≤ S :=
    le_ciSup hbdd (-(n : ℝ) - δ)
  rw [ex52_abs_sub_eq_sub hnm.le, ex52_u_sub_of_mem_Ico hx1 hx2] at hle
  linarith

theorem ex52_iSup_abs_sub_of_ne {m k : ℕ} (hmk : m ≠ k) :
    (⨆ x : ℝ, |ex52_u m x - ex52_u k x| : ℝ) = Real.exp (-((min m k : ℕ) : ℝ)) := by
  rcases lt_or_gt_of_ne hmk with h | h
  · rw [min_eq_left h.le]
    have hcomm : (fun x : ℝ => |ex52_u m x - ex52_u k x|) =
        (fun x : ℝ => |ex52_u k x - ex52_u m x|) := by
      funext x
      exact abs_sub_comm (ex52_u m x) (ex52_u k x)
    change iSup (fun x : ℝ => |ex52_u m x - ex52_u k x|) = Real.exp (-(m : ℝ))
    rw [hcomm]
    exact ex52_iSup_abs_sub_eq_exp h
  · rw [min_eq_right h.le]
    exact ex52_iSup_abs_sub_eq_exp h

theorem ex52_iSup_abs_sub_self (n : ℕ) :
    (⨆ x : ℝ, |ex52_u n x - ex52_u n x| : ℝ) = 0 := by
  simp only [sub_self, abs_zero]
  refine le_antisymm (ciSup_le fun _ => le_rfl) ?_
  have hbdd : BddAbove (Set.range (fun _ : ℝ => (0 : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact le_rfl
  exact le_ciSup hbdd (0 : ℝ)

theorem ex52_iSup_abs_sub_self_ne_exp (n : ℕ) :
    (⨆ x : ℝ, |ex52_u n x - ex52_u n x| : ℝ) ≠ Real.exp (-(n : ℝ)) := by
  rw [ex52_iSup_abs_sub_self n]
  exact ne_of_lt (Real.exp_pos (-(n : ℝ)))

theorem ex52_not_forall_ge_iSup_eq_exp :
    ¬ (∀ m n : ℕ, 1 ≤ n → n ≤ m →
        (⨆ x : ℝ, |ex52_u m x - ex52_u n x| : ℝ) = Real.exp (-(n : ℝ))) := by
  intro h
  exact ex52_iSup_abs_sub_self_ne_exp 1 (h 1 1 le_rfl le_rfl)

theorem ex52_not_forall_ge_iSup_eq_exp_nat :
    ¬ (∀ m n : ℕ, n ≤ m →
        (⨆ x : ℝ, |ex52_u m x - ex52_u n x| : ℝ) = Real.exp (-(n : ℝ))) := by
  intro h
  exact ex52_iSup_abs_sub_self_ne_exp 0 (h 0 0 le_rfl)

theorem ex52_not_forall_sim_eq :
    ¬ (∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
        1 - (⨆ x : ℝ, |ex52_u m x - ex52_u k x| : ℝ) =
          1 - Real.exp (-((min m k : ℕ) : ℝ))) := by
  intro h
  have h1 := h 1 1 le_rfl le_rfl
  rw [ex52_iSup_abs_sub_self 1, min_self, Nat.cast_one] at h1
  have hpos : 0 < Real.exp (-(1 : ℝ)) := Real.exp_pos (-(1 : ℝ))
  linarith

theorem ex52_tendsto_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds (Real.exp x)) := by
  obtain ⟨N, hN⟩ := Archimedean.arch (-x) zero_lt_one
  rw [nsmul_eq_mul, mul_one] at hN
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  have hcast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h1 : -(n : ℝ) ≤ x := by linarith
  exact (ex52_u_of_mem h1 hx).symm

theorem ex52_tendsto_of_pos {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
  exact (ex52_u_of_pos hx).symm

theorem ex52_eq_exp_of_tendsto {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds (v x)))
    {x : ℝ} (hx : x ≤ 0) :
    v x = Real.exp x :=
  tendsto_nhds_unique (hv x) (ex52_tendsto_of_le_zero hx)

theorem ex52_eq_zero_of_tendsto {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds (v x)))
    {x : ℝ} (hx : 0 < x) :
    v x = 0 :=
  tendsto_nhds_unique (hv x) (ex52_tendsto_of_pos hx)

theorem ex52_levelZero_eq_Iic_of_tendsto {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds (v x))) :
    fp52_levelZero v = Set.Iic (0 : ℝ) := by
  have hpos : {x : ℝ | 0 < v x} = Set.Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hvx
      by_contra hnot
      have hgt : 0 < x := not_le.mp hnot
      rw [ex52_eq_zero_of_tendsto hv hgt] at hvx
      exact lt_irrefl 0 hvx
    · intro hx
      rw [ex52_eq_exp_of_tendsto hv hx]
      exact Real.exp_pos x
  unfold fp52_levelZero
  rw [hpos]
  exact isClosed_Iic.closure_eq

theorem ex52_eq_exp_of_pointwise_lim {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |ex52_u n x - v x| < ε)
    {x : ℝ} (hx : x ≤ 0) :
    v x = Real.exp x := by
  by_contra hne
  have hε : 0 < |Real.exp x - v x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨N1, hN1⟩ := hv x |Real.exp x - v x| hε
  obtain ⟨N2, hN2⟩ := Archimedean.arch (-x) zero_lt_one
  rw [nsmul_eq_mul, mul_one] at hN2
  let n : ℕ := max N1 N2
  have hn1 : N1 ≤ n := le_max_left N1 N2
  have hn2 : N2 ≤ n := le_max_right N1 N2
  have hcast : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
  have hle : -(n : ℝ) ≤ x := by linarith
  have hlt := hN1 n hn1
  rw [ex52_u_of_mem hle hx] at hlt
  exact lt_irrefl _ hlt

theorem ex52_eq_zero_of_pointwise_lim {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |ex52_u n x - v x| < ε)
    {x : ℝ} (hx : 0 < x) :
    v x = 0 := by
  by_contra hne
  have hε : 0 < |0 - v x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨N, hN⟩ := hv x |0 - v x| hε
  have hlt := hN N le_rfl
  rw [ex52_u_of_pos hx] at hlt
  exact lt_irrefl _ hlt

theorem ex52_not_isCompact_of_Iic_subset {K : Set ℝ} (hsub : Set.Iic (0 : ℝ) ⊆ K) :
    ¬ IsCompact K := by
  intro hK
  have hne : K.Nonempty := ⟨0, hsub (Set.mem_Iic.mpr le_rfl)⟩
  obtain ⟨m, -, hm⟩ := hK.exists_isLeast hne
  have hy_mem : min m 0 - 1 ∈ K := by
    apply hsub
    rw [Set.mem_Iic]
    linarith [min_le_right m (0 : ℝ)]
  have hle : m ≤ min m 0 - 1 := (mem_lowerBounds.mp hm) (min m 0 - 1) hy_mem
  linarith [min_le_left m (0 : ℝ)]

theorem ex52_no_compact_levelZero_of_tendsto (v : ℝ → ℝ)
    (hv : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds (v x))) :
    ¬ IsCompact (fp52_levelZero v) := by
  rw [ex52_levelZero_eq_Iic_of_tendsto hv]
  exact ex52_not_isCompact_of_Iic_subset (fun _ hx => hx)

theorem ex52_no_compact_support_of_tendsto (v : ℝ → ℝ)
    (hv : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds (v x))) :
    ¬ IsCompact (closure {x : ℝ | v x ≠ 0}) := by
  refine ex52_not_isCompact_of_Iic_subset ?_
  intro x hx
  apply subset_closure
  simp only [Set.mem_ofPred_eq]
  rw [ex52_eq_exp_of_tendsto hv (Set.mem_Iic.mp hx)]
  exact ne_of_gt (Real.exp_pos x)

theorem ex52_no_fuzzyNumber_tendsto :
    ¬ ∃ v : ℝ → ℝ, fp52_IsFuzzyNumber v ∧
      ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => ex52_u n x) Filter.atTop (nhds (v x)) := by
  rintro ⟨v, hfv, hv⟩
  exact ex52_no_compact_levelZero_of_tendsto v hv hfv.compact_support

theorem ex52_no_compact_levelZero_of_pointwise_lim (v : ℝ → ℝ)
    (hv : ∀ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |ex52_u n x - v x| < ε) :
    ¬ IsCompact (fp52_levelZero v) := by
  refine ex52_not_isCompact_of_Iic_subset ?_
  intro x hx
  unfold fp52_levelZero
  apply subset_closure
  simp only [Set.mem_ofPred_eq]
  rw [ex52_eq_exp_of_pointwise_lim hv (Set.mem_Iic.mp hx)]
  exact Real.exp_pos x

theorem ex52_no_compact_support_of_pointwise_lim (v : ℝ → ℝ)
    (hv : ∀ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |ex52_u n x - v x| < ε) :
    ¬ IsCompact (closure {x : ℝ | v x ≠ 0}) := by
  refine ex52_not_isCompact_of_Iic_subset ?_
  intro x hx
  apply subset_closure
  simp only [Set.mem_ofPred_eq]
  rw [ex52_eq_exp_of_pointwise_lim hv (Set.mem_Iic.mp hx)]
  exact ne_of_gt (Real.exp_pos x)

theorem ex52_no_fuzzyNumber_pointwise_lim :
    ¬ ∃ v : ℝ → ℝ, fp52_IsFuzzyNumber v ∧
      ∀ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |ex52_u n x - v x| < ε := by
  rintro ⟨v, hfv, hv⟩
  exact ex52_no_compact_levelZero_of_pointwise_lim v hv hfv.compact_support

theorem ex52_exists_exp_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, Real.exp (-(N : ℝ)) < ε := by
  obtain ⟨N, hN⟩ := Archimedean.arch (1 : ℝ) hε
  rw [nsmul_eq_mul] at hN
  refine ⟨N, ?_⟩
  have hexp : (N : ℝ) + 1 ≤ Real.exp (N : ℝ) := Real.add_one_le_exp (N : ℝ)
  have hlt : (N : ℝ) < Real.exp (N : ℝ) := by linarith
  have hmul : (N : ℝ) * ε < Real.exp (N : ℝ) * ε := mul_lt_mul_of_pos_right hlt hε
  have h1 : (1 : ℝ) < Real.exp (N : ℝ) * ε := lt_of_le_of_lt hN hmul
  have hpos : 0 < Real.exp (-(N : ℝ)) := Real.exp_pos (-(N : ℝ))
  have h2 : Real.exp (-(N : ℝ)) * 1 < Real.exp (-(N : ℝ)) * (Real.exp (N : ℝ) * ε) :=
    mul_lt_mul_of_pos_left h1 hpos
  have hcancel : Real.exp (-(N : ℝ)) * (Real.exp (N : ℝ) * ε) = ε := by
    calc
      Real.exp (-(N : ℝ)) * (Real.exp (N : ℝ) * ε)
          = (Real.exp (-(N : ℝ)) * Real.exp (N : ℝ)) * ε := by ring
      _ = Real.exp (-(N : ℝ) + (N : ℝ)) * ε := by rw [← Real.exp_add]
      _ = ε := by
        have h0 : -(N : ℝ) + (N : ℝ) = 0 := by ring
        rw [h0, Real.exp_zero, one_mul]
  rw [mul_one, hcancel] at h2
  exact h2

theorem ex52_uniform_cauchy :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
        ∀ x : ℝ, |ex52_u n x - ex52_u m x| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := ex52_exists_exp_neg_lt hε
  refine ⟨N, fun n m hn hm x => ?_⟩
  rcases le_total n m with hnm | hmn
  · rw [abs_sub_comm]
    calc
      |ex52_u m x - ex52_u n x| ≤ Real.exp (-(n : ℝ)) := ex52_abs_sub_le_exp hnm x
      _ ≤ Real.exp (-(N : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hn))
      _ < ε := hN
  · calc
      |ex52_u n x - ex52_u m x| ≤ Real.exp (-(m : ℝ)) := ex52_abs_sub_le_exp hmn x
      _ ≤ Real.exp (-(N : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hm))
      _ < ε := hN

theorem ex52_sup_cauchy :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
        (⨆ x : ℝ, |ex52_u n x - ex52_u m x| : ℝ) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := ex52_exists_exp_neg_lt hε
  refine ⟨N, fun n m hn hm => ?_⟩
  refine lt_of_le_of_lt (ciSup_le fun x => ?_) hN
  rcases le_total n m with hnm | hmn
  · rw [abs_sub_comm]
    exact (ex52_abs_sub_le_exp hnm x).trans
      (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hn)))
  · exact (ex52_abs_sub_le_exp hmn x).trans
      (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hm)))

def fz52_I : Set ℝ := Icc (0 : ℝ) 1

abbrev fz52_val : fz52_I → ℝ := Subtype.val

def fz52_ball (S : ℝ → ℝ → ℝ) (x t : ℝ) : Set ℝ :=
  {y ∈ fz52_I | t < S x y}

def fz52_balls (S : ℝ → ℝ → ℝ) : Set (Set ℝ) :=
  {U | ∃ x ∈ fz52_I, ∃ t ∈ Ico (0 : ℝ) 1, U = fz52_ball S x t}

def fz52_IsOpen (S : ℝ → ℝ → ℝ) (U : Set ℝ) : Prop :=
  U ⊆ fz52_I ∧ ∀ x ∈ U, ∃ t ∈ Ico (0 : ℝ) 1, fz52_ball S x t ⊆ U

theorem fz52_isOpen_I (S : ℝ → ℝ → ℝ) : fz52_IsOpen S fz52_I :=
  ⟨Subset.rfl, fun _ _ => ⟨0, ⟨le_rfl, by norm_num⟩, fun _ hy => hy.1⟩⟩

theorem fz52_isOpen_inter (S : ℝ → ℝ → ℝ) {U V : Set ℝ}
    (hU : fz52_IsOpen S U) (hV : fz52_IsOpen S V) : fz52_IsOpen S (U ∩ V) := by
  refine ⟨fun _ hx => hU.1 hx.1, fun x hx => ?_⟩
  obtain ⟨t₁, ht₁, hsub₁⟩ := hU.2 x hx.1
  obtain ⟨t₂, ht₂, hsub₂⟩ := hV.2 x hx.2
  refine ⟨max t₁ t₂, ⟨le_trans ht₁.1 (le_max_left t₁ t₂), max_lt ht₁.2 ht₂.2⟩, fun _ hy => ?_⟩
  exact ⟨hsub₁ ⟨hy.1, lt_of_le_of_lt (le_max_left t₁ t₂) hy.2⟩,
    hsub₂ ⟨hy.1, lt_of_le_of_lt (le_max_right t₁ t₂) hy.2⟩⟩

theorem fz52_isOpen_sUnion (S : ℝ → ℝ → ℝ) {F : Set (Set ℝ)}
    (hF : ∀ U ∈ F, fz52_IsOpen S U) : fz52_IsOpen S (⋃₀ F) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨U, hUF, hxU⟩
    exact (hF U hUF).1 hxU
  · rintro x ⟨U, hUF, hxU⟩
    obtain ⟨t, ht, hsub⟩ := (hF U hUF).2 x hxU
    exact ⟨t, ht, fun _ hy => ⟨U, hUF, hsub hy⟩⟩

abbrev fz52_topSpace (S : ℝ → ℝ → ℝ) : TopologicalSpace fz52_I where
  IsOpen A := fz52_IsOpen S (fz52_val '' A)
  isOpen_univ := by
    have h : fz52_val '' (univ : Set fz52_I) = fz52_I := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    rw [h]
    exact fz52_isOpen_I S
  isOpen_inter A B hA hB := by
    have h : fz52_val '' (A ∩ B) = (fz52_val '' A) ∩ (fz52_val '' B) := by
      ext x
      constructor
      · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
        exact ⟨⟨y, hyA, rfl⟩, ⟨y, hyB, rfl⟩⟩
      · rintro ⟨⟨y, hyA, rfl⟩, ⟨z, hzB, hzy⟩⟩
        have hEq : z = y := Subtype.ext hzy
        exact ⟨y, ⟨hyA, hEq ▸ hzB⟩, rfl⟩
    rw [h]
    exact fz52_isOpen_inter S hA hB
  isOpen_sUnion K hK := by
    refine ⟨?_, ?_⟩
    · rintro x ⟨y, _, rfl⟩
      exact y.2
    · rintro x ⟨y, ⟨A, hAK, hyA⟩, rfl⟩
      obtain ⟨t, ht, hsub⟩ := (hK A hAK).2 (fz52_val y) ⟨y, hyA, rfl⟩
      refine ⟨t, ht, fun z hz => ?_⟩
      obtain ⟨w, hwA, hwz⟩ := hsub hz
      exact ⟨w, ⟨A, hAK, hwA⟩, hwz⟩

def fz52_onI (σ : Set (Set ℝ)) : Set (Set fz52_I) :=
  (fun U => fz52_val ⁻¹' U) '' σ

theorem fz52_image_preimage_val {U : Set ℝ} (hU : U ⊆ fz52_I) :
    fz52_val '' (fz52_val ⁻¹' U) = U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hU hx⟩, hx, rfl⟩

theorem fz52_topSpace_ext {α : Type*} {f g : TopologicalSpace α}
    (h : ∀ s, f.IsOpen s ↔ g.IsOpen s) : f = g := by
  cases f with
  | mk o₁ _ _ _ =>
    cases g with
    | mk o₂ _ _ _ =>
      have h' : o₁ = o₂ := funext fun s => propext (h s)
      cases h'
      rfl

theorem fz52_isOpen_iff_sUnion_basis {S : ℝ → ℝ → ℝ} {σ : Set (Set ℝ)}
    (h_open : ∀ U ∈ σ, fz52_IsOpen S U)
    (h_ball : ∀ x ∈ fz52_I, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U ∈ σ, x ∈ U ∧ U ⊆ fz52_ball S x t)
    (O : Set ℝ) :
    fz52_IsOpen S O ↔ ∃ F ⊆ σ, O = ⋃₀ F := by
  constructor
  · intro hO
    refine ⟨{U ∈ σ | U ⊆ O}, fun _ hU => hU.1, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨t, ht, hsub⟩ := hO.2 x hx
      obtain ⟨U, hUσ, hxU, hUb⟩ := h_ball x (hO.1 hx) t ht
      exact ⟨U, ⟨hUσ, hUb.trans hsub⟩, hxU⟩
    · rintro ⟨U, ⟨_, hUO⟩, hxU⟩
      exact hUO hxU
  · rintro ⟨F, hFσ, rfl⟩
    exact fz52_isOpen_sUnion S fun U hUF => h_open U (hFσ hUF)

theorem fz52_isTopologicalBasis_of_directions {S : ℝ → ℝ → ℝ} {σ : Set (Set ℝ)}
    (h_open : ∀ U ∈ σ, fz52_IsOpen S U)
    (h_ball : ∀ x ∈ fz52_I, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U ∈ σ, x ∈ U ∧ U ⊆ fz52_ball S x t) :
    @TopologicalSpace.IsTopologicalBasis fz52_I (fz52_topSpace S) (fz52_onI σ) := by
  have h_mem_open : ∀ B ∈ fz52_onI σ, (fz52_topSpace S).IsOpen B := by
    rintro B ⟨U, hUσ, rfl⟩
    change fz52_IsOpen S (fz52_val '' (fz52_val ⁻¹' U))
    rw [fz52_image_preimage_val (h_open U hUσ).1]
    exact h_open U hUσ
  have h_nhds : ∀ (A : Set fz52_I), (fz52_topSpace S).IsOpen A →
      ∀ x ∈ A, ∃ B ∈ fz52_onI σ, x ∈ B ∧ B ⊆ A := by
    intro A hA x hx
    change fz52_IsOpen S (fz52_val '' A) at hA
    obtain ⟨t, ht, hsub⟩ := hA.2 (fz52_val x) ⟨x, hx, rfl⟩
    obtain ⟨U, hUσ, hxU, hUb⟩ := h_ball (fz52_val x) x.2 t ht
    refine ⟨fz52_val ⁻¹' U, ⟨U, hUσ, rfl⟩, hxU, fun y hy => ?_⟩
    obtain ⟨z, hzA, hzy⟩ := hsub (hUb hy)
    exact (Subtype.ext hzy) ▸ hzA
  let : TopologicalSpace fz52_I := fz52_topSpace S
  exact TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds h_mem_open
    (fun x A hx hA => h_nhds A hA x hx)

theorem fz52_topSpace_eq_generateFrom_balls {S : ℝ → ℝ → ℝ}
    (h_refl : ∀ x ∈ fz52_I, S x x = 1)
    (h_ball_open : ∀ x ∈ fz52_I, ∀ t ∈ Ico (0 : ℝ) 1, fz52_IsOpen S (fz52_ball S x t)) :
    fz52_topSpace S = TopologicalSpace.generateFrom (fz52_onI (fz52_balls S)) := by
  let : TopologicalSpace fz52_I := fz52_topSpace S
  exact (fz52_isTopologicalBasis_of_directions
    (by
      rintro U ⟨x, hx, t, ht, rfl⟩
      exact h_ball_open x hx t ht)
    (by
      intro x hx t ht
      refine ⟨fz52_ball S x t, ⟨x, hx, t, ht, rfl⟩, ⟨hx, ?_⟩, Subset.rfl⟩
      rw [h_refl x hx]
      exact ht.2)).eq_generateFrom

theorem fz52_ball_mem_contains_basis {S : ℝ → ℝ → ℝ} {σ : Set (Set ℝ)}
    (h_ball_open : ∀ x ∈ fz52_I, ∀ t ∈ Ico (0 : ℝ) 1, fz52_IsOpen S (fz52_ball S x t))
    (h_ball : ∀ x ∈ fz52_I, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U ∈ σ, x ∈ U ∧ U ⊆ fz52_ball S x t)
    {x t y : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1) (hy : y ∈ fz52_ball S x t) :
    ∃ U ∈ σ, y ∈ U ∧ U ⊆ fz52_ball S x t := by
  obtain ⟨r, hr, hsub⟩ := (h_ball_open x hx t ht).2 y hy
  obtain ⟨U, hUσ, hyU, hUb⟩ := h_ball y hy.1 r hr
  exact ⟨U, hUσ, hyU, hUb.trans hsub⟩

noncomputable def fz52_lukTNorm (a b : ℝ) : ℝ := max (a + b - 1) 0
noncomputable def fz52_lukImp (a c : ℝ) : ℝ := min 1 (1 - a + c)
noncomputable def fz52_lukBi (x y : ℝ) : ℝ := min (fz52_lukImp x y) (fz52_lukImp y x)

noncomputable def fz52_godelTNorm (a b : ℝ) : ℝ := min a b
noncomputable def fz52_godelImp (a c : ℝ) : ℝ := if c < a then c else 1
noncomputable def fz52_godelBi (x y : ℝ) : ℝ := min (fz52_godelImp x y) (fz52_godelImp y x)

noncomputable def fz52_prodTNorm (a b : ℝ) : ℝ := a * b
noncomputable def fz52_prodImp (a c : ℝ) : ℝ := if c < a then c / a else 1
noncomputable def fz52_prodBi (x y : ℝ) : ℝ := min (fz52_prodImp x y) (fz52_prodImp y x)

def fz52_sigma1 : Set (Set ℝ) :=
  {U | ∃ b ∈ Ioc (0 : ℝ) 1, U = Ico 0 b} ∪
  {U | ∃ a ∈ fz52_I, ∃ b ∈ fz52_I, a < b ∧ U = Ioo a b} ∪
  {U | ∃ a ∈ Ico (0 : ℝ) 1, U = Ioc a 1}

def fz52_sigma2 : Set (Set ℝ) :=
  fz52_sigma1 ∪ {{(0 : ℝ)}}

def fz52_sigma3 : Set (Set ℝ) :=
  {U | ∃ a ∈ Ico (0 : ℝ) 1, U = {a}} ∪
  {U | ∃ a ∈ Ico (0 : ℝ) 1, U = Ioc a 1}

theorem fz52_lukBi_eq_tnorm {x y : ℝ} (hx : x ∈ fz52_I) (hy : y ∈ fz52_I) :
    fz52_lukBi x y = fz52_lukTNorm (fz52_lukImp x y) (fz52_lukImp y x) := by
  unfold fz52_lukBi fz52_lukTNorm fz52_lukImp
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 1 - x + y),
        min_eq_right (by linarith : 1 - y + x ≤ 1),
        min_eq_right (by linarith : 1 - y + x ≤ 1),
        max_eq_left (by linarith [hx.1, hy.2] : (0 : ℝ) ≤ 1 + (1 - y + x) - 1)]
    ring
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 1 - y + x),
        min_eq_right (by linarith : 1 - x + y ≤ 1),
        min_eq_left (by linarith : 1 - x + y ≤ 1),
        max_eq_left (by linarith [hy.1, hx.2] : (0 : ℝ) ≤ (1 - x + y) + 1 - 1)]
    ring

theorem fz52_lukBi_eq (x y : ℝ) : fz52_lukBi x y = 1 - |x - y| := by
  unfold fz52_lukBi fz52_lukImp
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0),
        min_eq_left (by linarith : (1 : ℝ) ≤ 1 - x + y),
        min_eq_right (by linarith : 1 - y + x ≤ 1),
        min_eq_right (by linarith : 1 - y + x ≤ 1)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y),
        min_eq_left (by linarith : (1 : ℝ) ≤ 1 - y + x),
        min_eq_right (by linarith : 1 - x + y ≤ 1),
        min_eq_left (by linarith : 1 - x + y ≤ 1)]
    ring

theorem fz52_lukBi_refl (x : ℝ) : fz52_lukBi x x = 1 := by
  rw [fz52_lukBi_eq, sub_self, abs_zero, sub_zero]

theorem fz52_mem_lukBall_iff {x t y : ℝ} :
    y ∈ fz52_ball fz52_lukBi x t ↔ y ∈ fz52_I ∧ |x - y| < 1 - t := by
  simp only [fz52_ball, mem_ofPred_eq, fz52_lukBi_eq]
  constructor <;> rintro ⟨hy, h⟩ <;> exact ⟨hy, by linarith⟩

theorem fz52_lukBall_isOpen {x t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    fz52_IsOpen fz52_lukBi (fz52_ball fz52_lukBi x t) := by
  refine ⟨fun _ hy => hy.1, fun y hy => ?_⟩
  rw [fz52_mem_lukBall_iff] at hy
  have hxy : -|x - y| ≤ x - y ∧ x - y ≤ |x - y| := abs_le.mp le_rfl
  refine ⟨t + |x - y|, ⟨by linarith [ht.1, hxy.1, hxy.2], by linarith [hy.2]⟩, fun z hz => ?_⟩
  rw [fz52_mem_lukBall_iff] at hz ⊢
  have hyz : -(1 - (t + |x - y|)) < y - z ∧ y - z < 1 - (t + |x - y|) := abs_lt.mp hz.2
  exact ⟨hz.1, abs_lt.mpr ⟨by linarith [hxy.1, hyz.1], by linarith [hxy.2, hyz.2]⟩⟩

theorem fz52_luk_basis_open {U : Set ℝ} (hU : U ∈ fz52_sigma1) :
    fz52_IsOpen fz52_lukBi U := by
  rcases hU with (⟨b, hb, rfl⟩ | ⟨a, ha, b, hb, _, rfl⟩) | ⟨a, ha, rfl⟩
  · refine ⟨fun _ hx => ⟨hx.1, le_trans (le_of_lt hx.2) hb.2⟩, fun x hx => ?_⟩
    refine ⟨1 - (b - x), ⟨by linarith [hx.1, hb.2], by linarith [hx.2]⟩, fun y hy => ?_⟩
    rw [fz52_mem_lukBall_iff] at hy
    have hxy := abs_lt.mp hy.2
    exact ⟨hy.1.1, by linarith [hxy.1]⟩
  · refine ⟨fun _ hx => ⟨le_trans ha.1 (le_of_lt hx.1), le_trans (le_of_lt hx.2) hb.2⟩,
      fun x hx => ?_⟩
    set r := min (x - a) (b - x)
    have hr_pos : 0 < r := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    have hr_le : r ≤ 1 := le_trans (min_le_left (x - a) (b - x)) (by linarith [ha.1, hx.2, hb.2])
    refine ⟨1 - r, ⟨by linarith, by linarith⟩, fun y hy => ?_⟩
    rw [fz52_mem_lukBall_iff] at hy
    have hxy := abs_lt.mp hy.2
    have hr1 : r ≤ x - a := min_le_left (x - a) (b - x)
    have hr2 : r ≤ b - x := min_le_right (x - a) (b - x)
    exact ⟨by linarith [hxy.2, hr1], by linarith [hxy.1, hr2]⟩
  · refine ⟨fun _ hx => ⟨le_trans ha.1 (le_of_lt hx.1), hx.2⟩, fun x hx => ?_⟩
    refine ⟨1 - (x - a), ⟨by linarith [ha.1, hx.2], by linarith [hx.1]⟩, fun y hy => ?_⟩
    rw [fz52_mem_lukBall_iff] at hy
    have hxy := abs_lt.mp hy.2
    exact ⟨by linarith [hxy.2], hy.1.2⟩

theorem fz52_luk_ball_contains_basis {x t : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ U ∈ fz52_sigma1, x ∈ U ∧ U ⊆ fz52_ball fz52_lukBi x t := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨Ico 0 (1 - t), Or.inl (Or.inl ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩),
      ⟨le_rfl, by linarith [ht.2]⟩, fun y hy => ?_⟩
    rw [fz52_mem_lukBall_iff]
    exact ⟨⟨hy.1, by linarith [hy.2, ht.1]⟩,
      abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1, ht.2]⟩⟩
  · by_cases hx1 : x = 1
    · subst hx1
      refine ⟨Ioc t 1, Or.inr ⟨t, ht, rfl⟩, ⟨ht.2, le_rfl⟩, fun y hy => ?_⟩
      rw [fz52_mem_lukBall_iff]
      exact ⟨⟨by linarith [ht.1, hy.1], hy.2⟩,
        abs_lt.mpr ⟨by linarith [hy.2, ht.2], by linarith [hy.1]⟩⟩
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
      set a := max 0 (x - (1 - t))
      set b := min 1 (x + (1 - t))
      have ha_lt : a < x := max_lt hx_pos (by linarith [ht.2])
      have hx_lt : x < b := lt_min hx_lt1 (by linarith [ht.2])
      have ha_I : a ∈ fz52_I := ⟨le_max_left 0 (x - (1 - t)), le_trans (le_of_lt ha_lt) hx.2⟩
      have hb_I : b ∈ fz52_I := ⟨le_trans hx.1 (le_of_lt hx_lt), min_le_left 1 (x + (1 - t))⟩
      refine ⟨Ioo a b, Or.inl (Or.inr ⟨a, ha_I, b, hb_I, lt_trans ha_lt hx_lt, rfl⟩),
        ⟨ha_lt, hx_lt⟩, fun y hy => ?_⟩
      rw [fz52_mem_lukBall_iff]
      have ha_ge : x - (1 - t) ≤ a := le_max_right 0 (x - (1 - t))
      have hb_le : b ≤ x + (1 - t) := min_le_right 1 (x + (1 - t))
      exact ⟨⟨le_trans ha_I.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hb_I.2⟩,
        abs_lt.mpr ⟨by linarith [hy.2, hb_le], by linarith [hy.1, ha_ge]⟩⟩

theorem fz52_luk_ball_mem_contains_basis {x t y : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ fz52_ball fz52_lukBi x t) :
    ∃ U ∈ fz52_sigma1, y ∈ U ∧ U ⊆ fz52_ball fz52_lukBi x t :=
  fz52_ball_mem_contains_basis (fun _ _ _ h => fz52_lukBall_isOpen h)
    (fun _ h₁ _ h₂ => fz52_luk_ball_contains_basis h₁ h₂) hx ht hy

theorem fz52_luk_isOpen_iff_sUnion_sigma1 (O : Set ℝ) :
    fz52_IsOpen fz52_lukBi O ↔ ∃ F ⊆ fz52_sigma1, O = ⋃₀ F :=
  fz52_isOpen_iff_sUnion_basis (fun _ hU => fz52_luk_basis_open hU)
    (fun _ hx _ ht => fz52_luk_ball_contains_basis hx ht) O

theorem fz52_luk_topSpace_eq_generateFrom_balls :
    fz52_topSpace fz52_lukBi = TopologicalSpace.generateFrom (fz52_onI (fz52_balls fz52_lukBi)) :=
  fz52_topSpace_eq_generateFrom_balls (fun x _ => fz52_lukBi_refl x)
    (fun _ _ _ ht => fz52_lukBall_isOpen ht)

theorem fz52_luk_isTopologicalBasis :
    @TopologicalSpace.IsTopologicalBasis fz52_I (fz52_topSpace fz52_lukBi) (fz52_onI fz52_sigma1) :=
  fz52_isTopologicalBasis_of_directions (fun _ hU => fz52_luk_basis_open hU)
    (fun _ hx _ ht => fz52_luk_ball_contains_basis hx ht)

theorem fz52_prodImp_le_one {a c : ℝ} (hc : c ∈ fz52_I) : fz52_prodImp a c ≤ 1 := by
  unfold fz52_prodImp
  split_ifs with h
  · have ha : 0 < a := lt_of_le_of_lt hc.1 h
    exact (div_le_iff₀ ha).mpr (by linarith)
  · exact le_rfl

theorem fz52_prodBi_eq_tnorm {x y : ℝ} (hx : x ∈ fz52_I) (hy : y ∈ fz52_I) :
    fz52_prodBi x y = fz52_prodTNorm (fz52_prodImp x y) (fz52_prodImp y x) := by
  unfold fz52_prodBi fz52_prodTNorm
  rcases le_total x y with hxy | hyx
  · have h1 : fz52_prodImp x y = 1 := by
      unfold fz52_prodImp
      exact ite_eq_right (not_lt.mpr hxy)
    rw [h1, one_mul, min_eq_right (fz52_prodImp_le_one hx)]
  · have h1 : fz52_prodImp y x = 1 := by
      unfold fz52_prodImp
      exact ite_eq_right (not_lt.mpr hyx)
    rw [h1, mul_one, min_eq_left (fz52_prodImp_le_one hy)]

theorem fz52_prodBi_refl (x : ℝ) : fz52_prodBi x x = 1 := by
  unfold fz52_prodBi fz52_prodImp
  rw [ite_eq_right (lt_irrefl x), min_self]

theorem fz52_prodBi_symm (x y : ℝ) : fz52_prodBi x y = fz52_prodBi y x :=
  min_comm _ _

theorem fz52_prodBi_of_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    fz52_prodBi x y = x / y := by
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  unfold fz52_prodBi fz52_prodImp
  rw [ite_eq_right (not_lt.mpr (le_of_lt hxy)), ite_eq_left hxy,
      min_eq_right ((div_le_iff₀ hy).mpr (by linarith))]

theorem fz52_mem_prodBall_zero_iff {t y : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    y ∈ fz52_ball fz52_prodBi 0 t ↔ y = 0 := by
  constructor
  · rintro ⟨hy, hS⟩
    by_contra hy0
    have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have h0 : fz52_prodBi 0 y = 0 := by
      rw [fz52_prodBi_of_lt le_rfl hy_pos, zero_div]
    linarith [ht.1]
  · rintro rfl
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    rw [fz52_prodBi_refl]
    exact ht.2

theorem fz52_mem_prodBall_pos_iff {x t y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    y ∈ fz52_ball fz52_prodBi x t ↔ y ∈ fz52_I ∧ t * x < y ∧ t * y < x := by
  have htx_lt_x : t * x < x := lt_of_lt_of_eq (mul_lt_mul_of_pos_right ht.2 hx.1) (one_mul x)
  constructor
  · rintro ⟨hy, hS⟩
    refine ⟨hy, ?_⟩
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · rw [fz52_prodBi_symm, fz52_prodBi_of_lt hy.1 hyx] at hS
      exact ⟨(lt_div_iff₀ hx.1).mp hS,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hyx) ht.1) htx_lt_x⟩
    · exact ⟨htx_lt_x, htx_lt_x⟩
    · have hy_pos : 0 < y := lt_trans hx.1 hxy
      rw [fz52_prodBi_of_lt (le_of_lt hx.1) hxy] at hS
      exact ⟨lt_trans htx_lt_x hxy, (lt_div_iff₀ hy_pos).mp hS⟩
  · rintro ⟨hy, htx, hty⟩
    refine ⟨hy, ?_⟩
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · rw [fz52_prodBi_symm, fz52_prodBi_of_lt hy.1 hyx]
      exact (lt_div_iff₀ hx.1).mpr htx
    · rw [fz52_prodBi_refl]
      exact ht.2
    · have hy_pos : 0 < y := lt_trans hx.1 hxy
      rw [fz52_prodBi_of_lt (le_of_lt hx.1) hxy]
      exact (lt_div_iff₀ hy_pos).mpr hty

theorem fz52_prodBall_isOpen {x t : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1) :
    fz52_IsOpen fz52_prodBi (fz52_ball fz52_prodBi x t) := by
  refine ⟨fun _ hy => hy.1, fun y hy => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := (fz52_mem_prodBall_zero_iff ht).mp hy
    subst hy0
    refine ⟨0, ⟨le_rfl, by norm_num⟩, fun z hz => ?_⟩
    exact (fz52_mem_prodBall_zero_iff ht).mpr
      ((fz52_mem_prodBall_zero_iff ⟨le_rfl, by norm_num⟩).mp hz)
  · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx_pos, hx.2⟩
    rw [fz52_mem_prodBall_pos_iff hxIoc ht] at hy
    rcases hy with ⟨hyI, htx, hty⟩
    have hy_pos : 0 < y := lt_of_le_of_lt (mul_nonneg ht.1 (le_of_lt hx_pos)) htx
    have hyIoc : y ∈ Ioc (0 : ℝ) 1 := ⟨hy_pos, hyI.2⟩
    set r := max ((t * x) / y) ((t * y) / x)
    have hr0 : 0 ≤ r :=
      le_trans (div_nonneg (mul_nonneg ht.1 (le_of_lt hx_pos)) (le_of_lt hy_pos))
        (le_max_left ((t * x) / y) ((t * y) / x))
    have hr1 : r < 1 :=
      max_lt ((div_lt_iff₀ hy_pos).mpr (by linarith [htx]))
        ((div_lt_iff₀ hx_pos).mpr (by linarith [hty]))
    have hr : r ∈ Ico (0 : ℝ) 1 := ⟨hr0, hr1⟩
    refine ⟨r, hr, fun z hz => ?_⟩
    rw [fz52_mem_prodBall_pos_iff hyIoc hr] at hz
    rw [fz52_mem_prodBall_pos_iff hxIoc ht]
    rcases hz with ⟨hzI, hry, hrz⟩
    have h1 : t * x ≤ r * y := (div_le_iff₀ hy_pos).mp (le_max_left ((t * x) / y) ((t * y) / x))
    have h2 : t * y ≤ r * x := (div_le_iff₀ hx_pos).mp (le_max_right ((t * x) / y) ((t * y) / x))
    have h3 : (t * z) * y < x * y := by
      calc (t * z) * y = (t * y) * z := by ring
        _ ≤ (r * x) * z := mul_le_mul_of_nonneg_right h2 hzI.1
        _ = (r * z) * x := by ring
        _ < y * x := mul_lt_mul_of_pos_right hrz hx_pos
        _ = x * y := by ring
    exact ⟨hzI, lt_of_le_of_lt h1 hry, lt_of_mul_lt_mul_right h3 (le_of_lt hy_pos)⟩

theorem fz52_prod_basis_open {U : Set ℝ} (hU : U ∈ fz52_sigma2) :
    fz52_IsOpen fz52_prodBi U := by
  rcases hU with ((⟨b, hb, rfl⟩ | ⟨a, ha, b, hb, _, rfl⟩) | ⟨a, ha, rfl⟩) | h0
  · refine ⟨fun _ hx => ⟨hx.1, le_trans (le_of_lt hx.2) hb.2⟩, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨0, ⟨le_rfl, by norm_num⟩, fun y hy => ?_⟩
      have hy0 : y = 0 := (fz52_mem_prodBall_zero_iff ⟨le_rfl, by norm_num⟩).mp hy
      exact ⟨hy0 ▸ le_rfl, hy0 ▸ hb.1⟩
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx_pos, le_trans (le_of_lt hx.2) hb.2⟩
      have ht : x / b ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hx.1 (le_of_lt hb.1), (div_lt_iff₀ hb.1).mpr (by linarith [hx.2])⟩
      refine ⟨x / b, ht, fun y hy => ?_⟩
      rw [fz52_mem_prodBall_pos_iff hxIoc ht] at hy
      have hxb : x ≤ (x / b) * b := (div_le_iff₀ hb.1).mp le_rfl
      exact ⟨hy.1.1, lt_of_mul_lt_mul_left (lt_of_lt_of_le hy.2.2 hxb) ht.1⟩
  · refine ⟨fun _ hx => ⟨le_trans ha.1 (le_of_lt hx.1), le_trans (le_of_lt hx.2) hb.2⟩,
      fun x hx => ?_⟩
    have hx_pos : 0 < x := lt_of_le_of_lt ha.1 hx.1
    have hb_pos : 0 < b := lt_trans hx_pos hx.2
    have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx_pos, le_trans (le_of_lt hx.2) hb.2⟩
    set t := max (a / x) (x / b)
    have ht0 : 0 ≤ t := le_trans (div_nonneg ha.1 (le_of_lt hx_pos)) (le_max_left (a / x) (x / b))
    have ht1 : t < 1 :=
      max_lt ((div_lt_iff₀ hx_pos).mpr (by linarith [hx.1]))
        ((div_lt_iff₀ hb_pos).mpr (by linarith [hx.2]))
    have ht : t ∈ Ico (0 : ℝ) 1 := ⟨ht0, ht1⟩
    refine ⟨t, ht, fun y hy => ?_⟩
    rw [fz52_mem_prodBall_pos_iff hxIoc ht] at hy
    have hax : a ≤ t * x := (div_le_iff₀ hx_pos).mp (le_max_left (a / x) (x / b))
    have hxb : x ≤ t * b := (div_le_iff₀ hb_pos).mp (le_max_right (a / x) (x / b))
    exact ⟨lt_of_le_of_lt hax hy.2.1, lt_of_mul_lt_mul_left (lt_of_lt_of_le hy.2.2 hxb) ht0⟩
  · refine ⟨fun _ hx => ⟨le_trans ha.1 (le_of_lt hx.1), hx.2⟩, fun x hx => ?_⟩
    have hx_pos : 0 < x := lt_of_le_of_lt ha.1 hx.1
    have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx_pos, hx.2⟩
    have ht : a / x ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg ha.1 (le_of_lt hx_pos), (div_lt_iff₀ hx_pos).mpr (by linarith [hx.1])⟩
    refine ⟨a / x, ht, fun y hy => ?_⟩
    rw [fz52_mem_prodBall_pos_iff hxIoc ht] at hy
    have hax : a ≤ (a / x) * x := (div_le_iff₀ hx_pos).mp le_rfl
    exact ⟨lt_of_le_of_lt hax hy.2.1, hy.1.2⟩
  · rw [mem_singleton_iff] at h0
    subst h0
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨le_rfl, by norm_num⟩
    · rw [mem_singleton_iff] at hx
      subst hx
      refine ⟨0, ⟨le_rfl, by norm_num⟩, fun y hy => ?_⟩
      rw [mem_singleton_iff]
      exact (fz52_mem_prodBall_zero_iff ⟨le_rfl, by norm_num⟩).mp hy

theorem fz52_prod_ball_contains_basis {x t : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ U ∈ fz52_sigma2, x ∈ U ∧ U ⊆ fz52_ball fz52_prodBi x t := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨{(0 : ℝ)}, Or.inr (mem_singleton _), mem_singleton 0, fun y hy => ?_⟩
    exact (fz52_mem_prodBall_zero_iff ht).mpr (mem_singleton_iff.mp hy)
  · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx_pos, hx.2⟩
    by_cases hx1 : x = 1
    · subst hx1
      refine ⟨Ioc t 1, Or.inl (Or.inr ⟨t, ht, rfl⟩), ⟨ht.2, le_rfl⟩, fun y hy => ?_⟩
      rw [fz52_mem_prodBall_pos_iff hxIoc ht]
      exact ⟨⟨le_trans ht.1 (le_of_lt hy.1), hy.2⟩,
        by rw [mul_one]; exact hy.1,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy.2 ht.1) (lt_of_eq_of_lt (mul_one t) ht.2)⟩
    · have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨Ioc (0 : ℝ) 1, Or.inl (Or.inr ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩),
          ⟨hx_pos, hx.2⟩, fun y hy => ?_⟩
        rw [fz52_mem_prodBall_pos_iff hxIoc ht]
        exact ⟨⟨le_of_lt hy.1, hy.2⟩,
          by rw [zero_mul]; exact hy.1,
          by rw [zero_mul]; exact hx_pos⟩
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        set a := t * x
        set b := min 1 (x / t)
        have ha_lt : a < x := lt_of_lt_of_eq (mul_lt_mul_of_pos_right ht.2 hx_pos) (one_mul x)
        have hx_lt_div : x < x / t :=
          (lt_div_iff₀ ht_pos).mpr (lt_of_lt_of_eq (mul_lt_mul_of_pos_left ht.2 hx_pos) (mul_one x))
        have hx_lt : x < b := lt_min hx_lt1 hx_lt_div
        have ha_I : a ∈ fz52_I := ⟨mul_nonneg ht.1 hx.1, le_trans (le_of_lt ha_lt) hx.2⟩
        have hb_I : b ∈ fz52_I := ⟨le_trans hx.1 (le_of_lt hx_lt), min_le_left 1 (x / t)⟩
        refine ⟨Ioo a b, Or.inl (Or.inl (Or.inr ⟨a, ha_I, b, hb_I, lt_trans ha_lt hx_lt, rfl⟩)),
          ⟨ha_lt, hx_lt⟩, fun y hy => ?_⟩
        rw [fz52_mem_prodBall_pos_iff hxIoc ht]
        have hy_lt_div : y < x / t := lt_of_lt_of_le hy.2 (min_le_right 1 (x / t))
        have hty : t * y < x := by
          rw [mul_comm]
          exact (lt_div_iff₀ ht_pos).mp hy_lt_div
        exact ⟨⟨le_trans ha_I.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hb_I.2⟩, hy.1, hty⟩

theorem fz52_prod_ball_mem_contains_basis {x t y : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ fz52_ball fz52_prodBi x t) :
    ∃ U ∈ fz52_sigma2, y ∈ U ∧ U ⊆ fz52_ball fz52_prodBi x t :=
  fz52_ball_mem_contains_basis (fun _ h₁ _ h₂ => fz52_prodBall_isOpen h₁ h₂)
    (fun _ h₁ _ h₂ => fz52_prod_ball_contains_basis h₁ h₂) hx ht hy

theorem fz52_prod_isOpen_iff_sUnion_sigma2 (O : Set ℝ) :
    fz52_IsOpen fz52_prodBi O ↔ ∃ F ⊆ fz52_sigma2, O = ⋃₀ F :=
  fz52_isOpen_iff_sUnion_basis (fun _ hU => fz52_prod_basis_open hU)
    (fun _ hx _ ht => fz52_prod_ball_contains_basis hx ht) O

theorem fz52_prod_topSpace_eq_generateFrom_balls :
    fz52_topSpace fz52_prodBi = TopologicalSpace.generateFrom (fz52_onI (fz52_balls fz52_prodBi)) :=
  fz52_topSpace_eq_generateFrom_balls (fun x _ => fz52_prodBi_refl x)
    (fun _ hx _ ht => fz52_prodBall_isOpen hx ht)

theorem fz52_prod_isTopologicalBasis :
    @TopologicalSpace.IsTopologicalBasis fz52_I (fz52_topSpace fz52_prodBi) (fz52_onI fz52_sigma2) :=
  fz52_isTopologicalBasis_of_directions (fun _ hU => fz52_prod_basis_open hU)
    (fun _ hx _ ht => fz52_prod_ball_contains_basis hx ht)

theorem fz52_godelBi_eq_tnorm (x y : ℝ) :
    fz52_godelBi x y = fz52_godelTNorm (fz52_godelImp x y) (fz52_godelImp y x) :=
  rfl

theorem fz52_godelBi_refl (x : ℝ) : fz52_godelBi x x = 1 := by
  unfold fz52_godelBi fz52_godelImp
  rw [ite_eq_right (lt_irrefl x), min_self]

theorem fz52_godelBi_eq_min_of_ne {x y : ℝ} (hx : x ∈ fz52_I) (hy : y ∈ fz52_I) (hne : x ≠ y) :
    fz52_godelBi x y = min x y := by
  unfold fz52_godelBi fz52_godelImp
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [ite_eq_right (not_lt.mpr (le_of_lt hxy)), ite_eq_left hxy,
        min_eq_right hx.2, min_eq_left (le_of_lt hxy)]
  · exact absurd rfl hne
  · rw [ite_eq_left hyx, ite_eq_right (not_lt.mpr (le_of_lt hyx)),
        min_eq_left hy.2, min_eq_right (le_of_lt hyx)]

theorem fz52_godelBall_eq_singleton {x t : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1)
    (hxt : x ≤ t) : fz52_ball fz52_godelBi x t = {x} := by
  ext y
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hy, hS⟩
    by_contra hyx
    rw [fz52_godelBi_eq_min_of_ne hx hy (Ne.symm hyx)] at hS
    linarith [min_le_left x y]
  · rintro rfl
    refine ⟨hx, ?_⟩
    rw [fz52_godelBi_refl]
    exact ht.2

theorem fz52_godelBall_eq_Ioc {x t : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1)
    (htx : t < x) : fz52_ball fz52_godelBi x t = Ioc t 1 := by
  ext y
  constructor
  · rintro ⟨hy, hS⟩
    refine ⟨?_, hy.2⟩
    by_cases hyx : x = y
    · subst hyx
      exact htx
    · rw [fz52_godelBi_eq_min_of_ne hx hy hyx] at hS
      exact lt_of_lt_of_le hS (min_le_right x y)
  · intro hy
    have hyI : y ∈ fz52_I := ⟨le_trans ht.1 (le_of_lt hy.1), hy.2⟩
    refine ⟨hyI, ?_⟩
    by_cases hyx : x = y
    · subst hyx
      rw [fz52_godelBi_refl]
      exact ht.2
    · rw [fz52_godelBi_eq_min_of_ne hx hyI hyx]
      exact lt_min htx hy.1

theorem fz52_godel_basis_open {U : Set ℝ} (hU : U ∈ fz52_sigma3) :
    fz52_IsOpen fz52_godelBi U := by
  rcases hU with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have haI : a ∈ fz52_I := ⟨ha.1, le_of_lt ha.2⟩
    refine ⟨fun _ hx => (mem_singleton_iff.mp hx) ▸ haI, fun x hx => ?_⟩
    rw [mem_singleton_iff] at hx
    subst x
    refine ⟨a, ha, ?_⟩
    rw [fz52_godelBall_eq_singleton haI ha le_rfl]
  · refine ⟨fun _ hx => ⟨le_trans ha.1 (le_of_lt hx.1), hx.2⟩, fun x hx => ?_⟩
    have hxI : x ∈ fz52_I := ⟨le_trans ha.1 (le_of_lt hx.1), hx.2⟩
    refine ⟨a, ha, ?_⟩
    rw [fz52_godelBall_eq_Ioc hxI ha hx.1]

theorem fz52_godel_ball_contains_basis {x t : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ U ∈ fz52_sigma3, x ∈ U ∧ U ⊆ fz52_ball fz52_godelBi x t := by
  by_cases hxt : x ≤ t
  · have hx_Ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_lt hxt ht.2⟩
    refine ⟨{x}, Or.inl ⟨x, hx_Ico, rfl⟩, mem_singleton x, ?_⟩
    rw [fz52_godelBall_eq_singleton hx ht hxt]
  · have htx : t < x := not_le.mp hxt
    refine ⟨Ioc t 1, Or.inr ⟨t, ht, rfl⟩, ⟨htx, hx.2⟩, ?_⟩
    rw [fz52_godelBall_eq_Ioc hx ht htx]

theorem fz52_godelBall_isOpen {x t : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1) :
    fz52_IsOpen fz52_godelBi (fz52_ball fz52_godelBi x t) := by
  by_cases hxt : x ≤ t
  · rw [fz52_godelBall_eq_singleton hx ht hxt]
    exact fz52_godel_basis_open (Or.inl ⟨x, ⟨hx.1, lt_of_le_of_lt hxt ht.2⟩, rfl⟩)
  · rw [fz52_godelBall_eq_Ioc hx ht (not_le.mp hxt)]
    exact fz52_godel_basis_open (Or.inr ⟨t, ht, rfl⟩)

theorem fz52_godel_ball_mem_contains_basis {x t y : ℝ} (hx : x ∈ fz52_I) (ht : t ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ fz52_ball fz52_godelBi x t) :
    ∃ U ∈ fz52_sigma3, y ∈ U ∧ U ⊆ fz52_ball fz52_godelBi x t :=
  fz52_ball_mem_contains_basis (fun _ h₁ _ h₂ => fz52_godelBall_isOpen h₁ h₂)
    (fun _ h₁ _ h₂ => fz52_godel_ball_contains_basis h₁ h₂) hx ht hy

theorem fz52_godel_isOpen_iff_sUnion_sigma3 (O : Set ℝ) :
    fz52_IsOpen fz52_godelBi O ↔ ∃ F ⊆ fz52_sigma3, O = ⋃₀ F :=
  fz52_isOpen_iff_sUnion_basis (fun _ hU => fz52_godel_basis_open hU)
    (fun _ hx _ ht => fz52_godel_ball_contains_basis hx ht) O

theorem fz52_godel_topSpace_eq_generateFrom_balls :
    fz52_topSpace fz52_godelBi =
      TopologicalSpace.generateFrom (fz52_onI (fz52_balls fz52_godelBi)) :=
  fz52_topSpace_eq_generateFrom_balls (fun x _ => fz52_godelBi_refl x)
    (fun _ hx _ ht => fz52_godelBall_isOpen hx ht)

theorem fz52_godel_isTopologicalBasis :
    @TopologicalSpace.IsTopologicalBasis fz52_I (fz52_topSpace fz52_godelBi)
      (fz52_onI fz52_sigma3) :=
  fz52_isTopologicalBasis_of_directions (fun _ hU => fz52_godel_basis_open hU)
    (fun _ hx _ ht => fz52_godel_ball_contains_basis hx ht)

theorem inducedTopology52 (r : Res U52) (F : ℝ → ℝ → ℝ)
    (h : ∀ x y : U52, (bImp52 r x y).val = F x.val y.val) :
    ballTop52 (bImp52 r) = fz52_topSpace F := by
  apply TopologicalSpace.ext
  funext A
  apply propext
  constructor
  · intro o
    refine ⟨?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact x.property
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht,l⟩ := o x hx
      refine ⟨t.val,⟨t.property.1,ht⟩,?_⟩
      rintro y ⟨hy,q⟩
      let z : U52 := ⟨y,hy⟩
      refine ⟨z,l ?_,rfl⟩
      change t.val < (bImp52 r x z).val
      erw [h x z]
      exact q
  · intro o x hx
    obtain ⟨t,ht,l⟩ := o.2 x.val ⟨x,hx,rfl⟩
    refine ⟨⟨t,ht.1,ht.2.le⟩,ht.2,?_⟩
    intro y hy
    change t < (bImp52 r x y).val at hy
    rw [h] at hy
    obtain ⟨z,hz,eq⟩ := l ⟨y.property,hy⟩
    exact (Subtype.ext eq : z = y) ▸ hz

def claim_20 : Prop :=
    @TopologicalSpace.IsTopologicalBasis U52 (ballTop52 (bImp52 lukRes52)) (fz52_onI fz52_sigma1) ∧
    @TopologicalSpace.IsTopologicalBasis U52 (ballTop52 (bImp52 prRes)) (fz52_onI fz52_sigma2) ∧
    @TopologicalSpace.IsTopologicalBasis U52 (ballTop52 (bImp52 gdRes)) (fz52_onI fz52_sigma3)

theorem prove_claim_20 : claim_20 := by
  unfold claim_20
  have l (x y : U52) : (bImp52 lukRes52 x y).val = fz52_lukBi x.val y.val := by
    change min (lukRes52.imp x y).val (lukRes52.imp y x).val = _
    rw [(prove_claim_14.1 x y).2.1,(prove_claim_14.1 y x).2.1]
    rfl
  have p (x y : U52) : (bImp52 prRes x y).val = fz52_prodBi x.val y.val := by
    change min (prRes.imp x y).val (prRes.imp y x).val = _
    rw [(prove_claim_14.1 x y).2.2.2.2.2.1,(prove_claim_14.1 y x).2.2.2.2.2.1]
    unfold fz52_prodBi fz52_prodImp
    simp only [← not_le,Subtype.coe_le_coe,ite_not]
  have g (x y : U52) : (bImp52 gdRes x y).val = fz52_godelBi x.val y.val := by
    change min (gdRes.imp x y).val (gdRes.imp y x).val = _
    rw [(prove_claim_14.1 x y).2.2.2.1,(prove_claim_14.1 y x).2.2.2.1]
    simp only [fz52_godelBi,fz52_godelImp,← not_le,Subtype.coe_le_coe,ite_not]
    split_ifs <;> rfl
  rw [inducedTopology52 _ _ l,inducedTopology52 _ _ p,inducedTopology52 _ _ g]
  exact ⟨fz52_luk_isTopologicalBasis,fz52_prod_isTopologicalBasis,fz52_godel_isTopologicalBasis⟩

noncomputable def eu52 (n : ℕ) : FN52 := ⟨ex52_u n,ex52_isFuzzyNumber n⟩

noncomputable def expSeq52 (i : ℕ) := eu52 (i+1)

def claim_21 : Prop :=
  (∀ n, fp52_IsFuzzyNumber (ex52_u n) ∧
    fp52_levelZero (ex52_u n) = Set.Icc (-(n:ℝ)) 0) ∧
  (∀ n m : ℕ, n ≤ m → ∀ x : ℝ, ex52_u m x - ex52_u n x =
    if x ∈ Set.Ico (-(m:ℝ)) (-(n:ℝ)) then Real.exp x else 0) ∧
  ∀ m n : ℕ, m ≠ n →
    conv52_supDist (ex52_u m) (ex52_u n) = Real.exp (-((min m n:ℕ):ℝ)) ∧
    (S52 lukRes52 (eu52 m) (eu52 n)).val = 1 - Real.exp (-((min m n:ℕ):ℝ))

theorem prove_claim_21 : claim_21 := by
  refine ⟨fun n => ⟨ex52_isFuzzyNumber n,ex52_u_levelZero n⟩, ?_, ?_⟩
  · intro n m h x
    rw [ex52_u_sub_eq h x]
    split_ifs <;> rfl
  · intro m n h
    have h1 : conv52_supDist (eu52 m).val (eu52 n).val =
        Real.exp (-((min m n:ℕ):ℝ)) := ex52_iSup_abs_sub_of_ne h
    exact ⟨h1, ((prove_claim_14.2 _ _).1).trans (congrArg (fun q => 1-q) h1)⟩

def claim_22 : Prop := ∀ m n : ℕ, 0 < n → n ≤ m →
    conv52_supDist (ex52_u m) (ex52_u n) = Real.exp (-(n:ℝ))

theorem refute_claim_22 : ¬claim_22 := by
  intro h
  have z := (ex52_iSup_abs_sub_self 1).symm.trans (h 1 1 (by decide) le_rfl)
  exact (Real.exp_pos _).ne z

def claim_23 : Prop := ∀ m k : ℕ, 0 < m → 0 < k →
    (S52 lukRes52 (eu52 m) (eu52 k)).val = 1 - Real.exp (-((min m k:ℕ):ℝ))

theorem refute_claim_23 : ¬claim_23 := by
  intro h
  have t := h 1 1 (by decide) (by decide)
  rw [(prove_claim_3 lukRes52).2.1.1,exr_unit_top_eq_one,exr_one_val,min_self] at t
  exact (sub_lt_self 1 (Real.exp_pos _)).ne t.symm

theorem exp_tail52 (n : ℕ) :
    (⨅ j : Set.Ici n, ⨅ k : Set.Ici n, S52 lukRes52 (eu52 j.val) (eu52 k.val)).val =
      1 - Real.exp (-(n:ℝ)) := by
  let v := S52 lukRes52 (eu52 n) (eu52 (n+1))
  have hv : v.val = 1 - Real.exp (-(n:ℝ)) := by
    have hn : n ≠ n + 1 := by omega
    simpa only [min_eq_left (Nat.le_succ n)] using (prove_claim_21.2.2 n (n+1) hn).2
  rw [← hv]
  apply congrArg Subtype.val
  apply le_antisymm
  · exact iInf₂_le_of_le (⟨n,Set.self_mem_Ici⟩ : Set.Ici n) (⟨n+1,Nat.le_succ n⟩ : Set.Ici n) le_rfl
  · apply le_iInf
    intro j
    apply le_iInf
    intro k
    by_cases h : j.val = k.val
    · rw [h,(prove_claim_3 lukRes52).2.1.1]
      exact le_top
    · rw [← Subtype.coe_le_coe,hv,(prove_claim_21.2.2 j.val k.val h).2]
      have a : n ≤ min j.val k.val := le_min j.property k.property
      exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr a))) 1

def claim_24 : Prop :=
  (∀ n : ℕ, 0 < n →
    (⨅ j : Set.Ici n, ⨅ k : Set.Ici n, S52 lukRes52 (eu52 j.val) (eu52 k.val)).val =
      1 - Real.exp (-(n:ℝ))) ∧
  Tendsto (fun n : ℕ => 1 - Real.exp (-(n:ℝ))) atTop (𝓝 1) ∧
  CauchyNet (S52 lukRes52) expSeq52 ∧ CauchyNet (P52 lukRes52) expSeq52

theorem prove_claim_24 : claim_24 := by
  have ht : Tendsto (fun n : ℕ => 1 - Real.exp (-(n:ℝ))) atTop (𝓝 1) := by
    have t : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
      by
        have z : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot := by
          apply tendsto_atBot.mpr
          intro a
          filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-a))] with n hn
          change -a ≤ (n:ℝ) at hn
          linarith
        exact Real.tendsto_exp_atBot.comp z
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub t
  have hc : CauchyNet (S52 lukRes52) expSeq52 := by
    rw [cauTest52]
    intro a ha
    have h1 : a.val < 1 := ha
    obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds h1))
    refine ⟨n, fun j hj k hk => ?_⟩
    have hn' : a.val < 1 - Real.exp (-(n:ℝ)) := hn n le_rfl
    rw [← exp_tail52] at hn'
    apply (Subtype.coe_lt_coe.mp hn').trans_le
    exact iInf₂_le_of_le (⟨j+1,by exact show n ≤ j+1 by omega⟩ : Set.Ici n)
      (⟨k+1,by exact show n ≤ k+1 by omega⟩ : Set.Ici n) le_rfl
  exact ⟨fun n _ => exp_tail52 n,ht,hc,(cauSym52 (P52 lukRes52) expSeq52).mp hc⟩

theorem yoneda_complete52 {A : Type} {h : A → A → U52} {r : Res U52} (H : Enr52 r h)
    (hy : Yoneda52 h) : Complete52 h := by
  intro D _ _ _ x hx
  obtain ⟨a,ha⟩ := hy D x (fzlim_cauchy_to_forwardCauchy hx)
  exact ⟨a,(prove_claim_8 A D r h H x hx a).mp ha⟩

def claim_25 : Prop :=
  (¬∃ a, BiLimit (P52 lukRes52) expSeq52 a) ∧
  (¬Complete52 (P52 lukRes52)) ∧ (¬Yoneda52 (P52 lukRes52))

theorem prove_claim_25 : claim_25 := by
  have H := restrict52 (prove_claim_3 lukRes52).1
  have z : ¬∃ a, BiLimit (P52 lukRes52) expSeq52 a := by
    rintro ⟨v,hv⟩
    have ht := (prove_claim_15 ℕ expSeq52 v).1.mp ((bi_sym52 H expSeq52 v).mp hv)
    exact ex52_no_fuzzyNumber_tendsto ⟨v.val,v.property,fun x =>
      (tendsto_add_atTop_iff_nat (f:=fun j => ex52_u j x) 1).mp (ht.tendsto_at x)⟩
  have hn : ¬ Complete52 (P52 lukRes52) := fun c => z (c ℕ expSeq52 prove_claim_24.2.2.2)
  exact ⟨z,hn,fun h => hn (yoneda_complete52 H h)⟩

noncomputable def edge52 (n : ℕ) := 1 - 1 / ((n:ℝ) + 1)

theorem edge52_pos (n : ℕ) : 0 ≤ edge52 n := (theta52 n).property.1

theorem edge52_inc : StrictMono edge52 := by
  intro m n h
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < (m:ℝ) + 1)
    (add_lt_add_left (Nat.cast_lt.mpr h) 1)) 1

noncomputable def step52 (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0:ℝ) (edge52 n) then 1 else 0

theorem step52_one (n : ℕ) (x : ℝ) : step52 n x = 1 ↔ x ∈ Set.Icc 0 (edge52 n) := by
  simp [step52]

theorem step52_zero (n : ℕ) : step52 n 0 = 1 :=
  (step52_one n 0).mpr ⟨le_rfl,edge52_pos n⟩

theorem step52_cut (n : ℕ) : fp52_levelZero (step52 n) = Set.Icc 0 (edge52 n) := by
  unfold fp52_levelZero
  have he : {x | 0 < step52 n x} = Set.Icc (0:ℝ) (edge52 n) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0:ℝ) (edge52 n)
    · rw [Set.mem_ofPred_eq,step52,ite_eq_left hx]; exact iff_of_true zero_lt_one hx
    · rw [Set.mem_ofPred_eq,step52,ite_eq_right hx]; exact iff_of_false (lt_irrefl _) hx
  rw [he,isClosed_Icc.closure_eq]

theorem step52_fn (n : ℕ) : fp52_IsFuzzyNumber (step52 n) := by
  have h (x : ℝ) : 0 ≤ step52 n x ∧ step52 n x ≤ 1 := by
    unfold step52
    split_ifs <;> simp
  refine ⟨h,⟨0,step52_zero n⟩, ?_, ?_, ?_⟩
  · intro x y a ha ha'
    by_cases hx : x ∈ Set.Icc (0:ℝ) (edge52 n)
    · by_cases hy : y ∈ Set.Icc (0:ℝ) (edge52 n)
      · have z : a*x+(1-a)*y ∈ Set.Icc 0 (edge52 n) := by
          simpa only [smul_eq_mul] using
            (convex_Icc (0:ℝ) (edge52 n)) hx hy ha (sub_nonneg.mpr ha') (by ring)
        rw [(step52_one _ _).mpr z]
        exact (min_le_left _ _).trans (h x).2
      · exact (min_le_right _ _).trans (by rw [show step52 n y = 0 from ite_eq_right hy];exact (h _).1)
    · exact (min_le_left _ _).trans (by rw [show step52 n x = 0 from ite_eq_right hx];exact (h _).1)
  · intro a
    by_cases h0 : a ≤ 0
    · have he : {x | a ≤ step52 n x} = Set.univ := Set.eq_univ_of_forall fun x => h0.trans (h x).1
      rw [he]
      exact isClosed_univ
    by_cases h1 : a ≤ 1
    · have he : {x | a ≤ step52 n x} = Set.Icc (0:ℝ) (edge52 n) := by
        ext x
        change (a ≤ step52 n x) ↔ _
        by_cases hx : x ∈ Set.Icc (0:ℝ) (edge52 n)
        · rw [step52,ite_eq_left hx]; exact iff_of_true h1 hx
        · rw [step52,ite_eq_right hx]; exact iff_of_false h0 hx
      rw [he]
      exact isClosed_Icc
    · have he : {x | a ≤ step52 n x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => h1 ((show a ≤ step52 n x from hx).trans (h x).2)
      rw [he]
      exact isClosed_empty
  · rw [step52_cut]
    exact isCompact_Icc

noncomputable def st52 (n : ℕ) : FN52 := ⟨step52 n,step52_fn n⟩

theorem st52_peak (n : ℕ) : peak52 (st52 n) = 0 := by
  change sInf (fp52_levelSet (step52 n) 1) = 0
  have z : 0 ∈ fp52_levelSet (step52 n) 1 := (step52_zero n).ge
  have hge (a) (ha : a ∈ fp52_levelSet (step52 n) 1) : 0 ≤ a :=
    ((step52_one n a).mp (le_antisymm ((step52_fn n).mem_Icc a).2 ha)).1
  exact le_antisymm (csInf_le ⟨0,hge⟩ z) (le_csInf ⟨0,z⟩ hge)

theorem st52_lr (n : ℕ) (x : ℝ) :
    fzbi_uLeft (val52 (st52 n)) (peak52 (st52 n)) x = (if 0 ≤ x then ⊤ else ⊥) ∧
    fzbi_uRight (val52 (st52 n)) (peak52 (st52 n)) x = (if x ≤ edge52 n then ⊤ else ⊥) := by
  rw [st52_peak]
  have he : val52 (st52 n) x = (if x ∈ Set.Icc 0 (edge52 n) then ⊤ else ⊥) := by
    apply Subtype.ext
    change step52 n x = _
    unfold step52
    split_ifs <;> rfl
  have h0 := edge52_pos n
  unfold fzbi_uLeft fzbi_uRight
  rw [he]
  simp only [Set.mem_Icc]
  split_ifs <;> first | exact ⟨rfl,rfl⟩ | grind

theorem st52_val (r : Res U52) (j k : ℕ) :
    P52 r (st52 j) (st52 k) = if j ≤ k then ⊤ else ⊥ := by
  unfold P52 fzbi_P
  simp_rw [(st52_lr _ _).1,(st52_lr _ _).2]
  split_ifs with h
  · rw [iInf_eq_top]
    intro x
    rw [(res_top r _ _).mpr le_rfl,top_inf_eq,res_top]
    have h' := edge52_inc.monotone h
    split_ifs <;> first | exact le_rfl | exact bot_le | exfalso; linarith
  · have hlt := edge52_inc (lt_of_not_ge h)
    apply le_bot_iff.mp
    apply iInf_le_of_le (edge52 j)
    apply inf_le_of_right_le
    rw [ite_eq_left le_rfl,ite_eq_right hlt.not_ge,res_unit]

def claim_26 : Prop :=
  (∀ n : ℕ, fp52_IsFuzzyNumber (step52 n) ∧
    fp52_levelZero (step52 n) = Set.Icc 0 (edge52 n) ∧
    ∀ x, fzbi_uLeft (val52 (st52 n)) (peak52 (st52 n)) x = (if 0 ≤ x then ⊤ else ⊥) ∧
    fzbi_uRight (val52 (st52 n)) (peak52 (st52 n)) x = (if x ≤ edge52 n then ⊤ else ⊥)) ∧
  ∀ r : Res U52, (∀ j k : ℕ, P52 r (st52 j) (st52 k) = if j ≤ k then ⊤ else ⊥) ∧
    ForwardCauchyNet (P52 r) st52 ∧
    (⨆ i : ℕ, ⨅ j : Set.Ici i, ⨅ k : Set.Ici i, P52 r (st52 j.val) (st52 k.val)) = ⊥ ∧
    ¬CauchyNet (P52 r) st52

theorem prove_claim_26 : claim_26 := by
  refine ⟨fun n => ⟨step52_fn n,step52_cut n,st52_lr n⟩,fun r => ⟨st52_val r,?_,?_⟩⟩
  · apply eq_top_iff.mpr
    apply le_iSup_of_le 0
    refine le_iInf fun j => le_iInf fun k => ?_
    rw [st52_val,ite_eq_left (show j.val ≤ k.val from k.property)]
  · have z : (⨆ i : ℕ, ⨅ j : Set.Ici i, ⨅ k : Set.Ici i, P52 r (st52 j.val) (st52 k.val)) = ⊥ := by
      apply le_bot_iff.mp
      refine iSup_le fun i => iInf₂_le_of_le (⟨i+1,Nat.le_succ i⟩ : Set.Ici i)
        (⟨i,Set.self_mem_Ici⟩ : Set.Ici i) ?_
      change P52 r (st52 (i+1)) (st52 i) ≤ ⊥
      rw [st52_val,ite_eq_right (by omega : ¬i+1 ≤ i)]
    exact ⟨z,fun h => bot_ne_top (z.symm.trans h)⟩

def claim_27 : Prop := ∀ r : Res U52, ¬ Smyth52 (P52 r)

theorem prove_claim_27 : claim_27 := by
  intro r hs
  have h := (prove_claim_26.2 r).2
  exact h.2.2 (sm_implies52 (restrict52 (prove_claim_3 r).1) hs ℕ st52 h.1)

def claim_28 : Prop := ∀ (D X : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] [Nonempty X],
  (∀ (Y : Type) [MetricSpace Y] (f : D → X → Y) (u : X → Y),
    ((∀ x, Tendsto (fun i => f i x) atTop (𝓝 (u x))) ↔
      ∀ x, ∀ ε : ℝ, 0 < ε → ∃ i, ∀ j, i ≤ j → dist (f j x) (u x) < ε) ∧
    (TendstoUniformly f u atTop ↔
      ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x j, i ≤ j → dist (f j x) (u x) < ε)) ∧
  (∀ (f : D → X → ℝ) (u : X → ℝ), (∀ i x, f i x ∈ Set.Icc (0:ℝ) 1) →
    (∀ x, u x ∈ Set.Icc (0:ℝ) 1) →
    (TendstoUniformly f u atTop ↔ Tendsto (fun i => ⨆ x, |f i x - u x|) atTop (𝓝 0)))

theorem prove_claim_28 : claim_28 := by
  intro D X _ _ _ _
  constructor
  · intro Y _ f u
    constructor
    · simp only [Metric.tendsto_nhds,conv52_eventually_atTop]
    · rw [Metric.tendstoUniformly_iff]
      constructor
      · intro h ε p
        obtain ⟨i,hi⟩ := conv52_eventually_atTop.mp (h ε p)
        exact ⟨i,fun x j hj => by rw [dist_comm]; exact hi j hj x⟩
      · intro h ε p
        obtain ⟨i,hi⟩ := h ε p
        exact conv52_eventually_atTop.mpr ⟨i,fun j hj x => by rw [dist_comm]; exact hi x j hj⟩
  · intro f u hf hu
    have z := (conv52_luk_tendstoUniformly_iff u f hu hf).symm.trans
      (conv52_luk_tendsto_iff_supDist_tendsto_zero u f hu hf)
    simpa only [conv52_supDist,abs_sub_comm (u _) (f _ _)] using z

noncomputable def dist52 (r : Res U52) (u v : FN52) : ℝ := 1 - (S52 r u v).val

theorem dist52_luk (u v : FN52) : dist52 lukRes52 u v = conv52_dLuk u.val v.val := by
  rw [dist52,(prove_claim_14.2 u v).1,sub_sub_cancel]
  exact (conv52_dLuk_eq_supDist _ _ u.property.mem_Icc v.property.mem_Icc).symm

def claim_29 : Prop :=
  (∀ r : Res U52,
    (∀ u : FN52, S52 r u u = ⊤ ∧ (S52 r u u).val ≠ 0) ∧
    (∀ u v, dist52 r u v ∈ Set.Icc (0:ℝ) 1 ∧ dist52 r u v = dist52 r v u ∧
      (dist52 r u v = 0 ↔ u = v)) ∧
    (∃ u v, dist52 r u v = 1)) ∧
  (∀ u v, dist52 lukRes52 u v = ⨆ x, |u.val x - v.val x|) ∧
  ∀ u v w, dist52 lukRes52 u w ≤ dist52 lukRes52 u v + dist52 lukRes52 v w

theorem prove_claim_29 : claim_29 := by
  refine ⟨fun r => ⟨?_,?_,?_⟩,?_,?_⟩
  · intro u
    rw [(prove_claim_3 r).2.1.1]
    exact ⟨rfl,one_ne_zero⟩
  · intro u v
    have h := (S52 r u v).property
    refine ⟨?_,?_,?_⟩
    · change 0 ≤ 1 - (S52 r u v).val ∧ 1 - (S52 r u v).val ≤ 1
      exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    · rw [dist52,dist52,(prove_claim_3 r).2.2.1]
    · constructor
      · intro z
        apply (prove_claim_3 r).2.2.2
        exact Subtype.ext (sub_eq_zero.mp z).symm
      · rintro rfl
        rw [dist52,(prove_claim_3 r).2.1.1]
        exact sub_self _
  · refine ⟨st52 1,st52 0,?_⟩
    rw [dist52,S52,st52_val,ite_eq_right (by decide : ¬1 ≤ (0:ℕ)),bot_inf_eq]
    exact sub_zero _
  · intro u v
    rw [dist52_luk]
    exact conv52_dLuk_eq_supDist _ _ u.property.mem_Icc v.property.mem_Icc
  · intro u v w
    rw [dist52_luk,dist52_luk,dist52_luk]
    exact conv52_dLuk_triangle _ _ _ u.property.mem_Icc v.property.mem_Icc w.property.mem_Icc

noncomputable def l52 (u : FN52) := fzbi_uLeft (val52 u) (peak52 u)
noncomputable def r52 (u : FN52) := fzbi_uRight (val52 u) (peak52 u)

theorem l52_coe (u : FN52) (x : ℝ) : (l52 u x).val = fp52_uLeft u.val x := by
  unfold l52 fzbi_uLeft fp52_uLeft fp52_uLeftAt peak52
  split_ifs <;> rfl

theorem r52_coe (u : FN52) (x : ℝ) : (r52 u x).val = fp52_uRight u.val x := by
  unfold r52 fzbi_uRight fp52_uRight fp52_uRightAt peak52
  split_ifs <;> rfl

def claim_30 : Prop := ∀ u : FN52,
  (∀ a : ℝ, 0 < a → a ≤ 1 →
    (fp52_levelSet u.val a).Nonempty ∧ IsCompact (fp52_levelSet u.val a) ∧
    fp52_levelSet u.val a = Set.Icc (fp52_levelLeft u.val a) (fp52_levelRight u.val a) ∧
    fp52_levelSet u.val a = {x | a ≤ (l52 u x).val} ∩ {x | a ≤ (r52 u x).val}) ∧
  fp52_levelZero u.val = Set.Icc (fp52_zeroLeft u.val) (fp52_zeroRight u.val) ∧
  (∀ M, fp52_IsBoundedFuzzyNumber M u.val ↔
    -M ≤ fp52_zeroLeft u.val ∧ fp52_zeroRight u.val ≤ M)

theorem prove_claim_30 : claim_30 := by
  intro u
  refine ⟨?_,fp52_levelZero_eq_Icc u.property,fun _ => fp52_isBoundedFuzzyNumber_iff u.property⟩
  intro a ha hb
  refine ⟨fp52_levelSet_nonempty u.property hb,fp52_levelSet_isCompact u.property ha,
    fp52_levelSet_eq_Icc u.property ha hb,?_⟩
  simp only [l52_coe,r52_coe]
  exact fp52_levelSet_eq_inter_uLeft_uRight u.property a

open Filter Topology

theorem ltN_nonneg (x : ↥unitInterval) : (0 : ℝ) ≤ (x : ℝ) :=
  (x.2 : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1).1

theorem ltN_le_one_real (x : ↥unitInterval) : (x : ℝ) ≤ 1 :=
  (x.2 : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1).2

theorem ltN_coe_one : ((1 : ↥unitInterval) : ℝ) = 1 := by
  simp

theorem ltN_coe_zero : ((0 : ↥unitInterval) : ℝ) = 0 := by
  simp

theorem ltN_top_eq_one : (⊤ : ↥unitInterval) = 1 :=
  le_antisymm (Subtype.coe_le_coe.mp (by rw [ltN_coe_one]; exact ltN_le_one_real ⊤)) le_top

theorem ltN_bot_eq_zero : (⊥ : ↥unitInterval) = 0 :=
  le_antisymm bot_le (Subtype.coe_le_coe.mp (by rw [ltN_coe_zero]; exact ltN_nonneg ⊥))

theorem ltN_isLUB_val {S : Set ↥unitInterval} {a : ↥unitInterval}
    (ha : IsLUB S a) (hS : S.Nonempty) :
    IsLUB (Subtype.val '' S) (a : ℝ) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact Subtype.coe_le_coe.mpr (ha.1 hx)
  · intro c hc
    by_cases h1 : (1 : ℝ) ≤ c
    · exact le_trans (ltN_le_one_real a) h1
    · have hc1 : c ≤ 1 := le_of_lt (not_le.mp h1)
      rcases hS with ⟨x₀, hx₀⟩
      have hc0 : (0 : ℝ) ≤ c := le_trans (ltN_nonneg x₀) (hc ⟨x₀, hx₀, rfl⟩)
      have hmem : c ∈ unitInterval := ⟨hc0, hc1⟩
      have hub : (⟨c, hmem⟩ : ↥unitInterval) ∈ upperBounds S := by
        intro x hx
        exact Subtype.coe_le_coe.mp (hc ⟨x, hx, rfl⟩)
      exact Subtype.coe_le_coe.mpr (ha.2 hub)

theorem ltN_mem_closure_of_isLUB {S : Set ↥unitInterval} {a : ↥unitInterval}
    (ha : IsLUB S a) (hS : S.Nonempty) :
    a ∈ closure S := by
  have hcl : (a : ℝ) ∈ closure (Subtype.val '' S) :=
    (ltN_isLUB_val ha hS).mem_closure (hS.image Subtype.val)
  rw [mem_closure_iff]
  intro o ho hao
  have ho' : ∃ t : Set ℝ, IsOpen t ∧ Subtype.val ⁻¹' t = o := isOpen_induced_iff.mp ho
  rcases ho' with ⟨t, ht, rfl⟩
  rcases mem_closure_iff.mp hcl t ht hao with ⟨y, hyt, x, hxS, rfl⟩
  exact ⟨x, hyt, hxS⟩

theorem ltN_map_sSup_of_leftContinuous
    (f : ↥unitInterval → ↥unitInterval)
    (hf : Monotone f)
    (hlc : ∀ a, ContinuousWithinAt f (Set.Iic a) a)
    (S : Set ↥unitInterval) (hS : S.Nonempty) :
    f (sSup S) = sSup (f '' S) := by
  apply le_antisymm
  · have hsub : S ⊆ Set.Iic (sSup S) := fun x hx => le_sSup hx
    have hcl : sSup S ∈ closure S := ltN_mem_closure_of_isLUB (isLUB_sSup S) hS
    have : Filter.NeBot (nhdsWithin (sSup S) S) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htend : Filter.Tendsto (fun x => (f x : ℝ)) (nhdsWithin (sSup S) S)
        (nhds (f (sSup S) : ℝ)) :=
      (continuous_subtype_val.tendsto (f (sSup S))).comp ((hlc (sSup S)).mono hsub)
    have hev : Filter.Eventually (fun x => (f x : ℝ) ≤ ((sSup (f '' S) : ↥unitInterval) : ℝ))
        (nhdsWithin (sSup S) S) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (show f x ≤ sSup (f '' S) from le_sSup ⟨x,hx,rfl⟩)
    exact Subtype.coe_le_coe.mp (le_of_tendsto htend hev)
  · apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact hf (le_sSup hx)

theorem ltN_map_iSup_of_leftContinuous
    (f : ↥unitInterval → ↥unitInterval)
    (hf : Monotone f)
    (hlc : ∀ a, ContinuousWithinAt f (Set.Iic a) a)
    {ι : Type} [Nonempty ι] (g : ι → ↥unitInterval) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  calc
    f (⨆ i, g i) = f (sSup (Set.range g)) := by rw [sSup_range]
    _ = sSup (f '' Set.range g) :=
      ltN_map_sSup_of_leftContinuous f hf hlc (Set.range g) (Set.range_nonempty g)
    _ = sSup (Set.range (fun i => f (g i))) := by rw [← Set.range_comp]; rfl
    _ = ⨆ i, f (g i) := sSup_range

theorem ltN_iSup_Iio (a : ↥unitInterval) :
    (⨆ x : ↥(Set.Iio a), x.1) = a := by
  apply le_antisymm
  · exact iSup_le fun x => le_of_lt x.2
  · set s : ↥unitInterval := ⨆ x : ↥(Set.Iio a), x.1
    by_contra hlt
    have hsa : (s : ℝ) < (a : ℝ) := Subtype.coe_lt_coe.mpr (not_le.mp hlt)
    have hm0 : (0 : ℝ) ≤ ((s : ℝ) + (a : ℝ)) / 2 := by
      have hs0 := ltN_nonneg s
      have ha0 := ltN_nonneg a
      linarith
    have hm1 : ((s : ℝ) + (a : ℝ)) / 2 ≤ 1 := by
      have hs1 := ltN_le_one_real s
      have ha1 := ltN_le_one_real a
      linarith
    let m : ↥unitInterval := ⟨((s : ℝ) + (a : ℝ)) / 2, hm0, hm1⟩
    have hsm : s < m :=
      Subtype.coe_lt_coe.mp (by change (s : ℝ) < ((s : ℝ) + (a : ℝ)) / 2; linarith)
    have hma : m < a :=
      Subtype.coe_lt_coe.mp (by change ((s : ℝ) + (a : ℝ)) / 2 < (a : ℝ); linarith)
    have hms : m ≤ s := le_iSup (fun x : ↥(Set.Iio a) => x.1) ⟨m, hma⟩
    exact lt_irrefl s (lt_of_lt_of_le hsm hms)

theorem ltN_leftContinuous_of_iSup_directed
    (f : ↥unitInterval → ↥unitInterval)
    (hf : Monotone f)
    (hnet : ∀ (ι : Type) [Preorder ι] [Nonempty ι],
      (∀ i j : ι, ∃ k : ι, i ≤ k ∧ j ≤ k) →
      ∀ g : ι → ↥unitInterval, Monotone g → f (⨆ i, g i) = ⨆ i, f (g i)) :
    ∀ a, ContinuousWithinAt f (Set.Iic a) a := by
  intro a
  rw [ContinuousWithinAt, Filter.tendsto_def]
  intro s hs
  by_cases ha0 : a = ⊥
  · have hfa : f a ∈ s := mem_of_mem_nhds hs
    refine Filter.mem_of_superset self_mem_nhdsWithin ?_
    intro t ht
    have hta : t = a := le_antisymm ht (by rw [ha0]; exact bot_le)
    change f t ∈ s
    rw [hta]
    exact hfa
  · have hpos : (⊥ : ↥unitInterval) < a := lt_of_le_of_ne bot_le (Ne.symm ha0)
    have : Nonempty ↥(Set.Iio a) := ⟨⟨⊥, hpos⟩⟩
    have hdir : ∀ i j : ↥(Set.Iio a), ∃ k : ↥(Set.Iio a), i ≤ k ∧ j ≤ k := by
      intro i j
      rcases le_total i j with hij | hji
      · exact ⟨j, hij, le_rfl⟩
      · exact ⟨i, le_rfl, hji⟩
    have hsup : f a = ⨆ x : ↥(Set.Iio a), f x.1 := by
      have h1 := hnet ↥(Set.Iio a) hdir (fun x : ↥(Set.Iio a) => x.1) (fun _ _ h => h)
      rw [ltN_iSup_Iio a] at h1
      exact h1
    rcases mem_nhds_iff.mp hs with ⟨o, hos, ho, hfao⟩
    have ho' : ∃ U : Set ℝ, IsOpen U ∧ Subtype.val ⁻¹' U = o := isOpen_induced_iff.mp ho
    rcases ho' with ⟨U, hU, rfl⟩
    rcases Metric.isOpen_iff.mp hU (f a : ℝ) hfao with ⟨ε, hε, hball⟩
    by_cases hneg : (f a : ℝ) - ε < 0
    · refine Filter.mem_of_superset self_mem_nhdsWithin ?_
      intro t ht
      suffices (f t : ℝ) ∈ Metric.ball (f a : ℝ) ε from hos (hball this)
      rw [Metric.mem_ball, Real.dist_eq]
      have hle : (f t : ℝ) ≤ (f a : ℝ) := Subtype.coe_le_coe.mpr (hf ht)
      have h0 : (0 : ℝ) ≤ (f t : ℝ) := ltN_nonneg (f t)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    · have hb0 : (0 : ℝ) ≤ (f a : ℝ) - ε := not_lt.mp hneg
      have hb1 : (f a : ℝ) - ε ≤ 1 := by
        have := ltN_le_one_real (f a)
        linarith
      let b : ↥unitInterval := ⟨(f a : ℝ) - ε, hb0, hb1⟩
      have hba : b < f a :=
        Subtype.coe_lt_coe.mp (by change (f a : ℝ) - ε < (f a : ℝ); linarith)
      have hex : ∃ x₀ : ↥(Set.Iio a), b < f x₀.1 := by
        by_contra hall
        have hle : f a ≤ b := by
          rw [hsup]
          exact iSup_le fun x => not_lt.mp fun hlt => hall ⟨x, hlt⟩
        exact lt_irrefl b (lt_of_lt_of_le hba hle)
      rcases hex with ⟨x₀, hx₀⟩
      let V : Set ↥unitInterval := Subtype.val ⁻¹' Set.Ioi (x₀.1 : ℝ)
      have hV_open : IsOpen V :=
        continuous_subtype_val.isOpen_preimage (Set.Ioi (x₀.1 : ℝ)) isOpen_Ioi
      have haV : a ∈ V := x₀.property
      have hV_mem : V ∩ Set.Iic a ∈ nhdsWithin a (Set.Iic a) :=
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds haV)) self_mem_nhdsWithin
      refine Filter.mem_of_superset hV_mem ?_
      rintro t ⟨htV, htIic⟩
      suffices (f t : ℝ) ∈ Metric.ball (f a : ℝ) ε from hos (hball this)
      rw [Metric.mem_ball, Real.dist_eq]
      have hxt_lt : (x₀.1 : ℝ) < (t : ℝ) := htV
      have hxt : x₀.1 ≤ t := le_of_lt (Subtype.coe_lt_coe.mp hxt_lt)
      have h1 : b < f t := lt_of_lt_of_le hx₀ (hf hxt)
      have h1' : (f a : ℝ) - ε < (f t : ℝ) := Subtype.coe_lt_coe.mpr h1
      have h2 : (f t : ℝ) ≤ (f a : ℝ) := Subtype.coe_le_coe.mpr (hf htIic)
      rw [abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith

theorem ltN_leftContinuous_iff_iSup_directed
    (f : ↥unitInterval → ↥unitInterval) (hf : Monotone f) :
    (∀ a, ContinuousWithinAt f (Set.Iic a) a) ↔
    (∀ (ι : Type) [Preorder ι] [Nonempty ι],
      (∀ i j : ι, ∃ k : ι, i ≤ k ∧ j ≤ k) →
      ∀ g : ι → ↥unitInterval, Monotone g → f (⨆ i, g i) = ⨆ i, f (g i)) := by
  constructor
  · intro hlc ι _ hne _ g _
    exact @ltN_map_iSup_of_leftContinuous f hf hlc ι hne g
  · exact ltN_leftContinuous_of_iSup_directed f hf

theorem ltN_tnorm_leftContinuous_iff
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d) :
    (∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a) ↔
    (∀ x (ι : Type) [Preorder ι] [Nonempty ι],
      (∀ i j : ι, ∃ k : ι, i ≤ k ∧ j ≤ k) →
      ∀ g : ι → ↥unitInterval, Monotone g → u (⨆ i, g i) x = ⨆ i, u (g i) x) := by
  constructor
  · intro hlc x
    exact (ltN_leftContinuous_iff_iSup_directed (fun t => u t x)
      (fun _ _ h => hmono _ _ _ _ h le_rfl)).mp (hlc x)
  · intro hnet x
    exact (ltN_leftContinuous_iff_iSup_directed (fun t => u t x)
      (fun _ _ h => hmono _ _ _ _ h le_rfl)).mpr (hnet x)

theorem ltN_leftContinuous_of_continuous_left
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hcont : ∀ x, Continuous (fun t => u t x)) :
    ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a :=
  fun x _ => (hcont x).continuousWithinAt

theorem ltN_leftContinuous_of_continuous
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hcont : Continuous (fun p : ↥unitInterval × ↥unitInterval => u p.1 p.2)) :
    ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a := by
  refine ltN_leftContinuous_of_continuous_left u fun x => ?_
  have hpair : Continuous (fun t : ↥unitInterval => (t, x)) :=
    continuous_id.prodMk continuous_const
  exact hcont.comp hpair

noncomputable def ltN_imp
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (a b : ↥unitInterval) : ↥unitInterval :=
  sSup {z : ↥unitInterval | u z a ≤ b}

theorem ltN_bot_mul
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (b : ↥unitInterval) : u ⊥ b = ⊥ := by
  apply le_antisymm _ bot_le
  have hb1 : b ≤ 1 := by
    rw [← ltN_top_eq_one]
    exact le_top
  calc
    u ⊥ b ≤ u ⊥ 1 := hmono ⊥ ⊥ b 1 le_rfl hb1
    _ = ⊥ := hunit ⊥

theorem ltN_sSup_mem_impSet
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (hlc : ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a)
    (b c : ↥unitInterval) :
    sSup {z : ↥unitInterval | u z b ≤ c} ∈ {z : ↥unitInterval | u z b ≤ c} := by
  set S : Set ↥unitInterval := {z : ↥unitInterval | u z b ≤ c}
  have hS : S.Nonempty := ⟨⊥, by
    change u ⊥ b ≤ c
    rw [ltN_bot_mul u hunit hmono b]
    exact bot_le⟩
  have hsub : S ⊆ Set.Iic (sSup S) := fun z hz => le_sSup hz
  have hcl : sSup S ∈ closure S := ltN_mem_closure_of_isLUB (isLUB_sSup S) hS
  have : Filter.NeBot (nhdsWithin (sSup S) S) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Filter.Tendsto (fun t => (u t b : ℝ)) (nhdsWithin (sSup S) S)
      (nhds (u (sSup S) b : ℝ)) :=
    (continuous_subtype_val.tendsto (u (sSup S) b)).comp ((hlc b (sSup S)).mono hsub)
  have hev : Filter.Eventually (fun t => (u t b : ℝ) ≤ (c : ℝ)) (nhdsWithin (sSup S) S) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => Subtype.coe_le_coe.mpr hz
  change u (sSup S) b ≤ c
  exact Subtype.coe_le_coe.mp (le_of_tendsto htend hev)

theorem ltN_adj
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (hlc : ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a)
    (a b c : ↥unitInterval) :
    u a b ≤ c ↔ a ≤ ltN_imp u b c := by
  constructor
  · intro hab
    exact le_sSup (s := {z : ↥unitInterval | u z b ≤ c}) hab
  · intro h
    exact le_trans (hmono a (ltN_imp u b c) b b h le_rfl)
      (ltN_sSup_mem_impSet u hunit hmono hlc b c)

theorem ltN_exists_res
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hcomm : ∀ a b, u a b = u b a)
    (hassoc : ∀ a b c, u (u a b) c = u a (u b c))
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (hlc : ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a) :
    ∃ r : Res ↥unitInterval, r.mul = u ∧ ∀ a b, r.imp a b = sSup {z | u z a ≤ b} := by
  refine ⟨⟨u, ltN_imp u, hcomm, hassoc, ?_, ?_⟩, rfl, fun a b => rfl⟩
  · intro a
    rw [ltN_top_eq_one]
    exact hunit a
  · intro a b c
    exact ltN_adj u hunit hmono hlc a b c

def claim_31 : Prop := ∀ u : U52 → U52 → U52,
  (∀ a b, u a b = u b a) → (∀ a b c, u (u a b) c = u a (u b c)) →
  (∀ a, u a 1 = a) → (∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d) →
  (∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a) →
  ∃ r : Res U52, r.mul = u ∧ ∀ a b, r.imp a b = sSup {z | u a z ≤ b}

theorem prove_claim_31 : claim_31 := by
  intro u c a o m h
  obtain ⟨r,e,t⟩ := ltN_exists_res u c a o m h
  refine ⟨r,e,fun x y => ?_⟩
  rw [t]
  congr 1
  ext z
  exact by rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,c]

abbrev UI60 := ↥unitInterval

theorem nil60_coe_bot : ((⊥ : ↥unitInterval) : ℝ) = 0 := by
  apply le_antisymm
  · have h0 : (⊥ : ↥unitInterval) ≤ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := bot_le
    exact Subtype.coe_le_coe.mpr h0
  · exact (⊥ : ↥unitInterval).2.1

theorem nil60_coe_top : ((⊤ : ↥unitInterval) : ℝ) = 1 := by
  apply le_antisymm
  · exact (⊤ : ↥unitInterval).2.2
  · have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : ↥unitInterval) ≤ ⊤ := le_top
    exact Subtype.coe_le_coe.mpr h1

theorem nil60_mul_bot {M : Type} [CompleteLattice M] (r : Res M) (a : M) :
    r.mul a ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  rw [r.adj, (res_top r ⊥ ⊥).mpr le_rfl]
  exact le_top

theorem nil60_mul_le_left {M : Type} [CompleteLattice M] (r : Res M) (a b : M) :
    r.mul a b ≤ a := by
  calc r.mul a b ≤ r.mul a ⊤ := res_mono r le_rfl le_top
    _ = a := r.unit a

theorem nil60_neg_bot {M : Type} [CompleteLattice M] (r : Res M) :
    negL r ⊥ = ⊤ :=
  (res_top r ⊥ ⊥).mpr le_rfl

theorem nil60_divisible (r : Res ↥unitInterval) (hc : Continuous (Function.uncurry r.mul))
    {a b : ↥unitInterval} (hab : a ≤ b) :
    ∃ z : ↥unitInterval, r.mul b z = a := by
  let g : ↥unitInterval → ↥unitInterval := fun z => r.mul b z
  have hg_cont : Continuous (fun z : ↥unitInterval => (g z : ℝ)) :=
    (continuous_subtype_val : Continuous (fun x : ↥unitInterval => (x : ℝ))).comp
      (hc.comp ((continuous_const : Continuous (fun _ : ↥unitInterval => b)).prodMk
        (continuous_id : Continuous (fun z : ↥unitInterval => z))))
  let S : Set ↥unitInterval := {z | g z ≤ a}
  let z₀ : ↥unitInterval := sSup S
  refine ⟨z₀, le_antisymm ?_ ?_⟩
  · by_contra hle
    have hgt : a < g z₀ := lt_of_not_ge hle
    have hz0_pos : (0 : ℝ) < (z₀ : ℝ) := by
      by_contra h0
      have hz0_eq : z₀ = ⊥ := by
        apply Subtype.ext
        rw [nil60_coe_bot]
        exact le_antisymm (not_lt.mp h0) z₀.2.1
      have hbot : g z₀ = ⊥ := by
        change r.mul b z₀ = ⊥
        rw [hz0_eq, nil60_mul_bot]
      rw [hbot] at hgt
      exact not_lt_of_ge bot_le hgt
    have hopen : IsOpen ((fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Ioi (a : ℝ)) :=
      hg_cont.isOpen_preimage (Set.Ioi (a : ℝ)) isOpen_Ioi
    have hz0_mem : z₀ ∈ (fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Ioi (a : ℝ) :=
      Subtype.coe_lt_coe.mpr hgt
    rcases Metric.isOpen_iff.mp hopen z₀ hz0_mem with ⟨ε, hε, hball⟩
    let uval : ℝ := max 0 ((z₀ : ℝ) - ε / 2)
    have hu_mem : uval ∈ unitInterval := by
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have hz0_le1 : (z₀ : ℝ) ≤ 1 := z₀.2.2
      linarith
    let u : ↥unitInterval := ⟨uval, hu_mem⟩
    have hu_lt : u < z₀ := Subtype.coe_lt_coe.mp (max_lt hz0_pos (by linarith))
    have hz0_le_u : z₀ ≤ u := by
      apply sSup_le
      intro z hz
      by_contra hzu
      have huz : u < z := lt_of_not_ge hzu
      have hz_le : z ≤ z₀ := le_sSup hz
      have hdist : dist z z₀ < ε := by
        change dist (z : ℝ) (z₀ : ℝ) < ε
        rw [Real.dist_eq, abs_lt]
        have h1 : uval < (z : ℝ) := Subtype.coe_lt_coe.mpr huz
        have h2 : (z : ℝ) ≤ (z₀ : ℝ) := Subtype.coe_le_coe.mpr hz_le
        have h3 : (z₀ : ℝ) - ε / 2 ≤ uval := le_max_right _ _
        constructor <;> linarith
      have hz_gt : a < g z := Subtype.coe_lt_coe.mp (hball (Metric.mem_ball.mpr hdist))
      exact not_lt_of_ge (hz : g z ≤ a) hz_gt
    exact not_lt_of_ge hz0_le_u hu_lt
  · by_contra hle
    have hlt : g z₀ < a := lt_of_not_ge hle
    have hz0_lt1 : (z₀ : ℝ) < 1 := by
      by_contra h1
      have hz0_eq : z₀ = ⊤ := by
        apply Subtype.ext
        rw [nil60_coe_top]
        exact le_antisymm z₀.2.2 (not_lt.mp h1)
      have htop : g z₀ = b := by
        change r.mul b z₀ = b
        rw [hz0_eq, r.unit]
      rw [htop] at hlt
      exact not_lt_of_ge hab hlt
    have hopen : IsOpen ((fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Iio (a : ℝ)) :=
      hg_cont.isOpen_preimage (Set.Iio (a : ℝ)) isOpen_Iio
    have hz0_mem : z₀ ∈ (fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Iio (a : ℝ) :=
      Subtype.coe_lt_coe.mpr hlt
    rcases Metric.isOpen_iff.mp hopen z₀ hz0_mem with ⟨ε, hε, hball⟩
    let vval : ℝ := min 1 ((z₀ : ℝ) + ε / 2)
    have hv_mem : vval ∈ unitInterval := by
      refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
      have hz0_nonneg : (0 : ℝ) ≤ (z₀ : ℝ) := z₀.2.1
      linarith
    let v : ↥unitInterval := ⟨vval, hv_mem⟩
    have hv_gt : z₀ < v := Subtype.coe_lt_coe.mp (lt_min hz0_lt1 (by linarith))
    have hdist : dist v z₀ < ε := by
      change dist vval (z₀ : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h1 : (z₀ : ℝ) < vval := Subtype.coe_lt_coe.mpr hv_gt
      have h2 : vval ≤ (z₀ : ℝ) + ε / 2 := min_le_right _ _
      constructor <;> linarith
    have hv_lt_a : g v < a := Subtype.coe_lt_coe.mp (hball (Metric.mem_ball.mpr hdist))
    have hv_le_z0 : v ≤ z₀ := le_sSup (show v ∈ S from le_of_lt hv_lt_a)
    exact not_lt_of_ge hv_le_z0 hv_gt

theorem nil60_idemp_mul_eq (r : Res ↥unitInterval) (hc : Continuous (Function.uncurry r.mul))
    {b c : ↥unitInterval} (hb : r.mul b b = b) (hcb : c ≤ b) :
    r.mul b c = c := by
  rcases nil60_divisible r hc hcb with ⟨z, rfl⟩
  rw [← r.assoc, hb]

theorem nil60_idemp_eq_bot_or_top (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {b : ↥unitInterval} (hb : r.mul b b = b) :
    b = ⊥ ∨ b = ⊤ := by
  rcases le_total (negL r b) b with h1 | h2
  · right
    have hnb : negL r b = ⊥ := by
      apply le_antisymm _ bot_le
      calc negL r b = r.mul b (negL r b) := (nil60_idemp_mul_eq r hc hb h1).symm
        _ = r.mul (negL r b) b := r.comm b (negL r b)
        _ ≤ ⊥ := res_eval r b ⊥
    calc b = negL r (negL r b) := (h b).symm
      _ = negL r ⊥ := by rw [hnb]
      _ = ⊤ := nil60_neg_bot r
  · left
    apply le_antisymm _ bot_le
    calc b = r.mul b b := hb.symm
      _ ≤ r.mul (negL r b) b := res_mono r h2 le_rfl
      _ ≤ ⊥ := res_eval r b ⊥

def pow60 {M : Type} [CompleteLattice M] (r : Res M) (x : M) : ℕ → M
  | 0 => ⊤
  | n + 1 => r.mul (pow60 r x n) x

theorem nil60_pow60_one {M : Type} [CompleteLattice M] (r : Res M) (x : M) :
    pow60 r x 1 = x := by
  calc pow60 r x 1 = r.mul ⊤ x := rfl
    _ = r.mul x ⊤ := r.comm ⊤ x
    _ = x := r.unit x

theorem nil60_pow60_add {M : Type} [CompleteLattice M] (r : Res M) (x : M) (m n : ℕ) :
    pow60 r x (m + n) = r.mul (pow60 r x m) (pow60 r x n) := by
  induction n with
  | zero =>
    change pow60 r x m = r.mul (pow60 r x m) ⊤
    exact (r.unit (pow60 r x m)).symm
  | succ n ih =>
    calc pow60 r x (m + (n + 1))
        = r.mul (pow60 r x (m + n)) x := rfl
      _ = r.mul (r.mul (pow60 r x m) (pow60 r x n)) x := by rw [ih]
      _ = r.mul (pow60 r x m) (r.mul (pow60 r x n) x) := r.assoc _ _ _
      _ = r.mul (pow60 r x m) (pow60 r x (n + 1)) := rfl

theorem nil60_pow60_two_mul {M : Type} [CompleteLattice M] (r : Res M) (x : M) (n : ℕ) :
    pow60 r x (2 * n) = r.mul (pow60 r x n) (pow60 r x n) := by
  have h2 : 2 * n = n + n := by omega
  rw [h2, nil60_pow60_add]

theorem nil60_pow60_anti {M : Type} [CompleteLattice M] (r : Res M) (x : M) :
    Antitone (pow60 r x) := by
  intro m n hmn
  induction n with
  | zero =>
    cases m with
    | zero => exact le_rfl
    | succ _ => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact (nil60_mul_le_left r (pow60 r x n) x).trans (ih (by omega))

theorem nil60_pow60_eq_bot (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {x : ↥unitInterval} (hx : x < ⊤) :
    ∃ n : ℕ, pow60 r x n = ⊥ := by
  let a : ℕ → ↥unitInterval := pow60 r x
  let L₀ : ↥unitInterval := ⨅ n, a n
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → dist (a n) L₀ < ε := by
    intro ε hε
    by_cases htop : 1 ≤ (L₀ : ℝ) + ε / 2
    · refine ⟨0, fun n _ => ?_⟩
      change dist (a n : ℝ) (L₀ : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h1 : (L₀ : ℝ) ≤ (a n : ℝ) := Subtype.coe_le_coe.mpr (iInf_le a n)
      have h2 : (a n : ℝ) ≤ 1 := (a n).2.2
      constructor <;> linarith
    · have hlt1 : (L₀ : ℝ) + ε / 2 < 1 := lt_of_not_ge htop
      have hv_mem : (L₀ : ℝ) + ε / 2 ∈ unitInterval := by
        refine ⟨?_, le_of_lt hlt1⟩
        have hL0_nonneg : (0 : ℝ) ≤ (L₀ : ℝ) := L₀.2.1
        linarith
      let v : ↥unitInterval := ⟨(L₀ : ℝ) + ε / 2, hv_mem⟩
      have hL0_lt_v : L₀ < v :=
        Subtype.coe_lt_coe.mp (show (L₀ : ℝ) < (L₀ : ℝ) + ε / 2 by linarith)
      have hex : ∃ N : ℕ, a N < v := by
        by_contra hall
        have hle : ∀ N : ℕ, v ≤ a N := fun N => not_lt.mp (fun hlt => hall ⟨N, hlt⟩)
        exact not_lt_of_ge (le_iInf hle) hL0_lt_v
      rcases hex with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change dist (a n : ℝ) (L₀ : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h1 : (L₀ : ℝ) ≤ (a n : ℝ) := Subtype.coe_le_coe.mpr (iInf_le a n)
      have h2 : (a n : ℝ) ≤ (a N : ℝ) := Subtype.coe_le_coe.mpr (nil60_pow60_anti r x hn)
      have h3 : (a N : ℝ) < (L₀ : ℝ) + ε / 2 := Subtype.coe_lt_coe.mpr hN
      constructor <;> linarith
  have hL0_idemp : r.mul L₀ L₀ = L₀ := by
    let sq : ↥unitInterval → ↥unitInterval := fun y => r.mul y y
    have hsq_cont : Continuous sq :=
      hc.comp ((continuous_id : Continuous (fun y : ↥unitInterval => y)).prodMk
        (continuous_id : Continuous (fun y : ↥unitInterval => y)))
    by_contra hne
    have hdist_pos : 0 < dist (sq L₀) L₀ := dist_pos.mpr hne
    let δ : ℝ := dist (sq L₀) L₀ / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hopen : IsOpen (sq ⁻¹' Metric.ball (sq L₀) δ) :=
      hsq_cont.isOpen_preimage (Metric.ball (sq L₀) δ) Metric.isOpen_ball
    have hmem : L₀ ∈ sq ⁻¹' Metric.ball (sq L₀) δ := (show sq L₀ ∈ Metric.ball (sq L₀) δ from Metric.mem_ball_self hδ)
    rcases Metric.isOpen_iff.mp hopen L₀ hmem with ⟨ε, hε, hball⟩
    let η : ℝ := min ε δ
    have hη : 0 < η := lt_min hε hδ
    rcases hlim η hη with ⟨N, hN⟩
    have h1 : dist (a N) L₀ < ε := lt_of_lt_of_le (hN N le_rfl) (min_le_left _ _)
    have h2 : dist (sq (a N)) (sq L₀) < δ :=
      Metric.mem_ball.mp (hball (Metric.mem_ball.mpr h1))
    have h2N : N ≤ 2 * N := by omega
    have h3 : dist (a (2 * N)) L₀ < δ := lt_of_lt_of_le (hN (2 * N) h2N) (min_le_right _ _)
    have hsq_eq : sq (a N) = a (2 * N) := (nil60_pow60_two_mul r x N).symm
    rw [hsq_eq] at h2
    have htri : dist (sq L₀) L₀ ≤ dist (sq L₀) (a (2 * N)) + dist (a (2 * N)) L₀ :=
      dist_triangle (sq L₀) (a (2 * N)) L₀
    rw [dist_comm (sq L₀) (a (2 * N))] at htri
    dsimp only [δ] at h2 h3
    linarith
  have hL0_bot : L₀ = ⊥ := by
    rcases nil60_idemp_eq_bot_or_top r h hc hL0_idemp with hbot | htop
    · exact hbot
    · exfalso
      have hL0_le_x : L₀ ≤ x := by
        calc L₀ ≤ a 1 := iInf_le a 1
          _ = x := nil60_pow60_one r x
      rw [htop] at hL0_le_x
      exact not_lt_of_ge hL0_le_x hx
  have hneg_pos : (0 : ℝ) < (negL r x).val := by
    by_contra hle
    have hneg_bot : negL r x = ⊥ := by
      apply Subtype.ext
      rw [nil60_coe_bot]
      exact le_antisymm (not_lt.mp hle) (negL r x).2.1
    have hx_top : x = ⊤ := by
      calc x = negL r (negL r x) := (h x).symm
        _ = negL r ⊥ := by rw [hneg_bot]
        _ = ⊤ := nil60_neg_bot r
    exact ne_of_lt hx hx_top
  rcases hlim (negL r x).val hneg_pos with ⟨N, hN⟩
  have hdist : dist (a N) ⊥ < (negL r x).val := by
    have hdist0 : dist (a N) L₀ < (negL r x).val := hN N le_rfl
    rwa [hL0_bot] at hdist0
  have haN_le : a N ≤ negL r x := by
    apply Subtype.coe_le_coe.mp
    apply le_of_lt
    have hcoe : dist (a N) ⊥ = (a N : ℝ) := by
      change dist (a N : ℝ) ((⊥ : ↥unitInterval) : ℝ) = (a N : ℝ)
      rw [nil60_coe_bot, Real.dist_eq, sub_zero, abs_of_nonneg (a N).2.1]
    rwa [hcoe] at hdist
  refine ⟨N + 1, le_antisymm ?_ bot_le⟩
  calc pow60 r x (N + 1) = r.mul (a N) x := rfl
    _ ≤ r.mul (negL r x) x := res_mono r haN_le le_rfl
    _ ≤ ⊥ := res_eval r x ⊥

theorem nil60_cancel_right_of_le (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {a b c : ↥unitInterval}
    (hab : a ≤ b) (heq : r.mul a c = r.mul b c) (hpos : ⊥ < r.mul b c) :
    a = b := by
  rcases nil60_divisible r hc hab with ⟨z, hz⟩
  have hz_top : z = ⊤ := by
    by_contra hne
    have hz_lt : z < ⊤ := lt_of_le_of_ne le_top hne
    let d : ↥unitInterval := r.mul b c
    have hdz : r.mul d z = d := by
      calc r.mul d z = r.mul (r.mul b c) z := rfl
        _ = r.mul b (r.mul c z) := r.assoc b c z
        _ = r.mul b (r.mul z c) := by rw [r.comm c z]
        _ = r.mul (r.mul b z) c := (r.assoc b z c).symm
        _ = r.mul a c := by rw [hz]
        _ = d := heq
    have hpow : ∀ n : ℕ, r.mul d (pow60 r z n) = d := by
      intro n
      induction n with
      | zero => exact r.unit d
      | succ n ih =>
        calc r.mul d (pow60 r z (n + 1))
            = r.mul d (r.mul (pow60 r z n) z) := rfl
          _ = r.mul (r.mul d (pow60 r z n)) z := (r.assoc d (pow60 r z n) z).symm
          _ = r.mul d z := by rw [ih]
          _ = d := hdz
    rcases nil60_pow60_eq_bot r h hc hz_lt with ⟨n, hn⟩
    have hd_bot : d = ⊥ := by
      calc d = r.mul d (pow60 r z n) := (hpow n).symm
        _ = r.mul d ⊥ := by rw [hn]
        _ = ⊥ := nil60_mul_bot r d
    have hd_pos : ⊥ < d := hpos
    rw [hd_bot] at hd_pos
    exact lt_irrefl ⊥ hd_pos
  calc a = r.mul b z := hz.symm
    _ = r.mul b ⊤ := by rw [hz_top]
    _ = b := r.unit b

theorem nil60_cancel_right (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {a b c : ↥unitInterval}
    (heq : r.mul a c = r.mul b c) (hpos : ⊥ < r.mul b c) :
    a = b := by
  rcases le_total a b with hab | hba
  · exact nil60_cancel_right_of_le r h hc hab heq hpos
  · have hpos' : ⊥ < r.mul a c := by rwa [heq]
    exact (nil60_cancel_right_of_le r h hc hba heq.symm hpos').symm

theorem grid60_coe_lt_coe {a b : ↥unitInterval} : (a : ℝ) < (b : ℝ) ↔ a < b := by
  rw [← not_le, ← not_le, Subtype.coe_le_coe]

theorem grid60_bot_lt_top : (⊥ : ↥unitInterval) < ⊤ := by
  rw [← grid60_coe_lt_coe, nil60_coe_bot, nil60_coe_top]
  exact zero_lt_one

theorem grid60_exists_between {a b : ↥unitInterval} (hab : a < b) :
    ∃ m : ↥unitInterval, a < m ∧ m < b := by
  have habR : (a : ℝ) < (b : ℝ) := grid60_coe_lt_coe.mpr hab
  let m : ↥unitInterval :=
    ⟨((a : ℝ) + (b : ℝ)) / 2, ⟨by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩⟩
  have hmR : (m : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := rfl
  refine ⟨m, ?_, ?_⟩
  · rw [← grid60_coe_lt_coe, hmR]
    linarith
  · rw [← grid60_coe_lt_coe, hmR]
    linarith

theorem grid60_mul_eq_bot_iff {M : Type} [CompleteLattice M] (r : Res M)
    (a b : M) : r.mul a b = ⊥ ↔ a ≤ negL r b :=
  le_bot_iff.symm.trans r.adj

theorem grid60_le_neg_comm {M : Type} [CompleteLattice M] (r : Res M)
    {a b : M} : a ≤ negL r b ↔ b ≤ negL r a := by
  rw [← grid60_mul_eq_bot_iff, ← grid60_mul_eq_bot_iff, r.comm]

theorem grid60_neg_anti {M : Type} [CompleteLattice M] (r : Res M)
    {a b : M} (hab : a ≤ b) : negL r b ≤ negL r a := by
  rw [← grid60_mul_eq_bot_iff, ← le_bot_iff]
  exact le_trans (res_mono r (le_refl (negL r b)) hab) (res_eval r b ⊥)

theorem grid60_neg_le_neg_iff {M : Type} [CompleteLattice M] (r : Res M)
    (h : DoubleNeg r) {a b : M} : negL r b ≤ negL r a ↔ a ≤ b := by
  constructor
  · intro hle
    have h1 := grid60_neg_anti r hle
    rwa [h a, h b] at h1
  · exact grid60_neg_anti r

theorem grid60_neg_lt_neg_iff (r : Res ↥unitInterval)
    (h : DoubleNeg r) {a b : ↥unitInterval} : negL r b < negL r a ↔ a < b := by
  rw [← not_le, ← not_le, grid60_neg_le_neg_iff r h]

theorem grid60_neg_top {M : Type} [CompleteLattice M] (r : Res M) :
    negL r ⊤ = ⊥ :=
  res_unit r ⊥

theorem grid60_exists_neg_fix (r : Res ↥unitInterval) (h : DoubleNeg r) :
    ∃ a : ↥unitInterval, negL r a = a ∧ ⊥ < a ∧ a < ⊤ := by
  let S : Set ↥unitInterval := {x | x ≤ negL r x}
  let a : ↥unitInterval := sSup S
  have ha_le : a ≤ negL r a := by
    refine sSup_le fun y hy => ?_
    rw [grid60_le_neg_comm]
    refine sSup_le fun x hx => ?_
    rcases le_total x y with hxy | hyx
    · exact le_trans hxy hy
    · exact le_trans hx (grid60_neg_anti r hyx)
  have hneg_le : negL r a ≤ a := by
    by_contra hnot
    have halt : a < negL r a := not_le.mp hnot
    rcases grid60_exists_between halt with ⟨m, ham, hma⟩
    rcases le_total m (negL r m) with hm | hm
    · have hmS : m ∈ S := hm
      have hma' : m ≤ a := le_sSup hmS
      exact (not_le.mpr ham) hma'
    · have hnmS : negL r m ∈ S := by
        change negL r m ≤ negL r (negL r m)
        rwa [h m]
      have hnma : negL r m ≤ a := le_sSup hnmS
      have hanm : a < negL r m := by
        have h1 : negL r (negL r a) < negL r m := (grid60_neg_lt_neg_iff r h).mpr hma
        rwa [h a] at h1
      exact (not_le.mpr hanm) hnma
  have ha_fix : negL r a = a := le_antisymm hneg_le ha_le
  have ha_bot : ⊥ < a := by
    refine lt_of_le_of_ne bot_le ?_
    intro hba
    have htop : (⊥ : ↥unitInterval) = ⊤ := by
      calc
        (⊥ : ↥unitInterval) = a := hba
        _ = negL r a := ha_fix.symm
        _ = negL r ⊥ := by rw [← hba]
        _ = ⊤ := nil60_neg_bot r
    exact (ne_of_lt grid60_bot_lt_top) htop
  have ha_top : a < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro hat
    have htop : (⊤ : ↥unitInterval) = ⊥ := by
      calc
        (⊤ : ↥unitInterval) = a := hat.symm
        _ = negL r a := ha_fix.symm
        _ = negL r ⊤ := by rw [hat]
        _ = ⊥ := grid60_neg_top r
    exact (ne_of_lt grid60_bot_lt_top) htop.symm
  exact ⟨a, ha_fix, ha_bot, ha_top⟩

theorem grid60_continuous_sq (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) :
    Continuous (fun x : ↥unitInterval => r.mul x x) := by
  have hdiag : Continuous (fun x : ↥unitInterval => (x, x)) := by
    rw [Metric.continuous_iff]
    intro b ε hε
    refine ⟨ε, hε, ?_⟩
    intro a ha
    rw [Prod.dist_eq]
    dsimp only
    rw [max_self]
    exact ha
  exact hc.comp hdiag

theorem grid60_exists_sqrt (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (c : ↥unitInterval) :
    ∃ x : ↥unitInterval, r.mul x x = c := by
  let S : Set ↥unitInterval := {x | r.mul x x ≤ c}
  let x₀ : ↥unitInterval := sSup S
  have hsq : Continuous (fun x : ↥unitInterval => r.mul x x) := grid60_continuous_sq r hc
  have hle : r.mul x₀ x₀ ≤ c := by
    by_contra hnot
    have hgt : c < r.mul x₀ x₀ := not_le.mp hnot
    have hx0_ne_bot : x₀ ≠ ⊥ := by
      intro hbot
      have hbot_le : r.mul x₀ x₀ ≤ c := by
        rw [hbot, nil60_mul_bot]
        exact bot_le
      exact hnot hbot_le
    have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by
      rw [← nil60_coe_bot]
      exact grid60_coe_lt_coe.mpr (lt_of_le_of_ne bot_le hx0_ne_bot.symm)
    have hgtR : (c : ℝ) < (r.mul x₀ x₀ : ℝ) := grid60_coe_lt_coe.mpr hgt
    have hε : (0 : ℝ) < (r.mul x₀ x₀ : ℝ) - (c : ℝ) := sub_pos.mpr hgtR
    rcases Metric.continuous_iff.mp hsq x₀ ((r.mul x₀ x₀ : ℝ) - (c : ℝ)) hε with ⟨δ, hδ, hball⟩
    let d : ℝ := min (δ / 2) ((x₀ : ℝ) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hδ) (half_pos hx0_pos)
    have hd_le_δ : d ≤ δ / 2 := min_le_left _ _
    have hd_le_x0 : d ≤ (x₀ : ℝ) / 2 := min_le_right _ _
    let y : ↥unitInterval := ⟨(x₀ : ℝ) - d, ⟨by linarith [x₀.2.1], by linarith [x₀.2.2]⟩⟩
    have hyR : (y : ℝ) = (x₀ : ℝ) - d := rfl
    have hy_lt : y < x₀ := by
      rw [← grid60_coe_lt_coe, hyR]
      linarith
    have hEx : ∃ s ∈ S, y < s := by
      by_contra hall
      refine (not_le.mpr hy_lt) (sSup_le fun s hs => ?_)
      by_contra hns
      exact hall ⟨s, hs, not_le.mp hns⟩
    rcases hEx with ⟨s, hsS, hys⟩
    have hs_le : s ≤ x₀ := le_sSup hsS
    have hysR : (y : ℝ) < (s : ℝ) := grid60_coe_lt_coe.mpr hys
    rw [hyR] at hysR
    have hsxR : (s : ℝ) ≤ (x₀ : ℝ) := Subtype.coe_le_coe.mpr hs_le
    have hdist : dist (r.mul s s) (r.mul x₀ x₀) < (r.mul x₀ x₀ : ℝ) - (c : ℝ) := by
      apply hball
      change dist (s : ℝ) (x₀ : ℝ) < δ
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    change dist ((r.mul s s : ↥unitInterval) : ℝ) ((r.mul x₀ x₀ : ↥unitInterval) : ℝ) <
      (r.mul x₀ x₀ : ℝ) - (c : ℝ) at hdist
    rw [Real.dist_eq, abs_lt] at hdist
    have hcs : c < r.mul s s := by
      rw [← grid60_coe_lt_coe]
      linarith [hdist.1]
    exact (not_le.mpr hcs) hsS
  have hge : c ≤ r.mul x₀ x₀ := by
    by_contra hnot
    have hlt : r.mul x₀ x₀ < c := not_le.mp hnot
    have hx0_ne_top : x₀ ≠ ⊤ := by
      intro htop
      have htop_ge : c ≤ r.mul x₀ x₀ := by
        rw [htop, r.unit]
        exact le_top
      exact hnot htop_ge
    have hx0_lt1 : (x₀ : ℝ) < 1 := by
      rw [← nil60_coe_top]
      exact grid60_coe_lt_coe.mpr (lt_of_le_of_ne le_top hx0_ne_top)
    have hltR : (r.mul x₀ x₀ : ℝ) < (c : ℝ) := grid60_coe_lt_coe.mpr hlt
    have hε : (0 : ℝ) < (c : ℝ) - (r.mul x₀ x₀ : ℝ) := sub_pos.mpr hltR
    rcases Metric.continuous_iff.mp hsq x₀ ((c : ℝ) - (r.mul x₀ x₀ : ℝ)) hε with ⟨δ, hδ, hball⟩
    let d : ℝ := min (δ / 2) ((1 - (x₀ : ℝ)) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx0_lt1))
    have hd_le_δ : d ≤ δ / 2 := min_le_left _ _
    have hd_le_rem : d ≤ (1 - (x₀ : ℝ)) / 2 := min_le_right _ _
    let z : ↥unitInterval := ⟨(x₀ : ℝ) + d, ⟨by linarith [x₀.2.1], by linarith [x₀.2.2]⟩⟩
    have hzR : (z : ℝ) = (x₀ : ℝ) + d := rfl
    have hz_gt : x₀ < z := by
      rw [← grid60_coe_lt_coe, hzR]
      linarith
    have hdist : dist (r.mul z z) (r.mul x₀ x₀) < (c : ℝ) - (r.mul x₀ x₀ : ℝ) := by
      apply hball
      change dist (z : ℝ) (x₀ : ℝ) < δ
      rw [Real.dist_eq, abs_lt, hzR]
      constructor <;> linarith
    change dist ((r.mul z z : ↥unitInterval) : ℝ) ((r.mul x₀ x₀ : ↥unitInterval) : ℝ) <
      (c : ℝ) - (r.mul x₀ x₀ : ℝ) at hdist
    rw [Real.dist_eq, abs_lt] at hdist
    have hzS : z ∈ S := by
      change r.mul z z ≤ c
      rw [← Subtype.coe_le_coe]
      linarith [hdist.2]
    have hz_le : z ≤ x₀ := le_sSup hzS
    exact (not_le.mpr hz_gt) hz_le
  exact ⟨x₀, le_antisymm hle hge⟩

noncomputable def grid60_sqrt (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (c : ↥unitInterval) : ↥unitInterval :=
  Classical.choose (grid60_exists_sqrt r hc c)

theorem grid60_sqrt_spec (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (c : ↥unitInterval) :
    r.mul (grid60_sqrt r hc c) (grid60_sqrt r hc c) = c :=
  Classical.choose_spec (grid60_exists_sqrt r hc c)

noncomputable def grid60_seq (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (a : ↥unitInterval) : ℕ → ↥unitInterval
  | 0 => a
  | n + 1 => grid60_sqrt r hc (grid60_seq r hc a n)

theorem grid60_pow60_two_mul_of_sq {M : Type} [CompleteLattice M] (r : Res M)
    {x y : M} (hsq : r.mul y y = x) (k : ℕ) :
    pow60 r y (2 * k) = pow60 r x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    have h2 : pow60 r y 2 = x := by
      change r.mul (pow60 r y 1) y = x
      rw [nil60_pow60_one, hsq]
    calc
      pow60 r y (2 * (k + 1)) = pow60 r y (2 * k + 2) := by rw [hmul]
      _ = r.mul (pow60 r y (2 * k)) (pow60 r y 2) := nil60_pow60_add r y (2 * k) 2
      _ = r.mul (pow60 r x k) x := by rw [ih, h2]
      _ = pow60 r x (k + 1) := rfl

theorem grid60_one_le_two_pow (n : ℕ) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem grid60_two_pow_succ (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n :=
  (pow_succ 2 n).trans (mul_comm (2 ^ n) 2)

theorem grid60_tendsto_iSup (u : ℕ → ↥unitInterval)
    (hmono : ∀ n, u n ≤ u (n + 1)) :
    Filter.Tendsto u Filter.atTop (nhds (⨆ n, u n)) := by
  have hu_mono : Monotone u := monotone_nat_of_le_succ hmono
  let L : ↥unitInterval := ⨆ n, u n
  change Filter.Tendsto u Filter.atTop (nhds L)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hL0 : (L : ℝ) = 0
  · refine ⟨0, ?_⟩
    intro n _
    have hun_le : (u n : ℝ) ≤ (L : ℝ) := Subtype.coe_le_coe.mpr (le_iSup u n)
    have hun_ge : (0 : ℝ) ≤ (u n : ℝ) := (u n).2.1
    change dist (u n : ℝ) (L : ℝ) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_ne L.2.1 (Ne.symm hL0)
    let d : ℝ := min (ε / 2) ((L : ℝ) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hL_pos)
    have hd_le_ε : d ≤ ε / 2 := min_le_left _ _
    have hd_le_L : d ≤ (L : ℝ) / 2 := min_le_right _ _
    let y : ↥unitInterval := ⟨(L : ℝ) - d, ⟨by linarith [L.2.1], by linarith [L.2.2]⟩⟩
    have hyR : (y : ℝ) = (L : ℝ) - d := rfl
    have hy_lt : y < L := by
      rw [← grid60_coe_lt_coe, hyR]
      linarith
    have hEx : ∃ N : ℕ, y < u N := by
      by_contra hall
      refine (not_le.mpr hy_lt) (iSup_le fun n => ?_)
      by_contra hnu
      exact hall ⟨n, not_le.mp hnu⟩
    rcases hEx with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    have hy_lt_un : y < u n := lt_of_lt_of_le hN (hu_mono hn)
    have hy_lt_unR : (y : ℝ) < (u n : ℝ) := grid60_coe_lt_coe.mpr hy_lt_un
    rw [hyR] at hy_lt_unR
    have hun_le_LR : (u n : ℝ) ≤ (L : ℝ) := Subtype.coe_le_coe.mpr (le_iSup u n)
    change dist (u n : ℝ) (L : ℝ) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

theorem grid60 (r : Res ↥unitInterval) (h : DoubleNeg r) (hc : Continuous (Function.uncurry r.mul)) :
    ∃ u : ℕ → ↥unitInterval, (∀ n, u n < ⊤) ∧
       (∀ n, r.mul (u (n+1)) (u (n+1)) = u n) ∧
       (∀ n k : ℕ, pow60 r (u n) k = ⊥ ↔ 2^(n+1) ≤ k) ∧
       Filter.Tendsto u Filter.atTop (nhds ⊤) := by
  rcases grid60_exists_neg_fix r h with ⟨a, ha_fix, ha_bot, ha_top⟩
  let u : ℕ → ↥unitInterval := grid60_seq r hc a
  have hu0 : u 0 = a := rfl
  have hsq_u : ∀ n, r.mul (u (n + 1)) (u (n + 1)) = u n := fun n =>
    grid60_sqrt_spec r hc (u n)
  have hu_lt_top : ∀ n, u n < ⊤ := by
    intro n
    induction n with
    | zero => exact ha_top
    | succ n ih =>
      refine lt_of_le_of_ne le_top ?_
      intro htop
      have hun_top : u n = ⊤ := by
        calc
          u n = r.mul (u (n + 1)) (u (n + 1)) := (hsq_u n).symm
          _ = r.mul ⊤ ⊤ := by rw [htop]
          _ = ⊤ := r.unit ⊤
      exact (ne_of_lt ih) hun_top
  have hpow_half : ∀ n, pow60 r (u n) (2 ^ n) = a := by
    intro n
    induction n with
    | zero =>
      change pow60 r a 1 = a
      exact nil60_pow60_one r a
    | succ n ih =>
      rw [grid60_two_pow_succ n, grid60_pow60_two_mul_of_sq r (hsq_u n) (2 ^ n)]
      exact ih
  have ha_sq : r.mul a a = ⊥ :=
    (grid60_mul_eq_bot_iff r a a).mpr (le_of_eq ha_fix.symm)
  have hpow_bot : ∀ n, pow60 r (u n) (2 ^ (n + 1)) = ⊥ := by
    intro n
    rw [grid60_two_pow_succ n, nil60_pow60_two_mul, hpow_half n, ha_sq]
  have hpow_pred_pos : ∀ n, ⊥ < pow60 r (u n) (2 ^ (n + 1) - 1) := by
    intro n
    have hpow1 : 1 ≤ 2 ^ n := grid60_one_le_two_pow n
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := grid60_two_pow_succ n
    have hsplit : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n := by omega
    have hstep : (2 ^ n - 1) + 1 = 2 ^ n := by omega
    have ha_le : a ≤ pow60 r (u n) (2 ^ n - 1) := by
      rw [← hpow_half n]
      exact nil60_pow60_anti r (u n) (by omega)
    have ha_lt : a < pow60 r (u n) (2 ^ n - 1) := by
      refine lt_of_le_of_ne ha_le ?_
      intro heq
      have hmul_eq : r.mul (u n) a = a := by
        calc
          r.mul (u n) a = r.mul a (u n) := r.comm (u n) a
          _ = r.mul (pow60 r (u n) (2 ^ n - 1)) (u n) := by rw [heq]
          _ = pow60 r (u n) ((2 ^ n - 1) + 1) := rfl
          _ = pow60 r (u n) (2 ^ n) := by rw [hstep]
          _ = a := hpow_half n
      have htop_mul : r.mul ⊤ a = a := by
        rw [r.comm, r.unit]
      have hun_top : u n = ⊤ :=
        nil60_cancel_right_of_le r h hc le_top (hmul_eq.trans htop_mul.symm)
          (by rwa [htop_mul])
      exact (ne_of_lt (hu_lt_top n)) hun_top
    rw [hsplit, nil60_pow60_add, hpow_half n]
    refine lt_of_le_of_ne bot_le ?_
    intro hzero
    have hle_a : pow60 r (u n) (2 ^ n - 1) ≤ a := by
      rw [← ha_fix, ← grid60_mul_eq_bot_iff]
      exact hzero.symm
    exact (not_le.mpr ha_lt) hle_a
  have hpow_iff : ∀ n k : ℕ, pow60 r (u n) k = ⊥ ↔ 2 ^ (n + 1) ≤ k := by
    intro n k
    constructor
    · intro hk
      by_contra hlt
      have hk_le : k ≤ 2 ^ (n + 1) - 1 := by omega
      have hpos : ⊥ < pow60 r (u n) k :=
        lt_of_lt_of_le (hpow_pred_pos n) (nil60_pow60_anti r (u n) hk_le)
      exact (ne_of_lt hpos) hk.symm
    · intro hle
      have hle_bot : pow60 r (u n) k ≤ ⊥ := by
        rw [← hpow_bot n]
        exact nil60_pow60_anti r (u n) hle
      exact le_bot_iff.mp hle_bot
  have hu_mono : ∀ n, u n ≤ u (n + 1) := by
    intro n
    rw [← hsq_u n]
    exact nil60_mul_le_left r (u (n + 1)) (u (n + 1))
  have htend : Filter.Tendsto u Filter.atTop (nhds ⊤) := by
    let L : ↥unitInterval := ⨆ n, u n
    have hu_L : Filter.Tendsto u Filter.atTop (nhds L) := grid60_tendsto_iSup u hu_mono
    have hu_succ : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (nhds L) := by
      rw [Metric.tendsto_atTop] at hu_L ⊢
      intro ε hε
      rcases hu_L ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      exact hN (n + 1) (Nat.le_succ_of_le hn)
    have hsq_cont : Continuous (fun x : ↥unitInterval => r.mul x x) := grid60_continuous_sq r hc
    have hcomp : Filter.Tendsto (fun n => r.mul (u (n + 1)) (u (n + 1)))
        Filter.atTop (nhds (r.mul L L)) :=
      (hsq_cont.tendsto L).comp hu_succ
    have hfun : (fun n => r.mul (u (n + 1)) (u (n + 1))) = u := funext hsq_u
    rw [hfun] at hcomp
    have hL_idemp : r.mul L L = L := tendsto_nhds_unique hcomp hu_L
    have hL_ne_bot : L ≠ ⊥ := by
      have ha_le_L : a ≤ L := by
        rw [← hu0]
        exact le_iSup u 0
      exact (ne_of_lt (lt_of_lt_of_le ha_bot ha_le_L)).symm
    have hL_top : L = ⊤ := by
      rcases nil60_idemp_eq_bot_or_top r h hc hL_idemp with hbot | htop
      · exact False.elim (hL_ne_bot hbot)
      · exact htop
    rwa [hL_top] at hu_L
  exact ⟨u, hu_lt_top, hsq_u, hpow_iff, htend⟩

structure Dy60 (r : Res UI60) where
  u : ℕ → UI60
  lt1 : ∀ n, u n < ⊤
  step : ∀ n, r.mul (u (n+1)) (u (n+1)) = u n
  threshold : ∀ n k : ℕ, pow60 r (u n) k = ⊥ ↔ 2^(n+1) ≤ k
  lim : Filter.Tendsto u Filter.atTop (nhds ⊤)

def den60 (n : ℕ) : ℕ := 2^(n+1)
noncomputable def tick60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :=
  Nat.find (show ∃ k, pow60 r (d.u n) k ≤ x from
    ⟨den60 n, ((d.threshold n _).mpr le_rfl).le.trans bot_le⟩)
noncomputable def rate60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) : ℝ :=
  (tick60 d x n : ℝ) / den60 n
noncomputable def len60 {r : Res UI60} (d : Dy60 r) (x : UI60) : ℝ :=
  ⨅ n : ℕ, rate60 d x n

theorem tick_le60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n k : ℕ) :
    tick60 d x n ≤ k ↔ pow60 r (d.u n) k ≤ x := by
  have hEx : ∃ m, pow60 r (d.u n) m ≤ x :=
    ⟨den60 n, ((d.threshold n (den60 n)).mpr le_rfl).le.trans bot_le⟩
  constructor
  · intro h
    exact (nil60_pow60_anti r (d.u n) h).trans (Nat.find_spec hEx)
  · intro h
    exact Nat.find_min' hEx h

theorem rt60_pow_two_mul {r : Res UI60} (d : Dy60 r) (n k : ℕ) :
    pow60 r (d.u (n + 1)) (2 * k) = pow60 r (d.u n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : pow60 r (d.u (n + 1)) 2 = d.u n := by
      change r.mul (pow60 r (d.u (n + 1)) 1) (d.u (n + 1)) = d.u n
      rw [nil60_pow60_one, d.step n]
    rw [Nat.mul_succ, nil60_pow60_add, ih, h2]
    rfl

theorem rt60_tick_succ_le {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    tick60 d x (n + 1) ≤ 2 * tick60 d x n := by
  rw [tick_le60, rt60_pow_two_mul]
  exact (tick_le60 d x n (tick60 d x n)).mp le_rfl

theorem rt60_two_mul_tick_le {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    2 * tick60 d x n ≤ tick60 d x (n + 1) + 1 := by
  have h1 : tick60 d x (n + 1) ≤ 2 * ((tick60 d x (n + 1) + 1) / 2) := by omega
  have h2 : pow60 r (d.u n) ((tick60 d x (n + 1) + 1) / 2) ≤ x := by
    rw [← rt60_pow_two_mul d n]
    exact (tick_le60 d x (n + 1) _).mp h1
  have h3 : tick60 d x n ≤ (tick60 d x (n + 1) + 1) / 2 :=
    (tick_le60 d x n _).mpr h2
  omega

theorem rt60_lt_den (n : ℕ) : n < den60 n := by
  unfold den60
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem rt60_den_pos (n : ℕ) : (0 : ℝ) < (den60 n : ℝ) := by
  have h : 0 < den60 n := lt_of_le_of_lt (Nat.zero_le n) (rt60_lt_den n)
  exact Nat.cast_pos.mpr h

theorem rt60_den_succ (n : ℕ) : (den60 (n + 1) : ℝ) = 2 * (den60 n : ℝ) := by
  have h : den60 (n + 1) = 2 * den60 n := by
    unfold den60
    rw [pow_succ]
    exact mul_comm _ _
  rw [h, Nat.cast_mul, Nat.cast_ofNat]

theorem rt60_div_mul_cancel (a : ℝ) {b : ℝ} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

theorem rt60_le_of_mul_le_mul_right {a b c : ℝ} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_contra hlt
  have hlt' : b < a := not_le.mp hlt
  have h1 : b * c < a * c := mul_lt_mul_of_pos_right hlt' hc
  linarith

theorem rt60_rate_succ_le {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x (n + 1) ≤ rate60 d x n := by
  unfold rate60
  rw [rt60_den_succ]
  have hpos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have h2pos : (0 : ℝ) < 2 * (den60 n : ℝ) := by linarith
  have ht : (tick60 d x (n + 1) : ℝ) ≤ 2 * (tick60 d x n : ℝ) := by
    have h : ((tick60 d x (n + 1) : ℕ) : ℝ) ≤ ((2 * tick60 d x n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (rt60_tick_succ_le d x n)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  apply rt60_le_of_mul_le_mul_right h2pos
  have h1 : (tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) * (2 * (den60 n : ℝ)) =
      (tick60 d x (n + 1) : ℝ) :=
    rt60_div_mul_cancel _ (ne_of_gt h2pos)
  have h2 : (tick60 d x n : ℝ) / (den60 n : ℝ) * (2 * (den60 n : ℝ)) =
      2 * (tick60 d x n : ℝ) := by
    have hmul : (tick60 d x n : ℝ) / (den60 n : ℝ) * (2 * (den60 n : ℝ)) =
        2 * ((tick60 d x n : ℝ) / (den60 n : ℝ) * (den60 n : ℝ)) := by ring
    rw [hmul, rt60_div_mul_cancel _ (ne_of_gt hpos)]
  linarith

theorem rt60_rate_anti {r : Res UI60} (d : Dy60 r) (x : UI60) :
    Antitone (rate60 d x) :=
  antitone_nat_of_succ_le (rt60_rate_succ_le d x)

theorem rt60_low_le_succ {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n - 1 / (den60 n : ℝ) ≤ rate60 d x (n + 1) - 1 / (den60 (n + 1) : ℝ) := by
  unfold rate60
  rw [rt60_den_succ]
  have hpos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have h2pos : (0 : ℝ) < 2 * (den60 n : ℝ) := by linarith
  have ht : 2 * (tick60 d x n : ℝ) ≤ (tick60 d x (n + 1) : ℝ) + 1 := by
    have h : ((2 * tick60 d x n : ℕ) : ℝ) ≤ ((tick60 d x (n + 1) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (rt60_two_mul_tick_le d x n)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  apply rt60_le_of_mul_le_mul_right h2pos
  have hlhs : ((tick60 d x n : ℝ) / (den60 n : ℝ) - 1 / (den60 n : ℝ)) * (2 * (den60 n : ℝ)) =
      2 * (tick60 d x n : ℝ) - 2 := by
    have hmul : ((tick60 d x n : ℝ) / (den60 n : ℝ) - 1 / (den60 n : ℝ)) * (2 * (den60 n : ℝ)) =
        2 * ((tick60 d x n : ℝ) / (den60 n : ℝ) * (den60 n : ℝ)) -
          2 * (1 / (den60 n : ℝ) * (den60 n : ℝ)) := by ring
    rw [hmul, rt60_div_mul_cancel _ (ne_of_gt hpos), rt60_div_mul_cancel _ (ne_of_gt hpos)]
    ring
  have hrhs : ((tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) - 1 / (2 * (den60 n : ℝ))) *
      (2 * (den60 n : ℝ)) = (tick60 d x (n + 1) : ℝ) - 1 := by
    have hmul : ((tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) - 1 / (2 * (den60 n : ℝ))) *
        (2 * (den60 n : ℝ)) =
        (tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) * (2 * (den60 n : ℝ)) -
          1 / (2 * (den60 n : ℝ)) * (2 * (den60 n : ℝ)) := by ring
    rw [hmul, rt60_div_mul_cancel _ (ne_of_gt h2pos), rt60_div_mul_cancel _ (ne_of_gt h2pos)]
  linarith

theorem rt60_low_mono {r : Res UI60} (d : Dy60 r) (x : UI60) :
    Monotone (fun n => rate60 d x n - 1 / (den60 n : ℝ)) :=
  monotone_nat_of_le_succ (rt60_low_le_succ d x)

theorem rt60_rate_nonneg {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    (0 : ℝ) ≤ rate60 d x n := by
  unfold rate60
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (rt60_den_pos n))

theorem rt60_rate_le_one {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n ≤ 1 := by
  unfold rate60
  have hpos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have ht : (tick60 d x n : ℝ) ≤ (den60 n : ℝ) :=
    Nat.cast_le.mpr
      ((tick_le60 d x n (den60 n)).mpr (((d.threshold n (den60 n)).mpr le_rfl).le.trans bot_le))
  apply rt60_le_of_mul_le_mul_right hpos
  rw [rt60_div_mul_cancel _ (ne_of_gt hpos), one_mul]
  exact ht

theorem rt60_rate_bddBelow {r : Res UI60} (d : Dy60 r) (x : UI60) :
    BddBelow (Set.range (rate60 d x)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact rt60_rate_nonneg d x n

theorem rt60_len_err {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n - 1 / (den60 n : ℝ) ≤ len60 d x ∧ len60 d x ≤ rate60 d x n := by
  unfold len60
  constructor
  · apply le_ciInf
    intro m
    have h1 : rate60 d x n - 1 / (den60 n : ℝ) ≤
        rate60 d x (max n m) - 1 / (den60 (max n m) : ℝ) :=
      rt60_low_mono d x (le_max_left n m)
    have h2 : (0 : ℝ) ≤ 1 / (den60 (max n m) : ℝ) :=
      div_nonneg zero_le_one (le_of_lt (rt60_den_pos (max n m)))
    have h3 : rate60 d x (max n m) ≤ rate60 d x m :=
      rt60_rate_anti d x (le_max_right n m)
    linarith
  · exact ciInf_le (rt60_rate_bddBelow d x) n

theorem lim_rate60 {r : Res UI60} (d : Dy60 r) (x : UI60) :
    Filter.Tendsto (rate60 d x) Filter.atTop (nhds (len60 d x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  obtain ⟨herr_lo, herr_hi⟩ := rt60_len_err d x n
  have hdiff_nonneg : (0 : ℝ) ≤ rate60 d x n - len60 d x := by linarith
  have hdiff_le : rate60 d x n - len60 d x ≤ 1 / (den60 n : ℝ) := by linarith
  rw [abs_of_nonneg hdiff_nonneg]
  have hN_le_n : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_lt_den : (n : ℝ) < (den60 n : ℝ) := Nat.cast_lt.mpr (rt60_lt_den n)
  have hlt : 1 / ε < (den60 n : ℝ) := lt_trans hN (lt_of_le_of_lt hN_le_n hn_lt_den)
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have h1 : 1 < (den60 n : ℝ) * ε := by
    have hmul : 1 / ε * ε < (den60 n : ℝ) * ε := mul_lt_mul_of_pos_right hlt hε
    have hcan : 1 / ε * ε = 1 := rt60_div_mul_cancel 1 (ne_of_gt hε)
    linarith
  have h2 : 1 / (den60 n : ℝ) * (den60 n : ℝ) < ε * (den60 n : ℝ) := by
    rw [rt60_div_mul_cancel 1 (ne_of_gt hden_pos), mul_comm]
    exact h1
  have hinv : 1 / (den60 n : ℝ) < ε := by
    by_contra hle
    have hle' : ε ≤ 1 / (den60 n : ℝ) := not_lt.mp hle
    have h3 : ε * (den60 n : ℝ) ≤ 1 / (den60 n : ℝ) * (den60 n : ℝ) :=
      mul_le_mul_of_nonneg_right hle' (le_of_lt hden_pos)
    linarith
  exact lt_of_le_of_lt hdiff_le hinv

theorem len_bound60 {r : Res UI60} (d : Dy60 r) (x : UI60) : len60 d x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold len60
  exact Set.mem_Icc.mpr
    ⟨le_ciInf (rt60_rate_nonneg d x),
     le_trans (ciInf_le (rt60_rate_bddBelow d x) 0) (rt60_rate_le_one d x 0)⟩

theorem len_err60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n - 1 / (den60 n : ℝ) ≤ len60 d x ∧ len60 d x ≤ rate60 d x n :=
  rt60_len_err d x n

theorem tick_bounds60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    tick60 d x n ≤ den60 n :=
  (tick_le60 d x n (den60 n)).mpr (((d.threshold n (den60 n)).mpr le_rfl).le.trans bot_le)

theorem rtprod60_pow_not_le {r : Res UI60} (d : Dy60 r) (n a b : ℕ)
    (ha : a < den60 n) (hab : a < b) :
    ¬ pow60 r (d.u n) a ≤ pow60 r (d.u n) b := by
  intro hle
  have hab1 : a + 1 ≤ b := by omega
  have h1 : pow60 r (d.u n) a ≤ pow60 r (d.u n) (a + 1) :=
    hle.trans (nil60_pow60_anti r (d.u n) hab1)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, a + 1 + q = den60 n := ⟨den60 n - (a + 1), by omega⟩
  have hmul : pow60 r (d.u n) (a + q) ≤ pow60 r (d.u n) (den60 n) := by
    rw [← hq, nil60_pow60_add r (d.u n) a q, nil60_pow60_add r (d.u n) (a + 1) q]
    exact res_mono r h1 le_rfl
  have hden : pow60 r (d.u n) (den60 n) = ⊥ := (d.threshold n (den60 n)).mpr le_rfl
  have hbot : pow60 r (d.u n) (a + q) = ⊥ := le_antisymm (hmul.trans hden.le) bot_le
  have hge : 2 ^ (n + 1) ≤ a + q := (d.threshold n (a + q)).mp hbot
  have hq' : a + 1 + q = 2 ^ (n + 1) := hq
  omega

theorem rtprod60_le_tick_of_le_pow {r : Res UI60} (d : Dy60 r) (z : UI60) (n s : ℕ)
    (hz : z ≤ pow60 r (d.u n) s) :
    min (den60 n) s ≤ tick60 d z n := by
  by_contra h
  have hlt : tick60 d z n < min (den60 n) s := not_le.mp h
  have h1 : tick60 d z n < den60 n := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : tick60 d z n < s := lt_of_lt_of_le hlt (min_le_right _ _)
  have hle : pow60 r (d.u n) (tick60 d z n) ≤ pow60 r (d.u n) s :=
    ((tick_le60 d z n (tick60 d z n)).mp le_rfl).trans hz
  exact rtprod60_pow_not_le d n (tick60 d z n) s h1 h2 hle

theorem rtprod60_le_pow_pred_tick {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    x ≤ pow60 r (d.u n) (tick60 d x n - 1) := by
  by_cases h0 : tick60 d x n = 0
  · rw [h0, Nat.zero_sub]
    change x ≤ ⊤
    exact le_top
  · have hnot : ¬ tick60 d x n ≤ tick60 d x n - 1 := by omega
    have hnotpow : ¬ pow60 r (d.u n) (tick60 d x n - 1) ≤ x := fun hle =>
      hnot ((tick_le60 d x n (tick60 d x n - 1)).mpr hle)
    exact le_of_lt (not_le.mp hnotpow)

theorem rtprod60_tick_mul_le {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    tick60 d (r.mul x y) n ≤ min (den60 n) (tick60 d x n + tick60 d y n) := by
  refine le_min (tick_bounds60 d (r.mul x y) n) ?_
  rw [tick_le60, nil60_pow60_add]
  exact res_mono r ((tick_le60 d x n (tick60 d x n)).mp le_rfl)
    ((tick_le60 d y n (tick60 d y n)).mp le_rfl)

theorem rtprod60_le_tick_mul_add {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    min (den60 n) (tick60 d x n + tick60 d y n) ≤ tick60 d (r.mul x y) n + 2 := by
  have hmul : r.mul x y ≤ pow60 r (d.u n) ((tick60 d x n - 1) + (tick60 d y n - 1)) := by
    rw [nil60_pow60_add]
    exact res_mono r (rtprod60_le_pow_pred_tick d x n) (rtprod60_le_pow_pred_tick d y n)
  have hmin : min (den60 n) ((tick60 d x n - 1) + (tick60 d y n - 1)) ≤ tick60 d (r.mul x y) n :=
    rtprod60_le_tick_of_le_pow d (r.mul x y) n ((tick60 d x n - 1) + (tick60 d y n - 1)) hmul
  have hstep : min (den60 n) (tick60 d x n + tick60 d y n) ≤
      min (den60 n) ((tick60 d x n - 1) + (tick60 d y n - 1)) + 2 := by
    by_cases h : den60 n ≤ (tick60 d x n - 1) + (tick60 d y n - 1)
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (Nat.le_add_right _ _)
    · rw [min_eq_right (le_of_lt (not_le.mp h))]
      exact (min_le_right _ _).trans (by omega)
  exact hstep.trans (Nat.add_le_add_right hmin 2)

theorem rtprod60_lt_den (n : ℕ) : n < den60 n := by
  dsimp [den60]
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem rtprod60_den_pos (n : ℕ) : (0 : ℝ) < (den60 n : ℝ) := by
  have h : 0 < den60 n := lt_of_le_of_lt (Nat.zero_le n) (rtprod60_lt_den n)
  exact Nat.cast_pos.mpr h

theorem rtprod60_rate_mul_le {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    rate60 d (r.mul x y) n ≤ min 1 (rate60 d x n + rate60 d y n) := by
  have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
  have htick := rtprod60_tick_mul_le d x y n
  refine le_min ?_ ?_
  · have h1 : (tick60 d (r.mul x y) n : ℝ) ≤ (den60 n : ℝ) :=
      Nat.cast_le.mpr (htick.trans (min_le_left _ _))
    dsimp [rate60]
    calc
      (tick60 d (r.mul x y) n : ℝ) / (den60 n : ℝ)
          ≤ (den60 n : ℝ) / (den60 n : ℝ) := div_le_div_of_nonneg_right h1 hden.le
      _ = 1 := div_self (ne_of_gt hden)
  · have h2 : (tick60 d (r.mul x y) n : ℝ) ≤ (tick60 d x n : ℝ) + (tick60 d y n : ℝ) := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (htick.trans (min_le_right _ _))
    dsimp [rate60]
    rw [← add_div]
    exact div_le_div_of_nonneg_right h2 hden.le

theorem rtprod60_le_rate_mul_add {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    min 1 (rate60 d x n + rate60 d y n) ≤ rate60 d (r.mul x y) n + 2 / (den60 n : ℝ) := by
  have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
  have htick := rtprod60_le_tick_mul_add d x y n
  have hcast : ((min (den60 n) (tick60 d x n + tick60 d y n) : ℕ) : ℝ) ≤
      (tick60 d (r.mul x y) n : ℝ) + 2 := by
    have h2 : ((tick60 d (r.mul x y) n + 2 : ℕ) : ℝ) = (tick60 d (r.mul x y) n : ℝ) + 2 := by
      rw [Nat.cast_add]
      norm_num
    rw [← h2]
    exact Nat.cast_le.mpr htick
  have hdiv : ((min (den60 n) (tick60 d x n + tick60 d y n) : ℕ) : ℝ) / (den60 n : ℝ) ≤
      rate60 d (r.mul x y) n + 2 / (den60 n : ℝ) := by
    dsimp [rate60]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcast hden.le
  refine le_trans ?_ hdiv
  by_cases h : den60 n ≤ tick60 d x n + tick60 d y n
  · rw [min_eq_left h, div_self (ne_of_gt hden)]
    exact min_le_left _ _
  · rw [min_eq_right (le_of_lt (not_le.mp h)), Nat.cast_add, add_div]
    dsimp [rate60]
    exact min_le_right _ _

theorem rtprod60_le_of_le_add_div {a b c : ℝ}
    (h : ∀ n : ℕ, a ≤ b + c / (den60 n : ℝ)) : a ≤ b := by
  by_contra hlt
  have hpos : 0 < a - b := sub_pos.mpr (not_le.mp hlt)
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have hlt_den : (n : ℝ) < (den60 n : ℝ) := Nat.cast_lt.mpr (rtprod60_lt_den n)
  have hcd : c / (a - b) < (den60 n : ℝ) := hn.trans hlt_den
  have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
  have h1 : c < (den60 n : ℝ) * (a - b) := by
    have hm := mul_lt_mul_of_pos_right hcd hpos
    rwa [div_mul_cancel₀ c (ne_of_gt hpos)] at hm
  have h2 : (a - b) * (den60 n : ℝ) ≤ c := by
    have hsub : a - b ≤ c / (den60 n : ℝ) := by linarith [h n]
    have hm := mul_le_mul_of_nonneg_right hsub hden.le
    rwa [div_mul_cancel₀ c (ne_of_gt hden)] at hm
  rw [mul_comm] at h2
  linarith

theorem len_mul60 {r : Res UI60} (d : Dy60 r) (x y : UI60) :
    len60 d (r.mul x y) = min 1 (len60 d x + len60 d y) := by
  apply le_antisymm
  · refine rtprod60_le_of_le_add_div (c := 2) fun n => ?_
    have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
    have hxy : len60 d (r.mul x y) ≤ rate60 d (r.mul x y) n := (len_err60 d (r.mul x y) n).2
    have hrate : rate60 d (r.mul x y) n ≤ min 1 (rate60 d x n + rate60 d y n) :=
      rtprod60_rate_mul_le d x y n
    have hx : rate60 d x n - 1 / (den60 n : ℝ) ≤ len60 d x := (len_err60 d x n).1
    have hy : rate60 d y n - 1 / (den60 n : ℝ) ≤ len60 d y := (len_err60 d y n).1
    refine hxy.trans (hrate.trans ?_)
    by_cases h : (1 : ℝ) ≤ len60 d x + len60 d y
    · rw [min_eq_left h]
      have h1 : min 1 (rate60 d x n + rate60 d y n) ≤ 1 := min_le_left _ _
      have hpos : (0 : ℝ) ≤ 2 / (den60 n : ℝ) := div_nonneg (by norm_num) hden.le
      linarith
    · rw [min_eq_right (le_of_lt (not_le.mp h))]
      have h2 : min 1 (rate60 d x n + rate60 d y n) ≤ rate60 d x n + rate60 d y n :=
        min_le_right _ _
      have htwo : 1 / (den60 n : ℝ) + 1 / (den60 n : ℝ) = 2 / (den60 n : ℝ) := by
        rw [← add_div]
        norm_num
      linarith
  · refine rtprod60_le_of_le_add_div (c := 3) fun n => ?_
    have hxy : rate60 d (r.mul x y) n - 1 / (den60 n : ℝ) ≤ len60 d (r.mul x y) :=
      (len_err60 d (r.mul x y) n).1
    have hrate : min 1 (rate60 d x n + rate60 d y n) ≤
        rate60 d (r.mul x y) n + 2 / (den60 n : ℝ) :=
      rtprod60_le_rate_mul_add d x y n
    have hx : len60 d x ≤ rate60 d x n := (len_err60 d x n).2
    have hy : len60 d y ≤ rate60 d y n := (len_err60 d y n).2
    have hmin : min 1 (len60 d x + len60 d y) ≤ min 1 (rate60 d x n + rate60 d y n) :=
      le_min (min_le_left _ _) ((min_le_right _ _).trans (add_le_add hx hy))
    have hthree : 2 / (den60 n : ℝ) + 1 / (den60 n : ℝ) = 3 / (den60 n : ℝ) := by
      rw [← add_div]
      norm_num
    linarith

theorem rtiso60_lt_den (n : ℕ) : n < den60 n := by
  unfold den60
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem rtiso60_den_pos (n : ℕ) : (0 : ℝ) < (den60 n : ℝ) := by
  have h : 0 < den60 n := by
    have := rtiso60_lt_den n
    omega
  exact Nat.cast_pos.mpr h

theorem rtiso60_mul_div_cancel (a b : ℝ) (ha : a ≠ 0) : a * b / a = b := by
  rw [mul_comm, mul_div_assoc, div_self ha, mul_one]

theorem rtiso60_cont_prod {f g : UI60 → UI60} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z : UI60 => (f z, g z)) := by
  fun_prop

theorem rtiso60_cont_mul_sq {r : Res UI60} (hc : Continuous (Function.uncurry r.mul)) (x : UI60) :
    Continuous (fun z : UI60 => r.mul (r.mul x z) z) := by
  have h1 : Continuous (fun z : UI60 => r.mul x z) :=
    hc.comp (rtiso60_cont_prod (f := fun _ : UI60 => x) continuous_const continuous_id)
  exact hc.comp (rtiso60_cont_prod h1 continuous_id)

theorem len_strict60 {r : Res UI60} (d : Dy60 r) (hc : Continuous (Function.uncurry r.mul)) :
    StrictAnti (len60 d) := by
  intro y x hyx
  have hval : Continuous (fun z : UI60 => ((r.mul (r.mul x z) z : UI60) : ℝ)) :=
    continuous_subtype_val.comp (rtiso60_cont_mul_sq hc x)
  have hlim : Filter.Tendsto (fun n => ((r.mul (r.mul x (d.u n)) (d.u n) : UI60) : ℝ))
      Filter.atTop (nhds (x : ℝ)) := by
    have htop : ((r.mul (r.mul x ⊤) ⊤ : UI60) : ℝ) = (x : ℝ) := by
      rw [r.unit, r.unit]
    rw [← htop]
    exact (hval.tendsto ⊤).comp d.lim
  have hyxR : (y : ℝ) < (x : ℝ) := Subtype.coe_lt_coe.mpr hyx
  have hmem : Set.Ioi (y : ℝ) ∈ nhds (x : ℝ) := isOpen_Ioi.mem_nhds hyxR
  have hev : ∀ᶠ n in Filter.atTop,
      (y : ℝ) < ((r.mul (r.mul x (d.u n)) (d.u n) : UI60) : ℝ) :=
    hlim.eventually hmem
  rcases Filter.eventually_atTop.mp hev with ⟨n, hn⟩
  have hyn : y < r.mul (r.mul x (d.u n)) (d.u n) :=
    Subtype.coe_lt_coe.mp (hn n le_rfl)
  have hxle : x ≤ pow60 r (d.u n) (tick60 d x n - 1) := by
    by_cases h0 : tick60 d x n = 0
    · rw [h0]
      exact le_top
    · rcases le_total x (pow60 r (d.u n) (tick60 d x n - 1)) with h | h
      · exact h
      · have hle' : tick60 d x n ≤ tick60 d x n - 1 :=
          (tick_le60 d x n (tick60 d x n - 1)).mpr h
        omega
  have hpow_le : r.mul (r.mul x (d.u n)) (d.u n) ≤ pow60 r (d.u n) (tick60 d x n + 1) := by
    have hstep1 : r.mul x (d.u n) ≤ pow60 r (d.u n) (tick60 d x n - 1 + 1) :=
      res_mono r hxle le_rfl
    have hstep2 : r.mul (r.mul x (d.u n)) (d.u n) ≤
        pow60 r (d.u n) (tick60 d x n - 1 + 1 + 1) :=
      res_mono r hstep1 le_rfl
    have hanti : pow60 r (d.u n) (tick60 d x n - 1 + 1 + 1) ≤
        pow60 r (d.u n) (tick60 d x n + 1) :=
      nil60_pow60_anti r (d.u n) (by omega)
    exact hstep2.trans hanti
  have hy_lt_pow : y < pow60 r (d.u n) (tick60 d x n + 1) := lt_of_lt_of_le hyn hpow_le
  have htick : tick60 d x n + 2 ≤ tick60 d y n := by
    have hnot : ¬ tick60 d y n ≤ tick60 d x n + 1 := by
      intro hle
      exact lt_irrefl y (lt_of_lt_of_le hy_lt_pow ((tick_le60 d y n (tick60 d x n + 1)).mp hle))
    omega
  have hx_err : len60 d x ≤ rate60 d x n := (len_err60 d x n).2
  have hy_err : rate60 d y n - 1 / (den60 n : ℝ) ≤ len60 d y := (len_err60 d y n).1
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  have htickR : (tick60 d x n : ℝ) + 2 ≤ (tick60 d y n : ℝ) := by
    exact_mod_cast htick
  have hgap : (0 : ℝ) < ((tick60 d y n : ℝ) - 1 - (tick60 d x n : ℝ)) / (den60 n : ℝ) :=
    div_pos (by linarith) hden_pos
  have hsplit : ((tick60 d y n : ℝ) - 1 - (tick60 d x n : ℝ)) / (den60 n : ℝ) =
      rate60 d y n - 1 / (den60 n : ℝ) - rate60 d x n := by
    unfold rate60
    rw [sub_div, sub_div]
  linarith

theorem rtiso60_len_top {r : Res UI60} (d : Dy60 r) : len60 d ⊤ = 0 := by
  have ht0 : tick60 d ⊤ 0 = 0 := by
    have hle : tick60 d ⊤ 0 ≤ 0 := (tick_le60 d ⊤ 0 0).mpr le_top
    omega
  have hle0 : len60 d ⊤ ≤ 0 := by
    have h1 : len60 d ⊤ ≤ rate60 d ⊤ 0 := (len_err60 d ⊤ 0).2
    unfold rate60 at h1
    rw [ht0] at h1
    simpa using h1
  have hge0 : 0 ≤ len60 d ⊤ := (len_bound60 d ⊤).1
  linarith

theorem rtiso60_len_bot {r : Res UI60} (d : Dy60 r) : len60 d ⊥ = 1 := by
  have hrate : rate60 d ⊥ = fun _ => (1 : ℝ) := by
    funext n
    have htick_ge : den60 n ≤ tick60 d ⊥ n := by
      have hpow : pow60 r (d.u n) (tick60 d ⊥ n) ≤ ⊥ :=
        (tick_le60 d ⊥ n (tick60 d ⊥ n)).mp le_rfl
      have hbot : pow60 r (d.u n) (tick60 d ⊥ n) = ⊥ := le_bot_iff.mp hpow
      exact (d.threshold n (tick60 d ⊥ n)).mp hbot
    have htick_eq : tick60 d ⊥ n = den60 n :=
      le_antisymm (tick_bounds60 d ⊥ n) htick_ge
    unfold rate60
    rw [htick_eq]
    exact div_self (rtiso60_den_pos n).ne'
  have hconst : Filter.Tendsto (rate60 d ⊥) Filter.atTop (nhds (1 : ℝ)) := by
    rw [hrate]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (lim_rate60 d ⊥) hconst

theorem rtiso60_len_pow {r : Res UI60} (d : Dy60 r) (x : UI60) (k : ℕ) :
    len60 d (pow60 r x k) = min 1 ((k : ℝ) * len60 d x) := by
  induction k with
  | zero =>
    change len60 d ⊤ = min 1 (((0 : ℕ) : ℝ) * len60 d x)
    rw [rtiso60_len_top d, Nat.cast_zero, zero_mul, min_eq_right zero_le_one]
  | succ k ih =>
    change len60 d (r.mul (pow60 r x k) x) = min 1 (((k + 1 : ℕ) : ℝ) * len60 d x)
    rw [len_mul60 d (pow60 r x k) x, ih]
    have hx0 : 0 ≤ len60 d x := (len_bound60 d x).1
    have hcast : ((k + 1 : ℕ) : ℝ) * len60 d x = (k : ℝ) * len60 d x + len60 d x := by
      push_cast
      ring
    rw [hcast]
    rcases le_total ((k : ℝ) * len60 d x) 1 with hle | hge
    · rw [min_eq_right hle]
    · rw [min_eq_left hge]
      have h1 : 1 ≤ 1 + len60 d x := by linarith
      have h2 : 1 ≤ (k : ℝ) * len60 d x + len60 d x := by linarith
      rw [min_eq_left h1, min_eq_left h2]

theorem rtiso60_len_u {r : Res UI60} (d : Dy60 r) (n : ℕ) :
    len60 d (d.u n) = 1 / (den60 n : ℝ) := by
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  have hle : len60 d (d.u n) ≤ 1 / (den60 n : ℝ) := by
    have htick : tick60 d (d.u n) n ≤ 1 :=
      (tick_le60 d (d.u n) n 1).mpr (nil60_pow60_one r (d.u n)).le
    have htickR : (tick60 d (d.u n) n : ℝ) ≤ 1 := by exact_mod_cast htick
    have herr : len60 d (d.u n) ≤ rate60 d (d.u n) n := (len_err60 d (d.u n) n).2
    have hdiff : (0 : ℝ) ≤ (1 - (tick60 d (d.u n) n : ℝ)) / (den60 n : ℝ) :=
      div_nonneg (by linarith) hden_pos.le
    rw [sub_div] at hdiff
    unfold rate60 at herr
    linarith
  have hge : 1 / (den60 n : ℝ) ≤ len60 d (d.u n) := by
    have hbot : pow60 r (d.u n) (den60 n) = ⊥ :=
      (d.threshold n (den60 n)).mpr le_rfl
    have h1 : (1 : ℝ) = min 1 ((den60 n : ℝ) * len60 d (d.u n)) := by
      calc
        (1 : ℝ) = len60 d ⊥ := (rtiso60_len_bot d).symm
        _ = len60 d (pow60 r (d.u n) (den60 n)) := by rw [hbot]
        _ = _ := rtiso60_len_pow d (d.u n) (den60 n)
    have hmul : (1 : ℝ) ≤ (den60 n : ℝ) * len60 d (d.u n) :=
      h1.le.trans (min_le_right _ _)
    have hdiff : (0 : ℝ) ≤ ((den60 n : ℝ) * len60 d (d.u n) - 1) / (den60 n : ℝ) :=
      div_nonneg (by linarith) hden_pos.le
    rw [sub_div, rtiso60_mul_div_cancel _ _ hden_pos.ne'] at hdiff
    linarith
  exact le_antisymm hle hge

theorem rtiso60_len_pow_u {r : Res UI60} (d : Dy60 r) (n k : ℕ) (hk : k ≤ den60 n) :
    len60 d (pow60 r (d.u n) k) = (k : ℝ) / (den60 n : ℝ) := by
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  rw [rtiso60_len_pow d (d.u n) k, rtiso60_len_u d n, ← mul_div_assoc, mul_one]
  have hkR : (k : ℝ) ≤ (den60 n : ℝ) := by exact_mod_cast hk
  have hdiff : (0 : ℝ) ≤ ((den60 n : ℝ) - (k : ℝ)) / (den60 n : ℝ) :=
    div_nonneg (by linarith) hden_pos.le
  rw [sub_div, div_self hden_pos.ne'] at hdiff
  have hle1 : (k : ℝ) / (den60 n : ℝ) ≤ 1 := by linarith
  exact min_eq_right hle1

theorem rtiso60_exists_dyadic {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n k : ℕ, k ≤ den60 n ∧ a < (k : ℝ) / (den60 n : ℝ) ∧ (k : ℝ) / (den60 n : ℝ) < b := by
  have hba : 0 < b - a := by linarith
  rcases exists_nat_gt (1 / (b - a)) with ⟨n, hn⟩
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  have hnd : (n : ℝ) < (den60 n : ℝ) := by exact_mod_cast rtiso60_lt_den n
  have hinv_lt : 1 / (b - a) < (den60 n : ℝ) := lt_trans hn hnd
  have h1_lt : (1 : ℝ) < (den60 n : ℝ) * b - (den60 n : ℝ) * a := by
    have hpos : (0 : ℝ) < ((den60 n : ℝ) - 1 / (b - a)) * (b - a) :=
      mul_pos (by linarith) hba
    rw [sub_mul, mul_comm (1 / (b - a)) (b - a), ← mul_div_assoc, mul_one,
        div_self hba.ne', mul_sub] at hpos
    linarith
  let k : ℕ := Nat.floor ((den60 n : ℝ) * a) + 1
  have hk_eq : (k : ℝ) = (Nat.floor ((den60 n : ℝ) * a) : ℝ) + 1 := by
    change ((Nat.floor ((den60 n : ℝ) * a) + 1 : ℕ) : ℝ) = _
    rw [Nat.cast_add, Nat.cast_one]
  have hka : (den60 n : ℝ) * a < (k : ℝ) := by
    have hlt : (den60 n : ℝ) * a < (Nat.floor ((den60 n : ℝ) * a) : ℝ) + 1 :=
      Nat.lt_floor_add_one ((den60 n : ℝ) * a)
    linarith
  have hkb : (k : ℝ) < (den60 n : ℝ) * b := by
    have hfl : (Nat.floor ((den60 n : ℝ) * a) : ℝ) ≤ (den60 n : ℝ) * a :=
      Nat.floor_le (mul_nonneg hden_pos.le ha)
    linarith
  have hk_le : k ≤ den60 n := by
    have hdb : (0 : ℝ) ≤ (den60 n : ℝ) * (1 - b) :=
      mul_nonneg hden_pos.le (by linarith)
    rw [mul_sub, mul_one] at hdb
    have hk_ltR : (k : ℝ) < (den60 n : ℝ) := by linarith
    have hk_lt : k < den60 n := by exact_mod_cast hk_ltR
    omega
  have ha_lt : a < (k : ℝ) / (den60 n : ℝ) := by
    have hpos : (0 : ℝ) < ((k : ℝ) - (den60 n : ℝ) * a) / (den60 n : ℝ) :=
      div_pos (by linarith) hden_pos
    rw [sub_div, rtiso60_mul_div_cancel _ _ hden_pos.ne'] at hpos
    linarith
  have hb_gt : (k : ℝ) / (den60 n : ℝ) < b := by
    have hpos : (0 : ℝ) < ((den60 n : ℝ) * b - (k : ℝ)) / (den60 n : ℝ) :=
      div_pos (by linarith) hden_pos
    rw [sub_div, rtiso60_mul_div_cancel _ _ hden_pos.ne'] at hpos
    linarith
  exact ⟨n, k, hk_le, ha_lt, hb_gt⟩

theorem len_surj60 {r : Res UI60} (d : Dy60 r) (hc : Continuous (Function.uncurry r.mul)) :
    ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → ∃ x : UI60, len60 d x = t := by
  intro t ht
  have hstrict : StrictAnti (len60 d) := len_strict60 d hc
  let S : Set UI60 := {y : UI60 | t ≤ len60 d y}
  let x : UI60 := sSup S
  refine ⟨x, ?_⟩
  rcases lt_trichotomy (len60 d x) t with hlt | heq | hgt
  · exfalso
    rcases rtiso60_exists_dyadic (len_bound60 d x).1 hlt ht.2 with ⟨n, k, hk, h1, h2⟩
    let z : UI60 := pow60 r (d.u n) k
    have hz : len60 d z = (k : ℝ) / (den60 n : ℝ) := rtiso60_len_pow_u d n k hk
    have hxz : x ≤ z := sSup_le fun y hy => by
      have hty : t ≤ len60 d y := hy
      rcases le_total y z with h | h
      · exact h
      · have hle : len60 d y ≤ len60 d z := hstrict.antitone h
        linarith
    have hle : len60 d z ≤ len60 d x := hstrict.antitone hxz
    linarith
  · exact heq
  · exfalso
    rcases rtiso60_exists_dyadic ht.1 hgt (len_bound60 d x).2 with ⟨n, k, hk, h1, h2⟩
    let z : UI60 := pow60 r (d.u n) k
    have hz : len60 d z = (k : ℝ) / (den60 n : ℝ) := rtiso60_len_pow_u d n k hk
    have hzS : z ∈ S := by
      change t ≤ len60 d z
      linarith
    have hzx : z ≤ x := le_sSup hzS
    have hle : len60 d x ≤ len60 d z := hstrict.antitone hzx
    linarith

def LukIso60 (r : Res UI60) (e : UI60 ≃o UI60) :=
  ∀ x y : UI60, (e (r.mul x y)).val = max 0 ((e x).val + (e y).val - 1)

theorem lukNeg60 (r : Res UI60) (e : UI60 ≃o UI60) (he : LukIso60 r e) (x : UI60) :
    (e (negL r x)).val = 1 - (e x).val := by
  have law (y : UI60) : y ≤ negL r x ↔ (e y).val ≤ 1 - (e x).val := by
    rw [negL,← r.adj,← e.le_iff_le,e.map_bot]
    change (e (r.mul y x)).val ≤ (⊥ : UI60).val ↔ _
    rw [he,nil60_coe_bot,max_le_iff,and_iff_right le_rfl,sub_nonpos,le_sub_iff_add_le]
  refine le_antisymm ((law _).mp le_rfl) ?_
  let c : UI60 := ⟨1 - (e x).val,sub_nonneg.mpr (e x).property.2,sub_le_self _ (e x).property.1⟩
  have z := (law (e.symm c)).mpr (by rw [e.apply_symm_apply])
  have w := e.monotone z
  rw [e.apply_symm_apply] at w
  exact w

theorem lukIso60_of_dn (r : Res UI60) (hc : Continuous (Function.uncurry r.mul)) (h : DoubleNeg r) :
    ∃ e, LukIso60 r e := by
  obtain ⟨u,a,b,c,f⟩ := grid60 r h hc
  let d : Dy60 r := ⟨u,a,b,c,f⟩
  let t : UI60 → UI60 := fun x =>
    ⟨1 - len60 d x,sub_nonneg.mpr (len_bound60 d x).2,sub_le_self _ (len_bound60 d x).1⟩
  have strict : StrictMono t := fun _ _ z => sub_lt_sub_left (len_strict60 d hc z) 1
  have onto : Function.Surjective t := by
    intro v
    obtain ⟨x,hx⟩ := len_surj60 d hc (1-v.val)
      ⟨sub_nonneg.mpr v.property.2,sub_le_self _ v.property.1⟩
    refine ⟨x,Subtype.ext ?_⟩
    change 1 - len60 d x = v.val
    rw [hx,sub_sub_cancel]
  let e : UI60 ≃o UI60 := { toEquiv := Equiv.ofBijective t ⟨strict.injective,onto⟩
                            map_rel_iff' := strict.le_iff_le }
  refine ⟨e,fun x y => ?_⟩
  change 1 - len60 d (r.mul x y) = max 0 ((1 - len60 d x) + (1 - len60 d y) - 1)
  rw [len_mul60,min_def,max_def]
  split_ifs <;> linarith

def isLuk52 (r : Res U52) : Prop := ∃ e : U52 ≃o U52, LukIso60 r e

noncomputable def negSup52 (r : Res U52) : U52 :=
  ⨆ a : Set.Ioi (⊥ : U52), negL r a.val

theorem dbl52 (r : Res U52) (a : U52) : a ≤ negL r (negL r a) :=
  (grid60_le_neg_comm r).mpr le_rfl

theorem triple52 (r : Res U52) (a : U52) : negL r (negL r (negL r a)) = negL r a :=
  le_antisymm (grid60_neg_anti r (dbl52 r a)) (dbl52 r _)

theorem lowerFix52 (r : Res U52) (hc : Continuous (Function.uncurry r.mul))
    {t c u : U52} (ht : r.mul t c = c) (hu : u ≤ c) : r.mul t u = u := by
  obtain ⟨v,hv⟩ := nil60_divisible r hc hu
  rw [← hv,← r.assoc,ht]

theorem resFix52 (r : Res U52) (hc : Continuous (Function.uncurry r.mul))
    {t c : U52} (h : r.imp t c = c) (low : c < ⊤) : r.mul t c = c := by
  have le : c ≤ t := le_of_not_gt fun gt =>
    low.ne (h.symm.trans ((res_top r t c).mpr gt.le))
  obtain ⟨d,e⟩ := nil60_divisible r hc le
  have hd : d ≤ c := by
    nth_rw 1 [← h]
    rw [← r.adj,r.comm,e]
  apply le_antisymm
  · rw [r.comm]; exact nil60_mul_le_left r _ _
  · exact e.ge.trans (res_mono r le_rfl hd)

theorem topNeg52 (r : Res U52) (hc : Continuous (Function.uncurry r.mul))
    (ht : negSup52 r = ⊤) : DoubleNeg r := by
  intro a
  by_contra bad
  let b := negL r (negL r a)
  have hab : a < b := lt_of_le_of_ne (dbl52 r a) (Ne.symm bad)
  obtain ⟨t,he⟩ := nil60_divisible r hc hab.le
  have ht1 : t < ⊤ := lt_top_iff_ne_top.mpr fun h => hab.ne (by rw [h,r.unit] at he; exact he.symm)
  have ht2 : t < negSup52 r := by rwa [ht]
  obtain ⟨u,hu⟩ := lt_iSup_iff.mp ht2
  let c := negL r b
  have hc1 : c < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    (lt_of_le_of_lt bot_le hab).not_ge ((res_top r b ⊥).mp h)
  have eq : r.imp t c = c := by
    change r.imp t (r.imp b ⊥) = negL r (negL r (negL r a))
    rw [← res_curry,r.comm t b,he,triple52]
    rfl
  have z : r.mul u.val t = ⊥ := by
    rw [r.comm]
    exact (grid60_mul_eq_bot_iff r _ _).mpr hu.le
  have uc : u.val ≤ c := by
    rw [← eq,← r.adj,z]
    exact bot_le
  have fix := lowerFix52 r hc (resFix52 r hc eq hc1) uc
  rw [r.comm,z] at fix
  exact (show ⊥ < u.val from u.property).ne fix

def claim_32 : Prop := ∀ (r : Res U52), Continuous (Function.uncurry r.mul) →
    ∀ e a : U52, ⊥ < e → r.mul e e = e → e ≤ a →
      (∀ b, r.mul a b = ⊥ → b = ⊥) ∧ negL r a = ⊥

theorem prove_claim_32 : claim_32 := by
  intro r hc e a he fi le
  have nozero (b : U52) (h : r.mul a b = ⊥) : b = ⊥ := by
    have h0 := (res_mono r le (le_refl b)).trans h.le
    rcases le_total b e with hb|h'
    · rw [nil60_idemp_mul_eq r hc fi hb] at h0
      exact le_bot_iff.mp h0
    · have low := res_mono r (le_refl e) h'
      rw [fi] at low
      exact False.elim (he.not_ge (low.trans h0))
  refine ⟨nozero,nozero _ ?_⟩
  rw [r.comm]
  exact (grid60_mul_eq_bot_iff r _ _).mpr le_rfl

def claim_33 : Prop := ∀ r : Res U52, Continuous (Function.uncurry r.mul) →
    (DoubleNeg r ↔ isLuk52 r) ∧
    (¬isLuk52 r → negSup52 r < ⊤) ∧
    ∀ a, bImp52 r a ⊥ = negL r a

theorem prove_claim_33 : claim_33 := by
  intro r hc
  refine ⟨⟨lukIso60_of_dn r hc,?_⟩,fun h => lt_top_iff_ne_top.mpr
    (fun eq => h (lukIso60_of_dn r hc (topNeg52 r hc eq))),?_⟩
  · rintro ⟨e,he⟩ x
    apply e.injective
    apply Subtype.ext
    rw [lukNeg60 r e he,lukNeg60 r e he,sub_sub_cancel]
  · intro a
    rw [bImp52,(res_top r ⊥ a).mpr bot_le,inf_top_eq]
    rfl

def closedLevel52 (f : ℝ → U52) : Prop := ∀ t : U52, IsClosed {x : ℝ | t ≤ f x}

theorem closedLevel52_iff (f : ℝ → U52) :
    closedLevel52 f ↔ fp52_IsUSC (fun x => (f x).val) := by
  constructor
  · intro h a
    by_cases low : 0 ≤ a
    · by_cases hi : a ≤ 1
      · exact h ⟨a,low,hi⟩
      · have eq : {x : ℝ | a ≤ (f x).val} = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx => hi ((show a ≤ (f x).val from hx).trans (f x).property.2)
        rw [eq]
        exact isClosed_empty
    · have eq : {x : ℝ | a ≤ (f x).val} = Set.univ :=
        Set.eq_univ_of_forall fun x => (le_of_not_ge low).trans (f x).property.1
      rw [eq]
      exact isClosed_univ
  · intro h a
    exact h a.val

theorem zeroEq52 (e : U52 ≃o U52) (u : FN52) :
    fp52_levelZero (fun x => (e (val52 u x)).val) = fp52_levelZero u.val := by
  unfold fp52_levelZero
  congr 1
  ext x
  change (⊥ : U52) < e (val52 u x) ↔ (⊥ : U52) < val52 u x
  nth_rw 1 [← e.map_bot]; exact e.lt_iff_lt

theorem coreEq52 (e : U52 ≃o U52) (u : FN52) :
    fp52_levelSet (fun x => (e (val52 u x)).val) 1 = fp52_levelSet u.val 1 := by
  ext x
  change (⊤ : U52) ≤ e (val52 u x) ↔ (⊤ : U52) ≤ val52 u x
  nth_rw 1 [← e.map_top]; exact e.le_iff_le

noncomputable def regrade52 (e : U52 ≃o U52) (u : FN52) : FN52 := by
  refine ⟨fun x => (e (val52 u x)).val,fun x => (e (val52 u x)).property,?_,?_,?_,?_⟩
  · refine ⟨peak52 u,?_⟩
    rw [(ispeak52 u).1,e.map_top]
    rfl
  · intro x y a ha hb
    change e (val52 u x) ⊓ e (val52 u y) ≤ e (val52 u _)
    rw [← e.map_inf]
    exact e.monotone (show min (val52 u x) (val52 u y) ≤ val52 u _ from
      u.property.convex x y a ha hb)
  · apply (closedLevel52_iff (fun x => e (val52 u x))).mp
    intro t
    have h : {x | t ≤ e (val52 u x)} = {x | e.symm t ≤ val52 u x} :=
      Set.ext fun _ => e.symm_apply_le.symm
    dsimp only
    rw [h]
    exact u.property.usc (e.symm t).val
  · rw [zeroEq52]
    exact u.property.compact_support

theorem regrade52_val (e : U52 ≃o U52) (u : FN52) (x : ℝ) :
    val52 (regrade52 e u) x = e (val52 u x) := rfl

theorem regrade52_cancel (e : U52 ≃o U52) (u : FN52) :
    regrade52 e (regrade52 e.symm u) = u := by
  apply val52_inj
  funext x
  rw [regrade52_val,regrade52_val,e.apply_symm_apply]

theorem regrade52_peak (e : U52 ≃o U52) (u : FN52) :
    peak52 (regrade52 e u) = peak52 u := congrArg sInf (coreEq52 e u)

theorem regrade52_branches (e : U52 ≃o U52) (u : FN52) (x : ℝ) :
    l52 (regrade52 e u) x = e (l52 u x) ∧ r52 (regrade52 e u) x = e (r52 u x) := by
  unfold l52 r52 fzbi_uLeft fzbi_uRight
  rw [regrade52_peak,regrade52_val]
  split_ifs <;> simp

def hom52 (r t : Res U52) (e : U52 ≃o U52) :=
  ∀ a b, e (r.mul a b) = t.mul (e a) (e b)

theorem residHom52 (r t : Res U52) (e : U52 ≃o U52) (h : hom52 r t e) (a b : U52) :
    e (r.imp a b) = t.imp (e a) (e b) := by
  apply eq_of_forall_le_iff
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [e.le_iff_le,← r.adj,← t.adj,← h,e.le_iff_le]

theorem orderHom52 (r t : Res U52) (e : U52 ≃o U52) (h : hom52 r t e) (u v : FN52) :
    e (P52 r u v) = P52 t (regrade52 e u) (regrade52 e v) := by
  change e (⨅ x : ℝ, r.imp (l52 v x) (l52 u x) ⊓ r.imp (r52 u x) (r52 v x)) =
    ⨅ x : ℝ, t.imp (l52 (regrade52 e v) x) (l52 (regrade52 e u) x) ⊓
      t.imp (r52 (regrade52 e u) x) (r52 (regrade52 e v) x)
  rw [e.map_iInf]
  apply iInf_congr
  intro x
  rw [e.map_inf,residHom52 r t e h,residHom52 r t e h,
    (regrade52_branches e v x).1,(regrade52_branches e u x).1,
    (regrade52_branches e u x).2,(regrade52_branches e v x).2]

theorem regradeCau52 (r t : Res U52) (e : U52 ≃o U52) (h : hom52 r t e)
    {D : Type} [Preorder D] (x : D → FN52) :
    CauchyNet (P52 r) x ↔ CauchyNet (P52 t) (fun i => regrade52 e (x i)) := by
  unfold CauchyNet
  rw [← e.injective.eq_iff]
  simp only [e.map_iSup,e.map_iInf,e.map_top,orderHom52 r t e h]

theorem regradeBi52 (r t : Res U52) (e : U52 ≃o U52) (h : hom52 r t e)
    {D : Type} [Preorder D] (x : D → FN52) (a : FN52) (ha : BiLimit (P52 r) x a) :
    BiLimit (P52 t) (fun i => regrade52 e (x i)) (regrade52 e a) := by
  intro y
  obtain ⟨z,rfl⟩ : ∃ z, regrade52 e z = y := ⟨_,regrade52_cancel e y⟩
  have h1 := congrArg e (ha z).1
  have h2 := congrArg e (ha z).2
  unfold fzlim_liminf at *
  simp only [e.map_iSup,e.map_iInf,orderHom52 r t e h] at h1 h2
  exact ⟨h1,h2⟩

def claim_34 : Prop := ∀ (r t : Res U52) (e : U52 ≃o U52), hom52 r t e →
  (∀ a b, e (r.imp a b) = t.imp (e a) (e b)) ∧
  (∀ (u : FN52) (x : ℝ), l52 (regrade52 e u) x = e (l52 u x) ∧
    r52 (regrade52 e u) x = e (r52 u x)) ∧
  (∀ u v, e (P52 r u v) = P52 t (regrade52 e u) (regrade52 e v)) ∧
  (∀ (D : Type) [Preorder D] (x : D → FN52),
    (CauchyNet (P52 r) x ↔ CauchyNet (P52 t) (fun i => regrade52 e (x i))) ∧
    (∀ a, BiLimit (P52 r) x a → BiLimit (P52 t) (fun i => regrade52 e (x i)) (regrade52 e a)))

theorem prove_claim_34 : claim_34 :=
  fun r t e h => ⟨residHom52 r t e h,regrade52_branches e,orderHom52 r t e h,
    fun _ _ x => ⟨regradeCau52 r t e h x,regradeBi52 r t e h x⟩⟩

def claim_35 : Prop := ∀ (r : Res U52) (e : U52 ≃o U52), LukIso60 r e →
  CauchyNet (P52 r) (fun n => regrade52 e.symm (expSeq52 n)) ∧
  (¬∃ a, BiLimit (P52 r) (fun n => regrade52 e.symm (expSeq52 n)) a) ∧
  ¬ Complete52 (P52 r)

theorem prove_claim_35 : claim_35 := by
  intro r e h
  have hom : hom52 r lukRes52 e := fun a b => Subtype.ext (h a b)
  let v := fun n => regrade52 e.symm (expSeq52 n)
  have hc : CauchyNet (P52 r) v := by
    apply (regradeCau52 r lukRes52 e hom v).mpr
    simp only [v,regrade52_cancel]
    exact prove_claim_24.2.2.2
  have hb : ¬∃ a, BiLimit (P52 r) v a := by
    rintro ⟨a,ha⟩
    have b := regradeBi52 r lukRes52 e hom v a ha
    simp only [v,regrade52_cancel] at b
    exact prove_claim_25.1 ⟨_,b⟩
  exact ⟨hc,hb,fun c => hb (c ℕ v hc)⟩

noncomputable def conj52 (r : Res U52) (e : U52 ≃o U52) : Res U52 where
  mul x y := e.symm (r.mul (e x) (e y))
  imp x y := e.symm (r.imp (e x) (e y))
  comm x y := by rw [r.comm]
  assoc x y z := by rw [e.apply_symm_apply,e.apply_symm_apply,r.assoc]
  unit x := by rw [e.map_top,r.unit,e.symm_apply_apply]
  adj := by
    intro a b c
    rw [e.symm_apply_le,e.le_symm_apply,r.adj]

theorem conj52_cont (r : Res U52) (e : U52 ≃o U52) (h : Continuous (Function.uncurry r.mul)) :
    Continuous (Function.uncurry (conj52 r e).mul) :=
  e.symm.continuous.comp (h.comp ((e.continuous.comp continuous_fst).prodMk
    (e.continuous.comp continuous_snd)))

theorem conj52_hom (r : Res U52) (e : U52 ≃o U52) : hom52 (conj52 r e) r e :=
  fun _ _ => e.apply_symm_apply _

theorem luk52_cont : Continuous (Function.uncurry lukRes52.mul) := by
  change Continuous (fun p : U52 × U52 => lukMul52 p.1 p.2)
  unfold lukMul52
  fun_prop

noncomputable def square52 (x : U52) : U52 :=
  ⟨x.val*x.val,unitInterval.mul_mem x.property x.property⟩

noncomputable def sqOrder52 : U52 ≃o U52 :=
  StrictMono.orderIsoOfSurjective square52
    (by
      intro x y h
      change x.val * x.val < y.val * y.val
      have h0 : x.val < y.val := h
      nlinarith [x.property.1])
    (by
      intro x
      refine ⟨⟨Real.sqrt x.val,Real.sqrt_nonneg _,Real.sqrt_le_one.mpr x.property.2⟩,?_⟩
      exact Subtype.ext (Real.mul_self_sqrt x.property.1))

noncomputable def block52 (a : U52) (x : ℝ) : U52 :=
  if x = 0 then ⊤ else if x ∈ Set.Icc (0:ℝ) 1 then a else ⊥

theorem block52_cut (a t : U52) :
    {x | t ≤ block52 a x} = if t = ⊥ then Set.univ else
      if t ≤ a then Set.Icc (0:ℝ) 1 else {0} := by
  ext x
  by_cases z : x = 0
  · subst x
    split_ifs <;> simp [block52]
  · by_cases h : x ∈ Set.Icc (0:ℝ) 1
    · rw [Set.mem_ofPred_eq,block52,ite_eq_right z,ite_eq_left h]
      split_ifs with b c
      · rw [b]; exact iff_of_true bot_le (Set.mem_univ _)
      · exact iff_of_true c h
      · exact iff_of_false c z
    · rw [Set.mem_ofPred_eq,block52,ite_eq_right z,ite_eq_right h]
      split_ifs <;> simp only [Set.mem_univ,h,Set.mem_singleton_iff,le_bot_iff] <;> grind

noncomputable def blockFN52 (a : U52) : FN52 := by
  refine ⟨fun x => (block52 a x).val,fun x => (block52 a x).property,⟨0,?_⟩,?_,?_,?_⟩
  · rw [block52,ite_eq_left rfl]; rfl
  · intro x y l hl hu
    let t := min (block52 a x) (block52 a y)
    have cv : Convex ℝ {x | t ≤ block52 a x} := by
      rw [block52_cut]
      split_ifs
      · exact convex_univ
      · exact convex_Icc _ _
      · exact convex_singleton _
    have hx : x ∈ {x | t ≤ block52 a x} := min_le_left (block52 a x) (block52 a y)
    have hy : y ∈ {x | t ≤ block52 a x} := min_le_right (block52 a x) (block52 a y)
    exact cv hx hy hl (sub_nonneg.mpr hu) (add_sub_cancel _ _)
  · apply (closedLevel52_iff (block52 a)).mp
    intro t
    rw [block52_cut]
    split_ifs
    · exact isClosed_univ
    · exact isClosed_Icc
    · exact isClosed_singleton
  · unfold fp52_levelZero
    apply (isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change 0 < (block52 a x).val at hx
    by_contra ne
    have nz : x ≠ 0 := by rintro rfl; exact ne ⟨le_rfl,zero_le_one⟩
    rw [block52,ite_eq_right nz,ite_eq_right ne,nil60_coe_bot] at hx
    exact lt_irrefl _ hx

theorem blockSim52 (r : Res U52) (a b : U52) :
    S52 r (blockFN52 a) (blockFN52 b) = bImp52 r a b := by
  rw [prove_claim_4]
  change (⨅ x : ℝ, bImp52 r (block52 a x) (block52 b x)) = _
  apply le_antisymm
  · apply iInf_le_of_le (1:ℝ)
    rw [block52,block52,ite_eq_right one_ne_zero,ite_eq_right one_ne_zero,
      ite_eq_left (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩),
      ite_eq_left (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)]
  · apply le_iInf
    intro x
    have refl (u : U52) : bImp52 r u u = ⊤ := by
      rw [bImp52,inf_idem,(res_top r u u).mpr le_rfl]
    unfold block52
    split_ifs <;> first | exact le_rfl | rw [refl]; exact le_top

theorem blockSq52 (a b c : U52) (h : c.val * c.val =
    1 - |a.val * a.val - b.val * b.val|) :
    dist52 (conj52 lukRes52 sqOrder52) (blockFN52 a) (blockFN52 b) = 1 - c.val := by
  have hz : bImp52 (conj52 lukRes52 sqOrder52) a b = c := by
    apply sqOrder52.injective
    rw [bImp52,sqOrder52.map_inf,residHom52 _ _ _ (conj52_hom _ _),
      residHom52 _ _ _ (conj52_hom _ _)]
    apply Subtype.ext
    exact (prove_claim_14.1 (sqOrder52 a) (sqOrder52 b)).2.2.2.2.2.2.1.trans h.symm
  rw [dist52,blockSim52,hz]

def claim_36 : Prop := ∀ r : Res U52, Continuous (Function.uncurry r.mul) →
  ∀ u v w : FN52, dist52 r u w ≤ dist52 r u v + dist52 r v w

theorem refute_claim_36 : ¬claim_36 := by
  let a : U52 := ⟨3/5,by norm_num,by norm_num⟩
  let b : U52 := ⟨4/5,by norm_num,by norm_num⟩
  let t := conj52 lukRes52 sqOrder52
  intro h
  have bad := h t (conj52_cont _ _ luk52_cont) (blockFN52 ⊥) (blockFN52 a) (blockFN52 ⊤)
  have u := blockSq52 ⊥ ⊤ ⊥ (by norm_num [nil60_coe_bot,nil60_coe_top])
  have v := blockSq52 ⊥ a b (by norm_num [a,b,nil60_coe_bot])
  have w := blockSq52 a ⊤ a (by norm_num [a,nil60_coe_top])
  unfold t at bad
  rw [u,v,w] at bad
  norm_num [nil60_coe_bot,a,b] at bad

abbrev F52 := ℝ → U52

noncomputable def hull52 (f : F52) (x : ℝ) : U52 :=
  ⨅ g : {g : F52 // closedLevel52 g ∧ f ≤ g}, g.val x

theorem underHull52 (f : F52) : f ≤ hull52 f :=
  fun x => le_iInf fun g => g.property.2 x

theorem hullLeast52 {f g : F52} (hg : closedLevel52 g) (h : f ≤ g) : hull52 f ≤ g :=
  fun x => iInf_le (fun k : {k : F52 // closedLevel52 k ∧ f ≤ k} => k.val x) ⟨g,hg,h⟩

theorem clInf52 {J : Type} (f : J → F52) (h : ∀ j, closedLevel52 (f j)) :
    closedLevel52 (fun x => ⨅ j, f j x) := by
  intro a
  have eq : {x : ℝ | a ≤ ⨅ j, f j x} = ⋂ j, {x | a ≤ f j x} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,le_iInf_iff]
  rw [eq]
  exact isClosed_iInter fun j => h j a

theorem hullClosed52 (f : F52) : closedLevel52 (hull52 f) :=
  clInf52 (fun g : {g : F52 // closedLevel52 g ∧ f ≤ g} => g.val) (fun g => g.property.1)

theorem hullSlide52 (f : F52) (x y : ℝ) (h : ∀ z, f z ≤ f (z + (y-x))) :
    hull52 f x ≤ hull52 f y := by
  have cl : closedLevel52 (fun z => hull52 f (z + (y-x))) := by
    intro a
    exact (hullClosed52 f a).preimage (continuous_id.add continuous_const)
  have z := hullLeast52 cl (f := f) (fun w => (h w).trans (underHull52 f _)) x
  simpa using z

theorem hullMono52 (f : F52) (h : Monotone f) : Monotone (hull52 f) := by
  intro x y le
  exact hullSlide52 f x y fun z => h (by linarith)

theorem hullAnti52 (f : F52) (h : Antitone f) : Antitone (hull52 f) := by
  intro x y le
  exact hullSlide52 f y x fun z => h (by linarith)

theorem hullZero52 {D : Set ℝ} (hc : IsClosed D) (f : F52) (h : ∀ x ∉ D, f x = ⊥) :
    ∀ x ∉ D, hull52 f x = ⊥ := by
  let w : F52 := fun x => if x ∈ D then ⊤ else ⊥
  have cl : closedLevel52 w := by
    intro a
    by_cases z : a = ⊥
    · subst a
      simp
    · have eq : {x | a ≤ w x} = D := by
        ext x
        by_cases hx : x ∈ D <;> simp [w,hx,z]
      rw [eq]
      exact hc
  have bound : f ≤ w := by
    intro x
    by_cases hx : x ∈ D
    · simp [w,hx]
    · simp [w,hx,h x hx]
  intro x hx
  exact le_bot_iff.mp (by simpa [w,hx] using hullLeast52 cl bound x)

theorem hullResid52 (r : Res U52) (f g : F52) (hg : closedLevel52 g) (a : U52) :
    (∀ x, a ≤ r.imp (hull52 f x) (g x)) ↔ ∀ x, a ≤ r.imp (f x) (g x) := by
  constructor
  · exact fun h x => (h x).trans (res_ant r (underHull52 f x))
  · intro h
    have cl : closedLevel52 (fun x => r.imp a (g x)) := by
      intro b
      simp only [← r.adj]
      exact hg (r.mul b a)
    have fg : f ≤ fun x => r.imp a (g x) := fun x =>
      r.adj.mp (by rw [r.comm]; exact r.adj.mpr (h x))
    intro x
    rw [← r.adj,r.comm,r.adj]
    exact hullLeast52 cl fg x

abbrev Box52 (M : ℝ) := {u : FN52 // fp52_levelZero u.val ⊆ Set.Icc (-M) M}

def inPair52 (M : ℝ) (f g : F52) : Prop :=
  closedLevel52 f ∧ closedLevel52 g ∧ Monotone f ∧ Antitone g ∧
  (∀ x, x < -M → f x = ⊥) ∧ (∀ x, M < x → g x = ⊥) ∧
  ∀ x, f x = ⊤ ∨ g x = ⊤

theorem posCut52 (u : FN52) (x : ℝ) (h : ⊥ < val52 u x) : x ∈ fp52_levelZero u.val :=
  subset_closure (show x ∈ {z | 0 < u.val z} from h)

theorem boxBr52 {M : ℝ} (u : Box52 M) : inPair52 M (l52 u.val) (r52 u.val) := by
  have h := ((prove_claim_1.1 u.val.val u.val.property).1)
  have peak : peak52 u.val ∈ Set.Icc (-M) M :=
    u.property (posCut52 _ _ (by rw [(ispeak52 u.val).1]; exact bot_lt_top))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply (closedLevel52_iff _).mpr
    simp only [l52_coe]
    exact h.usc_f
  · apply (closedLevel52_iff _).mpr
    simp only [r52_coe]
    exact h.usc_g
  · intro x y le
    apply Subtype.coe_le_coe.mp
    rw [l52_coe,l52_coe]
    exact h.mono_f le
  · intro x y le
    apply Subtype.coe_le_coe.mp
    rw [r52_coe,r52_coe]
    exact h.anti_g le
  · intro x lt
    rw [l52,fzbi_uLeft,ite_eq_left (lt.le.trans peak.1)]
    exact le_bot_iff.mp (le_of_not_gt fun ht => lt.not_ge (u.property (posCut52 _ _ ht)).1)
  · intro x lt
    rw [r52,fzbi_uRight,ite_eq_left (peak.2.trans lt.le)]
    exact le_bot_iff.mp (le_of_not_gt fun ht => lt.not_ge (u.property (posCut52 _ _ ht)).2)
  · intro x
    unfold l52 r52 fzbi_uLeft fzbi_uRight
    rcases lt_trichotomy x (peak52 u.val) with lt|eq|gt
    · exact Or.inr (ite_eq_right lt.not_ge)
    · subst x
      exact Or.inl (by rw [ite_eq_left le_rfl,(ispeak52 _).1])
    · exact Or.inl (ite_eq_right gt.not_ge)

theorem fromPair52 {M : ℝ} (f g : F52) (h : inPair52 M f g) :
    ∃ u : Box52 M, l52 u.val = f ∧ r52 u.val = g := by
  obtain ⟨cf,cg,mf,mg,zf,zg,top⟩ := h
  let l := fun x => (f x).val
  let w := fun x => (g x).val
  have pair : fp52_IsLRPair l w := by
    refine ⟨fun x => (f x).property,fun x => (g x).property,(closedLevel52_iff _).mp cf,
      (closedLevel52_iff _).mp cg,fun _ _ h => mf h,fun _ _ h => mg h,?_,?_⟩
    · exact ⟨-M-1,M+1,congrArg Subtype.val (zf _ (by linarith)),
        congrArg Subtype.val (zg _ (by linarith))⟩
    · intro x
      rcases top x with a|a
      · exact (max_eq_left (show w x ≤ l x from (show g x ≤ f x by rw [a]; exact le_top))).trans
          (congrArg Subtype.val a)
      · exact (max_eq_right (show l x ≤ w x from (show f x ≤ g x by rw [a]; exact le_top))).trans
          (congrArg Subtype.val a)
  obtain ⟨⟨u,⟨fu,he⟩,_⟩,inv⟩ := prove_claim_1.2 l w pair
  obtain ⟨il,ir,_⟩ := inv u fu he
  have sub : fp52_levelZero u ⊆ Set.Icc (-M) M := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change 0 < u x at hx
    rw [he,lt_min_iff] at hx
    constructor
    · exact le_of_not_gt fun lt => hx.1.ne (congrArg Subtype.val (zf x lt)).symm
    · exact le_of_not_gt fun lt => hx.2.ne (congrArg Subtype.val (zg x lt)).symm
  let v : Box52 M := ⟨⟨u,fu⟩,sub⟩
  refine ⟨v,funext fun x => Subtype.ext ?_,funext fun x => Subtype.ext ?_⟩
  · exact (l52_coe v.val x).trans (congrFun il x)
  · exact (r52_coe v.val x).trans (congrFun ir x)

noncomputable def boxP52 (r : Res U52) {M : ℝ} (u v : Box52 M) :=
  P52 r u.val v.val

theorem boxEnr52 (r : Res U52) (M : ℝ) :
    Enr52 r (boxP52 r (M:=M)) :=
  ⟨fun x => (prove_claim_3 r).1.1 x.val,
    fun x y z => (prove_claim_3 r).1.2.1 x.val y.val z.val⟩

theorem boxLe52 {M : ℝ} (r : Res U52) (u v : Box52 M) (a : U52) :
    a ≤ boxP52 r u v ↔
      (∀ x, a ≤ r.imp (l52 v.val x) (l52 u.val x)) ∧
      (∀ x, a ≤ r.imp (r52 u.val x) (r52 v.val x)) := by
  simp only [boxP52,P52,fzbi_P,l52,r52,le_iInf_iff,le_inf_iff,forall_and]

theorem joinPair52 {M : ℝ} {J : Type} [Nonempty J] (x : J → Box52 M) :
    inPair52 M (fun z => ⨅ j, l52 (x j).val z) (hull52 (fun z => ⨆ j, r52 (x j).val z)) := by
  have h := fun j => boxBr52 (x j)
  refine ⟨clInf52 _ (fun j => (h j).1),hullClosed52 _,?_,hullAnti52 _ ?_,?_,?_,?_⟩
  · intro z w le
    exact iInf_mono fun j => (h j).2.2.1 le
  · intro z w le
    exact iSup_mono fun j => (h j).2.2.2.1 le
  · intro z lt
    simp only [fun j => (h j).2.2.2.2.1 z lt,ciInf_const]
  · have hz := hullZero52 (D := Set.Iic M) isClosed_Iic
      (fun z => ⨆ j, r52 (x j).val z) (by
        intro z out
        have lt : M < z := lt_of_not_ge out
        simp only [fun j => (h j).2.2.2.2.2.1 z lt,ciSup_const])
    exact fun z lt => hz z lt.not_ge
  · intro z
    by_cases ht : ∀ j, l52 (x j).val z = ⊤
    · exact Or.inl (iInf_eq_top.mpr ht)
    · push Not at ht
      obtain ⟨j,hj⟩ := ht
      have r := ((h j).2.2.2.2.2.2 z).resolve_left hj
      exact Or.inr (eq_top_iff.mpr (r.ge.trans
        ((le_iSup (fun i => r52 (x i).val z) j).trans (underHull52 _ z))))

theorem meetPair52 {M : ℝ} {J : Type} [Nonempty J] (x : J → Box52 M) :
    inPair52 M (hull52 (fun z => ⨆ j, l52 (x j).val z)) (fun z => ⨅ j, r52 (x j).val z) := by
  have h := fun j => boxBr52 (x j)
  refine ⟨hullClosed52 _,clInf52 _ (fun j => (h j).2.1),hullMono52 _ ?_,?_,?_,?_,?_⟩
  · intro z w le
    exact iSup_mono fun j => (h j).2.2.1 le
  · intro z w le
    exact iInf_mono fun j => (h j).2.2.2.1 le
  · have hz := hullZero52 (D := Set.Ici (-M)) isClosed_Ici
      (fun z => ⨆ j, l52 (x j).val z) (by
        intro z out
        have lt : z < -M := lt_of_not_ge out
        simp only [fun j => (h j).2.2.2.2.1 z lt,ciSup_const])
    exact fun z lt => hz z lt.not_ge
  · intro z lt
    simp only [fun j => (h j).2.2.2.2.2.1 z lt,ciInf_const]
  · intro z
    by_cases ht : ∀ j, r52 (x j).val z = ⊤
    · exact Or.inr (iInf_eq_top.mpr ht)
    · push Not at ht
      obtain ⟨j,hj⟩ := ht
      have r := ((h j).2.2.2.2.2.2 z).resolve_right hj
      exact Or.inl (eq_top_iff.mpr (r.ge.trans
        ((le_iSup (fun i => l52 (x i).val z) j).trans (underHull52 _ z))))

theorem boxJoin52 {M : ℝ} {J : Type} [Nonempty J] (r : Res U52) (x : J → Box52 M) :
    ∃ z : Box52 M, ∀ y, boxP52 r z y = ⨅ j, boxP52 r (x j) y := by
  obtain ⟨z,l,h⟩ := fromPair52 _ _ (joinPair52 x)
  refine ⟨z,fun y => eq_of_forall_le_iff fun a => ?_⟩
  rw [boxLe52,l,h,hullResid52 r _ _ (boxBr52 y).2.1]
  simp only [res_inf,res_sup,le_iInf_iff,boxLe52,forall_and]
  exact and_congr forall_comm forall_comm

theorem boxMeet52 {M : ℝ} {J : Type} [Nonempty J] (r : Res U52) (x : J → Box52 M) :
    ∃ z : Box52 M, ∀ y, boxP52 r y z = ⨅ j, boxP52 r y (x j) := by
  obtain ⟨z,l,h⟩ := fromPair52 _ _ (meetPair52 x)
  refine ⟨z,fun y => eq_of_forall_le_iff fun a => ?_⟩
  rw [boxLe52,l,h,hullResid52 r _ _ (boxBr52 y).1]
  simp only [res_inf,res_sup,le_iInf_iff,boxLe52,forall_and]
  exact and_congr forall_comm forall_comm

theorem yonedaBuild52 {A : Type} {h : A → A → U52} {r : Res U52} (H : Enr52 r h)
    (joins : ∀ (J : Type) [Nonempty J] (x : J → A), ∃ z, ∀ y, h z y = ⨅ j, h (x j) y)
    (meets : ∀ (J : Type) [Nonempty J] (x : J → A), ∃ z, ∀ y, h y z = ⨅ j, h y (x j)) :
    Yoneda52 h := by
  intro D _ _ _ x forward
  have hm (i : D) : ∃ m, ∀ y, h y m = ⨅ j : Set.Ici i, h y (x j.val) :=
    meets (Set.Ici i) (fun j => x j.val)
  choose m em using hm
  obtain ⟨u,eu⟩ := joins D m
  refine ⟨u,?_⟩
  intro y
  apply le_antisymm
  · calc
      h u y = r.mul ⊤ (h u y) := by rw [r.comm,r.unit]
      _ ≤ fzlim_liminf (fun j => h (x j) y) := by
        rw [r.adj,← show (⨆ i : D, ⨅ j : Set.Ici i, ⨅ k : Set.Ici j.val,
          h (x j.val) (x k.val)) = ⊤ from forward]
        apply iSup_le
        intro i
        rw [← r.adj]
        refine le_iSup_of_le i (le_iInf fun j => ?_)
        have step : (⨅ j : Set.Ici i, ⨅ k : Set.Ici j.val, h (x j.val) (x k.val)) ≤
            h (x j.val) (m j.val) := by
          rw [em]
          exact iInf_le _ j
        have lower : h u y ≤ h (m j.val) y := by rw [eu]; exact iInf_le _ _
        exact (res_mono r step lower).trans (H.2 _ _ _)
  · rw [eu]
    refine le_iInf fun i => iSup_le fun t => ?_
    obtain ⟨k,hi,ht⟩ := exists_ge_ge i t
    have eq : h (m i) (x k) = ⊤ := by
      have top : (⨅ j : Set.Ici i, h (m i) (x j.val)) = ⊤ := (em i (m i)).symm.trans (H.1 _)
      exact iInf_eq_top.mp top ⟨k,hi⟩
    refine iInf_le_of_le (⟨k,ht⟩ : Set.Ici t) ?_
    have p := H.2 (m i) (x k) y
    rw [eq,r.comm,r.unit] at p
    exact p

def claim_37 : Prop := ∀ M : ℝ, 0 < M → ∀ r : Res U52, Yoneda52 (boxP52 r (M:=M))

theorem prove_claim_37 : claim_37 := by
  intro M _ r
  exact yonedaBuild52 (boxEnr52 r M) (fun _ _ x => boxJoin52 r x) (fun _ _ x => boxMeet52 r x)

theorem sameHigh52 (r : Res U52) (u v : FN52) (h : negSup52 r < S52 r u v) (x : ℝ)
    (p : 0 < u.val x) : 0 < v.val x := by
  by_contra fail
  have zero : val52 v x = ⊥ := le_bot_iff.mp (not_lt.mp fail)
  have le : S52 r u v ≤ bImp52 r (val52 u x) (val52 v x) := by
    rw [prove_claim_4]
    exact iInf_le _ _
  rw [zero] at le
  have upper : negL r (val52 u x) ≤ negSup52 r :=
    le_iSup (fun a : Set.Ioi (⊥ : U52) => negL r a.val) ⟨val52 u x,p⟩
  exact h.not_ge (le.trans (inf_le_of_left_le upper))

def claim_38 : Prop := ∀ r : Res U52, Continuous (Function.uncurry r.mul) →
  ¬isLuk52 r → ∀ u : ℕ → FN52, CauchyNet (P52 r) u →
    ∃ N : ℕ, ∃ M : ℝ, 0 < M ∧
      (∀ j k : ℕ, N ≤ j → N ≤ k →
        negSup52 r < P52 r (u j) (u k) ∧
        {x | 0 < (u j).val x} = {x | 0 < (u k).val x} ∧
        fp52_levelZero (u j).val = fp52_levelZero (u k).val) ∧
      ∀ k, N ≤ k → fp52_levelZero (u k).val ⊆ Set.Icc (-M) M

theorem prove_claim_38 : claim_38 := by
  intro r hc h u c
  obtain ⟨N,H⟩ := (cauTest52 _ _).mp c _ ((prove_claim_33 r hc).2.1 h)
  have sim (j k : ℕ) (hj : N ≤ j) (hk : N ≤ k) :
      negSup52 r < S52 r (u j) (u k) := lt_min (H j hj k hk) (H k hk j hj)
  have same (j k : ℕ) (hj : N ≤ j) (hk : N ≤ k) :
      {x | 0 < (u j).val x} = {x | 0 < (u k).val x} := by
    ext x
    exact ⟨sameHigh52 r _ _ (sim j k hj hk) x,sameHigh52 r _ _ (sim k j hk hj) x⟩
  obtain ⟨m,l⟩ := (u N).property.compact_support.bddBelow
  obtain ⟨b,t⟩ := (u N).property.compact_support.bddAbove
  let M := max 1 (max (-m) b)
  have h1 : 1 ≤ M := le_max_left _ _
  have h2 : -m ≤ M := le_max_of_le_right (le_max_left _ _)
  have h3 : b ≤ M := le_max_of_le_right (le_max_right _ _)
  refine ⟨N,M,lt_of_lt_of_le zero_lt_one h1,fun j k hj hk =>
    ⟨H j hj k hk,same j k hj hk,congrArg closure (same j k hj hk)⟩,?_⟩
  intro k hk
  unfold fp52_levelZero
  rw [same k N hk le_rfl]
  intro x hx
  exact ⟨(neg_le.mp h2).trans (l hx),(t hx).trans h3⟩

theorem tailBi52 (r : Res U52) (u : ℕ → FN52) (N : ℕ) (M : ℝ) (pos : 0 < M)
    (h : ∀ k, N ≤ k → fp52_levelZero (u k).val ⊆ Set.Icc (-M) M)
    (c : CauchyNet (P52 r) u) : ∃ v, BiLimit (P52 r) u v := by
  let x : ℕ → Box52 M := fun i => ⟨u (i+N),h _ (Nat.le_add_left _ _)⟩
  have cy : CauchyNet (boxP52 r) x := by
    apply (cauTest52 _ x).mpr
    intro a ha
    obtain ⟨i,hi⟩ := (cauTest52 _ _).mp c a ha
    exact ⟨i, fun j hj k hk => hi (j+N) (by omega) (k+N) (by omega)⟩
  obtain ⟨b,hb⟩ := yoneda_complete52 (boxEnr52 r M) (prove_claim_37 M pos r) ℕ x cy
  have co := (bi_sym52 (boxEnr52 r M) x b).mp hb
  have hi := (topLim52 (symEnr52 (boxEnr52 r M)) x b).mp co
  have he := restrict52 (prove_claim_3 r).1
  refine ⟨b.val,(bi_sym52 he _ _).mpr ?_⟩
  apply (Filter.tendsto_add_atTop_iff_nat N (f := u)).mp
  exact (topLim52 (symEnr52 he) (fun i => u (i+N)) b.val).mpr hi

def claim_39 : Prop := ∀ r : Res U52, Continuous (Function.uncurry r.mul) →
  (Complete52 (P52 r) ↔ ¬isLuk52 r)

theorem prove_claim_39 : claim_39 := by
  intro r hc
  constructor
  · rintro h ⟨e,he⟩
    exact (prove_claim_35 r e he).2.2 h
  · intro n
    apply (seq_criterion52 (restrict52 (prove_claim_3 r).1)).mpr
    intro u c
    obtain ⟨N,M,hM,_,tail⟩ := prove_claim_38 r hc n u c
    exact tailBi52 r u N M hM tail c

def claim_40 : Prop := ∀ r : Res U52, Continuous (Function.uncurry r.mul) →
  (Smyth52 (S52 r) ↔ ¬isLuk52 r)

theorem prove_claim_40 : claim_40 := fun r hc =>
  (prove_claim_12 _ r _ (restrict52 (prove_claim_3 r).1)).1.symm.trans (prove_claim_39 r hc)

noncomputable def faceL52 (a : ℝ) (x : ℝ) : U52 := if a ≤ x then ⊤ else ⊥
noncomputable def faceR52 (b : ℝ) (x : ℝ) : U52 := if x ≤ b then ⊤ else ⊥

theorem crispClosed52 (D : Set ℝ) (h : IsClosed D) :
    closedLevel52 (fun x => if x ∈ D then ⊤ else ⊥) := by
  intro t
  by_cases ht : t = ⊥
  · simp [ht]
  have e : {x : ℝ | t ≤ (if x ∈ D then (⊤ : U52) else ⊥)} = D := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx,ht]
  rw [e]
  exact h

theorem facePair52 {M a b : ℝ} (l : -M ≤ a) (h : a ≤ b) (r : b ≤ M) :
    inPair52 M (faceL52 a) (faceR52 b) := by
  refine ⟨crispClosed52 (Set.Ici a) isClosed_Ici,crispClosed52 (Set.Iic b) isClosed_Iic,
    ?_,?_,?_,?_,?_⟩
  · intro x y le
    by_cases hx : a ≤ x
    · simp [faceL52,hx,hx.trans le]
    simp [faceL52,hx]
  · intro x y le
    by_cases hy : y ≤ b
    · simp [faceR52,hy,le.trans hy]
    simp [faceR52,hy]
  · intro x hx
    exact ite_eq_right (hx.trans_le l).not_ge
  · intro x hx
    exact ite_eq_right (r.trans_lt hx).not_ge
  · intro x
    rcases le_total a x with hx|hx
    · exact Or.inl (ite_eq_left hx)
    · exact Or.inr (ite_eq_left (hx.trans h))

theorem faceExist52 (a b : ℝ) (h : a ≤ b) :
    ∃ u : FN52, l52 u = faceL52 a ∧ r52 u = faceR52 b := by
  let M := max (-a) b
  obtain ⟨u,lu,ru⟩ := fromPair52 (faceL52 a) (faceR52 b)
    (facePair52 (M:=M) (by have hn : -a ≤ M := le_max_left _ _; linarith) h (le_max_right _ _))
  exact ⟨u.val,lu,ru⟩

noncomputable def interval52 (a b : ℝ) (h : a ≤ b) := Classical.choose (faceExist52 a b h)

theorem intervalBr52 (a b : ℝ) (h : a ≤ b) :
    l52 (interval52 a b h) = faceL52 a ∧ r52 (interval52 a b h) = faceR52 b :=
  Classical.choose_spec (faceExist52 a b h)

theorem Pbound52 (r : Res U52) (u v : FN52) (a : U52) :
    a ≤ P52 r u v ↔
      (∀ x, a ≤ r.imp (l52 v x) (l52 u x)) ∧
      (∀ x, a ≤ r.imp (r52 u x) (r52 v x)) := by
  simp only [P52,fzbi_P,l52,r52,le_iInf_iff,le_inf_iff,forall_and]

theorem intervalOrder52 (r : Res U52) (a b c d : ℝ) (h : a ≤ b) (k : c ≤ d) :
    P52 r (interval52 a b h) (interval52 c d k) =
      if a ≤ c ∧ b ≤ d then ⊤ else ⊥ := by
  obtain ⟨l1,r1⟩ := intervalBr52 a b h
  obtain ⟨l2,r2⟩ := intervalBr52 c d k
  split_ifs with e
  · rw [eq_top_iff,Pbound52,l1,l2,r1,r2]
    constructor
    · intro x
      rw [← eq_top_iff,res_top]
      by_cases hc : c ≤ x
      · simp [faceL52,hc,e.1.trans hc]
      simp [faceL52,hc]
    · intro x
      rw [← eq_top_iff,res_top]
      by_cases hb : x ≤ b
      · simp [faceR52,hb,hb.trans e.2]
      simp [faceR52,hb]
  · apply le_bot_iff.mp
    have q := (Pbound52 r (interval52 a b h) (interval52 c d k) _).mp le_rfl
    rw [l1,l2,r1,r2] at q
    by_cases hc : a ≤ c
    · have nb : ¬ b ≤ d := fun hb => e ⟨hc,hb⟩
      simpa only [faceR52,ite_eq_left le_rfl,ite_eq_right nb,res_unit] using q.2 b
    · simpa only [faceL52,ite_eq_left le_rfl,ite_eq_right hc,res_unit] using q.1 c

def claim_41 : Prop :=
  (∀ (a b : ℝ) (h : a ≤ b) (x : ℝ),
    (interval52 a b h).val x = if x ∈ Set.Icc a b then 1 else 0) ∧
  ∀ r : Res U52, (∀ (a b c d : ℝ) (h : a ≤ b) (k : c ≤ d),
    P52 r (interval52 a b h) (interval52 c d k) =
      if a ≤ c ∧ b ≤ d then ⊤ else ⊥) ∧
    ∀ a b : ℝ, P52 r (interval52 a a le_rfl) (interval52 b b le_rfl) =
      if a ≤ b then ⊤ else ⊥

theorem prove_claim_41 : claim_41 := by
  constructor
  · intro a b h x
    obtain ⟨l,u⟩ := intervalBr52 a b h
    have E : l52 (interval52 a b h) x ⊓ r52 (interval52 a b h) x =
        val52 (interval52 a b h) x := fzbi_inf_uLeft_uRight _ _ _
    rw [l,u] at E
    change (val52 (interval52 a b h) x).val = _
    rw [← E]
    by_cases h₁ : a ≤ x <;> by_cases h₂ : x ≤ b <;>
      simp [faceL52,faceR52,Set.mem_Icc,h₁,h₂]
  · intro r
    refine ⟨intervalOrder52 r,?_⟩
    intro a b
    simpa only [and_self] using intervalOrder52 r a a b b le_rfl le_rfl

def claim_42 : Prop :=
  (∀ r : Res U52, LOrd r r.imp ∧ LOrd r (bImp52 r) ∧
    (∀ x y, bImp52 r x y = bImp52 r y x) ∧
    (∀ x y, r.imp x y = ⊤ ↔ x ≤ y)) ∧
  Continuous (Function.uncurry lukRes52.mul) ∧
  Continuous (Function.uncurry prRes.mul) ∧ Continuous (Function.uncurry gdRes.mul)

theorem prove_claim_42 : claim_42 := by
  refine ⟨?_,luk52_cont,?_,?_⟩
  · intro r
    have eq (x y : U52) (h : r.imp x y = ⊤) (k : r.imp y x = ⊤) :=
      le_antisymm ((res_top r x y).mp h) ((res_top r y x).mp k)
    refine ⟨⟨fun x => (res_top r x x).mpr le_rfl,(prove_claim_2 r).2.2.1,eq⟩,
      ⟨?_,(prove_claim_2 r).2.2.2.1,?_⟩,fun x y => inf_comm _ _,res_top r⟩
    · intro x
      simp [bImp52,res_top]
    · intro x y h _
      exact eq x y (eq_top_iff.mpr (h.ge.trans inf_le_left))
        (eq_top_iff.mpr (h.ge.trans inf_le_right))
  · apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  · change Continuous (fun x : U52 × U52 => x.1 ⊓ x.2)
    exact continuous_fst.inf continuous_snd

abbrev U := ↥unitInterval

abbrev Op := U → U → U

structure PreT {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop where
  one : ∀ x, T x ⊤ = x
  comm : ∀ x y, T x y = T y x
  mono : ∀ {x y z w}, x ≤ z → y ≤ w → T x y ≤ T z w

structure Tri {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop
    extends PreT T where
  assoc : ∀ x y z, T (T x y) z = T x (T y z)

theorem PreT.unit {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊤ x = x := (h.comm _ _).trans (h.one _)

theorem PreT.fst {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ x := (h.mono le_rfl le_top).trans (h.one _).le

theorem PreT.snd {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ y := (h.comm _ _).le.trans (h.fst _ _)

theorem PreT.zero {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊥ x = ⊥ := bot_unique (h.fst _ _)

theorem PreT.zero' {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T x ⊥ = ⊥ := bot_unique (h.snd _ _)

def Cont (T : Op) : Prop := Continuous (Function.uncurry T)

def LC (T : Op) : Prop := ∀ x y, ContinuousWithinAt (fun r => T r y) (Iic x) x

theorem Cont.left {T : Op} (h : Cont T) : LC T := by
  intro x y
  exact (h.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousWithinAt

theorem down {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a < u, x < T a v := by
  have up : ⊥ < u := bot_lt_of_lt (h.trans_le (t.fst _ _))
  have := nhdsLT_neBot_of_exists_lt ⟨_, up⟩
  have hy := (continuousWithinAt_Iio_iff_Iic.mpr (c u v)).tendsto.eventually (eventually_gt_nhds h)
  exact (eventually_mem_nhdsWithin.and hy).exists

theorem lc_sup {T : Op} (t : Tri T) (c : LC T) {ι : Sort*} (p : ι → U) (v : U) :
    T (⨆ i, p i) v = ⨆ i, T (p i) v := by
  refine le_antisymm ?_ (iSup_le fun i => t.mono (le_iSup p i) le_rfl)
  by_contra! h
  obtain ⟨a, ha, xa⟩ := down t c h
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
  exact xa.not_ge (le_iSup_of_le i (t.mono hi.le le_rfl))

theorem lc_sup' {S : Op} (s : Tri S) (c : LC S) {ι : Sort*} (p : ι → U) (y : U) :
    S y (⨆ i, p i) = ⨆ i, S y (p i) := by
  rw [s.comm, lc_sup s c]
  exact iSup_congr fun _ => s.comm _ _

noncomputable def prodU : Op := fun x y => x * y

theorem prod_tri : Tri prodU := by
  refine ⟨⟨mul_one, mul_comm, ?_⟩, mul_assoc⟩
  intro x y u v h k
  exact mul_le_mul (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)
    y.property.1 u.property.1

theorem prod_cont : Cont prodU := by
  change Continuous (fun p : U × U => p.1 * p.2)
  exact continuous_fst.mul continuous_snd

structure Law (T : Op) : Prop extends Tri T where
  lc : LC T

theorem Tri.law {T : Op} (t : Tri T) (c : Cont T) : Law T := ⟨t,c.left⟩

theorem Cont.inf_nonempty {T : Op} (c : Cont T) (t : Tri T) {I : Type} [Nonempty I]
    (a : U) (f : I → U) : T a (⨅ i, f i) = ⨅ i, T a (f i) := by
  refine le_antisymm (le_iInf fun i => t.mono le_rfl (iInf_le _ i)) ?_
  rcases eq_or_lt_of_le (le_top : (⨅ i, f i) ≤ ⊤) with e|e
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact iInf_le_of_le i (t.mono le_rfl (le_top.trans e.ge))
  have := nhdsGT_neBot_of_exists_gt ⟨_,e⟩
  have m : Continuous (T a) := c.comp (continuous_const.prodMk continuous_id)
  apply ge_of_tendsto ((m.tendsto _).mono_left (nhdsWithin_le_nhds (s:=Ioi (⨅ i, f i))))
  filter_upwards [self_mem_nhdsWithin] with y k
  obtain ⟨i,p⟩ := iInf_lt_iff.mp (mem_Ioi.mp k)
  exact iInf_le_of_le i (t.mono le_rfl p.le)

theorem divide {T : Op} (t : Tri T) (c : Cont T) {x y : U} (p : y ≤ x) :
    ∃ a, T x a = y := by
  have k : Continuous (T x) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,_,e⟩ := intermediate_value_Icc (bot_le : (⊥ : U) ≤ ⊤) k.continuousOn
    (show y ∈ Icc (T x ⊥) (T x ⊤) by rw [t.zero',t.one]; exact ⟨bot_le,p⟩)
  exact ⟨a,e⟩

theorem idem_mul {T : Op} (t : Tri T) (c : Cont T) {e x : U} (k : T e e = e) :
    T e x = min e x := by
  rcases le_total x e with h|h
  · obtain ⟨a,rfl⟩ := divide t c h
    rw [← t.assoc,k,min_eq_right h]
  exact (le_antisymm (t.fst _ _) (k.ge.trans (t.mono le_rfl h))).trans (min_eq_left h).symm

noncomputable def fixAt (T : Op) (x : U) := sInf {e | T e x = x}

theorem fix_mul {T : Op} (t : Tri T) (c : Cont T) (x : U) : T (fixAt T x) x = x :=
  IsClosed.sInf_mem (s:={e | T e x = x}) ⟨⊤,t.unit x⟩
    (isClosed_eq (c.comp (continuous_id.prodMk continuous_const)) continuous_const)

theorem fix_le {T : Op} {x a : U} (k : T a x = x) : fixAt T x ≤ a :=
  sInf_le (s:={e | T e x = x}) k

theorem fix_idem {T : Op} (t : Tri T) (c : Cont T) (x : U) :
    T (fixAt T x) (fixAt T x) = fixAt T x :=
  le_antisymm (t.fst _ _) (fix_le (by rw [t.assoc,fix_mul t c,fix_mul t c]))

def IdemT (T : Op) (x : U) := T x x = x

noncomputable def floorT (T : Op) (x : U) := sSup {a | IdemT T a ∧ a ≤ x}

theorem floor_spec {T : Op} (t : Tri T) (c : Cont T) (x : U) :
    IdemT T (floorT T x) ∧ floorT T x ≤ x := by
  have q : IsClosed {a | IdemT T a} := isClosed_eq
    (c.comp (continuous_id.prodMk continuous_id)) continuous_id
  exact IsClosed.sSup_mem (s:={a | IdemT T a ∧ a ≤ x}) ⟨⊥,t.zero _,bot_le⟩
    (q.inter isClosed_Iic)

theorem le_floor {T : Op} {a x : U} (k : IdemT T a) (j : a ≤ x) : a ≤ floorT T x :=
  le_sSup (s:={e | IdemT T e ∧ e ≤ x}) ⟨k,j⟩

theorem le_fix {T : Op} (t : Tri T) (c : Cont T) (x : U) : x ≤ fixAt T x :=
  (fix_mul t c x).ge.trans (t.fst _ _)

theorem fix_id {T : Op} (t : Tri T) (c : Cont T) {x y : U}
    (i : IdemT T y) (h : x ≤ y) : fixAt T x ≤ y :=
  fix_le ((idem_mul t c i).trans (min_eq_right h))

structure Block (T : Op) (a b : U) : Prop where
  left : IdemT T a
  right : IdemT T b
  lt : a < b
  gap : ∀ z, a < z → z < b → ¬ IdemT T z

structure Rigid (T : Op) (a b : U) : Prop extends Block T a b where
  nz : ∀ x y, a < x → a < y → a < T x y

theorem non_id {T : Op} (t : Tri T) (c : Cont T) {x : U} (h : ¬ IdemT T x) :
    floorT T x < x ∧ x < fixAt T x := by
  obtain ⟨k,w⟩ := floor_spec t c x
  refine ⟨lt_of_le_of_ne w (fun z => h (z ▸ k)),
    lt_of_le_of_ne (le_fix t c x) fun z => h ?_⟩
  rw [z];exact fix_idem t c _

theorem non_block {T : Op} (t : Tri T) (c : Cont T) {x : U} (h : ¬ IdemT T x) :
    Block T (floorT T x) (fixAt T x) := by
  obtain ⟨i,j⟩ := non_id t c h
  refine ⟨(floor_spec t c x).1,fix_idem t c _,i.trans j,fun y k w u => ?_⟩
  rcases le_total y x with v|v
  · exact k.not_ge (le_floor u v)
  exact w.not_ge (fix_id t c u v)

def ProductOn (T : Op) (a b : U) :=
  ∃ f : U → U, StrictMono f ∧ range f = Icc a b ∧ ∀ x y, T (f x) (f y) = f (prodU x y)

theorem prod_above {x y : U} (i : ⊥ < x) (j : ⊥ < y) : ⊥ < prodU x y :=
  mul_pos (show 0 < x.val from i) (show 0 < y.val from j)

theorem prod_block : Rigid prodU ⊥ ⊤ := by
  refine ⟨⟨prod_tri.zero _,prod_tri.one _,bot_lt_top,fun z p q e => ?_⟩,
    fun _ _ i j => prod_above i j⟩
  have k : z.val * z.val = z.val := congrArg Subtype.val e
  exact (mul_lt_of_lt_one_right (show 0 < z.val from p) (show z.val < 1 from q)).ne k

theorem product_nz {T : Op} {a b : U} (h : ProductOn T a b) (j : a < b)
    {x y : U} (u : x ∈ Ioc a b) (v : y ∈ Ioc a b) : a < T x y := by
  obtain ⟨f,k,w,t⟩ := h
  have l : a ≤ f ⊥ := (show f ⊥ ∈ Icc a b by rw [← w];exact mem_range_self _).1
  have e : f ⊥ ≤ a := by
    obtain ⟨r,rfl⟩ := show a ∈ range f by rw [w];exact ⟨le_rfl,j.le⟩
    exact k.monotone bot_le
  obtain ⟨p,rfl⟩ := show x ∈ range f by rw [w];exact ⟨u.1.le,u.2⟩
  obtain ⟨q,rfl⟩ := show y ∈ range f by rw [w];exact ⟨v.1.le,v.2⟩
  rw [t]
  exact l.trans_lt (k (prod_above (k.lt_iff_lt.mp (e.trans_lt u.1))
    (k.lt_iff_lt.mp (e.trans_lt v.1))))

theorem Rigid.decrease {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T)
    {x z : U} (m : a < x) (i : z < b) : T z x < x := by
  refine lt_of_le_of_ne (t.snd _ _) fun q => ?_
  exact h.gap _ (m.trans_le (le_fix t c x)) ((fix_le q).trans_lt i) (fix_idem t c _)

theorem Rigid.root {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T)
    {x : U} (k : x ∈ Ioo a b) : ∃ y ∈ Ioo a b, T y y = x := by
  have q : Continuous (fun y => T y y) := c.comp (continuous_id.prodMk continuous_id)
  obtain ⟨y,v,u⟩ := intermediate_value_Icc h.lt.le q.continuousOn
    (show x ∈ Icc (T a a) (T b b) from ⟨h.left.le.trans k.1.le,k.2.le.trans h.right.ge⟩)
  exact ⟨y,⟨k.1.trans_le (u.ge.trans (t.fst _ _)),lt_of_le_of_ne v.2 (by
    rintro rfl;exact k.2.ne (u.symm.trans h.right))⟩,u⟩

theorem Rigid.roots {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T) :
    ∃ f : ℕ → U, (∀ i, f i ∈ Ioo a b) ∧ (∀ i, T (f (i+1)) (f (i+1)) = f i) ∧
      (⨆ i, f i) = b := by
  choose g d using (show ∀ x : Ioo a b, ∃ y : Ioo a b, T y.val y.val = x.val by
    intro x
    obtain ⟨y,i,j⟩ := h.root t c x.property
    exact ⟨⟨y,i⟩,j⟩)
  obtain ⟨x,i,j⟩ := exists_between h.lt
  let v : ℕ → Ioo a b := Nat.rec ⟨x,i,j⟩ fun _ y => g y
  let f n := (v n).val
  have r (n : ℕ) : T (f (n+1)) (f (n+1)) = f n := d (v n)
  refine ⟨f,fun n => (v n).property,r,?_⟩
  let y := ⨆ n, f n
  have w : y ≤ b := iSup_le fun n => (v n).property.2.le
  have m : a < y := i.trans_le (le_iSup f 0)
  refine lt_or_eq_of_le w |>.resolve_left fun k => h.gap _ m k
    (le_antisymm (t.fst _ _) (iSup_le fun n => ?_))
  exact (r n).ge.trans (t.mono (le_iSup f (n+1)) (le_iSup f (n+1)))

noncomputable def iterT (T : Op) (b z : U) : ℕ → U
  | 0 => b
  | n + 1 => T z (iterT T b z n)

theorem iterT_bound {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T)
    {z : U} (k : a < z) (n : ℕ) : iterT T b z n ∈ Ioc a b := by
  induction n with
  | zero => exact ⟨h.lt,le_rfl⟩
  | succ n s => exact ⟨h.nz _ _ k s.1,(t.snd _ _).trans s.2⟩

theorem iterT_add {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : a < z) (n m : ℕ) :
    iterT T b z (n+m) = T (iterT T b z n) (iterT T b z m) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,iterT,idem_mul t c h.right,min_eq_right (iterT_bound h t k _).2]
  | succ n s => rw [Nat.succ_add,iterT,iterT,t.assoc,s]

theorem iterT_twice {T : Op} (t : Tri T) {z w b : U} (r : T w w = z) (k : ℕ) :
    iterT T b z k = iterT T b w (k*2) := by
  induction k with
  | zero => rfl
  | succ n v =>
    rw [Nat.succ_mul]
    change T z (iterT T b z n) = T w (T w (iterT T b w (n*2)))
    rw [← t.assoc,r,v]

theorem iterT_anti {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) : StrictAnti (iterT T b z) :=
  strictAnti_nat_of_succ_lt fun n => h.decrease t c (iterT_bound h t k.1 n).1 k.2

theorem iterT_limit {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) : (⨅ n, iterT T b z n) = a := by
  let y := ⨅ n, iterT T b z n
  refine le_antisymm (le_of_not_gt fun e => (h.decrease t c e k.2).not_ge ?_)
    (le_iInf fun i => (iterT_bound h t k.1 i).1.le)
  rw [c.inf_nonempty t]
  exact le_iInf fun i => iInf_le (iterT T b z) (i+1)

abbrev PairN := ℕ × ℕ

def sumN (i j : PairN) : PairN := (i.1 + j.1, i.2 * 2^j.1 + j.2 * 2^i.1)

def beforeN (i j : PairN) : Prop := j.2 * 2^i.1 ≤ i.2 * 2^j.1

structure Scale (T : Op) (a b : U) (f : PairN → U) : Prop where
  mem : ∀ i, f i ∈ Ioc a b
  order : ∀ i j, f i ≤ f j ↔ beforeN i j
  add : ∀ i j, T (f i) (f j) = f (sumN i j)
  dense : ∀ x y : U, a ≤ x → x < y → y ≤ b → ∃ i, x < f i ∧ f i < y

theorem make_scale {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T) :
    ∃ f : PairN → U, Scale T a b f := by
  obtain ⟨g,m,q,e⟩ := h.roots t c
  let f : PairN → U := fun i => iterT T b (g i.1) i.2
  have d (n k r : ℕ) : iterT T b (g n) k = iterT T b (g (n+r)) (k*2^r) := by
    induction r with
    | zero => rw [pow_zero,mul_one,Nat.add_zero]
    | succ r v =>
      rw [v,pow_succ,← mul_assoc,← Nat.add_assoc]
      exact iterT_twice t (q _) _
  refine ⟨f,fun i => iterT_bound h t (m _).1 _,?_,?_,?_⟩
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change iterT T b (g n) k ≤ iterT T b (g r) w ↔ _
    rw [d n k r,d r w n,Nat.add_comm r n,(iterT_anti h t c (m _)).le_iff_ge]
    rfl
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change T (iterT T b (g n) k) (iterT T b (g r) w) = _
    rw [d n k r,d r w n,Nat.add_comm r n,← iterT_add h t c (m _).1]
    rfl
  intro x y l v w
  have p : x < T (⨆ n, g n) y := by
    rw [e,idem_mul t c h.right,min_eq_right w];exact v
  rw [lc_sup t c.left] at p
  obtain ⟨n,k⟩ := lt_iSup_iff.mp p
  obtain ⟨u,i⟩ := iInf_lt_iff.mp ((iterT_limit h t c (m n)).trans_lt (l.trans_lt v))
  have j : ∃ r, iterT T b (g n) r < y := ⟨u,i⟩
  have r := Nat.find_spec j
  obtain ⟨o,s⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find j ≠ 0 from by
    intro z;rw [z] at r;exact w.not_gt r)
  have a' := le_of_not_gt (Nat.find_min j (show o < Nat.find j by rw [s];exact Nat.lt_succ_self _))
  rw [s] at r
  exact ⟨(n,o+1),k.trans_le (t.mono le_rfl a'),r⟩

noncomputable def extendS (c : U) (f g : PairN → U) (x : U) : U :=
  max c (⨆ i, ⨆ _ : f i ≤ x, g i)

theorem extend_mono {c : U} {f g : PairN → U} : Monotone (extendS c f g) := by
  intro x y w
  exact max_le_max le_rfl (iSup_mono fun i => iSup_le fun p =>
    le_iSup_of_le (p.trans w) le_rfl)

theorem extend_mem {S : Op} {c d : U} {f g : PairN → U} (q : Scale S c d g)
    (x : U) : extendS c f g x ∈ Icc c d :=
  ⟨le_max_left _ _,max_le ((q.mem (0,0)).1.le.trans (q.mem _).2)
    (iSup_le fun i => iSup_le fun _ => (q.mem i).2)⟩

theorem extend_grid {T S : Op} {a b c d : U} {f g : PairN → U}
    (p : Scale T a b f) (q : Scale S c d g) (i : PairN) :
    extendS c f g (f i) = g i :=
  le_antisymm (max_le (q.mem i).1.le (iSup_le fun j => iSup_le fun h =>
    (q.order j i).mpr ((p.order j i).mp h)))
    (le_max_of_le_right (le_iSup₂_of_le i le_rfl le_rfl))

theorem extend_lt {T S : Op} {a b c d : U} {f g : PairN → U}
    (p : Scale T a b f) (q : Scale S c d g) {x y : U} (k : a ≤ x) (h : x < y) (l : y ≤ b) :
    extendS c f g x < extendS c f g y := by
  obtain ⟨i,u,v⟩ := p.dense _ _ k h l
  obtain ⟨j,w,z⟩ := p.dense _ _ (p.mem i).1.le v l
  refine lt_of_le_of_lt (extend_mono u.le) (lt_of_lt_of_le ?_ (extend_mono z.le))
  rw [extend_grid p q,extend_grid p q]
  exact lt_of_not_ge fun t => w.not_ge ((p.order j i).mpr ((q.order j i).mp t))

theorem extend_inv {T S : Op} {a b c d : U} {f g : PairN → U}
    (p : Scale T a b f) (q : Scale S c d g) {x : U} (k : x ∈ Icc a b) :
    extendS a g f (extendS c f g x) = x := by
  have m : Monotone (fun x => extendS a g f (extendS c f g x)) := extend_mono.comp extend_mono
  have v (i) : extendS a g f (extendS c f g (f i)) = f i := by
    rw [extend_grid p q,extend_grid q p]
  have w := extend_mem (f:=g) p (extendS c f g x)
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨i,l,n⟩ := p.dense _ _ k.1 h w.2
    exact n.not_ge ((m l.le).trans_eq (v i))
  obtain ⟨i,l,n⟩ := p.dense _ _ w.1 h k.2
  exact l.not_ge ((v i).ge.trans (m n.le))

theorem extend_mul_le {T S : Op} {a b c d : U} {f g : PairN → U}
    (t : Tri T) (s : Law S) (p : Scale T a b f) (q : Scale S c d g) (x y : U) :
    S (extendS c f g x) (extendS c f g y) ≤ extendS c f g (T x y) := by
  let l := extendS c f g (T x y)
  have k : c ≤ l := le_max_left _ _
  unfold extendS
  rw [(show Monotone (fun v => S v (max c _)) from
    fun _ _ h => s.mono h le_rfl).map_max]
  refine max_le ((s.fst _ _).trans k) ?_
  rw [lc_sup s.toTri s.lc]
  refine iSup_le fun i => ?_
  rw [lc_sup s.toTri s.lc]
  refine iSup_le fun h => ?_
  rw [(show Monotone (S (g i)) from fun _ _ v => s.mono le_rfl v).map_max]
  refine max_le ((s.snd _ _).trans k) ?_
  rw [lc_sup' s.toTri s.lc]
  refine iSup_le fun j => ?_
  rw [lc_sup' s.toTri s.lc]
  refine iSup_le fun m => ?_
  rw [q.add,← extend_grid p q]
  exact extend_mono ((p.add _ _).ge.trans (t.mono h m))

theorem product_rep {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T) :
    ProductOn T a b := by
  obtain ⟨f,p⟩ := make_scale prod_block prod_tri prod_cont
  obtain ⟨g,q⟩ := make_scale h t c
  refine ⟨extendS a f g,fun _ _ k => extend_lt p q bot_le k le_top,?_,fun x y =>
    le_antisymm (extend_mul_le prod_tri (t.law c) p q x y) ?_⟩
  · refine Set.Subset.antisymm ?_ fun x k => ⟨_,extend_inv q p k⟩
    rintro _ ⟨x,rfl⟩
    exact extend_mem q x
  have w := extend_mul_le t (prod_tri.law prod_cont) q p (extendS a f g x) (extendS a f g y)
  rw [extend_inv p q (show x ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩),
    extend_inv p q (show y ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩)] at w
  have k : T (extendS a f g x) (extendS a f g y) ∈ Icc a b :=
    ⟨h.left.ge.trans (t.mono (extend_mem q x).1 (extend_mem q y).1),
      (t.fst _ _).trans (extend_mem q x).2⟩
  exact (extend_mono w).trans_eq (extend_inv q p k)

theorem tri52 (r : Res U52) : Tri r.mul :=
  ⟨⟨r.unit,r.comm,fun {_ _ _ _} h k => res_mono r h k⟩,r.assoc⟩

theorem closedArch52 (r : Res U52) (c : Cont r.mul) (bl : Block r.mul ⊥ ⊤)
    {w : U52} (hw : w < ⊤) : (⨅ n, pow60 r w n) = ⊥ := by
  let u := ⨅ n, pow60 r w n
  have e : r.mul w u = u := by
    refine le_antisymm ((tri52 r).snd _ _) ?_
    unfold u
    rw [c.inf_nonempty (tri52 r)]
    refine le_iInf fun i => ?_
    rw [r.comm]
    exact (iInf_le (pow60 r w) (i+1))
  exact le_bot_iff.mp (le_of_not_gt fun v =>
    bl.gap _ (v.trans_le (le_fix (tri52 r) c u)) ((fix_le e).trans_lt hw)
      (fix_idem (tri52 r) c _))

theorem archNil52 (r : Res U52) (c : Cont r.mul) (bl : Block r.mul ⊥ ⊤)
    (x y : U52) (hx : ⊥ < x) (hy : ⊥ < y) (hz : r.mul x y = ⊥) :
    isLuk52 r := by
  apply lukIso60_of_dn r c
  apply topNeg52 r c
  by_contra hn
  obtain ⟨t,ht,tt⟩ := exists_between (lt_top_iff_ne_top.mpr hn)
  have e : (⨅ n, pow60 r t n) < x ⊓ y := by
    rw [closedArch52 r c bl tt]
    exact lt_min hx hy
  obtain ⟨n,k⟩ := iInf_lt_iff.mp e
  have pos (i : ℕ) : ⊥ < pow60 r t i := by
    induction i with
    | zero => exact bot_lt_top
    | succ i ih =>
      rw [pow60,r.comm]
      exact bot_lt_iff_ne_bot.mpr fun e => ht.not_ge
        (((grid60_mul_eq_bot_iff r _ _).mp e).trans
          (le_iSup (fun z : Set.Ioi (⊥ : U52) => negL r z.val) ⟨_,ih⟩))
  have h := pos (n+n)
  rw [nil60_pow60_add] at h
  exact h.not_ge ((res_mono r (k.le.trans inf_le_left) (k.le.trans inf_le_right)).trans hz.le)

theorem affine52 {a b : U52} (h : a < b) :
    Nonempty (U52 ≃o Set.Icc a b) := by
  have h' : (0 : ℝ) < b.val - a.val := sub_pos.mpr h
  let f : U52 → Set.Icc a b := fun t =>
    let x := a.val + t.val * (b.val - a.val)
    have l : a.val ≤ x := le_add_of_nonneg_right (mul_nonneg t.property.1 h'.le)
    have u : x ≤ b.val := by
      have j := mul_le_mul_of_nonneg_right t.property.2 h'.le
      unfold x
      linarith
    ⟨⟨x,a.property.1.trans l,u.trans b.property.2⟩,l,u⟩
  have m : StrictMono f := by
    intro x y xy
    exact add_lt_add_right (mul_lt_mul_of_pos_right (show x.val < y.val from xy) h') _
  refine ⟨StrictMono.orderIsoOfSurjective f m ?_⟩
  intro z
  let t : U52 := ⟨(z.val.val-a.val)/(b.val-a.val),
      div_nonneg (sub_nonneg.mpr z.property.1) h'.le,
      (div_le_one h').mpr (sub_le_sub (show z.val.val ≤ b.val from z.property.2) le_rfl)⟩
  refine ⟨t,Subtype.ext (Subtype.ext ?_)⟩
  change a.val + (z.val.val-a.val)/(b.val-a.val)*(b.val-a.val) = z.val.val
  rw [div_mul_cancel₀ _ h'.ne']
  ring

theorem affEnds52 {a b : U} (ha : a ≤ b) (e : U ≃o Set.Icc a b) :
    (e ⊥).val = a ∧ (e ⊤).val = b := by
  refine ⟨le_antisymm ?_ (e ⊥).property.1,le_antisymm (e ⊤).property.2 ?_⟩
  · let x : Set.Icc a b := ⟨a,le_rfl,ha⟩
    have h := e.monotone (bot_le : (⊥ : U) ≤ e.symm x)
    rw [e.apply_symm_apply] at h
    exact h
  · let x : Set.Icc a b := ⟨b,ha,le_rfl⟩
    have h := e.monotone (le_top : e.symm x ≤ (⊤ : U))
    rw [e.apply_symm_apply] at h
    exact h

theorem affBlock52 {T : Op} {a b : U} (t : Tri T) (c : Cont T)
    (bl : Block T a b) (e : U ≃o Set.Icc a b) :
    ∃ r : Res U, Cont r.mul ∧ Block r.mul ⊥ ⊤ ∧
      ∀ x y : U, (e (r.mul x y)).val = T (e x).val (e y).val := by
  let v : U → U := fun x => (e x).val
  obtain ⟨h₀,h₁⟩ := affEnds52 bl.lt.le e
  have sm : StrictMono v := fun _ _ h => e.strictMono h
  have mem (x y : U) : T (v x) (v y) ∈ Set.Icc a b :=
    ⟨bl.left.ge.trans (t.mono (e x).property.1 (e y).property.1),
       (t.fst _ _).trans (e x).property.2⟩
  let op : Op := fun x y => e.symm ⟨T (v x) (v y),mem x y⟩
  have ho (x y : U) : v (op x y) = T (v x) (v y) := by simp [v,op]
  have cop : Cont op := by
    have cv : Continuous v := continuous_subtype_val.comp e.continuous
    apply e.symm.continuous.comp
    exact Continuous.subtype_mk
      (c.comp ((cv.comp continuous_fst).prodMk (cv.comp continuous_snd))) _
  have law : Tri op := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro x
      apply sm.injective
      rw [ho,t.comm,show v ⊤ = b from h₁,idem_mul t c bl.right,min_eq_right (e x).property.2]
    · intro x y
      apply sm.injective
      rw [ho,ho,t.comm]
    · intro x y z w hx hy
      apply sm.le_iff_le.mp
      rw [ho,ho]
      exact t.mono (sm.monotone hx) (sm.monotone hy)
    · intro x y z
      apply sm.injective
      rw [ho,ho,ho,ho,t.assoc]
  obtain ⟨r,er,_⟩ := prove_claim_31 op law.comm law.assoc law.one
    (fun _ _ _ _ l m => law.mono l m) (fun x y => cop.left y x)
  refine ⟨r,er.symm ▸ cop,⟨res_zero r _,r.unit _,bot_lt_top,?_⟩,?_⟩
  · intro z hz zk he
    apply bl.gap (v z) ((show v ⊥ = a from h₀).ge.trans_lt (sm hz))
      ((sm zk).trans_le (show v ⊤ = b from h₁).le)
    have m : op z z = z := by rw [← er]; exact he
    exact (ho z z).symm.trans (congrArg v m)
  · rw [er]
    exact ho

def LukOn52 (T : Op) (a b : U) :=
  ∃ f : U → U, StrictMono f ∧ range f = Icc a b ∧
    ∀ x y, T (f x) (f y) = f (lukRes52.mul x y)

theorem classifyBlock52 {T : Op} {a b : U} (t : Tri T) (c : Cont T)
    (h : Block T a b) : ProductOn T a b ∨ LukOn52 T a b := by
  by_cases w : ∀ x y, a < x → a < y → a < T x y
  · exact Or.inl (product_rep ⟨h,w⟩ t c)
  right
  push Not at w
  obtain ⟨p,q,hp,hq,z⟩ := w
  obtain ⟨e⟩ := affine52 h.lt
  obtain ⟨r,rc,rb,mul⟩ := affBlock52 t c h e
  let X : Set.Icc a b := ⟨min p b,le_min hp.le h.lt.le,min_le_right _ _⟩
  let Y : Set.Icc a b := ⟨min q b,le_min hq.le h.lt.le,min_le_right _ _⟩
  have l := (affEnds52 h.lt.le e).1
  have px : ⊥ < e.symm X := by
    rw [← e.lt_iff_lt,e.apply_symm_apply]
    change (e ⊥).val < min p b
    rw [l]
    exact lt_min hp h.lt
  have py : ⊥ < e.symm Y := by
    rw [← e.lt_iff_lt,e.apply_symm_apply]
    change (e ⊥).val < min q b
    rw [l]
    exact lt_min hq h.lt
  have zero : r.mul (e.symm X) (e.symm Y) = ⊥ := by
    apply le_bot_iff.mp
    rw [← e.le_iff_le]
    change (e _).val ≤ (e ⊥).val
    rw [mul,e.apply_symm_apply,e.apply_symm_apply,l]
    exact (t.mono (min_le_left p b) (min_le_left q b)).trans z
  obtain ⟨φ,law⟩ := archNil52 r rc rb _ _ px py zero
  refine ⟨fun x => (e (φ.symm x)).val,
    fun _ _ s => e.strictMono (φ.symm.strictMono s),?_,?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact (e (φ.symm x)).property
    · intro x hx
      let y : Set.Icc a b := ⟨x,hx⟩
      exact ⟨φ (e.symm y),by simp [y]⟩
  · intro x y
    have st : r.mul (φ.symm x) (φ.symm y) = φ.symm (lukRes52.mul x y) := by
      apply φ.injective
      rw [φ.apply_symm_apply]
      apply Subtype.ext
      rw [law,φ.apply_symm_apply,φ.apply_symm_apply]
      exact ((prove_claim_14).1 x y).1.symm
    rw [← mul,st]

theorem endOf52 {a b : U} (h : a ≤ b) {f : U → U} (s : StrictMono f)
    (w : range f = Icc a b) : f ⊥ = a ∧ f ⊤ = b := by
  have k (x : U) : f x ∈ Icc a b := by rw [← w];exact mem_range_self _
  refine ⟨le_antisymm ?_ (k ⊥).1,le_antisymm (k ⊤).2 ?_⟩
  · obtain ⟨x,hx⟩ := show a ∈ range f by rw [w];exact ⟨le_rfl,h⟩
    exact (s.monotone bot_le).trans hx.le
  · obtain ⟨x,hx⟩ := show b ∈ range f by rw [w];exact ⟨h,le_rfl⟩
    exact hx.ge.trans (s.monotone le_top)

theorem exclusive52 {T : Op} {a b : U} (j : a < b) (p : ProductOn T a b) :
    ¬ LukOn52 T a b := by
  rintro ⟨f,s,w,m⟩
  let u : U := ⟨1/2,by norm_num,by norm_num⟩
  have z : lukRes52.mul u u = ⊥ := by
    apply Subtype.ext
    rw [((prove_claim_14).1 u u).1,nil60_coe_bot]
    norm_num [u]
  obtain ⟨l,r⟩ := endOf52 j.le s w
  have k : f u ∈ Ioc a b :=
    ⟨l.ge.trans_lt (s (show (0 : ℝ) < 1/2 by norm_num)),(s.monotone le_top).trans r.le⟩
  have v := product_nz p j k k
  rw [m,z,l] at v
  exact (lt_irrefl _ v)

theorem singleBlock52 {T : Op} {a b p q x : U}
    (h : Block T a b) (k : Block T p q) (u : x ∈ Ioo a b) (v : x ∈ Ioo p q) :
    a = p ∧ b = q := by
  constructor
  · exact le_antisymm (le_of_not_gt fun l => k.gap a l (u.1.trans v.2) h.left)
      (le_of_not_gt fun l => h.gap p l (v.1.trans u.2) k.left)
  · exact le_antisymm (le_of_not_gt fun l => h.gap q (u.1.trans v.2) l k.right)
      (le_of_not_gt fun l => k.gap b (v.1.trans u.2) l h.right)

def blocks52 (T : Op) (A : Set (U × U)) : Prop :=
  (∀ p ∈ A, Block T p.1 p.2) ∧
  ∀ x, ¬IdemT T x → ∃ p ∈ A, x ∈ Ioo p.1 p.2

theorem uniqueParts52 {T : Op} (t : Tri T) (c : Cont T) :
    ∃! A, blocks52 T A := by
  refine ⟨{p | Block T p.1 p.2},⟨fun _ h => h,?_⟩,?_⟩
  · intro x nx
    exact ⟨(floorT T x,fixAt T x),non_block t c nx,non_id t c nx⟩
  · intro B hb
    refine Set.Subset.antisymm (fun p hp => hb.1 p hp) ?_
    rintro ⟨a,b⟩ (h : Block T a b)
    obtain ⟨x,l,r⟩ := exists_between h.lt
    obtain ⟨⟨p,q⟩,j,k⟩ := hb.2 x (h.gap x l r)
    obtain ⟨e,f⟩ := singleBlock52 h (hb.1 _ j) ⟨l,r⟩ k
    change a = p at e
    change b = q at f
    rw [e,f]
    exact j

theorem outside52 {T : Op} (t : Tri T) (c : Cont T) {x y : U} (le : x ≤ y)
    (no : ¬∃ a b, Block T a b ∧ x ∈ Ioo a b ∧ y ∈ Ioo a b) :
    T x y = x := by
  by_cases hx : IdemT T x
  · exact (idem_mul t c hx).trans (min_eq_left le)
  obtain ⟨l,r⟩ := non_id t c hx
  have h : fixAt T x ≤ y :=
    le_of_not_gt fun k => no ⟨_,_,non_block t c hx,⟨l,r⟩,l.trans_le le,k⟩
  exact le_antisymm (t.fst x y)
    ((fix_mul t c x).ge.trans ((t.mono h le_rfl).trans (t.comm y x).le))

def claim_43 : Prop := ∀ T : Op, Tri T → Cont T →
    (∃! A, blocks52 T A) ∧
    (∀ a b p q x, Block T a b → Block T p q →
      x ∈ Ioo a b → x ∈ Ioo p q → a = p ∧ b = q) ∧
    (∀ a b, Block T a b → (ProductOn T a b ∨ LukOn52 T a b) ∧
      ¬(ProductOn T a b ∧ LukOn52 T a b)) ∧
    (∀ x y, (¬∃ a b, Block T a b ∧ x ∈ Ioo a b ∧ y ∈ Ioo a b) →
      T x y = min x y) ∧
    ((∀ x, IdemT T x) ↔ T = min) ∧
    ((∀ x, IdemT T x) ↔ blocks52 T ∅)

theorem prove_claim_43 : claim_43 := by
  intro T t c
  refine ⟨uniqueParts52 t c,fun _ _ _ _ _ h k u v => singleBlock52 h k u v,
    fun _ _ h => ⟨classifyBlock52 t c h,fun k => exclusive52 h.lt k.1 k.2⟩,?_,?_,?_⟩
  · intro x y h
    rcases le_total x y with l|l
    · exact (outside52 t c l h).trans (min_eq_left l).symm
    · rw [t.comm,min_eq_right l]
      refine outside52 t c l ?_
      rintro ⟨a,b,k,hy,hx⟩
      exact h ⟨a,b,k,hx,hy⟩
  · constructor
    · intro h
      funext x y
      exact idem_mul t c (h x)
    · rintro rfl x
      exact min_self _
  · constructor
    · exact fun h => ⟨fun _ j => False.elim j,fun x k => False.elim (k (h x))⟩
    · intro h x
      by_contra n
      obtain ⟨_,k,_⟩ := h.2 x n
      exact k

theorem negIsSmall52 {r : Res U} (hc : Cont r.mul) {e a : U} (he : IdemT r.mul e)
    (l : ⊥ < a) (h : a ≤ e) : negL r a < e := by
  by_contra! bad
  have ge := (res_mono r bad (le_refl a)).trans (res_eval r a ⊥)
  rw [nil60_idemp_mul_eq r hc he h] at ge
  exact l.not_ge ge

theorem supBot52 {r : Res U} (h : ∀ x, ⊥ < x → negL r x = ⊥) :
    negSup52 r = ⊥ :=
  le_bot_iff.mp (iSup_le fun x => (h x.val x.property).le)

theorem case1N52 (r : Res U) (c : Cont r.mul)
    (no : ¬∃ e, Block r.mul ⊥ e) (a : U) (p : ⊥ < a) :
    negL r a = ⊥ := by
  by_cases k : IdemT r.mul a
  · exact (prove_claim_32 r c a a p k le_rfl).2
  obtain ⟨j,l⟩ := floor_spec (tri52 r) c a
  have u : ⊥ < floorT r.mul a := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have w := non_block (tri52 r) c k
    rw [he] at w
    exact no ⟨_,w⟩
  exact (prove_claim_32 r c _ a u j l).2

theorem case2N52 (r : Res U) (c : Cont r.mul) {e : U}
    (h : Block r.mul ⊥ e) (prod : ProductOn r.mul ⊥ e) (a : U) (p : ⊥ < a) :
    negL r a = ⊥ := by
  rcases le_total e a with l|l
  · exact (prove_claim_32 r c e a h.lt h.right l).2
  by_contra bad
  have hi := product_nz prod h.lt
    (show negL r a ∈ Ioc ⊥ e from
      ⟨bot_lt_iff_ne_bot.mpr bad,(negIsSmall52 c h.right p l).le⟩) ⟨p,l⟩
  exact hi.not_ge (res_eval r a ⊥)

theorem lukSelf52 : LukIso60 lukRes52 (OrderIso.refl U) :=
  fun x y => (prove_claim_14.1 x y).1

theorem lukFlip52 (x : U) : negL lukRes52 (negL lukRes52 x) = x :=
  ((prove_claim_33 lukRes52 luk52_cont).1.mpr ⟨_,lukSelf52⟩) x

theorem case3N52 (r : Res U) (c : Cont r.mul) {e : U}
    (h : Block r.mul ⊥ e) (f : U → U) (s : StrictMono f) (w : range f = Icc ⊥ e)
    (m : ∀ x y, r.mul (f x) (f y) = f (lukRes52.mul x y))
    (x : U) (p : ⊥ < x) : negL r (f x) = f (negL lukRes52 x) := by
  obtain ⟨l,u⟩ := endOf52 h.lt.le s w
  have hx : ⊥ < f x := l.ge.trans_lt (s p)
  have le : f x ≤ e := (s.monotone le_top).trans u.le
  have mem : negL r (f x) ∈ range f := by
    rw [w]
    exact ⟨bot_le,(negIsSmall52 c h.right hx le).le⟩
  obtain ⟨y,hy⟩ := mem
  apply le_antisymm
  · rw [← hy,s.le_iff_le,← grid60_mul_eq_bot_iff]
    apply s.injective
    rw [l,← m,hy]
    exact le_bot_iff.mp (res_eval r _ _)
  · erw [← grid60_mul_eq_bot_iff,m,le_bot_iff.mp (res_eval lukRes52 x ⊥),l]

theorem negSupCase3 (r : Res U) (c : Cont r.mul) {e : U}
    (h : Block r.mul ⊥ e) (luk : LukOn52 r.mul ⊥ e) : negSup52 r = e := by
  obtain ⟨f,s,w,m⟩ := luk
  obtain ⟨l,u⟩ := endOf52 h.lt.le s w
  refine le_antisymm (iSup_le fun z => ?_) ?_
  · rcases le_total z.val e with le|le
    · exact (negIsSmall52 c h.right z.property le).le
    · exact (prove_claim_32 r c e _ h.lt h.right le).2.le.trans bot_le
  · by_contra! low
    obtain ⟨b,hb,be⟩ := exists_between low
    obtain ⟨y,hy⟩ := show b ∈ range f by rw [w]; exact ⟨bot_le,be.le⟩
    have v : ⊥ < negL lukRes52 y := by
      apply bot_lt_iff_ne_bot.mpr
      intro g
      have e' := lukFlip52 y
      rw [g,nil60_neg_bot] at e'
      rw [← hy,← e',u] at be
      exact lt_irrefl _ be
    let a : Set.Ioi (⊥ : U) := ⟨f (negL lukRes52 y),l.ge.trans_lt (s v)⟩
    have q := le_iSup (fun z : Set.Ioi (⊥ : U) => negL r z.val) a
    change negL r (f (negL lukRes52 y)) ≤ negSup52 r at q
    rw [case3N52 r c h f s w m _ v,lukFlip52,hy] at q
    exact hb.not_ge q

def claim_44 : Prop := ∀ (r : Res U) (_c : Cont r.mul),
    ((¬∃ e, Block r.mul ⊥ e) →
      (∀ a, ⊥ < a → negL r a = ⊥) ∧ negSup52 r = ⊥) ∧
    (∀ e, Block r.mul ⊥ e → ProductOn r.mul ⊥ e →
      (∀ a, ⊥ < a → negL r a = ⊥) ∧ negSup52 r = ⊥) ∧
    (∀ e, Block r.mul ⊥ e → LukOn52 r.mul ⊥ e →
      (∀ f : U → U, StrictMono f → range f = Icc ⊥ e →
        (∀ x y, r.mul (f x) (f y) = f (lukRes52.mul x y)) →
        ∀ x : U, ⊥ < x → ∃ y : U, y.val = 1 - x.val ∧ negL r (f x) = f y) ∧
      (∀ a, e < a → negL r a = ⊥) ∧ negSup52 r = e ∧
      (¬isLuk52 r → e < ⊤)) ∧
    ((¬∃ e, Block r.mul ⊥ e) ∨
      (∃ e, Block r.mul ⊥ e ∧ ProductOn r.mul ⊥ e) ∨
      (∃ e, Block r.mul ⊥ e ∧ LukOn52 r.mul ⊥ e))

theorem prove_claim_44 : claim_44 := by
  intro r c
  refine ⟨fun n => ⟨case1N52 r c n,supBot52 (case1N52 r c n)⟩,
    fun _ h p => ⟨case2N52 r c h p,supBot52 (case2N52 r c h p)⟩,?_,?_⟩
  · intro e h k
    have z := negSupCase3 r c h k
    refine ⟨?_,fun a l => (prove_claim_32 r c e a h.lt h.right l.le).2,z,?_⟩
    · intro f s w m x p
      exact ⟨negL lukRes52 x,lukNeg60 _ _ lukSelf52 x,case3N52 r c h f s w m x p⟩
    · intro n
      rw [← z]
      exact (prove_claim_33 r c).2.1 n
  · by_cases k : ∃ e, Block r.mul ⊥ e
    · obtain ⟨e,h⟩ := k
      rcases classifyBlock52 (tri52 r) c h with p|l
      · exact Or.inr (Or.inl ⟨_,h,p⟩)
      · exact Or.inr (Or.inr ⟨_,h,l⟩)
    exact Or.inl k

def claim_45 : Prop := ∀ (u : FN52) (x : ℝ),
  (fp52_zeroLeft u.val < x → ⊥ < l52 u x) ∧
  (x < fp52_zeroRight u.val → ⊥ < r52 u x) ∧
  (x < fp52_zeroLeft u.val → l52 u x = ⊥) ∧
  (fp52_zeroRight u.val < x → r52 u x = ⊥)

theorem prove_claim_45 : claim_45 := by
  intro u x
  have e := fp52_endpoints_order u.property
  have nl := fp52_compact_sInf_mem u.property.compact_support
    (fp52_levelZero_nonempty u.property)
  have nr := fp52_compact_sSup_mem u.property.compact_support
    (fp52_levelZero_nonempty u.property)
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨y,l,p⟩ := mem_closure_iff.mp nl (Iio x) isOpen_Iio h
    by_cases k : x ≤ peak52 u
    · rw [l52,fzbi_uLeft,ite_eq_left k]
      exact lt_of_lt_of_le (show (⊥ : U) < val52 u y from p)
        ((ispeak52 u).2.1 (le_trans (le_of_lt l) k) k (le_of_lt l))
    rw [l52,fzbi_uLeft,ite_eq_right k]
    exact bot_lt_top
  · intro h
    obtain ⟨y,l,p⟩ := mem_closure_iff.mp nr (Ioi x) isOpen_Ioi h
    by_cases k : peak52 u ≤ x
    · rw [r52,fzbi_uRight,ite_eq_left k]
      exact lt_of_lt_of_le (show (⊥ : U) < val52 u y from p)
        ((ispeak52 u).2.2 k (le_trans k (le_of_lt l)) (le_of_lt l))
    rw [r52,fzbi_uRight,ite_eq_right k]
    exact bot_lt_top
  · intro h
    rw [l52,fzbi_uLeft,ite_eq_left (show x ≤ peak52 u from h.le.trans e.1)]
    exact Subtype.ext (fp52_eq_zero_of_lt_zeroLeft u.property h)
  · intro h
    rw [r52,fzbi_uRight,ite_eq_left (show peak52 u ≤ x from e.2.1.trans (e.2.2.trans h.le))]
    exact Subtype.ext (fp52_eq_zero_of_zeroRight_lt u.property h)

def WComplete52 (r : Res U) (M : ℝ) :=
  ∀ f : Box52 M → U, (∀ x y, r.mul (f x) (boxP52 r x y) ≤ f y) →
    ∃ z : Box52 M, ∀ v, boxP52 r v z = ⨅ u, r.imp (f u) (boxP52 r v u)

theorem boxEnds52 {M : ℝ} (u : Box52 M) (x : ℝ) :
    (x ≤ -M → r52 u.val x = ⊤) ∧ (M ≤ x → l52 u.val x = ⊤) := by
  have k : peak52 u.val ∈ Set.Icc (-M) M :=
    u.property (posCut52 _ _ (by rw [(ispeak52 u.val).1];exact bot_lt_top))
  constructor
  · intro h
    rcases (h.trans k.1).eq_or_lt with e|e
    · subst x
      rw [r52,fzbi_uRight,ite_eq_left le_rfl,(ispeak52 _).1]
    · exact ite_eq_right e.not_ge
  · intro h
    rcases (k.2.trans h).eq_or_lt with e|e
    · subst x
      rw [l52,fzbi_uLeft,ite_eq_left le_rfl,(ispeak52 _).1]
    · exact ite_eq_right e.not_ge

theorem boxLast52 {M : ℝ} (hm : 0 < M) (r : Res U) :
    ∃ w : Box52 M, ∀ v, boxP52 r v w = ⊤ := by
  obtain ⟨w,l,g⟩ := fromPair52 _ _ (facePair52 (M:=M) (a:=M) (b:=M)
    (by linarith) le_rfl le_rfl)
  refine ⟨w,fun v => ?_⟩
  rw [eq_top_iff,boxLe52,l,g]
  constructor
  · intro x
    rw [← eq_top_iff,res_top,faceL52]
    split
    · next h => exact ((boxEnds52 v x).2 h).ge
    exact bot_le
  · intro x
    rw [← eq_top_iff,res_top,faceR52]
    split
    · exact le_top
    · next h => exact ((boxBr52 v).2.2.2.2.2.1 x (not_le.mp h)).le

noncomputable def rawCot52 (u : FN52) (a : U) (x : ℝ) :=
  if r52 u x < a then (⊤ : U) else a ⊓ l52 u x

theorem cotPair52 {M : ℝ} (r : Res U) (g : r.mul = min) (u : Box52 M)
    {a : U} (h : ⊥ < a) :
    inPair52 M (hull52 (rawCot52 u.val a)) (fun x => r.imp a (r52 u.val x)) := by
  obtain ⟨_,cl,ml,mr,lo,hi,one⟩ := boxBr52 u
  refine ⟨hullClosed52 _,?_,hullMono52 _ ?_,?_,?_,?_,?_⟩
  · intro t
    simpa only [r.adj] using cl (r.mul t a)
  · intro x y le
    unfold rawCot52
    by_cases k : r52 u.val x < a
    · rw [ite_eq_left k,ite_eq_left ((mr le).trans_lt k)]
    rw [ite_eq_right k]
    split
    · exact le_top
    exact inf_le_inf_left _ (ml le)
  · intro x y le
    exact res_inc r (mr le)
  · have e := hullZero52 (D:=Ici (-M)) isClosed_Ici (rawCot52 u.val a)
      (by
        intro x n
        have b : x < -M := not_le.mp n
        simp [rawCot52,lo x b,(boxEnds52 u x).1 b.le])
    exact fun x lx => e x lx.not_ge
  · intro x hx
    dsimp only
    rw [hi x hx]
    apply le_bot_iff.mp
    have e := res_eval r a ⊥
    rw [g,min_le_iff] at e
    exact e.resolve_right h.not_ge
  · intro x
    rcases lt_or_ge (r52 u.val x) a with lt|le
    · exact Or.inl (eq_top_iff.mpr
        ((show rawCot52 u.val a x = ⊤ from ite_eq_left lt).ge.trans (underHull52 _ _)))
    exact Or.inr ((res_top r _ _).mpr le)

theorem boxCot52 {M : ℝ} (hm : 0 < M) (r : Res U) (g : r.mul = min)
    (a : U) (u : Box52 M) :
    ∃ z : Box52 M, ∀ v, boxP52 r v z = r.imp a (boxP52 r v u) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with h|h
  · subst a
    obtain ⟨w,p⟩ := boxLast52 hm r
    exact ⟨w,fun v => (p v).trans ((res_top r _ _).mpr bot_le).symm⟩
  obtain ⟨z,l,k⟩ := fromPair52 _ _ (cotPair52 r g u h)
  refine ⟨z,fun v => eq_of_forall_le_iff fun b => ?_⟩
  rw [boxLe52,l,k,hullResid52 r _ _ (boxBr52 v).1,← r.adj,boxLe52]
  simp only [res_comm r (r52 v.val _) a,← r.adj]
  constructor
  · rintro ⟨left,right⟩
    refine ⟨fun x => ?_,right⟩
    rw [r.assoc]
    refine le_trans (res_mono r le_rfl ?_) (left x)
    rw [rawCot52,g]
    split
    · exact le_top
    exact le_rfl
  · rintro ⟨left,right⟩
    refine ⟨fun x => ?_,right⟩
    have p := left x
    rw [r.assoc,g] at p
    rw [rawCot52,g]
    split
    · next lt =>
        have c : l52 u.val x = ⊤ :=
          ((boxBr52 u).2.2.2.2.2.2 x).resolve_right fun h' => (lt.trans_le le_top).ne h'
        rw [c,min_eq_left le_top] at p
        rw [min_eq_left le_top]
        rcases le_total b a with ba|ab
        · rwa [min_eq_left ba] at p
        rcases (boxBr52 v).2.2.2.2.2.2 x with hi|hi
        · rw [hi]; exact le_top
        have u1 := right x
        rw [hi,r.unit,g,min_eq_right ab] at u1
        exact False.elim (lt.not_ge u1)
    exact p

theorem godelComplete52 {M : ℝ} (hm : 0 < M) (r : Res U) (g : r.mul = min) :
    WComplete52 r M := by
  intro f _
  have ne : Nonempty (Box52 M) := ⟨(boxLast52 hm r).choose⟩
  choose w h using fun u => boxCot52 hm r g (f u) u
  obtain ⟨z,p⟩ := boxMeet52 r w
  refine ⟨z,fun v => ?_⟩
  rw [p]
  exact iInf_congr fun i => h i v

noncomputable def stairL52 (M : ℝ) (p : U) (x : ℝ) :=
  if M ≤ x then (⊤ : U) else if -M ≤ x then p else ⊥

theorem stairL_props52 {M : ℝ} (hm : 0 < M) (p : U) :
    closedLevel52 (stairL52 M p) ∧ Monotone (stairL52 M p) ∧
    (∀ x, x < -M → stairL52 M p x = ⊥) ∧
    (∀ x, M ≤ x → stairL52 M p x = ⊤) ∧
    (∀ x, -M ≤ x → p ≤ stairL52 M p x) ∧ stairL52 M p 0 = p := by
  have j : -M ≤ M := by linarith
  have k (x : ℝ) (hx : M ≤ x) : stairL52 M p x = ⊤ := ite_eq_left hx
  refine ⟨?_,?_,?_,k,?_,by simp [stairL52,hm.not_ge,neg_nonpos.mpr hm.le]⟩
  · intro t
    by_cases z : t = ⊥
    · simp [z]
    by_cases small : t ≤ p
    · have h : {x | t ≤ stairL52 M p x} = Ici (-M) := by
        ext x
        by_cases hi : M ≤ x
        · simp [k x hi,j.trans hi]
        by_cases lo : -M ≤ x <;> simp [stairL52,hi,lo,z,small]
      rw [h]
      exact isClosed_Ici
    · have h : {x | t ≤ stairL52 M p x} = Ici M := by
        ext x
        by_cases hi : M ≤ x
        · simp [k x hi,hi]
        by_cases lo : -M ≤ x <;> simp [stairL52,hi,lo,z,small]
      rw [h]
      exact isClosed_Ici
  · intro x y h
    unfold stairL52
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | linarith
  · intro x hx
    simp [stairL52,hx.not_ge,(hx.trans_le j).not_ge]
  · intro x hx
    unfold stairL52
    split
    · exact le_top
    exact le_rfl

theorem stairTest52 {M : ℝ} (hm : 0 < M) (r : Res U) (p : U) :
    ∃ u v : Box52 M, l52 u.val 0 = p ∧ r52 v.val 0 = p ∧ p ≤ boxP52 r u v := by
  obtain ⟨c,m,z,h,l,at0⟩ := stairL_props52 hm p
  have fi := facePair52 (M:=M) (a:=-M) (b:=M) le_rfl (by linarith) le_rfl
  have pu : inPair52 M (stairL52 M p) (faceR52 M) := by
    refine ⟨c,fi.2.1,m,fi.2.2.2.1,z,fi.2.2.2.2.2.1,fun x => ?_⟩
    rcases le_total M x with a|a
    · exact Or.inl (h x a)
    · exact Or.inr (ite_eq_left a)
  have pv : inPair52 M (faceL52 (-M)) (fun x => stairL52 M p (-x)) := by
    refine ⟨fi.1,?_,fi.2.2.1,?_,fi.2.2.2.2.1,?_,?_⟩
    · exact fun t => (c t).preimage continuous_neg
    · exact fun _ _ a => m (neg_le_neg a)
    · exact fun x hx => z (-x) (neg_lt_neg hx)
    · intro x
      rcases le_total (-M) x with a|a
      · exact Or.inl (ite_eq_left a)
      · exact Or.inr (h _ (by linarith))
  obtain ⟨u,ul,ur⟩ := fromPair52 _ _ pu
  obtain ⟨v,vl,vr⟩ := fromPair52 _ _ pv
  refine ⟨u,v,by rw [ul,at0],by rw [vr];simpa only [neg_zero] using at0,?_⟩
  rw [boxLe52,ul,ur,vl,vr]
  constructor
  · intro x
    rw [← r.adj,faceL52]
    split
    · next a => rw [r.unit];exact l x a
    · rw [r.comm,res_zero]
      exact bot_le
  · intro x
    rw [← r.adj,faceR52]
    split
    · next a => rw [r.unit];exact l _ (neg_le_neg a)
    · rw [r.comm,res_zero]
      exact bot_le

theorem completeMin52 {M : ℝ} (hm : 0 < M) (r : Res U) (k : WComplete52 r M) :
    r.mul = min := by
  have en := boxEnr52 r M
  have idem (a : U) : r.mul a a = a := by
    let p := r.mul a a
    obtain ⟨u,v,l,g,h⟩ := stairTest52 hm r p
    let f := fun x => r.mul a (boxP52 r v x)
    have wt (x y : Box52 M) : r.mul (f x) (boxP52 r x y) ≤ f y := by
      unfold f
      rw [r.assoc]
      exact res_mono r le_rfl (en.2 _ _ _)
    obtain ⟨z,hz⟩ := k f wt
    have zv : a ≤ boxP52 r z v := by
      have d := (en.1 z).ge.trans (hz z).le
      have e := (d.trans (iInf_le (fun i => r.imp (f i) (boxP52 r z i)) v))
      have b := (res_top r (f v) _).mp (eq_top_iff.mpr e)
      rwa [show f v = a by unfold f;rw [en.1,r.unit]] at b
    have uz : a ≤ boxP52 r u z := by
      rw [hz]
      apply le_iInf
      intro x
      rw [← r.adj]
      unfold f
      rw [← r.assoc]
      exact (res_mono r h le_rfl).trans (en.2 u v x)
    refine le_antisymm ((tri52 r).fst _ _) ?_
    rcases (boxBr52 z).2.2.2.2.2.2 0 with hl|hr
    · have e := ((boxLe52 r u z a).mp uz).1 0
      rwa [hl,l,res_unit] at e
    · have e := ((boxLe52 r z v a).mp zv).2 0
      rwa [hr,g,res_unit] at e
  funext x y
  rcases le_total x y with xy|yx
  · rw [min_eq_left xy]
    exact le_antisymm ((tri52 r).fst _ _) ((idem x).ge.trans (res_mono r le_rfl xy))
  · rw [min_eq_right yx]
    exact le_antisymm ((tri52 r).snd _ _) ((idem y).ge.trans (res_mono r yx le_rfl))

def claim_46 : Prop := ∀ (r : Res U) (M : ℝ), 0 < M →
  (WComplete52 r M ↔ r.mul = min)

theorem prove_claim_46 : claim_46 := fun r _ h => ⟨completeMin52 h r,godelComplete52 h r⟩

end Audit.A5510
