import Mathlib
import Audit.A7519

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8876

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=12, max_chunk=788, total_lines=6719)

-- === MODULE: M00_Part.lean ===
-- ============================================================
-- M00_Part.lean: Young diagrams and basic operations
-- ============================================================

abbrev YD := { p : List ℕ // p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 0 < x }

def ydRow (p : YD) (r : ℕ) : ℕ := p.val.getD r 0

lemma ydRow_eq_getElem (p : YD) {r : ℕ} (h : r < p.val.length) :
    ydRow p r = p.val[r] := by
  unfold ydRow
  exact List.getD_eq_getElem _ _ h

lemma ydRow_eq_zero_of_le (p : YD) {r : ℕ} (h : p.val.length ≤ r) :
    ydRow p r = 0 := by
  simp [ydRow, h]

lemma ydRow_pos_iff (p : YD) (r : ℕ) :
    0 < ydRow p r ↔ r < p.val.length := by
  constructor
  · intro h
    by_contra hge
    have hge' : p.val.length ≤ r := Nat.le_of_not_lt hge
    simp [ydRow_eq_zero_of_le p hge'] at h
  · intro h
    rw [ydRow_eq_getElem p h]
    exact p.property.2 _ (List.getElem_mem h)

lemma ydRow_anti (p : YD) : Antitone (ydRow p) := by
  intro i j hij
  by_cases hj : j < p.val.length
  · have hi : i < p.val.length := lt_of_le_of_lt hij hj
    rw [ydRow_eq_getElem p hi, ydRow_eq_getElem p hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp p.property.1 i j hi hj hlt
  · rw [ydRow_eq_zero_of_le p (Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

lemma yd_ext {p q : YD} (h : ∀ r, ydRow p r = ydRow q r) : p = q := by
  apply Subtype.ext
  have hlen : p.val.length = q.val.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 0 < ydRow p p.val.length := by
        have : ydRow p p.val.length = ydRow q p.val.length := h _
        rw [this, ydRow_pos_iff]
        exact hlt
      exact (lt_irrefl _) ((ydRow_pos_iff p _).mp hp)
    · have hq : 0 < ydRow q q.val.length := by
        have : ydRow p q.val.length = ydRow q q.val.length := h _
        rw [← this, ydRow_pos_iff]
        exact hgt
      exact (lt_irrefl _) ((ydRow_pos_iff q _).mp hq)
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have := h i
  rw [ydRow_eq_getElem p hi1, ydRow_eq_getElem q hi2] at this
  exact this

def ydEmpty : YD := ⟨[], by simp, by simp⟩

lemma ydRow_empty (r : ℕ) : ydRow ydEmpty r = 0 := rfl

lemma yd_eq_empty_iff (p : YD) : p = ydEmpty ↔ p.val = [] := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma yd_eq_empty_of_row_zero {p : YD} (h : ydRow p 0 = 0) : p = ydEmpty := by
  apply yd_ext
  intro r
  have := ydRow_anti p (Nat.zero_le r)
  simp [ydRow_empty] at this ⊢
  omega

def ydSize (p : YD) : ℕ := p.val.sum

lemma ydSize_empty : ydSize ydEmpty = 0 := rfl

lemma ydSize_eq_zero_iff (p : YD) : ydSize p = 0 ↔ p = ydEmpty := by
  constructor
  · intro h
    cases hp : p.val with
    | nil => exact Subtype.ext hp
    | cons a l =>
      have ha : 0 < a := p.property.2 a (by simp [hp])
      have : a + l.sum = 0 := by simpa [ydSize, hp] using h
      omega
  · intro h; subst h; rfl

-- Helper to build a YD from an antitone function with f m = 0
lemma yd_takeWhile_spec (f : ℕ → ℕ) (hanti : Antitone f) (m : ℕ) (hm : f m = 0) :
    let l := ((List.range m).map f).takeWhile (fun x => decide (0 < x))
    (l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x) ∧
    ∀ r, l.getD r 0 = f r := by
  intro l
  have hmap_pw : ((List.range m).map f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro i j hij
    exact hanti (le_of_lt hij)
  have hsub : List.Sublist l ((List.range m).map f) := List.takeWhile_sublist _
  have hpw : l.Pairwise (· ≥ ·) := hmap_pw.sublist hsub
  have hpos : ∀ x ∈ l, 0 < x := by
    intro x hx
    have := List.mem_takeWhile_imp hx
    exact of_decide_eq_true this
  refine ⟨⟨hpw, hpos⟩, ?_⟩
  intro r
  by_cases hr : r < m
  · by_cases hfr : 0 < f r
    · have hall : ∀ i ∈ (List.range m).take (r + 1), decide (0 < f i) = true := by
        intro i hi
        have hi_lt : i < r + 1 := by
          have : (List.range m).take (r + 1) = List.range (min (r + 1) m) := by
            simp [List.take_range]
          rw [this] at hi
          have := List.mem_range.mp hi
          omega
        exact decide_eq_true (lt_of_lt_of_le hfr (hanti (by omega)))
      have hlen_le : r + 1 ≤ l.length := by
        have h1 : r + 1 ≤ ((List.range m).map f).length := by simp; omega
        have htake_eq : (((List.range m).map f).take (r + 1)).takeWhile (fun x => decide (0 < x)) =
            ((List.range m).map f).take (r + 1) := by
          apply List.takeWhile_eq_self_iff.mpr
          intro x hx
          rw [← List.map_take] at hx
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact hall i hi
        have hpre : (((List.range m).map f).take (r + 1)) <+: l := by
          rw [← htake_eq]
          have hsplit : (List.range m).map f =
              ((List.range m).map f).take (r + 1) ++ ((List.range m).map f).drop (r + 1) :=
            (List.take_append_drop _ _).symm
          have htw := congrArg (List.takeWhile (fun x => decide (0 < x))) hsplit
          rw [List.takeWhile_append] at htw
          have hcond : (((List.range m).map f).take (r + 1)).takeWhile (fun x => decide (0 < x)) =
              ((List.range m).map f).take (r + 1) := htake_eq
          have hlen_eq : (List.takeWhile (fun x => decide (0 < x))
              (((List.range m).map f).take (r + 1))).length =
              (((List.range m).map f).take (r + 1)).length := by rw [hcond]
          dsimp only [l]
          rw [htw]
          simp only [hcond, ite_true]
          exact List.prefix_append _ _
        calc r + 1 = (((List.range m).map f).take (r + 1)).length := by
              rw [List.length_take]; simp; omega
          _ ≤ l.length := hpre.length_le
      have hget : l[r]'(by omega) = f r := by
        have hpre_get : ∀ (k : ℕ) (hk : k < l.length),
            l[k] = ((List.range m).map f)[k]'(lt_of_lt_of_le hk hsub.length_le) := by
          intro k hk
          have hpref : l <+: ((List.range m).map f) := List.takeWhile_prefix _
          exact hpref.getElem hk
        rw [hpre_get r (by omega)]
        simp [List.getElem_map, List.getElem_range]
      simp [hget, (show r < l.length by omega)]
    · have hfr0 : f r = 0 := Nat.eq_zero_of_not_pos hfr
      have hlen_le : l.length ≤ r := by
        by_contra hgt
        push Not at hgt
        have hpref : l <+: ((List.range m).map f) := List.takeWhile_prefix _
        have hl_pos : 0 < l[r]'hgt := hpos _ (List.getElem_mem hgt)
        have hval : l[r]'hgt = f r := by
          rw [hpref.getElem hgt]
          simp [List.getElem_map, List.getElem_range]
        omega
      rw [List.getD_eq_default _ _ hlen_le, hfr0]
  · have hfr0 : f r = 0 := by
      have : f r ≤ f m := hanti (Nat.le_of_not_lt hr)
      omega
    have hlen_le : l.length ≤ r := le_trans hsub.length_le (by simp; omega)
    rw [List.getD_eq_default _ _ hlen_le, hfr0]

def ydOfFn (m : ℕ) (f : ℕ → ℕ) (hanti : Antitone f) (hm : f m = 0) : YD :=
  ⟨((List.range m).map f).takeWhile (fun x => decide (0 < x)),
    (yd_takeWhile_spec f hanti m hm).1⟩

@[simp] lemma ydRow_ydOfFn (m : ℕ) (f : ℕ → ℕ) (hanti : Antitone f) (hm : f m = 0) (r : ℕ) :
    ydRow (ydOfFn m f hanti hm) r = f r :=
  (yd_takeWhile_spec f hanti m hm).2 r

-- Add/remove a box in row r
def ydAddable (p : YD) (r : ℕ) : Prop :=
  r = 0 ∨ ydRow p r < ydRow p (r - 1)

instance (p : YD) (r : ℕ) : Decidable (ydAddable p r) :=
  inferInstanceAs (Decidable (r = 0 ∨ ydRow p r < ydRow p (r - 1)))

def ydRemovable (p : YD) (r : ℕ) : Prop :=
  ydRow p (r + 1) < ydRow p r

instance (p : YD) (r : ℕ) : Decidable (ydRemovable p r) :=
  inferInstanceAs (Decidable (ydRow p (r + 1) < ydRow p r))

def ydAddFn (p : YD) (r k : ℕ) : ℕ :=
  if k = r then ydRow p k + 1 else ydRow p k

def ydAddBox (p : YD) (r : ℕ) (h : ydAddable p r) : YD :=
  ydOfFn (max p.val.length (r + 1)) (ydAddFn p r)
    (by
      intro i j hij
      unfold ydAddFn
      by_cases hi : i = r <;> by_cases hj : j = r
      · subst hi hj; omega
      · subst hi
        simp only [ite_true, hj, ite_false]
        have := ydRow_anti p hij
        omega
      · subst hj
        simp only [hi, ite_false, ite_true]
        cases h with
        | inl hr0 => omega
        | inr hlt =>
          have hi_le : i ≤ j - 1 := by omega
          have := ydRow_anti p hi_le
          omega
      · simp only [hi, hj, ite_false]
        exact ydRow_anti p hij)
    (by
      unfold ydAddFn
      have hne : max p.val.length (r + 1) ≠ r := by omega
      simp only [hne, ite_false]
      exact ydRow_eq_zero_of_le p (le_max_left _ _))

@[simp] lemma ydRow_ydAddBox (p : YD) (r : ℕ) (h : ydAddable p r) (k : ℕ) :
    ydRow (ydAddBox p r h) k = if k = r then ydRow p k + 1 else ydRow p k := by
  exact ydRow_ydOfFn _ _ _ _ k

def ydRemFn (p : YD) (r k : ℕ) : ℕ :=
  if k = r then ydRow p k - 1 else ydRow p k

def ydRemBox (p : YD) (r : ℕ) (h : ydRemovable p r) : YD :=
  ydOfFn p.val.length (ydRemFn p r)
    (by
      intro i j hij
      unfold ydRemFn
      by_cases hi : i = r <;> by_cases hj : j = r
      · subst hi hj; omega
      · subst hi
        simp only [ite_true, hj, ite_false]
        have hlt : i + 1 ≤ j := by omega
        have := ydRow_anti p hlt
        unfold ydRemovable at h
        omega
      · subst hj
        simp only [hi, ite_false, ite_true]
        have := ydRow_anti p hij
        omega
      · simp only [hi, hj, ite_false]
        exact ydRow_anti p hij)
    (by
      unfold ydRemFn
      split_ifs with heq
      · rw [ydRow_eq_zero_of_le p le_rfl]
      · exact ydRow_eq_zero_of_le p le_rfl)

@[simp] lemma ydRow_ydRemBox (p : YD) (r : ℕ) (h : ydRemovable p r) (k : ℕ) :
    ydRow (ydRemBox p r h) k = if k = r then ydRow p k - 1 else ydRow p k := by
  exact ydRow_ydOfFn _ _ _ _ k

lemma ydRemBox_ydAddBox (p : YD) (r : ℕ) (h : ydAddable p r) :
    ydRemBox (ydAddBox p r h) r (by
      unfold ydRemovable
      simp only [ydRow_ydAddBox, ite_true, show r + 1 ≠ r by omega, ite_false]
      have := ydRow_anti p (Nat.le_succ r)
      simp only [Nat.succ_eq_add_one] at this
      omega) = p := by
  apply yd_ext
  intro k
  simp only [ydRow_ydRemBox, ydRow_ydAddBox]
  split_ifs with hk
  · omega
  · rfl

lemma ydAddBox_ydRemBox (p : YD) (r : ℕ) (h : ydRemovable p r) :
    ydAddBox (ydRemBox p r h) r (by
      unfold ydAddable
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        simp only [ydRow_ydRemBox, ite_true, show r - 1 ≠ r by omega, ite_false]
        have h1 : ydRow p r ≤ ydRow p (r - 1) := ydRow_anti p (Nat.sub_le r 1)
        unfold ydRemovable at h
        omega) = p := by
  apply yd_ext
  intro k
  simp only [ydRow_ydAddBox, ydRow_ydRemBox]
  split_ifs with hk
  · unfold ydRemovable at h; subst hk; omega
  · rfl

lemma ydAddBox_injective_row (p : YD) {r₁ r₂ : ℕ} (h₁ : ydAddable p r₁) (h₂ : ydAddable p r₂)
    (heq : ydAddBox p r₁ h₁ = ydAddBox p r₂ h₂) : r₁ = r₂ := by
  by_contra hne
  have := congrArg (fun q => ydRow q r₁) heq
  simp [hne] at this

lemma ydRemBox_injective_row (p : YD) {r₁ r₂ : ℕ} (h₁ : ydRemovable p r₁) (h₂ : ydRemovable p r₂)
    (heq : ydRemBox p r₁ h₁ = ydRemBox p r₂ h₂) : r₁ = r₂ := by
  by_contra hne
  have := congrArg (fun q => ydRow q r₁) heq
  simp [hne] at this
  unfold ydRemovable at h₁
  omega

-- Union and intersection
def ydUnion (p q : YD) : YD :=
  ydOfFn (max p.val.length q.val.length) (fun k => max (ydRow p k) (ydRow q k))
    (fun i j hij => max_le_max (ydRow_anti p hij) (ydRow_anti q hij))
    (by
      rw [ydRow_eq_zero_of_le p (le_max_left _ _), ydRow_eq_zero_of_le q (le_max_right _ _)]
      rfl)

@[simp] lemma ydRow_ydUnion (p q : YD) (k : ℕ) :
    ydRow (ydUnion p q) k = max (ydRow p k) (ydRow q k) :=
  ydRow_ydOfFn _ _ _ _ k

def ydInter (p q : YD) : YD :=
  ydOfFn (min p.val.length q.val.length) (fun k => min (ydRow p k) (ydRow q k))
    (fun i j hij => min_le_min (ydRow_anti p hij) (ydRow_anti q hij))
    (by
      by_cases h : p.val.length ≤ q.val.length
      · simp [min_eq_left h, ydRow_eq_zero_of_le p le_rfl]
      · simp [min_eq_right (le_of_not_ge h), ydRow_eq_zero_of_le q le_rfl])

@[simp] lemma ydRow_ydInter (p q : YD) (k : ℕ) :
    ydRow (ydInter p q) k = min (ydRow p k) (ydRow q k) :=
  ydRow_ydOfFn _ _ _ _ k

-- Covering relation
def ydIsCov (a b : YD) : Prop :=
  ∃ r : ℕ, ∃ h : ydAddable a r, b = ydAddBox a r h

lemma ydIsCov_ne {a b : YD} (h : ydIsCov a b) : a ≠ b := by
  rcases h with ⟨r, hr, rfl⟩
  intro heq
  have := congrArg (fun q => ydRow q r) heq
  simp at this

lemma ydIsCov_iff_rem (a b : YD) :
    ydIsCov a b ↔ ∃ r : ℕ, ∃ h : ydRemovable b r, a = ydRemBox b r h := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, ?_, (ydRemBox_ydAddBox a r hr).symm⟩
    unfold ydRemovable
    simp only [ydRow_ydAddBox, ite_true, show r + 1 ≠ r by omega, ite_false]
    have := ydRow_anti a (Nat.le_succ r)
    simp only [Nat.succ_eq_add_one] at this
    omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, ?_, (ydAddBox_ydRemBox b r hr).symm⟩
    unfold ydAddable
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      simp only [ydRow_ydRemBox, ite_true, show r - 1 ≠ r by omega, ite_false]
      have h1 : ydRow b r ≤ ydRow b (r - 1) := ydRow_anti b (Nat.sub_le r 1)
      unfold ydRemovable at hr
      omega

lemma ydIsCov_le {a b : YD} (h : ydIsCov a b) (k : ℕ) : ydRow a k ≤ ydRow b k := by
  rcases h with ⟨r, hr, rfl⟩
  simp only [ydRow_ydAddBox]
  split_ifs <;> omega

lemma ydLe_eq_of_le {a b : YD} (h : ∀ k, ydRow a k ≤ ydRow b k) :
    a.val.length ≤ b.val.length := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ydRow a b.val.length := (ydRow_pos_iff a _).mpr hlt
  have := h b.val.length
  rw [ydRow_eq_zero_of_le b le_rfl] at this
  omega

-- Unique differing row when ydIsCov a b
noncomputable def ydDiffRow (a b : YD) : ℕ :=
  letI := Classical.propDecidable (ydIsCov a b)
  if h : ydIsCov a b then Classical.choose h else 0

lemma ydDiffRow_spec {a b : YD} (h : ydIsCov a b) :
    ∃ ha : ydAddable a (ydDiffRow a b), b = ydAddBox a (ydDiffRow a b) ha := by
  unfold ydDiffRow
  simp only [dite_eq_left h]
  exact Classical.choose_spec h

lemma ydDiffRow_eq_of_eq {a b : YD} {r : ℕ} (hr : ydAddable a r) (hb : b = ydAddBox a r hr) :
    ydDiffRow a b = r := by
  have hcov : ydIsCov a b := ⟨r, hr, hb⟩
  rcases ydDiffRow_spec hcov with ⟨ha, hba⟩
  exact ydAddBox_injective_row a ha hr (hba.symm.trans hb)

lemma ydRow_of_isCov {a b : YD} (h : ydIsCov a b) (k : ℕ) :
    ydRow b k = if k = ydDiffRow a b then ydRow a k + 1 else ydRow a k := by
  rcases ydDiffRow_spec h with ⟨ha, hb⟩
  have := congrArg (fun q => ydRow q k) hb
  simpa [ydRow_ydAddBox] using this

lemma ydRemovable_of_isCov {a b : YD} (h : ydIsCov a b) : ydRemovable b (ydDiffRow a b) := by
  unfold ydRemovable
  rw [ydRow_of_isCov h (ydDiffRow a b), ydRow_of_isCov h (ydDiffRow a b + 1)]
  simp only [ite_true, show ydDiffRow a b + 1 ≠ ydDiffRow a b by omega, ite_false]
  have := ydRow_anti a (Nat.le_succ (ydDiffRow a b))
  simp only [Nat.succ_eq_add_one] at this
  omega

lemma ydRemBox_diffRow_eq {a b : YD} (h : ydIsCov a b) :
    ydRemBox b (ydDiffRow a b) (ydRemovable_of_isCov h) = a := by
  apply yd_ext
  intro k
  rw [ydRow_ydRemBox, ydRow_of_isCov h k]
  split_ifs <;> omega

lemma ydAddable_succ_of_isCov {a b : YD} (h : ydIsCov a b) :
    ydAddable b (ydDiffRow a b + 1) := by
  right
  rw [show ydDiffRow a b + 1 - 1 = ydDiffRow a b by omega]
  rw [ydRow_of_isCov h (ydDiffRow a b + 1), ydRow_of_isCov h (ydDiffRow a b)]
  simp only [show ydDiffRow a b + 1 ≠ ydDiffRow a b by omega, ite_false, ite_true]
  have := ydRow_anti a (Nat.le_succ (ydDiffRow a b))
  simp only [Nat.succ_eq_add_one] at this
  omega

lemma ydRemovable_pred_of_diffRow_pos {b d : YD} (h : ydIsCov b d) (hpos : 0 < ydDiffRow b d) :
    ydRemovable b (ydDiffRow b d - 1) := by
  rcases ydDiffRow_spec h with ⟨hb, _⟩
  cases hb with
  | inl hr0 => omega
  | inr hlt =>
    unfold ydRemovable
    rwa [show ydDiffRow b d - 1 + 1 = ydDiffRow b d by omega]

lemma ydAddBox_rem_pred_eq_isCov {b d : YD} (h : ydIsCov b d) (hpos : 0 < ydDiffRow b d) :
    let a := ydRemBox b (ydDiffRow b d - 1) (ydRemovable_pred_of_diffRow_pos h hpos)
    ydIsCov a b ∧ ydDiffRow a b = ydDiffRow b d - 1 := by
  intro a
  have hcov : ydIsCov a b := (ydIsCov_iff_rem a b).mpr ⟨ydDiffRow b d - 1, _, rfl⟩
  refine ⟨hcov, ?_⟩
  have hadd : ydAddable a (ydDiffRow b d - 1) := by
    by_cases h0 : ydDiffRow b d - 1 = 0
    · exact Or.inl h0
    · right
      dsimp [a]
      rw [ydRow_ydRemBox, ydRow_ydRemBox]
      simp only [ite_true, show ydDiffRow b d - 1 - 1 ≠ ydDiffRow b d - 1 by omega, ite_false]
      have h1 := ydRow_anti b (Nat.sub_le (ydDiffRow b d - 1) 1)
      have h2 := ydRemovable_pred_of_diffRow_pos h hpos
      unfold ydRemovable at h2
      omega
  have hb : b = ydAddBox a (ydDiffRow b d - 1) hadd := by
    apply yd_ext
    intro k
    dsimp [a]
    rw [ydRow_ydAddBox, ydRow_ydRemBox]
    have h2 := ydRemovable_pred_of_diffRow_pos h hpos
    unfold ydRemovable at h2
    split_ifs with hk
    · subst hk; omega
    · rfl
  exact ydDiffRow_eq_of_eq hadd hb

-- Diamond lemma for union/intersection of two distinct covers
lemma ydCov_union_of_ne {a b c : YD} (hb : ydIsCov a b) (hc : ydIsCov a c) (hne : b ≠ c) :
    ydIsCov b (ydUnion b c) ∧ ydIsCov c (ydUnion b c) ∧ ydInter b c = a := by
  have hr_ne : ydDiffRow a b ≠ ydDiffRow a c := by
    intro heq
    apply hne
    apply yd_ext
    intro k
    rw [ydRow_of_isCov hb k, ydRow_of_isCov hc k, heq]
  have hbc_inter : ydInter b c = a := by
    apply yd_ext
    intro k
    rw [ydRow_ydInter, ydRow_of_isCov hb k, ydRow_of_isCov hc k]
    split_ifs with h1 h2
    · exfalso; exact hr_ne (h1.symm.trans h2)
    · omega
    · omega
    · omega
  have hadd_bc : ydAddable b (ydDiffRow a c) := by
    rcases ydDiffRow_spec hc with ⟨hc_add, _⟩
    cases hc_add with
    | inl h0 => exact Or.inl h0
    | inr hlt =>
      right
      rw [ydRow_of_isCov hb (ydDiffRow a c), ydRow_of_isCov hb (ydDiffRow a c - 1)]
      simp only [hr_ne.symm, ite_false]
      split_ifs <;> omega
  have hadd_cb : ydAddable c (ydDiffRow a b) := by
    rcases ydDiffRow_spec hb with ⟨hb_add, _⟩
    cases hb_add with
    | inl h0 => exact Or.inl h0
    | inr hlt =>
      right
      rw [ydRow_of_isCov hc (ydDiffRow a b), ydRow_of_isCov hc (ydDiffRow a b - 1)]
      simp only [hr_ne, ite_false]
      split_ifs <;> omega
  have hu_b : ydUnion b c = ydAddBox b (ydDiffRow a c) hadd_bc := by
    apply yd_ext
    intro k
    rw [ydRow_ydUnion, ydRow_ydAddBox, ydRow_of_isCov hb k, ydRow_of_isCov hc k]
    split_ifs with h1 h2 <;> omega
  have hu_c : ydUnion b c = ydAddBox c (ydDiffRow a b) hadd_cb := by
    apply yd_ext
    intro k
    rw [ydRow_ydUnion, ydRow_ydAddBox, ydRow_of_isCov hb k, ydRow_of_isCov hc k]
    split_ifs with h1 h2 <;> omega
  exact ⟨⟨_, hadd_bc, hu_b⟩, ⟨_, hadd_cb, hu_c⟩, hbc_inter⟩

lemma ydCov_inter_of_ne {b c d : YD} (hb : ydIsCov b d) (hc : ydIsCov c d) (hne : b ≠ c) :
    ydIsCov (ydInter b c) b ∧ ydIsCov (ydInter b c) c ∧ ydUnion b c = d := by
  have hb_rem := ydRemovable_of_isCov hb
  have hc_rem := ydRemovable_of_isCov hc
  have hb_eq := ydRemBox_diffRow_eq hb
  have hc_eq := ydRemBox_diffRow_eq hc
  set rb := ydDiffRow b d
  set rc := ydDiffRow c d
  have hr_ne : rb ≠ rc := by
    intro heq
    apply hne
    rw [← hb_eq, ← hc_eq]
    apply yd_ext
    intro k
    rw [ydRow_ydRemBox, ydRow_ydRemBox]
    change (if k = rb then ydRow d k - 1 else ydRow d k) =
           (if k = rc then ydRow d k - 1 else ydRow d k)
    rw [heq]
  have hu : ydUnion b c = d := by
    apply yd_ext
    intro k
    rw [ydRow_ydUnion, ← hb_eq, ← hc_eq, ydRow_ydRemBox, ydRow_ydRemBox]
    split_ifs with h1 h2
    · exfalso; exact hr_ne (h1.symm.trans h2)
    · omega
    · omega
    · omega
  have hrem_bc : ydRemovable b rc := by
    unfold ydRemovable
    rw [← hb_eq, ydRow_ydRemBox, ydRow_ydRemBox]
    change (if rc + 1 = rb then ydRow d (rc + 1) - 1 else ydRow d (rc + 1)) <
           (if rc = rb then ydRow d rc - 1 else ydRow d rc)
    simp only [hr_ne.symm, ite_false]
    unfold ydRemovable at hc_rem
    split_ifs <;> omega
  have hrem_cb : ydRemovable c rb := by
    unfold ydRemovable
    rw [← hc_eq, ydRow_ydRemBox, ydRow_ydRemBox]
    change (if rb + 1 = rc then ydRow d (rb + 1) - 1 else ydRow d (rb + 1)) <
           (if rb = rc then ydRow d rb - 1 else ydRow d rb)
    simp only [hr_ne, ite_false]
    unfold ydRemovable at hb_rem
    split_ifs <;> omega
  have hi_b : ydInter b c = ydRemBox b rc hrem_bc := by
    apply yd_ext
    intro k
    rw [ydRow_ydInter, ydRow_ydRemBox, ← hb_eq, ← hc_eq, ydRow_ydRemBox, ydRow_ydRemBox]
    split_ifs with h1 h2 <;> omega
  have hi_c : ydInter b c = ydRemBox c rb hrem_cb := by
    apply yd_ext
    intro k
    rw [ydRow_ydInter, ydRow_ydRemBox, ← hb_eq, ← hc_eq, ydRow_ydRemBox, ydRow_ydRemBox]
    split_ifs with h1 h2 <;> omega
  exact ⟨(ydIsCov_iff_rem _ _).mpr ⟨rc, hrem_bc, hi_b⟩,
         (ydIsCov_iff_rem _ _).mpr ⟨rb, hrem_cb, hi_c⟩, hu⟩

-- Transpose of a Young diagram
def ydTransFn (p : YD) (c : ℕ) : ℕ :=
  (Finset.range p.val.length |>.filter (fun r => c < ydRow p r)).card

lemma ydTransFn_anti (p : YD) : Antitone (ydTransFn p) := by
  intro c₁ c₂ hle
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
  exact ⟨hr.1, lt_of_le_of_lt hle hr.2⟩

lemma ydTransFn_eq_zero (p : YD) : ydTransFn p (ydRow p 0) = 0 := by
  rw [ydTransFn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _
  exact not_lt_of_ge (ydRow_anti p (Nat.zero_le r))

def ydTrans (p : YD) : YD :=
  ydOfFn (ydRow p 0) (ydTransFn p) (ydTransFn_anti p) (ydTransFn_eq_zero p)

@[simp] lemma ydRow_ydTrans (p : YD) (c : ℕ) :
    ydRow (ydTrans p) c = (Finset.range p.val.length |>.filter (fun r => c < ydRow p r)).card := by
  simp [ydTrans, ydTransFn]

lemma ydRow_ydTrans_gt_iff (p : YD) (r c : ℕ) :
    r < ydRow (ydTrans p) c ↔ c < ydRow p r := by
  rw [ydRow_ydTrans]
  have hfilt : (Finset.range p.val.length).filter (fun i => c < ydRow p i) =
      Finset.range (Finset.range p.val.length |>.filter (fun i => c < ydRow p i)).card := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hsub : Finset.range (i + 1) ⊆ (Finset.range p.val.length).filter (fun j => c < ydRow p j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        refine ⟨by omega, lt_of_lt_of_le hi.2 (ydRow_anti p (by omega))⟩
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    · simp
  constructor
  · intro hr
    have hmem : r ∈ (Finset.range p.val.length).filter (fun i => c < ydRow p i) := by
      rw [hfilt, Finset.mem_range]; exact hr
    exact (Finset.mem_filter.mp hmem).2
  · intro hc
    have hlen : r < p.val.length := (ydRow_pos_iff p r).mp (by omega)
    have hmem : r ∈ (Finset.range p.val.length).filter (fun i => c < ydRow p i) := by
      simp [hlen, hc]
    rw [hfilt, Finset.mem_range] at hmem
    exact hmem

lemma ydTrans_invol (p : YD) : ydTrans (ydTrans p) = p := by
  apply yd_ext
  intro r
  have hiff : ∀ c, c < ydRow (ydTrans (ydTrans p)) r ↔ c < ydRow p r := by
    intro c
    rw [ydRow_ydTrans_gt_iff, ydRow_ydTrans_gt_iff]
  by_cases hne : ydRow (ydTrans (ydTrans p)) r = ydRow p r
  · exact hne
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
    · exact absurd ((hiff _).mp hgt) (lt_irrefl _)

@[simp] lemma ydTrans_empty : ydTrans ydEmpty = ydEmpty := by
  apply yd_ext
  intro c
  rw [ydRow_ydTrans, ydRow_empty]
  change (Finset.filter (fun r => c < ydRow ydEmpty r) (Finset.range 0)).card = 0
  simp

lemma ydTrans_head (p : YD) : ydRow (ydTrans p) 0 = p.val.length := by
  rw [ydRow_ydTrans]
  have : (Finset.range p.val.length).filter (fun r => 0 < ydRow p r) = Finset.range p.val.length := by
    apply Finset.filter_true_of_mem
    intro r hr
    exact (ydRow_pos_iff p r).mpr (Finset.mem_range.mp hr)
  rw [this, Finset.card_range]

lemma ydTrans_length (p : YD) : (ydTrans p).val.length = ydRow p 0 := by
  have := ydTrans_head (ydTrans p)
  rw [ydTrans_invol] at this
  exact this.symm

lemma ydTrans_injective : Function.Injective ydTrans :=
  Function.Involutive.injective ydTrans_invol

lemma ydIsCov_trans {a b : YD} (h : ydIsCov a b) : ydIsCov (ydTrans a) (ydTrans b) := by
  set r := ydDiffRow a b
  set c := ydRow a r
  have hadd_c : ydAddable (ydTrans a) c := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      have h1 : ¬ r < ydRow (ydTrans a) c := by
        rw [ydRow_ydTrans_gt_iff]; exact lt_irrefl _
      have h2 : r < ydRow (ydTrans a) (c - 1) := by
        rw [ydRow_ydTrans_gt_iff]; omega
      omega
  refine ⟨c, hadd_c, ?_⟩
  apply yd_ext
  intro k
  have heq_trans : ydRow (ydTrans a) c = r := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have := (ydRow_ydTrans_gt_iff a r c).mp hgt
      omega
    · by_cases hr0 : r = 0
      · omega
      · have hprev : r - 1 < ydRow (ydTrans a) c := by
          rw [ydRow_ydTrans_gt_iff]
          rcases ydDiffRow_spec h with ⟨ha, _⟩
          cases ha with
          | inl h0 => exact absurd h0 hr0
          | inr hlt => exact hlt
        omega
  have hiff : ∀ i, i < ydRow (ydTrans b) k ↔ i < ydRow (ydAddBox (ydTrans a) c hadd_c) k := by
    intro i
    rw [ydRow_ydTrans_gt_iff, ydRow_of_isCov h i, ydRow_ydAddBox]
    by_cases hk : k = c
    · subst hk
      rw [ite_eq_left rfl, heq_trans]
      by_cases hi : i = r
      · subst hi
        rw [ite_eq_left rfl]
        change c < c + 1 ↔ r < r + 1
        omega
      · rw [ite_eq_right hi, ← ydRow_ydTrans_gt_iff, heq_trans]
        omega
    · rw [ite_eq_right hk, ydRow_ydTrans_gt_iff]
      split_ifs with hi
      · subst hi; change k < c + 1 ↔ k < c; omega
      · rfl
  by_cases hne : ydRow (ydTrans b) k = ydRow (ydAddBox (ydTrans a) c hadd_c) k
  · exact hne
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
    · exact absurd ((hiff _).mp hgt) (lt_irrefl _)

-- === MODULE: M01_FominLocal.lean ===
-- ============================================================
-- M01_FominLocal.lean: Local Fomin growth square bijection
-- ============================================================

open scoped Classical

noncomputable def fominFwd (a b c : YD) (m : Bool) : YD :=
  if m then
    ydAddBox a 0 (Or.inl rfl)
  else if b = a then c
  else if c = a then b
  else if b ≠ c then ydUnion b c
  else if h : ydIsCov a b then
    ydAddBox b (ydDiffRow a b + 1) (ydAddable_succ_of_isCov h)
  else b

noncomputable def fominBwd (b c d : YD) : YD × Bool :=
  if b = d ∧ c = d then (d, false)
  else if b = d then (c, false)
  else if c = d then (b, false)
  else if b ≠ c then (ydInter b c, false)
  else if h : ydIsCov b d then
    if hpos : 0 < ydDiffRow b d then
      (ydRemBox b (ydDiffRow b d - 1) (ydRemovable_pred_of_diffRow_pos h hpos), false)
    else
      (b, true)
  else (b, false)

def ValidSquare (a b c d : YD) (m : Bool) : Prop :=
  (m = true ∧ a = b ∧ a = c ∧ d = ydAddBox a 0 (Or.inl rfl)) ∨
  (m = false ∧ (a = b ∨ ydIsCov a b) ∧ (a = c ∨ ydIsCov a c) ∧
    (b = d ∨ ydIsCov b d) ∧ (c = d ∨ ydIsCov c d) ∧ d = fominFwd a b c false)

lemma fominFwd_eq_valid {a b c : YD} {m : Bool}
    (hb : a = b ∨ ydIsCov a b) (hc : a = c ∨ ydIsCov a c)
    (hm : m = true → a = b ∧ a = c) :
    ValidSquare a b c (fominFwd a b c m) m := by
  cases m with
  | true =>
    left
    rcases hm rfl with ⟨hab, hac⟩
    exact ⟨rfl, hab, hac, by simp [fominFwd]⟩
  | false =>
    right
    refine ⟨rfl, hb, hc, ?_, ?_, rfl⟩
    · simp only [fominFwd, Bool.false_eq_true, ite_false]
      split_ifs with h1 h2 h3 h4
      · subst h1; exact hc
      · exact Or.inl rfl
      · rcases hb with rfl | hcb
        · exact absurd rfl h1
        · rcases hc with rfl | hcc
          · exact absurd rfl h2
          · exact Or.inr (ydCov_union_of_ne hcb hcc h3).1
      · exact Or.inr ⟨_, ydAddable_succ_of_isCov h4, rfl⟩
      · exact Or.inl rfl
    · simp only [fominFwd, Bool.false_eq_true, ite_false]
      split_ifs with h1 h2 h3 h4
      · exact Or.inl rfl
      · subst h2; exact hb
      · rcases hb with rfl | hcb
        · exact absurd rfl h1
        · rcases hc with rfl | hcc
          · exact absurd rfl h2
          · exact Or.inr (ydCov_union_of_ne hcb hcc h3).2.1
      · push Not at h3; subst h3
        exact Or.inr ⟨_, ydAddable_succ_of_isCov h4, rfl⟩
      · push Not at h3; subst h3; exact Or.inl rfl

lemma fominBwd_fominFwd {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    fominBwd b c d = (a, m) := by
  rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hb, hc, _, _, hd⟩
  · have hcov : ydIsCov a (ydAddBox a 0 (Or.inl rfl)) := ⟨0, Or.inl rfl, rfl⟩
    have hne : a ≠ ydAddBox a 0 (Or.inl rfl) := ydIsCov_ne hcov
    have hdiff : ydDiffRow a (ydAddBox a 0 (Or.inl rfl)) = 0 :=
      ydDiffRow_eq_of_eq (Or.inl rfl) rfl
    simp [fominBwd, hne, hcov, hdiff]
  · subst hd
    simp only [fominFwd, Bool.false_eq_true, ite_false]
    by_cases hba : b = a
    · subst hba
      simp only [ite_true]
      by_cases hca : c = b
      · subst hca; simp [fominBwd]
      · have hne : b ≠ c := Ne.symm hca
        simp [fominBwd, hne]
    · simp only [hba, ite_false]
      by_cases hca : c = a
      · subst hca
        simp [fominBwd, hba, Ne.symm hba]
      · simp only [hca, ite_false]
        have hcb : ydIsCov a b := hb.resolve_left (Ne.symm hba)
        have hcc : ydIsCov a c := hc.resolve_left (Ne.symm hca)
        by_cases hbc : b ≠ c
        · have hdu := ydCov_union_of_ne hcb hcc hbc
          have hbn : b ≠ ydUnion b c := ydIsCov_ne hdu.1
          have hcn : c ≠ ydUnion b c := ydIsCov_ne hdu.2.1
          simp [fominBwd, hbn, hcn, hbc, hdu.2.2]
        · push Not at hbc; subst hbc
          simp only [ne_eq, not_true_eq_false, ite_false, hcb, dite_true]
          have hadd := ydAddable_succ_of_isCov hcb
          set d' := ydAddBox b (ydDiffRow a b + 1) hadd
          have hcov_bd : ydIsCov b d' := ⟨_, hadd, rfl⟩
          have hbn : b ≠ d' := ydIsCov_ne hcov_bd
          have hdiff : ydDiffRow b d' = ydDiffRow a b + 1 := ydDiffRow_eq_of_eq hadd rfl
          have hpos : 0 < ydDiffRow b d' := by rw [hdiff]; omega
          simp only [fominBwd, hbn, and_self, ite_false, ne_eq, not_true_eq_false,
                     hcov_bd, dite_true, hpos]
          refine Prod.ext ?_ rfl
          apply yd_ext
          intro k
          change ydRow (ydRemBox b (ydDiffRow b d' - 1) (ydRemovable_pred_of_diffRow_pos hcov_bd hpos)) k = ydRow a k
          rw [ydRow_ydRemBox, hdiff, show ydDiffRow a b + 1 - 1 = ydDiffRow a b by omega,
              ydRow_of_isCov hcb k]
          split_ifs <;> omega

lemma fominFwd_fominBwd {b c d : YD}
    (hb : b = d ∨ ydIsCov b d) (hc : c = d ∨ ydIsCov c d) :
    let res := fominBwd b c d
    ValidSquare res.1 b c d res.2 := by
  dsimp only [fominBwd]
  by_cases h1 : b = d ∧ c = d
  · rcases h1 with ⟨rfl, rfl⟩
    simp [ValidSquare, fominFwd]
  · simp only [h1, ite_false]
    by_cases h2 : b = d
    · subst h2
      have hcn : c ≠ b := fun heq => h1 ⟨rfl, heq⟩
      have hcc : ydIsCov c b := hc.resolve_left hcn
      simp only [ite_true]
      right
      refine ⟨rfl, Or.inr hcc, Or.inl rfl, Or.inl rfl, hc, ?_⟩
      simp [fominFwd, hcn]
    · simp only [h2, ite_false]
      by_cases h3 : c = d
      · subst h3
        have hcb : ydIsCov b c := hb.resolve_left h2
        simp only [ite_true]
        right
        refine ⟨rfl, Or.inl rfl, Or.inr hcb, hb, Or.inl rfl, ?_⟩
        simp [fominFwd, h2]
      · simp only [h3, ite_false]
        have hcb : ydIsCov b d := hb.resolve_left h2
        have hcc : ydIsCov c d := hc.resolve_left h3
        by_cases h4 : b ≠ c
        · simp only [h4, ne_eq, not_false_eq_true, ite_true]
          have hdi := ydCov_inter_of_ne hcb hcc h4
          have hnb : b ≠ ydInter b c := (ydIsCov_ne hdi.1).symm
          have hnc : c ≠ ydInter b c := (ydIsCov_ne hdi.2.1).symm
          right
          refine ⟨rfl, Or.inr hdi.1, Or.inr hdi.2.1, hb, hc, ?_⟩
          simp [fominFwd, hnb, hnc, h4, hdi.2.2]
        · push Not at h4; subst h4
          simp only [ne_eq, not_true_eq_false, ite_false, hcb, dite_true]
          by_cases hpos : 0 < ydDiffRow b d
          · simp only [hpos, dite_true]
            have hrem := ydAddBox_rem_pred_eq_isCov hcb hpos
            set a' := ydRemBox b (ydDiffRow b d - 1) (ydRemovable_pred_of_diffRow_pos hcb hpos)
            have hnb : b ≠ a' := (ydIsCov_ne hrem.1).symm
            right
            refine ⟨rfl, Or.inr hrem.1, Or.inr hrem.1, hb, hb, ?_⟩
            simp only [fominFwd, Bool.false_eq_true, ite_false, hnb,
                       ne_eq, not_true_eq_false, hrem.1, dite_true]
            apply yd_ext
            intro k
            rw [ydRow_ydAddBox, hrem.2, show ydDiffRow b d - 1 + 1 = ydDiffRow b d by omega,
                ydRow_of_isCov hcb k]
          · simp only [hpos, dite_false]
            have hzero : ydDiffRow b d = 0 := Nat.eq_zero_of_not_pos hpos
            left
            refine ⟨rfl, rfl, rfl, ?_⟩
            apply yd_ext
            intro k
            have ha0 : ydAddable b 0 := Or.inl rfl
            change ydRow d k = ydRow (ydAddBox b 0 ha0) k
            rw [ydRow_ydAddBox b 0 ha0 k, ydRow_of_isCov hcb k, hzero]

lemma validSquare_col_eq_iff {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    c = d ↔ m = false ∧ a = b := by
  rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hb, hc, _, _, hd⟩
  · have hcov : ydIsCov a (ydAddBox a 0 (Or.inl rfl)) := ⟨0, Or.inl rfl, rfl⟩
    simp [ydIsCov_ne hcov]
  · subst hd
    simp only [fominFwd, Bool.false_eq_true, ite_false, true_and]
    split_ifs with h1 h2 h3 h4
    · subst h1; simp
    · subst h2; exact ⟨fun h => absurd h.symm h1, fun h => absurd h.symm h1⟩
    · rcases hb with rfl | hcb
      · exact absurd rfl h1
      · rcases hc with rfl | hcc
        · exact absurd rfl h2
        · have hdu := ydCov_union_of_ne hcb hcc h3
          exact ⟨fun h => absurd h (ydIsCov_ne hdu.2.1), fun h => absurd h (ydIsCov_ne hcb)⟩
    · push Not at h3; subst h3
      have hcov : ydIsCov b (ydAddBox b (ydDiffRow a b + 1) (ydAddable_succ_of_isCov h4)) :=
        ⟨_, ydAddable_succ_of_isCov h4, rfl⟩
      exact ⟨fun h => absurd h (ydIsCov_ne hcov), fun h => absurd h.symm h1⟩
    · push Not at h3; subst h3
      exact absurd (hb.resolve_left (Ne.symm h1)) h4

lemma validSquare_row_eq_iff {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    b = d ↔ m = false ∧ a = c := by
  have hv_sym : ValidSquare a c b d m := by
    rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hb, hc, hbd, hcd, hd⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · right
      refine ⟨rfl, hc, hb, hcd, hbd, ?_⟩
      rw [hd]
      simp only [fominFwd, Bool.false_eq_true, ite_false]
      by_cases h1 : b = a
      · subst h1; by_cases h2 : c = b <;> simp [h2]
      · by_cases h2 : c = a
        · subst h2; simp [h1]
        · by_cases h3 : b = c
          · subst h3; simp [h1]
          · have h3' : c ≠ b := Ne.symm h3
            simp [h1, h2, h3, h3']
            apply yd_ext; intro k; simp [max_comm]
  exact validSquare_col_eq_iff hv_sym

lemma validSquare_det {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    d = fominFwd a b c m := by
  rcases hv with ⟨rfl, _, _, hd⟩ | ⟨rfl, _, _, _, _, hd⟩
  · simpa [fominFwd] using hd
  · exact hd

lemma validSquare_ab {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    a = b ∨ ydIsCov a b := by
  rcases hv with ⟨_, h, _, _⟩ | ⟨_, h, _, _, _, _⟩
  · exact Or.inl h
  · exact h

lemma validSquare_ac {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    a = c ∨ ydIsCov a c := by
  rcases hv with ⟨_, _, h, _⟩ | ⟨_, _, h, _, _, _⟩
  · exact Or.inl h
  · exact h

lemma validSquare_bd {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    b = d ∨ ydIsCov b d := by
  rcases hv with ⟨_, rfl, _, rfl⟩ | ⟨_, _, _, h, _, _⟩
  · exact Or.inr ⟨0, Or.inl rfl, rfl⟩
  · exact h

lemma validSquare_cd {a b c d : YD} {m : Bool} (hv : ValidSquare a b c d m) :
    c = d ∨ ydIsCov c d := by
  rcases hv with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, h, _⟩
  · exact Or.inr ⟨0, Or.inl rfl, rfl⟩
  · exact h

-- === MODULE: M02_FominGrid.lean ===
-- ============================================================
-- M02_FominGrid.lean: Growth diagram bijection on triangles
-- ============================================================

def ValidArcs (n : ℕ) (A : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ A, p.1 < p.2) ∧
  (∀ i j₁ j₂, (i, j₁) ∈ A → (i, j₂) ∈ A → j₁ = j₂) ∧
  (∀ i₁ i₂ j, (i₁, j) ∈ A → (i₂, j) ∈ A → i₁ = i₂)

def arcMinSet (n : ℕ) (A : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∀ i : Fin n, (i, j) ∉ A)

def arcMaxSet (n : ℕ) (A : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ j : Fin n, (i, j) ∉ A)

def arcBit (n : ℕ) (A : Finset (Fin n × Fin n)) (i j : ℕ) : Bool :=
  if hi : i < n then
    if hj : j < n then
      decide ((⟨i, hi⟩, ⟨j, hj⟩) ∈ A)
    else false
  else false

lemma arcBit_unique_col (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A)
    {i₁ i₂ j : ℕ} (h₁ : arcBit n A i₁ j = true) (h₂ : arcBit n A i₂ j = true) : i₁ = i₂ := by
  unfold arcBit at h₁ h₂
  by_cases hi1 : i₁ < n
  · by_cases hj : j < n
    · by_cases hi2 : i₂ < n
      · simp only [hi1, hj, hi2, dite_true, decide_eq_true_eq] at h₁ h₂
        exact congrArg Fin.val (hA.2.2 _ _ _ h₁ h₂)
      · simp [hi2] at h₂
    · simp [hj] at h₁
  · simp [hi1] at h₁

lemma arcBit_unique_row (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A)
    {i j₁ j₂ : ℕ} (h₁ : arcBit n A i j₁ = true) (h₂ : arcBit n A i j₂ = true) : j₁ = j₂ := by
  unfold arcBit at h₁ h₂
  by_cases hi : i < n
  · by_cases hj1 : j₁ < n
    · by_cases hj2 : j₂ < n
      · simp only [hi, hj1, hj2, dite_true, decide_eq_true_eq] at h₁ h₂
        exact congrArg Fin.val (hA.2.1 _ _ _ h₁ h₂)
      · simp [hj2] at h₂
    · simp [hj1] at h₁
  · simp [hi] at h₁

-- Forward growth diagram on [0, n] × [0, n]
noncomputable def fwdGrid (n : ℕ) (A : Finset (Fin n × Fin n)) (i j : ℕ) : YD :=
  if h : i = 0 ∨ n ≤ j then ydEmpty
  else
    have hi : i - 1 < i := by omega
    have hj : n - (j + 1) < n - j := by omega
    fominFwd
      (fwdGrid n A (i - 1) (j + 1))
      (fwdGrid n A (i - 1) j)
      (fwdGrid n A i (j + 1))
      (arcBit n A (i - 1) j)
termination_by (i, n - j)

lemma fwdGrid_zero_left (n : ℕ) (A : Finset (Fin n × Fin n)) (j : ℕ) :
    fwdGrid n A 0 j = ydEmpty := by
  unfold fwdGrid; simp

lemma fwdGrid_ge_right (n : ℕ) (A : Finset (Fin n × Fin n)) (i j : ℕ) (hj : n ≤ j) :
    fwdGrid n A i j = ydEmpty := by
  unfold fwdGrid; simp [hj]

lemma fwdGrid_step (n : ℕ) (A : Finset (Fin n × Fin n)) (i j : ℕ) (hj : j < n) :
    fwdGrid n A (i + 1) j =
      fominFwd
        (fwdGrid n A i (j + 1))
        (fwdGrid n A i j)
        (fwdGrid n A (i + 1) (j + 1))
        (arcBit n A i j) := by
  conv_lhs => unfold fwdGrid
  have hnot : ¬ (i + 1 = 0 ∨ n ≤ j) := by omega
  simp only [hnot, dite_false, Nat.add_sub_cancel]

lemma fwdGrid_row_inv (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A) :
    ∀ i,
      (∀ j, fwdGrid n A i (j + 1) = fwdGrid n A i j ∨ ydIsCov (fwdGrid n A i (j + 1)) (fwdGrid n A i j)) ∧
      (∀ j, fwdGrid n A i (j + 1) = fwdGrid n A i j ↔ ∀ r < i, arcBit n A r j = false) := by
  intro i
  induction i with
  | zero =>
    constructor
    · intro j; left; simp [fwdGrid_zero_left]
    · intro j; simp [fwdGrid_zero_left]
  | succ i ihi =>
    rcases ihi with ⟨hb_cov, hb_eq⟩
    have hdown : ∀ d,
        let j := n - d
        (∀ c ≥ j, fwdGrid n A (i + 1) (c + 1) = fwdGrid n A (i + 1) c ∨
          ydIsCov (fwdGrid n A (i + 1) (c + 1)) (fwdGrid n A (i + 1) c)) ∧
        (∀ c ≥ j, fwdGrid n A (i + 1) (c + 1) = fwdGrid n A (i + 1) c ↔
          ∀ r < i + 1, arcBit n A r c = false) ∧
        (fwdGrid n A i j = fwdGrid n A (i + 1) j ↔
          ∀ c ≥ j, arcBit n A i c = false) ∧
        (fwdGrid n A i j = fwdGrid n A (i + 1) j ∨
          ydIsCov (fwdGrid n A i j) (fwdGrid n A (i + 1) j)) := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc; left
          rw [fwdGrid_ge_right n A _ _ (by omega), fwdGrid_ge_right n A _ _ hc]
        · intro c hc
          rw [fwdGrid_ge_right n A _ _ (by omega), fwdGrid_ge_right n A _ _ hc]
          simp only [true_iff]
          intro r _
          simp [arcBit, (show ¬ c < n by omega)]
        · rw [fwdGrid_ge_right n A _ _ le_rfl, fwdGrid_ge_right n A _ _ le_rfl]
          simp only [true_iff]
          intro c hc
          simp [arcBit, (show ¬ c < n by omega)]
        · left; rw [fwdGrid_ge_right n A _ _ le_rfl, fwdGrid_ge_right n A _ _ le_rfl]
      | succ d ihd =>
        by_cases hdn : d < n
        · rcases ihd with ⟨hc_cov, hc_eq, hrow_prev, hrow_cov_prev⟩
          set j := n - (d + 1)
          have hj_lt : j < n := by omega
          have hj_succ : j + 1 = n - d := by omega
          have hm : arcBit n A i j = true →
              fwdGrid n A i (j + 1) = fwdGrid n A i j ∧
              fwdGrid n A i (j + 1) = fwdGrid n A (i + 1) (j + 1) := by
            intro hbit
            constructor
            · rw [hb_eq j]
              intro r hr
              by_contra hne
              have ht : arcBit n A r j = true := by cases h : arcBit n A r j <;> simp_all
              have := arcBit_unique_col n A hA ht hbit
              omega
            · rw [hj_succ, hrow_prev]
              intro c hc
              by_contra hne
              have ht : arcBit n A i c = true := by cases h : arcBit n A i c <;> simp_all
              have := arcBit_unique_row n A hA ht hbit
              omega
          have hvs : ValidSquare
              (fwdGrid n A i (j + 1)) (fwdGrid n A i j)
              (fwdGrid n A (i + 1) (j + 1)) (fwdGrid n A (i + 1) j) (arcBit n A i j) := by
            rw [fwdGrid_step n A i j hj_lt]
            exact fominFwd_eq_valid (hb_cov j) (by rwa [hj_succ]) hm
          have hcol_j : fwdGrid n A (i + 1) (j + 1) = fwdGrid n A (i + 1) j ↔
              ∀ r < i + 1, arcBit n A r j = false := by
            rw [validSquare_col_eq_iff hvs, hb_eq j]
            constructor
            · rintro ⟨hmf, hall⟩ r hr
              by_cases hri : r = i
              · subst hri; exact hmf
              · exact hall r (by omega)
            · intro hall
              exact ⟨hall i (Nat.lt_succ_self i), fun r hr => hall r (Nat.lt_trans hr (Nat.lt_succ_self i))⟩
          have hrow_j : fwdGrid n A i j = fwdGrid n A (i + 1) j ↔
              ∀ c ≥ j, arcBit n A i c = false := by
            rw [validSquare_row_eq_iff hvs, hj_succ, hrow_prev]
            constructor
            · rintro ⟨hmf, hall⟩ c hc
              by_cases hcj : c = j
              · subst hcj; exact hmf
              · exact hall c (by omega)
            · intro hall
              exact ⟨hall j le_rfl, fun c hc => hall c (by omega)⟩
          refine ⟨?_, ?_, hrow_j, validSquare_bd hvs⟩
          · intro c hc
            by_cases hcj : c = j
            · subst hcj; exact validSquare_cd hvs
            · exact hc_cov c (by omega)
          · intro c hc
            by_cases hcj : c = j
            · subst hcj; exact hcol_j
            · exact hc_eq c (by omega)
        · have heq0 : n - (d + 1) = n - d := by omega
          simpa [heq0] using ihd
    have h0 := hdown n
    simp only [Nat.sub_self] at h0
    exact ⟨fun j => h0.1 j (Nat.zero_le _), fun j => h0.2.1 j (Nat.zero_le _)⟩

lemma fwdGrid_row_step_inv (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A)
    (i j : ℕ) :
    (fwdGrid n A i j = fwdGrid n A (i + 1) j ∨ ydIsCov (fwdGrid n A i j) (fwdGrid n A (i + 1) j)) ∧
    (fwdGrid n A i j = fwdGrid n A (i + 1) j ↔ ∀ c ≥ j, arcBit n A i c = false) := by
  have hdown : ∀ d,
      (fwdGrid n A i (n - d) = fwdGrid n A (i + 1) (n - d) ∨
        ydIsCov (fwdGrid n A i (n - d)) (fwdGrid n A (i + 1) (n - d))) ∧
      (fwdGrid n A i (n - d) = fwdGrid n A (i + 1) (n - d) ↔
        ∀ c ≥ n - d, arcBit n A i c = false) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      rw [fwdGrid_ge_right n A _ _ le_rfl, fwdGrid_ge_right n A _ _ le_rfl]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [true_iff]
      intro c hc; simp [arcBit, (show ¬ c < n by omega)]
    | succ d ihd =>
      by_cases hdn : d < n
      · set k := n - (d + 1)
        have hk_lt : k < n := by omega
        have hk_succ : k + 1 = n - d := by omega
        have hri := fwdGrid_row_inv n A hA i
        have hm : arcBit n A i k = true →
            fwdGrid n A i (k + 1) = fwdGrid n A i k ∧
            fwdGrid n A i (k + 1) = fwdGrid n A (i + 1) (k + 1) := by
          intro hbit
          constructor
          · rw [hri.2 k]
            intro r hr
            by_contra hne
            have ht : arcBit n A r k = true := by cases h : arcBit n A r k <;> simp_all
            have := arcBit_unique_col n A hA ht hbit
            omega
          · rw [hk_succ, ihd.2]
            intro c hc
            by_contra hne
            have ht : arcBit n A i c = true := by cases h : arcBit n A i c <;> simp_all
            have := arcBit_unique_row n A hA ht hbit
            omega
        have hvs : ValidSquare
            (fwdGrid n A i (k + 1)) (fwdGrid n A i k)
            (fwdGrid n A (i + 1) (k + 1)) (fwdGrid n A (i + 1) k) (arcBit n A i k) := by
          rw [fwdGrid_step n A i k hk_lt]
          exact fominFwd_eq_valid (hri.1 k) (by rw [hk_succ]; exact ihd.1) hm
        refine ⟨validSquare_bd hvs, ?_⟩
        rw [validSquare_row_eq_iff hvs, hk_succ, ihd.2]
        constructor
        · rintro ⟨hmf, hall⟩ c hc
          by_cases hck : c = k
          · subst hck; exact hmf
          · exact hall c (by omega)
        · intro hall
          exact ⟨hall k le_rfl, fun c hc => hall c (by omega)⟩
      · have heq : n - (d + 1) = n - d := by omega
        rw [heq]; exact ihd
  by_cases hjn : j < n
  · have := hdown (n - j)
    rwa [show n - (n - j) = j by omega] at this
  · rw [fwdGrid_ge_right n A _ _ (by omega), fwdGrid_ge_right n A _ _ (by omega)]
    refine ⟨Or.inl rfl, ?_⟩
    simp only [true_iff]
    intro c hc; simp [arcBit, (show ¬ c < n by omega)]

lemma fwdGrid_validSquare (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A)
    {i j : ℕ} (hj : j < n) :
    ValidSquare
      (fwdGrid n A i (j + 1)) (fwdGrid n A i j)
      (fwdGrid n A (i + 1) (j + 1)) (fwdGrid n A (i + 1) j) (arcBit n A i j) := by
  have hri := fwdGrid_row_inv n A hA i
  have hci := fwdGrid_row_step_inv n A hA i (j + 1)
  rw [fwdGrid_step n A i j hj]
  refine fominFwd_eq_valid (hri.1 j) hci.1 ?_
  intro hbit
  constructor
  · rw [hri.2 j]
    intro r hr
    by_contra hne
    have ht : arcBit n A r j = true := by cases h : arcBit n A r j <;> simp_all
    have := arcBit_unique_col n A hA ht hbit
    omega
  · rw [hci.2]
    intro c hc
    by_contra hne
    have ht : arcBit n A i c = true := by cases h : arcBit n A i c <;> simp_all
    have := arcBit_unique_row n A hA ht hbit
    omega

-- Valid vacillating tableau along the diagonal zigzag
def ValidVac (n : ℕ) (S T : Finset (Fin n)) (rr : Fin (n + 1) → YD) (rr1 : Fin n → YD) : Prop :=
  rr ⟨0, Nat.zero_lt_succ n⟩ = ydEmpty ∧
  rr ⟨n, Nat.lt_succ_self n⟩ = ydEmpty ∧
  ∀ r : Fin n,
    (rr ⟨r.val, by omega⟩ = rr1 r ↔ r ∈ S) ∧
    (rr ⟨r.val + 1, by omega⟩ = rr1 r ↔ r ∈ T) ∧
    (rr1 r = rr ⟨r.val, by omega⟩ ∨ ydIsCov (rr1 r) (rr ⟨r.val, by omega⟩)) ∧
    (rr1 r = rr ⟨r.val + 1, by omega⟩ ∨ ydIsCov (rr1 r) (rr ⟨r.val + 1, by omega⟩))

noncomputable def arcsToVac (n : ℕ) (A : Finset (Fin n × Fin n)) :
    (Fin (n + 1) → YD) × (Fin n → YD) :=
  (fun r => fwdGrid n A r.val r.val, fun r => fwdGrid n A r.val (r.val + 1))

lemma arcsToVac_valid (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A) :
    ValidVac n (arcMinSet n A) (arcMaxSet n A) (arcsToVac n A).1 (arcsToVac n A).2 := by
  refine ⟨fwdGrid_zero_left n A 0, fwdGrid_ge_right n A n n le_rfl, ?_⟩
  intro r
  have hri := fwdGrid_row_inv n A hA r.val
  have hci := fwdGrid_row_step_inv n A hA r.val (r.val + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [arcsToVac]
    rw [eq_comm, hri.2 r.val]
    simp only [arcMinSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i
      by_cases hir : i.val < r.val
      · have := h i.val hir
        simp [arcBit, i.isLt, r.isLt] at this
        exact this
      · intro hmem
        have hlt : i.val < r.val := hA.1 _ hmem
        omega
    · intro h i hir
      have := h ⟨i, lt_trans hir r.isLt⟩
      simp [arcBit, lt_trans hir r.isLt, r.isLt, this]
  · dsimp [arcsToVac]
    rw [eq_comm, hci.2]
    simp only [arcMaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      by_cases hgr : r.val + 1 ≤ j.val
      · have := h j.val hgr
        simp [arcBit, r.isLt, j.isLt] at this
        exact this
      · intro hmem
        have hlt : r.val < j.val := hA.1 _ hmem
        omega
    · intro h c hgr
      by_cases hcn : c < n
      · have := h ⟨c, hcn⟩
        simp [arcBit, r.isLt, hcn, this]
      · simp [arcBit, hcn]
  · exact hri.1 r.val
  · exact hci.1

-- Backward growth diagram from diagonal zigzag
noncomputable def bwdGrid (n : ℕ) (rr : Fin (n + 1) → YD) (rr1 : Fin n → YD) (i j : ℕ) : YD :=
  if hle : i ≤ j ∧ j ≤ n then
    if heq : j = i then rr ⟨i, by omega⟩
    else if heq1 : j = i + 1 then rr1 ⟨i, by omega⟩
    else
      have h1 : (j - 1) - i < j - i := by omega
      have h2 : j - (i + 1) < j - i := by omega
      have h3 : (j - 1) - (i + 1) < j - i := by omega
      (fominBwd
        (bwdGrid n rr rr1 i (j - 1))
        (bwdGrid n rr rr1 (i + 1) j)
        (bwdGrid n rr rr1 (i + 1) (j - 1))).1
  else ydEmpty
termination_by j - i

lemma bwdGrid_diag (n : ℕ) (rr : Fin (n + 1) → YD) (rr1 : Fin n → YD) {r : ℕ} (hr : r ≤ n) :
    bwdGrid n rr rr1 r r = rr ⟨r, by omega⟩ := by
  unfold bwdGrid; simp [hr]

lemma bwdGrid_diag1 (n : ℕ) (rr : Fin (n + 1) → YD) (rr1 : Fin n → YD) {r : ℕ} (hr : r < n) :
    bwdGrid n rr rr1 r (r + 1) = rr1 ⟨r, hr⟩ := by
  unfold bwdGrid
  have h1 : r ≤ r + 1 ∧ r + 1 ≤ n := by omega
  have h2 : r + 1 ≠ r := by omega
  simp [h1, h2]

lemma bwdGrid_step (n : ℕ) (rr : Fin (n + 1) → YD) (rr1 : Fin n → YD)
    {i j : ℕ} (hij : i < j) (hjn : j < n) :
    bwdGrid n rr rr1 i (j + 1) =
      (fominBwd
        (bwdGrid n rr rr1 i j)
        (bwdGrid n rr rr1 (i + 1) (j + 1))
        (bwdGrid n rr rr1 (i + 1) j)).1 := by
  conv_lhs => unfold bwdGrid
  have h1 : i ≤ j + 1 ∧ j + 1 ≤ n := by omega
  have h2 : j + 1 ≠ i := by omega
  have h3 : j + 1 ≠ i + 1 := by omega
  simp [h1, h2]
  intro hji; omega

noncomputable def bwdArcBit (n : ℕ) (rr : Fin (n + 1) → YD) (rr1 : Fin n → YD) (i j : ℕ) : Bool :=
  if i < j ∧ j < n then
    (fominBwd
      (bwdGrid n rr rr1 i j)
      (bwdGrid n rr rr1 (i + 1) (j + 1))
      (bwdGrid n rr rr1 (i + 1) j)).2
  else false

noncomputable def vacToArcs (n : ℕ) (rr : Fin (n + 1) → YD) (rr1 : Fin n → YD) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => bwdArcBit n rr rr1 p.1.val p.2.val = true)

lemma bwdGrid_valid (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) :
    ∀ d i, i + d ≤ n →
      (∀ (h1 : i < i + d),
        bwdGrid n rr rr1 i (i + d) = bwdGrid n rr rr1 i (i + d - 1) ∨
          ydIsCov (bwdGrid n rr rr1 i (i + d)) (bwdGrid n rr rr1 i (i + d - 1))) ∧
      (∀ (h1 : i < i + d),
        bwdGrid n rr rr1 i (i + d) = bwdGrid n rr rr1 (i + 1) (i + d) ∨
          ydIsCov (bwdGrid n rr rr1 i (i + d)) (bwdGrid n rr rr1 (i + 1) (i + d))) ∧
      (∀ (h2 : i + 1 < i + d),
        ValidSquare
          (bwdGrid n rr rr1 i (i + d))
          (bwdGrid n rr rr1 i (i + d - 1))
          (bwdGrid n rr rr1 (i + 1) (i + d))
          (bwdGrid n rr rr1 (i + 1) (i + d - 1))
          (bwdArcBit n rr rr1 i (i + d - 1))) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hi
    match d with
    | 0 =>
      refine ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
    | 1 =>
      have hin : i < n := by omega
      have hsub : i + 1 - 1 = i := by omega
      refine ⟨?_, ?_, fun h => by omega⟩
      · intro _
        rw [hsub, bwdGrid_diag1 n rr rr1 hin, bwdGrid_diag n rr rr1 (by omega)]
        exact (hv.2.2 ⟨i, hin⟩).2.2.1
      · intro _
        rw [bwdGrid_diag1 n rr rr1 hin, bwdGrid_diag n rr rr1 (by omega)]
        exact (hv.2.2 ⟨i, hin⟩).2.2.2
    | d' + 2 =>
      set j := i + d' + 1
      have hij : i < j := by omega
      have hjn : j < n := by omega
      have hsucc : i + (d' + 2) = j + 1 := by omega
      have hsub : i + (d' + 2) - 1 = j := by omega
      have h1 := ih (d' + 1) (by omega) i (by omega)
      have h2 := ih (d' + 1) (by omega) (i + 1) (by omega)
      have hb_cov : bwdGrid n rr rr1 i j = bwdGrid n rr rr1 (i + 1) j ∨
          ydIsCov (bwdGrid n rr rr1 i j) (bwdGrid n rr rr1 (i + 1) j) := by
        simpa [show i + (d' + 1) = j by omega] using h1.2.1 (by omega)
      have hc_cov : bwdGrid n rr rr1 (i + 1) (j + 1) = bwdGrid n rr rr1 (i + 1) j ∨
          ydIsCov (bwdGrid n rr rr1 (i + 1) (j + 1)) (bwdGrid n rr rr1 (i + 1) j) := by
        have := h2.1 (by omega)
        simpa [show i + 1 + (d' + 1) = j + 1 by omega, show j + 1 - 1 = j by omega] using this
      have hvs : ValidSquare
          (bwdGrid n rr rr1 i (j + 1)) (bwdGrid n rr rr1 i j)
          (bwdGrid n rr rr1 (i + 1) (j + 1)) (bwdGrid n rr rr1 (i + 1) j)
          (bwdArcBit n rr rr1 i j) := by
        have hstep := bwdGrid_step n rr rr1 hij hjn
        have hbit : bwdArcBit n rr rr1 i j =
            (fominBwd (bwdGrid n rr rr1 i j) (bwdGrid n rr rr1 (i + 1) (j + 1))
              (bwdGrid n rr rr1 (i + 1) j)).2 := by
          simp [bwdArcBit, hij, hjn]
        rw [hstep, hbit]
        exact fominFwd_fominBwd hb_cov hc_cov
      refine ⟨?_, ?_, ?_⟩
      · intro _; rw [hsub, hsucc]; exact validSquare_ab hvs
      · intro _; rw [hsucc]; exact validSquare_ac hvs
      · intro _; rw [hsub, hsucc]; exact hvs

lemma bwdGrid_validSquare (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) {i j : ℕ} (hij : i < j) (hjn : j < n) :
    ValidSquare
      (bwdGrid n rr rr1 i (j + 1)) (bwdGrid n rr rr1 i j)
      (bwdGrid n rr rr1 (i + 1) (j + 1)) (bwdGrid n rr rr1 (i + 1) j)
      (bwdArcBit n rr rr1 i j) := by
  have := (bwdGrid_valid n hv (j + 1 - i) i (by omega)).2.2 (by omega)
  simpa [show i + (j + 1 - i) = j + 1 by omega, show j + 1 - 1 = j by omega] using this

lemma bwdGrid_zero_left (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) {j : ℕ} (hj : j ≤ n) :
    bwdGrid n rr rr1 0 j = ydEmpty := by
  induction j with
  | zero =>
    rw [bwdGrid_diag n rr rr1 (Nat.zero_le n)]
    exact hv.1
  | succ j ihj =>
    have hcov := (bwdGrid_valid n hv (j + 1) 0 (by omega)).1 (by omega)
    simp only [Nat.zero_add, Nat.add_sub_cancel] at hcov
    have hih := ihj (by omega)
    apply yd_ext; intro k
    have hle : ydRow (bwdGrid n rr rr1 0 (j + 1)) k ≤ ydRow (bwdGrid n rr rr1 0 j) k := by
      rcases hcov with heq | hc
      · rw [heq]
      · exact ydIsCov_le hc k
    rw [hih, ydRow_empty] at hle
    rw [ydRow_empty]
    omega

lemma bwdGrid_ge_right (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) {i : ℕ} (hi : i ≤ n) :
    bwdGrid n rr rr1 i n = ydEmpty := by
  have haux : ∀ d, bwdGrid n rr rr1 (n - d) n = ydEmpty := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      rw [bwdGrid_diag n rr rr1 le_rfl]
      exact hv.2.1
    | succ d ihd =>
      by_cases hdn : d < n
      · have hcov := (bwdGrid_valid n hv (d + 1) (n - (d + 1)) (by omega)).2.1 (by omega)
        simp only [show n - (d + 1) + (d + 1) = n by omega,
                   show n - (d + 1) + 1 = n - d by omega] at hcov
        apply yd_ext; intro k
        have hle : ydRow (bwdGrid n rr rr1 (n - (d + 1)) n) k ≤
            ydRow (bwdGrid n rr rr1 (n - d) n) k := by
          rcases hcov with heq | hc
          · rw [heq]
          · exact ydIsCov_le hc k
        rw [ihd, ydRow_empty] at hle
        rw [ydRow_empty]
        omega
      · have heq : n - (d + 1) = n - d := by omega
        rw [heq]; exact ihd
  have := haux (n - i)
  rwa [show n - (n - i) = i by omega] at this

lemma bwdGrid_col_eq_iff (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) {i j : ℕ} (hij : i ≤ j) (hjn : j < n) :
    bwdGrid n rr rr1 i (j + 1) = bwdGrid n rr rr1 i j ↔
      ∀ r < i, bwdArcBit n rr rr1 r j = false := by
  induction i with
  | zero =>
    simp [bwdGrid_zero_left n hv (by omega : j + 1 ≤ n), bwdGrid_zero_left n hv (by omega : j ≤ n)]
  | succ i ihi =>
    have hvs := bwdGrid_validSquare n hv (by omega : i < j) hjn
    rw [validSquare_col_eq_iff hvs, ihi (by omega)]
    constructor
    · rintro ⟨hmf, hall⟩ r hr
      by_cases hri : r = i
      · subst hri; exact hmf
      · exact hall r (by omega)
    · intro hall
      exact ⟨hall i (Nat.lt_succ_self i), fun r hr => hall r (Nat.lt_trans hr (Nat.lt_succ_self i))⟩

lemma bwdGrid_row_eq_iff (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    bwdGrid n rr rr1 i j = bwdGrid n rr rr1 (i + 1) j ↔
      ∀ c, j ≤ c → bwdArcBit n rr rr1 i c = false := by
  have haux : ∀ d, i < n - d →
      (bwdGrid n rr rr1 i (n - d) = bwdGrid n rr rr1 (i + 1) (n - d) ↔
        ∀ c, n - d ≤ c → bwdArcBit n rr rr1 i c = false) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [bwdGrid_ge_right n hv (by omega), bwdGrid_ge_right n hv (by omega)]
      simp only [true_iff]
      intro c hc; simp [bwdArcBit, (show ¬ c < n by omega)]
    | succ d ihd =>
      intro hlt
      set k := n - (d + 1)
      have hk_succ : k + 1 = n - d := by omega
      have hvs := bwdGrid_validSquare n hv hlt (by omega : k < n)
      rw [validSquare_row_eq_iff hvs, hk_succ, ihd (by omega)]
      constructor
      · rintro ⟨hmf, hall⟩ c hc
        by_cases hck : c = k
        · subst hck; exact hmf
        · exact hall c (by omega)
      · intro hall
        exact ⟨hall k le_rfl, fun c hc => hall c (by omega)⟩
  have := haux (n - j) (by omega)
  rwa [show n - (n - j) = j by omega] at this

lemma vacToArcs_valid (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) :
    ValidArcs n (vacToArcs n rr rr1) ∧
    arcMinSet n (vacToArcs n rr rr1) = S ∧
    arcMaxSet n (vacToArcs n rr rr1) = T := by
  have hmem : ∀ p : Fin n × Fin n, p ∈ vacToArcs n rr rr1 ↔ bwdArcBit n rr rr1 p.1.val p.2.val = true := by
    intro p; simp [vacToArcs]
  have hA : ValidArcs n (vacToArcs n rr rr1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [hmem] at hp
      unfold bwdArcBit at hp
      split_ifs at hp with h
      exact h.1
    · intro i j₁ j₂ h₁ h₂
      rw [hmem] at h₁ h₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : i.val < j₁.val := by
          unfold bwdArcBit at h₁; split_ifs at h₁ with h <;> simp_all
        have hvs := bwdGrid_validSquare n hv hlt1 j₁.isLt
        rcases hvs with ⟨_, _, hac, _⟩ | ⟨hfalse, _⟩
        · have := (bwdGrid_row_eq_iff n hv (by omega) (by omega)).mp hac j₂.val (by omega)
          simp [this] at h₂
        · simp [h₁] at hfalse
      · have hlt2 : i.val < j₂.val := by
          unfold bwdArcBit at h₂; split_ifs at h₂ with h <;> simp_all
        have hvs := bwdGrid_validSquare n hv hlt2 j₂.isLt
        rcases hvs with ⟨_, _, hac, _⟩ | ⟨hfalse, _⟩
        · have := (bwdGrid_row_eq_iff n hv (by omega) (by omega)).mp hac j₁.val (by omega)
          simp [this] at h₁
        · simp [h₂] at hfalse
    · intro i₁ i₂ j h₁ h₂
      rw [hmem] at h₁ h₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt2 : i₂.val < j.val := by
          unfold bwdArcBit at h₂; split_ifs at h₂ with h <;> simp_all
        have hvs := bwdGrid_validSquare n hv hlt2 j.isLt
        rcases hvs with ⟨_, hab, _, _⟩ | ⟨hfalse, _⟩
        · have := (bwdGrid_col_eq_iff n hv (by omega) j.isLt).mp hab i₁.val hlt
          simp [this] at h₁
        · simp [h₂] at hfalse
      · have hlt1 : i₁.val < j.val := by
          unfold bwdArcBit at h₁; split_ifs at h₁ with h <;> simp_all
        have hvs := bwdGrid_validSquare n hv hlt1 j.isLt
        rcases hvs with ⟨_, hab, _, _⟩ | ⟨hfalse, _⟩
        · have := (bwdGrid_col_eq_iff n hv (by omega) j.isLt).mp hab i₂.val hgt
          simp [this] at h₂
        · simp [h₁] at hfalse
  refine ⟨hA, ?_, ?_⟩
  · ext j
    simp only [arcMinSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← (hv.2.2 j).1, eq_comm, ← bwdGrid_diag n rr rr1 (by omega), ← bwdGrid_diag1 n rr rr1 j.isLt]
    rw [bwdGrid_col_eq_iff n hv le_rfl j.isLt]
    constructor
    · intro h r hr
      have := h ⟨r, lt_trans hr j.isLt⟩
      rw [hmem] at this
      cases hb : bwdArcBit n rr rr1 r j.val <;> simp_all
    · intro h i hi
      rw [hmem] at hi
      have hij : i.val < j.val := by
        unfold bwdArcBit at hi; split_ifs at hi with h' <;> simp_all
      have := h i.val hij
      simp [this] at hi
  · ext i
    simp only [arcMaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← (hv.2.2 i).2.1, eq_comm, ← bwdGrid_diag1 n rr rr1 i.isLt,
        ← bwdGrid_diag n rr rr1 (by omega : i.val + 1 ≤ n)]
    rw [bwdGrid_row_eq_iff n hv (Nat.lt_succ_self i.val) (by omega : i.val + 1 ≤ n)]
    constructor
    · intro h c hc
      by_cases hcn : c < n
      · have := h ⟨c, hcn⟩
        rw [hmem] at this
        cases hb : bwdArcBit n rr rr1 i.val c <;> simp_all
      · simp [bwdArcBit, hcn]
    · intro h j hj
      rw [hmem] at hj
      have hij : i.val < j.val := by
        unfold bwdArcBit at hj; split_ifs at hj with h' <;> simp_all
      have := h j.val (by omega)
      simp [this] at hj

lemma fwdGrid_vacToArcs_eq (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) :
    ∀ i j, i ≤ j → j ≤ n →
      fwdGrid n (vacToArcs n rr rr1) i j = bwdGrid n rr rr1 i j := by
  intro i
  induction i with
  | zero =>
    intro j _ hjn
    rw [fwdGrid_zero_left, bwdGrid_zero_left n hv hjn]
  | succ i ihi =>
    have haux : ∀ d, i + 1 ≤ n - d →
        fwdGrid n (vacToArcs n rr rr1) (i + 1) (n - d) = bwdGrid n rr rr1 (i + 1) (n - d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        rw [fwdGrid_ge_right n _ _ _ le_rfl, bwdGrid_ge_right n hv (by omega)]
      | succ d ihd =>
        intro hle
        set j := n - (d + 1)
        have hij : i < j := by omega
        have hjn : j < n := by omega
        have hsucc : j + 1 = n - d := by omega
        rw [fwdGrid_step n _ i j hjn, ihi (j + 1) (by omega) (by omega), ihi j (by omega) (by omega)]
        have hc : fwdGrid n (vacToArcs n rr rr1) (i + 1) (j + 1) = bwdGrid n rr rr1 (i + 1) (j + 1) := by
          rw [hsucc]; exact ihd (by omega)
        rw [hc]
        have hbit : arcBit n (vacToArcs n rr rr1) i j = bwdArcBit n rr rr1 i j := by
          simp [arcBit, vacToArcs, (by omega : i < n), hjn]
        rw [hbit]
        exact (validSquare_det (bwdGrid_validSquare n hv hij hjn)).symm
    intro j hij hjn
    have := haux (n - j) (by omega)
    rwa [show n - (n - j) = j by omega] at this

lemma arcsToVac_vacToArcs (n : ℕ) {S T : Finset (Fin n)} {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) :
    arcsToVac n (vacToArcs n rr rr1) = (rr, rr1) := by
  refine Prod.ext ?_ ?_
  · funext r
    dsimp [arcsToVac]
    rw [fwdGrid_vacToArcs_eq n hv r.val r.val le_rfl (by omega), bwdGrid_diag n rr rr1 (by omega)]
  · funext r
    dsimp [arcsToVac]
    rw [fwdGrid_vacToArcs_eq n hv r.val (r.val + 1) (by omega) (by omega), bwdGrid_diag1 n rr rr1 r.isLt]

lemma bwdGrid_arcsToVac_eq (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A) :
    ∀ d i, i + d ≤ n →
      bwdGrid n (arcsToVac n A).1 (arcsToVac n A).2 i (i + d) = fwdGrid n A i (i + d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hi
    match d with
    | 0 =>
      simp only [Nat.add_zero]
      exact bwdGrid_diag n _ _ hi
    | 1 =>
      exact bwdGrid_diag1 n _ _ (by omega)
    | d' + 2 =>
      set j := i + d' + 1
      have hij : i < j := by omega
      have hjn : j < n := by omega
      have hsucc : i + (d' + 2) = j + 1 := by omega
      rw [hsucc, bwdGrid_step n _ _ hij hjn]
      have hb : bwdGrid n (arcsToVac n A).1 (arcsToVac n A).2 i j = fwdGrid n A i j := by
        simpa [show i + (d' + 1) = j by omega] using ih (d' + 1) (by omega) i (by omega)
      have hc : bwdGrid n (arcsToVac n A).1 (arcsToVac n A).2 (i + 1) (j + 1) = fwdGrid n A (i + 1) (j + 1) := by
        simpa [show i + 1 + (d' + 1) = j + 1 by omega] using ih (d' + 1) (by omega) (i + 1) (by omega)
      have hd : bwdGrid n (arcsToVac n A).1 (arcsToVac n A).2 (i + 1) j = fwdGrid n A (i + 1) j := by
        simpa [show i + 1 + d' = j by omega] using ih d' (by omega) (i + 1) (by omega)
      rw [hb, hc, hd]
      have hbf := congrArg Prod.fst (fominBwd_fominFwd (fwdGrid_validSquare n A hA (i := i) hjn))
      rw [hbf]

lemma vacToArcs_arcsToVac (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A) :
    vacToArcs n (arcsToVac n A).1 (arcsToVac n A).2 = A := by
  ext ⟨i, j⟩
  simp only [vacToArcs, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hij : i < j
  · unfold bwdArcBit
    have hcond : i.val < j.val ∧ j.val < n := ⟨hij, j.isLt⟩
    simp only [hcond, ite_true]
    have hb := bwdGrid_arcsToVac_eq n A hA (j.val - i.val) i.val (by omega)
    have hc := bwdGrid_arcsToVac_eq n A hA (j.val + 1 - (i.val + 1)) (i.val + 1) (by omega)
    have hd := bwdGrid_arcsToVac_eq n A hA (j.val - (i.val + 1)) (i.val + 1) (by omega)
    simp only [show i.val + (j.val - i.val) = j.val by omega] at hb
    simp only [show i.val + 1 + (j.val + 1 - (i.val + 1)) = j.val + 1 by omega] at hc
    simp only [show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega] at hd
    rw [hb, hc, hd]
    have hbf := congrArg Prod.snd (fominBwd_fominFwd (fwdGrid_validSquare n A hA (i := i.val) j.isLt))
    rw [hbf]
    simp [arcBit, i.isLt, j.isLt]
  · simp only [bwdArcBit, show ¬ (i.val < j.val ∧ j.val < n) from fun h => hij h.1, ite_false]
    simp only [Bool.false_eq_true, false_iff]
    intro hmem
    exact hij (hA.1 _ hmem)

noncomputable def vacTranspose {n : ℕ} (v : (Fin (n + 1) → YD) × (Fin n → YD)) :
    (Fin (n + 1) → YD) × (Fin n → YD) :=
  (fun r => ydTrans (v.1 r), fun r => ydTrans (v.2 r))

lemma vacTranspose_invol {n : ℕ} (v : (Fin (n + 1) → YD) × (Fin n → YD)) :
    vacTranspose (vacTranspose v) = v := by
  ext r <;> simp [vacTranspose, ydTrans_invol]

lemma vacTranspose_valid {n : ℕ} {S T : Finset (Fin n)}
    {rr : Fin (n + 1) → YD} {rr1 : Fin n → YD}
    (hv : ValidVac n S T rr rr1) :
    ValidVac n S T (vacTranspose (rr, rr1)).1 (vacTranspose (rr, rr1)).2 := by
  rcases hv with ⟨h0, hn, hr⟩
  refine ⟨by change ydTrans (rr ⟨0, Nat.zero_lt_succ n⟩) = ydEmpty; rw [h0, ydTrans_empty],
          by change ydTrans (rr ⟨n, Nat.lt_succ_self n⟩) = ydEmpty; rw [hn, ydTrans_empty], ?_⟩
  intro r
  rcases hr r with ⟨hS, hT, hcov1, hcov2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [vacTranspose, ydTrans_injective.eq_iff, hS]
  · simp [vacTranspose, ydTrans_injective.eq_iff, hT]
  · rcases hcov1 with heq | hc
    · left; simp [vacTranspose, heq]
    · right; exact ydIsCov_trans hc
  · rcases hcov2 with heq | hc
    · left; simp [vacTranspose, heq]
    · right; exact ydIsCov_trans hc

noncomputable def arcsFlip (n : ℕ) (A : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  let v := vacTranspose (arcsToVac n A)
  vacToArcs n v.1 v.2

lemma arcsFlip_invol (n : ℕ) {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A) :
    arcsFlip n (arcsFlip n A) = A := by
  unfold arcsFlip
  have hv1 := arcsToVac_valid n A hA
  have hvt1 := vacTranspose_valid hv1
  rw [arcsToVac_vacToArcs n hvt1, vacTranspose_invol, vacToArcs_arcsToVac n A hA]

lemma arcsFlip_valid (n : ℕ) {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A) :
    ValidArcs n (arcsFlip n A) ∧
    arcMinSet n (arcsFlip n A) = arcMinSet n A ∧
    arcMaxSet n (arcsFlip n A) = arcMaxSet n A :=
  vacToArcs_valid n (vacTranspose_valid (arcsToVac_valid n A hA))

lemma arcsFlip_fwdGrid (n : ℕ) {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A) (r : Fin (n + 1)) :
    fwdGrid n (arcsFlip n A) r.val r.val = ydTrans (fwdGrid n A r.val r.val) := by
  unfold arcsFlip
  have hvt := vacTranspose_valid (arcsToVac_valid n A hA)
  have heq := arcsToVac_vacToArcs n hvt
  have := congrArg (fun p => p.1 r) heq
  simpa [arcsToVac, vacTranspose] using this

-- === MODULE: M03_RSK.lean ===
-- ============================================================
-- M03_RSK.lean: Schensted row insertion, Fomin=RSK, LIS
-- ============================================================

abbrev Tab := List (List ℕ)

def rkLen (T : Tab) (r : ℕ) : ℕ := (T.getD r []).length

def rkGet (T : Tab) (r c : ℕ) : ℕ := (T.getD r []).getD c 0

def rkMem (T : Tab) (x : ℕ) : Prop := x ∈ T.flatten

def rkAllLt (T : Tab) (M : ℕ) : Prop := ∀ x ∈ T.flatten, x < M

def rkIsTab (T : Tab) : Prop :=
  (∀ row ∈ T, row ≠ []) ∧
  (T.map List.length).Pairwise (· ≥ ·) ∧
  (∀ row ∈ T, row.Pairwise (· < ·)) ∧
  (∀ r c, r + 1 < T.length → c < rkLen T (r + 1) → rkGet T r c < rkGet T (r + 1) c) ∧
  T.flatten.Nodup

lemma rkLen_eq_zero_iff {T : Tab} (hT : rkIsTab T) (r : ℕ) :
    rkLen T r = 0 ↔ T.length ≤ r := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hne : T[r] ≠ [] := hT.1 _ (List.getElem_mem hlt)
    have : (T.getD r []).length = T[r].length := by simp [hlt]
    rw [rkLen, this] at h
    exact hne (List.eq_nil_of_length_eq_zero h)
  · intro h; simp [rkLen, h]

lemma rkLen_anti {T : Tab} (hT : rkIsTab T) : Antitone (rkLen T) := by
  intro i j hij
  by_cases hj : j < T.length
  · have hi : i < T.length := lt_of_le_of_lt hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpw := List.pairwise_iff_getElem.mp hT.2.1
      have := hpw i j (by simp [hi]) (by simp [hj]) hlt
      simpa [rkLen, hi, hj] using this
  · rw [show rkLen T j = 0 by simp [rkLen, (Nat.le_of_not_lt hj)]]
    exact Nat.zero_le _

lemma rkGet_lt_of_lt_len {T : Tab} (hT : rkIsTab T) {r c₁ c₂ : ℕ}
    (hc : c₁ < c₂) (hc2 : c₂ < rkLen T r) : rkGet T r c₁ < rkGet T r c₂ := by
  have hr : r < T.length := by
    by_contra hge
    have : rkLen T r = 0 := by simp [rkLen, Nat.le_of_not_lt hge]
    omega
  have hrow : T.getD r [] = T[r] := List.getD_eq_getElem _ _ hr
  have hpw := List.pairwise_iff_getElem.mp (hT.2.2.1 _ (List.getElem_mem hr))
  have hc1 : c₁ < T[r].length := by rw [rkLen, hrow] at hc2; exact lt_trans hc hc2
  have hc2' : c₂ < T[r].length := by rw [rkLen, hrow] at hc2; exact hc2
  unfold rkGet
  rw [hrow, List.getD_eq_getElem _ _ hc1, List.getD_eq_getElem _ _ hc2']
  exact hpw c₁ c₂ hc1 hc2' hc

lemma rkGet_col_lt {T : Tab} (hT : rkIsTab T) {r₁ r₂ c : ℕ}
    (hr : r₁ < r₂) (hc : c < rkLen T r₂) : rkGet T r₁ c < rkGet T r₂ c := by
  have hr2_lt : r₂ < T.length := by
    by_contra hge
    have : rkLen T r₂ = 0 := by simp [rkLen, Nat.le_of_not_lt hge]
    omega
  have hdiff : ∀ d, r₁ + d + 1 < T.length → c < rkLen T (r₁ + d + 1) →
      rkGet T r₁ c < rkGet T (r₁ + d + 1) c := by
    intro d
    induction d with
    | zero => intro hlt hcl; exact hT.2.2.2.1 r₁ c hlt hcl
    | succ d ih =>
      intro hlt hcl
      have hcl' : c < rkLen T (r₁ + d + 1) :=
        lt_of_lt_of_le hcl (rkLen_anti hT (by omega))
      exact lt_trans (ih (by omega) hcl') (hT.2.2.2.1 (r₁ + d + 1) c hlt hcl)
  have := hdiff (r₂ - r₁ - 1) (by omega) (by simpa [show r₁ + (r₂ - r₁ - 1) + 1 = r₂ by omega] using hc)
  simpa [show r₁ + (r₂ - r₁ - 1) + 1 = r₂ by omega] using this

lemma rkTab_ext {T₁ T₂ : Tab} (hlen : ∀ r, rkLen T₁ r = rkLen T₂ r)
    (hget : ∀ r c, c < rkLen T₁ r → rkGet T₁ r c = rkGet T₂ r c)
    (hT1 : rkIsTab T₁) (hT2 : rkIsTab T₂) : T₁ = T₂ := by
  have htlen : T₁.length = T₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : rkLen T₂ T₁.length = 0 := by rw [← hlen]; exact (rkLen_eq_zero_iff hT1 _).mpr le_rfl
      have := (rkLen_eq_zero_iff hT2 _).mp this
      omega
    · have : rkLen T₁ T₂.length = 0 := by rw [hlen]; exact (rkLen_eq_zero_iff hT2 _).mpr le_rfl
      have := (rkLen_eq_zero_iff hT1 _).mp this
      omega
  apply List.ext_getElem htlen
  intro r hr1 hr2
  have hrl : T₁[r].length = T₂[r].length := by
    have := hlen r
    simpa [rkLen, hr1, hr2] using this
  apply List.ext_getElem hrl
  intro c hc1 hc2
  have := hget r c (by simpa [rkLen, hr1] using hc1)
  simpa [rkGet, hr1, hr2, hc1, hc2] using this

lemma rkMem_iff_pos {T : Tab} (x : ℕ) :
    rkMem T x ↔ ∃ r c, c < rkLen T r ∧ rkGet T r c = x := by
  constructor
  · intro hx
    rw [rkMem, List.mem_flatten] at hx
    rcases hx with ⟨row, hrow, hxrow⟩
    rcases List.getElem_of_mem hrow with ⟨r, hr, rfl⟩
    rcases List.getElem_of_mem hxrow with ⟨c, hc, rfl⟩
    exact ⟨r, c, by simpa [rkLen, hr] using hc, by simp [rkGet, hr, hc]⟩
  · rintro ⟨r, c, hc, rfl⟩
    have hr : r < T.length := by
      by_contra hge
      have : rkLen T r = 0 := by simp [rkLen, Nat.le_of_not_lt hge]
      omega
    have hc' : c < T[r].length := by simpa [rkLen, hr] using hc
    rw [rkMem, List.mem_flatten]
    refine ⟨T[r], List.getElem_mem hr, ?_⟩
    have : rkGet T r c = T[r][c] := by simp [rkGet, hr, hc']
    rw [this]
    exact List.getElem_mem hc'

lemma rkIsTab_tail {row : List ℕ} {rest : Tab} (hT : rkIsTab (row :: rest)) : rkIsTab rest :=
  ⟨fun rw hrw => hT.1 rw (by simp [hrw]),
   (List.pairwise_cons.mp hT.2.1).2,
   fun rw hrw => hT.2.2.1 rw (by simp [hrw]),
   fun k c hk hc => hT.2.2.2.1 (k + 1) c (by simp; omega) (by simpa [rkLen] using hc),
   (List.nodup_append.mp (by simpa [List.flatten_cons] using hT.2.2.2.2)).2.1⟩

lemma rkShape_spec (T : Tab) (hT : rkIsTab T) :
    (T.map List.length).Pairwise (· ≥ ·) ∧ ∀ x ∈ T.map List.length, 0 < x := by
  refine ⟨hT.2.1, ?_⟩
  intro x hx
  rcases List.mem_map.mp hx with ⟨row, hrow, rfl⟩
  exact List.length_pos_of_ne_nil (hT.1 row hrow)

def rkShape (T : Tab) (hT : rkIsTab T) : YD :=
  ⟨T.map List.length, rkShape_spec T hT⟩

@[simp] lemma ydRow_rkShape (T : Tab) (hT : rkIsTab T) (r : ℕ) :
    ydRow (rkShape T hT) r = rkLen T r := by
  by_cases hr : r < T.length
  · rw [ydRow_eq_getElem _ (by simp [rkShape, hr])]
    simp [rkShape, rkLen, hr]
  · rw [ydRow_eq_zero_of_le _ (by simp [rkShape]; omega)]
    simp [rkLen, (Nat.le_of_not_lt hr)]

-- Append a single maximum element e to row r of T
def rkAddMax (T : Tab) (e : ℕ) (r : ℕ) : Tab :=
  if h : r < T.length then T.set r (T[r]'h ++ [e])
  else T ++ [[e]]

lemma rkLen_addMax (T : Tab) (hT : rkIsTab T) (e r : ℕ) (ha : ydAddable (rkShape T hT) r) (k : ℕ) :
    rkLen (rkAddMax T e r) k = if k = r then rkLen T k + 1 else rkLen T k := by
  unfold rkAddMax
  by_cases hr : r < T.length
  · simp only [hr, dite_true, rkLen]
    by_cases hk : k = r
    · subst hk
      rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getD_eq_getElem _ _ hr]
      simp
    · simp only [hk, ite_false]
      by_cases hkt : k < T.length
      · rw [List.getD_eq_getElem _ _ (by simp [hkt]), List.getD_eq_getElem _ _ hkt]
        simp [List.getElem_set_ne (Ne.symm hk)]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
  · have hreq : r = T.length := by
      cases ha with
      | inl h0 => omega
      | inr hlt =>
        rw [ydRow_rkShape, ydRow_rkShape] at hlt
        by_contra hne
        have := (rkLen_eq_zero_iff hT (r - 1)).mpr (by omega)
        omega
    subst hreq
    simp only [hr, dite_false, rkLen]
    by_cases hk : k = T.length
    · subst hk
      rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_default _ _ le_rfl]
      simp
    · simp only [hk, ite_false]
      by_cases hkt : k < T.length
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hkt]
        simp [List.getElem_append_left hkt]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma rkGet_addMax (T : Tab) (hT : rkIsTab T) (e r : ℕ) (ha : ydAddable (rkShape T hT) r)
    (k c : ℕ) (hc : c < rkLen (rkAddMax T e r) k) :
    rkGet (rkAddMax T e r) k c = if k = r ∧ c = rkLen T r then e else rkGet T k c := by
  have hlen := rkLen_addMax T hT e r ha k
  by_cases hr : r < T.length
  · have hadd : rkAddMax T e r = T.set r (T[r] ++ [e]) := by simp [rkAddMax, hr]
    rw [hadd] at hc ⊢
    by_cases hk : k = r
    · subst hk
      have hkt : k < (T.set k (T[k] ++ [e])).length := by simp [hr]
      have hcl : c < rkLen T k + 1 := by rw [← hadd, hlen, if_pos rfl] at hc; exact hc
      have hrl : T[k].length = rkLen T k := by rw [rkLen, List.getD_eq_getElem _ _ hr]
      by_cases hce : c = rkLen T k
      · subst hce
        simp only [true_and, ite_true]
        unfold rkGet
        rw [List.getD_eq_getElem _ _ hkt, List.getElem_set_self]
        rw [List.getD_eq_getElem _ _ (by simp [hrl])]
        simp [List.getElem_append_right (le_of_eq hrl.symm), hrl]
      · simp only [hce, and_false, ite_false]
        have hcl' : c < T[k].length := by omega
        unfold rkGet
        rw [List.getD_eq_getElem _ _ hkt, List.getElem_set_self, List.getD_eq_getElem _ _ hr,
            List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hcl',
            List.getElem_append_left hcl']
    · simp only [hk, false_and, ite_false]
      have hcl : c < rkLen T k := by rw [← hadd, hlen, if_neg hk] at hc; exact hc
      have hkt : k < T.length := by
        by_contra hge
        have : rkLen T k = 0 := by simp [rkLen, Nat.le_of_not_lt hge]
        omega
      have hcl' : c < T[k].length := by rw [rkLen, List.getD_eq_getElem _ _ hkt] at hcl; exact hcl
      unfold rkGet
      have hkt_s : k < (T.set r (T[r] ++ [e])).length := by simp [hkt]
      rw [List.getD_eq_getElem _ _ hkt_s, List.getD_eq_getElem _ _ hkt]
      exact congrArg (fun l : List ℕ => l.getD c 0) (List.getElem_set_ne (l := T) (Ne.symm hk) hkt_s)
  · have hreq : r = T.length := by
      cases ha with
      | inl h0 => omega
      | inr hlt =>
        rw [ydRow_rkShape, ydRow_rkShape] at hlt
        by_contra hne
        have := (rkLen_eq_zero_iff hT (r - 1)).mpr (by omega)
        omega
    subst hreq
    have hadd : rkAddMax T e T.length = T ++ [[e]] := by simp [rkAddMax, hr]
    rw [hadd] at hc ⊢
    by_cases hk : k = T.length
    · subst hk
      have hrl : rkLen T T.length = 0 := by simp [rkLen]
      have hc0 : c = 0 := by rw [← hadd, hlen, if_pos rfl] at hc; omega
      subst hc0
      simp only [true_and, hrl, ite_true]
      unfold rkGet
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp [List.getElem_append_right le_rfl]
    · simp only [hk, false_and, ite_false]
      have hcl : c < rkLen T k := by rw [← hadd, hlen, if_neg hk] at hc; exact hc
      have hkt : k < T.length := by
        by_contra hge
        have : rkLen T k = 0 := by simp [rkLen, Nat.le_of_not_lt hge]
        omega
      have hcl' : c < T[k].length := by rw [rkLen, List.getD_eq_getElem _ _ hkt] at hcl; exact hcl
      unfold rkGet
      have hkt_app : k < (T ++ [[e]]).length := by simp; omega
      rw [List.getD_eq_getElem _ _ hkt_app, List.getElem_append_left hkt,
          List.getD_eq_getElem _ _ hkt]

lemma rkAddMax_mem_iff (T : Tab) (hT : rkIsTab T) (e r : ℕ) (ha : ydAddable (rkShape T hT) r) (x : ℕ) :
    rkMem (rkAddMax T e r) x ↔ x = e ∨ rkMem T x := by
  rw [rkMem_iff_pos, rkMem_iff_pos]
  constructor
  · rintro ⟨k, c, hc, hx⟩
    rw [rkGet_addMax T hT e r ha k c hc] at hx
    by_cases hkr : k = r ∧ c = rkLen T r
    · rw [if_pos hkr] at hx; exact Or.inl hx.symm
    · rw [if_neg hkr] at hx
      right
      refine ⟨k, c, ?_, hx⟩
      rw [rkLen_addMax T hT e r ha k] at hc
      by_cases hk : k = r
      · rw [if_pos hk] at hc
        have hne : c ≠ rkLen T r := fun h => hkr ⟨hk, h⟩
        rw [hk] at hc ⊢; omega
      · rw [if_neg hk] at hc; exact hc
  · rintro (heq | ⟨k, c, hc, rfl⟩)
    · subst heq
      have hc' : rkLen T r < rkLen (rkAddMax T x r) r := by
        rw [rkLen_addMax T hT x r ha r, if_pos rfl]; omega
      refine ⟨r, rkLen T r, hc', ?_⟩
      rw [rkGet_addMax T hT x r ha r (rkLen T r) hc', if_pos ⟨rfl, rfl⟩]
    · have hc' : c < rkLen (rkAddMax T e r) k := by
        rw [rkLen_addMax T hT e r ha k]; split_ifs <;> omega
      refine ⟨k, c, hc', ?_⟩
      rw [rkGet_addMax T hT e r ha k c hc']
      by_cases hkr : k = r ∧ c = rkLen T r
      · rcases hkr with ⟨rfl, rfl⟩; omega
      · rw [if_neg hkr]

lemma rkAddMax_isTab (T : Tab) (hT : rkIsTab T) (e r : ℕ)
    (ha : ydAddable (rkShape T hT) r) (hlt : rkAllLt T e) :
    rkIsTab (rkAddMax T e r) := by
  have hlen := rkLen_addMax T hT e r ha
  have hget := rkGet_addMax T hT e r ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    unfold rkAddMax at hrow
    split_ifs at hrow with hr
    · rcases List.mem_or_eq_of_mem_set hrow with hm | rfl
      · exact hT.1 row hm
      · simp
    · rcases List.mem_append.mp hrow with hm | hsingle
      · exact hT.1 row hm
      · simp at hsingle; subst hsingle; simp
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < (rkAddMax T e r).length := by simpa using hi
    have hj' : j < (rkAddMax T e r).length := by simpa using hj
    rw [show (List.map List.length (rkAddMax T e r))[i] = rkLen (rkAddMax T e r) i by simp [rkLen, hi'],
        show (List.map List.length (rkAddMax T e r))[j] = rkLen (rkAddMax T e r) j by simp [rkLen, hj']]
    rw [hlen i, hlen j]
    by_cases h1e : i = r <;> by_cases h2e : j = r
    · subst h1e h2e; omega
    · subst h1e; simp only [ite_true, h2e, ite_false]; have := rkLen_anti hT (le_of_lt hij); omega
    · subst h2e
      simp only [h1e, ite_false, ite_true]
      cases ha with
      | inl h0 => omega
      | inr hlt_r =>
        rw [ydRow_rkShape, ydRow_rkShape] at hlt_r
        have := rkLen_anti hT (show i ≤ j - 1 by omega)
        omega
    · simp only [h1e, h2e, ite_false]; exact rkLen_anti hT (le_of_lt hij)
  · intro row hrow
    unfold rkAddMax at hrow
    split_ifs at hrow with hr
    · rcases List.mem_or_eq_of_mem_set hrow with hm | rfl
      · exact hT.2.2.1 row hm
      · rw [List.pairwise_append]
        refine ⟨hT.2.2.1 _ (List.getElem_mem hr), List.pairwise_singleton _ _, ?_⟩
        intro a ha' b hb'
        simp at hb'; subst hb'
        exact hlt a (List.mem_flatten.mpr ⟨_, List.getElem_mem hr, ha'⟩)
    · rcases List.mem_append.mp hrow with hm | hsingle
      · exact hT.2.2.1 row hm
      · simp at hsingle; subst hsingle; exact List.pairwise_singleton _ _
  · intro k c hk hc
    have hc_prev : c < rkLen (rkAddMax T e r) k := by
      have hlen_k : rkLen (rkAddMax T e r) (k + 1) ≤ rkLen (rkAddMax T e r) k := by
        rw [hlen k, hlen (k + 1)]
        by_cases h1 : k = r <;> by_cases h2 : k + 1 = r
        · omega
        · rw [if_pos h1, if_neg h2]
          have := rkLen_anti hT (Nat.le_succ k)
          change rkLen T (k + 1) ≤ rkLen T k at this; omega
        · rw [if_neg h1, if_pos h2]
          cases ha with
          | inl h0 => omega
          | inr hlt_r =>
            rw [ydRow_rkShape, ydRow_rkShape] at hlt_r
            have hk_eq : r - 1 = k := by omega
            rw [hk_eq] at hlt_r
            have : rkLen T r = rkLen T (k + 1) := by congr 1; omega
            omega
        · rw [if_neg h1, if_neg h2]
          exact rkLen_anti hT (Nat.le_succ k)
      omega
    rw [hget k c hc_prev, hget (k + 1) c hc]
    by_cases h1 : k = r ∧ c = rkLen T r
    · rw [if_pos h1]
      rcases h1 with ⟨rfl, rfl⟩
      rw [hlen (k + 1), if_neg (by omega : k + 1 ≠ k)] at hc
      have := rkLen_anti hT (Nat.le_succ k)
      change rkLen T (k + 1) ≤ rkLen T k at this
      omega
    · rw [if_neg h1]
      by_cases h2 : k + 1 = r ∧ c = rkLen T r
      · rw [if_pos h2]
        rcases h2 with ⟨hkr, hcr⟩
        subst hkr hcr
        apply hlt
        exact (rkMem_iff_pos _).mpr ⟨k, rkLen T (k + 1), by
          rw [hlen k, if_neg (by omega : k ≠ k + 1)] at hc_prev
          exact hc_prev, rfl⟩
      · rw [if_neg h2]
        have hck : c < rkLen T (k + 1) := by
          rw [hlen (k + 1)] at hc
          by_cases h' : k + 1 = r
          · rw [if_pos h'] at hc
            have hne : c ≠ rkLen T r := fun heq => h2 ⟨h', heq⟩
            rw [h'] at hc ⊢; omega
          · rw [if_neg h'] at hc; exact hc
        exact hT.2.2.2.1 k c (by
          by_contra hge
          have := (rkLen_eq_zero_iff hT (k + 1)).mpr (Nat.le_of_not_lt hge)
          omega) hck
  · unfold rkAddMax
    split_ifs with hr
    · have hnd_e : e ∉ T.flatten := fun hm => lt_irrefl e (hlt e hm)
      have hperm : (T.set r (T[r] ++ [e])).flatten.Perm (e :: T.flatten) := by
        have hsplit : T = T.take r ++ [T[r]] ++ T.drop (r + 1) := by
          conv_lhs => rw [← List.take_append_drop r T]
          rw [List.drop_eq_getElem_cons hr, List.append_assoc]; rfl
        have hset : T.set r (T[r] ++ [e]) = T.take r ++ [T[r] ++ [e]] ++ T.drop (r + 1) := by
          rw [List.set_eq_take_append_cons_drop, ite_eq_left hr]; simp [List.append_assoc]
        rw [hset]
        conv_rhs => rw [hsplit]
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        have p1 : ((T.take r).flatten ++ T[r]) ++ ([e] ++ (T.drop (r + 1)).flatten) |>.Perm
            (([e] ++ (T.drop (r + 1)).flatten) ++ ((T.take r).flatten ++ T[r])) := List.perm_append_comm
        have p2 : ((T.drop (r + 1)).flatten ++ ((T.take r).flatten ++ T[r])).Perm
            (((T.take r).flatten ++ T[r]) ++ (T.drop (r + 1)).flatten) := List.perm_append_comm
        simpa [List.append_assoc] using p1.trans (List.Perm.cons e p2)
      exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnd_e, hT.2.2.2.2⟩)
    · rw [List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      have hnd_e : e ∉ T.flatten := fun hm => lt_irrefl e (hlt e hm)
      have hp : (T.flatten ++ [e]).Perm (e :: T.flatten) := List.perm_append_comm
      exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnd_e, hT.2.2.2.2⟩)

lemma rkShape_addMax (T : Tab) (hT : rkIsTab T) (e r : ℕ)
    (ha : ydAddable (rkShape T hT) r) (hlt : rkAllLt T e) :
    rkShape (rkAddMax T e r) (rkAddMax_isTab T hT e r ha hlt) = ydAddBox (rkShape T hT) r ha := by
  apply yd_ext
  intro k
  rw [ydRow_rkShape, ydRow_ydAddBox, ydRow_rkShape, rkLen_addMax T hT e r ha k]

-- ============================================================
-- Schensted row bump & basic properties
-- ============================================================

def rkBump : List ℕ → ℕ → List ℕ × Option ℕ
  | [], x => ([x], none)
  | a :: l, x =>
    if x < a then (x :: l, some a)
    else
      let (l', b) := rkBump l x
      (a :: l', b)

lemma rkBump_ne_nil (row : List ℕ) (x : ℕ) : (rkBump row x).1 ≠ [] := by
  induction row with
  | nil => simp [rkBump]
  | cons a l ih => unfold rkBump; split_ifs <;> simp

lemma rkBump_length (row : List ℕ) (x : ℕ) :
    (rkBump row x).1.length = if (rkBump row x).2.isNone then row.length + 1 else row.length := by
  induction row with
  | nil => simp [rkBump]
  | cons a l ih =>
    unfold rkBump
    by_cases h : x < a
    · simp [h]
    · simp only [h, ite_false]
      have := ih
      cases hb : rkBump l x with
      | mk l' b =>
        rw [hb] at this
        cases b <;> simp [this]

lemma rkBump_fst_eq_append_of_none {row : List ℕ} {x : ℕ} (h : (rkBump row x).2 = none) :
    (rkBump row x).1 = row ++ [x] := by
  induction row with
  | nil => simp [rkBump]
  | cons a l ih =>
    unfold rkBump at h ⊢
    by_cases hxa : x < a
    · simp [hxa] at h
    · simp only [hxa, ite_false] at h ⊢
      simp [ih h]

lemma rkBump_mem_bumped {row : List ℕ} {x v : ℕ} (h : (rkBump row x).2 = some v) : v ∈ row := by
  induction row with
  | nil => simp [rkBump] at h
  | cons a l ih =>
    unfold rkBump at h
    split_ifs at h with hxa
    · simp at h; subst h; simp
    · simp [ih h]

lemma rkBump_gt_bumped {row : List ℕ} {x v : ℕ} (h : (rkBump row x).2 = some v) : x < v := by
  induction row with
  | nil => simp [rkBump] at h
  | cons a l ih =>
    unfold rkBump at h
    split_ifs at h with hxa
    · simp at h; subst h; exact hxa
    · exact ih h

lemma rkBump_perm (row : List ℕ) (x : ℕ) :
    ((rkBump row x).1 ++ (rkBump row x).2.toList).Perm (x :: row) := by
  induction row with
  | nil => simp [rkBump]
  | cons a l ih =>
    unfold rkBump
    split_ifs with h
    · simp [List.Perm.swap]
    · simp only [List.cons_append]
      exact (List.Perm.cons a ih).trans (List.Perm.swap x a l)

lemma rkBump_of_all_lt {row : List ℕ} {x : ℕ} (h : ∀ a ∈ row, a < x) :
    rkBump row x = (row ++ [x], none) := by
  induction row with
  | nil => simp [rkBump]
  | cons a l ih =>
    simp [rkBump, not_lt_of_gt (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

lemma rkBump_append_max {row : List ℕ} {x e : ℕ} (hrow : ∀ a ∈ row, a < e) (hx : x < e) :
    rkBump (row ++ [e]) x =
      match rkBump row x with
      | (_, none) => (row ++ [x], some e)
      | (row', some b) => (row' ++ [e], some b) := by
  induction row with
  | nil => simp [rkBump, hx]
  | cons a l ih =>
    have hl : ∀ b ∈ l, b < e := fun b hb => hrow b (by simp [hb])
    by_cases hxa : x < a
    · simp [rkBump, hxa]
    · simp only [List.cons_append, rkBump, hxa, ite_false, ih hl]
      cases h : rkBump l x with
      | mk l' b => cases b <;> simp

lemma rkBump_pairwise {row : List ℕ} {x : ℕ} (hpw : row.Pairwise (· < ·)) (hnot : x ∉ row) :
    (rkBump row x).1.Pairwise (· < ·) := by
  induction row with
  | nil => simp [rkBump]
  | cons a l ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hal, hlpw⟩
    have hxa_ne : x ≠ a := fun h => hnot (by simp [h])
    have hnl : x ∉ l := fun h => hnot (by simp [h])
    unfold rkBump
    split_ifs with hxa
    · exact List.pairwise_cons.mpr ⟨fun y hy => lt_trans hxa (hal y hy), hlpw⟩
    · refine List.pairwise_cons.mpr ⟨?_, ih hlpw hnl⟩
      intro y hy
      have hmem : y ∈ x :: l := (rkBump_perm l x).mem_iff.mp (List.mem_append_left _ hy)
      rcases List.mem_cons.mp hmem with rfl | hyl
      · exact lt_of_le_of_ne (le_of_not_gt hxa) hxa_ne.symm
      · exact hal y hyl

lemma rkBump_getD_le {row : List ℕ} {x : ℕ} (hpw : row.Pairwise (· < ·)) (hnot : x ∉ row)
    {c : ℕ} (hc : c < row.length) : (rkBump row x).1.getD c 0 ≤ row.getD c 0 := by
  induction row generalizing c with
  | nil => simp at hc
  | cons a l ih =>
    rcases List.pairwise_cons.mp hpw with ⟨_, hlpw⟩
    have hnl : x ∉ l := fun h => hnot (by simp [h])
    unfold rkBump
    cases c with
    | zero =>
      split_ifs with hxa <;> simp [le_of_lt, hxa]
    | succ c' =>
      split_ifs with hxa
      · simp
      · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hc
        simpa using ih hlpw hnl hc

lemma rkBump_index_spec {row : List ℕ} {x : ℕ} (hpw : row.Pairwise (· < ·)) (hnot : x ∉ row) :
    ∃ p, p < (rkBump row x).1.length ∧
      (rkBump row x).1.getD p 0 = x ∧
      (∀ q < p, q < row.length ∧ row.getD q 0 < x ∧ (rkBump row x).1.getD q 0 = row.getD q 0) ∧
      (∀ q, p < q → q < (rkBump row x).1.length →
        q < row.length ∧ (rkBump row x).1.getD q 0 = row.getD q 0) ∧
      ((rkBump row x).2 = none → p = row.length) ∧
      ((rkBump row x).2 = some (row.getD p 0) ∨ (rkBump row x).2 = none) := by
  induction row with
  | nil =>
    exact ⟨0, by simp [rkBump], by simp [rkBump], fun q hq => by omega,
           fun q hq hlt => by simp [rkBump] at hlt; omega, fun _ => rfl, Or.inr rfl⟩
  | cons a l ih =>
    rcases List.pairwise_cons.mp hpw with ⟨_, hlpw⟩
    have hxa_ne : x ≠ a := fun h => hnot (by simp [h])
    have hnl : x ∉ l := fun h => hnot (by simp [h])
    by_cases hxa : x < a
    · refine ⟨0, by simp [rkBump, hxa], by simp [rkBump, hxa], fun q hq => by omega, ?_, ?_, ?_⟩
      · intro q hq hlt
        cases q with
        | zero => omega
        | succ q' =>
          simp only [rkBump, hxa, ite_true, List.length_cons, Nat.add_lt_add_iff_right] at hlt
          exact ⟨Nat.succ_lt_succ hlt, by simp [rkBump, hxa]⟩
      · simp [rkBump, hxa]
      · left; simp [rkBump, hxa]
    · have hax : a < x := lt_of_le_of_ne (le_of_not_gt hxa) hxa_ne.symm
      rcases ih hlpw hnl with ⟨p, hplt, hgetp, hbefore, hafter, hnone, hsome⟩
      refine ⟨p + 1, by simp [rkBump, hxa, hplt], by simpa [rkBump, hxa] using hgetp, ?_, ?_, ?_, ?_⟩
      · intro q hq
        cases q with
        | zero => simp [rkBump, hxa, hax]
        | succ q' =>
          rcases hbefore q' (by omega) with ⟨h1, h2, h3⟩
          exact ⟨by simp [h1], by simpa using h2, by simpa [rkBump, hxa] using h3⟩
      · intro q hq hlt
        cases q with
        | zero => omega
        | succ q' =>
          have hq' : q' < (rkBump l x).1.length := by simpa [rkBump, hxa] using hlt
          rcases hafter q' (by omega) hq' with ⟨h1, h2⟩
          exact ⟨by simp [h1], by simpa [rkBump, hxa] using h2⟩
      · intro hn
        have hn' : (rkBump l x).2 = none := by simpa [rkBump, hxa] using hn
        simp [hnone hn']
      · simp only [rkBump, hxa, ite_false]
        simpa using hsome

lemma rkBump_col_lt {row₁ row₂ : List ℕ} {x v : ℕ}
    (h1pw : row₁.Pairwise (· < ·)) (h2pw : row₂.Pairwise (· < ·))
    (h1n : x ∉ row₁) (h2n : v ∉ row₂)
    (hlen : row₂.length ≤ row₁.length)
    (hcol : ∀ c < row₂.length, row₁.getD c 0 < row₂.getD c 0)
    (hb1 : (rkBump row₁ x).2 = some v) :
    ∀ c < (rkBump row₂ v).1.length, (rkBump row₁ x).1.getD c 0 < (rkBump row₂ v).1.getD c 0 := by
  rcases rkBump_index_spec h1pw h1n with ⟨p₁, hp1lt, hp1eq, hp1bef, hp1aft, _, hp1s⟩
  have hvp1 : v = row₁.getD p₁ 0 := by
    rcases hp1s with hs | hn
    · rw [hb1] at hs; exact (Option.some.inj hs)
    · rw [hb1] at hn; cases hn
  rcases rkBump_index_spec h2pw h2n with ⟨p₂, hp2lt, hp2eq, hp2bef, hp2aft, _, _⟩
  have hxv : x < v := rkBump_gt_bumped hb1
  have hp2_le_p1 : p₂ ≤ p₁ := by
    by_contra hgt
    push Not at hgt
    have hb := hp2bef p₁ hgt
    have hc := hcol p₁ hb.1
    rw [← hvp1] at hc
    omega
  intro c hc
  by_cases hcp2 : c = p₂
  · subst hcp2
    rw [hp2eq]
    by_cases hce : c = p₁
    · subst hce; rw [hp1eq]; exact hxv
    · have hcl : c < p₁ := lt_of_le_of_ne hp2_le_p1 hce
      rcases hp1bef c hcl with ⟨_, hlt_x, heq⟩
      rw [heq]; exact lt_trans hlt_x hxv
  · rcases lt_or_gt_of_ne hcp2 with hclt | hcgt
    · rw [(hp2bef c hclt).2.2, (hp1bef c (lt_of_lt_of_le hclt hp2_le_p1)).2.2]
      exact hcol c (hp2bef c hclt).1
    · rw [(hp2aft c hcgt hc).2]
      have hcr2 : c < row₂.length := (hp2aft c hcgt hc).1
      by_cases hcp1 : c = p₁
      · subst hcp1; rw [hp1eq]; exact lt_trans hxv (hvp1 ▸ hcol c hcr2)
      · rcases lt_or_gt_of_ne hcp1 with hlt1 | hgt1
        · rw [(hp1bef c hlt1).2.2]; exact hcol c hcr2
        · have hcr1 : c < (rkBump row₁ x).1.length := by
            have := rkBump_length row₁ x; rw [hb1] at this
            simpa using this.symm ▸ lt_of_lt_of_le hcr2 hlen
          rw [(hp1aft c hgt1 hcr1).2]; exact hcol c hcr2

-- Schensted row insertion
def rkRowIns : Tab → ℕ → Tab
  | [], x => [[x]]
  | row :: rest, x =>
    match rkBump row x with
    | (row', none) => row' :: rest
    | (row', some b) => row' :: rkRowIns rest b

lemma rkRowIns_ne_nil (T : Tab) (x : ℕ) : rkRowIns T x ≠ [] := by
  cases T with
  | nil => simp [rkRowIns]
  | cons row rest => unfold rkRowIns; cases rkBump row x with | mk _ b => cases b <;> simp

lemma rkRowIns_perm (T : Tab) (x : ℕ) : (rkRowIns T x).flatten.Perm (x :: T.flatten) := by
  induction T generalizing x with
  | nil => simp [rkRowIns]
  | cons row rest ih =>
    unfold rkRowIns
    cases hb : rkBump row x with
    | mk row' b =>
      have hp := rkBump_perm row x
      rw [hb] at hp
      cases b with
      | none =>
        simp only [Option.toList_none, List.append_nil] at hp
        simp only [List.flatten_cons]
        exact (List.Perm.append_right _ hp).trans (by simp [List.append_assoc])
      | some v =>
        simp only [Option.toList_some] at hp
        simp only [List.flatten_cons]
        have h1 : (row' ++ (rkRowIns rest v).flatten).Perm (row' ++ (v :: rest.flatten)) :=
          List.Perm.append_left _ (ih v)
        have h2 : ((row' ++ [v]) ++ rest.flatten).Perm ((x :: row) ++ rest.flatten) :=
          List.Perm.append_right _ hp
        exact h1.trans (by simpa [List.append_assoc] using h2)

lemma rkRowIns_append_max_self {T : Tab} {e : ℕ} (hlt : rkAllLt T e) :
    rkRowIns T e = rkAddMax T e 0 := by
  cases T with
  | nil => simp [rkRowIns, rkAddMax]
  | cons row rest =>
    have hbump := rkBump_of_all_lt (fun a ha => hlt a (List.mem_flatten.mpr ⟨row, List.mem_cons_self, ha⟩))
    simp [rkRowIns, hbump, rkAddMax]

lemma rkRowIns_addMax {T : Tab} {e r x : ℕ} (hT : rkIsTab T)
    (ha : ydAddable (rkShape T hT) r) (hlt : rkAllLt T e) (hx : x < e) :
    rkRowIns (rkAddMax T e r) x =
      if rkLen (rkRowIns T x) r = rkLen T r + 1 then
        rkAddMax (rkRowIns T x) e (r + 1)
      else
        rkAddMax (rkRowIns T x) e r := by
  induction T generalizing r x with
  | nil =>
    have hr0 : r = 0 := by
      cases ha with
      | inl h => exact h
      | inr h => simp [ydRow_rkShape, rkLen] at h
    subst hr0
    simp [rkAddMax, rkRowIns, rkBump, hx, rkLen]
  | cons row rest ih =>
    have hrow_lt : ∀ a ∈ row, a < e := fun a ha' => hlt a (by simp [ha'])
    have hrest_tab : rkIsTab rest := rkIsTab_tail hT
    have hrest_lt : rkAllLt rest e := fun a ha' => hlt a (by simp [ha'])
    cases r with
    | zero =>
      have hset0 : rkAddMax (row :: rest) e 0 = (row ++ [e]) :: rest := by simp [rkAddMax]
      rw [hset0]
      change (match rkBump (row ++ [e]) x with
              | (row', none) => row' :: rest
              | (row', some b) => row' :: rkRowIns rest b) = _
      rw [rkBump_append_max hrow_lt hx]
      have hrow_ins_eq : rkRowIns (row :: rest) x =
          match rkBump row x with
          | (row', none) => row' :: rest
          | (row', some b) => row' :: rkRowIns rest b := rfl
      rw [hrow_ins_eq]
      cases hb : rkBump row x with
      | mk row' b =>
        cases b with
        | none =>
          have hrow'_eq : row' = row ++ [x] := by
            have := rkBump_fst_eq_append_of_none (by rw [hb])
            simpa [hb] using this
          simp only [rkLen, List.getD_cons_zero] at *
          have hlen_inc : row'.length = row.length + 1 := by
            have := rkBump_length row x; rw [hb] at this; simpa using this
          rw [if_pos hlen_inc, rkRowIns_append_max_self hrest_lt]
          cases rest <;> simp [rkAddMax, hrow'_eq]
        | some v =>
          have hlen_eq : rkLen (row' :: rkRowIns rest v) 0 = rkLen (row :: rest) 0 := by
            have := rkBump_length row x; rw [hb] at this
            simpa [rkLen] using this
          simp only [show ¬ rkLen (row' :: rkRowIns rest v) 0 = rkLen (row :: rest) 0 + 1 by omega,
                     ite_false, rkAddMax, List.length_cons, Nat.zero_lt_succ, dite_true,
                     List.getElem_cons_zero, List.set_cons_zero]
    | succ r' =>
      have ha' : ydAddable (rkShape rest hrest_tab) r' := by
        cases ha with
        | inl h => omega
        | inr h =>
          by_cases hr' : r' = 0
          · exact Or.inl hr'
          · right
            rw [ydRow_rkShape, ydRow_rkShape] at h ⊢
            have hr1 : r' + 1 - 1 = r' := by omega
            rw [hr1] at h
            have hle : rkLen (row :: rest) (r' + 1) < rkLen (row :: rest) r' := h
            have h_eq1 : rkLen (row :: rest) (r' + 1) = rkLen rest r' := rfl
            have h_eq2 : rkLen (row :: rest) r' = rkLen rest (r' - 1) := by
              cases r' with
              | zero => exact absurd rfl hr'
              | succ r'' => rfl
            omega
      have hset : rkAddMax (row :: rest) e (r' + 1) = row :: rkAddMax rest e r' := by
        unfold rkAddMax; by_cases hrt : r' < rest.length <;> simp [hrt]
      rw [hset]
      change (match rkBump row x with
              | (row', none) => row' :: rkAddMax rest e r'
              | (row', some b) => row' :: rkRowIns (rkAddMax rest e r') b) = _
      have hrow_ins_eq : rkRowIns (row :: rest) x =
          match rkBump row x with
          | (row', none) => row' :: rest
          | (row', some b) => row' :: rkRowIns rest b := rfl
      rw [hrow_ins_eq]
      cases hb : rkBump row x with
      | mk row' b =>
        cases b with
        | none =>
          have hne : ¬ rkLen (row' :: rest) (r' + 1) = rkLen (row :: rest) (r' + 1) + 1 := by
            simp [rkLen]
          rw [if_neg hne]
          unfold rkAddMax; by_cases hrt : r' < rest.length <;> simp [hrt]
        | some v =>
          dsimp only
          have hv_lt : v < e := hrow_lt v (rkBump_mem_bumped (by rw [hb]))
          have hih := ih hrest_tab ha' hrest_lt hv_lt
          rw [hih]
          have hlen_cmp : rkLen (row' :: rkRowIns rest v) (r' + 1) = rkLen (row :: rest) (r' + 1) + 1 ↔
              rkLen (rkRowIns rest v) r' = rkLen rest r' + 1 := by simp [rkLen]
          by_cases hc : rkLen (rkRowIns rest v) r' = rkLen rest r' + 1
          · have hc' : rkLen (row' :: rkRowIns rest v) (r' + 1) = rkLen (row :: rest) (r' + 1) + 1 :=
              hlen_cmp.mpr hc
            rw [if_pos hc, if_pos hc']
            unfold rkAddMax; by_cases hrt : r' + 1 < (rkRowIns rest v).length <;> simp [hrt]
          · have hc' : ¬ rkLen (row' :: rkRowIns rest v) (r' + 1) = rkLen (row :: rest) (r' + 1) + 1 :=
              fun h => hc (hlen_cmp.mp h)
            rw [if_neg hc, if_neg hc']
            unfold rkAddMax; by_cases hrt : r' < (rkRowIns rest v).length <;> simp [hrt]

-- === MODULE: M04_RSKProps.lean ===
-- ============================================================
-- M04_RSKProps.lean: RSK validity, Fomin=RSK, patience LIS, transpose
-- ============================================================

lemma rkBump_isNone_iff {row : List ℕ} {x : ℕ} :
    (rkBump row x).2 = none ↔ ∀ a ∈ row, a ≤ x := by
  induction row with
  | nil => simp [rkBump]
  | cons a l ih =>
    unfold rkBump
    by_cases h : x < a
    · simp [h, not_le_of_gt h]
    · simp only [h, ite_false, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun hl => ⟨le_of_not_gt h, hl⟩, fun h' => h'.2⟩

lemma rkBump_col_lt_none {row₁ row₂ : List ℕ} {x : ℕ}
    (h1pw : row₁.Pairwise (· < ·)) (h1n : x ∉ row₁)
    (hlen : row₂.length ≤ row₁.length)
    (hcol : ∀ c < row₂.length, row₁.getD c 0 < row₂.getD c 0)
    (hb1 : (rkBump row₁ x).2 = none) :
    ∀ c < row₂.length, (rkBump row₁ x).1.getD c 0 < row₂.getD c 0 := by
  intro c hc
  calc (rkBump row₁ x).1.getD c 0
      ≤ row₁.getD c 0 := rkBump_getD_le h1pw h1n (lt_of_lt_of_le hc hlen)
    _ < row₂.getD c 0 := hcol c hc

lemma rkRowIns_head_length_le {T : Tab} {x : ℕ} (hT : rkIsTab T) :
    ((rkRowIns T x).getD 0 []).length ≤ (T.getD 0 []).length + 1 := by
  cases T with
  | nil => simp [rkRowIns]
  | cons row rest =>
    unfold rkRowIns
    cases hb : rkBump row x with
    | mk row' b =>
      have hl := rkBump_length row x
      rw [hb] at hl
      cases b <;> simp [hl]

lemma rkRowIns_isTab {T : Tab} {x : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T x) :
    rkIsTab (rkRowIns T x) := by
  induction T generalizing x with
  | nil =>
    refine ⟨by simp [rkRowIns], by simp [rkRowIns], by simp [rkRowIns],
            fun r c hr => by simp [rkRowIns] at hr, by simp [rkRowIns]⟩
  | cons row rest ih =>
    have hrest := rkIsTab_tail hT
    have hrow_pw : row.Pairwise (· < ·) := hT.2.2.1 row (by simp)
    have hnd := List.nodup_append.mp (by simpa [List.flatten_cons] using hT.2.2.2.2)
    have hx_row : x ∉ row := fun h => hnot (by
      rw [rkMem, List.flatten_cons]; exact List.mem_append_left _ h)
    have hx_rest : ¬ rkMem rest x := fun h => hnot (by
      rw [rkMem, List.flatten_cons]; exact List.mem_append_right _ h)
    unfold rkRowIns
    cases hb : rkBump row x with
    | mk row' b =>
      have hrow'_ne : row' ≠ [] := by simpa [hb] using rkBump_ne_nil row x
      have hrow'_pw : row'.Pairwise (· < ·) := by simpa [hb] using rkBump_pairwise hrow_pw hx_row
      have hlen_b := rkBump_length row x
      rw [hb] at hlen_b
      cases b with
      | none =>
        simp only [Option.isNone_none, ite_true] at hlen_b
        have hperm := rkBump_perm row x; rw [hb] at hperm
        simp only [Option.toList_none, List.append_nil] at hperm
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro rw hrw
          rcases List.mem_cons.mp hrw with rfl | hm
          · exact hrow'_ne
          · exact hT.1 rw (by simp [hm])
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, (List.pairwise_cons.mp hT.2.1).2⟩
          intro y hy
          have h1 := (List.pairwise_cons.mp hT.2.1).1 y hy
          omega
        · intro rw hrw
          rcases List.mem_cons.mp hrw with rfl | hm
          · exact hrow'_pw
          · exact hT.2.2.1 rw (by simp [hm])
        · intro r c hr hc
          cases r with
          | zero =>
            have hrest_pos : 0 < rest.length := by simp at hr; omega
            have hcl : c < rest[0].length := by simpa [rkLen, hrest_pos] using hc
            have hr2_le : rest[0].length ≤ row.length := by
              have hmem : rest[0].length ∈ rest.map List.length :=
                List.mem_map_of_mem (List.getElem_mem hrest_pos)
              exact (List.pairwise_cons.mp hT.2.1).1 rest[0].length hmem
            have hcol : ∀ k < rest[0].length, row.getD k 0 < rest[0].getD k 0 := fun k hk => by
              have := hT.2.2.2.1 0 k (by simp; omega) (by simpa [rkLen, hrest_pos] using hk)
              simpa [rkGet, hrest_pos] using this
            have hres := rkBump_col_lt_none hrow_pw hx_row hr2_le hcol (by simp [hb]) c hcl
            simpa [rkGet, hb, hrest_pos] using hres
          | succ r' =>
            exact hT.2.2.2.1 (r' + 1) c (by simpa using hr) (by simpa [rkLen] using hc)
        · have hp : (row' :: rest).flatten.Perm (x :: (row :: rest).flatten) := by
            simp only [List.flatten_cons]
            exact List.Perm.append_right rest.flatten hperm
          exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot, hT.2.2.2.2⟩)
      | some v =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hlen_b
        have hv_row : v ∈ row := rkBump_mem_bumped (by rw [hb])
        have hv_rest : ¬ rkMem rest v := fun h => hnd.2.2 v hv_row v h rfl
        have hih := ih hrest hv_rest
        have hlen_head := rkRowIns_head_length_le (x := v) hrest
        have hperm := rkRowIns_perm (row :: rest) x
        have hperm_eq : (row' :: rkRowIns rest v).flatten.Perm (x :: (row :: rest).flatten) := by
          have : rkRowIns (row :: rest) x = row' :: rkRowIns rest v := by simp [rkRowIns, hb]
          rwa [this] at hperm
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro rw hrw
          rcases List.mem_cons.mp hrw with rfl | hm
          · exact hrow'_ne
          · exact hih.1 rw hm
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, hih.2.1⟩
          intro y hy
          have hfirst : ∀ z ∈ (rkRowIns rest v).map List.length,
              z ≤ ((rkRowIns rest v).getD 0 []).length := by
            intro z hz
            rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
            have hk' : k < (rkRowIns rest v).length := by simpa using hk
            simpa [rkLen, hk'] using rkLen_anti hih (Nat.zero_le k)
          have hle_y := hfirst y hy
          cases rest with
          | nil =>
            -- row' has length row.length ≥ 1, and rkRowIns [] v = [[v]] has length 1!
            have hrow_pos : 1 ≤ row.length := List.length_pos_of_ne_nil (hT.1 row (by simp))
            simp [rkRowIns] at hy
            omega
          | cons r2 rest2 =>
            have hr2_le : r2.length ≤ row.length :=
              (List.pairwise_cons.mp hT.2.1).1 r2.length (by simp)
            have hne_inc : ((rkRowIns (r2 :: rest2) v).getD 0 []).length ≤ row.length := by
              have hrb := rkBump_length r2 v
              unfold rkRowIns
              cases hb2 : rkBump r2 v with
              | mk r2' b2 =>
                rw [hb2] at hrb
                cases b2 with
                | none =>
                  simp only [Option.isNone_none, ite_true] at hrb
                  -- Since v was bumped by x in row, row has length > r2.length?
                  -- Wait: if r2.length = row.length, then bump(r2, v) CANNOT return none
                  -- because v = row[p₁] < r2[p₁] (since p₁ < row.length = r2.length)!
                  by_contra hgt
                  push Not at hgt
                  simp only [List.getD_cons_zero] at hgt
                  have hreq : r2.length = row.length := by omega
                  rcases rkBump_index_spec hrow_pw hx_row with ⟨p₁, hp1lt, _, _, _, _, hp1s⟩
                  rw [hb] at hp1lt; simp only [hlen_b] at hp1lt
                  have hp1_lt_row : p₁ < row.length := hp1lt
                  have hvp1 : v = row.getD p₁ 0 := by
                    rcases hp1s with hs | hn
                    · rw [hb] at hs; exact Option.some.inj hs
                    · rw [hb] at hn; cases hn
                  have hcol_p1 : row.getD p₁ 0 < r2.getD p₁ 0 := by
                    have := hT.2.2.2.1 0 p₁ (by simp) (by simpa [rkLen, hreq] using hp1_lt_row)
                    simpa [rkGet] using this
                  have hnone2 := rkBump_isNone_iff.mp (show (rkBump r2 v).2 = none by rw [hb2])
                  have hr2_mem : r2.getD p₁ 0 ∈ r2 := by
                    have : r2.getD p₁ 0 = r2[p₁]'(by omega) := by simp [show p₁ < r2.length by omega]
                    rw [this]; exact List.getElem_mem _
                  have hle2 := hnone2 _ hr2_mem
                  omega
                | some _ =>
                  simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hrb
                  simp; omega
            omega
        · intro rw hrw
          rcases List.mem_cons.mp hrw with rfl | hm
          · exact hrow'_pw
          · exact hih.2.2.1 rw hm
        · intro r c hr hc
          cases r with
          | zero =>
            cases rest with
            | nil =>
              simp only [rkRowIns] at hr hc ⊢
              have hc0 : c = 0 := by simpa [rkLen] using hc
              subst hc0
              have hxv : x < v := rkBump_gt_bumped (by rw [hb])
              rcases rkBump_index_spec hrow_pw hx_row with ⟨p₁, hp1lt, hp1eq, hp1bef, _, _, hp1s⟩
              have hvp1 : v = row.getD p₁ 0 := by
                rcases hp1s with hs | hn
                · rw [hb] at hs; exact Option.some.inj hs
                · rw [hb] at hn; cases hn
              have h0_le_v : row'.getD 0 0 < v := by
                by_cases hp0 : p₁ = 0
                · subst hp0; rw [show row' = (rkBump row x).1 by simp [hb], hp1eq]; exact hxv
                · have hb0 := hp1bef 0 (by omega)
                  have : row'.getD 0 0 = row.getD 0 0 := by simpa [hb] using hb0.2.2
                  rw [this]; exact lt_trans hb0.2.1 hxv
              simpa [rkGet] using h0_le_v
            | cons r2 rest2 =>
              have hr2_pw : r2.Pairwise (· < ·) := hrest.2.2.1 r2 (by simp)
              have hv_r2 : v ∉ r2 := fun h => hv_rest (by simp [rkMem, h])
              have hr2_le : r2.length ≤ row.length :=
                (List.pairwise_cons.mp hT.2.1).1 r2.length (by simp)
              have hcol : ∀ k < r2.length, row.getD k 0 < r2.getD k 0 := fun k hk => by
                have := hT.2.2.2.1 0 k (by simp) (by simpa [rkLen] using hk)
                simpa [rkGet] using this
              have hres := rkBump_col_lt hrow_pw hr2_pw hx_row hv_r2 hr2_le hcol (by simp [hb])
              have hget_eq : (rkRowIns (r2 :: rest2) v)[0]?.getD [] = (rkBump r2 v).1 := by
                unfold rkRowIns; cases rkBump r2 v with | mk _ b2 => cases b2 <;> rfl
              have hc' : c < (rkBump r2 v).1.length := by
                simpa [rkLen, hget_eq] using hc
              have := hres c hc'
              simpa [rkGet, hb, hget_eq] using this
          | succ r' =>
            exact hih.2.2.2.1 r' c (by simpa using hr) (by simpa [rkLen] using hc)
        · exact hperm_eq.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot, hT.2.2.2.2⟩)

lemma rkRowIns_isCov {T : Tab} {x : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T x) :
    ydIsCov (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hnot)) := by
  induction T generalizing x with
  | nil =>
    have ha0 : ydAddable (rkShape [] hT) 0 := Or.inl rfl
    refine ⟨0, ha0, ?_⟩
    apply yd_ext; intro k
    rw [ydRow_ydAddBox (rkShape [] hT) 0 ha0 k]
    cases k <;> simp [ydRow_rkShape, rkRowIns, rkLen]
  | cons row rest ih =>
    have hrest := rkIsTab_tail hT
    have hnd := List.nodup_append.mp (by simpa [List.flatten_cons] using hT.2.2.2.2)
    have hrow_ins_eq : rkRowIns (row :: rest) x =
        match rkBump row x with
        | (row', none) => row' :: rest
        | (row', some b) => row' :: rkRowIns rest b := rfl
    cases hb : rkBump row x with
    | mk row' b =>
      have hlen_b := rkBump_length row x; rw [hb] at hlen_b
      cases b with
      | none =>
        simp only [Option.isNone_none, ite_true] at hlen_b
        have ha0 : ydAddable (rkShape (row :: rest) hT) 0 := Or.inl rfl
        refine ⟨0, ha0, ?_⟩
        apply yd_ext; intro k
        rw [ydRow_ydAddBox (rkShape (row :: rest) hT) 0 ha0 k, ydRow_rkShape, hrow_ins_eq, hb]
        cases k <;> simp [ydRow_rkShape, rkLen, hlen_b]
      | some v =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hlen_b
        have hv_row : v ∈ row := rkBump_mem_bumped (by rw [hb])
        have hv_rest : ¬ rkMem rest v := fun h => hnd.2.2 v hv_row v h rfl
        rcases ih hrest hv_rest with ⟨r', hr', heq'⟩
        have hadd_r : ydAddable (rkShape (row :: rest) hT) (r' + 1) := by
          right
          rw [ydRow_rkShape, ydRow_rkShape]
          cases r' with
          | zero =>
            simp only [Nat.add_sub_cancel, rkLen, List.getD_cons_zero]
            -- Need (rest.getD 0 []).length < row.length!
            have hrb_eq : rkLen (rkRowIns rest v) 0 = rkLen rest 0 + 1 := by
              have := congrArg (fun q => ydRow q 0) heq'
              simpa [ydRow_rkShape, ydRow_ydAddBox] using this
            cases rest with
            | nil => simp [rkLen]; exact List.length_pos_of_ne_nil (hT.1 row (by simp))
            | cons r2 rest2 =>
              have hr2_le : r2.length ≤ row.length :=
                (List.pairwise_cons.mp hT.2.1).1 r2.length (by simp)
              by_contra hge
              push Not at hge
              have hreq : r2.length = row.length := by
                simp [rkLen] at hge; omega
              unfold rkRowIns at hrb_eq
              cases hb2 : rkBump r2 v with
              | mk r2' b2 =>
                have hl2 := rkBump_length r2 v; rw [hb2] at hl2
                cases b2 with
                | some _ =>
                  simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hl2
                  simp [rkLen, hb2, hl2] at hrb_eq
                | none =>
                  have hrow_pw : row.Pairwise (· < ·) := hT.2.2.1 row (by simp)
                  have hx_row : x ∉ row := fun h => hnot (by simp [rkMem, h])
                  rcases rkBump_index_spec hrow_pw hx_row with ⟨p₁, hp1lt, _, _, _, _, hp1s⟩
                  rw [hb] at hp1lt; simp only [hlen_b] at hp1lt
                  have hp1_lt_row : p₁ < row.length := hp1lt
                  have hvp1 : v = row.getD p₁ 0 := by
                    rcases hp1s with hs | hn
                    · rw [hb] at hs; exact Option.some.inj hs
                    · rw [hb] at hn; cases hn
                  have hcol_p1 : row.getD p₁ 0 < r2.getD p₁ 0 := by
                    have := hT.2.2.2.1 0 p₁ (by simp) (by simpa [rkLen, hreq] using hp1_lt_row)
                    simpa [rkGet] using this
                  have hnone2 := rkBump_isNone_iff.mp (show (rkBump r2 v).2 = none by rw [hb2])
                  have hr2_mem : r2.getD p₁ 0 ∈ r2 := by
                    have : r2.getD p₁ 0 = r2[p₁]'(by omega) := by simp [show p₁ < r2.length by omega]
                    rw [this]; exact List.getElem_mem _
                  have hle2 := hnone2 _ hr2_mem
                  omega
          | succ r'' =>
            cases hr' with
            | inl h0 => omega
            | inr hlt =>
              rw [ydRow_rkShape, ydRow_rkShape] at hlt
              simpa [rkLen] using hlt
        refine ⟨r' + 1, hadd_r, ?_⟩
        apply yd_ext; intro k
        rw [ydRow_ydAddBox, ydRow_rkShape, hrow_ins_eq, hb]
        cases k with
        | zero => simp [ydRow_rkShape, rkLen, hlen_b]
        | succ k' =>
          have := congrArg (fun q => ydRow q k') heq'
          simpa [ydRow_rkShape, ydRow_ydAddBox, rkLen] using this

-- Foldl row insertion
def rkRowInsAll (l : List ℕ) : Tab := l.foldl rkRowIns []

lemma rkRowInsAll_perm (l : List ℕ) : (rkRowInsAll l).flatten.Perm l := by
  induction l using List.reverseRecOn with
  | nil => simp [rkRowInsAll]
  | append_singleton l x ih =>
    unfold rkRowInsAll at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (rkRowIns_perm _ _).trans ((List.Perm.cons x ih).trans (List.perm_append_singleton x l).symm)

lemma rkRowInsAll_isTab {l : List ℕ} (hnd : l.Nodup) : rkIsTab (rkRowInsAll l) := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨by simp [rkRowInsAll], by simp [rkRowInsAll], by simp [rkRowInsAll],
           fun _ _ h => by simp [rkRowInsAll] at h, by simp [rkRowInsAll]⟩
  | append_singleton l x ih =>
    have hndl : l.Nodup := (List.nodup_append.mp hnd).1
    have hx_not : x ∉ l := fun h => (List.nodup_append.mp hnd).2.2 x h x (by simp) rfl
    have hnot : ¬ rkMem (rkRowInsAll l) x := fun h =>
      hx_not ((rkRowInsAll_perm l).mem_iff.mp h)
    unfold rkRowInsAll
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact rkRowIns_isTab (ih hndl) hnot

-- ============================================================
-- Patience sorting: (rkRowInsAll l)[0].length = max LIS length
-- ============================================================

def IsIncSubseq (l s : List ℕ) : Prop :=
  s.Sublist l ∧ s.Pairwise (· < ·)

lemma rkRowInsAll_row0_patience {l : List ℕ} (hnd : l.Nodup) :
    let row := (rkRowInsAll l).getD 0 []
    (∀ c < row.length, ∃ s, IsIncSubseq l s ∧ s.length = c + 1 ∧ s.getLast? = some (row.getD c 0)) ∧
    (∀ s y, IsIncSubseq l s → s.getLast? = some y →
      s.length - 1 < row.length ∧ row.getD (s.length - 1) 0 ≤ y) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun c hc => by simp [rkRowInsAll] at hc, ?_⟩
    intro s y ⟨hsub, _⟩ hlast
    rw [List.sublist_nil.mp hsub] at hlast
    simp at hlast
  | append_singleton l x ih =>
    have hndl : l.Nodup := (List.nodup_append.mp hnd).1
    have hx_not : x ∉ l := fun h => (List.nodup_append.mp hnd).2.2 x h x (by simp) rfl
    have hT : rkIsTab (rkRowInsAll l) := rkRowInsAll_isTab hndl
    have hnot_T : ¬ rkMem (rkRowInsAll l) x := fun h => hx_not ((rkRowInsAll_perm l).mem_iff.mp h)
    rcases ih hndl with ⟨ih_ex, ih_lb⟩
    set row := (rkRowInsAll l).getD 0 []
    have hrow_pw : row.Pairwise (· < ·) := by
      cases ht : rkRowInsAll l with
      | nil => simp [row, ht]
      | cons r0 rs => simpa [row, ht] using hT.2.2.1 r0 (by simp [ht])
    have hx_row : x ∉ row := by
      cases ht : rkRowInsAll l with
      | nil => simp [row, ht]
      | cons r0 rs => intro hm; exact hnot_T (by simp [rkMem, ht, row] at hm ⊢; exact Or.inl hm)
    have hrow'_eq : (rkRowInsAll (l ++ [x])).getD 0 [] = (rkBump row x).1 := by
      unfold rkRowInsAll
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (rkRowIns (rkRowInsAll l) x).getD 0 [] = (rkBump ((rkRowInsAll l).getD 0 []) x).1
      cases rkRowInsAll l with
      | nil => simp [rkRowIns, rkBump]
      | cons r0 rs => unfold rkRowIns; cases hb : rkBump r0 x with | mk _ b => cases b <;> simp [hb]
    rcases rkBump_index_spec hrow_pw hx_row with ⟨p, hplt, hgetp, hbefore, hafter, hnone_p, hsome_p⟩
    rw [hrow'_eq]
    constructor
    · intro c hc
      by_cases hcp : c = p
      · subst hcp
        rw [hgetp]
        cases hp : c with
        | zero =>
          exact ⟨[x], ⟨List.sublist_append_right l [x], List.pairwise_singleton _ _⟩, rfl, rfl⟩
        | succ p' =>
          rcases hbefore p' (by omega) with ⟨hp'_lt, hp'_lt_x, _⟩
          rcases ih_ex p' hp'_lt with ⟨s, ⟨hsub, hpw⟩, hlen, hlast⟩
          refine ⟨s ++ [x], ⟨hsub.append (List.Sublist.refl [x]), ?_⟩, by simp [hlen], by simp⟩
          rw [List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb; simp at hb; subst hb
          have hs_ne : s ≠ [] := fun h => by rw [h] at hlen; simp at hlen
          have hlast_eq : s.getLast hs_ne = row.getD p' 0 := by
            rw [List.getLast?_eq_getLast_of_ne_nil hs_ne] at hlast
            exact Option.some.inj hlast
          have ha_le : a ≤ s.getLast hs_ne := by
            rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
            rw [List.getLast_eq_getElem]
            by_cases hie : i = s.length - 1
            · subst hie; exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw i (s.length - 1) hi (by omega) (by omega))
          omega
      · have hcl : c < row.length := by
          rcases lt_or_gt_of_ne hcp with h1 | h2
          · exact (hbefore c h1).1
          · exact (hafter c h2 hc).1
        have heq_c : (rkBump row x).1.getD c 0 = row.getD c 0 := by
          rcases lt_or_gt_of_ne hcp with h1 | h2
          · exact (hbefore c h1).2.2
          · exact (hafter c h2 hc).2
        rcases ih_ex c hcl with ⟨s, ⟨hsub, hpw⟩, hlen, hlast⟩
        exact ⟨s, ⟨hsub.trans (List.sublist_append_left l [x]), hpw⟩, hlen, heq_c ▸ hlast⟩
    · intro s y ⟨hsub, hpw⟩ hlast
      rw [List.sublist_append_iff] at hsub
      rcases hsub with ⟨s₁, s₂, rfl, h1, h2⟩
      cases h2 with
      | cons _ hs2 =>
        cases hs2
        simp only [List.append_nil] at hpw hlast ⊢
        rcases ih_lb s₁ y ⟨h1, hpw⟩ hlast with ⟨hlt, hle⟩
        refine ⟨by have := rkBump_length row x; split_ifs at this <;> omega,
                le_trans (rkBump_getD_le hrow_pw hx_row hlt) hle⟩
      | cons_cons _ hs2 =>
        cases hs2
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])] at hlast
        have hyx : y = x := by simpa using hlast.symm
        subst hyx
        cases s₁ with
        | nil =>
          simp only [List.nil_append, List.length_singleton, Nat.sub_self]
          refine ⟨by omega, ?_⟩
          by_cases hp0 : p = 0
          · subst hp0; rw [hgetp]
          · have hb := hbefore 0 (by omega)
            rw [hb.2.2]; exact le_of_lt hb.2.1
        | cons a s₁' =>
          have hne : a :: s₁' ≠ [] := List.cons_ne_nil _ _
          have hpw_app := List.pairwise_append.mp hpw
          set z := (a :: s₁').getLast hne
          have hzx : z < y := hpw_app.2.2 z (List.getLast_mem hne) y (by simp)
          have hlast_s1 : (a :: s₁').getLast? = some z := List.getLast?_eq_getLast_of_ne_nil hne
          rcases ih_lb (a :: s₁') z ⟨h1, hpw_app.1⟩ hlast_s1 with ⟨hlt1, hle1⟩
          have hk_pos : 1 ≤ (a :: s₁').length := by simp
          have hlen_eq : (a :: s₁' ++ [y]).length - 1 = (a :: s₁').length := by simp
          rw [hlen_eq]
          have hprev_lt : row.getD ((a :: s₁').length - 1) 0 < y := lt_of_le_of_lt hle1 hzx
          have hp_ge : (a :: s₁').length ≤ p := by
            by_contra hltp
            push Not at hltp
            have hle_pw : row.getD p 0 ≤ row.getD ((a :: s₁').length - 1) 0 := by
              by_cases heq : p = (a :: s₁').length - 1
              · subst heq; exact le_rfl
              · have hlt_idx : p < (a :: s₁').length - 1 := by omega
                have hpw_g := List.pairwise_iff_getElem.mp hrow_pw p ((a :: s₁').length - 1)
                  (lt_trans hlt_idx hlt1) hlt1 hlt_idx
                rw [List.getD_eq_getElem _ _ (lt_trans hlt_idx hlt1), List.getD_eq_getElem _ _ hlt1]
                exact le_of_lt hpw_g
            have hpy : y < row.getD p 0 := by
              rcases hsome_p with hs | hn
              · exact rkBump_gt_bumped hs
              · have := hnone_p hn; omega
            omega
          refine ⟨by omega, ?_⟩
          by_cases hpeq : (a :: s₁').length = p
          · subst hpeq; rw [hgetp]
          · have hb := hbefore (a :: s₁').length (lt_of_le_of_ne hp_ge hpeq)
            rw [hb.2.2]; exact le_of_lt hb.2.1

lemma rkLIS_iff_row0 {l : List ℕ} (hnd : l.Nodup) (k : ℕ) :
    (∃ s, IsIncSubseq l s ∧ s.length = k) ↔ k ≤ rkLen (rkRowInsAll l) 0 := by
  have hp := rkRowInsAll_row0_patience hnd
  have hlen_eq : rkLen (rkRowInsAll l) 0 = ((rkRowInsAll l).getD 0 []).length := rfl
  rw [hlen_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    cases s with
    | nil => simp
    | cons a s' =>
      have hne : a :: s' ≠ [] := List.cons_ne_nil _ _
      have := (hp.2 (a :: s') ((a :: s').getLast hne) hs (List.getLast?_eq_getLast_of_ne_nil hne)).1
      simp at this ⊢; omega
  · intro hk
    cases k with
    | zero => exact ⟨[], ⟨List.nil_sublist l, List.Pairwise.nil⟩, rfl⟩
    | succ k' =>
      rcases hp.1 k' (by omega) with ⟨s, hs, hlen, _⟩
      exact ⟨s, hs, hlen⟩

-- ============================================================
-- Tableau transpose & column insertion
-- ============================================================

def rkTabTrans (T : Tab) : Tab :=
  (List.range (rkLen T 0)).map (fun c =>
    (List.range (T.filter (fun row => c < row.length)).length).map (fun r => rkGet T r c))

lemma rkTabTrans_len {T : Tab} (hT : rkIsTab T) (c : ℕ) :
    rkLen (rkTabTrans T) c = ydRow (ydTrans (rkShape T hT)) c := by
  rw [ydRow_ydTrans]
  have hfilt : (T.filter (fun row => c < row.length)).length =
      ((Finset.range T.length).filter (fun r => c < rkLen T r)).card := by
    have hmap : T = (List.range T.length).map (fun r => T.getD r []) := by
      apply List.ext_getElem (by simp)
      intro r hr1 hr2; simp [hr1]
    conv_lhs => rw [hmap, List.filter_map, List.length_map]
    have hnd : ((List.range T.length).filter (fun r => decide (c < rkLen T r))).Nodup :=
      List.nodup_range.filter _
    change (List.filter (fun r => decide (c < rkLen T r)) (List.range T.length)).length = _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext r; simp
  by_cases hc : c < rkLen T 0
  · unfold rkLen rkTabTrans
    have hlt_r : c < (List.range (rkLen T 0)).length := by simpa using hc
    rw [List.getD_eq_getElem _ _ (by simpa using hlt_r)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, hfilt]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]
    have hyr := ydRow_rkShape T hT r
    have hlen_s : (rkShape T hT).val.length = T.length := by simp [rkShape]
    simp only [hlen_s]
    exact and_congr_right fun _ => by rw [← hyr]
  · have hzero : ((Finset.range T.length).filter (fun r => c < ydRow (rkShape T hT) r)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      rw [ydRow_rkShape]
      exact not_lt_of_ge (le_trans (rkLen_anti hT (Nat.zero_le r)) (Nat.le_of_not_lt hc))
    rw [show (rkShape T hT).val.length = T.length by simp [rkShape], hzero]
    unfold rkLen rkTabTrans
    rw [List.getD_eq_default _ _ (by simp; omega)]
    rfl

lemma rkTabTrans_get {T : Tab} (hT : rkIsTab T) {r c : ℕ} (hc : c < rkLen T r) :
    r < rkLen (rkTabTrans T) c ∧ rkGet (rkTabTrans T) c r = rkGet T r c := by
  have hlen : rkLen (rkTabTrans T) c = ydRow (ydTrans (rkShape T hT)) c := rkTabTrans_len hT c
  have hr_lt : r < rkLen (rkTabTrans T) c := by
    rw [hlen, ydRow_ydTrans_gt_iff, ydRow_rkShape]; exact hc
  have hc0 : c < rkLen T 0 := lt_of_lt_of_le hc (rkLen_anti hT (Nat.zero_le r))
  refine ⟨hr_lt, ?_⟩
  have hrow_eq : (rkTabTrans T).getD c [] =
      (List.range (T.filter (fun row => c < row.length)).length).map (fun r' => rkGet T r' c) := by
    unfold rkTabTrans
    rw [List.getD_eq_getElem _ _ (by simp [hc0])]
    simp [hc0]
  have hlen_c : r < (T.filter (fun row => c < row.length)).length := by
    have := hr_lt; rw [rkLen, hrow_eq, List.length_map, List.length_range] at this; exact this
  unfold rkGet
  rw [hrow_eq, List.getD_eq_getElem _ _ (by simp [hlen_c])]
  simp [hlen_c, rkGet]

lemma rkTabTrans_isTab {T : Tab} (hT : rkIsTab T) : rkIsTab (rkTabTrans T) := by
  have hlen := rkTabTrans_len hT
  have hiff : ∀ c r, r < rkLen (rkTabTrans T) c ↔ c < rkLen T r := by
    intro c r
    rw [hlen c, ydRow_ydTrans_gt_iff, ydRow_rkShape]
  have hget : ∀ c r, r < rkLen (rkTabTrans T) c → rkGet (rkTabTrans T) c r = rkGet T r c :=
    fun c r hr => (rkTabTrans_get hT ((hiff c r).mp hr)).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨c, hc, rfl⟩
    have hc' : c < rkLen T 0 := List.mem_range.mp hc
    have hrow_eq : (rkTabTrans T).getD c [] =
        (List.range (T.filter (fun rw => c < rw.length)).length).map (fun r' => rkGet T r' c) := by
      unfold rkTabTrans
      rw [List.getD_eq_getElem _ _ (by simp [hc'])]
      simp [hc']
    have hpos : 0 < (T.filter (fun rw => c < rw.length)).length := by
      have h0 : 0 < rkLen (rkTabTrans T) c := (hiff c 0).mpr hc'
      rw [rkLen, hrow_eq, List.length_map, List.length_range] at h0; exact h0
    intro heq
    have h0 := congrArg List.length heq
    rw [List.length_map, List.length_range, List.length_nil] at h0
    omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < (rkTabTrans T).length := by simpa using hi
    have hj' : j < (rkTabTrans T).length := by simpa using hj
    rw [show (List.map List.length (rkTabTrans T))[i] = rkLen (rkTabTrans T) i by simp [rkLen, hi'],
        show (List.map List.length (rkTabTrans T))[j] = rkLen (rkTabTrans T) j by simp [rkLen, hj'],
        hlen i, hlen j]
    exact ydRow_anti (ydTrans (rkShape T hT)) (le_of_lt hij)
  · intro row hrow
    rcases List.getElem_of_mem hrow with ⟨c, hc, rfl⟩
    rw [List.pairwise_iff_getElem]
    intro r₁ r₂ hr1 hr2 hlt
    have hr1' : r₁ < rkLen (rkTabTrans T) c := by simpa [rkLen, hc] using hr1
    have hr2' : r₂ < rkLen (rkTabTrans T) c := by simpa [rkLen, hc] using hr2
    have h1 : (rkTabTrans T)[c][r₁] = rkGet (rkTabTrans T) c r₁ := by simp [rkGet, hc, hr1]
    have h2 : (rkTabTrans T)[c][r₂] = rkGet (rkTabTrans T) c r₂ := by simp [rkGet, hc, hr2]
    rw [h1, h2, hget c r₁ hr1', hget c r₂ hr2']
    exact rkGet_col_lt hT hlt ((hiff c r₂).mp hr2')
  · intro c r hc hr
    have hr' : r < rkLen (rkTabTrans T) c := by
      have : rkLen (rkTabTrans T) (c + 1) ≤ rkLen (rkTabTrans T) c := by
        rw [hlen, hlen]; exact ydRow_anti _ (Nat.le_succ c)
      omega
    rw [hget c r hr', hget (c + 1) r hr]
    exact rkGet_lt_of_lt_len hT (Nat.lt_succ_self c) ((hiff (c + 1) r).mp hr)
  · have hflat_nodup : ∀ c₁ r₁ c₂ r₂,
        r₁ < rkLen (rkTabTrans T) c₁ → r₂ < rkLen (rkTabTrans T) c₂ →
        rkGet (rkTabTrans T) c₁ r₁ = rkGet (rkTabTrans T) c₂ r₂ → c₁ = c₂ ∧ r₁ = r₂ := by
      intro c₁ r₁ c₂ r₂ hr1 hr2 heq
      rw [hget c₁ r₁ hr1, hget c₂ r₂ hr2] at heq
      have h1 : c₁ < rkLen T r₁ := (hiff c₁ r₁).mp hr1
      have h2 : c₂ < rkLen T r₂ := (hiff c₂ r₂).mp hr2
      have hpos_inj : ∀ r₁ c₁ r₂ c₂, c₁ < rkLen T r₁ → c₂ < rkLen T r₂ →
          rkGet T r₁ c₁ = rkGet T r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂ := by
        intro a b c' d hb hd h
        have ha : a < T.length := by
          by_contra hg; have := (rkLen_eq_zero_iff hT a).mpr (Nat.le_of_not_lt hg); omega
        have hc' : c' < T.length := by
          by_contra hg; have := (rkLen_eq_zero_iff hT c').mpr (Nat.le_of_not_lt hg); omega
        have hb' : b < T[a].length := by simpa [rkLen, ha] using hb
        have hd' : d < T[c'].length := by simpa [rkLen, hc'] using hd
        have heq_row : a = c' := by
          by_contra hne
          have hdisj := (List.nodup_flatten.mp hT.2.2.2.2).2
          have hpair : T.Pairwise List.Disjoint := hdisj
          have hmem_a : T[a][b] ∈ T[a] := List.getElem_mem hb'
          have hmem_c : T[c'][d] ∈ T[c'] := List.getElem_mem hd'
          have hval : T[a][b] = T[c'][d] := by simpa [rkGet, ha, hc', hb', hd'] using h
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hpair a c' ha hc' hlt hmem_a (hval ▸ hmem_c)
          · exact List.pairwise_iff_getElem.mp hpair c' a hc' ha hgt hmem_c (hval.symm ▸ hmem_a)
        subst heq_row
        have hval : T[a][b] = T[a][d] := by simpa [rkGet, ha, hb', hd'] using h
        have hpw := (List.pairwise_iff_getElem.mp (hT.2.2.1 _ (List.getElem_mem ha)))
        refine ⟨rfl, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (lt_irrefl _) (hval ▸ hpw b d hb' hd' hlt)
        · exact (lt_irrefl _) (hval.symm ▸ hpw d b hd' hb' hgt)
      rcases hpos_inj r₁ c₁ r₂ c₂ h1 h2 heq with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    -- Standard List.nodup_flatten from pairwise disjointness + nodup rows
    refine List.nodup_flatten.mpr ⟨?_, ?_⟩
    · intro row hrow
      rcases List.getElem_of_mem hrow with ⟨c, hc, rfl⟩
      rw [List.nodup_iff_injective_getElem]
      intro ⟨r₁, hr1⟩ ⟨r₂, hr2⟩ heq
      have h1 : r₁ < rkLen (rkTabTrans T) c := by simpa [rkLen, hc] using hr1
      have h2 : r₂ < rkLen (rkTabTrans T) c := by simpa [rkLen, hc] using hr2
      have hval : rkGet (rkTabTrans T) c r₁ = rkGet (rkTabTrans T) c r₂ := by
        simpa [rkGet, hc, hr1, hr2] using heq
      exact Fin.ext (hflat_nodup c r₁ c r₂ h1 h2 hval).2
    · rw [List.pairwise_iff_getElem]
      intro c₁ c₂ hc1 hc2 hlt x hx1 hx2
      rcases List.getElem_of_mem hx1 with ⟨r₁, hr1, rfl⟩
      rcases List.getElem_of_mem hx2 with ⟨r₂, hr2, heq⟩
      have h1 : r₁ < rkLen (rkTabTrans T) c₁ := by simpa [rkLen, hc1] using hr1
      have h2 : r₂ < rkLen (rkTabTrans T) c₂ := by simpa [rkLen, hc2] using hr2
      have hval : rkGet (rkTabTrans T) c₁ r₁ = rkGet (rkTabTrans T) c₂ r₂ := by
        simpa [rkGet, hc1, hc2, hr1, hr2] using heq.symm
      exact absurd (hflat_nodup c₁ r₁ c₂ r₂ h1 h2 hval).1 (ne_of_lt hlt)

lemma rkShape_tabTrans {T : Tab} (hT : rkIsTab T) :
    rkShape (rkTabTrans T) (rkTabTrans_isTab hT) = ydTrans (rkShape T hT) := by
  apply yd_ext; intro c
  rw [ydRow_rkShape, rkTabTrans_len hT c]

lemma rkTabTrans_invol {T : Tab} (hT : rkIsTab T) :
    rkTabTrans (rkTabTrans T) = T := by
  have hTt := rkTabTrans_isTab hT
  apply rkTab_ext _ _ (rkTabTrans_isTab hTt) hT
  · intro r
    rw [rkTabTrans_len hTt r, rkShape_tabTrans hT, ydTrans_invol, ydRow_rkShape]
  · intro r c hc
    have hlt : r < rkLen (rkTabTrans T) c := by
      rw [rkTabTrans_len hT c, ydRow_ydTrans_gt_iff, ydRow_rkShape]
      rw [rkTabTrans_len hTt r, rkShape_tabTrans hT, ydTrans_invol, ydRow_rkShape] at hc
      exact hc
    rw [(rkTabTrans_get hTt hlt).2, (rkTabTrans_get hT (by
      rw [rkTabTrans_len hTt r, rkShape_tabTrans hT, ydTrans_invol, ydRow_rkShape] at hc
      exact hc)).2]

lemma rkTabTrans_mem_iff {T : Tab} (hT : rkIsTab T) (x : ℕ) :
    rkMem (rkTabTrans T) x ↔ rkMem T x := by
  rw [rkMem_iff_pos, rkMem_iff_pos]
  constructor
  · rintro ⟨c, r, hr, rfl⟩
    have hc : c < rkLen T r := by
      rw [rkTabTrans_len hT c, ydRow_ydTrans_gt_iff, ydRow_rkShape] at hr; exact hr
    exact ⟨r, c, hc, (rkTabTrans_get hT hc).2.symm⟩
  · rintro ⟨r, c, hc, rfl⟩
    have h := rkTabTrans_get hT hc
    exact ⟨c, r, h.1, h.2⟩

def rkColIns (T : Tab) (x : ℕ) : Tab :=
  rkTabTrans (rkRowIns (rkTabTrans T) x)

lemma rkColIns_isTab {T : Tab} {x : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T x) :
    rkIsTab (rkColIns T x) :=
  rkTabTrans_isTab (rkRowIns_isTab (rkTabTrans_isTab hT) (by rwa [rkTabTrans_mem_iff hT]))

lemma rkColIns_mem_iff {T : Tab} {x : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T x) (y : ℕ) :
    rkMem (rkColIns T x) y ↔ y = x ∨ rkMem T y := by
  have hTt := rkTabTrans_isTab hT
  have hnt : ¬ rkMem (rkTabTrans T) x := by rwa [rkTabTrans_mem_iff hT]
  rw [rkColIns, rkTabTrans_mem_iff (rkRowIns_isTab hTt hnt)]
  rw [rkMem, (rkRowIns_perm (rkTabTrans T) x).mem_iff, List.mem_cons]
  exact or_congr_right (rkTabTrans_mem_iff hT y)

-- Fomin growth diagram shape equals RSK row-insertion shape!
noncomputable def rkArcEList (n : ℕ) (A : Finset (Fin n × Fin n)) (i j : ℕ) : List ℕ :=
  (List.range i).filterMap (fun r =>
    if hr : r < n then
      if h : ∃ c : Fin n, j ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A then
        some (n - 1 - (Classical.choose h).val)
      else none
    else none)

lemma rkArcEList_nodup (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A) (i j : ℕ) :
    (rkArcEList n A i j).Nodup := by
  unfold rkArcEList
  refine List.Nodup.filterMap ?_ List.nodup_range
  intro r₁ r₂ e h₁ h₂
  by_cases hr1 : r₁ < n <;> by_cases hr2 : r₂ < n
  · simp only [hr1, hr2, dite_true] at h₁ h₂
    by_cases hex1 : ∃ c : Fin n, j ≤ c.val ∧ (⟨r₁, hr1⟩, c) ∈ A <;>
    by_cases hex2 : ∃ c : Fin n, j ≤ c.val ∧ (⟨r₂, hr2⟩, c) ∈ A
    · simp only [hex1, hex2, dite_true, Option.mem_def, Option.some.injEq] at h₁ h₂
      have hc1 := Classical.choose_spec hex1
      have hc2 := Classical.choose_spec hex2
      have h1lt := (Classical.choose hex1).isLt
      have h2lt := (Classical.choose hex2).isLt
      have heq : (Classical.choose hex1).val = (Classical.choose hex2).val := by omega
      have hc_eq : Classical.choose hex1 = Classical.choose hex2 := Fin.ext heq
      exact congrArg Fin.val (hA.2.2 _ _ _ hc1.2 (hc_eq ▸ hc2.2))
    · simp [hex2] at h₂
    · simp [hex1] at h₁
    · simp [hex1] at h₁
  · simp [hr2] at h₂
  · simp [hr1] at h₁
  · simp [hr1] at h₁

lemma rkArcEList_lt (n : ℕ) (A : Finset (Fin n × Fin n)) (i j : ℕ)
    {e : ℕ} (he : e ∈ rkArcEList n A i j) : e < n - j := by
  unfold rkArcEList at he
  rcases List.mem_filterMap.mp he with ⟨r, _, h⟩
  split_ifs at h with hr hex
  simp at h
  have hc := Classical.choose_spec hex
  have hlt := (Classical.choose hex).isLt
  omega

-- === MODULE: M05_FominRSK.lean ===
-- ============================================================
-- M05_FominRSK.lean: Equivalence of Fomin growth diagram and RSK shape
-- ============================================================

lemma rkRowInsFold_isTab {T : Tab} {l : List ℕ}
    (hT : rkIsTab T) (hnd : l.Nodup) (hdisj : ∀ x ∈ l, ¬ rkMem T x) :
    rkIsTab (l.foldl rkRowIns T) := by
  induction l generalizing T with
  | nil => exact hT
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_xs, hxs_nd⟩
    have hxT : ¬ rkMem T x := hdisj x (by simp)
    have hT' := rkRowIns_isTab hT hxT
    have hdisj' : ∀ y ∈ xs, ¬ rkMem (rkRowIns T x) y := by
      intro y hy hm
      have hmem := (rkRowIns_perm T x).mem_iff.mp hm
      rcases List.mem_cons.mp hmem with rfl | hyt
      · exact hx_xs hy
      · exact hdisj y (by simp [hy]) hyt
    exact ih hT' hxs_nd hdisj'

lemma rkRowInsFold_addMax {T : Tab} {l : List ℕ} {e r : ℕ}
    (hT : rkIsTab T) (hnd : l.Nodup) (hdisj : ∀ x ∈ l, ¬ rkMem T x)
    (hltT : rkAllLt T e) (hltl : ∀ x ∈ l, x < e) (ha : ydAddable (rkShape T hT) r) :
    ∃ r', ∃ _ : ydAddable (rkShape (l.foldl rkRowIns T) (rkRowInsFold_isTab hT hnd hdisj)) r',
      l.foldl rkRowIns (rkAddMax T e r) = rkAddMax (l.foldl rkRowIns T) e r' := by
  induction l generalizing T r with
  | nil => exact ⟨r, ha, rfl⟩
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_xs, hxs_nd⟩
    have hxT : ¬ rkMem T x := hdisj x (by simp)
    have hxe : x < e := hltl x (by simp)
    have hstep := rkRowIns_addMax hT ha hltT hxe
    have hT' := rkRowIns_isTab hT hxT
    have hltT' : rkAllLt (rkRowIns T x) e := by
      intro y hy
      rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hy) with rfl | hyt
      · exact hxe
      · exact hltT y hyt
    have hdisj' : ∀ y ∈ xs, ¬ rkMem (rkRowIns T x) y := by
      intro y hy hm
      rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm) with rfl | hyt
      · exact hx_xs hy
      · exact hdisj y (by simp [hy]) hyt
    have hcov := rkRowIns_isCov hT hxT
    have hlen_inc_addable : ∀ k, rkLen (rkRowIns T x) k = rkLen T k + 1 →
        ydAddable (rkShape (rkRowIns T x) hT') (k + 1) := by
      intro k hk
      right
      rw [ydRow_rkShape, ydRow_rkShape, show k + 1 - 1 = k by omega, hk]
      have hdk : ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) hT') = k := by
        by_contra hne
        have h1 := ydRow_of_isCov hcov k
        simp only [ydRow_rkShape] at h1
        split_ifs at h1 with hd
        · exact hne hd.symm
        · omega
      have hcov_k : ydRow (rkShape (rkRowIns T x) hT') (k + 1) = ydRow (rkShape T hT) (k + 1) := by
        have h1 := ydRow_of_isCov hcov (k + 1)
        simp [h1, hdk]
      rw [ydRow_rkShape, ydRow_rkShape] at hcov_k
      have hanti : rkLen T (k + 1) ≤ rkLen T k := rkLen_anti hT (Nat.le_succ k)
      omega
    have hlen_same_addable : rkLen (rkRowIns T x) r ≠ rkLen T r + 1 →
        ydAddable (rkShape (rkRowIns T x) hT') r := by
      intro hne
      cases ha with
      | inl h0 => exact Or.inl h0
      | inr hlt =>
        right
        rw [ydRow_rkShape, ydRow_rkShape] at hlt ⊢
        have h2 : rkLen T (r - 1) ≤ rkLen (rkRowIns T x) (r - 1) := by
          have := ydIsCov_le hcov (r - 1); simpa [ydRow_rkShape] using this
        have hreq : rkLen (rkRowIns T x) r = rkLen T r := by
          have hdk := ydRow_of_isCov hcov r
          simp only [ydRow_rkShape] at hdk
          split_ifs at hdk with hd
          · exact absurd hdk hne
          · exact hdk
        omega
    simp only [List.foldl_cons]
    rw [hstep]
    split_ifs with hc
    · exact ih hT' hxs_nd hdisj' hltT' (fun y hy => hltl y (by simp [hy])) (hlen_inc_addable r hc)
    · exact ih hT' hxs_nd hdisj' hltT' (fun y hy => hltl y (by simp [hy])) (hlen_same_addable hc)

lemma rkArcEList_step_col {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A)
    {i j : ℕ} (hj : j < n) :
    (¬ (∃ r < i, arcBit n A r j = true) → rkArcEList n A i j = rkArcEList n A i (j + 1)) ∧
    ((∃ r < i, arcBit n A r j = true) →
      ∃ l₁ l₂, rkArcEList n A i (j + 1) = l₁ ++ l₂ ∧
        rkArcEList n A i j = l₁ ++ [n - 1 - j] ++ l₂) := by
  have hfn_eq : ∀ (r : ℕ) (hr : r < n),
      (¬ ∃ c : Fin n, c.val = j ∧ (⟨r, hr⟩, c) ∈ A) →
      (if h1 : ∃ c : Fin n, j ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A then
        some (n - 1 - (Classical.choose h1).val) else none) =
      (if h2 : ∃ c : Fin n, j + 1 ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A then
        some (n - 1 - (Classical.choose h2).val) else none) := by
    intro r hr hnot
    have hiff : (∃ c : Fin n, j ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A) ↔
        (∃ c : Fin n, j + 1 ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A) := by
      constructor
      · rintro ⟨c, hle, hm⟩
        have hne : c.val ≠ j := fun heq => hnot ⟨c, heq, hm⟩
        exact ⟨c, by omega, hm⟩
      · rintro ⟨c, hle, hm⟩; exact ⟨c, by omega, hm⟩
    by_cases h1 : ∃ c : Fin n, j ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A
    · have h2 := hiff.mp h1
      simp only [h1, h2, dite_true]
      have heq := hA.2.1 _ _ _ (Classical.choose_spec h1).2 (Classical.choose_spec h2).2
      simp [heq]
    · have h2 : ¬ (∃ c : Fin n, j + 1 ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A) := fun h => h1 (hiff.mpr h)
      rw [dif_neg h1, dif_neg h2]
  constructor
  · intro hno
    unfold rkArcEList
    apply List.filterMap_congr
    intro r hr
    have hrl : r < i := List.mem_range.mp hr
    by_cases hrn : r < n
    · simp only [hrn, dite_true]
      refine hfn_eq r hrn ?_
      rintro ⟨c, hcj, hm⟩
      apply hno
      refine ⟨r, hrl, ?_⟩
      simp [arcBit, hrn, hj]
      have hce : c = ⟨j, hj⟩ := Fin.ext hcj
      exact hce ▸ hm
    · simp [hrn]
  · rintro ⟨r₀, hr₀_lt, hbit⟩
    have hr0n : r₀ < n := by unfold arcBit at hbit; split_ifs at hbit with h <;> simp_all
    have hmem0 : (⟨r₀, hr0n⟩, ⟨j, hj⟩) ∈ A := by
      unfold arcBit at hbit; simp [hr0n, hj] at hbit; exact hbit
    have hsplit : List.range i = List.range r₀ ++ [r₀] ++ (List.range i).drop (r₀ + 1) := by
      have h1 : r₀ < (List.range i).length := by simp [hr₀_lt]
      conv_lhs => rw [← List.take_append_drop r₀ (List.range i)]
      rw [List.drop_eq_getElem_cons h1, List.take_range, min_eq_left (le_of_lt hr₀_lt),
          List.getElem_range]
      simp [List.append_assoc]
    have hno_other : ∀ (r : ℕ), r ∈ List.range r₀ ++ (List.range i).drop (r₀ + 1) →
        ∀ (hrn : r < n), ¬ (∃ c : Fin n, c.val = j ∧ (⟨r, hrn⟩, c) ∈ A) := by
      intro r hr hrn ⟨c, hcj, hm⟩
      have hce : c = ⟨j, hj⟩ := Fin.ext hcj
      have hr_eq : r = r₀ := congrArg Fin.val (hA.2.2 _ _ _ (hce ▸ hm) hmem0)
      rcases List.mem_append.mp hr with h1 | h2
      · have := List.mem_range.mp h1; omega
      · rcases List.getElem_of_mem h2 with ⟨k, hk, rfl⟩
        rw [List.getElem_drop, List.getElem_range] at hr_eq
        omega
    let f : ℕ → ℕ → Option ℕ := fun k r =>
      if hr : r < n then
        if h : ∃ c : Fin n, k ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A then
          some (n - 1 - (Classical.choose h).val)
        else none
      else none
    have hfr0_j : f j r₀ = some (n - 1 - j) := by
      simp only [f, hr0n, dite_true]
      have hex : ∃ c : Fin n, j ≤ c.val ∧ (⟨r₀, hr0n⟩, c) ∈ A := ⟨⟨j, hj⟩, le_rfl, hmem0⟩
      simp only [hex, dite_true]
      have heq := hA.2.1 _ _ _ (Classical.choose_spec hex).2 hmem0
      simp [heq]
    have hfr0_j1 : f (j + 1) r₀ = none := by
      simp only [f, hr0n, dite_true]
      have hno : ¬ (∃ c : Fin n, j + 1 ≤ c.val ∧ (⟨r₀, hr0n⟩, c) ∈ A) := by
        rintro ⟨c, hle, hm⟩
        have heq := congrArg Fin.val (hA.2.1 _ _ _ hm hmem0)
        dsimp at heq; omega
      rw [dif_neg hno]
    refine ⟨(List.range r₀).filterMap (f (j + 1)),
            ((List.range i).drop (r₀ + 1)).filterMap (f (j + 1)), ?_, ?_⟩
    · change (List.range i).filterMap (f (j + 1)) = _
      conv_lhs => rw [hsplit]
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, hfr0_j1]
      simp
    · change (List.range i).filterMap (f j) = _
      conv_lhs => rw [hsplit]
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, hfr0_j]
      have h1 : (List.range r₀).filterMap (f j) = (List.range r₀).filterMap (f (j + 1)) := by
        apply List.filterMap_congr; intro r hr
        by_cases hrn : r < n
        · simp only [f, hrn, dite_true]
          exact hfn_eq r hrn (hno_other r (List.mem_append_left _ hr) hrn)
        · simp [f, hrn]
      have h2 : ((List.range i).drop (r₀ + 1)).filterMap (f j) =
          ((List.range i).drop (r₀ + 1)).filterMap (f (j + 1)) := by
        apply List.filterMap_congr; intro r hr
        by_cases hrn : r < n
        · simp only [f, hrn, dite_true]
          exact hfn_eq r hrn (hno_other r (List.mem_append_right _ hr) hrn)
        · simp [f, hrn]
      rw [h1, h2]
      simp

lemma rkArcEList_step_row {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A)
    {i j : ℕ} :
    (¬ (∃ c, j ≤ c ∧ arcBit n A i c = true) → rkArcEList n A (i + 1) j = rkArcEList n A i j) ∧
    ((∃ c, j ≤ c ∧ arcBit n A i c = true) →
      ∃ x, x < n - j ∧ rkArcEList n A (i + 1) j = rkArcEList n A i j ++ [x] ∧
        (arcBit n A i j = true → x = n - 1 - j)) := by
  let f : ℕ → Option ℕ := fun r =>
    if hr : r < n then
      if h : ∃ c : Fin n, j ≤ c.val ∧ (⟨r, hr⟩, c) ∈ A then
        some (n - 1 - (Classical.choose h).val)
      else none
    else none
  have hstep : rkArcEList n A (i + 1) j = rkArcEList n A i j ++ [i].filterMap f := by
    change (List.range (i + 1)).filterMap f = (List.range i).filterMap f ++ [i].filterMap f
    rw [List.range_succ, List.filterMap_append]
  constructor
  · intro hno
    rw [hstep]
    have hfi : f i = none := by
      simp only [f]
      split_ifs with hr hex
      · exfalso; rcases hex with ⟨c, hle, hm⟩
        exact hno ⟨c.val, hle, by simp [arcBit, hr, c.isLt, hm]⟩
      · rfl
      · rfl
    simp [hfi]
  · rintro ⟨c₀, hle, hbit⟩
    have hin : i < n := by unfold arcBit at hbit; split_ifs at hbit with h <;> simp_all
    have hc0n : c₀ < n := by unfold arcBit at hbit; split_ifs at hbit with h1 h2 <;> simp_all
    have hmem0 : (⟨i, hin⟩, ⟨c₀, hc0n⟩) ∈ A := by
      unfold arcBit at hbit; simp [hin, hc0n] at hbit; exact hbit
    have hex : ∃ c : Fin n, j ≤ c.val ∧ (⟨i, hin⟩, c) ∈ A := ⟨⟨c₀, hc0n⟩, hle, hmem0⟩
    have hfi : f i = some (n - 1 - c₀) := by
      simp only [f, hin, dite_true, hex, dite_true]
      have heq := hA.2.1 _ _ _ (Classical.choose_spec hex).2 hmem0
      simp [heq]
    refine ⟨n - 1 - c₀, by omega, by rw [hstep]; simp [hfi], ?_⟩
    intro hbitj
    have hjn : j < n := by unfold arcBit at hbitj; split_ifs at hbitj with h1 h2 <;> simp_all
    have hmemj : (⟨i, hin⟩, ⟨j, hjn⟩) ∈ A := by
      unfold arcBit at hbitj; simp [hin, hjn] at hbitj; exact hbitj
    have heq := congrArg Fin.val (hA.2.1 _ _ _ hmem0 hmemj)
    dsimp at heq; omega

lemma rkArcEList_addMax_of_col {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A)
    {i j : ℕ} (hj : j < n) (hex : ∃ r < i, arcBit n A r j = true) :
    ∃ r, ∃ _ : ydAddable (rkShape (rkRowInsAll (rkArcEList n A i (j + 1)))
        (rkRowInsAll_isTab (rkArcEList_nodup n A hA i (j + 1)))) r,
      rkRowInsAll (rkArcEList n A i j) =
        rkAddMax (rkRowInsAll (rkArcEList n A i (j + 1))) (n - 1 - j) r := by
  rcases (rkArcEList_step_col hA hj).2 hex with ⟨l₁, l₂, h1, h2⟩
  set e := n - 1 - j
  have hnd_all : (l₁ ++ [e] ++ l₂).Nodup := h2 ▸ rkArcEList_nodup n A hA i j
  have hnd1 : l₁.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hnd2 : l₂.Nodup := (List.nodup_append.mp hnd_all).2.1
  have hlt1 : ∀ x ∈ l₁, x < e := fun x hx => by
    have := rkArcEList_lt n A i (j + 1) (h1 ▸ List.mem_append_left _ hx); omega
  have hlt2 : ∀ x ∈ l₂, x < e := fun x hx => by
    have := rkArcEList_lt n A i (j + 1) (h1 ▸ List.mem_append_right _ hx); omega
  have hT1 := rkRowInsAll_isTab hnd1
  have hltT1 : rkAllLt (rkRowInsAll l₁) e := fun x hx =>
    hlt1 x ((rkRowInsAll_perm l₁).mem_iff.mp hx)
  have hdisj2 : ∀ x ∈ l₂, ¬ rkMem (rkRowInsAll l₁) x := by
    intro x hx hm
    have hx1 : x ∈ l₁ := (rkRowInsAll_perm l₁).mem_iff.mp hm
    exact (List.nodup_append.mp hnd_all).2.2 x (List.mem_append_left _ hx1) x hx rfl
  rcases rkRowInsFold_addMax hT1 hnd2 hdisj2 hltT1 hlt2 (Or.inl rfl) with ⟨r, ha, hfold⟩
  have htab_eq : rkRowInsAll (rkArcEList n A i (j + 1)) = l₂.foldl rkRowIns (rkRowInsAll l₁) := by
    unfold rkRowInsAll; rw [h1, List.foldl_append]
  have hres : rkRowInsAll (rkArcEList n A i j) =
      rkAddMax (rkRowInsAll (rkArcEList n A i (j + 1))) e r := by
    unfold rkRowInsAll
    rw [h2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change List.foldl rkRowIns (rkRowIns (rkRowInsAll l₁) e) l₂ = rkAddMax (rkRowInsAll (rkArcEList n A i (j + 1))) e r
    rw [rkRowIns_append_max_self hltT1, htab_eq]
    exact hfold
  refine ⟨r, ?_, hres⟩
  simpa [htab_eq] using ha

lemma rkFomin_eq_rsk_shape (n : ℕ) (A : Finset (Fin n × Fin n)) (hA : ValidArcs n A) :
    ∀ i j, j ≤ n →
      fwdGrid n A i j = rkShape (rkRowInsAll (rkArcEList n A i j))
        (rkRowInsAll_isTab (rkArcEList_nodup n A hA i j)) := by
  intro i
  induction i with
  | zero =>
    intro j _
    rw [fwdGrid_zero_left]
    apply yd_ext; intro k
    simp [rkArcEList, rkRowInsAll, ydRow_rkShape, rkLen, ydRow_empty]
  | succ i ihi =>
    have hdown : ∀ d,
        let j := n - d
        fwdGrid n A (i + 1) j = rkShape (rkRowInsAll (rkArcEList n A (i + 1) j))
          (rkRowInsAll_isTab (rkArcEList_nodup n A hA (i + 1) j)) := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        rw [fwdGrid_ge_right n A _ _ le_rfl]
        apply yd_ext; intro k
        have hemp : rkArcEList n A (i + 1) n = [] := by
          unfold rkArcEList
          apply List.filterMap_eq_nil_iff.mpr
          intro r _
          split_ifs with hr hex
          · rcases hex with ⟨c, hc, _⟩; omega
          · rfl
          · rfl
        simp [hemp, rkRowInsAll, ydRow_rkShape, rkLen, ydRow_empty]
      | succ d ihd =>
        by_cases hdn : d < n
        · set j := n - (d + 1)
          have hj_lt : j < n := by omega
          have hj_succ : j + 1 = n - d := by omega
          dsimp only
          change fwdGrid n A (i + 1) j = rkShape (rkRowInsAll (rkArcEList n A (i + 1) j)) _
          rw [fwdGrid_step n A i j hj_lt]
          have ha_eq := ihi (j + 1) (by omega)
          have hb_eq := ihi j (by omega)
          have hc_eq : fwdGrid n A (i + 1) (j + 1) =
              rkShape (rkRowInsAll (rkArcEList n A (i + 1) (j + 1)))
                (rkRowInsAll_isTab (rkArcEList_nodup n A hA (i + 1) (j + 1))) := by
            rw [hj_succ]; exact ihd
          set e := n - 1 - j
          by_cases hm : arcBit n A i j = true
          · rw [hm]
            rcases (rkArcEList_step_row hA (i := i) (j := j)).2 ⟨j, le_rfl, hm⟩ with ⟨x, _, hlist, hx_eq⟩
            have hxe : x = e := hx_eq hm
            subst hxe
            have hno_col : ¬ (∃ r < i, arcBit n A r j = true) := by
              rintro ⟨r, hr, hrb⟩; have := arcBit_unique_col n A hA hrb hm; omega
            have hcol_eq := (rkArcEList_step_col hA hj_lt).1 hno_col
            have hltT : rkAllLt (rkRowInsAll (rkArcEList n A i (j + 1))) e := fun y hy => by
              have := rkArcEList_lt n A i (j + 1) ((rkRowInsAll_perm _).mem_iff.mp hy); omega
            have hT_eq : rkRowInsAll (rkArcEList n A (i + 1) j) =
                rkAddMax (rkRowInsAll (rkArcEList n A i (j + 1))) e 0 := by
              unfold rkRowInsAll
              rw [hlist, hcol_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
              exact rkRowIns_append_max_self hltT
            simp only [fominFwd, ite_true, ha_eq]
            apply yd_ext; intro k
            rw [ydRow_ydAddBox, ydRow_rkShape, ydRow_rkShape, hT_eq,
                rkLen_addMax _ (rkRowInsAll_isTab (rkArcEList_nodup n A hA i (j + 1))) _ _ (Or.inl rfl) k]
          · have hmf : arcBit n A i j = false := by cases h : arcBit n A i j <;> simp_all
            rw [hmf]
            by_cases hcol : ∃ r < i, arcBit n A r j = true
            · by_cases hrow : ∃ c, j + 1 ≤ c ∧ arcBit n A i c = true
              · rcases rkArcEList_addMax_of_col hA hj_lt hcol with ⟨r₀, hr₀_add, hTb_eq⟩
                rcases (rkArcEList_step_row hA (i := i) (j := j + 1)).2 hrow with ⟨x, hxe, hlist_c, _⟩
                have hrow_j : ∃ c, j ≤ c ∧ arcBit n A i c = true := by
                  rcases hrow with ⟨c, hle, hb⟩; exact ⟨c, by omega, hb⟩
                rcases (rkArcEList_step_row hA (i := i) (j := j)).2 hrow_j with ⟨x', _, hlist_d, _⟩
                have hxx' : x' = x := by
                  rcases hrow with ⟨c₀, hc0, hbc0⟩
                  have hin : i < n := by unfold arcBit at hbc0; split_ifs at hbc0 with h <;> simp_all
                  have hc0n : c₀ < n := by unfold arcBit at hbc0; split_ifs at hbc0 with h1 h2 <;> simp_all
                  have hm0 : (⟨i, hin⟩, ⟨c₀, hc0n⟩) ∈ A := by
                    unfold arcBit at hbc0; simp [hin, hc0n] at hbc0; exact hbc0
                  have hget_last : ∀ k ≤ c₀, (rkArcEList n A (i + 1) k).getLast? = some (n - 1 - c₀) := by
                    intro k hk
                    unfold rkArcEList
                    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
                    have hex_k : ∃ c : Fin n, k ≤ c.val ∧ (⟨i, hin⟩, c) ∈ A := ⟨⟨c₀, hc0n⟩, hk, hm0⟩
                    simp only [hin, dite_true, hex_k, dite_true]
                    have heq_c := hA.2.1 _ _ _ (Classical.choose_spec hex_k).2 hm0
                    simp [heq_c]
                  have h1' := hget_last j (by omega)
                  have h2' := hget_last (j + 1) hc0
                  simp [hlist_d] at h1'
                  simp [hlist_c] at h2'
                  omega
                rw [hxx'] at hlist_d
                have hTa := rkRowInsAll_isTab (rkArcEList_nodup n A hA i (j + 1))
                have hltTa : rkAllLt (rkRowInsAll (rkArcEList n A i (j + 1))) e := fun y hy => by
                  have := rkArcEList_lt n A i (j + 1) ((rkRowInsAll_perm _).mem_iff.mp hy); omega
                have hTd_eq : rkRowInsAll (rkArcEList n A (i + 1) j) =
                    rkRowIns (rkAddMax (rkRowInsAll (rkArcEList n A i (j + 1))) e r₀) x := by
                  unfold rkRowInsAll
                  rw [hlist_d, List.foldl_append, List.foldl_cons, List.foldl_nil]
                  exact congrArg (fun T => rkRowIns T x) hTb_eq
                have hTc_eq : rkRowInsAll (rkArcEList n A (i + 1) (j + 1)) =
                    rkRowIns (rkRowInsAll (rkArcEList n A i (j + 1))) x := by
                  unfold rkRowInsAll
                  rw [hlist_c, List.foldl_append, List.foldl_cons, List.foldl_nil]
                rw [rkRowIns_addMax hTa hr₀_add hltTa (by omega : x < e)] at hTd_eq
                have hnot_x : ¬ rkMem (rkRowInsAll (rkArcEList n A i (j + 1))) x := by
                  intro hxm
                  have hmem_l : x ∈ rkArcEList n A i (j + 1) := (rkRowInsAll_perm _).mem_iff.mp hxm
                  have hnd_c : (rkArcEList n A i (j + 1) ++ [x]).Nodup :=
                    hlist_c ▸ rkArcEList_nodup n A hA (i + 1) (j + 1)
                  exact (List.nodup_append.mp hnd_c).2.2 x hmem_l x (by simp) rfl
                set a := rkShape (rkRowInsAll (rkArcEList n A i (j + 1))) hTa
                have hba_cov : ydIsCov a (rkShape (rkRowInsAll (rkArcEList n A i j))
                    (rkRowInsAll_isTab (rkArcEList_nodup n A hA i j))) := by
                  refine ⟨r₀, hr₀_add, ?_⟩
                  apply yd_ext; intro k
                  rw [ydRow_rkShape, hTb_eq, rkLen_addMax _ _ _ _ hr₀_add k, ydRow_ydAddBox, ydRow_rkShape]
                have hca_cov : ydIsCov a (rkShape (rkRowInsAll (rkArcEList n A (i + 1) (j + 1)))
                    (rkRowInsAll_isTab (rkArcEList_nodup n A hA (i + 1) (j + 1)))) := by
                  have h := rkRowIns_isCov hTa hnot_x
                  convert h using 2
                have hdiff_b : ydDiffRow a (rkShape (rkRowInsAll (rkArcEList n A i j))
                    (rkRowInsAll_isTab (rkArcEList_nodup n A hA i j))) = r₀ := by
                  apply ydDiffRow_eq_of_eq hr₀_add
                  apply yd_ext; intro k
                  rw [ydRow_rkShape, hTb_eq, rkLen_addMax _ _ _ _ hr₀_add k, ydRow_ydAddBox, ydRow_rkShape]
                have hb_ne_a : fwdGrid n A i j ≠ fwdGrid n A i (j + 1) := by
                  rw [hb_eq, ha_eq]; exact (ydIsCov_ne hba_cov).symm
                have hc_ne_a : fwdGrid n A (i + 1) (j + 1) ≠ fwdGrid n A i (j + 1) := by
                  rw [hc_eq, ha_eq]; exact (ydIsCov_ne hca_cov).symm
                simp only [fominFwd, Bool.false_eq_true, ite_false, hb_ne_a, hc_ne_a]
                have hdiff_c_iff : rkLen (rkRowIns (rkRowInsAll (rkArcEList n A i (j + 1))) x) r₀ =
                    rkLen (rkRowInsAll (rkArcEList n A i (j + 1))) r₀ + 1 ↔
                    fwdGrid n A i j = fwdGrid n A (i + 1) (j + 1) := by
                  rw [hb_eq, hc_eq]
                  constructor
                  · intro hinc
                    apply yd_ext; intro k
                    rw [ydRow_rkShape, hTb_eq, rkLen_addMax _ _ _ _ hr₀_add k, ydRow_rkShape, hTc_eq]
                    have hdk : ydDiffRow a (rkShape _ (rkRowIns_isTab hTa hnot_x)) = r₀ := by
                      by_contra hne
                      have h1 := ydRow_of_isCov (rkRowIns_isCov hTa hnot_x) r₀
                      simp only [ydRow_rkShape, a] at h1
                      split_ifs at h1 with hd
                      · exact hne hd.symm
                      · omega
                    have h1 := ydRow_of_isCov (rkRowIns_isCov hTa hnot_x) k
                    simp only [ydRow_rkShape, a, hdk] at h1
                    rw [h1]
                  · intro heq
                    have := congrArg (fun q => ydRow q r₀) heq
                    simp only [ydRow_rkShape, hTb_eq, rkLen_addMax _ _ _ _ hr₀_add r₀, ite_true, hTc_eq] at this
                    exact this.symm
                by_cases hbc : fwdGrid n A i j = fwdGrid n A (i + 1) (j + 1)
                · have hinc := hdiff_c_iff.mpr hbc
                  simp only [hinc, ite_true] at hTd_eq
                  simp only [ne_eq, hbc, not_true_eq_false, ite_false]
                  have hba_cov' : ydIsCov (fwdGrid n A i (j + 1)) (fwdGrid n A i j) := by
                    rwa [ha_eq, hb_eq]
                  have hba_cov'' : ydIsCov (fwdGrid n A i (j + 1)) (fwdGrid n A (i + 1) (j + 1)) :=
                    hbc ▸ hba_cov'
                  rw [dif_pos hba_cov'']
                  have hadd_succ : ydAddable (rkShape (rkRowInsAll (rkArcEList n A (i + 1) (j + 1)))
                      (rkRowInsAll_isTab (rkArcEList_nodup n A hA (i + 1) (j + 1)))) (r₀ + 1) := by
                    rw [← hc_eq, ← hbc, hb_eq, ← hdiff_b]
                    exact ydAddable_succ_of_isCov hba_cov
                  have hadd_r' : ydAddable (rkShape (rkRowIns (rkRowInsAll (rkArcEList n A i (j + 1))) x)
                      (rkRowIns_isTab hTa hnot_x)) (r₀ + 1) := by
                    convert hadd_succ using 2
                    exact hTc_eq.symm
                  apply yd_ext; intro k
                  rw [ydRow_ydAddBox, ydRow_rkShape, hTd_eq,
                      rkLen_addMax _ (rkRowIns_isTab hTa hnot_x) _ _ hadd_r' k]
                  have hdiff' : ydDiffRow (fwdGrid n A i (j + 1)) (fwdGrid n A i j) = r₀ := by
                    rw [ha_eq, hb_eq]; exact hdiff_b
                  rw [← hbc, hdiff', hbc, hc_eq, ydRow_rkShape, hTc_eq]
                · have hni : ¬ rkLen (rkRowIns (rkRowInsAll (rkArcEList n A i (j + 1))) x) r₀ =
                      rkLen (rkRowInsAll (rkArcEList n A i (j + 1))) r₀ + 1 :=
                    fun h => hbc (hdiff_c_iff.mp h)
                  simp only [hni, ite_false] at hTd_eq
                  simp only [ne_eq, hbc, not_false_eq_true, ite_true]
                  have hadd_r0 : ydAddable (rkShape (rkRowIns (rkRowInsAll (rkArcEList n A i (j + 1))) x)
                      (rkRowIns_isTab hTa hnot_x)) r₀ := by
                    cases hr₀_add with
                    | inl h0 => exact Or.inl h0
                    | inr hlt =>
                      right
                      rw [ydRow_rkShape, ydRow_rkShape] at hlt ⊢
                      have h1 := ydRow_of_isCov (rkRowIns_isCov hTa hnot_x) r₀
                      have h2 := ydRow_of_isCov (rkRowIns_isCov hTa hnot_x) (r₀ - 1)
                      simp only [ydRow_rkShape, a] at h1 h2
                      split_ifs at h1 with hd1
                      · exact absurd h1 hni
                      · split_ifs at h2 <;> omega
                  apply yd_ext; intro k
                  rw [ydRow_ydUnion, ydRow_rkShape, hTd_eq,
                      rkLen_addMax _ _ _ _ hadd_r0 k, hb_eq, hc_eq, ydRow_rkShape, ydRow_rkShape,
                      hTb_eq, rkLen_addMax _ _ _ _ hr₀_add k, hTc_eq]
                  have h1 := ydRow_of_isCov (rkRowIns_isCov hTa hnot_x) k
                  simp only [ydRow_rkShape, a] at h1
                  rw [h1]
                  by_cases hk : k = r₀
                  · subst hk; simp only [ite_true]; split_ifs at h1 <;> [exact absurd h1 hni; (simp only [Nat.max_def]; split_ifs <;> omega)]
                  · simp only [hk, ite_false]; split_ifs at h1 <;> (simp only [Nat.max_def]; split_ifs <;> omega)
              · have hno_row_j : ¬ (∃ c, j ≤ c ∧ arcBit n A i c = true) := by
                  rintro ⟨c, hle, hbc⟩
                  by_cases hcj : c = j
                  · subst hcj; simp [hmf] at hbc
                  · exact hrow ⟨c, by omega, hbc⟩
                have hc_eq_a : fwdGrid n A (i + 1) (j + 1) = fwdGrid n A i (j + 1) := by
                  rw [hc_eq, ha_eq]
                  have hlist_c := (rkArcEList_step_row hA (i := i) (j := j + 1)).1 hrow
                  apply yd_ext; intro k; simp [ydRow_rkShape, hlist_c]
                have hd_eq_b : rkShape (rkRowInsAll (rkArcEList n A (i + 1) j))
                    (rkRowInsAll_isTab (rkArcEList_nodup n A hA (i + 1) j)) =
                    fwdGrid n A i j := by
                  rw [hb_eq]
                  have hlist_d := (rkArcEList_step_row hA (i := i) (j := j)).1 hno_row_j
                  apply yd_ext; intro k; simp [ydRow_rkShape, hlist_d]
                simp only [fominFwd, Bool.false_eq_true, ite_false, hc_eq_a, hd_eq_b]
                split_ifs with h1 <;> [exact h1.symm; rfl]
            · have hb_eq_a : fwdGrid n A i j = fwdGrid n A i (j + 1) := by
                rw [hb_eq, ha_eq]
                have hlist_b := (rkArcEList_step_col hA hj_lt).1 hcol
                apply yd_ext; intro k; simp [ydRow_rkShape, hlist_b]
              have hno_col1 : ¬ (∃ r < i + 1, arcBit n A r j = true) := by
                rintro ⟨r, hr, hrb⟩
                by_cases hri : r = i
                · subst hri; simp [hmf] at hrb
                · exact hcol ⟨r, by omega, hrb⟩
              have hd_eq_c : rkShape (rkRowInsAll (rkArcEList n A (i + 1) j))
                  (rkRowInsAll_isTab (rkArcEList_nodup n A hA (i + 1) j)) =
                  fwdGrid n A (i + 1) (j + 1) := by
                rw [hc_eq]
                have hlist_d := (rkArcEList_step_col hA hj_lt).1 hno_col1
                apply yd_ext; intro k; simp [ydRow_rkShape, hlist_d]
              simp only [fominFwd, Bool.false_eq_true, ite_false, hb_eq_a, ite_true, hd_eq_c]
        · have heq : n - (d + 1) = n - d := by omega
          simpa [heq] using ihd
    intro j hjn
    have := hdown (n - j)
    rwa [show n - (n - j) = j by omega] at this

-- === MODULE: M06_RSKComm.lean ===
-- ============================================================
-- M06_RSKComm.lean: Row/col insertion commutativity & LDS = length
-- ============================================================

-- Helper: rkTabTrans of rkAddMax T e r equals rkAddMax (rkTabTrans T) e (rkLen T r)
lemma rkAddMax_trans {T : Tab} {e r : ℕ} (hT : rkIsTab T)
    (ha : ydAddable (rkShape T hT) r) (hlt : rkAllLt T e) :
    rkTabTrans (rkAddMax T e r) = rkAddMax (rkTabTrans T) e (rkLen T r) := by
  have hTt := rkTabTrans_isTab hT
  have hlt_t : rkAllLt (rkTabTrans T) e := fun x hx => hlt x ((rkTabTrans_mem_iff hT x).mp hx)
  set c := rkLen T r
  have ha_c : ydAddable (rkShape (rkTabTrans T) hTt) c := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      rw [ydRow_rkShape, ydRow_rkShape, rkTabTrans_len hT c, rkTabTrans_len hT (c - 1)]
      have h1 : ¬ r < ydRow (ydTrans (rkShape T hT)) c := by
        rw [ydRow_ydTrans_gt_iff, ydRow_rkShape]; exact lt_irrefl c
      have h2 : r < ydRow (ydTrans (rkShape T hT)) (c - 1) := by
        rw [ydRow_ydTrans_gt_iff, ydRow_rkShape]; omega
      omega
  have hA1 := rkAddMax_isTab T hT e r ha hlt
  have hA2 := rkTabTrans_isTab hA1
  have hB2 := rkAddMax_isTab (rkTabTrans T) hTt e c ha_c hlt_t
  have hsh_eq : rkShape (rkAddMax T e r) hA1 = ydAddBox (rkShape T hT) r ha :=
    rkShape_addMax T hT e r ha hlt
  have heq_trans : ydRow (ydTrans (rkShape T hT)) c = r := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have := (ydRow_ydTrans_gt_iff _ r c).mp hgt
      rw [ydRow_rkShape] at this; omega
    · by_cases hr0 : r = 0
      · omega
      · have hprev : r - 1 < ydRow (ydTrans (rkShape T hT)) c := by
          rw [ydRow_ydTrans_gt_iff, ydRow_rkShape]
          cases ha with
          | inl h0 => exact absurd h0 hr0
          | inr hlt' => rw [ydRow_rkShape, ydRow_rkShape] at hlt'; exact hlt'
        omega
  have hlen_eq : ∀ k, rkLen (rkTabTrans (rkAddMax T e r)) k = rkLen (rkAddMax (rkTabTrans T) e c) k := by
    intro k
    rw [rkTabTrans_len hA1 k, hsh_eq, rkLen_addMax _ hTt e c ha_c k, rkTabTrans_len hT k]
    by_cases hk : k = c
    · subst hk
      simp only [ite_true]
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hlt' := (ydRow_ydTrans_gt_iff _ (ydRow (ydTrans (rkShape T hT)) c + 1) c).mp hgt
        rw [ydRow_ydAddBox] at hlt'
        rw [heq_trans] at hlt'
        split_ifs at hlt' with h <;> try omega
        have hanti := ydRow_anti (rkShape T hT) (show r ≤ r + 1 by omega)
        change c < ydRow (rkShape T hT) (r + 1) at hlt'
        have hrc : ydRow (rkShape T hT) r = c := ydRow_rkShape T hT r
        omega
      · have hlt' : r < ydRow (ydTrans (ydAddBox (rkShape T hT) r ha)) c := by
          rw [ydRow_ydTrans_gt_iff, ydRow_ydAddBox]
          simp [ydRow_rkShape, c]
        rw [heq_trans]; omega
    · simp only [hk, ite_false]
      by_contra hne
      have hiff : ∀ i, i < ydRow (ydTrans (ydAddBox (rkShape T hT) r ha)) k ↔
          i < ydRow (ydTrans (rkShape T hT)) k := by
        intro i
        rw [ydRow_ydTrans_gt_iff, ydRow_ydTrans_gt_iff, ydRow_ydAddBox]
        split_ifs with hi
        · subst hi; rw [ydRow_rkShape]; change k < c + 1 ↔ k < c; omega
        · rfl
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact absurd ((hiff _).mpr hlt') (lt_irrefl _)
      · exact absurd ((hiff _).mp hgt') (lt_irrefl _)
  apply rkTab_ext hlen_eq _ hA2 hB2
  intro k i hi
  have hi_sh : k < rkLen (rkAddMax T e r) i := by
    have := hi; rw [rkTabTrans_len hA1 k, ydRow_ydTrans_gt_iff, ydRow_rkShape] at this; exact this
  rw [(rkTabTrans_get hA1 hi_sh).2, rkGet_addMax T hT e r ha i k hi_sh]
  rw [rkGet_addMax (rkTabTrans T) hTt e c ha_c k i (by rwa [← hlen_eq k])]
  rw [rkTabTrans_len hT c, heq_trans]
  by_cases hkc : k = c ∧ i = r
  · rcases hkc with ⟨rfl, rfl⟩; simp [c]
  · have hnot1 : ¬ (i = r ∧ k = rkLen T r) := fun h => hkc ⟨h.2, h.1⟩
    simp only [hnot1, hkc, ite_false]
    have hi_T : k < rkLen T i := by
      rw [rkLen_addMax T hT e r ha i] at hi_sh
      split_ifs at hi_sh with h
      · subst h; have hne : k ≠ c := fun hk => hkc ⟨hk, rfl⟩; omega
      · exact hi_sh
    exact (rkTabTrans_get hT hi_T).2.symm

lemma rkColIns_append_max_self {T : Tab} {e : ℕ} (hT : rkIsTab T) (hlt : rkAllLt T e) :
    rkColIns T e = rkAddMax T e T.length := by
  have hTt := rkTabTrans_isTab hT
  have hlt_t : rkAllLt (rkTabTrans T) e := fun x hx => hlt x ((rkTabTrans_mem_iff hT x).mp hx)
  unfold rkColIns
  rw [rkRowIns_append_max_self hlt_t]
  have h := rkAddMax_trans hTt (Or.inl rfl) hlt_t
  rw [rkTabTrans_invol hT] at h
  rw [h, rkTabTrans_len hT 0, ydTrans_head, show (rkShape T hT).val.length = T.length by simp [rkShape]]

lemma rkColIns_addMax_clean {T : Tab} {e r y : ℕ} (hT : rkIsTab T)
    (ha : ydAddable (rkShape T hT) r) (hlt : rkAllLt T e) (hy : y < e) (hnot : ¬ rkMem T y) :
    let c := rkLen T r
    let Ty := rkColIns T y
    let hTy := rkColIns_isTab hT hnot
    rkColIns (rkAddMax T e r) y =
      if ydRow (ydTrans (rkShape Ty hTy)) c = ydRow (ydTrans (rkShape T hT)) c + 1 then
        rkAddMax Ty e (ydRow (ydTrans (rkShape Ty hTy)) (c + 1))
      else
        rkAddMax Ty e (ydRow (ydTrans (rkShape Ty hTy)) c) := by
  intro c Ty hTy
  have hTt := rkTabTrans_isTab hT
  have hlt_t : rkAllLt (rkTabTrans T) e := fun x hx => hlt x ((rkTabTrans_mem_iff hT x).mp hx)
  have hnt : ¬ rkMem (rkTabTrans T) y := by rwa [rkTabTrans_mem_iff hT]
  have ha_c : ydAddable (rkShape (rkTabTrans T) hTt) c := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      rw [ydRow_rkShape, ydRow_rkShape, rkTabTrans_len hT c, rkTabTrans_len hT (c - 1)]
      have h1 : ¬ r < ydRow (ydTrans (rkShape T hT)) c := by
        rw [ydRow_ydTrans_gt_iff, ydRow_rkShape]; exact lt_irrefl c
      have h2 : r < ydRow (ydTrans (rkShape T hT)) (c - 1) := by
        rw [ydRow_ydTrans_gt_iff, ydRow_rkShape]; omega
      omega
  have htrans_ins : rkTabTrans Ty = rkRowIns (rkTabTrans T) y := by
    dsimp [Ty, rkColIns]
    exact rkTabTrans_invol (rkRowIns_isTab hTt hnt)
  have hTy_lt : rkAllLt Ty e := fun x hx => by
    rcases (rkColIns_mem_iff hT hnot x).mp hx with rfl | hxm
    · exact hy
    · exact hlt x hxm
  unfold rkColIns
  rw [rkAddMax_trans hT ha hlt, rkRowIns_addMax hTt ha_c hlt_t hy]
  have hcond : rkLen (rkRowIns (rkTabTrans T) y) c = rkLen (rkTabTrans T) c + 1 ↔
      ydRow (ydTrans (rkShape Ty hTy)) c = ydRow (ydTrans (rkShape T hT)) c + 1 := by
    rw [← htrans_ins, rkTabTrans_len hTy c, rkTabTrans_len hT c]
  have hTyt := rkTabTrans_isTab hTy
  have hlt_Tyt : rkAllLt (rkTabTrans Ty) e := fun x hx => hTy_lt x ((rkTabTrans_mem_iff hTy x).mp hx)
  simp only [hcond]
  split_ifs with hc
  · have hcov := rkRowIns_isCov hTt hnt
    have ha_c1 : ydAddable (rkShape (rkTabTrans Ty) hTyt) (c + 1) := by
      right
      rw [ydRow_rkShape, ydRow_rkShape, show c + 1 - 1 = c by omega, htrans_ins]
      have hlen_c : rkLen (rkRowIns (rkTabTrans T) y) c = rkLen (rkTabTrans T) c + 1 := hcond.mpr hc
      have hdk : ydDiffRow (rkShape (rkTabTrans T) hTt) (rkShape (rkRowIns (rkTabTrans T) y) (rkRowIns_isTab hTt hnt)) = c := by
        by_contra hne
        have h1 := ydRow_of_isCov hcov c
        simp only [ydRow_rkShape] at h1
        split_ifs at h1 with hd
        · exact hne hd.symm
        · omega
      have h1 := ydRow_of_isCov hcov (c + 1)
      simp only [ydRow_rkShape, hdk, show c + 1 ≠ c by omega, ite_false] at h1
      have hanti : rkLen (rkTabTrans T) (c + 1) ≤ rkLen (rkTabTrans T) c := rkLen_anti hTt (Nat.le_succ c)
      omega
    have h := rkAddMax_trans hTyt ha_c1 hlt_Tyt
    rw [rkTabTrans_invol hTy] at h
    rw [← htrans_ins, h, rkTabTrans_len hTy (c + 1)]
  · have hcov := rkRowIns_isCov hTt hnt
    have ha_c' : ydAddable (rkShape (rkTabTrans Ty) hTyt) c := by
      cases ha_c with
      | inl h0 => exact Or.inl h0
      | inr hlt' =>
        right
        rw [ydRow_rkShape, ydRow_rkShape] at hlt' ⊢
        rw [htrans_ins]
        have hne : rkLen (rkRowIns (rkTabTrans T) y) c ≠ rkLen (rkTabTrans T) c + 1 :=
          fun h => hc (hcond.mp h)
        have h1 := ydRow_of_isCov hcov c
        simp only [ydRow_rkShape] at h1
        have h2 := ydIsCov_le hcov (c - 1)
        simp only [ydRow_rkShape] at h2
        split_ifs at h1 with hd
        · exact absurd h1 hne
        · omega
    have h := rkAddMax_trans hTyt ha_c' hlt_Tyt
    rw [rkTabTrans_invol hTy] at h
    rw [← htrans_ins, h, rkTabTrans_len hTy c]

-- Every nonempty valid tableau has a unique maximum element M at an outer corner (r, c)
lemma rkExists_max_corner {T : Tab} (hT : rkIsTab T) (hne : T ≠ []) :
    ∃ T₀ : Tab, ∃ hT₀ : rkIsTab T₀, ∃ e r : ℕ,
      ∃ ha : ydAddable (rkShape T₀ hT₀) r,
      rkAllLt T₀ e ∧ T = rkAddMax T₀ e r ∧ T₀.flatten.length + 1 = T.flatten.length := by
  have hfl_ne : T.flatten ≠ [] := by
    cases T with
    | nil => exact absurd rfl hne
    | cons rw rs =>
      have := hT.1 rw (by simp)
      simp [List.flatten_cons, this]
  set e := T.flatten.maximum_of_length_pos (List.length_pos_of_ne_nil hfl_ne)
  have he_mem : e ∈ T.flatten := List.maximum_of_length_pos_mem _
  have he_ge : ∀ x ∈ T.flatten, x ≤ e := fun x hx => List.le_maximum_of_length_pos_of_mem hx _
  rcases (rkMem_iff_pos e).mp he_mem with ⟨r, c, hc, hget_e⟩
  have hr : r < T.length := by
    by_contra hge; have := (rkLen_eq_zero_iff hT r).mpr (Nat.le_of_not_lt hge); omega
  -- e is the LAST element of row r
  have hc_last : c + 1 = rkLen T r := by
    by_contra hne'
    have hlt := rkGet_lt_of_lt_len hT (show c < c + 1 by omega) (by omega : c + 1 < rkLen T r)
    rw [hget_e] at hlt
    have hm := (rkMem_iff_pos (rkGet T r (c + 1))).mpr ⟨r, c + 1, by omega, rfl⟩
    exact absurd (he_ge _ hm) (not_le_of_gt hlt)
  -- e is the LAST element of column c (so rkLen T (r+1) ≤ c)
  have hrem_r : rkLen T (r + 1) < rkLen T r := by
    by_contra hge; push Not at hge
    have hc_next : c < rkLen T (r + 1) := by omega
    have hlt := rkGet_col_lt hT (Nat.lt_succ_self r) hc_next
    rw [hget_e] at hlt
    have hm := (rkMem_iff_pos _).mpr ⟨r + 1, c, hc_next, rfl⟩
    exact absurd (he_ge _ hm) (not_le_of_gt hlt)
  -- Remove e from tail of row r
  let T₀ : Tab :=
    if T[r].length = 1 then T.eraseIdx r
    else T.set r (T[r].dropLast)
  have hlen0 : ∀ k, rkLen T₀ k = if k = r then rkLen T k - 1 else rkLen T k := by
    intro k
    dsimp [T₀]
    by_cases h1 : T[r].length = 1
    · have hr_len1 : rkLen T r = 1 := by simpa [rkLen, hr] using h1
      have hnext0 : ∀ j, r < j → rkLen T j = 0 := fun j hj => by
        have := rkLen_anti hT (show r + 1 ≤ j by omega); omega
      have hTlen : T.length = r + 1 := by
        by_contra hne'
        have := (rkLen_eq_zero_iff hT (r + 1)).mp (hnext0 (r + 1) (Nat.lt_succ_self r))
        omega
      simp only [h1, ite_true]
      by_cases hk : k = r
      · subst hk
        rw [rkLen, rkLen, List.getD_eq_default _ _ (by simp [List.length_eraseIdx, hTlen]),
            List.getD_eq_getElem _ _ hr]
        simp [h1]
      · simp only [hk, ite_false]
        by_cases hkt : k < r
        · have hlt_e : k < (T.eraseIdx r).length := by simp [List.length_eraseIdx, hTlen]; omega
          have hlt_T : k < T.length := by omega
          rw [rkLen, rkLen, List.getD_eq_getElem _ _ hlt_e, List.getD_eq_getElem _ _ hlt_T,
              List.getElem_eraseIdx_of_lt hlt_e hkt]
        · have h1' : (T.eraseIdx r).length ≤ k := by simp [List.length_eraseIdx, hTlen]; omega
          have h2' : T.length ≤ k := by omega
          rw [rkLen, rkLen, List.getD_eq_default _ _ h1', List.getD_eq_default _ _ h2']
    · simp only [h1, ite_false]
      by_cases hk : k = r
      · subst hk; simp [rkLen, hr, List.length_dropLast]
      · simp only [hk, ite_false]
        by_cases hkt : k < T.length
        · have hlt_s : k < (T.set r T[r].dropLast).length := by simpa using hkt
          rw [rkLen, rkLen, List.getD_eq_getElem _ _ hlt_s, List.getD_eq_getElem _ _ hkt,
              List.getElem_set_ne (Ne.symm hk)]
        · have hge_s : (T.set r T[r].dropLast).length ≤ k := by simpa using (Nat.le_of_not_lt hkt)
          rw [rkLen, rkLen, List.getD_eq_default _ _ hge_s, List.getD_eq_default _ _ (Nat.le_of_not_lt hkt)]
  have hget0 : ∀ k i, i < rkLen T₀ k → rkGet T₀ k i = rkGet T k i := by
    intro k i hi
    dsimp [T₀] at hi ⊢
    by_cases h1 : T[r].length = 1
    · have hr_len1 : rkLen T r = 1 := by simpa [rkLen, hr] using h1
      have hnext0 : rkLen T (r + 1) = 0 := by omega
      have hTlen : T.length = r + 1 := by
        by_contra hne'; have := (rkLen_eq_zero_iff hT (r + 1)).mp hnext0; omega
      have hkr : k < r := by
        by_contra hge
        have hz : rkLen T₀ k = 0 := by
          rw [hlen0 k]; split_ifs with hk'
          · rw [hk', hr_len1]
          · exact (rkLen_eq_zero_iff hT k).mpr (by omega)
        have hlt_len : i < rkLen T₀ k := by simpa [T₀, h1] using hi
        omega
      have hlt_e : k < (T.eraseIdx r).length := by simp [List.length_eraseIdx, hTlen]; omega
      have hlt_T : k < T.length := by omega
      simp only [h1, ite_true, rkGet, List.getD_eq_getElem _ _ hlt_e, List.getD_eq_getElem _ _ hlt_T,
                 List.getElem_eraseIdx_of_lt hlt_e hkr]
    · simp only [h1, ite_false] at hi ⊢
      by_cases hk : k = r
      · subst hk
        have hil : i < T[k].length - 1 := by
          have hlen_r := hlen0 k; rw [if_pos rfl] at hlen_r
          have hlen_k : rkLen T k = T[k].length := by simp [rkLen, hr]
          have hlt_i : i < rkLen T₀ k := by simpa [T₀, h1] using hi
          omega
        have hlt_s : k < (T.set k T[k].dropLast).length := by simpa using hr
        have hil_d : i < T[k].dropLast.length := by rw [List.length_dropLast]; exact hil
        simp only [rkGet, List.getD_eq_getElem _ _ hlt_s, List.getD_eq_getElem _ _ hr,
                   List.getElem_set_self, List.getD_eq_getElem _ _ hil_d,
                   List.getD_eq_getElem _ _ (show i < T[k].length by omega), List.getElem_dropLast]
      · have hkt : k < T.length := by
          by_contra hge; have h0 := hlen0 k; rw [if_neg hk] at h0
          have := (rkLen_eq_zero_iff hT k).mpr (Nat.le_of_not_lt hge)
          have hlt_len : i < rkLen T₀ k := by simpa [T₀, h1] using hi
          omega
        have hlt_s : k < (T.set r T[r].dropLast).length := by simpa using hkt
        simp only [rkGet, List.getD_eq_getElem _ _ hlt_s, List.getD_eq_getElem _ _ hkt,
                   List.getElem_set_ne (Ne.symm hk)]
  have hT₀ : rkIsTab T₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro row hrow
      dsimp [T₀] at hrow
      split_ifs at hrow with h1
      · exact hT.1 row (List.mem_of_mem_eraseIdx hrow)
      · rcases List.mem_or_eq_of_mem_set hrow with hm | rfl
        · exact hT.1 row hm
        · intro heq; have := congrArg List.length heq
          simp [List.length_dropLast] at this
          have := List.length_pos_of_ne_nil (hT.1 T[r] (List.getElem_mem hr))
          omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < T₀.length := by simpa using hi
      have hj' : j < T₀.length := by simpa using hj
      rw [show (T₀.map List.length)[i] = rkLen T₀ i by simp [rkLen, hi'],
          show (T₀.map List.length)[j] = rkLen T₀ j by simp [rkLen, hj'],
          hlen0 i, hlen0 j]
      by_cases hi_r : i = r <;> by_cases hj_r : j = r <;> simp only [hi_r, hj_r, ite_true, ite_false]
      · omega
      · subst hi_r; have := rkLen_anti hT (show i + 1 ≤ j by omega); omega
      · subst hj_r; have := rkLen_anti hT (le_of_lt hij); omega
      · exact rkLen_anti hT (le_of_lt hij)
    · intro row hrow
      dsimp [T₀] at hrow
      split_ifs at hrow with h1
      · exact hT.2.2.1 row (List.mem_of_mem_eraseIdx hrow)
      · rcases List.mem_or_eq_of_mem_set hrow with hm | rfl
        · exact hT.2.2.1 row hm
        · exact (hT.2.2.1 _ (List.getElem_mem hr)).sublist (List.dropLast_sublist _)
    · intro k i hk hi
      have hi_prev : i < rkLen T₀ k := by
        have hle : rkLen T₀ (k + 1) ≤ rkLen T₀ k := by
          rw [hlen0 k, hlen0 (k + 1)]
          by_cases hk_r : k = r <;> by_cases hk1_r : k + 1 = r <;> simp only [hk_r, hk1_r, ite_true, ite_false]
          · omega
          · subst hk_r; simp only [show k + 1 ≠ k by omega, ite_false]; omega
          · subst hk1_r; have hanti : rkLen T (k + 1) ≤ rkLen T k := rkLen_anti hT (Nat.le_succ k); omega
          · exact rkLen_anti hT (Nat.le_succ k)
        omega
      rw [hget0 k i hi_prev, hget0 (k + 1) i hi]
      have hi_T : i < rkLen T (k + 1) := by rw [hlen0 (k + 1)] at hi; split_ifs at hi <;> omega
      exact hT.2.2.2.1 k i (by
        by_contra hge; have := (rkLen_eq_zero_iff hT (k + 1)).mpr (Nat.le_of_not_lt hge); omega) hi_T
    · have hsub : T₀.flatten.Sublist T.flatten := by
        dsimp [T₀]
        split_ifs with h1
        · have hsplit : T = T.take r ++ [T[r]] ++ T.drop (r + 1) := by
            conv_lhs => rw [← List.take_append_drop r T]
            rw [List.drop_eq_getElem_cons hr, List.append_assoc]; rfl
          have he : T.eraseIdx r = T.take r ++ T.drop (r + 1) := List.eraseIdx_eq_take_drop_succ T r
          rw [he]; conv_rhs => rw [hsplit]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
          exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
        · have hsplit : T = T.take r ++ [T[r]] ++ T.drop (r + 1) := by
            conv_lhs => rw [← List.take_append_drop r T]
            rw [List.drop_eq_getElem_cons hr, List.append_assoc]; rfl
          have hs : T.set r T[r].dropLast = T.take r ++ [T[r].dropLast] ++ T.drop (r + 1) := by
            rw [List.set_eq_take_append_cons_drop, ite_eq_left hr]; simp [List.append_assoc]
          rw [hs]; conv_rhs => rw [hsplit]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          exact ((List.Sublist.refl _).append (List.dropLast_sublist _)).append (List.Sublist.refl _)
      exact hT.2.2.2.2.sublist hsub
  have ha0 : ydAddable (rkShape T₀ hT₀) r := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      rw [ydRow_rkShape, ydRow_rkShape, hlen0 r, hlen0 (r - 1)]
      simp only [ite_true, show r - 1 ≠ r by omega, ite_false]
      have := rkLen_anti hT (Nat.sub_le r 1)
      omega
  have hT_eq : T = rkAddMax T₀ e r := by
    have hlt0 : rkAllLt T₀ e := by
      intro x hx
      rcases (rkMem_iff_pos x).mp hx with ⟨k, i, hi, rfl⟩
      rw [hget0 k i hi]
      have hi_T : i < rkLen T k := by rw [hlen0 k] at hi; split_ifs at hi <;> omega
      have hne_pos : ¬ (k = r ∧ i = c) := by
        rintro ⟨rfl, rfl⟩
        rw [hlen0 k] at hi; simp only [ite_true] at hi; omega
      have hle : rkGet T k i ≤ e := he_ge _ ((rkMem_iff_pos _).mpr ⟨k, i, hi_T, rfl⟩)
      refine lt_of_le_of_ne hle ?_
      intro heq
      rw [← hget_e] at heq
      -- Uniqueness by Nodup
      have hpos_inj : ∀ a b c' d, b < rkLen T a → d < rkLen T c' →
          rkGet T a b = rkGet T c' d → a = c' ∧ b = d := by
        intro a b c' d hb hd h
        have ha' : a < T.length := by
          by_contra hg; have := (rkLen_eq_zero_iff hT a).mpr (Nat.le_of_not_lt hg); omega
        have hc' : c' < T.length := by
          by_contra hg; have := (rkLen_eq_zero_iff hT c').mpr (Nat.le_of_not_lt hg); omega
        have hb' : b < T[a].length := by simpa [rkLen, ha'] using hb
        have hd' : d < T[c'].length := by simpa [rkLen, hc'] using hd
        have heq_row : a = c' := by
          by_contra hne
          have hpair : T.Pairwise List.Disjoint := (List.nodup_flatten.mp hT.2.2.2.2).2
          have hval : T[a][b] = T[c'][d] := by simpa [rkGet, ha', hc', hb', hd'] using h
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hpair a c' ha' hc' hlt
              (List.getElem_mem hb') (hval ▸ List.getElem_mem hd')
          · exact List.pairwise_iff_getElem.mp hpair c' a hc' ha' hgt
              (List.getElem_mem hd') (hval.symm ▸ List.getElem_mem hb')
        subst heq_row
        have hval : T[a][b] = T[a][d] := by simpa [rkGet, ha', hb', hd'] using h
        have hpw := List.pairwise_iff_getElem.mp (hT.2.2.1 _ (List.getElem_mem ha'))
        refine ⟨rfl, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (lt_irrefl _) (hval ▸ hpw b d hb' hd' hlt)
        · exact (lt_irrefl _) (hval.symm ▸ hpw d b hd' hb' hgt)
      exact hne_pos (hpos_inj k i r c hi_T hc heq)
    have hA := rkAddMax_isTab T₀ hT₀ e r ha0 hlt0
    apply rkTab_ext _ _ hT hA
    · intro k; rw [rkLen_addMax T₀ hT₀ e r ha0 k, hlen0 k]
      split_ifs with hk
      · subst hk; omega
      · rfl
    · intro k i hi
      have hi_add : i < rkLen (rkAddMax T₀ e r) k := by
        rw [rkLen_addMax T₀ hT₀ e r ha0 k, hlen0 k]
        split_ifs with hk
        · subst hk; omega
        · exact hi
      rw [rkGet_addMax T₀ hT₀ e r ha0 k i hi_add]
      have hlen_r0 : rkLen T₀ r = c := by rw [hlen0 r]; simp; omega
      rw [hlen_r0]
      split_ifs with hkc
      · rcases hkc with ⟨rfl, rfl⟩; exact hget_e
      · have hi0 : i < rkLen T₀ k := by
          rw [hlen0 k]
          split_ifs with hk
          · subst hk; have : i ≠ c := fun h => hkc ⟨rfl, h⟩; omega
          · exact hi
        exact (hget0 k i hi0).symm
  have hlt0 : rkAllLt T₀ e := by
    intro x hx
    rcases (rkMem_iff_pos x).mp hx with ⟨k, i, hi, rfl⟩
    rw [hget0 k i hi]
    have hi_T : i < rkLen T k := by rw [hlen0 k] at hi; split_ifs at hi <;> omega
    have hne_pos : ¬ (k = r ∧ i = c) := by
      rintro ⟨rfl, rfl⟩; rw [hlen0 k] at hi; simp only [ite_true] at hi; omega
    have hle : rkGet T k i ≤ e := he_ge _ ((rkMem_iff_pos _).mpr ⟨k, i, hi_T, rfl⟩)
    refine lt_of_le_of_ne hle ?_
    intro heq; rw [← hget_e] at heq
    have ha' : k < T.length := by
      by_contra hg; have := (rkLen_eq_zero_iff hT k).mpr (Nat.le_of_not_lt hg); omega
    have hb' : i < T[k].length := by simpa [rkLen, ha'] using hi_T
    have hd' : c < T[r].length := by simpa [rkLen, hr] using hc
    have hpair : T.Pairwise List.Disjoint := (List.nodup_flatten.mp hT.2.2.2.2).2
    have hval : T[k][i] = T[r][c] := by simpa [rkGet, ha', hr, hb', hd'] using heq
    by_cases hkr : k = r
    · subst hkr
      have hpw := List.pairwise_iff_getElem.mp (hT.2.2.1 _ (List.getElem_mem hr))
      have hci : i ≠ c := fun h => hne_pos ⟨rfl, h⟩
      rcases lt_or_gt_of_ne hci with hlt | hgt
      · exact (lt_irrefl _) (hval ▸ hpw i c hb' hd' hlt)
      · exact (lt_irrefl _) (hval.symm ▸ hpw c i hd' hb' hgt)
    · rcases lt_or_gt_of_ne hkr with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpair k r ha' hr hlt
          (List.getElem_mem hb') (hval ▸ List.getElem_mem hd')
      · exact List.pairwise_iff_getElem.mp hpair r k hr ha' hgt
          (List.getElem_mem hd') (hval.symm ▸ List.getElem_mem hb')
  have hlen_fl : T₀.flatten.length + 1 = T.flatten.length := by
    have hp : T.flatten.Perm (e :: T₀.flatten) := by
      have : ∀ (U : Tab), (rkAddMax U e r).flatten.Perm (e :: U.flatten) := by
        intro U
        unfold rkAddMax
        split_ifs with hru
        · have hsp : U = U.take r ++ [U[r]] ++ U.drop (r + 1) := by
            conv_lhs => rw [← List.take_append_drop r U]
            rw [List.drop_eq_getElem_cons hru, List.append_assoc]; rfl
          have hs : U.set r (U[r] ++ [e]) = U.take r ++ [U[r] ++ [e]] ++ U.drop (r + 1) := by
            rw [List.set_eq_take_append_cons_drop, ite_eq_left hru]; simp [List.append_assoc]
          rw [hs]; conv_rhs => rw [hsp]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          have h1 : (U.take r).flatten ++ (U[r] ++ [e]) ++ (U.drop (r + 1)).flatten =
              ((U.take r).flatten ++ U[r]) ++ ([e] ++ (U.drop (r + 1)).flatten) := by simp [List.append_assoc]
          rw [h1]
          exact List.perm_append_comm.trans
            (by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Perm.cons e (List.perm_append_comm.trans (by simp [List.append_assoc])))
        · rw [List.flatten_append]; simp [List.perm_append_singleton]
      rw [hT_eq]; exact this T₀
    have := hp.length_eq
    simp only [List.length_cons] at this; exact this.symm
  exact ⟨T₀, hT₀, e, r, ha0, hlt0, hT_eq, hlen_fl⟩

-- === MODULE: M07a_CommHelper.lean ===
-- ============================================================
-- M07a_CommHelper.lean: Added-box specs & column-increment lemma
-- ============================================================

noncomputable def rkDiffBox (a b : YD) : ℕ × ℕ :=
  (ydDiffRow a b, ydRow a (ydDiffRow a b))

lemma rkColIns_isCov' {T : Tab} {y : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T y) :
    ydIsCov (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hnot)) := by
  have hTt := rkTabTrans_isTab hT
  have hnt : ¬ rkMem (rkTabTrans T) y := by rwa [rkTabTrans_mem_iff hT]
  have hcov := ydIsCov_trans (rkRowIns_isCov hTt hnt)
  rw [rkShape_tabTrans hT, ydTrans_invol] at hcov
  have hsh : ydTrans (rkShape (rkRowIns (rkTabTrans T) y) (rkRowIns_isTab hTt hnt)) =
      rkShape (rkColIns T y) (rkColIns_isTab hT hnot) := by
    rw [← rkShape_tabTrans (rkRowIns_isTab hTt hnt)]; rfl
  rwa [hsh] at hcov

lemma rkPos_inj {T : Tab} (hT : rkIsTab T) {r₁ c₁ r₂ c₂ : ℕ}
    (h1 : c₁ < rkLen T r₁) (h2 : c₂ < rkLen T r₂)
    (heq : rkGet T r₁ c₁ = rkGet T r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hr1 : r₁ < T.length := by
    by_contra hg; have := (rkLen_eq_zero_iff hT r₁).mpr (Nat.le_of_not_lt hg); omega
  have hr2 : r₂ < T.length := by
    by_contra hg; have := (rkLen_eq_zero_iff hT r₂).mpr (Nat.le_of_not_lt hg); omega
  have hc1 : c₁ < T[r₁].length := by rw [rkLen, List.getD_eq_getElem _ _ hr1] at h1; exact h1
  have hc2 : c₂ < T[r₂].length := by rw [rkLen, List.getD_eq_getElem _ _ hr2] at h2; exact h2
  have hval : T[r₁][c₁] = T[r₂][c₂] := by
    unfold rkGet at heq
    rwa [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr2,
         List.getD_eq_getElem _ _ hc1, List.getD_eq_getElem _ _ hc2] at heq
  have hrow_eq : r₁ = r₂ := by
    by_contra hne
    have hpair : T.Pairwise List.Disjoint := (List.nodup_flatten.mp hT.2.2.2.2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpair r₁ r₂ hr1 hr2 hlt
        (List.getElem_mem hc1) (hval ▸ List.getElem_mem hc2)
    · exact List.pairwise_iff_getElem.mp hpair r₂ r₁ hr2 hr1 hgt
        (List.getElem_mem hc2) (hval.symm ▸ List.getElem_mem hc1)
  subst hrow_eq
  refine ⟨rfl, ?_⟩
  have hpw := List.pairwise_iff_getElem.mp (hT.2.2.1 _ (List.getElem_mem hr1))
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hval ▸ hpw c₁ c₂ hc1 hc2 hlt) (lt_irrefl _)
  · exact absurd (hval.symm ▸ hpw c₂ c₁ hc2 hc1 hgt) (lt_irrefl _)

lemma rkCol_inc_iff {u v : YD} (huv : ydIsCov u v) (k : ℕ) :
    ydRow (ydTrans v) k = ydRow (ydTrans u) k + 1 ↔ ydRow u (ydDiffRow u v) = k := by
  set r := ydDiffRow u v
  set c := ydRow u r
  have hval_c : ydRow (ydTrans u) c = r := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      exact absurd ((ydRow_ydTrans_gt_iff u r c).mp hgt) (lt_irrefl _)
    · by_cases hz : r = 0
      · omega
      · have hprev : r - 1 < ydRow (ydTrans u) c := by
          rw [ydRow_ydTrans_gt_iff]
          rcases ydDiffRow_spec huv with ⟨had, _⟩
          cases had with
          | inl h0 => exact absurd h0 hz
          | inr hlt' => exact hlt'
        omega
  have hval_v_c : ydRow (ydTrans v) c = r + 1 := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hlt' := (ydRow_ydTrans_gt_iff v (r + 1) c).mp hgt
      rw [ydRow_of_isCov huv, if_neg (by omega)] at hlt'
      have hanti : ydRow u (r + 1) ≤ ydRow u r := ydRow_anti u (Nat.le_succ r); omega
    · have hlt' : r < ydRow (ydTrans v) c := by
        rw [ydRow_ydTrans_gt_iff, ydRow_of_isCov huv, if_pos rfl]; omega
      omega
  have hval_ne : ∀ j, j ≠ c → ydRow (ydTrans v) j = ydRow (ydTrans u) j := by
    intro j hj
    have hiff : ∀ i, i < ydRow (ydTrans v) j ↔ i < ydRow (ydTrans u) j := by
      intro i
      rw [ydRow_ydTrans_gt_iff, ydRow_ydTrans_gt_iff, ydRow_of_isCov huv i]
      split_ifs with hir
      · subst hir; change j < c + 1 ↔ j < c; omega
      · rfl
    by_cases heq : ydRow (ydTrans v) j = ydRow (ydTrans u) j
    · exact heq
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
      · exact absurd ((hiff _).mp hgt) (lt_irrefl _)
  constructor
  · intro hinc
    by_contra hne
    have := hval_ne k (Ne.symm hne)
    omega
  · intro heq
    subst heq
    rw [hval_c, hval_v_c]

lemma rkDiffBox_trans {u v : YD} (huv : ydIsCov u v) :
    rkDiffBox (ydTrans u) (ydTrans v) = (rkDiffBox u v).swap := by
  set r := ydDiffRow u v
  set c := ydRow u r
  have hval_c : ydRow (ydTrans u) c = r := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      exact absurd ((ydRow_ydTrans_gt_iff u r c).mp hgt) (lt_irrefl _)
    · by_cases hz : r = 0
      · omega
      · have hprev : r - 1 < ydRow (ydTrans u) c := by
          rw [ydRow_ydTrans_gt_iff]
          rcases ydDiffRow_spec huv with ⟨had, _⟩
          cases had with
          | inl h0 => exact absurd h0 hz
          | inr hlt' => exact hlt'
        omega
  have hdiff_t : ydDiffRow (ydTrans u) (ydTrans v) = c := by
    have hinc := (rkCol_inc_iff huv c).mpr rfl
    by_contra hne
    have := ydRow_of_isCov (ydIsCov_trans huv) c
    rw [if_neg (Ne.symm hne)] at this
    omega
  simp [rkDiffBox, hdiff_t, hval_c, r, c]

-- Every value placed by rkRowIns into a new box (r, c) either equals x (at r=0) or came from row r-1
-- and is strictly greater than T[r][c-1] (when c > 0).
lemma rkRowIns_added_spec {T : Tab} {x : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T x) :
    let r := ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hnot))
    let c := rkLen T r
    let v := rkGet (rkRowIns T x) r c
    (r = 0 ∧ v = x) ∨
    (0 < r ∧ (∃ c' < rkLen T (r - 1), rkGet T (r - 1) c' = v) ∧
      (0 < c → rkGet T r (c - 1) < v)) := by
  induction T generalizing x with
  | nil =>
    have hadd0 : ydAddable (rkShape [] hT) 0 := Or.inl rfl
    have hr0 : ydDiffRow (rkShape [] hT) (rkShape (rkRowIns [] x) (rkRowIns_isTab hT hnot)) = 0 :=
      ydDiffRow_eq_of_eq hadd0 (by
        apply yd_ext; intro k
        rw [ydRow_ydAddBox (rkShape [] hT) 0 hadd0 k]
        cases k <;> simp [ydRow_rkShape, rkRowIns, rkLen])
    left; exact ⟨hr0, by change rkGet [[x]] (ydDiffRow _ _) _ = x; rw [hr0]; rfl⟩
  | cons row rest ih =>
    have hrest := rkIsTab_tail hT
    have hrow_pw : row.Pairwise (· < ·) := hT.2.2.1 row (by simp)
    have hx_row : x ∉ row := fun h => hnot (by rw [rkMem, List.flatten_cons]; exact List.mem_append_left _ h)
    have hnd := List.nodup_append.mp (by simpa [List.flatten_cons] using hT.2.2.2.2)
    have hrow_ins_eq : rkRowIns (row :: rest) x =
        match rkBump row x with
        | (row', none) => row' :: rest
        | (row', some b) => row' :: rkRowIns rest b := rfl
    cases hb : rkBump row x with
    | mk row' b =>
      have hlen_b := rkBump_length row x; rw [hb] at hlen_b
      cases b with
      | none =>
        simp only [Option.isNone_none, ite_true] at hlen_b
        have hfst : row' = row ++ [x] := by
          have := rkBump_fst_eq_append_of_none (by rw [hb]); simpa [hb] using this
        have hadd0 : ydAddable (rkShape (row :: rest) hT) 0 := Or.inl rfl
        have hr0 : ydDiffRow (rkShape (row :: rest) hT)
            (rkShape (rkRowIns (row :: rest) x) (rkRowIns_isTab hT hnot)) = 0 := by
          apply ydDiffRow_eq_of_eq hadd0
          apply yd_ext; intro k
          rw [ydRow_ydAddBox (rkShape (row :: rest) hT) 0 hadd0 k, ydRow_rkShape, hrow_ins_eq, hb]
          cases k <;> simp [ydRow_rkShape, rkLen, hlen_b]
        left
        refine ⟨hr0, ?_⟩
        rw [hr0, hrow_ins_eq, hb]
        change ((row' :: rest).getD 0 []).getD ((row :: rest).getD 0 []).length 0 = x
        simp [hfst]
      | some w =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hlen_b
        have hw_row : w ∈ row := rkBump_mem_bumped (by rw [hb])
        have hw_rest : ¬ rkMem rest w := fun h => hnd.2.2 w hw_row w h rfl
        have hih := ih hrest hw_rest
        set r' := ydDiffRow (rkShape rest hrest) (rkShape (rkRowIns rest w) (rkRowIns_isTab hrest hw_rest))
        have hr_eq : ydDiffRow (rkShape (row :: rest) hT)
            (rkShape (rkRowIns (row :: rest) x) (rkRowIns_isTab hT hnot)) = r' + 1 := by
          have hcov_r := rkRowIns_isCov hrest hw_rest
          have hadd : ydAddable (rkShape (row :: rest) hT) (r' + 1) := by
            rcases ydDiffRow_spec hcov_r with ⟨ha', _⟩
            cases ha' with
            | inl h0 =>
              have h0' : r' = 0 := h0
              right; rw [ydRow_rkShape, ydRow_rkShape, h0']
              simp only [Nat.add_sub_cancel, rkLen, List.getD_cons_zero]
              have hinc := ydRow_of_isCov hcov_r 0
              rw [if_pos h0'.symm, ydRow_rkShape, ydRow_rkShape] at hinc
              cases rest with
              | nil => simp [List.length_pos_of_ne_nil (hT.1 row (by simp))]
              | cons r2 rest2 =>
                have hr2_le := (List.pairwise_cons.mp hT.2.1).1 r2.length (by simp)
                by_contra hge; push Not at hge
                have hreq : r2.length = row.length := by simp at hge; omega
                have hri : rkRowIns (r2 :: rest2) w =
                    match rkBump r2 w with
                    | (r2', none) => r2' :: rest2
                    | (r2', some b2) => r2' :: rkRowIns rest2 b2 := rfl
                rw [hri] at hinc
                cases hb2 : rkBump r2 w with
                | mk r2' b2 =>
                  have hl2 := rkBump_length r2 w; rw [hb2] at hl2
                  cases b2 with
                  | some _ =>
                    simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hl2
                    simp [rkLen, hb2, hl2] at hinc
                  | none =>
                    rcases rkBump_index_spec hrow_pw hx_row with ⟨p₁, hp1lt, _, _, _, _, hp1s⟩
                    rw [hb] at hp1lt; simp only [hlen_b] at hp1lt
                    have hwp1 : w = row.getD p₁ 0 := by
                      rcases hp1s with hs | hn
                      · rw [hb] at hs; exact Option.some.inj hs
                      · rw [hb] at hn; cases hn
                    have hcol_p1 : row.getD p₁ 0 < r2.getD p₁ 0 := by
                      have := hT.2.2.2.1 0 p₁ (by simp) (by simpa [rkLen, hreq] using hp1lt)
                      simpa [rkGet] using this
                    have hnone2 := rkBump_isNone_iff.mp (show (rkBump r2 w).2 = none by rw [hb2])
                    have hr2_mem : r2.getD p₁ 0 ∈ r2 := by
                      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
                    have := hnone2 _ hr2_mem; omega
            | inr hlt' =>
              right; rw [ydRow_rkShape, ydRow_rkShape] at hlt' ⊢
              simp only [Nat.add_sub_cancel]
              change rkLen rest r' < rkLen rest (r' - 1) at hlt'
              cases hrr : r' with
              | zero => simp [hrr] at hlt'
              | succ r'' =>
                rw [hrr] at hlt'
                change rkLen rest (r'' + 1) < rkLen rest r'' at hlt'
                exact hlt'
          apply ydDiffRow_eq_of_eq hadd
          apply yd_ext; intro k
          rw [ydRow_ydAddBox, ydRow_rkShape, hrow_ins_eq, hb]
          cases k with
          | zero => simp [ydRow_rkShape, rkLen, hlen_b]
          | succ k' =>
            have := ydRow_of_isCov hcov_r k'
            simpa [ydRow_rkShape, ydRow_ydAddBox, rkLen] using this
        right
        refine ⟨by rw [hr_eq]; omega, ?_, ?_⟩
        · rw [hr_eq, hrow_ins_eq, hb]
          simp only [Nat.add_sub_cancel]
          rcases hih with ⟨hr'0, hvw⟩ | ⟨hr'pos, ⟨c', hc', hgc⟩, _⟩
          · rcases List.getElem_of_mem hw_row with ⟨c', hc', rfl⟩
            refine ⟨c', by rw [hr'0]; simpa [rkLen] using hc', ?_⟩
            rw [hr'0] at hvw ⊢
            simpa [rkGet, rkLen, hc'] using hvw.symm
          · refine ⟨c', ?_, ?_⟩
            · rw [show (row :: rest) = row :: rest from rfl]
              have : rkLen (row :: rest) r' = rkLen rest (r' - 1) := by
                cases hrr : r' with
                | zero => omega
                | succ r'' => simp [rkLen]
              rwa [this]
            · have h1 : rkGet (row :: rest) r' c' = rkGet rest (r' - 1) c' := by
                cases hrr : r' with
                | zero => omega
                | succ r'' => simp [rkGet]
              rw [h1]; exact hgc
        · intro hc_pos
          rw [hr_eq, hrow_ins_eq, hb]
          rcases hih with ⟨hr'0, hvw⟩ | ⟨hr'pos, _, hgt_prev⟩
          · rw [hr_eq, hr'0] at hc_pos
            rw [hr'0] at hvw ⊢
            have hnone_r0 : ∀ a ∈ rest.getD 0 [], a ≤ w := by
              cases rest with
              | nil => simp [rkLen] at hc_pos
              | cons r2 rest2 =>
                have hri : rkRowIns (r2 :: rest2) w =
                    match rkBump r2 w with
                    | (r2', none) => r2' :: rest2
                    | (r2', some b2) => r2' :: rkRowIns rest2 b2 := rfl
                have hinc := ydRow_of_isCov (rkRowIns_isCov hrest hw_rest) 0
                rw [if_pos hr'0.symm, ydRow_rkShape, ydRow_rkShape, hri] at hinc
                cases hb2 : rkBump r2 w with
                | mk r2' b2 =>
                  have hl2 := rkBump_length r2 w; rw [hb2] at hl2
                  cases b2 with
                  | none => exact rkBump_isNone_iff.mp (show (rkBump r2 w).2 = none by rw [hb2])
                  | some _ =>
                    simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hl2
                    simp [rkLen, hb2, hl2] at hinc
            have hmem_p : rkGet (row :: rest) 1 (rkLen (row :: rest) 1 - 1) ∈ rest.getD 0 [] := by
              change ((rest.getD 0 []).getD ((rest.getD 0 []).length - 1) 0) ∈ rest.getD 0 []
              have hrest_pos : 0 < rest.length := by
                cases rest with | nil => simp [rkLen] at hc_pos | cons _ _ => simp
              have hlen_pos : 0 < rest[0].length := by
                cases rest with | nil => simp [rkLen] at hc_pos | cons r2 _ => simpa [rkLen] using hc_pos
              rw [List.getD_eq_getElem _ _ hrest_pos, List.getD_eq_getElem _ _ (by omega)]
              exact List.getElem_mem _
            have hle := hnone_r0 _ hmem_p
            have hne_w : rkGet (row :: rest) 1 (rkLen (row :: rest) 1 - 1) ≠ w := fun heq =>
              hw_rest (heq ▸ (by
                cases rest with
                | nil => simp [rkLen] at hc_pos
                | cons r2 rest2 => rw [rkMem, List.flatten_cons]; exact List.mem_append_left _ hmem_p))
            change rkGet (row :: rest) 1 (rkLen (row :: rest) 1 - 1) < rkGet (rkRowIns rest w) 0 (rkLen rest 0)
            rw [hvw]
            exact lt_of_le_of_ne hle hne_w
          · rw [hr_eq] at hc_pos
            have h1 : rkLen (row :: rest) (r' + 1) = rkLen rest r' := by simp [rkLen]
            rw [h1] at hc_pos
            have h2 : rkGet (row :: rest) (r' + 1) (rkLen rest r' - 1) = rkGet rest r' (rkLen rest r' - 1) := by simp [rkGet]
            have h3 : rkGet (row' :: rkRowIns rest w) (r' + 1) (rkLen rest r') = rkGet (rkRowIns rest w) r' (rkLen rest r') := by simp [rkGet]
            rw [h1, h2, h3]
            exact hgt_prev hc_pos

-- Consequence: when rkRowIns T x and rkColIns T y add the same corner (r, c), their entries differ!
lemma rkRowCol_added_ne {T : Tab} {x y : ℕ} (hT : rkIsTab T)
    (hx : ¬ rkMem T x) (hy : ¬ rkMem T y) (hne : x ≠ y)
    (hsame : rkDiffBox (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx)) =
             rkDiffBox (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hy))) :
    let r := ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx))
    let c := rkLen T r
    rkGet (rkRowIns T x) r c ≠ rkGet (rkColIns T y) r c := by
  intro r c heq
  have hTx := rkRowIns_isTab hT hx
  have hTy := rkColIns_isTab hT hy
  have hTt := rkTabTrans_isTab hT
  have hnt : ¬ rkMem (rkTabTrans T) y := by rwa [rkTabTrans_mem_iff hT]
  have hrow_sp := rkRowIns_added_spec hT hx
  have hcol_sp := rkRowIns_added_spec hTt hnt
  have hdiff_t : rkDiffBox (rkShape (rkTabTrans T) hTt)
      (rkShape (rkRowIns (rkTabTrans T) y) (rkRowIns_isTab hTt hnt)) = (c, r) := by
    have hcov_ac := rkColIns_isCov' hT hy
    have h1 := rkDiffBox_trans hcov_ac
    have h2 : rkDiffBox (rkShape T hT) (rkShape (rkColIns T y) hTy) = (r, c) := by
      simpa [rkDiffBox, ydRow_rkShape] using hsame.symm
    rw [h2] at h1
    have hsh1 : ydTrans (rkShape T hT) = rkShape (rkTabTrans T) hTt := (rkShape_tabTrans hT).symm
    have hsh2 : ydTrans (rkShape (rkColIns T y) hTy) =
        rkShape (rkRowIns (rkTabTrans T) y) (rkRowIns_isTab hTt hnt) := by
      rw [← rkShape_tabTrans hTy]
      congr 1; exact rkTabTrans_invol (rkRowIns_isTab hTt hnt)
    simpa [hsh1, hsh2] using h1
  have hct_eq : ydDiffRow (rkShape (rkTabTrans T) hTt)
      (rkShape (rkRowIns (rkTabTrans T) y) (rkRowIns_isTab hTt hnt)) = c :=
    congrArg Prod.fst hdiff_t
  have hrt_eq : rkLen (rkTabTrans T) c = r := by
    have := congrArg Prod.snd hdiff_t
    simpa [rkDiffBox, hct_eq, ydRow_rkShape] using this
  have hval_col : rkGet (rkRowIns (rkTabTrans T) y) c r = rkGet (rkColIns T y) r c := by
    have hc_in : c < rkLen (rkColIns T y) r := by
      have h1 := ydRow_of_isCov (rkRowIns_isCov hT hx) r
      simp only [ydRow_rkShape, if_pos rfl] at h1
      have h2 := ydRow_of_isCov (rkColIns_isCov' hT hy) r
      have hreq : ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) hTy) = r :=
        congrArg Prod.fst hsame.symm
      rw [hreq, if_pos rfl, ydRow_rkShape, ydRow_rkShape] at h2
      omega
    have := (rkTabTrans_get hTy hc_in).2
    have htr : rkTabTrans (rkColIns T y) = rkRowIns (rkTabTrans T) y :=
      rkTabTrans_invol (rkRowIns_isTab hTt hnt)
    rwa [htr] at this
  have hr_eq' : ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) hTx) = r := rfl
  rcases hrow_sp with ⟨hr0, hvx⟩ | ⟨hrpos, ⟨c', hc', hgc⟩, hgt_left⟩
  · -- r = 0, so v = x; but x ∉ rkColIns T y!
    have hx_in : rkMem (rkColIns T y) x :=
      (rkMem_iff_pos x).mpr ⟨r, c, by
        have hreq : ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) hTy) = r :=
          congrArg Prod.fst hsame.symm
        have h2 := ydRow_of_isCov (rkColIns_isCov' hT hy) r
        rw [hreq, if_pos rfl, ydRow_rkShape, ydRow_rkShape] at h2; omega, heq.symm.trans hvx⟩
    rcases (rkColIns_mem_iff hT hy x).mp hx_in with hxy | hxT
    · exact hne hxy
    · exact hx hxT
  · rcases hcol_sp with ⟨hc0, hvy⟩ | ⟨hcpos, ⟨r', hr', hgr⟩, _⟩
    · rw [hct_eq] at hc0
      rw [hct_eq, hrt_eq, hval_col] at hvy
      have hy_in : rkMem (rkRowIns T x) y :=
        (rkMem_iff_pos y).mpr ⟨r, c, by
          have h1 := ydRow_of_isCov (rkRowIns_isCov hT hx) r
          rw [if_pos rfl, ydRow_rkShape, ydRow_rkShape] at h1; omega, heq.trans hvy⟩
      rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hy_in) with hyx | hyT
      · exact hne hyx.symm
      · exact hy hyT
    · rw [hct_eq] at hcpos hr' hgr
      rw [hrt_eq, hval_col] at hgr
      have hr'_in : c - 1 < rkLen T r' := by
        have := hr'; rw [rkTabTrans_len hT (c - 1), ydRow_ydTrans_gt_iff, ydRow_rkShape] at this
        exact this
      have hgr' : rkGet T r' (c - 1) = rkGet (rkColIns T y) r c :=
        (rkTabTrans_get hT hr'_in).2.symm.trans hgr
      have heq_pos := rkPos_inj hT hc' hr'_in (hgc.trans (heq.trans hgr'.symm))
      have hlt_c := hgt_left hcpos
      have hlt_col : rkGet T (r - 1) (c - 1) < rkGet T r (c - 1) := by
        have hstep := hT.2.2.2.1 (r - 1) (c - 1)
          (by
            by_contra hge
            have h0 := (rkLen_eq_zero_iff hT r).mpr (by omega)
            rw [show r - 1 + 1 = r by omega] at hge
            omega)
          (by
            rw [show r - 1 + 1 = r by omega]
            omega)
        rwa [show r - 1 + 1 = r by omega] at hstep
      rw [heq_pos.2] at hgc
      rw [← hgc] at hlt_c
      exact absurd (lt_trans hlt_c hlt_col) (lt_irrefl _)

-- === MODULE: M07b_CommCase3.lean ===
-- ============================================================
-- M07b_CommCase3.lean: Helpers for Case 3 of Schensted commutativity
-- ============================================================

lemma rkRowIns_eq_addMax_of_len_eq {T : Tab} {e r x : ℕ} (hT : rkIsTab T)
    (ha : ydAddable (rkShape T hT) r) (hlt : rkAllLt T e) (hx : x < e) (hnot : ¬ rkMem T x) :
    let Tx := rkRowIns T x
    let hTx := rkRowIns_isTab hT hnot
    rkRowIns (rkAddMax T e r) x =
      if ydDiffRow (rkShape T hT) (rkShape Tx hTx) = r then
        rkAddMax Tx e (r + 1)
      else
        rkAddMax Tx e r := by
  intro Tx hTx
  have hcov := rkRowIns_isCov hT hnot
  have hiff : rkLen Tx r = rkLen T r + 1 ↔ ydDiffRow (rkShape T hT) (rkShape Tx hTx) = r := by
    have h1 := ydRow_of_isCov hcov r
    simp only [ydRow_rkShape] at h1
    constructor
    · intro heq; by_contra hne
      split_ifs at h1 with hd
      · exact hne hd.symm
      · change rkLen Tx r = rkLen T r at h1; omega
    · intro heq; rw [if_pos heq.symm] at h1; exact h1
  rw [rkRowIns_addMax hT ha hlt hx]
  by_cases hcond : ydDiffRow (rkShape T hT) (rkShape Tx hTx) = r
  · rw [if_pos (hiff.mpr hcond), if_pos hcond]
  · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]

lemma rkCov_square_swap {a b c d : YD}
    (hab : ydIsCov a b) (hac : ydIsCov a c) (hbd : ydIsCov b d) (hcd : ydIsCov c d)
    (hne : ydDiffRow a b ≠ ydDiffRow a c) :
    rkDiffBox b d = rkDiffBox a c ∧ rkDiffBox c d = rkDiffBox a b := by
  have hrbd : ydDiffRow b d = ydDiffRow a c := by
    have hle : ydRow c (ydDiffRow a c) ≤ ydRow d (ydDiffRow a c) := ydIsCov_le hcd _
    have h1 := ydRow_of_isCov hac (ydDiffRow a c); rw [if_pos rfl] at h1
    have h2 := ydRow_of_isCov hab (ydDiffRow a c); rw [if_neg hne.symm] at h2
    have h3 := ydRow_of_isCov hbd (ydDiffRow a c)
    by_contra hne'; rw [if_neg (Ne.symm hne')] at h3; omega
  have hrcd : ydDiffRow c d = ydDiffRow a b := by
    have hle : ydRow b (ydDiffRow a b) ≤ ydRow d (ydDiffRow a b) := ydIsCov_le hbd _
    have h1 := ydRow_of_isCov hab (ydDiffRow a b); rw [if_pos rfl] at h1
    have h2 := ydRow_of_isCov hac (ydDiffRow a b); rw [if_neg hne] at h2
    have h3 := ydRow_of_isCov hcd (ydDiffRow a b)
    by_contra hne'; rw [if_neg (Ne.symm hne')] at h3; omega
  refine ⟨?_, ?_⟩
  · simp [rkDiffBox, hrbd, ydRow_of_isCov hab (ydDiffRow a c), if_neg hne.symm]
  · simp [rkDiffBox, hrcd, ydRow_of_isCov hac (ydDiffRow a b), if_neg hne]

lemma rkAddable_trans_row (p : YD) (k : ℕ) : ydAddable p (ydRow (ydTrans p) k) := by
  by_cases hz : ydRow (ydTrans p) k = 0
  · exact Or.inl hz
  · right
    have hgt : k < ydRow p (ydRow (ydTrans p) k - 1) := by
      rw [← ydRow_ydTrans_gt_iff]; omega
    have hle : ydRow p (ydRow (ydTrans p) k) ≤ k := by
      by_contra hgt'; push Not at hgt'
      exact absurd ((ydRow_ydTrans_gt_iff p _ k).mpr hgt') (lt_irrefl _)
    omega

lemma rkVal_trans_col {p : YD} {r : ℕ} (ha : ydAddable p r) :
    ydRow (ydTrans p) (ydRow p r) = r := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    exact absurd ((ydRow_ydTrans_gt_iff p r (ydRow p r)).mp hgt) (lt_irrefl _)
  · by_cases hz : r = 0
    · omega
    · have hprev : r - 1 < ydRow (ydTrans p) (ydRow p r) := by
        rw [ydRow_ydTrans_gt_iff]
        cases ha with
        | inl h0 => exact absurd h0 hz
        | inr hlt' => exact hlt'
      omega

lemma rkTrans_eq_of_cov_ne_col {u v : YD} (huv : ydIsCov u v) {k : ℕ}
    (hne : ydRow u (ydDiffRow u v) ≠ k) :
    ydRow (ydTrans v) k = ydRow (ydTrans u) k := by
  by_contra hne'
  have hle : ydRow (ydTrans u) k ≤ ydRow (ydTrans v) k := by
    by_contra hgt; push Not at hgt
    exact absurd ((ydRow_ydTrans_gt_iff v _ k).mpr (lt_of_lt_of_le
      ((ydRow_ydTrans_gt_iff u _ k).mp hgt) (ydIsCov_le huv _))) (lt_irrefl _)
  have ht := (ydRow_ydTrans_gt_iff v (ydRow (ydTrans u) k) k).mp (lt_of_le_of_ne hle (Ne.symm hne'))
  rw [ydRow_of_isCov huv] at ht
  split_ifs at ht with heq
  · have hlt_u : ¬ (ydDiffRow u v < ydRow (ydTrans u) k) := by
      rw [heq]; exact lt_irrefl _
    have hge_k : ydRow u (ydDiffRow u v) ≤ k := by
      have : ¬ k < ydRow u (ydDiffRow u v) := fun hlt =>
        hlt_u ((ydRow_ydTrans_gt_iff u (ydDiffRow u v) k).mpr hlt)
      omega
    have hle_k : k ≤ ydRow u (ydDiffRow u v) := by
      rw [heq] at ht; omega
    exact hne (le_antisymm hge_k hle_k)
  · exact absurd ((ydRow_ydTrans_gt_iff u _ k).mpr ht) (lt_irrefl _)

lemma rkTrans_succ_eq_of_cov {u v : YD} (huv : ydIsCov u v) {r : ℕ} (hr : ydDiffRow u v = r) :
    ydRow (ydTrans v) (ydRow u r + 1) = ydRow (ydTrans u) (ydRow u r + 1) :=
  rkTrans_eq_of_cov_ne_col huv (by rw [hr]; omega)

-- The exact final-row equality fL = fR in Case 3 of Schensted commutativity!
lemma rkComm_fLR_eq {a b c d : YD} {r₀ : ℕ}
    (ha₀ : ydAddable a r₀)
    (hab : ydIsCov a b) (hac : ydIsCov a c) (hbd : ydIsCov b d) (hcd : ydIsCov c d)
    (hsubA : ydDiffRow a b = r₀ → ydDiffRow a c = r₀ →
      rkDiffBox b d = (r₀ + 1, ydRow a r₀) ∨
      (rkDiffBox b d = (r₀, ydRow a r₀ + 1) ∧ ydDiffRow c d = r₀))
    (hsubD : ydDiffRow a b ≠ r₀ → ydDiffRow a b = ydDiffRow a c → ydDiffRow b d ≠ r₀) :
    let c₀ := ydRow a r₀
    let rL := if ydDiffRow a b = r₀ then r₀ + 1 else r₀
    let rR := if ydRow (ydTrans c) c₀ = ydRow (ydTrans a) c₀ + 1 then
        ydRow (ydTrans c) (c₀ + 1) else ydRow (ydTrans c) c₀
    let cL := ydRow b rL
    let fL := if ydRow (ydTrans d) cL = ydRow (ydTrans b) cL + 1 then
        ydRow (ydTrans d) (cL + 1) else ydRow (ydTrans d) cL
    let fR := if ydDiffRow c d = rR then rR + 1 else rR
    fL = fR := by
  intro c₀ rL rR cL fL fR
  have hval_c0 : ydRow (ydTrans a) c₀ = r₀ := rkVal_trans_col ha₀
  by_cases hL0 : ydDiffRow a b = r₀ <;> by_cases hR0 : ydDiffRow a c = r₀
  · -- Subcase A: both hit (r₀, c₀)
    have hc_inc : ydRow (ydTrans c) c₀ = ydRow (ydTrans a) c₀ + 1 :=
      (rkCol_inc_iff hac c₀).mpr (by rw [hR0])
    have htc : ydRow (ydTrans c) (c₀ + 1) = ydRow (ydTrans a) (c₀ + 1) :=
      rkTrans_succ_eq_of_cov hac hR0
    have hrR_eq : rR = ydRow (ydTrans a) (c₀ + 1) := by simp [rR, hc_inc, htc]
    have hrL_eq : rL = r₀ + 1 := by simp [rL, hL0]
    rcases hsubA hL0 hR0 with hqL | ⟨hqL, hcd0⟩
    · have hqL_fst : ydDiffRow b d = r₀ + 1 := congrArg Prod.fst hqL
      have hqL_snd : ydRow b (r₀ + 1) = c₀ := by
        have := congrArg Prod.snd hqL; simpa [rkDiffBox, hqL_fst, c₀] using this
      have hcL_eq : cL = c₀ := by change ydRow b rL = c₀; rw [hrL_eq, hqL_snd]
      have hbd_inc := (rkCol_inc_iff hbd cL).mpr (by rw [hqL_fst, hqL_snd, hcL_eq])
      have htd : ydRow (ydTrans d) (c₀ + 1) = ydRow (ydTrans a) (c₀ + 1) := by
        rw [rkTrans_eq_of_cov_ne_col hbd (by rw [hqL_fst, hqL_snd]; omega),
            rkTrans_succ_eq_of_cov hab hL0]
      have hcd_ne : ydDiffRow c d ≠ rR := by
        intro heq
        have h1 := ydRow_of_isCov hcd rR
        have h2 := ydRow_of_isCov hbd (r₀ + 1)
        rw [hqL_fst, if_pos rfl] at h2; rw [heq, if_pos rfl] at h1
        have hrr : r₀ + 1 = rR := by
          by_contra hne'
          have h3 := ydRow_of_isCov hcd (r₀ + 1)
          rw [heq, if_neg hne', ydRow_of_isCov hac (r₀ + 1), hR0, if_neg (by omega)] at h3
          rw [ydRow_of_isCov hab (r₀ + 1), hL0, if_neg (by omega)] at h2; omega
        have := (ydRow_ydTrans_gt_iff a r₀ (c₀ + 1)).mp (by rw [← hrR_eq, ← hrr]; omega)
        change c₀ + 1 < c₀ at this; omega
      dsimp only [fL, fR]
      rw [if_pos hbd_inc, if_neg hcd_ne, hcL_eq, htd, hrR_eq]
    · have hqL_eq : rkDiffBox b d = (r₀, ydRow a r₀ + 1) := hqL
      have hqL_fst : ydDiffRow b d = r₀ := congrArg Prod.fst hqL_eq
      have hqL_snd : ydRow b r₀ = c₀ + 1 := by
        have := congrArg Prod.snd hqL_eq; simpa [rkDiffBox, hqL_fst, c₀] using this
      have hcL_eq : cL = ydRow a (r₀ + 1) := by
        change ydRow b rL = ydRow a (r₀ + 1)
        rw [hrL_eq, ydRow_of_isCov hab (r₀ + 1), hL0, if_neg (by omega)]
      have hbd_ne : ydRow (ydTrans d) cL ≠ ydRow (ydTrans b) cL + 1 := by
        intro hinc
        have := (rkCol_inc_iff hbd cL).mp hinc
        rw [hqL_fst, ydRow_of_isCov hab r₀, hL0, if_pos rfl] at this
        have hanti : ydRow a (r₀ + 1) ≤ ydRow a r₀ := ydRow_anti a (Nat.le_succ r₀)
        have hcL_eq' : cL = ydRow a (r₀ + 1) := hcL_eq
        have hc0_eq : c₀ = ydRow a r₀ := rfl
        omega
      have hrr_eq : r₀ = rR := by
        rw [hrR_eq]
        apply le_antisymm
        · by_cases hz : r₀ = 0
          · omega
          · have hprev : r₀ - 1 < ydRow (ydTrans a) (c₀ + 1) := by
              rw [ydRow_ydTrans_gt_iff]
              rcases ydDiffRow_spec hbd with ⟨hadd_bd, _⟩
              rw [hqL_fst] at hadd_bd
              cases hadd_bd with
              | inl h0 => exact absurd h0 hz
              | inr hlt' =>
                rw [ydRow_of_isCov hab r₀, hL0, if_pos rfl,
                    ydRow_of_isCov hab (r₀ - 1), hL0, if_neg (by omega)] at hlt'
                exact hlt'
            omega
        · by_contra hgt; push Not at hgt
          have hbad : c₀ + 1 < ydRow a r₀ := (ydRow_ydTrans_gt_iff a r₀ (c₀ + 1)).mp hgt
          have hc0_eq : c₀ = ydRow a r₀ := rfl
          omega
      have hfL_val : ydRow (ydTrans d) cL = r₀ + 1 := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have ht := (ydRow_ydTrans_gt_iff d (r₀ + 1) cL).mp (by omega)
          rw [ydRow_of_isCov hbd, hqL_fst, if_neg (by omega),
              ydRow_of_isCov hab, hL0, if_neg (by omega)] at ht
          rw [hcL_eq] at ht; exact lt_irrefl _ ht
        · have ht : r₀ < ydRow (ydTrans d) cL := by
            rw [ydRow_ydTrans_gt_iff, ydRow_of_isCov hbd, hqL_fst, if_pos rfl,
                ydRow_of_isCov hab, hL0, if_pos rfl]
            have hanti : ydRow a (r₀ + 1) ≤ ydRow a r₀ := ydRow_anti a (Nat.le_succ r₀)
            have hcL_eq' : cL = ydRow a (r₀ + 1) := hcL_eq
            have hc0_eq : c₀ = ydRow a r₀ := rfl
            omega
          omega
      dsimp only [fL, fR]
      rw [if_neg hbd_ne, if_pos (hrr_eq.symm ▸ hcd0), hfL_val, hrr_eq]
  · -- Subcase B: pL = (r₀, c₀), pR ≠ (r₀, c₀)
    have hswap := rkCov_square_swap hab hac hbd hcd (by rw [hL0]; exact Ne.symm hR0)
    have hqR_eq : ydDiffRow c d = r₀ := by simpa [rkDiffBox, hL0] using congrArg Prod.fst hswap.2
    have hqL_r : ydDiffRow b d = ydDiffRow a c := congrArg Prod.fst hswap.1
    have hnc_col : ydRow a (ydDiffRow a c) ≠ c₀ := by
      intro hce
      have h1 := rkVal_trans_col ha₀
      have h2 := (ydDiffRow_spec hac).1
      have h2' := rkVal_trans_col h2
      rw [hce] at h2'; exact hR0 (h2'.symm.trans h1)
    have htc0 : ydRow (ydTrans c) c₀ = r₀ := by rw [rkTrans_eq_of_cov_ne_col hac hnc_col, hval_c0]
    have hnc : ydRow (ydTrans c) c₀ ≠ ydRow (ydTrans a) c₀ + 1 := by rw [htc0, hval_c0]; omega
    have hrR_eq : rR = r₀ := by dsimp only [rR]; rw [if_neg hnc, htc0]
    have hfR_eq : fR = r₀ + 1 := by simp [fR, hqR_eq, hrR_eq]
    have hrL_eq : rL = r₀ + 1 := by simp [rL, hL0]
    have hcL_eq : cL = ydRow a (r₀ + 1) := by
      change ydRow b rL = ydRow a (r₀ + 1)
      rw [hrL_eq, ydRow_of_isCov hab (r₀ + 1), hL0, if_neg (by omega)]
    by_cases hR1 : ydDiffRow a c = r₀ + 1
    · have hcL_lt : cL < c₀ := by
        have hle := ydRow_anti a (Nat.le_succ r₀)
        refine lt_of_le_of_ne (by simpa [hcL_eq, c₀] using hle) ?_
        intro heq
        have h1 := ydRow_of_isCov hac (r₀ + 1); rw [hR1, if_pos rfl] at h1
        have h2 := ydRow_of_isCov hac r₀; rw [hR1, if_neg (by omega)] at h2
        have hanti : ydRow c (r₀ + 1) ≤ ydRow c r₀ := ydRow_anti c (Nat.le_succ r₀); omega
      have hbd_inc : ydRow (ydTrans d) cL = ydRow (ydTrans b) cL + 1 :=
        (rkCol_inc_iff hbd cL).mpr (by
          rw [hqL_r, hR1, ydRow_of_isCov hab (r₀ + 1), hL0, if_neg (by omega), hcL_eq])
      have hfL_val : ydRow (ydTrans d) (cL + 1) = r₀ + 1 := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have ht := (ydRow_ydTrans_gt_iff d (r₀ + 1) (cL + 1)).mp hgt
          rw [ydRow_of_isCov hbd, hqL_r, hR1, if_pos rfl,
              ydRow_of_isCov hab, hL0, if_neg (by omega), ← hcL_eq] at ht; omega
        · have ht : r₀ < ydRow (ydTrans d) (cL + 1) := by
            rw [ydRow_ydTrans_gt_iff, ydRow_of_isCov hbd, hqL_r, hR1, if_neg (by omega),
                ydRow_of_isCov hab, hL0, if_pos rfl]
            change cL + 1 < c₀ + 1; omega
          omega
      dsimp only [fL]; rw [if_pos hbd_inc, hfL_val, hfR_eq]
    · have hbd_ne : ydRow (ydTrans d) cL ≠ ydRow (ydTrans b) cL + 1 := by
        intro hinc
        have hce := (rkCol_inc_iff hbd cL).mp hinc
        rw [hqL_r, ydRow_of_isCov hab, hL0, if_neg (by intro heq; exact hR0 heq)] at hce
        rcases lt_or_gt_of_ne hR1 with hlt' | hgt'
        · have h1 : c₀ ≤ ydRow a (ydDiffRow a c) := ydRow_anti a (show ydDiffRow a c ≤ r₀ by omega)
          have hlt_r : c₀ < ydRow a (ydDiffRow a c) := lt_of_le_of_ne h1 (Ne.symm hnc_col)
          have hcL_le : cL ≤ c₀ := by rw [hcL_eq]; exact ydRow_anti a (Nat.le_succ r₀)
          omega
        · have hle : ydRow a (ydDiffRow a c) ≤ cL := by
            rw [hcL_eq]; exact ydRow_anti a (by omega)
          have hne_c : ydRow a (ydDiffRow a c) ≠ cL := by
            intro heq
            have h1 := ydRow_of_isCov hab (ydDiffRow a c)
            have h2 := ydRow_anti b (show r₀ + 1 ≤ ydDiffRow a c by omega)
            rw [hce, hL0, if_neg (by omega)] at h1
            have : ydDiffRow a c > r₀ + 1 := by omega
            have := ydRow_ydTrans_gt_iff a (r₀ + 1) cL
            exact hR1 (by
              -- cL is achieved at row r₀ + 1; an addable corner of a cannot have the same length as row r₀ + 1!
              rcases ydDiffRow_spec hac with ⟨hadd_c, _⟩
              cases hadd_c with
              | inl h0 => omega
              | inr hlt_c =>
                have hanti_c := ydRow_anti a (show r₀ + 1 ≤ ydDiffRow a c - 1 by omega)
                omega)
          exact hne_c hce
      have hfL_val : ydRow (ydTrans d) cL = r₀ + 1 := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have ht := (ydRow_ydTrans_gt_iff d (r₀ + 1) cL).mp (by omega)
          rw [ydRow_of_isCov hbd, hqL_r, if_neg (Ne.symm hR1),
              ydRow_of_isCov hab, hL0, if_neg (by omega), ← hcL_eq] at ht; omega
        · have hanti : ydRow a (r₀ + 1) ≤ ydRow a r₀ := ydRow_anti a (Nat.le_succ r₀)
          have ht : r₀ < ydRow (ydTrans d) cL := by
            rw [ydRow_ydTrans_gt_iff, ydRow_of_isCov hbd, hqL_r, if_neg (Ne.symm hR0),
                ydRow_of_isCov hab, hL0, if_pos rfl]
            omega
          omega
      dsimp only [fL]; rw [if_neg hbd_ne, hfL_val, hfR_eq]
  · -- Subcase C: pL ≠ (r₀, c₀), pR = (r₀, c₀)
    have hswap := rkCov_square_swap hab hac hbd hcd (by rw [hR0]; exact hL0)
    have hqL_eq : ydDiffRow b d = r₀ := by simpa [rkDiffBox, hR0] using congrArg Prod.fst hswap.1
    have hqR_r : ydDiffRow c d = ydDiffRow a b := congrArg Prod.fst hswap.2
    have hc_inc : ydRow (ydTrans c) c₀ = ydRow (ydTrans a) c₀ + 1 :=
      (rkCol_inc_iff hac c₀).mpr (by rw [hR0])
    have hrL_eq : rL = r₀ := by simp [rL, hL0]
    have hcL_eq : cL = c₀ := by
      change ydRow b rL = c₀; rw [hrL_eq, ydRow_of_isCov hab r₀, if_neg (Ne.symm hL0)]
    have hbd_inc : ydRow (ydTrans d) cL = ydRow (ydTrans b) cL + 1 :=
      (rkCol_inc_iff hbd cL).mpr (by rw [hqL_eq, ydRow_of_isCov hab r₀, if_neg (Ne.symm hL0), hcL_eq])
    have hrR_eq : rR = ydRow (ydTrans a) (c₀ + 1) := by
      dsimp only [rR]; rw [if_pos hc_inc, rkTrans_succ_eq_of_cov hac hR0]
    have hcd_ne_iff : ydDiffRow c d = rR ↔ ydRow c (ydDiffRow c d) = c₀ + 1 := by
      have hcr_eq : ydRow c (ydDiffRow c d) = ydRow a (ydDiffRow a b) := by
        rw [hqR_r, ydRow_of_isCov hac, hR0, if_neg hL0]
      have hadd_b : ydAddable a (ydDiffRow a b) := (ydDiffRow_spec hab).1
      rw [hcr_eq, hrR_eq]
      constructor
      · intro heq
        rw [hqR_r] at heq
        have hlt_r0 : ydDiffRow a b < r₀ := by
          have hle_r0 : ydDiffRow a b ≤ r₀ := by
            by_contra hgt; push Not at hgt
            have ht := (ydRow_ydTrans_gt_iff a r₀ (c₀ + 1)).mp (by omega)
            change c₀ + 1 < c₀ at ht; omega
          omega
        have hge_c1 : c₀ + 1 ≤ ydRow a (ydDiffRow a b) := by
          cases ha₀ with
          | inl h0 => omega
          | inr hlt' =>
            have hanti := ydRow_anti a (show ydDiffRow a b ≤ r₀ - 1 by omega)
            change c₀ < ydRow a (r₀ - 1) at hlt'; omega
        have hle_c1 : ydRow a (ydDiffRow a b) ≤ c₀ + 1 := by
          by_contra hgt; push Not at hgt
          exact absurd ((ydRow_ydTrans_gt_iff a (ydDiffRow a b) (c₀ + 1)).mpr hgt)
            (by rw [← heq]; exact lt_irrefl _)
        omega
      · intro heq_c
        rw [hqR_r]
        have h1 := rkVal_trans_col hadd_b
        exact (heq_c ▸ h1).symm
    by_cases hcd_rR : ydDiffRow c d = rR
    · have hcd_inc : ydRow (ydTrans d) (c₀ + 1) = ydRow (ydTrans c) (c₀ + 1) + 1 :=
        (rkCol_inc_iff hcd (c₀ + 1)).mpr (hcd_ne_iff.mp hcd_rR)
      have htc_s : ydRow (ydTrans c) (c₀ + 1) = rR := by rw [hrR_eq, rkTrans_succ_eq_of_cov hac hR0]
      dsimp only [fL, fR]
      rw [if_pos hbd_inc, if_pos hcd_rR, hcL_eq, hcd_inc, htc_s]
    · have hcd_cne : ydRow c (ydDiffRow c d) ≠ c₀ + 1 := fun h => hcd_rR (hcd_ne_iff.mpr h)
      have htd : ydRow (ydTrans d) (c₀ + 1) = ydRow (ydTrans a) (c₀ + 1) := by
        rw [rkTrans_eq_of_cov_ne_col hcd hcd_cne, rkTrans_succ_eq_of_cov hac hR0]
      dsimp only [fL, fR]
      rw [if_pos hbd_inc, if_neg hcd_rR, hcL_eq, htd, hrR_eq]
  · -- Subcase D: neither hits (r₀, c₀)
    have hrL_eq : rL = r₀ := by simp [rL, hL0]
    have hcL_eq : cL = c₀ := by
      change ydRow b rL = c₀; rw [hrL_eq, ydRow_of_isCov hab r₀, if_neg (Ne.symm hL0)]
    have hnc_a : ydRow (ydTrans c) c₀ = r₀ := by
      rw [rkTrans_eq_of_cov_ne_col hac (fun hce => hR0 (by
        have h1 := rkVal_trans_col (ydDiffRow_spec hac).1
        rw [hce, hval_c0] at h1; exact h1.symm)), hval_c0]
    have hnb_a : ydRow (ydTrans b) c₀ = r₀ := by
      rw [rkTrans_eq_of_cov_ne_col hab (fun hce => hL0 (by
        have h1 := rkVal_trans_col (ydDiffRow_spec hab).1
        rw [hce, hval_c0] at h1; exact h1.symm)), hval_c0]
    have hrR_eq : rR = r₀ := by simp [rR, hnc_a, hval_c0]
    have hcd_ne : ydDiffRow c d ≠ r₀ := by
      intro heq
      have h1 := ydRow_of_isCov hcd r₀
      rw [heq, if_pos rfl, ydRow_of_isCov hac r₀, if_neg (Ne.symm hR0)] at h1
      have hbd0 : ydDiffRow b d = r₀ := by
        have h2 := ydRow_of_isCov hbd r₀
        rw [ydRow_of_isCov hab r₀, if_neg (Ne.symm hL0)] at h2
        by_contra hne'; rw [if_neg (Ne.symm hne')] at h2; omega
      by_cases hbc_r : ydDiffRow a b = ydDiffRow a c
      · exact hsubD hL0 hbc_r hbd0
      · have hsw := rkCov_square_swap hab hac hbd hcd hbc_r
        have h1 : ydDiffRow c d = ydDiffRow a b := congrArg Prod.fst hsw.2
        rw [heq] at h1; exact hL0 h1.symm
    have hbd_ne : ydRow (ydTrans d) c₀ ≠ ydRow (ydTrans b) c₀ + 1 := by
      intro hinc
      have hce := (rkCol_inc_iff hbd c₀).mp hinc
      have hce_ne : ydDiffRow b d ≠ ydDiffRow a b := by
        intro heq
        have hbd_val : ydRow (ydTrans b) c₀ = ydDiffRow b d := by
          have := rkVal_trans_col (ydDiffRow_spec hbd).1
          rwa [hce] at this
        rw [hbd_val] at hnb_a; rw [hnb_a] at heq; exact hL0 heq.symm
      rw [ydRow_of_isCov hab (ydDiffRow b d), if_neg hce_ne] at hce
      have hbd0 : ydDiffRow b d = r₀ := by
        have h1 := rkVal_trans_col (ydDiffRow_spec hbd).1
        rw [ydRow_of_isCov hab (ydDiffRow b d), if_neg hce_ne, hce, hnb_a] at h1; exact h1.symm
      have h1 := ydRow_of_isCov hbd r₀
      rw [hbd0, if_pos rfl, ydRow_of_isCov hab r₀, if_neg (Ne.symm hL0)] at h1
      have h2 := ydRow_of_isCov hcd r₀
      rw [if_neg (Ne.symm hcd_ne), ydRow_of_isCov hac r₀, if_neg (Ne.symm hR0)] at h2
      omega
    have htd_c0 : ydRow (ydTrans d) c₀ = ydRow (ydTrans b) c₀ :=
      rkTrans_eq_of_cov_ne_col hbd (fun hce => hbd_ne ((rkCol_inc_iff hbd c₀).mpr hce))
    dsimp only [fL, fR]
    rw [if_neg (hcL_eq.symm ▸ hbd_ne), if_neg (hrR_eq.symm ▸ hcd_ne), hcL_eq, htd_c0, hnb_a, hrR_eq]

-- Row insertion never modifies any row strictly below the added box's row.
lemma rkRowIns_get_gt_diffRow {T : Tab} {x r c : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T x)
    (hgt : ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hnot)) < r) :
    rkGet (rkRowIns T x) r c = rkGet T r c := by
  induction T generalizing x r with
  | nil =>
    cases r with
    | zero => omega
    | succ r' => simp [rkRowIns, rkGet]
  | cons row rest ih =>
    have hrest := rkIsTab_tail hT
    have hnd := List.nodup_append.mp hT.2.2.2.2
    have hrow_ins_eq : rkRowIns (row :: rest) x =
        match rkBump row x with
        | (row', none) => row' :: rest
        | (row', some v) => row' :: rkRowIns rest v := rfl
    cases hb : rkBump row x with
    | mk row' ob =>
      cases ob with
      | none =>
        have hr0 : ydDiffRow (rkShape (row :: rest) hT)
            (rkShape (rkRowIns (row :: rest) x) (rkRowIns_isTab hT hnot)) = 0 := by
          have hl := rkBump_length row x; rw [hb] at hl
          simp only [Option.isNone_none, ite_true] at hl
          have hadd0 : ydAddable (rkShape (row :: rest) hT) 0 := Or.inl rfl
          apply ydDiffRow_eq_of_eq hadd0
          apply yd_ext; intro k
          rw [ydRow_ydAddBox (rkShape (row :: rest) hT) 0 hadd0 k, ydRow_rkShape, hrow_ins_eq, hb]
          cases k <;> simp [ydRow_rkShape, rkLen, hl]
        rw [hr0] at hgt
        cases r with
        | zero => omega
        | succ r' => simp [hrow_ins_eq, hb, rkGet]
      | some v =>
        have hv_row : v ∈ row := rkBump_mem_bumped (by rw [hb])
        have hv_rest : ¬ rkMem rest v := fun h => hnd.2.2 v hv_row v h rfl
        have hcov_r := rkRowIns_isCov hrest hv_rest
        have hr_eq : ydDiffRow (rkShape (row :: rest) hT)
            (rkShape (rkRowIns (row :: rest) x) (rkRowIns_isTab hT hnot)) =
            ydDiffRow (rkShape rest hrest) (rkShape (rkRowIns rest v) (rkRowIns_isTab hrest hv_rest)) + 1 := by
          have hl := rkBump_length row x; rw [hb] at hl
          simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hl
          have hadd_r := (ydDiffRow_spec hcov_r).1
          have hadd : ydAddable (rkShape (row :: rest) hT)
              (ydDiffRow (rkShape rest hrest) (rkShape (rkRowIns rest v) (rkRowIns_isTab hrest hv_rest)) + 1) := by
            cases hadd_r with
            | inl h0 =>
              right; rw [h0, ydRow_rkShape, ydRow_rkShape]
              simp only [Nat.add_sub_cancel]
              by_contra hle; push Not at hle
              cases rest with
              | nil => simp [rkLen] at hle; exact hT.1 row (by simp) hle
              | cons r2 rest2 =>
                have hr2_le : r2.length ≤ row.length :=
                  (List.pairwise_cons.mp hT.2.1).1 r2.length (by simp)
                have hreq : r2.length = row.length := by simp [rkLen] at hle; omega
                have hinc := ydRow_of_isCov hcov_r 0
                rw [h0, if_pos rfl, ydRow_rkShape, ydRow_rkShape] at hinc
                have hri : rkRowIns (r2 :: rest2) v =
                    match rkBump r2 v with
                    | (r2', none) => r2' :: rest2
                    | (r2', some b2) => r2' :: rkRowIns rest2 b2 := rfl
                rw [hri] at hinc
                cases hb2 : rkBump r2 v with
                | mk r2' b2 =>
                  have hl2 := rkBump_length r2 v; rw [hb2] at hl2
                  cases b2 with
                  | some _ =>
                    simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hl2
                    simp [rkLen, hb2, hl2] at hinc
                  | none =>
                    have hrow_pw : row.Pairwise (· < ·) := hT.2.2.1 row (by simp)
                    have hx_row : x ∉ row := fun h => hnot (by simp [rkMem, h])
                    rcases rkBump_index_spec hrow_pw hx_row with ⟨p₁, hp1lt, _, _, _, _, hp1s⟩
                    rw [hb] at hp1lt; simp only [hl] at hp1lt
                    have hvp1 : v = row.getD p₁ 0 := by
                      rcases hp1s with hs | hn
                      · rw [hb] at hs; exact Option.some.inj hs
                      · rw [hb] at hn; cases hn
                    have hcol_p1 : row.getD p₁ 0 < r2.getD p₁ 0 := by
                      have := hT.2.2.2.1 0 p₁ (by simp) (by simpa [rkLen, hreq] using hp1lt)
                      simpa [rkGet] using this
                    have hnone2 := rkBump_isNone_iff.mp (show (rkBump r2 v).2 = none by rw [hb2])
                    have hr2_mem : r2.getD p₁ 0 ∈ r2 := by
                      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
                    have := hnone2 _ hr2_mem; omega
            | inr hlt' =>
              right; rw [ydRow_rkShape, ydRow_rkShape] at hlt' ⊢
              simp only [Nat.add_sub_cancel]
              change rkLen rest _ < rkLen rest (_ - 1) at hlt'
              cases hrr : ydDiffRow (rkShape rest hrest) (rkShape (rkRowIns rest v) (rkRowIns_isTab hrest hv_rest)) with
              | zero => simp [hrr] at hlt'
              | succ r'' => rw [hrr] at hlt'; exact hlt'
          apply ydDiffRow_eq_of_eq hadd
          apply yd_ext; intro k
          rw [ydRow_ydAddBox, ydRow_rkShape, hrow_ins_eq, hb]
          cases k with
          | zero => simp [ydRow_rkShape, rkLen, hl]
          | succ k' =>
            have := ydRow_of_isCov hcov_r k'
            simpa [ydRow_rkShape, ydRow_ydAddBox, rkLen] using this
        rw [hr_eq] at hgt
        cases r with
        | zero => omega
        | succ r' =>
          simp only [hrow_ins_eq, hb, rkGet]
          exact ih hrest hv_rest (by omega)

-- Column insertion never modifies any column strictly to the right of the added box's column.
lemma rkColIns_get_gt_diffCol {T : Tab} {y r c : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T y)
    (hc_in : c < rkLen T r)
    (hgt : ydRow (rkShape T hT) (ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hnot))) < c) :
    rkGet (rkColIns T y) r c = rkGet T r c := by
  have hTt := rkTabTrans_isTab hT
  have hnt : ¬ rkMem (rkTabTrans T) y := by rwa [rkTabTrans_mem_iff hT]
  have hTy := rkColIns_isTab hT hnot
  have hcov := rkColIns_isCov' hT hnot
  have hdt := rkDiffBox_trans hcov
  have hsh1 : ydTrans (rkShape T hT) = rkShape (rkTabTrans T) hTt := (rkShape_tabTrans hT).symm
  have hsh2 : ydTrans (rkShape (rkColIns T y) hTy) =
      rkShape (rkRowIns (rkTabTrans T) y) (rkRowIns_isTab hTt hnt) := by
    rw [← rkShape_tabTrans hTy]
    congr 1; exact rkTabTrans_invol (rkRowIns_isTab hTt hnt)
  have hdt_fst : ydDiffRow (rkShape (rkTabTrans T) hTt)
      (rkShape (rkRowIns (rkTabTrans T) y) (rkRowIns_isTab hTt hnt)) =
      ydRow (rkShape T hT) (ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) hTy)) := by
    have := congrArg Prod.fst hdt
    simpa [rkDiffBox, hsh1, hsh2] using this
  have hget_t := rkRowIns_get_gt_diffRow hTt hnt (r := c) (c := r) (by rwa [hdt_fst])
  have hc_in' : c < rkLen (rkColIns T y) r := by
    have := ydIsCov_le hcov r; rw [ydRow_rkShape, ydRow_rkShape] at this; omega
  have h1 := (rkTabTrans_get hTy hc_in').2
  have htr : rkTabTrans (rkColIns T y) = rkRowIns (rkTabTrans T) y :=
    rkTabTrans_invol (rkRowIns_isTab hTt hnt)
  rw [htr] at h1
  have h2 := (rkTabTrans_get hT hc_in).2
  exact h1.symm.trans (hget_t.trans h2)

-- === MODULE: M07_CommMain.lean ===
-- ============================================================
-- M07_CommMain.lean: Schensted commutativity & LDS = length
-- ============================================================

-- Strong commutativity:
-- 1. rkColIns (rkRowIns T x) y = rkRowIns (rkColIns T y) x
-- 2. If both add the same box (r, c), W[r][c] = min(Tx[r][c], Ty[r][c]) and the second box is
--    (r + 1, c) with Ty[r][c] if Tx[r][c] < Ty[r][c], or (r, c + 1) with Tx[r][c] if Ty[r][c] < Tx[r][c].
set_option maxHeartbeats 1000000 in
lemma rkRowColComm_strong (n : ℕ) :
    ∀ (T : Tab) (hT : rkIsTab T) (x y : ℕ), T.flatten.length ≤ n →
      ∀ (hx : ¬ rkMem T x) (hy : ¬ rkMem T y) (hne : x ≠ y),
      let Tx := rkRowIns T x; let Ty := rkColIns T y
      let hTx := rkRowIns_isTab hT hx; let hTy := rkColIns_isTab hT hy
      let W := rkColIns Tx y
      let hW := rkColIns_isTab hTx (fun hm =>
        (List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm)).elim (fun h => hne h.symm) hy)
      W = rkRowIns Ty x ∧
      (rkDiffBox (rkShape T hT) (rkShape Tx hTx) = rkDiffBox (rkShape T hT) (rkShape Ty hTy) →
        let r := ydDiffRow (rkShape T hT) (rkShape Tx hTx)
        let c := rkLen T r
        let vx := rkGet Tx r c
        let vy := rkGet Ty r c
        (vx < vy →
          rkGet W r c = vx ∧
          rkDiffBox (rkShape Tx hTx) (rkShape W hW) = (r + 1, c) ∧
          rkGet W (r + 1) c = vy) ∧
        (vy < vx →
          rkGet W r c = vy ∧
          rkDiffBox (rkShape Tx hTx) (rkShape W hW) = (r, c + 1) ∧
          rkGet W r (c + 1) = vx)) := by
  induction n with
  | zero =>
    intro T hT x y hlen hx hy hne
    have hTnil : T = [] := List.eq_nil_of_length_eq_zero (by
      cases T with
      | nil => rfl
      | cons rw rs =>
        have hp := List.length_pos_of_ne_nil (hT.1 rw (by simp))
        simp only [List.flatten_cons, List.length_append] at hlen; omega)
    subst hTnil
    by_cases hxy : x < y
    · have hW : rkColIns [[x]] y = [[x], [y]] := by
        unfold rkColIns; rw [show rkTabTrans [[x]] = [[x]] by simp [rkTabTrans, rkLen, rkGet]]
        simp [rkRowIns, rkBump, rkGet, not_lt_of_gt hxy, rkTabTrans, rkLen, List.range_succ]
      have hW' : rkRowIns [[y]] x = [[x], [y]] := by simp [rkRowIns, rkBump, hxy]
      have hTx : rkRowIns [] x = [[x]] := rfl; have hTy : rkColIns [] y = [[y]] := rfl
      refine ⟨by simp [hTx, hTy, hW, hW'], fun _ => ?_⟩
      have hadd0 : ydAddable (rkShape [] hT) 0 := Or.inl rfl
      have hr : ydDiffRow (rkShape [] hT) (rkShape (rkRowIns [] x) (rkRowIns_isTab hT hx)) = 0 :=
        ydDiffRow_eq_of_eq hadd0 (by apply yd_ext; intro k; rw [ydRow_ydAddBox _ 0 hadd0 k, ydRow_rkShape, ydRow_rkShape]; cases k <;> simp [rkRowIns, rkLen])
      refine ⟨fun _ => ?_, fun h => by
        change rkGet (rkColIns [] y) (ydDiffRow _ _) _ < rkGet (rkRowIns [] x) (ydDiffRow _ _) _ at h
        rw [hr] at h; simp [rkGet, hTx, hTy, rkLen] at h; omega⟩
      have hadd1 : ydAddable (rkShape (rkRowIns [] x) (rkRowIns_isTab hT hx)) 1 := by
        right; rw [ydRow_rkShape, ydRow_rkShape]; simp [hTx, rkLen]
      have hd1 : ydDiffRow (rkShape (rkRowIns [] x) (rkRowIns_isTab hT hx))
          (rkShape (rkColIns (rkRowIns [] x) y) (rkColIns_isTab (rkRowIns_isTab hT hx) (fun hm =>
            (List.mem_cons.mp ((rkRowIns_perm [] x).mem_iff.mp hm)).elim (fun h => hne h.symm) hy))) = 1 := by
        apply ydDiffRow_eq_of_eq hadd1; apply yd_ext; intro k
        rw [ydRow_ydAddBox _ 1 hadd1 k, ydRow_rkShape, ydRow_rkShape]
        cases k with | zero => simp [hTx, hW, rkLen] | succ k' => cases k' <;> simp [hTx, hW, rkLen]
      refine ⟨by rw [hr, hTx, hW]; simp [rkGet, rkLen], ?_, by rw [hr, hTx, hTy, hW]; simp [rkGet, rkLen]⟩
      dsimp only [rkDiffBox]; apply Prod.ext (by rw [hr]; exact hd1) (by rw [ydRow_rkShape, hd1, hr]; simp [rkLen, hTx])
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) hne.symm
      have hW : rkColIns [[x]] y = [[y, x]] := by
        unfold rkColIns; rw [show rkTabTrans [[x]] = [[x]] by simp [rkTabTrans, rkLen, rkGet]]
        simp [rkRowIns, rkBump, rkGet, hyx, rkTabTrans, rkLen, List.range_succ]
      have hW' : rkRowIns [[y]] x = [[y, x]] := by simp [rkRowIns, rkBump, not_lt_of_gt hyx]
      have hTx : rkRowIns [] x = [[x]] := rfl; have hTy : rkColIns [] y = [[y]] := rfl
      refine ⟨by simp [hTx, hTy, hW, hW'], fun _ => ?_⟩
      have hadd0 : ydAddable (rkShape [] hT) 0 := Or.inl rfl
      have hr : ydDiffRow (rkShape [] hT) (rkShape (rkRowIns [] x) (rkRowIns_isTab hT hx)) = 0 :=
        ydDiffRow_eq_of_eq hadd0 (by apply yd_ext; intro k; rw [ydRow_ydAddBox _ 0 hadd0 k, ydRow_rkShape, ydRow_rkShape]; cases k <;> simp [rkRowIns, rkLen])
      refine ⟨fun h => by
        change rkGet (rkRowIns [] x) (ydDiffRow _ _) _ < rkGet (rkColIns [] y) (ydDiffRow _ _) _ at h
        rw [hr] at h; simp [rkGet, hTx, hTy, rkLen] at h; omega, fun _ => ?_⟩
      have hadd0x : ydAddable (rkShape (rkRowIns [] x) (rkRowIns_isTab hT hx)) 0 := Or.inl rfl
      have hd0 : ydDiffRow (rkShape (rkRowIns [] x) (rkRowIns_isTab hT hx))
          (rkShape (rkColIns (rkRowIns [] x) y) (rkColIns_isTab (rkRowIns_isTab hT hx) (fun hm =>
            (List.mem_cons.mp ((rkRowIns_perm [] x).mem_iff.mp hm)).elim (fun h => hne h.symm) hy))) = 0 := by
        apply ydDiffRow_eq_of_eq hadd0x; apply yd_ext; intro k
        rw [ydRow_ydAddBox _ 0 hadd0x k, ydRow_rkShape, ydRow_rkShape]
        cases k <;> simp [hTx, hW, rkLen]
      refine ⟨by rw [hr, hTx, hTy, hW]; simp [rkGet, rkLen], ?_, by rw [hr, hTx, hW]; simp [rkGet, rkLen]⟩
      dsimp only [rkDiffBox]; apply Prod.ext (by rw [hr]; exact hd0) (by rw [ydRow_rkShape, hd0, hr]; simp [rkLen, hTx])
  | succ n ih =>
    intro T hT x y hlen hx hy hne
    by_cases hTnil : T = []
    · exact ih T hT x y (by simp [hTnil]) hx hy hne
    · rcases rkExists_max_corner hT hTnil with ⟨T₀, hT₀, e, r₀, ha₀, hlt₀, hT_eq, hlen₀⟩
      have hx_T0 : ¬ rkMem T₀ x := fun h => hx (hT_eq ▸ (rkAddMax_mem_iff T₀ hT₀ e r₀ ha₀ x).mpr (Or.inr h))
      have hy_T0 : ¬ rkMem T₀ y := fun h => hy (hT_eq ▸ (rkAddMax_mem_iff T₀ hT₀ e r₀ ha₀ y).mpr (Or.inr h))
      have hxe_ne : x ≠ e := fun h => hx (hT_eq ▸ (rkAddMax_mem_iff T₀ hT₀ e r₀ ha₀ x).mpr (Or.inl h))
      have hye_ne : y ≠ e := fun h => hy (hT_eq ▸ (rkAddMax_mem_iff T₀ hT₀ e r₀ ha₀ y).mpr (Or.inl h))
      by_cases hgt_x : e < x ∧ y < x
      · -- Case 1: x is strictly largest
        have hlt_T : rkAllLt T x := fun z hz => by
          rcases (rkAddMax_mem_iff T₀ hT₀ e r₀ ha₀ z).mp (hT_eq ▸ hz) with rfl | hz0
          · exact hgt_x.1
          · exact lt_trans (hlt₀ z hz0) hgt_x.1
        have hTy := rkColIns_isTab hT hy
        have hlt_Ty : rkAllLt (rkColIns T y) x := fun z hz => by
          rcases (rkColIns_mem_iff hT hy z).mp hz with rfl | hzt
          · exact hgt_x.2
          · exact hlt_T z hzt
        have hTx_eq : rkRowIns T x = rkAddMax T x 0 := rkRowIns_append_max_self hlt_T
        have hW'_eq : rkRowIns (rkColIns T y) x = rkAddMax (rkColIns T y) x 0 :=
          rkRowIns_append_max_self hlt_Ty
        have hW_eq : rkColIns (rkRowIns T x) y = rkAddMax (rkColIns T y) x 0 := by
          rw [hTx_eq, rkColIns_addMax_clean hT (Or.inl rfl) hlt_T hgt_x.2 hy]
          set c := rkLen T 0
          have hcov := rkColIns_isCov' hT hy
          split_ifs with hc
          · have hrow0 : ydRow (ydTrans (rkShape (rkColIns T y) hTy)) (c + 1) = 0 := by
              apply Nat.eq_zero_of_not_pos; intro hpos
              have := (ydRow_ydTrans_gt_iff _ 0 (c + 1)).mp hpos
              rw [ydRow_of_isCov hcov 0, ydRow_rkShape] at this
              split_ifs at this <;> omega
            rw [hrow0]
          · have hrow0 : ydRow (ydTrans (rkShape (rkColIns T y) hTy)) c = 0 := by
              apply Nat.eq_zero_of_not_pos; intro hpos
              have h1 := (ydRow_ydTrans_gt_iff _ 0 c).mp hpos
              have hle : ydRow (ydTrans (rkShape T hT)) c = 0 := by
                apply Nat.eq_zero_of_not_pos; intro hp
                have := (ydRow_ydTrans_gt_iff _ 0 c).mp hp; rw [ydRow_rkShape] at this; omega
              have hcv : ydRow (ydTrans (rkShape (rkColIns T y) hTy)) c = ydRow (ydTrans (rkShape T hT)) c :=
                rkTrans_eq_of_cov_ne_col hcov (fun hce => hc (by
                  have h1 := (rkCol_inc_iff hcov c).mpr hce; exact h1))
              omega
            rw [hrow0]
        refine ⟨hW_eq.trans hW'_eq.symm, ?_⟩
        intro hsame
        have hdx : ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx)) = 0 := by
          have := rkShape_addMax T hT x 0 (Or.inl rfl) hlt_T
          apply ydDiffRow_eq_of_eq (Or.inl rfl)
          rw [← this]; apply yd_ext; intro k; simp [ydRow_rkShape, hTx_eq]
        have hvx : rkGet (rkRowIns T x) 0 (rkLen T 0) = x := by
          rw [hTx_eq, rkGet_addMax T hT x 0 (Or.inl rfl) 0 (rkLen T 0)
            (by rw [rkLen_addMax T hT x 0 (Or.inl rfl) 0]; simp)]
          simp
        have hd0 : ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) hTy) = 0 := by
          have := congrArg Prod.fst hsame; simpa [rkDiffBox, hdx] using this.symm
        have hlen_ty0 : rkLen (rkColIns T y) 0 = rkLen T 0 + 1 := by
          have := ydRow_of_isCov (rkColIns_isCov' hT hy) 0
          simp only [ydRow_rkShape, hd0, ite_true] at this; exact this
        have hvy_lt : rkGet (rkColIns T y) 0 (rkLen T 0) < x :=
          hlt_Ty _ ((rkMem_iff_pos _).mpr ⟨0, rkLen T 0, by omega, rfl⟩)
        refine ⟨fun h => absurd h (not_lt_of_gt (by rwa [hdx, hvx])), fun _ => ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hdx, hW_eq, rkGet_addMax _ hTy x 0 (Or.inl rfl) 0 (rkLen T 0)
            (by rw [rkLen_addMax _ hTy x 0 (Or.inl rfl) 0]; simp; omega)]
          simp [show rkLen T 0 ≠ rkLen (rkColIns T y) 0 by omega]
        · have hd_w0 : ydDiffRow (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx))
              (rkShape (rkColIns (rkRowIns T x) y) (rkColIns_isTab (rkRowIns_isTab hT hx) (fun hm =>
                (List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm)).elim (fun h => hne h.symm) hy))) = 0 := by
            apply ydDiffRow_eq_of_eq (Or.inl rfl); apply yd_ext; intro k
            rw [ydRow_rkShape, ydRow_ydAddBox _ 0 (Or.inl rfl) k, ydRow_rkShape, hW_eq,
                rkLen_addMax _ hTy x 0 (Or.inl rfl) k, hTx_eq, rkLen_addMax T hT x 0 (Or.inl rfl) k]
            have hcov := ydRow_of_isCov (rkColIns_isCov' hT hy) k
            rw [hd0, ydRow_rkShape, ydRow_rkShape] at hcov
            by_cases hk : k = 0
            · subst hk; simp only [ite_true] at hcov ⊢; omega
            · simp only [hk, Ne.symm hk, ite_false] at hcov ⊢; exact hcov
          dsimp only [rkDiffBox]; apply Prod.ext (by rw [hdx]; exact hd_w0)
          rw [ydRow_rkShape, hd_w0, hdx, hTx_eq, rkLen_addMax T hT x 0 (Or.inl rfl) 0]; simp
        · rw [hdx, hW_eq, rkGet_addMax _ hTy x 0 (Or.inl rfl) 0 (rkLen T 0 + 1)
            (by rw [rkLen_addMax _ hTy x 0 (Or.inl rfl) 0]; simp [hlen_ty0])]
          simp [hlen_ty0, hvx]
      · by_cases hgt_y : e < y ∧ x < y
        · -- Case 2: y is strictly largest
          have hlt_T : rkAllLt T y := fun z hz => by
            rcases (rkAddMax_mem_iff T₀ hT₀ e r₀ ha₀ z).mp (hT_eq ▸ hz) with rfl | hz0
            · exact hgt_y.1
            · exact lt_trans (hlt₀ z hz0) hgt_y.1
          have hTx := rkRowIns_isTab hT hx
          have hlt_Tx : rkAllLt (rkRowIns T x) y := fun z hz => by
            rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hz) with rfl | hzt
            · exact hgt_y.2
            · exact hlt_T z hzt
          have hadd_len : ydAddable (rkShape T hT) T.length := by
            by_cases h0 : T.length = 0
            · exact Or.inl h0
            · right; rw [ydRow_rkShape, ydRow_rkShape, (rkLen_eq_zero_iff hT T.length).mpr le_rfl]
              have hpos : 0 < T[T.length - 1].length := List.length_pos_of_ne_nil (hT.1 _ (List.getElem_mem (by omega)))
              simpa [rkLen, show T.length - 1 < T.length by omega] using hpos
          have hTy_eq : rkColIns T y = rkAddMax T y T.length := rkColIns_append_max_self hT hlt_T
          have hW_eq : rkColIns (rkRowIns T x) y = rkAddMax (rkRowIns T x) y (rkRowIns T x).length :=
            rkColIns_append_max_self hTx hlt_Tx
          have hW'_eq : rkRowIns (rkColIns T y) x = rkAddMax (rkRowIns T x) y (rkRowIns T x).length := by
            rw [hTy_eq, rkRowIns_addMax hT hadd_len hlt_T hgt_y.2]
            have hcov := rkRowIns_isCov hT hx
            split_ifs with hc
            · have hlen1 : (rkRowIns T x).length = T.length + 1 := by
                by_contra hne
                have := (rkLen_eq_zero_iff hTx T.length).mpr (by
                  have hle : (rkRowIns T x).length ≤ T.length + 1 := by
                    by_contra hgt; push Not at hgt
                    have hp : 0 < rkLen (rkRowIns T x) (T.length + 1) :=
                      Nat.pos_of_ne_zero (fun h0 => absurd ((rkLen_eq_zero_iff hTx _).mp h0) (by omega))
                    have h1 := ydRow_of_isCov hcov (T.length + 1)
                    simp only [ydRow_rkShape] at h1
                    have h0 := (rkLen_eq_zero_iff hT (T.length + 1)).mpr (by omega)
                    rw [h0] at h1
                    split_ifs at h1 with hd
                    · have h2 := ydRow_of_isCov hcov T.length
                      simp only [ydRow_rkShape, show T.length ≠ ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) hTx) by omega,
                                 ite_false] at h2; omega
                    · omega
                  omega)
                omega
              rw [hlen1]
            · have hlen1 : (rkRowIns T x).length = T.length := by
                have hge : T.length ≤ (rkRowIns T x).length := by
                  by_contra hlt; push Not at hlt
                  have h0 := (rkLen_eq_zero_iff hTx (T.length - 1)).mpr (by omega)
                  have hle : rkLen T (T.length - 1) ≤ rkLen (rkRowIns T x) (T.length - 1) := by
                    have := ydIsCov_le hcov (T.length - 1); simpa [ydRow_rkShape] using this
                  have hpos : 0 < rkLen T (T.length - 1) := by
                    by_contra h0'; push Not at h0'
                    have := (rkLen_eq_zero_iff hT (T.length - 1)).mp (Nat.eq_zero_of_le_zero h0')
                    omega
                  omega
                have hle : (rkRowIns T x).length ≤ T.length := by
                  by_contra hgt; push Not at hgt
                  have hpos : 0 < rkLen (rkRowIns T x) T.length :=
                    Nat.pos_of_ne_zero (fun h0 => absurd ((rkLen_eq_zero_iff hTx _).mp h0) (by omega))
                  have h1 := ydRow_of_isCov hcov T.length
                  simp only [ydRow_rkShape, (rkLen_eq_zero_iff hT T.length).mpr le_rfl] at h1
                  split_ifs at h1 with hd
                  · rw [(rkLen_eq_zero_iff hT T.length).mpr le_rfl] at hc; exact hc h1
                  · omega
                exact le_antisymm hle hge
              rw [hlen1]
          refine ⟨hW_eq.trans hW'_eq.symm, ?_⟩
          intro hsame
          have hdy : ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hy)) = T.length := by
            apply ydDiffRow_eq_of_eq hadd_len
            apply yd_ext; intro k
            rw [ydRow_rkShape, hTy_eq, rkLen_addMax T hT y T.length hadd_len k, ydRow_ydAddBox, ydRow_rkShape]
          have hdx : ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) hTx) = T.length := by
            have := congrArg Prod.fst hsame; simpa [rkDiffBox, hdy] using this
          have hc0 : rkLen T T.length = 0 := (rkLen_eq_zero_iff hT T.length).mpr le_rfl
          have hvy : rkGet (rkColIns T y) T.length 0 = y := by
            rw [hTy_eq, rkGet_addMax T hT y T.length hadd_len T.length 0
              (by rw [rkLen_addMax T hT y T.length hadd_len T.length, if_pos rfl, hc0]; omega)]
            simp [hc0]
          have hvx_lt : rkGet (rkRowIns T x) T.length 0 < y :=
            hlt_Tx _ ((rkMem_iff_pos _).mpr ⟨T.length, 0, by
              have h1 := ydRow_of_isCov (rkRowIns_isCov hT hx) T.length
              rw [hdx, if_pos rfl, ydRow_rkShape, ydRow_rkShape, hc0] at h1; omega, rfl⟩)
          refine ⟨fun _ => ?_, fun h => absurd h (not_lt_of_gt (by rwa [hdx, hc0, hvy]))⟩
          have hTx_len : (rkRowIns T x).length = T.length + 1 := by
            have h1 := ydRow_of_isCov (rkRowIns_isCov hT hx) T.length
            have h2 := ydRow_of_isCov (rkRowIns_isCov hT hx) (T.length + 1)
            rw [hdx, if_pos rfl, ydRow_rkShape, ydRow_rkShape, hc0] at h1
            rw [hdx, if_neg (by omega), ydRow_rkShape, ydRow_rkShape, (rkLen_eq_zero_iff hT (T.length + 1)).mpr (by omega)] at h2
            apply le_antisymm
            · by_contra hgt; push Not at hgt; have h0 := (rkLen_eq_zero_iff hTx (T.length + 1)).mp h2; omega
            · by_contra hlt; push Not at hlt; have h0 := (rkLen_eq_zero_iff hTx T.length).mpr (by omega); omega
          have hadd_tx : ydAddable (rkShape (rkRowIns T x) hTx) (T.length + 1) := by
            right; rw [ydRow_rkShape, ydRow_rkShape, show T.length + 1 - 1 = T.length by omega, (rkLen_eq_zero_iff hTx (T.length + 1)).mpr (by omega)]
            have h1 := ydRow_of_isCov (rkRowIns_isCov hT hx) T.length; rw [hdx, if_pos rfl, ydRow_rkShape, ydRow_rkShape, hc0] at h1; omega
          have hW_eq' : rkColIns (rkRowIns T x) y = rkAddMax (rkRowIns T x) y (T.length + 1) := by rw [hW_eq, hTx_len]
          refine ⟨?_, ?_, ?_⟩
          · rw [hdx, hc0, hW_eq', rkGet_addMax _ hTx y (T.length + 1) hadd_tx T.length 0
              (by rw [rkLen_addMax _ hTx y (T.length + 1) hadd_tx T.length, if_neg (by omega)]
                  have h1 := ydRow_of_isCov (rkRowIns_isCov hT hx) T.length; rw [hdx, if_pos rfl, ydRow_rkShape, ydRow_rkShape, hc0] at h1; omega)]; simp
          · have hd_wl : ydDiffRow (rkShape (rkRowIns T x) hTx)
                (rkShape (rkColIns (rkRowIns T x) y) (rkColIns_isTab hTx (fun hm =>
                  (List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm)).elim (fun h => hne h.symm) hy))) = T.length + 1 := by
              apply ydDiffRow_eq_of_eq hadd_tx; apply yd_ext; intro k
              rw [ydRow_rkShape, hW_eq', rkLen_addMax _ hTx y (T.length + 1) hadd_tx k, ydRow_ydAddBox _ (T.length + 1) hadd_tx k, ydRow_rkShape]
            rw [hdx, hc0]; dsimp only [rkDiffBox]
            apply Prod.ext hd_wl (by rw [ydRow_rkShape, hd_wl, (rkLen_eq_zero_iff hTx (T.length + 1)).mpr (by omega)])
          · rw [hdx, hc0, hW_eq', rkGet_addMax _ hTx y (T.length + 1) hadd_tx (T.length + 1) 0
              (by rw [rkLen_addMax _ hTx y (T.length + 1) hadd_tx (T.length + 1), if_pos rfl]; omega)]
            simp [(rkLen_eq_zero_iff hTx (T.length + 1)).mpr (by omega), hvy]
        · -- Case 3: e is strictly largest (x < e ∧ y < e)
          have hxe : x < e := by
            by_contra hge; push Not at hge
            have h1 : e < x := lt_of_le_of_ne hge hxe_ne.symm
            have h2 : y < x := by
              by_contra hgy; push Not at hgy
              exact hgt_y ⟨lt_trans h1 (lt_of_le_of_ne hgy hne), lt_of_le_of_ne hgy hne⟩
            exact hgt_x ⟨h1, h2⟩
          have hye : y < e := by
            by_contra hge; push Not at hge
            have h1 : e < y := lt_of_le_of_ne hge hye_ne.symm
            have h2 : x < y := by
              by_contra hgx; push Not at hgx
              exact hgt_x ⟨lt_trans h1 (lt_of_le_of_ne hgx hne.symm), lt_of_le_of_ne hgx hne.symm⟩
            exact hgt_y ⟨h1, h2⟩
          have hih := ih T₀ hT₀ x y (by omega) hx_T0 hy_T0 hne
          set Tx₀ := rkRowIns T₀ x
          set Ty₀ := rkColIns T₀ y
          set W₀ := rkColIns Tx₀ y
          have hTx₀ : rkIsTab Tx₀ := rkRowIns_isTab hT₀ hx_T0
          have hTy₀ : rkIsTab Ty₀ := rkColIns_isTab hT₀ hy_T0
          have hy_Tx₀ : ¬ rkMem Tx₀ y := by
            intro hm; rcases List.mem_cons.mp ((rkRowIns_perm T₀ x).mem_iff.mp hm) with rfl | ht
            · exact hne rfl
            · exact hy_T0 ht
          have hx_Ty₀ : ¬ rkMem Ty₀ x := by
            intro hm; rcases (rkColIns_mem_iff hT₀ hy_T0 x).mp hm with rfl | ht
            · exact hne rfl
            · exact hx_T0 ht
          have hW₀ : rkIsTab W₀ := rkColIns_isTab hTx₀ hy_Tx₀
          have hW₀_eq : W₀ = rkRowIns Ty₀ x := hih.1
          have hlt_Tx₀ : rkAllLt Tx₀ e := fun z hz => by
            rcases List.mem_cons.mp ((rkRowIns_perm T₀ x).mem_iff.mp hz) with rfl | ht
            · exact hxe
            · exact hlt₀ z ht
          have hlt_Ty₀ : rkAllLt Ty₀ e := fun z hz => by
            rcases (rkColIns_mem_iff hT₀ hy_T0 z).mp hz with rfl | ht
            · exact hye
            · exact hlt₀ z ht
          have hlt_W₀ : rkAllLt W₀ e := fun z hz => by
            rcases (rkColIns_mem_iff hTx₀ hy_Tx₀ z).mp hz with rfl | ht
            · exact hye
            · exact hlt_Tx₀ z ht
          set a := rkShape T₀ hT₀
          set b := rkShape Tx₀ hTx₀
          set c := rkShape Ty₀ hTy₀
          set d := rkShape W₀ hW₀
          have hcov_ab : ydIsCov a b := rkRowIns_isCov hT₀ hx_T0
          have hcov_ac : ydIsCov a c := rkColIns_isCov' hT₀ hy_T0
          have hcov_bd : ydIsCov b d := rkColIns_isCov' hTx₀ hy_Tx₀
          have hcov_cd : ydIsCov c d := by
            have h := rkRowIns_isCov hTy₀ hx_Ty₀
            convert h using 2
          set c₀ := rkLen T₀ r₀
          have hval_c0 : ydRow (ydTrans a) c₀ = r₀ := by have := rkVal_trans_col ha₀; rwa [ydRow_rkShape] at this
          let rL := if ydDiffRow a b = r₀ then r₀ + 1 else r₀
          have ha_rL : ydAddable b rL := by
            dsimp [rL]; split_ifs with h1
            · right; rw [ydRow_rkShape, ydRow_rkShape, show r₀ + 1 - 1 = r₀ by omega]
              have hrb := ydRow_of_isCov hcov_ab r₀; have hrb1 := ydRow_of_isCov hcov_ab (r₀ + 1)
              rw [if_pos h1.symm, ydRow_rkShape, ydRow_rkShape] at hrb
              rw [if_neg (by omega), ydRow_rkShape, ydRow_rkShape] at hrb1
              have hanti : rkLen T₀ (r₀ + 1) ≤ rkLen T₀ r₀ := rkLen_anti hT₀ (Nat.le_succ r₀); omega
            · cases ha₀ with
              | inl h0 => exact Or.inl h0
              | inr hlt' =>
                right; rw [ydRow_rkShape, ydRow_rkShape] at hlt' ⊢
                have hrb := ydRow_of_isCov hcov_ab r₀; rw [if_neg (Ne.symm h1), ydRow_rkShape, ydRow_rkShape] at hrb
                have hrb1 := ydIsCov_le hcov_ab (r₀ - 1); rw [ydRow_rkShape, ydRow_rkShape] at hrb1; omega
          have hTx_eq : rkRowIns T x = rkAddMax Tx₀ e rL := by rw [hT_eq, rkRowIns_eq_addMax_of_len_eq hT₀ ha₀ hlt₀ hxe hx_T0]; dsimp only [rL]; split_ifs <;> rfl
          let rR := if ydRow (ydTrans c) c₀ = ydRow (ydTrans a) c₀ + 1 then ydRow (ydTrans c) (c₀ + 1) else ydRow (ydTrans c) c₀
          have ha_rR : ydAddable c rR := by dsimp [rR]; split_ifs <;> exact rkAddable_trans_row c _
          have hTy_eq : rkColIns T y = rkAddMax Ty₀ e rR := by rw [hT_eq, rkColIns_addMax_clean hT₀ ha₀ hlt₀ hye hy_T0]; dsimp only [rR]; split_ifs <;> rfl
          set cL := rkLen Tx₀ rL
          let fL := if ydRow (ydTrans d) cL = ydRow (ydTrans b) cL + 1 then ydRow (ydTrans d) (cL + 1) else ydRow (ydTrans d) cL
          let fR := if ydDiffRow c d = rR then rR + 1 else rR
          have hW_eq : rkColIns (rkRowIns T x) y = rkAddMax W₀ e fL := by rw [hTx_eq, rkColIns_addMax_clean hTx₀ ha_rL hlt_Tx₀ hye hy_Tx₀]; dsimp only [fL]; split_ifs <;> rfl
          have hW'_eq : rkRowIns (rkColIns T y) x = rkAddMax W₀ e fR := by
            rw [hTy_eq, rkRowIns_eq_addMax_of_len_eq hTy₀ ha_rR hlt_Ty₀ hxe hx_Ty₀]
            have hsh_eq : rkShape (rkRowIns Ty₀ x) (rkRowIns_isTab hTy₀ hx_Ty₀) = d := by
              change rkShape (rkRowIns Ty₀ x) _ = rkShape W₀ hW₀; congr 1; exact hW₀_eq.symm
            by_cases hc : ydDiffRow c d = rR
            · rw [if_pos (by rwa [hsh_eq])]; dsimp only [fR]; rw [if_pos hc, hW₀_eq.symm]
            · rw [if_neg (by rwa [hsh_eq])]; dsimp only [fR]; rw [if_neg hc, hW₀_eq.symm]
          have ha_fL : ydAddable d fL := by dsimp [fL]; split_ifs <;> exact rkAddable_trans_row d _
          have hsubA : ydDiffRow a b = r₀ → ydDiffRow a c = r₀ →
              rkDiffBox b d = (r₀ + 1, ydRow a r₀) ∨ (rkDiffBox b d = (r₀, ydRow a r₀ + 1) ∧ ydDiffRow c d = r₀) := by
            intro hL0 hR0; have hsame0 : rkDiffBox a b = rkDiffBox a c := by simp [rkDiffBox, hL0, hR0]
            have hvne : rkGet Tx₀ r₀ c₀ ≠ rkGet Ty₀ r₀ c₀ := by
              have hne0 := rkRowCol_added_ne hT₀ hx_T0 hy_T0 hne hsame0
              dsimp only at hne0; rwa [show ydDiffRow (rkShape T₀ hT₀) (rkShape (rkRowIns T₀ x) _) = r₀ from hL0] at hne0
            rcases lt_or_gt_of_ne hvne with hlt_v | hgt_v
            · left; have hqL := ((hih.2 hsame0).1 (by rwa [show ydDiffRow (rkShape T₀ hT₀) (rkShape (rkRowIns T₀ x) _) = r₀ from hL0])).2.1
              rw [show ydDiffRow (rkShape T₀ hT₀) (rkShape (rkRowIns T₀ x) _) = r₀ from hL0] at hqL; rwa [ydRow_rkShape]
            · right; have hqL := ((hih.2 hsame0).2 (by rwa [show ydDiffRow (rkShape T₀ hT₀) (rkShape (rkRowIns T₀ x) _) = r₀ from hL0])).2.1
              rw [show ydDiffRow (rkShape T₀ hT₀) (rkShape (rkRowIns T₀ x) _) = r₀ from hL0] at hqL
              refine ⟨by rwa [ydRow_rkShape], ?_⟩
              have h1 := ydRow_of_isCov hcov_bd r₀
              rw [show ydDiffRow b d = r₀ from congrArg Prod.fst hqL, if_pos rfl, ydRow_of_isCov hcov_ab r₀, if_pos hL0.symm] at h1
              have h2 := ydRow_of_isCov hcov_cd r₀; rw [ydRow_of_isCov hcov_ac r₀, if_pos hR0.symm] at h2
              by_contra hne'; rw [if_neg (Ne.symm hne')] at h2; omega
          have hsubD : ydDiffRow a b ≠ r₀ → ydDiffRow a b = ydDiffRow a c → ydDiffRow b d ≠ r₀ := by
            intro hL0 hbc hbd0; have hsame0 : rkDiffBox a b = rkDiffBox a c := by simp [rkDiffBox, hbc]
            set rb := ydDiffRow a b; set cb := rkLen T₀ rb
            have hvne : rkGet Tx₀ rb cb ≠ rkGet Ty₀ rb cb := rkRowCol_added_ne hT₀ hx_T0 hy_T0 hne hsame0
            rcases lt_or_gt_of_ne hvne with hlt_v | hgt_v
            · have hqL := ((hih.2 hsame0).1 hlt_v).2.1
              have hbd_r : ydDiffRow b d = rb + 1 := congrArg Prod.fst hqL
              have hcb_eq : ydRow b (rb + 1) = cb := by
                have h2 := congrArg Prod.snd hqL; dsimp only [rkDiffBox] at h2
                rw [hbd_r] at h2; exact h2
              have hr0_eq : r₀ = rb + 1 := hbd0.symm.trans hbd_r
              have hcb_a : ydRow a r₀ = cb := by
                rw [hr0_eq] at *; rw [ydRow_of_isCov hcov_ab (rb + 1), if_neg (by omega)] at hcb_eq; exact hcb_eq
              cases ha₀ with
              | inl h0 => omega
              | inr hlt' =>
                have : ydRow a r₀ = ydRow a (r₀ - 1) := by rw [hcb_a, hr0_eq, show rb + 1 - 1 = rb by omega]; exact (ydRow_rkShape T₀ hT₀ rb).symm
                omega
            · exact hL0 ((congrArg Prod.fst ((hih.2 hsame0).2 hgt_v).2.1).symm.trans hbd0)
          have hfLR : fL = fR := by
            have h := rkComm_fLR_eq ha₀ hcov_ab hcov_ac hcov_bd hcov_cd hsubA hsubD
            have hc0_eq : ydRow a r₀ = c₀ := ydRow_rkShape T₀ hT₀ r₀; have hcL_eq : ydRow b rL = cL := ydRow_rkShape Tx₀ hTx₀ rL
            simpa only [fL, fR, rL, rR, hc0_eq, hcL_eq] using h
          refine ⟨hW_eq.trans (by rw [hfLR]; exact hW'_eq.symm), ?_⟩
          intro hsame
          have hshT : rkShape T hT = ydAddBox a r₀ ha₀ := by
            apply yd_ext; intro k
            rw [ydRow_rkShape, hT_eq, rkLen_addMax T₀ hT₀ e r₀ ha₀ k, ydRow_ydAddBox, ydRow_rkShape]
          have hshTx : rkShape (rkRowIns T x) (rkRowIns_isTab hT hx) = ydAddBox b rL ha_rL := by
            apply yd_ext; intro k
            rw [ydRow_rkShape, hTx_eq, rkLen_addMax Tx₀ hTx₀ e rL ha_rL k, ydRow_ydAddBox, ydRow_rkShape]
          have hshTy : rkShape (rkColIns T y) (rkColIns_isTab hT hy) = ydAddBox c rR ha_rR := by
            apply yd_ext; intro k
            rw [ydRow_rkShape, hTy_eq, rkLen_addMax Ty₀ hTy₀ e rR ha_rR k, ydRow_ydAddBox, ydRow_rkShape]
          have ha_fR : ydAddable d fR := by rwa [← hfLR]
          have hshW : rkShape (rkColIns (rkRowIns T x) y)
              (rkColIns_isTab (rkRowIns_isTab hT hx) (by
                intro hm; rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm) with rfl | ht
                · exact hne rfl
                · exact hy ht)) = ydAddBox d fR ha_fR := by
            apply yd_ext; intro k
            rw [ydRow_rkShape, hW_eq, hfLR, rkLen_addMax W₀ hW₀ e fR ha_fR k, ydRow_ydAddBox, ydRow_rkShape]
          have hdx_iff :
              (ydDiffRow a b = r₀ →
                ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx)) = r₀ + 1 ∧
                rkLen T (r₀ + 1) = ydRow a (r₀ + 1)) ∧
              (ydDiffRow a b ≠ r₀ →
                ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx)) = ydDiffRow a b ∧
                rkLen T (ydDiffRow a b) = ydRow a (ydDiffRow a b)) := by
            constructor
            · intro hL0
              have hrL1 : rL = r₀ + 1 := by simp [rL, hL0]
              have hd_eq : ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx)) = r₀ + 1 := by
                have hadd_T : ydAddable (rkShape T hT) (r₀ + 1) := by
                  rw [hshT]; right; rw [ydRow_ydAddBox a r₀ ha₀ (r₀ + 1), ydRow_ydAddBox a r₀ ha₀ (r₀ + 1 - 1),
                      show r₀ + 1 - 1 = r₀ by omega, if_neg (by omega), if_pos rfl]
                  have hanti : ydRow a (r₀ + 1) ≤ ydRow a r₀ := ydRow_anti a (Nat.le_succ r₀); omega
                apply ydDiffRow_eq_of_eq hadd_T
                apply yd_ext; intro k
                rw [hshTx, ydRow_ydAddBox b rL ha_rL k, ydRow_ydAddBox (rkShape T hT) (r₀ + 1) hadd_T k,
                    hshT, ydRow_ydAddBox a r₀ ha₀ k, ydRow_of_isCov hcov_ab k, hL0, hrL1]
              exact ⟨hd_eq, by rw [← ydRow_rkShape (hT := hT), hshT, ydRow_ydAddBox a r₀ ha₀ (r₀ + 1), if_neg (by omega)]⟩
            · intro hL0
              have hrL0 : rL = r₀ := by simp [rL, hL0]
              have hd_eq : ydDiffRow (rkShape T hT) (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx)) = ydDiffRow a b := by
                have hadd_T : ydAddable (rkShape T hT) (ydDiffRow a b) := by
                  rcases ydDiffRow_spec hcov_ab with ⟨had, _⟩
                  cases had with
                  | inl h0 => exact Or.inl h0
                  | inr hlt' =>
                    right; rw [hshT, ydRow_ydAddBox a r₀ ha₀ (ydDiffRow a b),
                               ydRow_ydAddBox a r₀ ha₀ (ydDiffRow a b - 1), if_neg hL0]
                    split_ifs <;> omega
                apply ydDiffRow_eq_of_eq hadd_T
                apply yd_ext; intro k
                rw [hshTx, ydRow_ydAddBox b rL ha_rL k, ydRow_ydAddBox (rkShape T hT) (ydDiffRow a b) hadd_T k,
                    hshT, ydRow_ydAddBox a r₀ ha₀ k, ydRow_of_isCov hcov_ab k]
                simp only [hrL0]; split_ifs <;> omega
              exact ⟨hd_eq, by rw [← ydRow_rkShape (hT := hT), hshT, ydRow_ydAddBox a r₀ ha₀ (ydDiffRow a b), if_neg hL0]⟩
          have hdy_iff :
              (ydDiffRow a c = r₀ →
                ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hy)) = rR ∧
                rkLen T rR = c₀ + 1 ∧ rR ≤ r₀) ∧
              (ydDiffRow a c ≠ r₀ →
                ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hy)) = ydDiffRow a c ∧
                rR = r₀ ∧ rkLen T (ydDiffRow a c) = ydRow a (ydDiffRow a c)) := by
            constructor
            · intro hR0
              have hc_inc : ydRow (ydTrans c) c₀ = ydRow (ydTrans a) c₀ + 1 :=
                (rkCol_inc_iff hcov_ac c₀).mpr (by rw [hR0]; exact ydRow_rkShape T₀ hT₀ r₀)
              have hrR_eq : rR = ydRow (ydTrans a) (c₀ + 1) := by
                dsimp only [rR]; rw [if_pos hc_inc, show c₀ = ydRow a r₀ from (ydRow_rkShape T₀ hT₀ r₀).symm,
                                     rkTrans_succ_eq_of_cov hcov_ac hR0]
              have hrR_le : rR ≤ r₀ := by
                rw [hrR_eq]; by_contra hgt; push Not at hgt
                have ht : c₀ + 1 < ydRow a r₀ := (ydRow_ydTrans_gt_iff a r₀ (c₀ + 1)).mp hgt
                have hc0_eq : ydRow a r₀ = c₀ := ydRow_rkShape T₀ hT₀ r₀; omega
              have hlen_T_rR : rkLen T rR = c₀ + 1 := by
                rw [← ydRow_rkShape (hT := hT), hshT, ydRow_ydAddBox a r₀ ha₀ rR]
                by_cases hre : rR = r₀
                · rw [if_pos hre, hre]; exact congrArg (· + 1) (ydRow_rkShape T₀ hT₀ r₀)
                · rw [if_neg hre]
                  have hge : c₀ + 1 ≤ ydRow a rR := by
                    cases ha₀ with
                    | inl h0 => omega
                    | inr hlt' =>
                      have hanti : ydRow a (r₀ - 1) ≤ ydRow a rR := ydRow_anti a (show rR ≤ r₀ - 1 by omega)
                      have hc0_eq : ydRow a r₀ = c₀ := ydRow_rkShape T₀ hT₀ r₀; omega
                  have hle : ydRow a rR ≤ c₀ + 1 := by
                    by_contra hgt; push Not at hgt
                    exact absurd ((ydRow_ydTrans_gt_iff a rR (c₀ + 1)).mpr hgt)
                      (by rw [← hrR_eq]; exact lt_irrefl _)
                  omega
              have hd_eq : ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hy)) = rR := by
                have hadd_T : ydAddable (rkShape T hT) rR := by
                  by_cases hre : rR = r₀
                  · rw [hre]
                    by_cases hz : r₀ = 0
                    · exact Or.inl hz
                    · right; rw [hshT, ydRow_ydAddBox, ydRow_ydAddBox, if_pos rfl, if_neg (by omega), show ydRow a r₀ = c₀ from ydRow_rkShape T₀ hT₀ r₀]
                      exact (ydRow_ydTrans_gt_iff a (r₀ - 1) (c₀ + 1)).mp (by rw [← hrR_eq]; omega)
                  · cases ha_rR with
                    | inl h0 => exact Or.inl h0
                    | inr hlt' =>
                      right; rw [hshT, ydRow_ydAddBox, ydRow_ydAddBox, if_neg hre, if_neg (by omega)]
                      rw [ydRow_of_isCov hcov_ac rR, hR0, if_neg hre,
                          ydRow_of_isCov hcov_ac (rR - 1), hR0, if_neg (by omega)] at hlt'
                      exact hlt'
                apply ydDiffRow_eq_of_eq hadd_T
                apply yd_ext; intro k
                rw [hshTy, ydRow_ydAddBox, ydRow_ydAddBox, hshT, ydRow_ydAddBox, ydRow_of_isCov hcov_ac, hR0]
              exact ⟨hd_eq, hlen_T_rR, hrR_le⟩
            · intro hR0
              have hnc : ydRow (ydTrans c) c₀ = r₀ := by
                rw [rkTrans_eq_of_cov_ne_col hcov_ac (fun hce => hR0 (by
                  have h1 := rkVal_trans_col (ydDiffRow_spec hcov_ac).1
                  rw [hce, hval_c0] at h1; exact h1.symm)), hval_c0]
              have hrR0 : rR = r₀ := by simp [rR, hnc, hval_c0]
              have hd_eq : ydDiffRow (rkShape T hT) (rkShape (rkColIns T y) (rkColIns_isTab hT hy)) = ydDiffRow a c := by
                have hadd_T : ydAddable (rkShape T hT) (ydDiffRow a c) := by
                  rcases ydDiffRow_spec hcov_ac with ⟨had, _⟩
                  cases had with
                  | inl h0 => exact Or.inl h0
                  | inr hlt' =>
                    right; rw [hshT, ydRow_ydAddBox, ydRow_ydAddBox, if_neg hR0]
                    split_ifs <;> omega
                apply ydDiffRow_eq_of_eq hadd_T
                apply yd_ext; intro k
                rw [hshTy, ydRow_ydAddBox, ydRow_ydAddBox, hshT, ydRow_ydAddBox, ydRow_of_isCov hcov_ac]
                simp only [hrR0]; split_ifs <;> omega
              exact ⟨hd_eq, hrR0, by rw [← ydRow_rkShape (hT := hT), hshT, ydRow_ydAddBox, if_neg hR0]⟩
          by_cases hL0 : ydDiffRow a b = r₀ <;> by_cases hR0 : ydDiffRow a c = r₀
          · rcases hdx_iff.1 hL0 with ⟨hdx_eq, hlen_r1⟩
            rcases hdy_iff.1 hR0 with ⟨hdy_eq, hlen_rR, _⟩
            have hsnd := congrArg Prod.snd hsame; dsimp only [rkDiffBox] at hsnd
            rw [ydRow_rkShape, ydRow_rkShape, hdx_eq, hdy_eq, hlen_r1, hlen_rR] at hsnd
            have hle : ydRow a (r₀ + 1) ≤ c₀ := by
              rw [show c₀ = ydRow a r₀ from (ydRow_rkShape T₀ hT₀ r₀).symm]; exact ydRow_anti a (Nat.le_succ r₀)
            omega
          · rcases hdx_iff.1 hL0 with ⟨hdx_eq, hlen_r1⟩
            rcases hdy_iff.2 hR0 with ⟨hdy_eq, hrR0, _⟩
            have hfst : r₀ + 1 = ydDiffRow a c := by
              have := congrArg Prod.fst hsame; simpa [rkDiffBox, hdx_eq, hdy_eq] using this
            have hswap := rkCov_square_swap hcov_ab hcov_ac hcov_bd hcov_cd (by rw [hL0, ← hfst]; omega)
            have hcd0 : ydDiffRow c d = r₀ := by simpa [rkDiffBox, hL0] using congrArg Prod.fst hswap.2
            have hbd1 : ydDiffRow b d = r₀ + 1 := (congrArg Prod.fst hswap.1).trans hfst.symm
            have hfR1 : fR = r₀ + 1 := by simp [fR, hcd0, hrR0]
            have hcL_eq : cL = ydRow a (r₀ + 1) := by
              show rkLen Tx₀ rL = ydRow a (r₀ + 1); rw [← ydRow_rkShape (hT := hTx₀), show rL = r₀ + 1 by simp [rL, hL0], ydRow_of_isCov hcov_ab, hL0, if_neg (by omega)]
            have hlen_w0 : rkLen W₀ (r₀ + 1) = cL + 1 := by
              rw [← ydRow_rkShape (hT := hW₀), ydRow_of_isCov hcov_bd, hbd1, if_pos rfl, ydRow_rkShape]
              change rkLen Tx₀ (r₀ + 1) + 1 = cL + 1; simp [rL, hL0, cL]
            have hb_len : rkLen Tx₀ (r₀ + 1) = cL := by
              rw [← ydRow_rkShape (hT := hTx₀), ydRow_of_isCov hcov_ab, hL0, if_neg (by omega), hcL_eq]
            have hvx_eq : rkGet (rkRowIns T x) (r₀ + 1) (rkLen T (r₀ + 1)) = e := by
              rw [hTx_eq, show rL = r₀ + 1 by simp [rL, hL0], hlen_r1, ← hcL_eq,
                  rkGet_addMax Tx₀ hTx₀ e (r₀ + 1) (by simpa [rL, hL0] using ha_rL) (r₀ + 1) cL
                    (by rw [rkLen_addMax Tx₀ hTx₀ e (r₀ + 1) (by simpa [rL, hL0] using ha_rL) (r₀ + 1), if_pos rfl, hb_len]; omega)]
              simp [hb_len]
            have hvy_eq : rkGet (rkColIns T y) (r₀ + 1) (rkLen T (r₀ + 1)) = rkGet Ty₀ (r₀ + 1) cL := by
              rw [hTy_eq, hrR0, hlen_r1, ← hcL_eq,
                  rkGet_addMax Ty₀ hTy₀ e r₀ (by simpa [hrR0] using ha_rR) (r₀ + 1) cL
                    (by rw [rkLen_addMax Ty₀ hTy₀ e r₀ (by simpa [hrR0] using ha_rR) (r₀ + 1), if_neg (by omega),
                            ← ydRow_rkShape (hT := hTy₀), ydRow_of_isCov hcov_ac, ← hfst, if_pos rfl, ← hcL_eq]; omega)]
              simp
            have hvy_lt : rkGet Ty₀ (r₀ + 1) cL < e :=
              hlt_Ty₀ _ ((rkMem_iff_pos _).mpr ⟨r₀ + 1, cL, by
                rw [← ydRow_rkShape (hT := hTy₀), ydRow_of_isCov hcov_ac, ← hfst, if_pos rfl, ← hcL_eq]; omega, rfl⟩)
            refine ⟨fun h => absurd h (by rw [hdx_eq, hvx_eq, hvy_eq]; exact not_lt_of_gt hvy_lt), fun _ => ?_⟩
            rw [hdx_eq, hlen_r1, ← hcL_eq]
            refine ⟨?_, ?_, ?_⟩
            · rw [show rkColIns (rkRowIns T x) y = rkAddMax W₀ e (r₀ + 1) by rw [hW_eq, hfLR, hfR1],
                  rkGet_addMax W₀ hW₀ e (r₀ + 1) (by rwa [← hfR1]) (r₀ + 1) cL
                    (by rw [rkLen_addMax W₀ hW₀ e (r₀ + 1) (by rwa [← hfR1]) (r₀ + 1), if_pos rfl, hlen_w0]; omega)]
              simp only [show ¬ cL = rkLen W₀ (r₀ + 1) by omega, ite_false]
              rw [hW₀_eq, rkRowIns_get_gt_diffRow hTy₀ hx_Ty₀ (by
                have hcd' : ydDiffRow c (rkShape (rkRowIns Ty₀ x) (rkRowIns_isTab hTy₀ hx_Ty₀)) = r₀ := by
                  rw [show rkShape (rkRowIns Ty₀ x) (rkRowIns_isTab hTy₀ hx_Ty₀) = d by change rkShape _ _ = rkShape W₀ hW₀; congr 1; exact hW₀_eq.symm]
                  exact hcd0
                rw [hcd']; omega)]
              rw [hlen_r1, ← hcL_eq] at hvy_eq; exact hvy_eq.symm
            · have hd_w1 : ydDiffRow (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx))
                  (rkShape (rkColIns (rkRowIns T x) y) (rkColIns_isTab (rkRowIns_isTab hT hx) (by
                    intro hm; rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm) with rfl | ht
                    · exact hne rfl
                    · exact hy ht))) = r₀ + 1 := by
                apply ydDiffRow_eq_of_eq (by
                  rw [hshTx]; right; rw [ydRow_ydAddBox, ydRow_ydAddBox, show rL = r₀ + 1 by simp [rL, hL0],
                      if_pos rfl, if_neg (by omega), show r₀ + 1 - 1 = r₀ by omega,
                      ydRow_of_isCov hcov_ab (r₀ + 1), hL0, if_neg (by omega),
                      ydRow_of_isCov hcov_ab r₀, hL0, if_pos rfl]
                  have h1 := ydRow_of_isCov hcov_ac (r₀ + 1); rw [← hfst, if_pos rfl] at h1
                  have h2 := ydRow_of_isCov hcov_ac r₀; rw [← hfst, if_neg (by omega)] at h2
                  have hle : ydRow a (r₀ + 1) + 1 ≤ ydRow a r₀ := by rw [← h1, ← h2]; exact ydRow_anti c (Nat.le_succ r₀)
                  omega)
                apply yd_ext; intro k
                rw [hshW, ydRow_ydAddBox d fR ha_fR k, ydRow_ydAddBox _ (r₀ + 1) _ k, hshTx, ydRow_ydAddBox b rL ha_rL k, show rL = r₀ + 1 by simp [rL, hL0], hfR1, ydRow_of_isCov hcov_bd, hbd1]
              dsimp only [rkDiffBox]; apply Prod.ext hd_w1
              rw [ydRow_rkShape, hd_w1, hTx_eq, show rL = r₀ + 1 by simp [rL, hL0],
                  rkLen_addMax Tx₀ hTx₀ e (r₀ + 1) (by simpa [rL, hL0] using ha_rL) (r₀ + 1), if_pos rfl, hb_len]
            · rw [show rkColIns (rkRowIns T x) y = rkAddMax W₀ e (r₀ + 1) by rw [hW_eq, hfLR, hfR1],
                  rkGet_addMax W₀ hW₀ e (r₀ + 1) (by rwa [← hfR1]) (r₀ + 1) (cL + 1)
                    (by rw [rkLen_addMax W₀ hW₀ e (r₀ + 1) (by rwa [← hfR1]) (r₀ + 1), if_pos rfl, hlen_w0]; omega)]
              simp [hlen_w0]; rw [hcL_eq, ← hlen_r1, hvx_eq]
          · rcases hdx_iff.2 hL0 with ⟨hdx_eq, hlen_rb⟩
            rcases hdy_iff.1 hR0 with ⟨hdy_eq, hlen_rR, hrR_le⟩
            have hfst : ydDiffRow a b = rR := by
              have := congrArg Prod.fst hsame; simpa [rkDiffBox, hdx_eq, hdy_eq] using this
            have hswap := rkCov_square_swap hcov_ab hcov_ac hcov_bd hcov_cd (by rw [hR0]; exact hL0)
            have hbd0 : ydDiffRow b d = r₀ := by simpa [rkDiffBox, hR0] using congrArg Prod.fst hswap.1
            have hfR1 : fR = rR + 1 := by simp [fR, show ydDiffRow c d = rR by rw [← hfst]; exact congrArg Prod.fst hswap.2]
            have hrR_lt : rR < r₀ := lt_of_le_of_ne hrR_le (by rwa [← hfst])
            have ha_rR_len : ydRow a rR = c₀ + 1 := by
              have h2 := congrArg Prod.snd hsame; dsimp only [rkDiffBox] at h2
              rw [ydRow_rkShape, ydRow_rkShape, hdx_eq, hdy_eq, hlen_rb, hlen_rR, hfst] at h2; exact h2
            have hlen_Tx0_rR : rkLen Tx₀ rR = c₀ + 2 := by
              rw [← ydRow_rkShape (hT := hTx₀), ydRow_of_isCov hcov_ab, hfst, if_pos rfl, ha_rR_len]
            have hlen_s_eq : rR + 1 ≠ r₀ → ydRow a (rR + 1) = c₀ + 1 := fun hre => by
              have hge : c₀ + 1 ≤ ydRow a (rR + 1) := by
                cases ha₀ with
                | inl h0 => omega
                | inr hlt' =>
                  have := ydRow_anti a (show rR + 1 ≤ r₀ - 1 by omega)
                  rw [ydRow_rkShape T₀ hT₀ r₀] at hlt'; omega
              have hle : ydRow a (rR + 1) ≤ c₀ + 1 := by rw [← ha_rR_len]; exact ydRow_anti a (Nat.le_succ rR)
              omega
            have hvx_eq : rkGet (rkRowIns T x) rR (rkLen T rR) = rkGet Tx₀ rR (c₀ + 1) := by
              rw [hTx_eq, show rL = r₀ by simp [rL, hL0], ← hfst, hlen_rb, hfst, ha_rR_len,
                  rkGet_addMax Tx₀ hTx₀ e r₀ (by simpa [rL, hL0] using ha_rL) rR (c₀ + 1)
                    (by rw [rkLen_addMax Tx₀ hTx₀ e r₀ (by simpa [rL, hL0] using ha_rL) rR,
                            if_neg (by omega), hlen_Tx0_rR]; omega)]
              simp [show rR ≠ r₀ by omega]
            have hvy_eq : rkGet (rkColIns T y) rR (rkLen T rR) = e := by
              have hc_len : rkLen Ty₀ rR = c₀ + 1 := by
                rw [← ydRow_rkShape (hT := hTy₀), ydRow_of_isCov hcov_ac, hR0, if_neg (by omega), ha_rR_len]
              rw [hTy_eq, hlen_rR,
                  rkGet_addMax Ty₀ hTy₀ e rR ha_rR rR (c₀ + 1)
                    (by rw [rkLen_addMax Ty₀ hTy₀ e rR ha_rR rR, if_pos rfl, hc_len]; omega)]
              simp [hc_len]
            have hvx_lt : rkGet Tx₀ rR (c₀ + 1) < e :=
              hlt_Tx₀ _ ((rkMem_iff_pos _).mpr ⟨rR, c₀ + 1, by rw [hlen_Tx0_rR]; omega, rfl⟩)
            refine ⟨fun _ => ?_, fun h => absurd h (by rw [hdx_eq, hfst, hvx_eq, hvy_eq]; exact not_lt_of_gt hvx_lt)⟩
            have hlen_w0_s : rkLen W₀ (rR + 1) = c₀ + 1 := by
              rw [← ydRow_rkShape (hT := hW₀), ydRow_of_isCov hcov_bd, hbd0]
              by_cases hre : rR + 1 = r₀
              · rw [if_pos hre, ydRow_of_isCov hcov_ab, hfst, if_neg (by omega), hre]; exact congrArg (· + 1) (ydRow_rkShape T₀ hT₀ r₀)
              · rw [if_neg hre, ydRow_of_isCov hcov_ab, hfst, if_neg (by omega)]; exact hlen_s_eq hre
            rw [hdx_eq, hlen_rb, hfst, ha_rR_len]
            refine ⟨?_, ?_, ?_⟩
            · rw [show rkColIns (rkRowIns T x) y = rkAddMax W₀ e (rR + 1) by rw [hW_eq, hfLR, hfR1],
                  rkGet_addMax W₀ hW₀ e (rR + 1) (by rwa [← hfR1]) rR (c₀ + 1)
                    (by rw [rkLen_addMax W₀ hW₀ e (rR + 1) (by rwa [← hfR1]) rR, if_neg (by omega),
                            ← ydRow_rkShape (hT := hW₀), ydRow_of_isCov hcov_bd, hbd0, if_neg (by omega),
                            ydRow_rkShape, hlen_Tx0_rR]; omega)]
              simp only [show rR ≠ rR + 1 by omega, ite_false]
              rw [rkColIns_get_gt_diffCol hTx₀ hy_Tx₀ (by rw [hlen_Tx0_rR]; omega) (by
                rw [hbd0, ydRow_of_isCov hcov_ab, hfst, if_neg (by omega), ydRow_rkShape T₀ hT₀ r₀]; omega)]
              rw [← hfst, hlen_rb, hfst, ha_rR_len] at hvx_eq; exact hvx_eq.symm
            · have hd_ws : ydDiffRow (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx))
                  (rkShape (rkColIns (rkRowIns T x) y) (rkColIns_isTab (rkRowIns_isTab hT hx) (by
                    intro hm; rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm) with rfl | ht
                    · exact hne rfl
                    · exact hy ht))) = rR + 1 := by
                apply ydDiffRow_eq_of_eq (by
                  rw [hshTx]; right; rw [ydRow_ydAddBox, ydRow_ydAddBox, show rL = r₀ by simp [rL, hL0]]
                  by_cases hre : rR + 1 = r₀
                  · rw [if_pos hre, if_neg (by omega), show rR + 1 - 1 = rR by omega,
                        ydRow_of_isCov hcov_ab rR, hfst, if_pos rfl,
                        ydRow_of_isCov hcov_ab (rR + 1), hfst, if_neg (by omega), ha_rR_len, hre, ydRow_rkShape T₀ hT₀ r₀]; omega
                  · rw [if_neg hre, if_neg (by omega), show rR + 1 - 1 = rR by omega,
                        ydRow_of_isCov hcov_ab rR, hfst, if_pos rfl,
                        ydRow_of_isCov hcov_ab (rR + 1), hfst, if_neg (by omega), ha_rR_len, hlen_s_eq hre]; omega)
                apply yd_ext; intro k
                rw [hshW, ydRow_ydAddBox d fR ha_fR k, ydRow_ydAddBox _ (rR + 1) _ k, hshTx, ydRow_ydAddBox b rL ha_rL k, show rL = r₀ by simp [rL, hL0], hfR1, ydRow_of_isCov hcov_bd, hbd0]
              dsimp only [rkDiffBox]; apply Prod.ext hd_ws
              rw [ydRow_rkShape, hd_ws, hTx_eq, show rL = r₀ by simp [rL, hL0], rkLen_addMax Tx₀ hTx₀ e r₀ (by simpa [rL, hL0] using ha_rL) (rR + 1)]
              by_cases hre : rR + 1 = r₀
              · rw [if_pos hre, ← ydRow_rkShape (hT := hTx₀), ydRow_of_isCov hcov_ab, hfst, if_neg (by omega), hre]; exact congrArg (· + 1) (ydRow_rkShape T₀ hT₀ r₀)
              · rw [if_neg hre, ← ydRow_rkShape (hT := hTx₀), ydRow_of_isCov hcov_ab, hfst, if_neg (by omega)]; exact hlen_s_eq hre
            · rw [show rkColIns (rkRowIns T x) y = rkAddMax W₀ e (rR + 1) by rw [hW_eq, hfLR, hfR1],
                  rkGet_addMax W₀ hW₀ e (rR + 1) (by rwa [← hfR1]) (rR + 1) (c₀ + 1)
                    (by rw [rkLen_addMax W₀ hW₀ e (rR + 1) (by rwa [← hfR1]) (rR + 1), if_pos rfl, hlen_w0_s]; omega)]
              simp [hlen_w0_s]; rw [hlen_rR] at hvy_eq; exact hvy_eq.symm
          · rcases hdx_iff.2 hL0 with ⟨hdx_eq, hlen_rb⟩
            rcases hdy_iff.2 hR0 with ⟨hdy_eq, hrR0, _⟩
            have hsame0 : rkDiffBox a b = rkDiffBox a c := by
              have h1 := congrArg Prod.fst hsame; simp only [rkDiffBox, ydRow_rkShape, hdx_eq, hdy_eq] at h1
              simp [rkDiffBox, h1]
            have hcd_ne0 : ydDiffRow c d ≠ r₀ := by
              intro heq
              have h1 := ydRow_of_isCov hcov_cd r₀
              rw [heq, if_pos rfl, ydRow_of_isCov hcov_ac r₀, if_neg (Ne.symm hR0)] at h1
              have hbd0 : ydDiffRow b d = r₀ := by
                have h2 := ydRow_of_isCov hcov_bd r₀
                rw [ydRow_of_isCov hcov_ab r₀, if_neg (Ne.symm hL0)] at h2
                by_contra hne'; rw [if_neg (Ne.symm hne')] at h2; omega
              exact hsubD hL0 (congrArg Prod.fst hsame0) hbd0
            have hfR0 : fR = r₀ := by dsimp only [fR]; rw [if_neg (hrR0.symm ▸ hcd_ne0), hrR0]
            have hbd_ne0 : ydDiffRow b d ≠ r₀ := by
              intro hbd0
              have h1 := ydRow_of_isCov hcov_bd r₀
              rw [hbd0, if_pos rfl, ydRow_of_isCov hcov_ab r₀, if_neg (Ne.symm hL0)] at h1
              have h2 := ydRow_of_isCov hcov_cd r₀
              rw [if_neg (Ne.symm hcd_ne0), ydRow_of_isCov hcov_ac r₀, if_neg (Ne.symm hR0)] at h2; omega
            set rb := ydDiffRow a b; set cb := rkLen T₀ rb
            have hrL0_eq : rL = r₀ := by dsimp only [rL]; rw [if_neg hL0]
            have ha_r0_b : ydAddable b r₀ := by rwa [← hrL0_eq]
            have ha_r0_c : ydAddable c r₀ := by rwa [← hrR0]
            have ha_r0_d : ydAddable d r₀ := by rwa [← hfR0]
            have hcb_yd : ydRow a rb = cb := ydRow_rkShape T₀ hT₀ rb
            have hvx_eq : rkGet (rkRowIns T x) rb (rkLen T rb) = rkGet Tx₀ rb cb := by
              rw [hTx_eq, hrL0_eq, hlen_rb, hcb_yd,
                  rkGet_addMax Tx₀ hTx₀ e r₀ ha_r0_b rb cb
                    (by rw [rkLen_addMax Tx₀ hTx₀ e r₀ ha_r0_b rb, if_neg hL0,
                            ← ydRow_rkShape (hT := hTx₀), ydRow_of_isCov hcov_ab, if_pos rfl, ydRow_rkShape]; omega)]
              rw [if_neg (fun h => hL0 h.1)]
            have hvy_eq : rkGet (rkColIns T y) rb (rkLen T rb) = rkGet Ty₀ rb cb := by
              rw [hTy_eq, hrR0, hlen_rb, hcb_yd,
                  rkGet_addMax Ty₀ hTy₀ e r₀ ha_r0_c rb cb
                    (by rw [rkLen_addMax Ty₀ hTy₀ e r₀ ha_r0_c rb, if_neg hL0,
                            ← ydRow_rkShape (hT := hTy₀), ydRow_of_isCov hcov_ac,
                            show ydDiffRow a c = rb from (congrArg Prod.fst hsame0).symm, if_pos rfl, ydRow_rkShape]; omega)]
              rw [if_neg (fun h => hL0 h.1)]
            have hih2 := hih.2 hsame0
            have hdx_W : ydDiffRow (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx))
                (rkShape (rkColIns (rkRowIns T x) y)
                  (rkColIns_isTab (rkRowIns_isTab hT hx) (by
                    intro hm; rcases List.mem_cons.mp ((rkRowIns_perm T x).mem_iff.mp hm) with rfl | ht
                    · exact hne rfl
                    · exact hy ht))) = ydDiffRow b d := by
              have hadd_b : ydAddable (rkShape (rkRowIns T x) (rkRowIns_isTab hT hx)) (ydDiffRow b d) := by
                rcases ydDiffRow_spec hcov_bd with ⟨had, _⟩
                cases had with
                | inl h0 => exact Or.inl h0
                | inr hlt' =>
                  right; rw [hshTx, ydRow_ydAddBox b rL ha_rL (ydDiffRow b d), ydRow_ydAddBox b rL ha_rL (ydDiffRow b d - 1),
                             hrL0_eq, if_neg hbd_ne0]; split_ifs <;> omega
              apply ydDiffRow_eq_of_eq hadd_b
              apply yd_ext; intro k
              rw [hshW, ydRow_ydAddBox d fR ha_fR k, ydRow_ydAddBox _ (ydDiffRow b d) hadd_b k,
                  hshTx, ydRow_ydAddBox b rL ha_rL k, hrL0_eq, hfR0, ydRow_of_isCov hcov_bd k]
              split_ifs <;> omega
            have hbd_in : ∀ r c, c < rkLen W₀ r → r ≠ r₀ →
                rkGet (rkColIns (rkRowIns T x) y) r c = rkGet W₀ r c := fun r c hc hrne => by
              rw [show rkColIns (rkRowIns T x) y = rkAddMax W₀ e r₀ by rw [hW_eq, hfLR, hfR0],
                  rkGet_addMax W₀ hW₀ e r₀ ha_r0_d r c
                    (by rw [rkLen_addMax W₀ hW₀ e r₀ ha_r0_d r, if_neg hrne]; exact hc)]
              rw [if_neg (fun h => hrne h.1)]
            have hget_W_rb : rkGet (rkColIns (rkRowIns T x) y) rb cb = rkGet W₀ rb cb := by
              have hlen_w_rb : cb < rkLen W₀ rb := by
                have hle := ydIsCov_le hcov_bd rb
                rw [ydRow_of_isCov hcov_ab rb, if_pos rfl, ydRow_rkShape, ydRow_rkShape] at hle; omega
              exact hbd_in rb cb hlen_w_rb hL0
            have hTx_len_eq : ∀ r, r ≠ r₀ → rkLen (rkRowIns T x) r = rkLen Tx₀ r := fun r hrne => by
              rw [hTx_eq, hrL0_eq, rkLen_addMax Tx₀ hTx₀ e r₀ ha_r0_b r, if_neg hrne]
            have hvx' : rkGet (rkRowIns T x) rb cb = rkGet Tx₀ rb cb := by rwa [hlen_rb, hcb_yd] at hvx_eq
            have hvy' : rkGet (rkColIns T y) rb cb = rkGet Ty₀ rb cb := by rwa [hlen_rb, hcb_yd] at hvy_eq
            dsimp only; rw [hdx_eq, hlen_rb, hcb_yd]
            refine ⟨fun hlt_v => ?_, fun hgt_v => ?_⟩
            · rcases hih2.1 (by rwa [hvx', hvy'] at hlt_v) with ⟨h1, h2, h3⟩
              have hbd_r : ydDiffRow b d = rb + 1 := congrArg Prod.fst h2
              have hr1_ne : rb + 1 ≠ r₀ := by rwa [← hbd_r]
              have hcb_len : ydRow b (rb + 1) = cb := by have h2s := congrArg Prod.snd h2; dsimp only [rkDiffBox] at h2s; rw [hbd_r] at h2s; exact h2s
              refine ⟨by rw [hget_W_rb, hvx']; exact h1,
                      by dsimp only [rkDiffBox]; apply Prod.ext (hdx_W.trans hbd_r); rw [ydRow_rkShape, hdx_W, hbd_r, hTx_len_eq (rb + 1) hr1_ne, ← ydRow_rkShape (hT := hTx₀)]; exact hcb_len,
                      ?_⟩
              have hcb_in : cb < rkLen W₀ (rb + 1) := by rw [← ydRow_rkShape (hT := hW₀), ydRow_of_isCov hcov_bd, hbd_r, if_pos rfl, hcb_len]; omega
              rw [hbd_in (rb + 1) cb hcb_in hr1_ne, hvy']; exact h3
            · rcases hih2.2 (by rwa [hvx', hvy'] at hgt_v) with ⟨h1, h2, h3⟩
              have hbd_r : ydDiffRow b d = rb := congrArg Prod.fst h2
              have hcb1_len : ydRow b rb = cb + 1 := by have h2s := congrArg Prod.snd h2; dsimp only [rkDiffBox] at h2s; rw [hbd_r] at h2s; exact h2s
              refine ⟨by rw [hget_W_rb, hvy']; exact h1,
                      by dsimp only [rkDiffBox]; apply Prod.ext (hdx_W.trans hbd_r); rw [ydRow_rkShape, hdx_W, hbd_r, hTx_len_eq rb hL0, ← ydRow_rkShape (hT := hTx₀)]; exact hcb1_len,
                      ?_⟩
              have hcb1_in : cb + 1 < rkLen W₀ rb := by
                rw [← ydRow_rkShape (hT := hW₀), ydRow_of_isCov hcov_bd, hbd_r, if_pos rfl, hcb1_len]; omega
              rw [hbd_in rb (cb + 1) hcb1_in hL0, hvx']; exact h3

-- === MODULE: M07c_LDS.lean ===
-- ============================================================
-- M07c_LDS.lean: rkRowInsAll l = rkColInsAll l.reverse & LDS = length
-- ============================================================

def rkColInsAll (l : List ℕ) : Tab := l.foldl rkColIns []

lemma rkColIns_perm_of_isTab {T : Tab} {x : ℕ} (hT : rkIsTab T) (hnot : ¬ rkMem T x) :
    (rkColIns T x).flatten.Perm (x :: T.flatten) := by
  have h1 := (List.perm_ext_iff_of_nodup (rkColIns_isTab hT hnot).2.2.2.2
    (List.nodup_cons.mpr ⟨hnot, hT.2.2.2.2⟩)).mpr
  apply h1
  intro y
  exact (rkColIns_mem_iff hT hnot y).trans (by simp [rkMem])

lemma rkColInsAll_isTab_and_perm {l : List ℕ} (hnd : l.Nodup) :
    rkIsTab (rkColInsAll l) ∧ (rkColInsAll l).flatten.Perm l := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨⟨by simp [rkColInsAll], by simp [rkColInsAll], by simp [rkColInsAll],
            fun _ _ h => by simp [rkColInsAll] at h, by simp [rkColInsAll]⟩, by simp [rkColInsAll]⟩
  | append_singleton l x ih =>
    have hndl := (List.nodup_append.mp hnd).1
    have hx_not : x ∉ l := fun h => (List.nodup_append.mp hnd).2.2 x h x (by simp) rfl
    rcases ih hndl with ⟨hT, hp⟩
    have hnot : ¬ rkMem (rkColInsAll l) x := fun h => hx_not (hp.mem_iff.mp h)
    unfold rkColInsAll
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨rkColIns_isTab hT hnot, ?_⟩
    exact (rkColIns_perm_of_isTab hT hnot).trans
      ((List.Perm.cons x hp).trans (List.perm_append_singleton x l).symm)

lemma rkColInsAll_isTab {l : List ℕ} (hnd : l.Nodup) : rkIsTab (rkColInsAll l) :=
  (rkColInsAll_isTab_and_perm hnd).1

lemma rkColInsAll_perm {l : List ℕ} (hnd : l.Nodup) : (rkColInsAll l).flatten.Perm l :=
  (rkColInsAll_isTab_and_perm hnd).2

lemma rkRowIns_colInsAll_comm {l : List ℕ} {x : ℕ} (hnd : (x :: l).Nodup) :
    rkRowIns (rkColInsAll l) x = rkColInsAll (x :: l) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [rkColInsAll, rkRowIns, rkColIns, rkTabTrans, rkLen, rkGet]
  | append_singleton l y ih =>
    have hnd' : (x :: l).Nodup := by
      rw [List.nodup_cons] at hnd ⊢
      exact ⟨fun hm => hnd.1 (List.mem_append_left _ hm), (List.nodup_append.mp hnd.2).1⟩
    have hT := rkColInsAll_isTab (List.nodup_cons.mp hnd').2
    have hnd_ly := (List.nodup_cons.mp hnd).2
    have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have hx_T : ¬ rkMem (rkColInsAll l) x := fun h =>
      (List.nodup_cons.mp hnd').1 ((rkColInsAll_perm (List.nodup_cons.mp hnd').2).mem_iff.mp h)
    have hy_T : ¬ rkMem (rkColInsAll l) y := fun h =>
      (List.nodup_append.mp hnd_ly).2.2 y ((rkColInsAll_perm (List.nodup_cons.mp hnd').2).mem_iff.mp h) y (by simp) rfl
    have hcomm := (rkRowColComm_strong (rkColInsAll l).flatten.length (rkColInsAll l) hT x y
      le_rfl hx_T hy_T hxy).1
    have h1 : rkColInsAll (l ++ [y]) = rkColIns (rkColInsAll l) y := by
      unfold rkColInsAll; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h2 : rkColInsAll (x :: (l ++ [y])) = rkColIns (rkColInsAll (x :: l)) y := by
      unfold rkColInsAll; rw [show x :: (l ++ [y]) = (x :: l) ++ [y] from rfl,
                              List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h1, h2, ← hcomm, ih hnd']

lemma rkRowInsAll_eq_colInsAll_rev {l : List ℕ} (hnd : l.Nodup) :
    rkRowInsAll l = rkColInsAll l.reverse := by
  induction l using List.reverseRecOn with
  | nil => simp [rkRowInsAll, rkColInsAll]
  | append_singleton l x ih =>
    have hndl := (List.nodup_append.mp hnd).1
    have hx_not : x ∉ l := fun h => (List.nodup_append.mp hnd).2.2 x h x (by simp) rfl
    have hnd_rev : (x :: l.reverse).Nodup :=
      List.nodup_cons.mpr ⟨by simpa using hx_not, List.nodup_reverse.mpr hndl⟩
    unfold rkRowInsAll
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        show l.foldl rkRowIns [] = rkRowInsAll l from rfl, ih hndl,
        rkRowIns_colInsAll_comm hnd_rev, List.reverse_append, List.reverse_singleton]; rfl

lemma rkColInsAll_eq_trans_rowInsAll {l : List ℕ} (hnd : l.Nodup) :
    rkColInsAll l = rkTabTrans (rkRowInsAll l) := by
  induction l using List.reverseRecOn with
  | nil => simp [rkColInsAll, rkRowInsAll, rkTabTrans, rkLen]
  | append_singleton l x ih =>
    have hndl := (List.nodup_append.mp hnd).1
    unfold rkColInsAll rkRowInsAll
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    change rkColIns (rkColInsAll l) x = rkTabTrans (rkRowIns (rkRowInsAll l) x)
    rw [ih hndl, rkColIns, rkTabTrans_invol (rkRowInsAll_isTab hndl)]

def IsDecSubseq (l s : List ℕ) : Prop := s.Sublist l ∧ s.Pairwise (· > ·)

lemma rkLDS_iff_length {l : List ℕ} (hnd : l.Nodup) (k : ℕ) :
    (∃ s, IsDecSubseq l s ∧ s.length = k) ↔ k ≤ (rkRowInsAll l).length := by
  have hrev_nd : l.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hlen_eq : (rkRowInsAll l).length = rkLen (rkRowInsAll l.reverse) 0 := by
    rw [rkRowInsAll_eq_colInsAll_rev hnd, rkColInsAll_eq_trans_rowInsAll hrev_nd]
    have hT := rkRowInsAll_isTab hrev_nd
    rw [show (rkTabTrans (rkRowInsAll l.reverse)).length =
          (rkShape (rkTabTrans (rkRowInsAll l.reverse)) (rkTabTrans_isTab hT)).val.length by
          simp [rkShape],
        rkShape_tabTrans hT, ydTrans_length, ydRow_rkShape]
  rw [hlen_eq, ← rkLIS_iff_row0 hrev_nd k]
  constructor
  · rintro ⟨s, ⟨hsub, hpw⟩, hlen⟩
    refine ⟨s.reverse, ⟨List.reverse_sublist.mpr hsub, ?_⟩, by simpa using hlen⟩
    rw [List.pairwise_reverse]; exact hpw
  · rintro ⟨s, ⟨hsub, hpw⟩, hlen⟩
    refine ⟨s.reverse, ⟨?_, ?_⟩, by simpa using hlen⟩
    · simpa using List.reverse_sublist.mpr hsub
    · rw [List.pairwise_reverse]; exact hpw

-- === MODULE: M08_Main.lean ===
-- ============================================================
-- M08_Main.lean: Partition-Arc bijection & Audit.A7519.claim_1
-- ============================================================


-- Reachability relation generated by a valid arc set (directed edges i → j with i < j)
def paFwdReach {n : ℕ} (A : Finset (Fin n × Fin n)) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ A) i j

def paReach {n : ℕ} (A : Finset (Fin n × Fin n)) (i j : Fin n) : Prop :=
  Relation.EqvGen (fun a b => (a, b) ∈ A) i j

-- Forward reachability is monotone and unique-next
lemma paFwdReach_le {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A)
    {i j : Fin n} (h : paFwdReach A i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (hA.1 _ hstep))

-- Under ValidArcs (out-deg ≤ 1, in-deg ≤ 1), EqvGen decomposes as FwdReach ∨ FwdReach.symm!
lemma paReach_iff_fwd {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A) (i j : Fin n) :
    paReach A i j ↔ paFwdReach A i j ∨ paFwdReach A j i := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inl (Relation.ReflTransGen.single hab)
    | refl a => exact Or.inl Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · -- a →* b and c →* b: must compare via unique incoming edges!
        have hcomp : ∀ x y z, paFwdReach A x z → paFwdReach A y z →
            paFwdReach A x y ∨ paFwdReach A y x := by
          intro x y z hxz hyz
          induction hxz generalizing y with
          | refl => exact Or.inr hyz
          | tail hxu huz ihx =>
            rcases hyz.cases_tail with rfl | ⟨v, hyv, hvz⟩
            · exact Or.inl (Relation.ReflTransGen.tail hxu huz)
            · have heq := hA.2.2 _ _ _ huz hvz; subst heq; exact ihx y hyv
        exact hcomp a c b h1 h2
      · -- b →* a and b →* c: unique outgoing edges!
        have htail : ∀ z₁ z₂, paFwdReach A z₁ z₂ → ∀ w₂, paFwdReach A z₁ w₂ →
            paFwdReach A z₂ w₂ ∨ paFwdReach A w₂ z₂ := by
          intro z₁ z₂ hz
          induction hz using Relation.ReflTransGen.head_induction_on with
          | refl => intro w₂ hw; exact Or.inl hw
          | head hstep hrest ihz =>
            intro w₂ hw
            rcases hw.cases_head with rfl | ⟨w', hstep', hw'⟩
            · exact Or.inr (Relation.ReflTransGen.head hstep hrest)
            · have heq := hA.2.1 _ _ _ hstep hstep'
              subst heq; exact ihz w₂ hw'
        exact htail b a h1 c h2
      · exact Or.inr (h2.trans h1)
  · rintro (h | h)
    · induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)
    · apply Relation.EqvGen.symm
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

lemma paFwdReach_first_step {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A)
    {i j k : Fin n} (hij : (i, j) ∈ A) (hik : paFwdReach A i k) (hlt : i < k) : j ≤ k := by
  rcases hik.cases_head with rfl | ⟨j', hstep, hrest⟩
  · exact absurd hlt (lt_irrefl _)
  · have heq := hA.2.1 _ _ _ hij hstep
    subst heq
    exact paFwdReach_le hA hrest

-- Partition built from a valid arc set
noncomputable def arcsToPart (n : ℕ) (A : Finset (Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun i : Fin n => Finset.univ.filter (fun j : Fin n => paReach A i j))

lemma arcsToPart_isPartition {n : ℕ} {A : Finset (Fin n × Fin n)} :
    Audit.A7519.IsPartition (arcsToPart n A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩
  · intro B hB C hC hne
    rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
    refine Finset.disjoint_left.mpr ?_
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    apply hne
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hiy; exact Relation.EqvGen.trans _ _ _ hxj (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxi) hiy)
    · intro hjy; exact Relation.EqvGen.trans _ _ _ hxi (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxj) hjy)
  · ext i
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨Finset.univ.filter (fun j => paReach A i j), Finset.mem_image_of_mem _ (Finset.mem_univ i),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩

lemma arcsToPart_prel {n : ℕ} {A : Finset (Fin n × Fin n)} (i j : Fin n) :
    Audit.A7519.prel (arcsToPart n A) i j ↔ paReach A i j := by
  constructor
  · rintro ⟨B, hB, hi, hj⟩
    rcases Finset.mem_image.mp hB with ⟨k, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi) hj
  · intro h
    refine ⟨Finset.univ.filter (fun x => paReach A i x),
            Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩
    · simp [h]

lemma arcsToPart_arcs {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A) :
    Audit.A7519.arcs (arcsToPart n A) = A := by
  ext ⟨i, j⟩
  simp only [Audit.A7519.arcs, Finset.mem_filter, Finset.mem_univ, true_and, arcsToPart_prel]
  constructor
  · rintro ⟨hij, hreach, hmin⟩
    rw [paReach_iff_fwd hA] at hreach
    rcases hreach with hfwd | hbwd
    · rcases hfwd.cases_head with rfl | ⟨j', hstep, hrest⟩
      · exact absurd hij (lt_irrefl _)
      · by_cases hjj' : j' = j
        · subst hjj'; exact hstep
        · have hj'_lt : j' < j := lt_of_le_of_ne (paFwdReach_le hA hrest) hjj'
          have hnot := hmin j' (hA.1 _ hstep) hj'_lt
          exact absurd ((paReach_iff_fwd hA i j').mpr (Or.inl (Relation.ReflTransGen.single hstep))) hnot
    · have := paFwdReach_le hA hbwd; exact absurd hij (not_lt_of_ge this)
  · intro hmem
    refine ⟨hA.1 _ hmem, (paReach_iff_fwd hA i j).mpr (Or.inl (Relation.ReflTransGen.single hmem)), ?_⟩
    intro k hik hkj hreach
    rw [paReach_iff_fwd hA] at hreach
    rcases hreach with hfwd | hbwd
    · have := paFwdReach_first_step hA hmem hfwd hik
      exact absurd hkj (not_lt_of_ge this)
    · have := paFwdReach_le hA hbwd; exact absurd hik (not_lt_of_ge this)

lemma arcsToPart_minSet {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A) :
    Audit.A7519.minSet (arcsToPart n A) = arcMinSet n A := by
  ext j
  simp only [Audit.A7519.minSet, arcMinSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, hB, hjB, hmin⟩ i hij
    have hreach : paReach A i j := (arcsToPart_prel i j).mp ⟨B, hB, by
      rcases Finset.mem_image.mp hB with ⟨k, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjB ⊢
      exact Relation.EqvGen.trans _ _ _ hjB (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hij)), hjB⟩
    have hiB : i ∈ B := by
      rcases Finset.mem_image.mp hB with ⟨k, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjB ⊢
      exact Relation.EqvGen.trans _ _ _ hjB (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hij))
    exact absurd (hA.1 _ hij) (not_lt_of_ge (hmin i hiB))
  · intro hno
    refine ⟨Finset.univ.filter (fun x => paReach A j x),
            Finset.mem_image_of_mem _ (Finset.mem_univ j),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩, ?_⟩
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [paReach_iff_fwd hA] at hx
    rcases hx with hfwd | hbwd
    · exact paFwdReach_le hA hfwd
    · rcases hbwd.cases_tail with rfl | ⟨u, _, huj⟩
      · exact le_rfl
      · exact absurd huj (hno u)

lemma arcsToPart_maxSet {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A) :
    Audit.A7519.maxSet (arcsToPart n A) = arcMaxSet n A := by
  ext i
  simp only [Audit.A7519.maxSet, arcMaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, hB, hiB, hmax⟩ j hij
    have hjB : j ∈ B := by
      rcases Finset.mem_image.mp hB with ⟨k, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiB ⊢
      exact Relation.EqvGen.trans _ _ _ hiB (Relation.EqvGen.rel _ _ hij)
    exact absurd (hA.1 _ hij) (not_lt_of_ge (hmax j hjB))
  · intro hno
    refine ⟨Finset.univ.filter (fun x => paReach A i x),
            Finset.mem_image_of_mem _ (Finset.mem_univ i),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩, ?_⟩
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [paReach_iff_fwd hA] at hx
    rcases hx with hfwd | hbwd
    · rcases hfwd.cases_head with rfl | ⟨u, hiu, _⟩
      · exact le_rfl
      · exact absurd hiu (hno u)
    · exact paFwdReach_le hA hbwd

-- Conversely, Audit.A7519.arcs P is a ValidArcs with matching minSet/maxSet and P = arcsToPart (arcs P)
lemma part_arcs_valid {n : ℕ} {P : Finset (Finset (Fin n))} (hP : Audit.A7519.IsPartition P) :
    ValidArcs n (Audit.A7519.arcs P) ∧
    arcMinSet n (Audit.A7519.arcs P) = Audit.A7519.minSet P ∧
    arcMaxSet n (Audit.A7519.arcs P) = Audit.A7519.maxSet P ∧
    arcsToPart n (Audit.A7519.arcs P) = P := by
  have hmem_uniq : ∀ i B₁ B₂, B₁ ∈ P → B₂ ∈ P → i ∈ B₁ → i ∈ B₂ → B₁ = B₂ := by
    intro i B₁ B₂ h1 h2 hi1 hi2
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 B₁ h1 B₂ h2 hne) hi1 hi2
  have hprel_symm : ∀ i j, Audit.A7519.prel P i j → Audit.A7519.prel P j i := by
    rintro i j ⟨B, hB, hi, hj⟩; exact ⟨B, hB, hj, hi⟩
  have hprel_trans : ∀ i j k, Audit.A7519.prel P i j → Audit.A7519.prel P j k →
      Audit.A7519.prel P i k := by
    rintro i j k ⟨B₁, h1, hi, hj1⟩ ⟨B₂, h2, hj2, hk⟩
    have := hmem_uniq j B₁ B₂ h1 h2 hj1 hj2; subst this
    exact ⟨B₁, h1, hi, hk⟩
  have hprel_refl : ∀ i, Audit.A7519.prel P i i := by
    intro i
    have hi : i ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨B, hB, hiB⟩
    exact ⟨B, hB, hiB, hiB⟩
  have hvalid : ValidArcs n (Audit.A7519.arcs P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨i, j⟩ h; exact (Finset.mem_filter.mp h).2.1
    · intro i j₁ j₂ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hij1, hp1, hmin1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hij2, hp2, hmin2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin2 j₁ hij1 hlt hp1
      · exact hmin1 j₂ hij2 hgt hp2
    · intro i₁ i₂ j h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hi1j, hp1, hmin1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hi2j, hp2, hmin2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin1 i₂ hlt hi2j (hprel_trans i₁ j i₂ hp1 (hprel_symm i₂ j hp2))
      · exact hmin2 i₁ hgt hi1j (hprel_trans i₂ j i₁ hp2 (hprel_symm i₁ j hp1))
  have hreach_iff : ∀ i j, paReach (Audit.A7519.arcs P) i j ↔ Audit.A7519.prel P i j := by
    intro i j
    constructor
    · intro h
      induction h with
      | rel a b hab => exact (Finset.mem_filter.mp hab).2.2.1
      | refl a => exact hprel_refl a
      | symm _ _ _ ih => exact hprel_symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact hprel_trans _ _ _ ih1 ih2
    · intro hp
      -- By strong induction on j.val - i.val (for i ≤ j)!
      have hfwd : ∀ d (a b : Fin n), a ≤ b → b.val - a.val = d →
          Audit.A7519.prel P a b → paReach (Audit.A7519.arcs P) a b := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro a b hab hd hpr
          by_cases heq : a = b
          · subst heq; exact Relation.EqvGen.refl a
          · have hlt : a < b := lt_of_le_of_ne hab heq
            let S_ab := Finset.univ.filter (fun k : Fin n => a < k ∧ k ≤ b ∧ Audit.A7519.prel P a k)
            have hne : S_ab.Nonempty := ⟨b, by simp [S_ab, hlt, hpr]⟩
            let m := S_ab.min' hne
            have hm_mem : m ∈ S_ab := Finset.min'_mem S_ab hne
            rcases (Finset.mem_filter.mp hm_mem).2 with ⟨ham, hmb, hpm⟩
            have harc : (a, m) ∈ Audit.A7519.arcs P := by
              simp only [Audit.A7519.arcs, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨ham, hpm, ?_⟩
              intro k hak hkm hpk
              have hk_mem : k ∈ S_ab := by simp [S_ab, hak, le_trans (le_of_lt hkm) hmb, hpk]
              exact absurd hkm (not_lt_of_ge (Finset.min'_le S_ab k hk_mem))
            have hrest := ih (b.val - m.val) (by omega) m b hmb rfl (hprel_trans m a b (hprel_symm a m hpm) hpr)
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ harc) hrest
      by_cases hij : i ≤ j
      · exact hfwd (j.val - i.val) i j hij rfl hp
      · exact Relation.EqvGen.symm _ _ (hfwd (i.val - j.val) j i (le_of_not_ge hij) rfl (hprel_symm i j hp))
  have hpart_eq : arcsToPart n (Audit.A7519.arcs P) = P := by
    ext B
    constructor
    · intro hB
      rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
      rcases hprel_refl i with ⟨B₀, hB₀, hiB₀, _⟩
      have heq : Finset.univ.filter (fun j => paReach (Audit.A7519.arcs P) i j) = B₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hreach_iff]
        constructor
        · rintro ⟨B₁, hB₁, hi1, hj1⟩
          rwa [← hmem_uniq i B₀ B₁ hB₀ hB₁ hiB₀ hi1] at hj1
        · intro hj; exact ⟨B₀, hB₀, hiB₀, hj⟩
      rwa [heq]
    · intro hB
      rcases hP.1 B hB with ⟨i, hiB⟩
      have heq : Finset.univ.filter (fun j => paReach (Audit.A7519.arcs P) i j) = B := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hreach_iff]
        constructor
        · rintro ⟨B₁, hB₁, hi1, hj1⟩
          rwa [← hmem_uniq i B B₁ hB hB₁ hiB hi1] at hj1
        · intro hj; exact ⟨B, hB, hiB, hj⟩
      rw [← heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨hvalid, ?_, ?_, hpart_eq⟩
  · rw [← arcsToPart_minSet hvalid, hpart_eq]
  · rw [← arcsToPart_maxSet hvalid, hpart_eq]

-- Generic helper: any sublist of l.filterMap f comes from a sublist of l in order
lemma paSublist_filterMap {α β : Type*} {l : List α} {f : α → Option β} {s : List β}
    (h : s.Sublist (l.filterMap f)) :
    ∃ rs : List α, rs.Sublist l ∧ rs.map f = s.map some := by
  induction l generalizing s with
  | nil =>
    simp at h; subst h; exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons a l ih =>
    rw [List.filterMap_cons] at h
    cases hf : f a with
    | none =>
      rw [hf] at h
      rcases ih h with ⟨rs, hsub, hmap⟩
      exact ⟨rs, hsub.trans (List.sublist_cons_self a l), hmap⟩
    | some b =>
      rw [hf] at h
      cases h with
      | cons _ h' =>
        rcases ih h' with ⟨rs, hsub, hmap⟩
        exact ⟨rs, hsub.trans (List.sublist_cons_self a l), hmap⟩
      | cons_cons _ h' =>
        rcases ih h' with ⟨rs, hsub, hmap⟩
        exact ⟨a :: rs, List.Sublist.cons_cons a hsub, by simp [hf, hmap]⟩

-- Sublist of rkArcEList n A r r ↔ strictly increasing sequence of arcs in [0, r) × [r, n)
lemma paArcEList_sublist_iff {n : ℕ} {A : Finset (Fin n × Fin n)} (hA : ValidArcs n A)
    {r : ℕ} (hr : r ≤ n) {s : List ℕ} {k : ℕ} :
    (s.Sublist (rkArcEList n A r r) ∧ s.length = k) ↔
      ∃ i j : Fin k → Fin n,
        (∀ t, (i t, j t) ∈ A) ∧ StrictMono i ∧
        (∀ t, (i t).val < r) ∧ (∀ t, r ≤ (j t).val) ∧
        (∀ t, s.getD t.val 0 = n - 1 - (j t).val) ∧ s.length = k := by
  let f : ℕ → Option ℕ := fun row =>
    if hrow : row < n then
      if h : ∃ c : Fin n, r ≤ c.val ∧ (⟨row, hrow⟩, c) ∈ A then
        some (n - 1 - (Classical.choose h).val)
      else none
    else none
  constructor
  · rintro ⟨hsub, hslen⟩
    rcases paSublist_filterMap (f := f) hsub with ⟨rs, hsub_r, hmap⟩
    have hrslen : rs.length = k := by
      have := congrArg List.length hmap; simp [hslen] at this; exact this
    have hpw_rs : rs.Pairwise (· < ·) := List.pairwise_lt_range.sublist hsub_r
    have hget_f : ∀ t : Fin k, f (rs[t.val]'(by omega)) = some (s[t.val]'(by omega)) := by
      intro t
      have := congrArg (fun l => l[t.val]?) hmap
      simp [(show t.val < rs.length by omega), (show t.val < s.length by omega)] at this
      exact this
    have hrow_spec : ∀ t : Fin k, ∃ c : Fin n, (rs[t.val]'(by omega)) < n ∧
        r ≤ c.val ∧ (⟨rs[t.val]'(by omega), by
          have := List.mem_range.mp (hsub_r.subset (List.getElem_mem (l := rs) (n := t.val) (by omega))); omega⟩, c) ∈ A ∧
        s[t.val]'(by omega) = n - 1 - c.val := by
      intro t
      have hf := hget_f t
      dsimp only [f] at hf
      split_ifs at hf with hrow hex
      simp at hf
      have hc := Classical.choose_spec hex
      exact ⟨Classical.choose hex, hrow, hc.1, hc.2, hf.symm⟩
    let ifn : Fin k → Fin n := fun t =>
      ⟨rs[t.val]'(by omega), lt_of_lt_of_le (List.mem_range.mp (hsub_r.subset (List.getElem_mem (by omega)))) hr⟩
    let jfn : Fin k → Fin n := fun t => Classical.choose (hrow_spec t)
    have hspec : ∀ t : Fin k, (ifn t, jfn t) ∈ A ∧ (ifn t).val < r ∧ r ≤ (jfn t).val ∧
        s.getD t.val 0 = n - 1 - (jfn t).val := by
      intro t
      rcases Classical.choose_spec (hrow_spec t) with ⟨_, hge, hmem, heq⟩
      refine ⟨hmem, List.mem_range.mp (hsub_r.subset (List.getElem_mem (by omega))), hge, ?_⟩
      simpa [show t.val < s.length by omega] using heq
    refine ⟨ifn, jfn, fun t => (hspec t).1, ?_, fun t => (hspec t).2.1, fun t => (hspec t).2.2.1,
            fun t => (hspec t).2.2.2, hslen⟩
    intro a b hab
    exact List.pairwise_iff_getElem.mp hpw_rs a.val b.val (by omega) (by omega) hab
  · rintro ⟨ifn, jfn, harcs, hmono, hlt_r, hge_r, hs_eq, hslen⟩
    let rs : List ℕ := (List.range k).map (fun t => if ht : t < k then (ifn ⟨t, ht⟩).val else 0)
    have hsub_r : rs.Sublist (List.range r) := by
      have hsub_of_lt : ∀ (m : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, x < m) → l.Sublist (List.range m) := by
        intro m; induction m with
        | zero => intro l _ hlt; cases l with | nil => exact .slnil | cons a _ => exact absurd (hlt a (by simp)) (by omega)
        | succ m ih =>
          intro l hpw hlt; rw [List.range_succ]
          rcases l.eq_nil_or_concat with rfl | ⟨l', a, rfl⟩
          · exact List.nil_sublist _
          · simp only [List.concat_eq_append] at hpw hlt ⊢
            rcases List.pairwise_append.mp hpw with ⟨hpw', _, hlast⟩
            by_cases ha : a = m
            · subst ha; exact (ih l' hpw' (fun x hx => hlast x hx a (by simp))).append (.cons_cons _ .slnil)
            · exact (ih (l' ++ [a]) hpw (fun x hx => by
                have hlt_a := hlt a (by simp)
                rcases List.mem_append.mp hx with h | h
                · exact lt_of_lt_of_le (hlast x h a (by simp)) (by omega)
                · simp at h; subst h; omega)).trans (List.sublist_append_left _ _)
      apply hsub_of_lt
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro a b ha hb hab
        have ha' : a < k := List.mem_range.mp ha
        have hb' : b < k := List.mem_range.mp hb
        simp only [ha', hb', dite_true]
        exact hmono (show (⟨a, ha'⟩ : Fin k) < ⟨b, hb'⟩ from hab)
      · intro x hx
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        have ht' : t < k := List.mem_range.mp ht
        simp only [ht', dite_true]
        exact hlt_r ⟨t, ht'⟩
    have hmap_eq : rs.filterMap f = s := by
      apply List.ext_getElem
      · have hlen : (rs.filterMap f).length = k := by
          have hall : rs.map f = s.map some := by
            apply List.ext_getElem (by simp [rs, hslen])
            intro t ht1 ht2
            have ht' : t < k := by simp [rs] at ht1; exact ht1
            have hi_lt : (ifn ⟨t, ht'⟩).val < n := (ifn ⟨t, ht'⟩).isLt
            have hex : ∃ c : Fin n, r ≤ c.val ∧ (⟨(ifn ⟨t, ht'⟩).val, hi_lt⟩, c) ∈ A :=
              ⟨jfn ⟨t, ht'⟩, hge_r ⟨t, ht'⟩, harcs ⟨t, ht'⟩⟩
            have hst := hs_eq ⟨t, ht'⟩
            have hst' : s[t]'(by omega) = n - 1 - (jfn ⟨t, ht'⟩).val := by
              simpa [show t < s.length by omega] using hst
            simp [rs, ht', f, hi_lt, hex, hst']
            have heq := hA.2.1 _ _ _ (Classical.choose_spec hex).2 (harcs ⟨t, ht'⟩)
            simp [heq]
          have : rs.filterMap f = s := by
            have := congrArg (List.filterMap id) hall
            simpa [List.filterMap_map, List.filterMap_some] using this
          rw [this, hslen]
        omega
      · intro t ht1 ht2
        have hall : rs.map f = s.map some := by
          apply List.ext_getElem (by simp [rs, hslen])
          intro t' ht1' ht2'
          have ht'' : t' < k := by simp [rs] at ht1'; exact ht1'
          have hi_lt : (ifn ⟨t', ht''⟩).val < n := (ifn ⟨t', ht''⟩).isLt
          have hex : ∃ c : Fin n, r ≤ c.val ∧ (⟨(ifn ⟨t', ht''⟩).val, hi_lt⟩, c) ∈ A :=
            ⟨jfn ⟨t', ht''⟩, hge_r ⟨t', ht''⟩, harcs ⟨t', ht''⟩⟩
          have hst' : s[t']'(by omega) = n - 1 - (jfn ⟨t', ht''⟩).val := by
            simpa [show t' < s.length by omega] using hs_eq ⟨t', ht''⟩
          simp [rs, ht'', f, hi_lt, hex, hst']
          have heq := hA.2.1 _ _ _ (Classical.choose_spec hex).2 (harcs ⟨t', ht''⟩)
          simp [heq]
        have hfm : rs.filterMap f = s := by
          have := congrArg (List.filterMap id) hall
          simpa [List.filterMap_map, List.filterMap_some] using this
        simp [hfm]
    exact ⟨hmap_eq ▸ hsub_r.filterMap f, hslen⟩

-- Connect cr and ne to max length / max row0 of fwdGrid on the diagonal!
lemma hasCrossing_iff_exists_r {n : ℕ} {P : Finset (Finset (Fin n))} (hP : Audit.A7519.IsPartition P)
    (k : ℕ) :
    Audit.A7519.HasCrossing P k ↔
      ∃ r : Fin (n + 1), k ≤ (fwdGrid n (Audit.A7519.arcs P) r.val r.val).val.length := by
  have hvalid := (part_arcs_valid hP).1
  constructor
  · rintro ⟨i, j, harcs, hmono_i, hmono_j, hij⟩
    cases k with
    | zero => exact ⟨⟨0, Nat.zero_lt_succ n⟩, Nat.zero_le _⟩
    | succ k' =>
      set r := (j ⟨0, Nat.zero_lt_succ k'⟩).val
      refine ⟨⟨r, by omega⟩, ?_⟩
      rw [rkFomin_eq_rsk_shape n _ hvalid r r (by omega)]
      have hsh : (rkShape (rkRowInsAll (rkArcEList n (Audit.A7519.arcs P) r r))
            (rkRowInsAll_isTab (rkArcEList_nodup n _ hvalid r r))).val.length =
          (rkRowInsAll (rkArcEList n (Audit.A7519.arcs P) r r)).length := by simp [rkShape]
      rw [hsh, ← rkLDS_iff_length (rkArcEList_nodup n _ hvalid r r) (k' + 1)]
      let s := (List.range (k' + 1)).map (fun t =>
        if ht : t < k' + 1 then n - 1 - (j ⟨t, ht⟩).val else 0)
      have hsub := (paArcEList_sublist_iff hvalid (r := r) (by omega) (s := s) (k := k' + 1)).mpr
        ⟨i, j, harcs, hmono_i, fun t => hij t ⟨0, Nat.zero_lt_succ k'⟩,
         fun t => by
           rcases eq_or_lt_of_le (Nat.zero_le t.val) with h0 | hp
           · have : t = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext h0.symm; rw [this]
           · exact le_of_lt (hmono_j (show (⟨0, Nat.zero_lt_succ k'⟩ : Fin (k' + 1)) < t from hp)),
         fun t => by simp only [s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range t.isLt, Option.map_some, Option.getD_some, dif_pos t.isLt], by simp [s]⟩
      refine ⟨s, ⟨hsub.1, ?_⟩, hsub.2⟩
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro a b ha hb hab
      have ha' : a < k' + 1 := List.mem_range.mp ha
      have hb' : b < k' + 1 := List.mem_range.mp hb
      simp only [ha', hb', dite_true]
      have hlt : (j ⟨a, ha'⟩).val < (j ⟨b, hb'⟩).val :=
        hmono_j (show (⟨a, ha'⟩ : Fin (k' + 1)) < ⟨b, hb'⟩ from hab)
      have hbn := (j ⟨b, hb'⟩).isLt
      omega
  · rintro ⟨r, hk⟩
    rw [rkFomin_eq_rsk_shape n _ hvalid r.val r.val (by omega)] at hk
    have hsh : (rkShape (rkRowInsAll (rkArcEList n (Audit.A7519.arcs P) r.val r.val))
          (rkRowInsAll_isTab (rkArcEList_nodup n _ hvalid r.val r.val))).val.length =
        (rkRowInsAll (rkArcEList n (Audit.A7519.arcs P) r.val r.val)).length := by simp [rkShape]
    rw [hsh, ← rkLDS_iff_length (rkArcEList_nodup n _ hvalid r.val r.val) k] at hk
    rcases hk with ⟨s, ⟨hsub, hpw⟩, hslen⟩
    rcases (paArcEList_sublist_iff hvalid (by omega) (s := s) (k := k)).mp ⟨hsub, hslen⟩ with
      ⟨ifn, jfn, harcs, hmono_i, hlt_r, hge_r, hs_eq, _⟩
    refine ⟨ifn, jfn, harcs, hmono_i, ?_, fun a b => show (ifn a).val < (jfn b).val from lt_of_lt_of_le (hlt_r a) (hge_r b)⟩
    intro a b hab
    have hgt : s.getD a.val 0 > s.getD b.val 0 := by
      have := List.pairwise_iff_getElem.mp hpw a.val b.val (by omega) (by omega) hab
      simpa [show a.val < s.length by omega, show b.val < s.length by omega] using this
    rw [hs_eq a, hs_eq b] at hgt
    have han := (jfn a).isLt
    have hbn := (jfn b).isLt
    show (jfn a).val < (jfn b).val
    omega

lemma hasNesting_iff_exists_r {n : ℕ} {P : Finset (Finset (Fin n))} (hP : Audit.A7519.IsPartition P)
    (k : ℕ) :
    Audit.A7519.HasNesting P k ↔
      ∃ r : Fin (n + 1), k ≤ ydRow (fwdGrid n (Audit.A7519.arcs P) r.val r.val) 0 := by
  have hvalid := (part_arcs_valid hP).1
  constructor
  · rintro ⟨i, j, harcs, hmono_i, hanti_j, hij⟩
    cases k with
    | zero => exact ⟨⟨0, Nat.zero_lt_succ n⟩, Nat.zero_le _⟩
    | succ k' =>
      set r := (j ⟨k', Nat.lt_succ_self k'⟩).val
      refine ⟨⟨r, by omega⟩, ?_⟩
      rw [rkFomin_eq_rsk_shape n _ hvalid r r (by omega), ydRow_rkShape,
          ← rkLIS_iff_row0 (rkArcEList_nodup n _ hvalid r r) (k' + 1)]
      let s := (List.range (k' + 1)).map (fun t =>
        if ht : t < k' + 1 then n - 1 - (j ⟨t, ht⟩).val else 0)
      have hsub := (paArcEList_sublist_iff hvalid (r := r) (by omega) (s := s) (k := k' + 1)).mpr
        ⟨i, j, harcs, hmono_i, fun t => hij t ⟨k', Nat.lt_succ_self k'⟩,
         fun t => by
           rcases eq_or_lt_of_le (Nat.le_of_lt_succ t.isLt) with heq | hlt
           · have : t = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext heq; rw [this]
           · exact le_of_lt (hanti_j (show t < ⟨k', Nat.lt_succ_self k'⟩ from hlt)),
         fun t => by simp only [s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range t.isLt, Option.map_some, Option.getD_some, dif_pos t.isLt], by simp [s]⟩
      refine ⟨s, ⟨hsub.1, ?_⟩, hsub.2⟩
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro a b ha hb hab
      have ha' : a < k' + 1 := List.mem_range.mp ha
      have hb' : b < k' + 1 := List.mem_range.mp hb
      simp only [ha', hb', dite_true]
      have hgt : (j ⟨b, hb'⟩).val < (j ⟨a, ha'⟩).val :=
        hanti_j (show (⟨a, ha'⟩ : Fin (k' + 1)) < ⟨b, hb'⟩ from hab)
      have han := (j ⟨a, ha'⟩).isLt
      omega
  · rintro ⟨r, hk⟩
    rw [rkFomin_eq_rsk_shape n _ hvalid r.val r.val (by omega), ydRow_rkShape,
        ← rkLIS_iff_row0 (rkArcEList_nodup n _ hvalid r.val r.val) k] at hk
    rcases hk with ⟨s, ⟨hsub, hpw⟩, hslen⟩
    rcases (paArcEList_sublist_iff hvalid (by omega) (s := s) (k := k)).mp ⟨hsub, hslen⟩ with
      ⟨ifn, jfn, harcs, hmono_i, hlt_r, hge_r, hs_eq, _⟩
    refine ⟨ifn, jfn, harcs, hmono_i, ?_, fun a b => show (ifn a).val < (jfn b).val from lt_of_lt_of_le (hlt_r a) (hge_r b)⟩
    intro a b hab
    have hlt : s.getD a.val 0 < s.getD b.val 0 := by
      have := List.pairwise_iff_getElem.mp hpw a.val b.val (by omega) (by omega) hab
      simpa [show a.val < s.length by omega, show b.val < s.length by omega] using this
    rw [hs_eq a, hs_eq b] at hlt
    have han := (jfn a).isLt
    have hbn := (jfn b).isLt
    show (jfn b).val < (jfn a).val
    omega

-- Main Theorem: Audit.A7519.claim_1
theorem solution : Audit.A7519.claim_1 := by
  intro n S T _ i j
  let F (a b : ℕ) := Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
    Audit.A7519.IsPartition P ∧ Audit.A7519.minSet P = S ∧ Audit.A7519.maxSet P = T ∧
      Audit.A7519.cr P = a ∧ Audit.A7519.ne P = b)
  change (F i j).card = (F j i).card
  have hcr_eq : ∀ P, Audit.A7519.IsPartition P → ∀ m,
      Audit.A7519.cr P = m ↔
        (∃ r : Fin (n + 1), m ≤ (fwdGrid n (Audit.A7519.arcs P) r.val r.val).val.length) ∧
        (∀ r : Fin (n + 1), (fwdGrid n (Audit.A7519.arcs P) r.val r.val).val.length ≤ m) := by
    intro P hP m
    have hbdd : BddAbove {k : ℕ | Audit.A7519.HasCrossing P k} := by
      refine ⟨n, ?_⟩
      rintro k ⟨ifn, _, _, hmono, _, _⟩
      have := Fintype.card_le_of_injective ifn hmono.injective
      simpa using this
    have hne : {k : ℕ | Audit.A7519.HasCrossing P k}.Nonempty :=
      ⟨0, (hasCrossing_iff_exists_r hP 0).mpr ⟨⟨0, Nat.zero_lt_succ n⟩, Nat.zero_le _⟩⟩
    constructor
    · intro heq; subst heq
      constructor
      · exact (hasCrossing_iff_exists_r hP _).mp (Nat.sSup_mem hne hbdd)
      · intro r
        exact le_csSup hbdd ((hasCrossing_iff_exists_r hP _).mpr ⟨r, le_rfl⟩)
    · rintro ⟨hex, hle⟩
      apply le_antisymm
      · apply csSup_le hne
        intro k hk
        rcases (hasCrossing_iff_exists_r hP k).mp hk with ⟨r, hkr⟩
        exact le_trans hkr (hle r)
      · exact le_csSup hbdd ((hasCrossing_iff_exists_r hP m).mpr hex)
  have hne_eq : ∀ P, Audit.A7519.IsPartition P → ∀ m,
      Audit.A7519.ne P = m ↔
        (∃ r : Fin (n + 1), m ≤ ydRow (fwdGrid n (Audit.A7519.arcs P) r.val r.val) 0) ∧
        (∀ r : Fin (n + 1), ydRow (fwdGrid n (Audit.A7519.arcs P) r.val r.val) 0 ≤ m) := by
    intro P hP m
    have hbdd : BddAbove {k : ℕ | Audit.A7519.HasNesting P k} := by
      refine ⟨n, ?_⟩
      rintro k ⟨ifn, _, _, hmono, _, _⟩
      have := Fintype.card_le_of_injective ifn hmono.injective
      simpa using this
    have hne : {k : ℕ | Audit.A7519.HasNesting P k}.Nonempty :=
      ⟨0, (hasNesting_iff_exists_r hP 0).mpr ⟨⟨0, Nat.zero_lt_succ n⟩, Nat.zero_le _⟩⟩
    constructor
    · intro heq; subst heq
      constructor
      · exact (hasNesting_iff_exists_r hP _).mp (Nat.sSup_mem hne hbdd)
      · intro r
        exact le_csSup hbdd ((hasNesting_iff_exists_r hP _).mpr ⟨r, le_rfl⟩)
    · rintro ⟨hex, hle⟩
      apply le_antisymm
      · apply csSup_le hne
        intro k hk
        rcases (hasNesting_iff_exists_r hP k).mp hk with ⟨r, hkr⟩
        exact le_trans hkr (hle r)
      · exact le_csSup hbdd ((hasNesting_iff_exists_r hP m).mpr hex)
  let φ : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) :=
    fun P => arcsToPart n (arcsFlip n (Audit.A7519.arcs P))
  have hmaps : ∀ a b P, P ∈ F a b → φ P ∈ F b a := by
    intro a b P hPm
    rcases (Finset.mem_filter.mp hPm).2 with ⟨hP, hS, hT, hcr, hne⟩
    have hvp := part_arcs_valid hP
    have hvf := arcsFlip_valid n hvp.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, arcsToPart_isPartition, ?_, ?_, ?_, ?_⟩
    · rw [arcsToPart_minSet hvf.1, hvf.2.1, hvp.2.1, hS]
    · rw [arcsToPart_maxSet hvf.1, hvf.2.2, hvp.2.2.1, hT]
    · rw [hcr_eq _ arcsToPart_isPartition b]
      have := (hne_eq P hP b).mp hne
      simpa only [arcsToPart_arcs hvf.1, arcsFlip_fwdGrid n hvp.1, ydTrans_length] using this
    · rw [hne_eq _ arcsToPart_isPartition a]
      have := (hcr_eq P hP a).mp hcr
      simpa only [arcsToPart_arcs hvf.1, arcsFlip_fwdGrid n hvp.1, ydTrans_head] using this
  have hinv : ∀ P, Audit.A7519.IsPartition P → φ (φ P) = P := by
    intro P hP
    have hvp := part_arcs_valid hP
    have hvf := arcsFlip_valid n hvp.1
    dsimp [φ]
    rw [arcsToPart_arcs hvf.1, arcsFlip_invol n hvp.1, hvp.2.2.2]
  apply Finset.card_bij (fun P _ => φ P)
  · exact hmaps i j
  · intro P₁ h1 P₂ h2 heq
    have hP1 := (Finset.mem_filter.mp h1).2.1
    have hP2 := (Finset.mem_filter.mp h2).2.1
    have := congrArg φ heq
    rwa [hinv P₁ hP1, hinv P₂ hP2] at this
  · intro Q hQ
    exact ⟨φ Q, hmaps j i Q hQ, hinv Q (Finset.mem_filter.mp hQ).2.1⟩

end Sub.S8876
