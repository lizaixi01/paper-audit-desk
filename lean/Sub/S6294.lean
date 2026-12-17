import Mathlib
import Audit.A3804

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6294

open Audit.A3804

-- ============================================================
-- Part 1: Weight Keys, Lead Keys, Lead Sides, and Operations
-- ============================================================

private lemma ntWeightKey_shift (k : ℕ) (m : Bool × ℕ) :
    ntWeightKey k (ntShiftTag m) = ntWeightKey k m + 2 := by
  rcases m with ⟨s, n⟩
  cases s <;> simp [ntWeightKey, ntShiftTag] <;> omega

private lemma ntShiftTag_injective : Function.Injective ntShiftTag := by
  rintro ⟨s1, n1⟩ ⟨s2, n2⟩ h
  simp only [ntShiftTag, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

private lemma ntLeadSide_exists {F : Type} [Field F] (k : ℕ) {p : NtBivariate F} (hp : p ≠ 0) :
    ntLeadSide F k p false ∨ ntLeadSide F k p true := by
  obtain ⟨⟨s, n⟩, hm, hkey⟩ := ntLeadKey_attained F k p hp
  cases s
  · exact Or.inl ⟨n, Finsupp.mem_support_iff.mp hm, hkey.symm⟩
  · exact Or.inr ⟨n, Finsupp.mem_support_iff.mp hm, hkey.symm⟩

private lemma ntLeadSide_parity {F : Type} [Field F] (k : ℕ) {p : NtBivariate F} {s : Bool}
    (hs : ntLeadSide F k p s) :
    ntLeadKey F k p % 2 = (if s then 0 else 1) ∧ 0 < ntLeadKey F k p := by
  obtain ⟨n, _, hkey⟩ := hs
  rw [hkey]
  cases s
  · simp [ntWeightKey]
  · simp [ntWeightKey]; omega

private lemma ntLeadKey_ne_of_diff_side {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
    (hp : ntLeadSide F k p false) (hq : ntLeadSide F k q true) :
    ntLeadKey F k p ≠ ntLeadKey F k q := by
  have h1 := (ntLeadSide_parity k hp).1
  have h2 := (ntLeadSide_parity k hq).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  omega

private lemma ntWeightedDegree_le_iff_leadKey_lt {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
    (hp : ntLeadSide F k p false) (hq : ntLeadSide F k q true) :
    ntWeightedDegree F k p ≤ ntWeightedDegree F k q ↔ ntLeadKey F k p < ntLeadKey F k q := by
  have h1 := ntLeadSide_parity k hp
  have h2 := ntLeadSide_parity k hq
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  unfold ntWeightedDegree
  omega

private lemma ntLeadKey_smul_le {F : Type} [Field F] (k : ℕ) (c : F) (p : NtBivariate F) :
    ntLeadKey F k (c • p) ≤ ntLeadKey F k p := by
  classical
  unfold ntLeadKey
  apply Finset.sup_le
  intro i hi
  have hci : (c • p) i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hpi : p i ≠ 0 := by
    intro h0
    apply hci
    simp [h0]
  exact Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hpi)

private lemma ntLeadKey_smul_eq {F : Type} [Field F] (k : ℕ) {c : F} (hc : c ≠ 0) (p : NtBivariate F) :
    ntLeadKey F k (c • p) = ntLeadKey F k p := by
  classical
  unfold ntLeadKey
  have hsupp : (c • p).support = p.support := by
    ext i
    simp [Finsupp.mem_support_iff, hc]
  rw [hsupp]

private lemma ntLeadSide_smul {F : Type} [Field F] (k : ℕ) {c : F} (hc : c ≠ 0)
    {p : NtBivariate F} {s : Bool} (hs : ntLeadSide F k p s) :
    ntLeadSide F k (c • p) s := by
  obtain ⟨n, hn, hkey⟩ := hs
  refine ⟨n, ?_, ?_⟩
  · simp [Finsupp.smul_apply, smul_eq_mul, hc, hn]
  · rw [ntLeadKey_smul_eq k hc p, hkey]

private lemma ntLeadKey_add_le {F : Type} [Field F] (k : ℕ) (p q : NtBivariate F) :
    ntLeadKey F k (p + q) ≤ max (ntLeadKey F k p) (ntLeadKey F k q) := by
  classical
  unfold ntLeadKey
  apply Finset.sup_le
  intro i hi
  have hci : (p + q) i ≠ 0 := Finsupp.mem_support_iff.mp hi
  by_cases hp : p i = 0
  · have hq : q i ≠ 0 := by
      intro h0
      exact hci (by simp [hp, h0])
    exact le_trans (Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hq)) (le_max_right _ _)
  · exact le_trans (Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hp)) (le_max_left _ _)

private lemma ntLeadKey_neg {F : Type} [Field F] (k : ℕ) (p : NtBivariate F) :
    ntLeadKey F k (-p) = ntLeadKey F k p := by
  have h : -p = (-1 : F) • p := by simp
  rw [h]
  exact ntLeadKey_smul_eq k (neg_ne_zero.mpr one_ne_zero) p

private lemma ntLeadSide_neg {F : Type} [Field F] (k : ℕ) {p : NtBivariate F} {s : Bool}
    (hs : ntLeadSide F k p s) : ntLeadSide F k (-p) s := by
  have h : -p = (-1 : F) • p := by simp
  rw [h]
  exact ntLeadSide_smul k (neg_ne_zero.mpr one_ne_zero) hs

private lemma ntLeadKey_add_of_lt {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
    (hlt : ntLeadKey F k q < ntLeadKey F k p) :
    p + q ≠ 0 ∧ ntLeadKey F k (p + q) = ntLeadKey F k p ∧
      ∀ s : Bool, ntLeadSide F k p s → ntLeadSide F k (p + q) s := by
  have hp : p ≠ 0 := by
    intro h0
    rw [h0] at hlt
    simp [ntLeadKey] at hlt
  obtain ⟨a, ha, hkey⟩ := ntLeadKey_attained F k p hp
  have hqa : q a = 0 := by
    by_contra hq0
    have hle : ntWeightKey k a ≤ ntLeadKey F k q :=
      Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hq0)
    omega
  have hpqa : (p + q) a ≠ 0 := by
    rw [Finsupp.add_apply, hqa, add_zero]
    exact Finsupp.mem_support_iff.mp ha
  have hne : p + q ≠ 0 := fun h0 => hpqa (by simp [h0])
  have hge : ntLeadKey F k p ≤ ntLeadKey F k (p + q) := by
    rw [← hkey]
    exact Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hpqa)
  have hle : ntLeadKey F k (p + q) ≤ ntLeadKey F k p := by
    have h1 := ntLeadKey_add_le k p q
    omega
  have heq : ntLeadKey F k (p + q) = ntLeadKey F k p := le_antisymm hle hge
  refine ⟨hne, heq, ?_⟩
  intro s ⟨n, hn, hsn⟩
  have hqn : q (s, n) = 0 := by
    by_contra hq0
    have hle' : ntWeightKey k (s, n) ≤ ntLeadKey F k q :=
      Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hq0)
    omega
  refine ⟨n, ?_, ?_⟩
  · rw [Finsupp.add_apply, hqn, add_zero]
    exact hn
  · rw [heq, hsn]

private lemma ntLeadKey_sub_of_lt {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
    (hlt : ntLeadKey F k q < ntLeadKey F k p) :
    p - q ≠ 0 ∧ ntLeadKey F k (p - q) = ntLeadKey F k p ∧
      ∀ s : Bool, ntLeadSide F k p s → ntLeadSide F k (p - q) s := by
  rw [sub_eq_add_neg]
  have hlt' : ntLeadKey F k (-q) < ntLeadKey F k p := by
    rw [ntLeadKey_neg]
    exact hlt
  exact ntLeadKey_add_of_lt k hlt'

private lemma ntBivQPower_apply_shift (R F : Type) [Field R] [Fintype R] [Field F]
    (p : NtBivariate F) (m : Bool × ℕ) :
    ntBivQPower R F p (ntShiftTag m) = (p m) ^ Fintype.card R := by
  unfold ntBivQPower
  exact (Finsupp.mapDomain_apply_of_injective ntShiftTag_injective _ m).trans Finsupp.mapRange_apply

private lemma ntBivQPower_support (R F : Type) [Field R] [Fintype R] [Field F]
    (p : NtBivariate F) :
    (ntBivQPower R F p).support = p.support.image ntShiftTag := by
  classical
  ext u
  rw [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hu
    unfold ntBivQPower at hu
    have hmem : u ∈ ((p.mapRange (fun c => c ^ Fintype.card R) (zero_pow Fintype.card_pos.ne')).mapDomain ntShiftTag).support :=
      Finsupp.mem_support_iff.mpr hu
    have hsub := Finsupp.mapDomain_support hmem
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hsub
    have hpm : (p m) ^ Fintype.card R ≠ 0 := by
      simpa [Finsupp.mem_support_iff, Finsupp.mapRange_apply] using hm
    exact ⟨m, Finsupp.mem_support_iff.mpr (fun h0 => hpm (by simp [h0, zero_pow Fintype.card_pos.ne'])), rfl⟩
  · rintro ⟨m, hm, rfl⟩
    rw [ntBivQPower_apply_shift]
    exact pow_ne_zero _ (Finsupp.mem_support_iff.mp hm)

private lemma ntBivQPower_props (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) {p : NtBivariate F} (hp : p ≠ 0) :
    ntBivQPower R F p ≠ 0 ∧
      ntLeadKey F k (ntBivQPower R F p) = ntLeadKey F k p + 2 ∧
      ∀ s : Bool, ntLeadSide F k p s → ntLeadSide F k (ntBivQPower R F p) s := by
  have hsupp : (ntBivQPower R F p).support = p.support.image ntShiftTag := ntBivQPower_support R F p
  have hpne : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
  have hne : ntBivQPower R F p ≠ 0 := by
    rw [← Finsupp.support_nonempty_iff, hsupp]
    exact hpne.image ntShiftTag
  have hkey : ntLeadKey F k (ntBivQPower R F p) = ntLeadKey F k p + 2 := by
    unfold ntLeadKey
    rw [hsupp, Finset.sup_image]
    apply le_antisymm
    · apply Finset.sup_le
      intro m hm
      change ntWeightKey k (ntShiftTag m) ≤ p.support.sup (ntWeightKey k) + 2
      rw [ntWeightKey_shift]
      have := Finset.le_sup (f := ntWeightKey k) hm
      omega
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup p.support hpne (ntWeightKey k)
      rw [hmax]
      have h1 : ntWeightKey k (ntShiftTag a) ≤ p.support.sup (ntWeightKey k ∘ ntShiftTag) :=
        Finset.le_sup (f := ntWeightKey k ∘ ntShiftTag) ha
      rw [ntWeightKey_shift] at h1
      exact h1
  refine ⟨hne, hkey, ?_⟩
  intro s ⟨n, hn, hsn⟩
  refine ⟨n + 1, ?_, ?_⟩
  · change ntBivQPower R F p (ntShiftTag (s, n)) ≠ 0
    rw [ntBivQPower_apply_shift]
    exact pow_ne_zero _ hn
  · rw [hkey, hsn]
    exact (ntWeightKey_shift k (s, n)).symm

private lemma ntBivQPower_iter_props (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) {p : NtBivariate F} (hp : p ≠ 0) (d : ℕ) :
    (ntBivQPower R F)^[d] p ≠ 0 ∧
      ntLeadKey F k ((ntBivQPower R F)^[d] p) = ntLeadKey F k p + 2 * d ∧
      ∀ s : Bool, ntLeadSide F k p s → ntLeadSide F k ((ntBivQPower R F)^[d] p) s := by
  induction d with
  | zero =>
    refine ⟨hp, by simp, fun _ h => h⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hne, hkey, hside⟩ := ntBivQPower_props R F k ih.1
    refine ⟨hne, ?_, fun s hs => hside s (ih.2.2 s hs)⟩
    rw [hkey, ih.2.1]
    omega

-- ============================================================
-- Part 2: Evaluation Linearity, Frobenius, and Root Space
-- ============================================================

private lemma ntBivEvaluate_zero (R F : Type) [Field R] [Fintype R] [Field F] (x y : F) :
    ntBivEvaluate R F 0 x y = 0 :=
  map_zero (ntEvalBivAdd R F x y)

private lemma ntBivEvaluate_add (R F : Type) [Field R] [Fintype R] [Field F]
    (p q : NtBivariate F) (x y : F) :
    ntBivEvaluate R F (p + q) x y = ntBivEvaluate R F p x y + ntBivEvaluate R F q x y :=
  map_add (ntEvalBivAdd R F x y) p q

private lemma ntBivEvaluate_smul (R F : Type) [Field R] [Fintype R] [Field F]
    (c : F) (p : NtBivariate F) (x y : F) :
    ntBivEvaluate R F (c • p) x y = c * ntBivEvaluate R F p x y := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [ntBivEvaluate_zero]
  · unfold ntBivEvaluate Finsupp.sum
    have hsupp : (c • p).support = p.support := by
      ext i
      simp [Finsupp.mem_support_iff, hc]
    rw [hsupp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp [Finsupp.smul_apply, smul_eq_mul, mul_assoc]

private lemma pow_card_pow_add (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (n : ℕ) (a b : F) :
    (a + b) ^ (Fintype.card R ^ n) = a ^ (Fintype.card R ^ n) + b ^ (Fintype.card R ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact map_add (FiniteField.frobeniusAlgHom R F) _ _

private lemma pow_card_pow_sub (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (n : ℕ) (a b : F) :
    (a - b) ^ (Fintype.card R ^ n) = a ^ (Fintype.card R ^ n) - b ^ (Fintype.card R ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact map_sub (FiniteField.frobeniusAlgHom R F) _ _

private lemma pow_card_pow_smul (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (n : ℕ) (c : R) (a : F) :
    (c • a) ^ (Fintype.card R ^ n) = c • (a ^ (Fintype.card R ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, ih]
    exact map_smul (FiniteField.frobeniusAlgHom R F) c _

private lemma ntBivEvaluate_point_sub (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (x1 y1 x2 y2 : F) :
    ntBivEvaluate R F p (x1 - x2) (y1 - y2) =
      ntBivEvaluate R F p x1 y1 - ntBivEvaluate R F p x2 y2 := by
  unfold ntBivEvaluate Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨s, n⟩ _
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_card_pow_sub R F, mul_sub]
  · simp only [↓reduceIte, pow_card_pow_sub R F, mul_sub]

private lemma ntBivEvaluate_point_smul (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (c : R) (x y : F) :
    ntBivEvaluate R F p (c • x) (c • y) = c • ntBivEvaluate R F p x y := by
  unfold ntBivEvaluate Finsupp.sum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨s, n⟩ _
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_card_pow_smul R F, mul_smul_comm]
  · simp only [↓reduceIte, pow_card_pow_smul R F, mul_smul_comm]

private lemma ntBivEvaluate_qPower (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (x y : F) :
    ntBivEvaluate R F (ntBivQPower R F p) x y = (ntBivEvaluate R F p x y) ^ Fintype.card R := by
  unfold ntBivEvaluate Finsupp.sum
  rw [ntBivQPower_support R F p, Finset.sum_image (fun _ _ _ _ h => ntShiftTag_injective h)]
  have hfro : (∑ m ∈ p.support, p m * (if m.1 then y else x) ^ Fintype.card R ^ m.2) ^ Fintype.card R =
      ∑ m ∈ p.support, (p m * (if m.1 then y else x) ^ Fintype.card R ^ m.2) ^ Fintype.card R :=
    map_sum (FiniteField.frobeniusAlgHom R F) _ _
  rw [hfro]
  apply Finset.sum_congr rfl
  intro m _
  rw [ntBivQPower_apply_shift, mul_pow, ← pow_mul, ← pow_succ]
  rfl

private lemma ntBivEvaluate_qPower_iter (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (d : ℕ) (x y : F) :
    ntBivEvaluate R F ((ntBivQPower R F)^[d] p) x y =
      (ntBivEvaluate R F p x y) ^ (Fintype.card R ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ntBivEvaluate_qPower, ih, ← pow_mul, ← pow_succ]

private lemma ntVanishesAt_qPower_iter (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {p : NtBivariate F} {pts : List (F × F)} (hvan : ntVanishesAt R F p pts) (d : ℕ) :
    ntVanishesAt R F ((ntBivQPower R F)^[d] p) pts := by
  intro u hu
  rw [ntBivEvaluate_qPower_iter, hvan u hu]
  exact zero_pow (pow_ne_zero d Fintype.card_pos.ne')

private lemma exists_smul_of_bump_zero (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {Δ z : F} (hΔ : Δ ≠ 0)
    (hz : z ^ Fintype.card R - Δ ^ (Fintype.card R - 1) * z = 0) :
    ∃ c : R, z = c • Δ := by
  classical
  set q := Fintype.card R
  have hq : 2 ≤ q := Fintype.one_lt_card
  set w := z / Δ
  have hzw : z = w * Δ := (div_mul_cancel₀ z hΔ).symm
  have hwq : w ^ q = w := by
    have h1 : (w ^ q - w) * Δ ^ q = 0 := by
      have hpow : Δ ^ (q - 1) * Δ = Δ ^ q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      calc (w ^ q - w) * Δ ^ q
          = (w * Δ) ^ q - Δ ^ (q - 1) * (w * Δ) := by rw [mul_pow, ← hpow]; ring
        _ = z ^ q - Δ ^ (q - 1) * z := by rw [← hzw]
        _ = 0 := hz
    have hΔq : Δ ^ q ≠ 0 := pow_ne_zero q hΔ
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hΔq)
  let P : Polynomial F := Polynomial.X ^ q - Polynomial.X
  have hP_deg : P.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ q : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    omega
  let S : Finset F := Finset.univ.image (algebraMap R F)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (RingHom.injective (algebraMap R F)), Finset.card_univ]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro u hu
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow, q, FiniteField.pow_card, sub_self]
  have hR_le : P.roots.toFinset.card ≤ q := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = q := hP_deg
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hw_root : w ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hwq, sub_self]
  rw [← hS_eq] at hw_root
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hw_root
  refine ⟨c, ?_⟩
  rw [hzw, ← hc, Algebra.smul_def]

-- ============================================================
-- Part 3: Bump, Reduction Descent, and Single-Step Invariant
-- ============================================================

private lemma bump_props (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) {f : NtBivariate F} {pts : List (F × F)} {pt : F × F} {s : Bool}
    (hf : f ≠ 0) (hvan : ntVanishesAt R F f pts) (hside : ntLeadSide F k f s) :
    let Δ := ntBivEvaluate R F f pt.1 pt.2
    let b := ntBivQPower R F f - (Δ ^ (Fintype.card R - 1)) • f
    b ≠ 0 ∧ ntLeadKey F k b = ntLeadKey F k f + 2 ∧ ntLeadSide F k b s ∧
      ntVanishesAt R F b (pts ++ [pt]) := by
  intro Δ b
  obtain ⟨_, hqkey, hqside⟩ := ntBivQPower_props R F k hf
  have hlt : ntLeadKey F k ((Δ ^ (Fintype.card R - 1)) • f) < ntLeadKey F k (ntBivQPower R F f) := by
    have hle := ntLeadKey_smul_le k (Δ ^ (Fintype.card R - 1)) f
    omega
  obtain ⟨hbne, hbkey, hbside⟩ := ntLeadKey_sub_of_lt k hlt
  refine ⟨hbne, hbkey.trans hqkey, hbside s (hqside s hside), ?_⟩
  intro u hu
  rw [List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · simp only [b, ntBivEvaluate_sub, ntBivEvaluate_qPower, ntBivEvaluate_smul, hvan u hu,
      zero_pow Fintype.card_pos.ne', mul_zero, sub_self]
  · simp only [b, ntBivEvaluate_sub, ntBivEvaluate_qPower, ntBivEvaluate_smul]
    change Δ ^ Fintype.card R - Δ ^ (Fintype.card R - 1) * Δ = 0
    have hq1 : 1 ≤ Fintype.card R := Fintype.card_pos
    rw [← pow_succ, Nat.sub_add_cancel hq1, sub_self]

private lemma no_small_nonvanishing_of_zero_side
    (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) {pts : List (F × F)} {pt : F × F}
    {fKeep fOther : NtBivariate F} {sKeep : Bool}
    (hKeep : ntSideMinimal R F k fKeep pts sKeep)
    (hOther : ntSideMinimal R F k fOther pts (!sKeep))
    (hKeepPt : ntBivEvaluate R F fKeep pt.1 pt.2 = 0)
    (g : NtBivariate F) (hgVan : ntVanishesAt R F g pts)
    (hgPt : ntBivEvaluate R F g pt.1 pt.2 ≠ 0)
    (hgLt : ntLeadKey F k g < ntLeadKey F k fOther) : False := by
  revert g
  intro g
  induction hN : ntLeadKey F k g using Nat.strong_induction_on generalizing g with
  | ind N ih =>
    intro hgVan hgPt hgLt
    have hgNe : g ≠ 0 := by
      intro h0
      rw [h0, ntBivEvaluate_zero] at hgPt
      exact hgPt rfl
    have hside : ntLeadSide F k g sKeep ∨ ntLeadSide F k g (!sKeep) := by
      rcases ntLeadSide_exists k hgNe with h1 | h2
      · cases sKeep
        · exact Or.inl h1
        · exact Or.inr h1
      · cases sKeep
        · exact Or.inr h2
        · exact Or.inl h2
    rcases hside with hsKeep | hsOther
    · have hge : ntLeadKey F k fKeep ≤ ntLeadKey F k g :=
        not_lt.mp (hKeep.2.2.2 g hgNe hgVan hsKeep)
      have hp1 := (ntLeadSide_parity k hKeep.2.2.1).1
      have hp2 := (ntLeadSide_parity k hsKeep).1
      have hd_exists : ∃ d : ℕ, ntLeadKey F k g = ntLeadKey F k fKeep + 2 * d :=
        ⟨(ntLeadKey F k g - ntLeadKey F k fKeep) / 2, by omega⟩
      obtain ⟨d, hd⟩ := hd_exists
      set u := (ntBivQPower R F)^[d] fKeep
      obtain ⟨huNe, huKey, _⟩ := ntBivQPower_iter_props R F k hKeep.1 d
      have huKeyEq : ntLeadKey F k u = ntLeadKey F k g := huKey.trans hd.symm
      have hnp : ¬ ntPrecedes F k g u := by unfold ntPrecedes; omega
      have hnq : ¬ ntPrecedes F k u g := by unfold ntPrecedes; omega
      obtain ⟨γ, hltg, _⟩ := ntCancelEqualLeadingNonzero F k g u hgNe huNe hnp hnq
      have huVan : ntVanishesAt R F u pts := ntVanishesAt_qPower_iter R F hKeep.2.1 d
      have huPt : ntBivEvaluate R F u pt.1 pt.2 = 0 := by
        rw [ntBivEvaluate_qPower_iter, hKeepPt]
        exact zero_pow (pow_ne_zero d Fintype.card_pos.ne')
      have hg'Van : ntVanishesAt R F (g + γ • u) pts := by
        intro w hw
        rw [ntBivEvaluate_add, ntBivEvaluate_smul, hgVan w hw, huVan w hw, mul_zero, add_zero]
      have hg'Pt : ntBivEvaluate R F (g + γ • u) pt.1 pt.2 ≠ 0 := by
        rw [ntBivEvaluate_add, ntBivEvaluate_smul, huPt, mul_zero, add_zero]
        exact hgPt
      have hltN : ntLeadKey F k (g + γ • u) < N := by
        rw [← hN]
        exact hltg
      exact ih (ntLeadKey F k (g + γ • u)) hltN (g + γ • u) rfl hg'Van hg'Pt (lt_trans hltN hgLt)
    · exact hOther.2.2.2 g hgNe hgVan hsOther (by unfold ntPrecedes; rw [hN]; exact hgLt)

private lemma minimal_bumped_of_zero_other
    (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) {pts : List (F × F)} {pt : F × F}
    {fKeep fBump : NtBivariate F} {sKeep : Bool}
    (hKeep : ntSideMinimal R F k fKeep pts sKeep)
    (hBump : ntSideMinimal R F k fBump pts (!sKeep))
    (hKeepPt : ntBivEvaluate R F fKeep pt.1 pt.2 = 0)
    (hBumpPt : ntBivEvaluate R F fBump pt.1 pt.2 ≠ 0) :
    let Δ := ntBivEvaluate R F fBump pt.1 pt.2
    let b := ntBivQPower R F fBump - (Δ ^ (Fintype.card R - 1)) • fBump
    ntSideMinimal R F k b (pts ++ [pt]) (!sKeep) := by
  intro Δ b
  obtain ⟨hbNe, hbKey, hbSide, hbVan⟩ := bump_props R F k hBump.1 hBump.2.1 hBump.2.2.1
  refine ⟨hbNe, hbVan, hbSide, ?_⟩
  intro h hhNe hhVan hhSide hlt
  have hhVanPts : ntVanishesAt R F h pts := fun u hu => hhVan u (List.mem_append_left _ hu)
  have hhPt : ntBivEvaluate R F h pt.1 pt.2 = 0 := hhVan pt (List.mem_append_right _ (List.mem_singleton_self _))
  have hge : ntLeadKey F k fBump ≤ ntLeadKey F k h :=
    not_lt.mp (hBump.2.2.2 h hhNe hhVanPts hhSide)
  have hp1 := (ntLeadSide_parity k hBump.2.2.1).1
  have hp2 := (ntLeadSide_parity k hhSide).1
  have heq : ntLeadKey F k h = ntLeadKey F k fBump := by
    unfold ntPrecedes at hlt
    rw [hbKey] at hlt
    omega
  have hnp : ¬ ntPrecedes F k h fBump := by unfold ntPrecedes; omega
  have hnq : ¬ ntPrecedes F k fBump h := by unfold ntPrecedes; omega
  obtain ⟨γ, hltH, hltB⟩ := ntCancelEqualLeadingNonzero F k h fBump hhNe hBump.1 hnp hnq
  have hγNe : γ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hltH
    exact lt_irrefl _ hltH
  have hgVan : ntVanishesAt R F (h + γ • fBump) pts := by
    intro u hu
    rw [ntBivEvaluate_add, ntBivEvaluate_smul, hhVanPts u hu, hBump.2.1 u hu, mul_zero, add_zero]
  have hgPt : ntBivEvaluate R F (h + γ • fBump) pt.1 pt.2 ≠ 0 := by
    rw [ntBivEvaluate_add, ntBivEvaluate_smul, hhPt, zero_add]
    exact mul_ne_zero hγNe hBumpPt
  exact no_small_nonvanishing_of_zero_side R F k hKeep hBump hKeepPt (h + γ • fBump) hgVan hgPt hltB

private lemma minimal_bumped_of_lt_other
    (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) {pts : List (F × F)} {pt : F × F}
    {fBump fOther : NtBivariate F} {sBump : Bool}
    (hBump : ntSideMinimal R F k fBump pts sBump)
    (hOther : ntSideMinimal R F k fOther pts (!sBump))
    (hBumpPt : ntBivEvaluate R F fBump pt.1 pt.2 ≠ 0)
    (hLt : ntLeadKey F k fBump < ntLeadKey F k fOther) :
    let Δ := ntBivEvaluate R F fBump pt.1 pt.2
    let b := ntBivQPower R F fBump - (Δ ^ (Fintype.card R - 1)) • fBump
    ntSideMinimal R F k b (pts ++ [pt]) sBump := by
  intro Δ b
  obtain ⟨hbNe, hbKey, hbSide, hbVan⟩ := bump_props R F k hBump.1 hBump.2.1 hBump.2.2.1
  refine ⟨hbNe, hbVan, hbSide, ?_⟩
  intro h hhNe hhVan hhSide hlt
  have hhVanPts : ntVanishesAt R F h pts := fun u hu => hhVan u (List.mem_append_left _ hu)
  have hhPt : ntBivEvaluate R F h pt.1 pt.2 = 0 := hhVan pt (List.mem_append_right _ (List.mem_singleton_self _))
  have hge : ntLeadKey F k fBump ≤ ntLeadKey F k h :=
    not_lt.mp (hBump.2.2.2 h hhNe hhVanPts hhSide)
  have hp1 := (ntLeadSide_parity k hBump.2.2.1).1
  have hp2 := (ntLeadSide_parity k hhSide).1
  have heq : ntLeadKey F k h = ntLeadKey F k fBump := by
    unfold ntPrecedes at hlt
    rw [hbKey] at hlt
    omega
  have hnp : ¬ ntPrecedes F k h fBump := by unfold ntPrecedes; omega
  have hnq : ¬ ntPrecedes F k fBump h := by unfold ntPrecedes; omega
  obtain ⟨γ, hltH, hltB⟩ := ntCancelEqualLeadingNonzero F k h fBump hhNe hBump.1 hnp hnq
  have hγNe : γ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hltH
    exact lt_irrefl _ hltH
  set g := h + γ • fBump
  have hgVan : ntVanishesAt R F g pts := by
    intro u hu
    rw [ntBivEvaluate_add, ntBivEvaluate_smul, hhVanPts u hu, hBump.2.1 u hu, mul_zero, add_zero]
  have hgPt : ntBivEvaluate R F g pt.1 pt.2 ≠ 0 := by
    rw [ntBivEvaluate_add, ntBivEvaluate_smul, hhPt, zero_add]
    exact mul_ne_zero hγNe hBumpPt
  have hgNe : g ≠ 0 := by
    intro h0
    rw [h0, ntBivEvaluate_zero] at hgPt
    exact hgPt rfl
  have hgSide : ntLeadSide F k g sBump ∨ ntLeadSide F k g (!sBump) := by
    rcases ntLeadSide_exists k hgNe with h1 | h2
    · cases sBump
      · exact Or.inl h1
      · exact Or.inr h1
    · cases sBump
      · exact Or.inr h2
      · exact Or.inl h2
  rcases hgSide with hs1 | hs2
  · exact hBump.2.2.2 g hgNe hgVan hs1 hltB
  · exact hOther.2.2.2 g hgNe hgVan hs2 (lt_trans hltB hLt)

private lemma mem_span_append_singleton {R M : Type} [Field R] [AddCommGroup M] [Module R M]
    {pts : List M} {pt z : M} {c : R}
    (hsub : z - c • pt ∈ Submodule.span R {u | u ∈ pts}) :
    z ∈ Submodule.span R {u | u ∈ pts ++ [pt]} := by
  have h1 : z - c • pt ∈ Submodule.span R {u | u ∈ pts ++ [pt]} :=
    Submodule.span_mono (fun u hu => List.mem_append_left _ hu) hsub
  have h2 : c • pt ∈ Submodule.span R {u | u ∈ pts ++ [pt]} :=
    Submodule.smul_mem _ c (Submodule.subset_span (List.mem_append_right _ (List.mem_singleton_self _)))
  have h3 := Submodule.add_mem _ h1 h2
  simpa only [sub_add_cancel] using h3

private lemma ntInterpolationStep_preserves
    (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) {pts : List (F × F)} {pt : F × F} {state : NtBivariate F × NtBivariate F}
    (hf0 : ntSideMinimal R F k state.1 pts false)
    (hf1 : ntSideMinimal R F k state.2 pts true)
    (hker : ∀ z : F × F,
      ntBivEvaluate R F state.1 z.1 z.2 = 0 →
      ntBivEvaluate R F state.2 z.1 z.2 = 0 →
      z ∈ Submodule.span R {u | u ∈ pts})
    (hpt : pt ∉ Submodule.span R {u | u ∈ pts}) :
    let state' := ntInterpolationStep R F k state pt
    let pts' := pts ++ [pt]
    ntSideMinimal R F k state'.1 pts' false ∧
    ntSideMinimal R F k state'.2 pts' true ∧
    (∀ z : F × F,
      ntBivEvaluate R F state'.1 z.1 z.2 = 0 →
      ntBivEvaluate R F state'.2 z.1 z.2 = 0 →
      z ∈ Submodule.span R {u | u ∈ pts'}) := by
  intro state' pts'
  classical
  dsimp only [state', ntInterpolationStep]
  set Δ₀ := ntBivEvaluate R F state.1 pt.1 pt.2
  set Δ₁ := ntBivEvaluate R F state.2 pt.1 pt.2
  have hnotboth : ¬ (Δ₀ = 0 ∧ Δ₁ = 0) := by
    rintro ⟨h0, h1⟩
    exact hpt (hker pt h0 h1)
  split_ifs with hΔ0 hΔ1 hdeg
  · -- Branch 1: Δ₀ = 0, Δ₁ ≠ 0
    have hΔ1ne : Δ₁ ≠ 0 := fun h => hnotboth ⟨hΔ0, h⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hf0.1, ?_, hf0.2.2.1, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hf0.2.1 u hu
        · exact hΔ0
      · intro h hhNe hhVan hhSide
        exact hf0.2.2.2 h hhNe (fun u hu => hhVan u (List.mem_append_left _ hu)) hhSide
    · exact minimal_bumped_of_zero_other R F k (sKeep := false) hf0 hf1 hΔ0 hΔ1ne
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, ntBivEvaluate_qPower, ntBivEvaluate_smul] at hz1
      obtain ⟨c, hc⟩ := exists_smul_of_bump_zero R F hΔ1ne hz1
      apply mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hz0]
        change 0 - c • Δ₀ = 0
        rw [hΔ0, smul_zero, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hc, sub_self]
  · -- Branch 2: Δ₀ ≠ 0, Δ₁ = 0
    refine ⟨?_, ?_, ?_⟩
    · exact minimal_bumped_of_zero_other R F k (sKeep := true) hf1 hf0 hΔ1 hΔ0
    · refine ⟨hf1.1, ?_, hf1.2.2.1, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hf1.2.1 u hu
        · exact hΔ1
      · intro h hhNe hhVan hhSide
        exact hf1.2.2.2 h hhNe (fun u hu => hhVan u (List.mem_append_left _ hu)) hhSide
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, ntBivEvaluate_qPower, ntBivEvaluate_smul] at hz0
      obtain ⟨c, hc⟩ := exists_smul_of_bump_zero R F hΔ0 hz0
      apply mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hc, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hz1]
        change 0 - c • Δ₁ = 0
        rw [hΔ1, smul_zero, sub_self]
  · -- Branch 3: Δ₀ ≠ 0, Δ₁ ≠ 0, deg state.1 ≤ deg state.2
    have hlt01 : ntLeadKey F k state.1 < ntLeadKey F k state.2 :=
      (ntWeightedDegree_le_iff_leadKey_lt k hf0.2.2.1 hf1.2.2.1).mp hdeg
    refine ⟨?_, ?_, ?_⟩
    · exact minimal_bumped_of_lt_other R F k (sBump := false) hf0 hf1 hΔ0 hlt01
    · have hlt_smul : ntLeadKey F k (Δ₁ • state.1) < ntLeadKey F k (-(Δ₀ • state.2)) := by
        rw [ntLeadKey_neg, ntLeadKey_smul_eq k hΔ1, ntLeadKey_smul_eq k hΔ0]
        exact hlt01
      have hcmb_eq : Δ₁ • state.1 - Δ₀ • state.2 = -(Δ₀ • state.2) + Δ₁ • state.1 := by abel
      obtain ⟨hcmbNe, hcmbKey, hcmbSide⟩ := ntLeadKey_add_of_lt k hlt_smul
      rw [← hcmb_eq] at hcmbNe hcmbKey hcmbSide
      have hcmbKeyEq : ntLeadKey F k (Δ₁ • state.1 - Δ₀ • state.2) = ntLeadKey F k state.2 := by
        rw [hcmbKey, ntLeadKey_neg, ntLeadKey_smul_eq k hΔ0]
      have hcmbSideTrue : ntLeadSide F k (Δ₁ • state.1 - Δ₀ • state.2) true :=
        hcmbSide true (ntLeadSide_neg k (ntLeadSide_smul k hΔ0 hf1.2.2.1))
      refine ⟨hcmbNe, ?_, hcmbSideTrue, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · rw [ntBivEvaluate_sub, ntBivEvaluate_smul, ntBivEvaluate_smul,
              hf0.2.1 u hu, hf1.2.1 u hu, mul_zero, mul_zero, sub_self]
        · rw [ntBivEvaluate_sub, ntBivEvaluate_smul, ntBivEvaluate_smul]
          change Δ₁ * Δ₀ - Δ₀ * Δ₁ = 0
          ring
      · intro h hhNe hhVan hhSide
        unfold ntPrecedes
        rw [hcmbKeyEq]
        exact hf1.2.2.2 h hhNe (fun u hu => hhVan u (List.mem_append_left _ hu)) hhSide
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, ntBivEvaluate_qPower, ntBivEvaluate_smul] at hz0
      rw [ntBivEvaluate_sub, ntBivEvaluate_smul, ntBivEvaluate_smul] at hz1
      obtain ⟨c, hc⟩ := exists_smul_of_bump_zero R F hΔ0 hz0
      have hc1 : ntBivEvaluate R F state.2 z.1 z.2 = c • Δ₁ := by
        have hmul : Δ₀ * (ntBivEvaluate R F state.2 z.1 z.2 - c • Δ₁) = 0 := by
          rw [hc, Algebra.smul_def] at hz1
          rw [Algebra.smul_def]
          linear_combination -hz1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΔ0)
      apply mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hc, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hc1, sub_self]
  · -- Branch 4: Δ₀ ≠ 0, Δ₁ ≠ 0, deg state.2 < deg state.1
    have hlt10 : ntLeadKey F k state.2 < ntLeadKey F k state.1 := by
      have h1 := (ntWeightedDegree_le_iff_leadKey_lt k hf0.2.2.1 hf1.2.2.1).not.mp hdeg
      have hne := ntLeadKey_ne_of_diff_side k hf0.2.2.1 hf1.2.2.1
      omega
    refine ⟨?_, ?_, ?_⟩
    · have hlt_smul : ntLeadKey F k (Δ₀ • state.2) < ntLeadKey F k (Δ₁ • state.1) := by
        rw [ntLeadKey_smul_eq k hΔ0, ntLeadKey_smul_eq k hΔ1]
        exact hlt10
      obtain ⟨hcmbNe, hcmbKey, hcmbSide⟩ := ntLeadKey_sub_of_lt k hlt_smul
      have hcmbKeyEq : ntLeadKey F k (Δ₁ • state.1 - Δ₀ • state.2) = ntLeadKey F k state.1 := by
        rw [hcmbKey, ntLeadKey_smul_eq k hΔ1]
      have hcmbSideFalse : ntLeadSide F k (Δ₁ • state.1 - Δ₀ • state.2) false :=
        hcmbSide false (ntLeadSide_smul k hΔ1 hf0.2.2.1)
      refine ⟨hcmbNe, ?_, hcmbSideFalse, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · rw [ntBivEvaluate_sub, ntBivEvaluate_smul, ntBivEvaluate_smul,
              hf0.2.1 u hu, hf1.2.1 u hu, mul_zero, mul_zero, sub_self]
        · rw [ntBivEvaluate_sub, ntBivEvaluate_smul, ntBivEvaluate_smul]
          change Δ₁ * Δ₀ - Δ₀ * Δ₁ = 0
          ring
      · intro h hhNe hhVan hhSide
        unfold ntPrecedes
        rw [hcmbKeyEq]
        exact hf0.2.2.2 h hhNe (fun u hu => hhVan u (List.mem_append_left _ hu)) hhSide
    · exact minimal_bumped_of_lt_other R F k (sBump := true) hf1 hf0 hΔ1 hlt10
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, ntBivEvaluate_smul, ntBivEvaluate_smul] at hz0
      rw [ntBivEvaluate_sub, ntBivEvaluate_qPower, ntBivEvaluate_smul] at hz1
      obtain ⟨c, hc⟩ := exists_smul_of_bump_zero R F hΔ1 hz1
      have hc0 : ntBivEvaluate R F state.1 z.1 z.2 = c • Δ₀ := by
        have hmul : Δ₁ * (ntBivEvaluate R F state.1 z.1 z.2 - c • Δ₀) = 0 := by
          rw [hc, Algebra.smul_def] at hz0
          rw [Algebra.smul_def]
          linear_combination hz0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΔ1)
      apply mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hc0, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [ntBivEvaluate_point_sub, ntBivEvaluate_point_smul, hc, sub_self]

-- ============================================================
-- Part 4: Base Case and Induction over Linearly Independent Points
-- ============================================================

private lemma ntInterpolationState_nil_invariant
    (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F] (k : ℕ) :
    let state := ntInterpolationState R F k []
    ntSideMinimal R F k state.1 [] false ∧
    ntSideMinimal R F k state.2 [] true ∧
    (∀ z : F × F,
      ntBivEvaluate R F state.1 z.1 z.2 = 0 →
      ntBivEvaluate R F state.2 z.1 z.2 = 0 →
      z ∈ Submodule.span R {u | u ∈ ([] : List (F × F))}) := by
  dsimp only [ntInterpolationState, List.foldl_nil]
  have hXne : ntByVariable F false ≠ 0 := by simp [ntByVariable]
  have hYne : ntByVariable F true ≠ 0 := by simp [ntByVariable]
  have hXkey : ntLeadKey F k (ntByVariable F false) = ntWeightKey k (false, 0) := by
    simp [ntLeadKey, ntByVariable]
  have hYkey : ntLeadKey F k (ntByVariable F true) = ntWeightKey k (true, 0) := by
    simp [ntLeadKey, ntByVariable]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hXne, fun _ h => False.elim (List.not_mem_nil h),
      ⟨0, by simp [ntByVariable], hXkey⟩, ?_⟩
    intro q _ _ ⟨n, _, hqn⟩
    unfold ntPrecedes
    rw [hqn, hXkey]
    simp [ntWeightKey]
  · refine ⟨hYne, fun _ h => False.elim (List.not_mem_nil h),
      ⟨0, by simp [ntByVariable], hYkey⟩, ?_⟩
    intro q _ _ ⟨n, _, hqn⟩
    unfold ntPrecedes
    rw [hqn, hYkey]
    simp [ntWeightKey]
  · intro ⟨x, y⟩ hx hy
    have hx0 : x = 0 := by
      simpa [ntByVariable, ntBivEvaluate_single] using hx
    have hy0 : y = 0 := by
      simpa [ntByVariable, ntBivEvaluate_single] using hy
    subst hx0 hy0
    exact Submodule.zero_mem _

private lemma ntInterpolation_induct
    (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k r : ℕ) (v : Fin r → F × F) (hv : LinearIndependent R v) :
    ∀ (m : ℕ) (hm : m ≤ r),
      let pts := List.ofFn (fun i : Fin m => v (Fin.castLE hm i))
      let state := ntInterpolationState R F k pts
      ntSideMinimal R F k state.1 pts false ∧
      ntSideMinimal R F k state.2 pts true ∧
      (∀ z : F × F,
        ntBivEvaluate R F state.1 z.1 z.2 = 0 →
        ntBivEvaluate R F state.2 z.1 z.2 = 0 →
        z ∈ Submodule.span R {u | u ∈ pts}) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ntInterpolationState_nil_invariant R F k
  | succ m ih =>
    intro hm1
    have hm : m ≤ r := Nat.le_of_succ_le hm1
    obtain ⟨hf0, hf1, hker⟩ := ih hm
    set pts_m := List.ofFn (fun i : Fin m => v (Fin.castLE hm i))
    set pt := v ⟨m, hm1⟩
    have hofFn : List.ofFn (fun i : Fin (m + 1) => v (Fin.castLE hm1 i)) = pts_m ++ [pt] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hpt : pt ∉ Submodule.span R {u | u ∈ pts_m} := by
      have hsub : {u | u ∈ pts_m} ⊆ v '' {j : Fin r | j ≠ ⟨m, hm1⟩} := by
        intro u hu
        simp only [Set.mem_ofPred_eq, pts_m, List.mem_ofFn] at hu
        obtain ⟨i, rfl⟩ := hu
        refine ⟨Fin.castLE hm i, ?_, rfl⟩
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castLE] at hval
        exact Nat.ne_of_lt i.isLt hval
      intro hmem
      have hmem2 : v ⟨m, hm1⟩ ∈ Submodule.span R (v '' {j : Fin r | j ≠ ⟨m, hm1⟩}) :=
        Submodule.span_mono hsub hmem
      exact hv.notMem_span_image (s := {j : Fin r | j ≠ ⟨m, hm1⟩}) (by simp) hmem2
    have hstep_eq : ntInterpolationState R F k (pts_m ++ [pt]) =
        ntInterpolationStep R F k (ntInterpolationState R F k pts_m) pt := by
      simp only [ntInterpolationState, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hofFn, hstep_eq]
    exact ntInterpolationStep_preserves R F k hf0 hf1 hker hpt

-- ============================================================
-- Part 5: Main Theorem
-- ============================================================

theorem solution : Audit.A3804.claim_16 := by
  intro R F _ _ _ _ _ ℓ k r A basis _ _ _ hbasis
  let ι : ntAmbient R F A →ₗ[R] F × F :=
    LinearMap.prodMap (ntAlphaSpan R F A).subtype LinearMap.id
  have hι_inj : Function.Injective ι := by
    intro a b h
    have h1 : a.1.val = b.1.val := congrArg (Prod.fst : F × F → F) h
    have h2 : a.2 = b.2 := congrArg (Prod.snd : F × F → F) h
    exact Prod.ext (Subtype.ext h1) h2
  have hv : LinearIndependent R (fun i : Fin r => ((basis i).1.val, (basis i).2)) := by
    have hmap := hbasis.map' ι (LinearMap.ker_eq_bot.mpr hι_inj)
    exact hmap
  obtain ⟨hf0, hf1, _⟩ := ntInterpolation_induct R F k r
    (fun i : Fin r => ((basis i).1.val, (basis i).2)) hv r le_rfl
  exact ⟨hf0, hf1⟩

end Sub.S6294
