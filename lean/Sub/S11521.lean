import Mathlib
import Audit.A3788

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11521

open Audit.A3788
open scoped BigOperators

-- 隐含条件：基的线性无关性保证新点不在已有点的张成空间内，故两个求值不能同时为零。
-- 退化情形：当 r 为零时，点列表为空，初始状态直接满足两侧的极小性。
-- ============================================================
-- Part 1: Weight Keys, Lead Keys, Lead Sides, and Operations
-- ============================================================

private lemma s6294_ntWeightKey_shift (k : ℕ) (m : Bool × ℕ) :
    ntWeightKey k (ntShiftTag m) = ntWeightKey k m + 2 := by
  rcases m with ⟨s, n⟩
  cases s <;> simp [ntWeightKey, ntShiftTag] <;> omega

private lemma s6294_ntShiftTag_injective : Function.Injective ntShiftTag := by
  rintro ⟨s1, n1⟩ ⟨s2, n2⟩ h
  simp only [ntShiftTag, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

private lemma s6294_ntLeadSide_exists {F : Type} [Field F] (k : ℕ) {p : NtBivariate F} (hp : p ≠ 0) :
    ntLeadSide F k p false ∨ ntLeadSide F k p true := by
  obtain ⟨⟨s, n⟩, hm, hkey⟩ := ntLeadKey_attained F k p hp
  cases s
  · exact Or.inl ⟨n, Finsupp.mem_support_iff.mp hm, hkey.symm⟩
  · exact Or.inr ⟨n, Finsupp.mem_support_iff.mp hm, hkey.symm⟩

private lemma s6294_ntLeadSide_parity {F : Type} [Field F] (k : ℕ) {p : NtBivariate F} {s : Bool}
    (hs : ntLeadSide F k p s) :
    ntLeadKey F k p % 2 = (if s then 0 else 1) ∧ 0 < ntLeadKey F k p := by
  obtain ⟨n, _, hkey⟩ := hs
  rw [hkey]
  cases s
  · simp [ntWeightKey]
  · simp [ntWeightKey]; omega

private lemma s6294_ntLeadKey_ne_of_diff_side {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
    (hp : ntLeadSide F k p false) (hq : ntLeadSide F k q true) :
    ntLeadKey F k p ≠ ntLeadKey F k q := by
  have h1 := (s6294_ntLeadSide_parity k hp).1
  have h2 := (s6294_ntLeadSide_parity k hq).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  omega

private lemma s6294_ntWeightedDegree_le_iff_leadKey_lt {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
    (hp : ntLeadSide F k p false) (hq : ntLeadSide F k q true) :
    ntWeightedDegree F k p ≤ ntWeightedDegree F k q ↔ ntLeadKey F k p < ntLeadKey F k q := by
  have h1 := s6294_ntLeadSide_parity k hp
  have h2 := s6294_ntLeadSide_parity k hq
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  unfold ntWeightedDegree
  omega

private lemma s6294_ntLeadKey_smul_le {F : Type} [Field F] (k : ℕ) (c : F) (p : NtBivariate F) :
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

private lemma s6294_ntLeadKey_smul_eq {F : Type} [Field F] (k : ℕ) {c : F} (hc : c ≠ 0) (p : NtBivariate F) :
    ntLeadKey F k (c • p) = ntLeadKey F k p := by
  classical
  unfold ntLeadKey
  have hsupp : (c • p).support = p.support := by
    ext i
    simp [Finsupp.mem_support_iff, hc]
  rw [hsupp]

private lemma s6294_ntLeadSide_smul {F : Type} [Field F] (k : ℕ) {c : F} (hc : c ≠ 0)
    {p : NtBivariate F} {s : Bool} (hs : ntLeadSide F k p s) :
    ntLeadSide F k (c • p) s := by
  obtain ⟨n, hn, hkey⟩ := hs
  refine ⟨n, ?_, ?_⟩
  · simp [Finsupp.smul_apply, smul_eq_mul, hc, hn]
  · rw [s6294_ntLeadKey_smul_eq k hc p, hkey]

private lemma s6294_ntLeadKey_add_le {F : Type} [Field F] (k : ℕ) (p q : NtBivariate F) :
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

private lemma s6294_ntLeadKey_neg {F : Type} [Field F] (k : ℕ) (p : NtBivariate F) :
    ntLeadKey F k (-p) = ntLeadKey F k p := by
  have h : -p = (-1 : F) • p := by simp
  rw [h]
  exact s6294_ntLeadKey_smul_eq k (neg_ne_zero.mpr one_ne_zero) p

private lemma s6294_ntLeadSide_neg {F : Type} [Field F] (k : ℕ) {p : NtBivariate F} {s : Bool}
    (hs : ntLeadSide F k p s) : ntLeadSide F k (-p) s := by
  have h : -p = (-1 : F) • p := by simp
  rw [h]
  exact s6294_ntLeadSide_smul k (neg_ne_zero.mpr one_ne_zero) hs

private lemma s6294_ntLeadKey_add_of_lt {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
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
    have h1 := s6294_ntLeadKey_add_le k p q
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

private lemma s6294_ntLeadKey_sub_of_lt {F : Type} [Field F] (k : ℕ) {p q : NtBivariate F}
    (hlt : ntLeadKey F k q < ntLeadKey F k p) :
    p - q ≠ 0 ∧ ntLeadKey F k (p - q) = ntLeadKey F k p ∧
      ∀ s : Bool, ntLeadSide F k p s → ntLeadSide F k (p - q) s := by
  rw [sub_eq_add_neg]
  have hlt' : ntLeadKey F k (-q) < ntLeadKey F k p := by
    rw [s6294_ntLeadKey_neg]
    exact hlt
  exact s6294_ntLeadKey_add_of_lt k hlt'

private lemma s6294_ntBivQPower_apply_shift (R F : Type) [Field R] [Fintype R] [Field F]
    (p : NtBivariate F) (m : Bool × ℕ) :
    ntBivQPower R F p (ntShiftTag m) = (p m) ^ Fintype.card R := by
  unfold ntBivQPower
  exact (Finsupp.mapDomain_apply_of_injective s6294_ntShiftTag_injective _ m).trans Finsupp.mapRange_apply

private lemma s6294_ntBivQPower_support (R F : Type) [Field R] [Fintype R] [Field F]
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
    rw [s6294_ntBivQPower_apply_shift]
    exact pow_ne_zero _ (Finsupp.mem_support_iff.mp hm)

private lemma s6294_ntBivQPower_props (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) {p : NtBivariate F} (hp : p ≠ 0) :
    ntBivQPower R F p ≠ 0 ∧
      ntLeadKey F k (ntBivQPower R F p) = ntLeadKey F k p + 2 ∧
      ∀ s : Bool, ntLeadSide F k p s → ntLeadSide F k (ntBivQPower R F p) s := by
  have hsupp : (ntBivQPower R F p).support = p.support.image ntShiftTag := s6294_ntBivQPower_support R F p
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
      rw [s6294_ntWeightKey_shift]
      have := Finset.le_sup (f := ntWeightKey k) hm
      omega
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup p.support hpne (ntWeightKey k)
      rw [hmax]
      have h1 : ntWeightKey k (ntShiftTag a) ≤ p.support.sup (ntWeightKey k ∘ ntShiftTag) :=
        Finset.le_sup (f := ntWeightKey k ∘ ntShiftTag) ha
      rw [s6294_ntWeightKey_shift] at h1
      exact h1
  refine ⟨hne, hkey, ?_⟩
  intro s ⟨n, hn, hsn⟩
  refine ⟨n + 1, ?_, ?_⟩
  · change ntBivQPower R F p (ntShiftTag (s, n)) ≠ 0
    rw [s6294_ntBivQPower_apply_shift]
    exact pow_ne_zero _ hn
  · rw [hkey, hsn]
    exact (s6294_ntWeightKey_shift k (s, n)).symm

private lemma s6294_ntBivQPower_iter_props (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) {p : NtBivariate F} (hp : p ≠ 0) (d : ℕ) :
    (ntBivQPower R F)^[d] p ≠ 0 ∧
      ntLeadKey F k ((ntBivQPower R F)^[d] p) = ntLeadKey F k p + 2 * d ∧
      ∀ s : Bool, ntLeadSide F k p s → ntLeadSide F k ((ntBivQPower R F)^[d] p) s := by
  induction d with
  | zero =>
    refine ⟨hp, by simp, fun _ h => h⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hne, hkey, hside⟩ := s6294_ntBivQPower_props R F k ih.1
    refine ⟨hne, ?_, fun s hs => hside s (ih.2.2 s hs)⟩
    rw [hkey, ih.2.1]
    omega

-- ============================================================
-- Part 2: Evaluation Linearity, Frobenius, and Root Space
-- ============================================================

private lemma s6294_ntBivEvaluate_zero (R F : Type) [Field R] [Fintype R] [Field F] (x y : F) :
    ntBivEvaluate R F 0 x y = 0 :=
  map_zero (ntEvalBivAdd R F x y)

private lemma s6294_ntBivEvaluate_add (R F : Type) [Field R] [Fintype R] [Field F]
    (p q : NtBivariate F) (x y : F) :
    ntBivEvaluate R F (p + q) x y = ntBivEvaluate R F p x y + ntBivEvaluate R F q x y :=
  map_add (ntEvalBivAdd R F x y) p q

private lemma s6294_ntBivEvaluate_smul (R F : Type) [Field R] [Fintype R] [Field F]
    (c : F) (p : NtBivariate F) (x y : F) :
    ntBivEvaluate R F (c • p) x y = c * ntBivEvaluate R F p x y := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [s6294_ntBivEvaluate_zero]
  · unfold ntBivEvaluate Finsupp.sum
    have hsupp : (c • p).support = p.support := by
      ext i
      simp [Finsupp.mem_support_iff, hc]
    rw [hsupp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp [Finsupp.smul_apply, smul_eq_mul, mul_assoc]

private lemma s6294_pow_card_pow_add (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (n : ℕ) (a b : F) :
    (a + b) ^ (Fintype.card R ^ n) = a ^ (Fintype.card R ^ n) + b ^ (Fintype.card R ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact map_add (FiniteField.frobeniusAlgHom R F) _ _

private lemma s6294_pow_card_pow_sub (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (n : ℕ) (a b : F) :
    (a - b) ^ (Fintype.card R ^ n) = a ^ (Fintype.card R ^ n) - b ^ (Fintype.card R ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact map_sub (FiniteField.frobeniusAlgHom R F) _ _

private lemma s6294_pow_card_pow_smul (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (n : ℕ) (c : R) (a : F) :
    (c • a) ^ (Fintype.card R ^ n) = c • (a ^ (Fintype.card R ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, ih]
    exact map_smul (FiniteField.frobeniusAlgHom R F) c _

private lemma s6294_ntBivEvaluate_point_sub (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (x1 y1 x2 y2 : F) :
    ntBivEvaluate R F p (x1 - x2) (y1 - y2) =
      ntBivEvaluate R F p x1 y1 - ntBivEvaluate R F p x2 y2 := by
  unfold ntBivEvaluate Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨s, n⟩ _
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, s6294_pow_card_pow_sub R F, mul_sub]
  · simp only [↓reduceIte, s6294_pow_card_pow_sub R F, mul_sub]

private lemma s6294_ntBivEvaluate_point_smul (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (c : R) (x y : F) :
    ntBivEvaluate R F p (c • x) (c • y) = c • ntBivEvaluate R F p x y := by
  unfold ntBivEvaluate Finsupp.sum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨s, n⟩ _
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, s6294_pow_card_pow_smul R F, mul_smul_comm]
  · simp only [↓reduceIte, s6294_pow_card_pow_smul R F, mul_smul_comm]

private lemma s6294_ntBivEvaluate_qPower (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (x y : F) :
    ntBivEvaluate R F (ntBivQPower R F p) x y = (ntBivEvaluate R F p x y) ^ Fintype.card R := by
  unfold ntBivEvaluate Finsupp.sum
  rw [s6294_ntBivQPower_support R F p, Finset.sum_image (fun _ _ _ _ h => s6294_ntShiftTag_injective h)]
  have hfro : (∑ m ∈ p.support, p m * (if m.1 then y else x) ^ Fintype.card R ^ m.2) ^ Fintype.card R =
      ∑ m ∈ p.support, (p m * (if m.1 then y else x) ^ Fintype.card R ^ m.2) ^ Fintype.card R :=
    map_sum (FiniteField.frobeniusAlgHom R F) _ _
  rw [hfro]
  apply Finset.sum_congr rfl
  intro m _
  rw [s6294_ntBivQPower_apply_shift, mul_pow, ← pow_mul, ← pow_succ]
  rfl

private lemma s6294_ntBivEvaluate_qPower_iter (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : NtBivariate F) (d : ℕ) (x y : F) :
    ntBivEvaluate R F ((ntBivQPower R F)^[d] p) x y =
      (ntBivEvaluate R F p x y) ^ (Fintype.card R ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', s6294_ntBivEvaluate_qPower, ih, ← pow_mul, ← pow_succ]

private lemma s6294_ntVanishesAt_qPower_iter (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {p : NtBivariate F} {pts : List (F × F)} (hvan : ntVanishesAt R F p pts) (d : ℕ) :
    ntVanishesAt R F ((ntBivQPower R F)^[d] p) pts := by
  intro u hu
  rw [s6294_ntBivEvaluate_qPower_iter, hvan u hu]
  exact zero_pow (pow_ne_zero d Fintype.card_pos.ne')

private lemma s6294_exists_smul_of_bump_zero (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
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

private lemma s6294_bump_props (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) {f : NtBivariate F} {pts : List (F × F)} {pt : F × F} {s : Bool}
    (hf : f ≠ 0) (hvan : ntVanishesAt R F f pts) (hside : ntLeadSide F k f s) :
    let Δ := ntBivEvaluate R F f pt.1 pt.2
    let b := ntBivQPower R F f - (Δ ^ (Fintype.card R - 1)) • f
    b ≠ 0 ∧ ntLeadKey F k b = ntLeadKey F k f + 2 ∧ ntLeadSide F k b s ∧
      ntVanishesAt R F b (pts ++ [pt]) := by
  intro Δ b
  obtain ⟨_, hqkey, hqside⟩ := s6294_ntBivQPower_props R F k hf
  have hlt : ntLeadKey F k ((Δ ^ (Fintype.card R - 1)) • f) < ntLeadKey F k (ntBivQPower R F f) := by
    have hle := s6294_ntLeadKey_smul_le k (Δ ^ (Fintype.card R - 1)) f
    omega
  obtain ⟨hbne, hbkey, hbside⟩ := s6294_ntLeadKey_sub_of_lt k hlt
  refine ⟨hbne, hbkey.trans hqkey, hbside s (hqside s hside), ?_⟩
  intro u hu
  rw [List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · simp only [b, ntBivEvaluate_sub, s6294_ntBivEvaluate_qPower, s6294_ntBivEvaluate_smul, hvan u hu,
      zero_pow Fintype.card_pos.ne', mul_zero, sub_self]
  · simp only [b, ntBivEvaluate_sub, s6294_ntBivEvaluate_qPower, s6294_ntBivEvaluate_smul]
    change Δ ^ Fintype.card R - Δ ^ (Fintype.card R - 1) * Δ = 0
    have hq1 : 1 ≤ Fintype.card R := Fintype.card_pos
    rw [← pow_succ, Nat.sub_add_cancel hq1, sub_self]

private lemma s6294_no_small_nonvanishing_of_zero_side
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
      rw [h0, s6294_ntBivEvaluate_zero] at hgPt
      exact hgPt rfl
    have hside : ntLeadSide F k g sKeep ∨ ntLeadSide F k g (!sKeep) := by
      rcases s6294_ntLeadSide_exists k hgNe with h1 | h2
      · cases sKeep
        · exact Or.inl h1
        · exact Or.inr h1
      · cases sKeep
        · exact Or.inr h2
        · exact Or.inl h2
    rcases hside with hsKeep | hsOther
    · have hge : ntLeadKey F k fKeep ≤ ntLeadKey F k g :=
        not_lt.mp (hKeep.2.2.2 g hgNe hgVan hsKeep)
      have hp1 := (s6294_ntLeadSide_parity k hKeep.2.2.1).1
      have hp2 := (s6294_ntLeadSide_parity k hsKeep).1
      have hd_exists : ∃ d : ℕ, ntLeadKey F k g = ntLeadKey F k fKeep + 2 * d :=
        ⟨(ntLeadKey F k g - ntLeadKey F k fKeep) / 2, by omega⟩
      obtain ⟨d, hd⟩ := hd_exists
      set u := (ntBivQPower R F)^[d] fKeep
      obtain ⟨huNe, huKey, _⟩ := s6294_ntBivQPower_iter_props R F k hKeep.1 d
      have huKeyEq : ntLeadKey F k u = ntLeadKey F k g := huKey.trans hd.symm
      have hnp : ¬ ntPrecedes F k g u := by unfold ntPrecedes; omega
      have hnq : ¬ ntPrecedes F k u g := by unfold ntPrecedes; omega
      obtain ⟨γ, hltg, _⟩ := ntCancelEqualLeadingNonzero F k g u hgNe huNe hnp hnq
      have huVan : ntVanishesAt R F u pts := s6294_ntVanishesAt_qPower_iter R F hKeep.2.1 d
      have huPt : ntBivEvaluate R F u pt.1 pt.2 = 0 := by
        rw [s6294_ntBivEvaluate_qPower_iter, hKeepPt]
        exact zero_pow (pow_ne_zero d Fintype.card_pos.ne')
      have hg'Van : ntVanishesAt R F (g + γ • u) pts := by
        intro w hw
        rw [s6294_ntBivEvaluate_add, s6294_ntBivEvaluate_smul, hgVan w hw, huVan w hw, mul_zero, add_zero]
      have hg'Pt : ntBivEvaluate R F (g + γ • u) pt.1 pt.2 ≠ 0 := by
        rw [s6294_ntBivEvaluate_add, s6294_ntBivEvaluate_smul, huPt, mul_zero, add_zero]
        exact hgPt
      have hltN : ntLeadKey F k (g + γ • u) < N := by
        rw [← hN]
        exact hltg
      exact ih (ntLeadKey F k (g + γ • u)) hltN (g + γ • u) rfl hg'Van hg'Pt (lt_trans hltN hgLt)
    · exact hOther.2.2.2 g hgNe hgVan hsOther (by unfold ntPrecedes; rw [hN]; exact hgLt)

private lemma s6294_minimal_bumped_of_zero_other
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
  obtain ⟨hbNe, hbKey, hbSide, hbVan⟩ := s6294_bump_props R F k hBump.1 hBump.2.1 hBump.2.2.1
  refine ⟨hbNe, hbVan, hbSide, ?_⟩
  intro h hhNe hhVan hhSide hlt
  have hhVanPts : ntVanishesAt R F h pts := fun u hu => hhVan u (List.mem_append_left _ hu)
  have hhPt : ntBivEvaluate R F h pt.1 pt.2 = 0 := hhVan pt (List.mem_append_right _ (List.mem_singleton_self _))
  have hge : ntLeadKey F k fBump ≤ ntLeadKey F k h :=
    not_lt.mp (hBump.2.2.2 h hhNe hhVanPts hhSide)
  have hp1 := (s6294_ntLeadSide_parity k hBump.2.2.1).1
  have hp2 := (s6294_ntLeadSide_parity k hhSide).1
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
    rw [s6294_ntBivEvaluate_add, s6294_ntBivEvaluate_smul, hhVanPts u hu, hBump.2.1 u hu, mul_zero, add_zero]
  have hgPt : ntBivEvaluate R F (h + γ • fBump) pt.1 pt.2 ≠ 0 := by
    rw [s6294_ntBivEvaluate_add, s6294_ntBivEvaluate_smul, hhPt, zero_add]
    exact mul_ne_zero hγNe hBumpPt
  exact s6294_no_small_nonvanishing_of_zero_side R F k hKeep hBump hKeepPt (h + γ • fBump) hgVan hgPt hltB

private lemma s6294_minimal_bumped_of_lt_other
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
  obtain ⟨hbNe, hbKey, hbSide, hbVan⟩ := s6294_bump_props R F k hBump.1 hBump.2.1 hBump.2.2.1
  refine ⟨hbNe, hbVan, hbSide, ?_⟩
  intro h hhNe hhVan hhSide hlt
  have hhVanPts : ntVanishesAt R F h pts := fun u hu => hhVan u (List.mem_append_left _ hu)
  have hhPt : ntBivEvaluate R F h pt.1 pt.2 = 0 := hhVan pt (List.mem_append_right _ (List.mem_singleton_self _))
  have hge : ntLeadKey F k fBump ≤ ntLeadKey F k h :=
    not_lt.mp (hBump.2.2.2 h hhNe hhVanPts hhSide)
  have hp1 := (s6294_ntLeadSide_parity k hBump.2.2.1).1
  have hp2 := (s6294_ntLeadSide_parity k hhSide).1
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
    rw [s6294_ntBivEvaluate_add, s6294_ntBivEvaluate_smul, hhVanPts u hu, hBump.2.1 u hu, mul_zero, add_zero]
  have hgPt : ntBivEvaluate R F g pt.1 pt.2 ≠ 0 := by
    rw [s6294_ntBivEvaluate_add, s6294_ntBivEvaluate_smul, hhPt, zero_add]
    exact mul_ne_zero hγNe hBumpPt
  have hgNe : g ≠ 0 := by
    intro h0
    rw [h0, s6294_ntBivEvaluate_zero] at hgPt
    exact hgPt rfl
  have hgSide : ntLeadSide F k g sBump ∨ ntLeadSide F k g (!sBump) := by
    rcases s6294_ntLeadSide_exists k hgNe with h1 | h2
    · cases sBump
      · exact Or.inl h1
      · exact Or.inr h1
    · cases sBump
      · exact Or.inr h2
      · exact Or.inl h2
  rcases hgSide with hs1 | hs2
  · exact hBump.2.2.2 g hgNe hgVan hs1 hltB
  · exact hOther.2.2.2 g hgNe hgVan hs2 (lt_trans hltB hLt)

private lemma s6294_mem_span_append_singleton {R M : Type} [Field R] [AddCommGroup M] [Module R M]
    {pts : List M} {pt z : M} {c : R}
    (hsub : z - c • pt ∈ Submodule.span R {u | u ∈ pts}) :
    z ∈ Submodule.span R {u | u ∈ pts ++ [pt]} := by
  have h1 : z - c • pt ∈ Submodule.span R {u | u ∈ pts ++ [pt]} :=
    Submodule.span_mono (fun u hu => List.mem_append_left _ hu) hsub
  have h2 : c • pt ∈ Submodule.span R {u | u ∈ pts ++ [pt]} :=
    Submodule.smul_mem _ c (Submodule.subset_span (List.mem_append_right _ (List.mem_singleton_self _)))
  have h3 := Submodule.add_mem _ h1 h2
  simpa only [sub_add_cancel] using h3

private lemma s6294_ntInterpolationStep_preserves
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
    · exact s6294_minimal_bumped_of_zero_other R F k (sKeep := false) hf0 hf1 hΔ0 hΔ1ne
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_qPower, s6294_ntBivEvaluate_smul] at hz1
      obtain ⟨c, hc⟩ := s6294_exists_smul_of_bump_zero R F hΔ1ne hz1
      apply s6294_mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hz0]
        change 0 - c • Δ₀ = 0
        rw [hΔ0, smul_zero, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hc, sub_self]
  · -- Branch 2: Δ₀ ≠ 0, Δ₁ = 0
    refine ⟨?_, ?_, ?_⟩
    · exact s6294_minimal_bumped_of_zero_other R F k (sKeep := true) hf1 hf0 hΔ1 hΔ0
    · refine ⟨hf1.1, ?_, hf1.2.2.1, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hf1.2.1 u hu
        · exact hΔ1
      · intro h hhNe hhVan hhSide
        exact hf1.2.2.2 h hhNe (fun u hu => hhVan u (List.mem_append_left _ hu)) hhSide
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_qPower, s6294_ntBivEvaluate_smul] at hz0
      obtain ⟨c, hc⟩ := s6294_exists_smul_of_bump_zero R F hΔ0 hz0
      apply s6294_mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hc, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hz1]
        change 0 - c • Δ₁ = 0
        rw [hΔ1, smul_zero, sub_self]
  · -- Branch 3: Δ₀ ≠ 0, Δ₁ ≠ 0, deg state.1 ≤ deg state.2
    have hlt01 : ntLeadKey F k state.1 < ntLeadKey F k state.2 :=
      (s6294_ntWeightedDegree_le_iff_leadKey_lt k hf0.2.2.1 hf1.2.2.1).mp hdeg
    refine ⟨?_, ?_, ?_⟩
    · exact s6294_minimal_bumped_of_lt_other R F k (sBump := false) hf0 hf1 hΔ0 hlt01
    · have hlt_smul : ntLeadKey F k (Δ₁ • state.1) < ntLeadKey F k (-(Δ₀ • state.2)) := by
        rw [s6294_ntLeadKey_neg, s6294_ntLeadKey_smul_eq k hΔ1, s6294_ntLeadKey_smul_eq k hΔ0]
        exact hlt01
      have hcmb_eq : Δ₁ • state.1 - Δ₀ • state.2 = -(Δ₀ • state.2) + Δ₁ • state.1 := by abel
      obtain ⟨hcmbNe, hcmbKey, hcmbSide⟩ := s6294_ntLeadKey_add_of_lt k hlt_smul
      rw [← hcmb_eq] at hcmbNe hcmbKey hcmbSide
      have hcmbKeyEq : ntLeadKey F k (Δ₁ • state.1 - Δ₀ • state.2) = ntLeadKey F k state.2 := by
        rw [hcmbKey, s6294_ntLeadKey_neg, s6294_ntLeadKey_smul_eq k hΔ0]
      have hcmbSideTrue : ntLeadSide F k (Δ₁ • state.1 - Δ₀ • state.2) true :=
        hcmbSide true (s6294_ntLeadSide_neg k (s6294_ntLeadSide_smul k hΔ0 hf1.2.2.1))
      refine ⟨hcmbNe, ?_, hcmbSideTrue, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_smul, s6294_ntBivEvaluate_smul,
              hf0.2.1 u hu, hf1.2.1 u hu, mul_zero, mul_zero, sub_self]
        · rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_smul, s6294_ntBivEvaluate_smul]
          change Δ₁ * Δ₀ - Δ₀ * Δ₁ = 0
          ring
      · intro h hhNe hhVan hhSide
        unfold ntPrecedes
        rw [hcmbKeyEq]
        exact hf1.2.2.2 h hhNe (fun u hu => hhVan u (List.mem_append_left _ hu)) hhSide
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_qPower, s6294_ntBivEvaluate_smul] at hz0
      rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_smul, s6294_ntBivEvaluate_smul] at hz1
      obtain ⟨c, hc⟩ := s6294_exists_smul_of_bump_zero R F hΔ0 hz0
      have hc1 : ntBivEvaluate R F state.2 z.1 z.2 = c • Δ₁ := by
        have hmul : Δ₀ * (ntBivEvaluate R F state.2 z.1 z.2 - c • Δ₁) = 0 := by
          rw [hc, Algebra.smul_def] at hz1
          rw [Algebra.smul_def]
          linear_combination -hz1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΔ0)
      apply s6294_mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hc, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hc1, sub_self]
  · -- Branch 4: Δ₀ ≠ 0, Δ₁ ≠ 0, deg state.2 < deg state.1
    have hlt10 : ntLeadKey F k state.2 < ntLeadKey F k state.1 := by
      have h1 := (s6294_ntWeightedDegree_le_iff_leadKey_lt k hf0.2.2.1 hf1.2.2.1).not.mp hdeg
      have hne := s6294_ntLeadKey_ne_of_diff_side k hf0.2.2.1 hf1.2.2.1
      omega
    refine ⟨?_, ?_, ?_⟩
    · have hlt_smul : ntLeadKey F k (Δ₀ • state.2) < ntLeadKey F k (Δ₁ • state.1) := by
        rw [s6294_ntLeadKey_smul_eq k hΔ0, s6294_ntLeadKey_smul_eq k hΔ1]
        exact hlt10
      obtain ⟨hcmbNe, hcmbKey, hcmbSide⟩ := s6294_ntLeadKey_sub_of_lt k hlt_smul
      have hcmbKeyEq : ntLeadKey F k (Δ₁ • state.1 - Δ₀ • state.2) = ntLeadKey F k state.1 := by
        rw [hcmbKey, s6294_ntLeadKey_smul_eq k hΔ1]
      have hcmbSideFalse : ntLeadSide F k (Δ₁ • state.1 - Δ₀ • state.2) false :=
        hcmbSide false (s6294_ntLeadSide_smul k hΔ1 hf0.2.2.1)
      refine ⟨hcmbNe, ?_, hcmbSideFalse, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_smul, s6294_ntBivEvaluate_smul,
              hf0.2.1 u hu, hf1.2.1 u hu, mul_zero, mul_zero, sub_self]
        · rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_smul, s6294_ntBivEvaluate_smul]
          change Δ₁ * Δ₀ - Δ₀ * Δ₁ = 0
          ring
      · intro h hhNe hhVan hhSide
        unfold ntPrecedes
        rw [hcmbKeyEq]
        exact hf0.2.2.2 h hhNe (fun u hu => hhVan u (List.mem_append_left _ hu)) hhSide
    · exact s6294_minimal_bumped_of_lt_other R F k (sBump := true) hf1 hf0 hΔ1 hlt10
    · intro z hz0 hz1
      rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_smul, s6294_ntBivEvaluate_smul] at hz0
      rw [ntBivEvaluate_sub, s6294_ntBivEvaluate_qPower, s6294_ntBivEvaluate_smul] at hz1
      obtain ⟨c, hc⟩ := s6294_exists_smul_of_bump_zero R F hΔ1 hz1
      have hc0 : ntBivEvaluate R F state.1 z.1 z.2 = c • Δ₀ := by
        have hmul : Δ₁ * (ntBivEvaluate R F state.1 z.1 z.2 - c • Δ₀) = 0 := by
          rw [hc, Algebra.smul_def] at hz0
          rw [Algebra.smul_def]
          linear_combination hz0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΔ1)
      apply s6294_mem_span_append_singleton (c := c)
      apply hker (z - c • pt)
      · change ntBivEvaluate R F state.1 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hc0, sub_self]
      · change ntBivEvaluate R F state.2 (z.1 - c • pt.1) (z.2 - c • pt.2) = 0
        rw [s6294_ntBivEvaluate_point_sub, s6294_ntBivEvaluate_point_smul, hc, sub_self]

-- ============================================================
-- Part 4: Base Case and Induction over Linearly Independent Points
-- ============================================================

private lemma s6294_ntInterpolationState_nil_invariant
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

private lemma s6294_ntInterpolation_induct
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
    exact s6294_ntInterpolationState_nil_invariant R F k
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
    exact s6294_ntInterpolationStep_preserves R F k hf0 hf1 hker hpt

-- ============================================================
-- Part 5: Main Theorem
-- ============================================================

theorem prove_claim_16 : Audit.A3788.claim_16 := by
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
  obtain ⟨hf0, hf1, _⟩ := s6294_ntInterpolation_induct R F k r
    (fun i : Fin r => ((basis i).1.val, (basis i).2)) hv r le_rfl
  exact ⟨hf0, hf1⟩

-- 隐含条件：比较的子空间对须有相同的指定维数和距离。
-- 退化情形：若不存在这样的子空间对，可取计数常数为零，全称结论由前提矛盾得到。
lemma s9493_aux_finrank_map {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] W) (C : Submodule K W) :
    Module.finrank K (C.map φ.toLinearMap) = Module.finrank K C :=
  (LinearEquiv.finrank_eq (φ.submoduleMap C)).symm

lemma s9493_aux_map_inf {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] W) (A B : Submodule K W) :
    (A ⊓ B).map φ.toLinearMap = A.map φ.toLinearMap ⊓ B.map φ.toLinearMap := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', h⟩⟩
    have hxx : x = x' := φ.injective h.symm
    subst hxx
    exact ⟨x, ⟨hx, hx'⟩, rfl⟩

lemma s9493_aux_dist_map {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] W) (A B : Submodule K W) :
    ncDistance (A.map φ.toLinearMap) (B.map φ.toLinearMap) = ncDistance A B := by
  unfold ncDistance
  rw [← Submodule.map_sup, ← s9493_aux_map_inf, s9493_aux_finrank_map, s9493_aux_finrank_map]

lemma s9493_aux_compl_in {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {U A : Submodule K W} (hUA : U ≤ A) :
    ∃ A₁ : Submodule K W, Disjoint U A₁ ∧ U ⊔ A₁ = A ∧
      Module.finrank K A₁ + Module.finrank K U = Module.finrank K A := by
  obtain ⟨A₁', hA₁'⟩ := Submodule.exists_isCompl (U.comap A.subtype)
  refine ⟨A₁'.map A.subtype, ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxU hxA₁
    obtain ⟨y, hy, hyx⟩ := hxA₁
    have hyU : y ∈ U.comap A.subtype := by
      show (y : W) ∈ U
      have hyx' : (y : W) = x := hyx
      rw [hyx']; exact hxU
    have : y = 0 := Submodule.disjoint_def.mp hA₁'.disjoint y hyU hy
    rw [← hyx, this]; rfl
  · have h1 : (U.comap A.subtype) ⊔ A₁' = ⊤ := hA₁'.codisjoint.eq_top
    have h2 := congrArg (Submodule.map A.subtype) h1
    rw [Submodule.map_sup, Submodule.map_comap_subtype, inf_eq_right.mpr hUA] at h2
    rw [h2, Submodule.map_subtype_top]
  · have e1 := (U.comap A.subtype).prodEquivOfIsCompl A₁' hA₁'
    have hfr : Module.finrank K A =
        Module.finrank K (U.comap A.subtype) + Module.finrank K A₁' := by
      rw [← LinearEquiv.finrank_eq e1, Module.finrank_prod]
    have hU : Module.finrank K (U.comap A.subtype) = Module.finrank K U := by
      have hmap : (U.comap A.subtype).map A.subtype = U := by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hUA]
      have h := LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective A.subtype A.subtype_injective
          (U.comap A.subtype))
      rwa [hmap] at h
    have hA₁ : Module.finrank K (A₁'.map A.subtype) = Module.finrank K A₁' :=
      (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective A.subtype A.subtype_injective _)).symm
    omega

lemma s9493_aux_decomp {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (A B : Submodule K W) :
    ∃ (U A₁ B₁ D : Submodule K W)
      (e : (((↥U × ↥A₁) × ↥B₁) × ↥D) ≃ₗ[K] W),
      U = A ⊓ B ∧
      (∀ x, e x = ((x.1.1.1 : W) + (x.1.1.2 : W)) + (x.1.2 : W) + (x.2 : W)) ∧
      A = ((((⊤ : Submodule K ↥U).prod ⊤).prod ⊥).prod ⊥).map e.toLinearMap ∧
      B = ((((⊤ : Submodule K ↥U).prod ⊥).prod ⊤).prod ⊥).map e.toLinearMap ∧
      Module.finrank K A₁ + Module.finrank K U = Module.finrank K A ∧
      Module.finrank K B₁ + Module.finrank K U = Module.finrank K B ∧
      Module.finrank K D + Module.finrank K ↥(A ⊔ B) = Module.finrank K W := by
  obtain ⟨A₁, hdisA, hsupA, hfrA⟩ := s9493_aux_compl_in (U := A ⊓ B) (A := A) inf_le_left
  obtain ⟨B₁, hdisB, hsupB, hfrB⟩ := s9493_aux_compl_in (U := A ⊓ B) (A := B) inf_le_right
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  set U := A ⊓ B with hU
  have hA₁le : A₁ ≤ A := by
    have : A₁ ≤ U ⊔ A₁ := le_sup_right
    rwa [hsupA] at this
  have hB₁le : B₁ ≤ B := by
    have : B₁ ≤ U ⊔ B₁ := le_sup_right
    rwa [hsupB] at this
  have hdisAB₁ : Disjoint A B₁ := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB₁
    have hxU : x ∈ U := ⟨hxA, hB₁le hxB₁⟩
    exact Submodule.disjoint_def.mp hdisB x hxU hxB₁
  have hdisUA₁ : Disjoint U A₁ := hdisA
  -- the sum map
  let eMap : ((↥U × ↥A₁) × ↥B₁) × ↥D →ₗ[K] W :=
    ((U.subtype.coprod A₁.subtype).coprod B₁.subtype).coprod D.subtype
  have heMap : ∀ x, eMap x =
      ((x.1.1.1 : W) + (x.1.1.2 : W)) + (x.1.2 : W) + (x.2 : W) := by
    intro x
    simp [eMap, LinearMap.coprod_apply]
  have hbij : Function.Bijective eMap := by
    constructor
    · intro x y hxy
      -- reduce to kernel
      have h0 : eMap (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      rw [heMap] at h0
      simp only [Prod.fst_sub, Prod.snd_sub, Submodule.coe_sub] at h0
      set u : W := (x.1.1.1 : W) - (y.1.1.1 : W) with hu
      set a : W := (x.1.1.2 : W) - (y.1.1.2 : W) with ha
      set b : W := (x.1.2 : W) - (y.1.2 : W) with hb
      set d : W := (x.2 : W) - (y.2 : W) with hd
      have huU : u ∈ U := U.sub_mem x.1.1.1.2 y.1.1.1.2
      have haA₁ : a ∈ A₁ := A₁.sub_mem x.1.1.2.2 y.1.1.2.2
      have hbB₁ : b ∈ B₁ := B₁.sub_mem x.1.2.2 y.1.2.2
      have hdD : d ∈ D := D.sub_mem x.2.2 y.2.2
      have hsum : ((u + a) + b) + d = 0 := h0
      have hd0 : d = 0 := by
        have hmem : (u + a) + b ∈ A ⊔ B := by
          apply Submodule.add_mem
          · exact Submodule.mem_sup_left (by
              have : u + a ∈ U ⊔ A₁ := Submodule.add_mem _ (Submodule.mem_sup_left huU)
                (Submodule.mem_sup_right haA₁)
              rwa [hsupA] at this)
          · exact Submodule.mem_sup_right (hB₁le hbB₁)
        have : d ∈ A ⊔ B := by
          have := hsum
          have hd_eq : d = -((u + a) + b) := eq_neg_of_add_eq_zero_right hsum
          rw [hd_eq]; exact Submodule.neg_mem _ hmem
        exact Submodule.disjoint_def.mp hD.disjoint d this hdD
      rw [hd0, add_zero] at hsum
      have hb0 : b = 0 := by
        have hmem : u + a ∈ A := by
          have : u + a ∈ U ⊔ A₁ := Submodule.add_mem _ (Submodule.mem_sup_left huU)
            (Submodule.mem_sup_right haA₁)
          rwa [hsupA] at this
        have hb_eq : b = -(u + a) := eq_neg_of_add_eq_zero_right hsum
        have : b ∈ A := by rw [hb_eq]; exact Submodule.neg_mem _ hmem
        exact Submodule.disjoint_def.mp hdisAB₁ b this hbB₁
      rw [hb0, add_zero] at hsum
      have ha0 : a = 0 := by
        have ha_eq : a = -u := eq_neg_of_add_eq_zero_right hsum
        have : a ∈ U := by rw [ha_eq]; exact Submodule.neg_mem _ huU
        exact Submodule.disjoint_def.mp hdisUA₁ a this haA₁
      have hu0 : u = 0 := by rw [ha0, add_zero] at hsum; exact hsum
      -- component equality
      have e1 : x.1.1.1 = y.1.1.1 := Subtype.ext (sub_eq_zero.mp hu0)
      have e2 : x.1.1.2 = y.1.1.2 := Subtype.ext (sub_eq_zero.mp ha0)
      have e3 : x.1.2 = y.1.2 := Subtype.ext (sub_eq_zero.mp hb0)
      have e4 : x.2 = y.2 := Subtype.ext (sub_eq_zero.mp hd0)
      exact Prod.ext (Prod.ext (Prod.ext e1 e2) e3) e4
    · intro w
      have hw : w ∈ (A ⊔ B) ⊔ D := by
        rw [hD.codisjoint.eq_top]; trivial
      obtain ⟨s, hs, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
      have ha' : a ∈ U ⊔ A₁ := by rwa [hsupA]
      obtain ⟨u, hu, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp ha'
      have hb' : b ∈ U ⊔ B₁ := by rwa [hsupB]
      obtain ⟨u', hu', b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hb'
      refine ⟨(((⟨u + u', U.add_mem hu hu'⟩, ⟨a₁, ha₁⟩), ⟨b₁, hb₁⟩), ⟨d, hd⟩), ?_⟩
      rw [heMap]
      simp only []
      abel
  let e := LinearEquiv.ofBijective eMap hbij
  have he : ∀ x, e x = ((x.1.1.1 : W) + (x.1.1.2 : W)) + (x.1.2 : W) + (x.2 : W) :=
    fun x => heMap x
  have hfrD : Module.finrank K D + Module.finrank K ↥(A ⊔ B) = Module.finrank K W := by
    have e1 := (A ⊔ B).prodEquivOfIsCompl D hD
    have h := LinearEquiv.finrank_eq e1
    rw [Module.finrank_prod] at h
    omega
  refine ⟨U, A₁, B₁, D, e, rfl, he, ?_, ?_, hfrA, hfrB, hfrD⟩
  · apply le_antisymm
    · intro a ha
      have ha' : a ∈ U ⊔ A₁ := by rwa [hsupA]
      obtain ⟨u, hu, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp ha'
      refine ⟨(((⟨u, hu⟩, ⟨a₁, ha₁⟩), 0), 0), ?_, ?_⟩
      · simp [Submodule.mem_prod]
      · have h := he (((⟨u, hu⟩, ⟨a₁, ha₁⟩), 0), 0)
        simpa using h
    · rintro y ⟨x, hx, rfl⟩
      change e x ∈ A
      rw [he]
      have hb : x.1.2 = 0 := hx.1.2
      have hd : x.2 = 0 := hx.2
      rw [hb, hd]
      simp only [ZeroMemClass.coe_zero, add_zero]
      have : (x.1.1.1 : W) + (x.1.1.2 : W) ∈ U ⊔ A₁ :=
        Submodule.add_mem _ (Submodule.mem_sup_left x.1.1.1.2)
          (Submodule.mem_sup_right x.1.1.2.2)
      rwa [hsupA] at this
  · apply le_antisymm
    · intro b hb
      have hb' : b ∈ U ⊔ B₁ := by rwa [hsupB]
      obtain ⟨u, hu, b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hb'
      refine ⟨(((⟨u, hu⟩, 0), ⟨b₁, hb₁⟩), 0), ?_, ?_⟩
      · simp [Submodule.mem_prod]
      · change e (((⟨u, hu⟩, 0), ⟨b₁, hb₁⟩), 0) = u + b₁
        rw [he]; simp
    · rintro y ⟨x, hx, rfl⟩
      change e x ∈ B
      rw [he]
      have ha : x.1.1.2 = 0 := hx.1.1.2
      have hd : x.2 = 0 := hx.2
      rw [ha, hd]
      simp only [ZeroMemClass.coe_zero, add_zero]
      have : (x.1.1.1 : W) + (x.1.2 : W) ∈ U ⊔ B₁ :=
        Submodule.add_mem _ (Submodule.mem_sup_left x.1.1.1.2)
          (Submodule.mem_sup_right x.1.2.2)
      rwa [hsupB] at this



lemma s9493_aux_pair_equiv {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {A B A' B' : Submodule K W}
    (hA : Module.finrank K A = Module.finrank K A')
    (hB : Module.finrank K B = Module.finrank K B')
    (hInf : Module.finrank K ↥(A ⊓ B) = Module.finrank K ↥(A' ⊓ B'))
    (hSup : Module.finrank K ↥(A ⊔ B) = Module.finrank K ↥(A' ⊔ B')) :
    ∃ φ : W ≃ₗ[K] W, A.map φ.toLinearMap = A' ∧ B.map φ.toLinearMap = B' := by
  obtain ⟨U, A₁, B₁, D, e, hU, he, hAeq, hBeq, hfrA, hfrB, hfrD⟩ := s9493_aux_decomp A B
  obtain ⟨U', A₁', B₁', D', e', hU', he', hA'eq, hB'eq, hfrA', hfrB', hfrD'⟩ :=
    s9493_aux_decomp A' B'
  have hfrU : Module.finrank K U = Module.finrank K U' := by
    rw [hU, hU']; exact hInf
  have hfrA₁ : Module.finrank K A₁ = Module.finrank K A₁' := by omega
  have hfrB₁ : Module.finrank K B₁ = Module.finrank K B₁' := by omega
  have hfrD₁ : Module.finrank K D = Module.finrank K D' := by omega
  let eU : ↥U ≃ₗ[K] ↥U' := LinearEquiv.ofFinrankEq _ _ hfrU
  let eA₁ : ↥A₁ ≃ₗ[K] ↥A₁' := LinearEquiv.ofFinrankEq _ _ hfrA₁
  let eB₁ : ↥B₁ ≃ₗ[K] ↥B₁' := LinearEquiv.ofFinrankEq _ _ hfrB₁
  let eD : ↥D ≃ₗ[K] ↥D' := LinearEquiv.ofFinrankEq _ _ hfrD₁
  let F : (((↥U × ↥A₁) × ↥B₁) × ↥D) ≃ₗ[K] (((↥U' × ↥A₁') × ↥B₁') × ↥D') :=
    ((eU.prodCongr eA₁).prodCongr eB₁).prodCongr eD
  have hF : ∀ x, F x = (((eU x.1.1.1, eA₁ x.1.1.2), eB₁ x.1.2), eD x.2) := by
    intro x; rfl
  have hFinv : ∀ x, F.symm x =
      (((eU.symm x.1.1.1, eA₁.symm x.1.1.2), eB₁.symm x.1.2), eD.symm x.2) := by
    intro x; rfl
  refine ⟨(e.symm.trans F).trans e', ?_, ?_⟩
  · apply le_antisymm
    · rintro y ⟨a, ha, rfl⟩
      rw [hAeq] at ha
      obtain ⟨x, hx, hxeq⟩ := ha
      have hφa : ((e.symm.trans F).trans e') a = e' (F x) := by
        simp only [LinearEquiv.trans_apply]
        have : e.symm a = x := by
          apply e.injective
          rw [LinearEquiv.apply_symm_apply]
          exact hxeq.symm
        rw [this]
      change ((e.symm.trans F).trans e') a ∈ A'
      rw [hφa, hA'eq]
      refine ⟨F x, ?_, rfl⟩
      have hb : (F x).1.2 = 0 := by rw [hF, hx.1.2]; exact map_zero _
      have hd : (F x).2 = 0 := by rw [hF, hx.2]; exact map_zero _
      exact ⟨⟨⟨trivial, trivial⟩, hb⟩, hd⟩
    · intro y hy
      rw [hA'eq] at hy
      obtain ⟨x', hx', hx'eq⟩ := hy
      refine ⟨e (F.symm x'), ?_, ?_⟩
      · rw [hAeq]
        refine ⟨F.symm x', ?_, rfl⟩
        have hb : (F.symm x').1.2 = 0 := by rw [hFinv, hx'.1.2]; exact map_zero _
        have hd : (F.symm x').2 = 0 := by rw [hFinv, hx'.2]; exact map_zero _
        exact ⟨⟨⟨trivial, trivial⟩, hb⟩, hd⟩
      · change ((e.symm.trans F).trans e') (e (F.symm x')) = y
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.apply_symm_apply]
        exact hx'eq
  · apply le_antisymm
    · rintro y ⟨a, ha, rfl⟩
      rw [hBeq] at ha
      obtain ⟨x, hx, hxeq⟩ := ha
      have hφa : ((e.symm.trans F).trans e') a = e' (F x) := by
        simp only [LinearEquiv.trans_apply]
        have : e.symm a = x := by
          apply e.injective
          rw [LinearEquiv.apply_symm_apply]
          exact hxeq.symm
        rw [this]
      change ((e.symm.trans F).trans e') a ∈ B'
      rw [hφa, hB'eq]
      refine ⟨F x, ?_, rfl⟩
      have ha : (F x).1.1.2 = 0 := by rw [hF, hx.1.1.2]; exact map_zero _
      have hd : (F x).2 = 0 := by rw [hF, hx.2]; exact map_zero _
      exact ⟨⟨⟨trivial, ha⟩, trivial⟩, hd⟩
    · intro y hy
      rw [hB'eq] at hy
      obtain ⟨x', hx', hx'eq⟩ := hy
      refine ⟨e (F.symm x'), ?_, ?_⟩
      · rw [hBeq]
        refine ⟨F.symm x', ?_, rfl⟩
        have ha : (F.symm x').1.1.2 = 0 := by rw [hFinv, hx'.1.1.2]; exact map_zero _
        have hd : (F.symm x').2 = 0 := by rw [hFinv, hx'.2]; exact map_zero _
        exact ⟨⟨⟨trivial, ha⟩, trivial⟩, hd⟩
      · change ((e.symm.trans F).trans e') (e (F.symm x')) = y
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.apply_symm_apply]
        exact hx'eq

theorem prove_claim_46 : Audit.A3788.claim_46 := by
  unfold claim_46 ncPrintedGrassmannScheme
  intro K W _ _ _ _ _ ℓ i j k _hℓ
  by_cases hex : ∃ A B : Submodule K W, Module.finrank K A = ℓ ∧
      Module.finrank K B = ℓ ∧ ncDistance A B = 2 * k
  · obtain ⟨A0, B0, hA0, hB0, hd0⟩ := hex
    refine ⟨Nat.card {C : Submodule K W // Module.finrank K C = ℓ ∧
      ncDistance A0 C = 2 * i ∧ ncDistance C B0 = 2 * j}, ?_⟩
    intro A B hA hB hd
    have hsum0 := Submodule.finrank_sup_add_finrank_inf_eq A0 B0
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hA0, hB0] at hsum0
    rw [hA, hB] at hsum
    have hd0' : Module.finrank K ↥(A0 ⊔ B0) - Module.finrank K ↥(A0 ⊓ B0) = 2 * k := hd0
    have hd' : Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥(A ⊓ B) = 2 * k := hd
    have hle0 : Module.finrank K ↥(A0 ⊓ B0) ≤ ℓ := by
      have h := Submodule.finrank_mono (R := K) (s := A0 ⊓ B0) (t := A0) inf_le_left
      rwa [hA0] at h
    have hle : Module.finrank K ↥(A ⊓ B) ≤ ℓ := by
      have h := Submodule.finrank_mono (R := K) (s := A ⊓ B) (t := A) inf_le_left
      rwa [hA] at h
    have hInf : Module.finrank K ↥(A0 ⊓ B0) = Module.finrank K ↥(A ⊓ B) := by omega
    have hSup : Module.finrank K ↥(A0 ⊔ B0) = Module.finrank K ↥(A ⊔ B) := by omega
    obtain ⟨φ, hφA, hφB⟩ := s9493_aux_pair_equiv (A := A0) (B := B0) (A' := A) (B' := B)
      (by rw [hA0, hA]) (by rw [hB0, hB]) hInf hSup
    have hmap_symm : ∀ C : Submodule K W,
        (C.map φ.toLinearMap).map φ.symm.toLinearMap = C := by
      intro C
      apply le_antisymm
      · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        change φ.symm (φ x) ∈ C
        rw [LinearEquiv.symm_apply_apply]; exact hx
      · intro y hy
        exact ⟨φ y, ⟨y, hy, rfl⟩, by
          change φ.symm (φ y) = y
          rw [LinearEquiv.symm_apply_apply]⟩
    have hmap_symm' : ∀ C : Submodule K W,
        (C.map φ.symm.toLinearMap).map φ.toLinearMap = C := by
      intro C
      apply le_antisymm
      · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        change φ (φ.symm x) ∈ C
        rw [LinearEquiv.apply_symm_apply]; exact hx
      · intro y hy
        exact ⟨φ.symm y, ⟨y, hy, rfl⟩, by
          change φ (φ.symm y) = y
          rw [LinearEquiv.apply_symm_apply]⟩
    have equiv : {C : Submodule K W // Module.finrank K C = ℓ ∧
          ncDistance A0 C = 2 * i ∧ ncDistance C B0 = 2 * j} ≃
        {C : Submodule K W // Module.finrank K C = ℓ ∧
          ncDistance A C = 2 * i ∧ ncDistance C B = 2 * j} :=
      { toFun := fun C => ⟨C.1.map φ.toLinearMap, by
        refine ⟨by rw [s9493_aux_finrank_map]; exact C.2.1, ?_, ?_⟩
        · rw [← hφA, s9493_aux_dist_map]; exact C.2.2.1
        · rw [← hφB, s9493_aux_dist_map]; exact C.2.2.2⟩,
        invFun := fun C => ⟨C.1.map φ.symm.toLinearMap, by
        refine ⟨by rw [s9493_aux_finrank_map]; exact C.2.1, ?_, ?_⟩
        · have h := C.2.2.1
          have h2 : ncDistance (A0.map φ.toLinearMap)
              ((C.1.map φ.symm.toLinearMap).map φ.toLinearMap) = 2 * i := by
            rw [hφA, hmap_symm']; exact h
          rwa [s9493_aux_dist_map] at h2
        · have h := C.2.2.2
          have h2 : ncDistance ((C.1.map φ.symm.toLinearMap).map φ.toLinearMap)
              (B0.map φ.toLinearMap) = 2 * j := by
            rw [hφB, hmap_symm']; exact h
          rwa [s9493_aux_dist_map] at h2⟩,
        left_inv := fun C => Subtype.ext (hmap_symm C.1),
        right_inv := fun C => Subtype.ext (hmap_symm' C.1) }
    exact (Nat.card_congr equiv).symm
  · refine ⟨0, ?_⟩
    intro A B hA hB hd
    exact (hex ⟨A, B, hA, hB, hd⟩).elim

-- 隐含条件：两侧除法都要求除式 b 非零，线性化多项式在零处的取值为零。
-- 退化情形：若 a 的次数小于 b 的次数，包括 a 为零时，两侧均可取商为零、余式为 a。
variable {R F : Type} [Field R] [Fintype R] [Field F]

theorem s9219_w486_card_ge : 2 ≤ Fintype.card R := Fintype.one_lt_card

theorem s9219_w486_pow_inj : Function.Injective (fun i : ℕ => Fintype.card R ^ i) := by
  intro i j h
  have hq : 1 < Fintype.card R := Fintype.one_lt_card
  exact pow_right_injective₀ (by omega) (by omega) h

theorem s9219_w486_coeff_support {p : Polynomial F} (hp : ntLinearized R F p) {n : ℕ}
    (hn : p.coeff n ≠ 0) : ∃ i, n = Fintype.card R ^ i := by
  by_contra h
  push_neg at h
  apply hn
  rcases hp with ⟨k, c, rfl⟩
  simp only [ntPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg (fun he => h (j : ℕ) he.symm)]

theorem s9219_w486_of_coeff_support {p : Polynomial F}
    (h : ∀ n, p.coeff n ≠ 0 → ∃ i, n = Fintype.card R ^ i) : ntLinearized R F p := by
  refine ⟨p.natDegree + 1, fun i => p.coeff (Fintype.card R ^ (i : ℕ)), ?_⟩
  ext n
  have hcoeff : (ntPolynomial R F (fun i : Fin (p.natDegree + 1) =>
      p.coeff (Fintype.card R ^ (i : ℕ)))).coeff n
      = ∑ j : Fin (p.natDegree + 1),
        (Polynomial.monomial (Fintype.card R ^ (j : ℕ))
          (p.coeff (Fintype.card R ^ (j : ℕ)))).coeff n := by
    simp only [ntPolynomial, Polynomial.finsetSum_coeff]
  rw [hcoeff]
  by_cases hn : ∃ i, n = Fintype.card R ^ i
  · rcases hn with ⟨i, rfl⟩
    by_cases hi : i < p.natDegree + 1
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [Polynomial.coeff_monomial]
      · intro j _ hj
        have hji : (j : ℕ) ≠ i := fun he => hj (Fin.ext he)
        have hne : Fintype.card R ^ (j : ℕ) ≠ Fintype.card R ^ i :=
          fun he => hji (s9219_w486_pow_inj (R := R) he)
        simp [Polynomial.coeff_monomial, hne]
      · simp [hi]
    · have hlt : p.natDegree < Fintype.card R ^ i := by
        have h1 : p.natDegree < 2 ^ (p.natDegree + 1) := by
          have := Nat.lt_two_pow_self (n := p.natDegree + 1)
          omega
        have h2 : 2 ^ (p.natDegree + 1) ≤ Fintype.card R ^ (p.natDegree + 1) :=
          Nat.pow_le_pow_left s9219_w486_card_ge _
        have h3 : Fintype.card R ^ (p.natDegree + 1) ≤ Fintype.card R ^ i :=
          Nat.pow_le_pow_right Fintype.card_pos (by omega)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hji : (j : ℕ) ≠ i := by
        have := j.2; omega
      have hne : Fintype.card R ^ (j : ℕ) ≠ Fintype.card R ^ i :=
        fun he => hji (s9219_w486_pow_inj (R := R) he)
      simp [Polynomial.coeff_monomial, hne]
  · push_neg at hn
    have hp0 : p.coeff n = 0 := by
      by_contra hc
      rcases h n hc with ⟨i, hi⟩
      exact hn i hi
    rw [hp0]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hne : Fintype.card R ^ (j : ℕ) ≠ n := fun he => hn (j : ℕ) he.symm
    simp [Polynomial.coeff_monomial, hne]

theorem s9219_w486_zero : ntLinearized R F (0 : Polynomial F) :=
  ⟨0, fun _ => 0, by simp [ntPolynomial]⟩

theorem s9219_w486_add {p q : Polynomial F} (hp : ntLinearized R F p)
    (hq : ntLinearized R F q) : ntLinearized R F (p + q) := by
  apply s9219_w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_add] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9219_w486_coeff_support hq (by simpa [h1] using hn)
  · exact s9219_w486_coeff_support hp h1

theorem s9219_w486_sub {p q : Polynomial F} (hp : ntLinearized R F p)
    (hq : ntLinearized R F q) : ntLinearized R F (p - q) := by
  apply s9219_w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_sub] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9219_w486_coeff_support hq (by simpa [h1] using hn)
  · exact s9219_w486_coeff_support hp h1

theorem s9219_w486_monomial (n : ℕ) (c : F) :
    ntLinearized R F (Polynomial.monomial (Fintype.card R ^ n) c) := by
  apply s9219_w486_of_coeff_support
  intro m hm
  rw [Polynomial.coeff_monomial] at hm
  by_cases he : Fintype.card R ^ n = m
  · exact ⟨n, he.symm⟩
  · simp [he] at hm

theorem s9219_w486_C_mul {c : F} {p : Polynomial F} (hp : ntLinearized R F p) :
    ntLinearized R F (Polynomial.C c * p) := by
  apply s9219_w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_C_mul] at hn
  exact s9219_w486_coeff_support hp (fun h0 => hn (by rw [h0, mul_zero]))

theorem s9219_w486_natDegree_pow {p : Polynomial F} (hp : ntLinearized R F p) (h0 : p ≠ 0) :
    ∃ t, p.natDegree = Fintype.card R ^ t :=
  s9219_w486_coeff_support hp (by
    have := Polynomial.leadingCoeff_ne_zero.mpr h0
    rwa [Polynomial.leadingCoeff] at this)

theorem s9219_w486_coeff_zero {p : Polynomial F} (hp : ntLinearized R F p) : p.coeff 0 = 0 := by
  by_contra hc
  rcases s9219_w486_coeff_support hp hc with ⟨i, hi⟩
  have hq : 0 < Fintype.card R := Fintype.card_pos
  have : 0 < Fintype.card R ^ i := pow_pos hq i
  omega

theorem s9219_w486_of_sum_monomial {k : ℕ} {e : Fin k → ℕ} {d : Fin k → F}
    (he : ∀ j, ∃ i, e j = Fintype.card R ^ i) :
    ntLinearized R F (∑ j, Polynomial.monomial (e j) (d j)) := by
  apply s9219_w486_of_coeff_support
  intro m hm
  by_contra hcon
  push_neg at hcon
  apply hm
  have hcoeff : (∑ j, Polynomial.monomial (e j) (d j)).coeff m
      = ∑ j, (Polynomial.monomial (e j) (d j)).coeff m := by
    simp only [Polynomial.finsetSum_coeff]
  rw [hcoeff]
  apply Finset.sum_eq_zero
  intro j _
  rcases he j with ⟨i, hi⟩
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg]
  intro heq
  exact hcon i (by rw [← hi, heq])

theorem s9219_w486_char_pow [Algebra R F] : ∃ p s : ℕ, Nat.Prime p ∧ CharP F p ∧ Fintype.card R = p ^ s := by
  obtain ⟨s, hp, hcard⟩ := FiniteField.card R (ringChar R)
  refine ⟨ringChar R, (s : ℕ), hp, ?_, hcard⟩
  refine ⟨fun x => ?_⟩
  have hinj : Function.Injective (algebraMap R F) := (algebraMap R F).injective
  have hcast : (x : F) = algebraMap R F (x : R) :=
    (map_natCast (algebraMap R F) x).symm
  rw [hcast, ← map_zero (algebraMap R F)]
  constructor
  · intro h
    exact (CharP.cast_eq_zero_iff R (ringChar R) x).mp (hinj h)
  · intro h
    rw [(CharP.cast_eq_zero_iff R (ringChar R) x).mpr h, map_zero]

theorem s9219_w486_pow_linearized [Algebra R F] {b : Polynomial F} (hb : ntLinearized R F b) (n : ℕ) :
    ntLinearized R F (b ^ (Fintype.card R ^ n)) := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9219_w486_char_pow (R := R) (F := F)
  haveI : CharP F p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  have hexp : Fintype.card R ^ n = p ^ (s * n) := by rw [hcard, pow_mul]
  have hsum : (ntPolynomial R F d) ^ (Fintype.card R ^ n)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ ((j : ℕ) + n))
          ((d j) ^ (Fintype.card R ^ n)) := by
    rw [hexp]
    simp only [ntPolynomial]
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_pow, ← hexp, ← pow_add]
  rw [hsum]
  exact s9219_w486_of_sum_monomial (fun j => ⟨(j : ℕ) + n, rfl⟩)

theorem s9219_w486_monomial_comp_linearized [Algebra R F] {b : Polynomial F} (hb : ntLinearized R F b)
    (n : ℕ) (c : F) :
    ntLinearized R F ((Polynomial.monomial (Fintype.card R ^ n) c).comp b) := by
  rw [Polynomial.monomial_comp]
  exact s9219_w486_C_mul (s9219_w486_pow_linearized hb n)

theorem s9219_w486_comp_monomial_linearized {b : Polynomial F} (hb : ntLinearized R F b)
    (n : ℕ) (c : F) :
    ntLinearized R F (b.comp (Polynomial.monomial (Fintype.card R ^ n) c)) := by
  rcases hb with ⟨k, d, rfl⟩
  have hsum : (ntPolynomial R F d).comp (Polynomial.monomial (Fintype.card R ^ n) c)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ (n + (j : ℕ)))
          (d j * c ^ (Fintype.card R ^ (j : ℕ))) := by
    simp only [ntPolynomial, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_comp, Polynomial.monomial_pow, Polynomial.C_mul_monomial,
      ← pow_add]
  rw [hsum]
  exact s9219_w486_of_sum_monomial (fun j => ⟨n + (j : ℕ), rfl⟩)

theorem s9219_w486_comp_add_of_linearized [Algebra R F] {b : Polynomial F}
    (hb : ntLinearized R F b) (x y : Polynomial F) :
    b.comp (x + y) = b.comp x + b.comp y := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9219_w486_char_pow (R := R) (F := F)
  haveI : CharP F p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [ntPolynomial, Polynomial.sum_comp, Polynomial.monomial_comp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Fintype.card R ^ (j : ℕ) = p ^ (s * (j : ℕ)) := by rw [hcard, pow_mul]
  rw [hexp, add_pow_char_pow, mul_add]

theorem s9219_w486_comp_sub_of_linearized [Algebra R F] {b : Polynomial F}
    (hb : ntLinearized R F b) (x y : Polynomial F) :
    b.comp (x - y) = b.comp x - b.comp y := by
  have h := s9219_w486_comp_add_of_linearized hb (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem s9219_w486_exists_aux [Fintype F] [Algebra R F] (side : Bool) {b : Polynomial F}
    (hb : ntLinearized R F b)
    (hb0 : b ≠ 0) :
    ∀ d : ℕ, ∀ a : Polynomial F, a.natDegree ≤ d → ntLinearized R F a →
      ∃ q r : Polynomial F, ntLinearized R F q ∧ ntLinearized R F r ∧
        a = (if side then b.comp q else q.comp b) + r ∧ r.degree < b.degree := by
  intro d
  induction' d using Nat.strong_induction_on with d ih
  intro a had ha
  classical
  by_cases hdeg : a.degree < b.degree
  · refine ⟨0, a, s9219_w486_zero, ha, ?_, hdeg⟩
    have heval0 : b.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact s9219_w486_coeff_zero hb
    cases side <;> simp [Polynomial.comp_zero, heval0]
  · have hbdeg : b.degree ≤ a.degree := le_of_not_gt hdeg
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hbdeg
      have : b.degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr hb0
      exact this (le_antisymm hbdeg bot_le)
    obtain ⟨N, haN⟩ := s9219_w486_natDegree_pow ha ha0
    obtain ⟨m, hbM⟩ := s9219_w486_natDegree_pow hb hb0
    have hnm : m ≤ N := by
      have hle : b.natDegree ≤ a.natDegree := by
        rw [Polynomial.degree_eq_natDegree hb0, Polynomial.degree_eq_natDegree ha0] at hbdeg
        exact_mod_cast hbdeg
      rw [haN, hbM] at hle
      exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle
    set n := N - m with hn
    have hN : N = n + m := by omega
    -- choose leading coefficient c
    obtain ⟨c, hc0, hclead⟩ : ∃ c : F, c ≠ 0 ∧
        (if side then b.leadingCoeff * c ^ (Fintype.card R ^ m)
          else c * b.leadingCoeff ^ (Fintype.card R ^ n)) = a.leadingCoeff := by
      cases side
      · refine ⟨a.leadingCoeff / b.leadingCoeff ^ (Fintype.card R ^ n), ?_, ?_⟩
        · exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0)
            (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hb0))
        · simp only [Bool.false_eq_true, if_false]
          exact div_mul_cancel₀ _ (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hb0))
      · have hsurj : Function.Surjective
            (fun x : F => x ^ (Fintype.card R ^ m)) := by
          have hinj : Function.Injective
              (⇑((FiniteField.frobeniusAlgHom R F) ^ m)) :=
            ((FiniteField.frobeniusAlgHom R F) ^ m).toRingHom.injective
          have h := Finite.injective_iff_surjective.mp hinj
          intro y
          obtain ⟨x, hx⟩ := h y
          refine ⟨x, ?_⟩
          have happly : ((FiniteField.frobeniusAlgHom R F) ^ m) x
              = x ^ (Fintype.card R ^ m) := by
            simp_rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
          rw [happly] at hx
          exact hx
        obtain ⟨c, hc⟩ := hsurj (a.leadingCoeff / b.leadingCoeff)
        dsimp only at hc
        refine ⟨c, ?_, ?_⟩
        · intro hc0
          rw [hc0] at hc
          simp only [zero_pow (show Fintype.card R ^ m ≠ 0 from
            (pow_pos Fintype.card_pos m).ne')] at hc
          exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0)
            (Polynomial.leadingCoeff_ne_zero.mpr hb0) hc.symm
        · simp only [if_true]
          rw [hc]
          exact mul_div_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hb0)
    set T : Polynomial F := Polynomial.monomial (Fintype.card R ^ n) c with hT
    obtain ⟨term, hterm⟩ : ∃ term : Polynomial F,
        term = if side then b.comp T else T.comp b := ⟨_, rfl⟩
    have hTdeg : T.natDegree = Fintype.card R ^ n := by
      rw [hT, Polynomial.natDegree_monomial, if_neg hc0]
    have hTlead : T.leadingCoeff = c := by
      rw [hT, Polynomial.leadingCoeff_monomial]
    have hterm_lin : ntLinearized R F term := by
      rw [hterm]
      cases side
      · simp only [Bool.false_eq_true, if_false]
        exact s9219_w486_monomial_comp_linearized hb n c
      · simp only [if_true]
        exact s9219_w486_comp_monomial_linearized hb n c
    have hterm_deg : term.natDegree = a.natDegree := by
      rw [hterm, haN, hN, pow_add]
      cases side
      · simp only [Bool.false_eq_true, if_false]
        rw [Polynomial.natDegree_comp, hTdeg, hbM]
      · simp only [if_true]
        rw [Polynomial.natDegree_comp, hTdeg, hbM]
        exact mul_comm _ _
    have hterm_lead : term.leadingCoeff = a.leadingCoeff := by
      rw [hterm]
      cases side
      · simp only [Bool.false_eq_true, if_false] at hclead ⊢
        rw [Polynomial.leadingCoeff_comp (by rw [hbM]; exact (pow_pos Fintype.card_pos m).ne'),
          hTdeg, hTlead]
        exact hclead
      · simp only [if_true] at hclead ⊢
        rw [Polynomial.leadingCoeff_comp (by rw [hTdeg]; exact (pow_pos Fintype.card_pos n).ne'),
          hbM, hTlead]
        exact hclead
    have hterm0 : term ≠ 0 := by
      intro h0
      rw [h0] at hterm_lead
      simp at hterm_lead
      exact Polynomial.leadingCoeff_ne_zero.mpr ha0 hterm_lead.symm
    obtain ⟨a', ha'⟩ : ∃ a' : Polynomial F, a' = a - term := ⟨_, rfl⟩
    have ha'_lin : ntLinearized R F a' := ha' ▸ s9219_w486_sub ha hterm_lin
    have hdeg' : a'.degree < a.degree := by
      rw [ha']
      apply Polynomial.degree_sub_lt _ ha0 hterm_lead.symm
      rw [Polynomial.degree_eq_natDegree ha0, Polynomial.degree_eq_natDegree hterm0,
        hterm_deg]
    have hnat' : a'.natDegree < a.natDegree := by
      by_cases h0 : a' = 0
      · rw [h0, Polynomial.natDegree_zero, haN]
        exact pow_pos Fintype.card_pos N
      · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree ha0] at hdeg'
        exact_mod_cast hdeg'
    obtain ⟨q', r', hq', hr', heq', hrd⟩ :=
      ih a'.natDegree (lt_of_lt_of_le hnat' had) a' le_rfl ha'_lin
    refine ⟨T + q', r', s9219_w486_add (s9219_w486_monomial n c) hq', hr', ?_, hrd⟩
    have haeq : a = term + a' := by rw [ha']; simp
    rw [haeq, heq']
    cases side
    · simp only [Bool.false_eq_true, if_false] at hterm ⊢
      rw [Polynomial.add_comp, ← hterm]
      abel
    · simp only [if_true] at hterm ⊢
      rw [s9219_w486_comp_add_of_linearized hb T q', ← hterm]
      abel

theorem s9219_w486_unique [Algebra R F] (side : Bool) {a b q1 r1 q2 r2 : Polynomial F}
    (hb : ntLinearized R F b) (hb0 : b ≠ 0)
    (hq1 : ntLinearized R F q1) (hq2 : ntLinearized R F q2)
    (h1 : a = (if side then b.comp q1 else q1.comp b) + r1)
    (h2 : a = (if side then b.comp q2 else q2.comp b) + r2)
    (hd1 : r1.degree < b.degree) (hd2 : r2.degree < b.degree) :
    q1 = q2 ∧ r1 = r2 := by
  have hqeq : q1 = q2 := by
    by_contra hne
    have hd_lin : ntLinearized R F (q1 - q2) := s9219_w486_sub hq1 hq2
    have hd0 : q1 - q2 ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨t, ht⟩ := s9219_w486_natDegree_pow hd_lin hd0
    obtain ⟨m, hm⟩ := s9219_w486_natDegree_pow hb hb0
    obtain ⟨compd, hcompd⟩ : ∃ compd : Polynomial F,
        compd = if side then b.comp (q1 - q2) else (q1 - q2).comp b := ⟨_, rfl⟩
    have hcomp_eq : compd = r2 - r1 := by
      cases side
      · simp only [Bool.false_eq_true, if_false] at h1 h2 hcompd
        rw [hcompd, Polynomial.sub_comp]
        have e1 : q1.comp b = a - r1 := eq_sub_of_add_eq h1.symm
        have e2 : q2.comp b = a - r2 := eq_sub_of_add_eq h2.symm
        rw [e1, e2]; abel
      · simp only [if_true] at h1 h2 hcompd
        rw [hcompd, s9219_w486_comp_sub_of_linearized hb q1 q2]
        have e1 : b.comp q1 = a - r1 := eq_sub_of_add_eq h1.symm
        have e2 : b.comp q2 = a - r2 := eq_sub_of_add_eq h2.symm
        rw [e1, e2]; abel
    have hnat_ge : b.natDegree ≤ compd.natDegree := by
      rw [hcompd, hm]
      cases side
      · simp only [Bool.false_eq_true, if_false]
        rw [Polynomial.natDegree_comp, ht, hm]
        calc Fintype.card R ^ m = 1 * Fintype.card R ^ m := (one_mul _).symm
          _ ≤ Fintype.card R ^ t * Fintype.card R ^ m :=
            Nat.mul_le_mul (Nat.one_le_pow t _ (by
              have := s9219_w486_card_ge (R := R); omega)) le_rfl
      · simp only [if_true]
        rw [Polynomial.natDegree_comp, ht, hm]
        calc Fintype.card R ^ m = Fintype.card R ^ m * 1 := (mul_one _).symm
          _ ≤ Fintype.card R ^ m * Fintype.card R ^ t :=
            Nat.mul_le_mul le_rfl (Nat.one_le_pow t _ (by
              have := s9219_w486_card_ge (R := R); omega))
    have hcomp0 : compd ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero, hm] at hnat_ge
      have : 0 < Fintype.card R ^ m := pow_pos (by
        have := s9219_w486_card_ge (R := R); omega) m
      omega
    have hdeg_lt : compd.degree < b.degree := by
      rw [hcomp_eq]
      exact (Polynomial.degree_sub_le r2 r1).trans_lt (max_lt hd2 hd1)
    rw [Polynomial.degree_eq_natDegree hcomp0, Polynomial.degree_eq_natDegree hb0] at hdeg_lt
    have : compd.natDegree < b.natDegree := by exact_mod_cast hdeg_lt
    omega
  refine ⟨hqeq, ?_⟩
  rw [hqeq] at h1
  exact add_left_cancel (h1.symm.trans h2)

theorem s9219_w486_claim26 : claim_26 := by
  intro R F _ _ _ _ _ a b ha hb hb0
  constructor
  · obtain ⟨q, r, hq, hr, heq, hd⟩ :=
      s9219_w486_exists_aux (R := R) (F := F) false hb hb0 a.natDegree a le_rfl ha
    refine ⟨⟨q, r⟩, ⟨hq, hr, by simpa using heq, hd⟩, ?_⟩
    rintro ⟨q2, r2⟩ ⟨hq2, hr2, heq2, hd2⟩
    obtain ⟨e1, e2⟩ := s9219_w486_unique (R := R) (F := F) false hb hb0 hq hq2
      (by simpa using heq) (by simpa using heq2) hd hd2
    exact Prod.ext e1.symm e2.symm
  · obtain ⟨q, r, hq, hr, heq, hd⟩ :=
      s9219_w486_exists_aux (R := R) (F := F) true hb hb0 a.natDegree a le_rfl ha
    refine ⟨⟨q, r⟩, ⟨hq, hr, by simpa using heq, hd⟩, ?_⟩
    rintro ⟨q2, r2⟩ ⟨hq2, hr2, heq2, hd2⟩
    obtain ⟨e1, e2⟩ := s9219_w486_unique (R := R) (F := F) true hb hb0 hq hq2
      (by simpa using heq) (by simpa using heq2) hd hd2
    exact Prod.ext e1.symm e2.symm

theorem prove_claim_26 : Audit.A3788.claim_26 := s9219_w486_claim26

-- 隐含条件：基域有限，子空间有限维，因此子空间的元素可作有限乘积，无需扩域有限。
-- 退化情形：零维子空间仅含零向量，乘积等于 X，仍首一且线性化。
variable {K : Type} [Field K]

theorem s9228_w490_card_ge : 2 ≤ Fintype.card R := Fintype.one_lt_card

theorem s9228_w490_pow_inj : Function.Injective (fun i : ℕ => Fintype.card R ^ i) := by
  intro i j h
  have hq : 1 < Fintype.card R := Fintype.one_lt_card
  exact pow_right_injective₀ (by omega) (by omega) h

theorem s9228_w490_coeff_support {p : Polynomial K} (hp : ntLinearized R K p) {n : ℕ}
    (hn : p.coeff n ≠ 0) : ∃ i, n = Fintype.card R ^ i := by
  by_contra h
  push_neg at h
  apply hn
  rcases hp with ⟨k, c, rfl⟩
  simp only [ntPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg (fun he => h (j : ℕ) he.symm)]

theorem s9228_w490_of_coeff_support {p : Polynomial K}
    (h : ∀ n, p.coeff n ≠ 0 → ∃ i, n = Fintype.card R ^ i) : ntLinearized R K p := by
  refine ⟨p.natDegree + 1, fun i => p.coeff (Fintype.card R ^ (i : ℕ)), ?_⟩
  ext n
  have hcoeff : (ntPolynomial R K (fun i : Fin (p.natDegree + 1) =>
      p.coeff (Fintype.card R ^ (i : ℕ)))).coeff n
      = ∑ j : Fin (p.natDegree + 1),
        (Polynomial.monomial (Fintype.card R ^ (j : ℕ))
          (p.coeff (Fintype.card R ^ (j : ℕ)))).coeff n := by
    simp only [ntPolynomial, Polynomial.finsetSum_coeff]
  rw [hcoeff]
  by_cases hn : ∃ i, n = Fintype.card R ^ i
  · rcases hn with ⟨i, rfl⟩
    by_cases hi : i < p.natDegree + 1
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [Polynomial.coeff_monomial]
      · intro j _ hj
        have hji : (j : ℕ) ≠ i := fun he => hj (Fin.ext he)
        have hne : Fintype.card R ^ (j : ℕ) ≠ Fintype.card R ^ i :=
          fun he => hji (s9228_w490_pow_inj (R := R) he)
        simp [Polynomial.coeff_monomial, hne]
      · simp [hi]
    · have hlt : p.natDegree < Fintype.card R ^ i := by
        have h1 : p.natDegree < 2 ^ (p.natDegree + 1) := by
          have := Nat.lt_two_pow_self (n := p.natDegree + 1)
          omega
        have h2 : 2 ^ (p.natDegree + 1) ≤ Fintype.card R ^ (p.natDegree + 1) :=
          Nat.pow_le_pow_left s9228_w490_card_ge _
        have h3 : Fintype.card R ^ (p.natDegree + 1) ≤ Fintype.card R ^ i :=
          Nat.pow_le_pow_right Fintype.card_pos (by omega)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hji : (j : ℕ) ≠ i := by
        have := j.2; omega
      have hne : Fintype.card R ^ (j : ℕ) ≠ Fintype.card R ^ i :=
        fun he => hji (s9228_w490_pow_inj (R := R) he)
      simp [Polynomial.coeff_monomial, hne]
  · push_neg at hn
    have hp0 : p.coeff n = 0 := by
      by_contra hc
      rcases h n hc with ⟨i, hi⟩
      exact hn i hi
    rw [hp0]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hne : Fintype.card R ^ (j : ℕ) ≠ n := fun he => hn (j : ℕ) he.symm
    simp [Polynomial.coeff_monomial, hne]

theorem s9228_w490_zero : ntLinearized R K (0 : Polynomial K) :=
  ⟨0, fun _ => 0, by simp [ntPolynomial]⟩

theorem s9228_w490_add {p q : Polynomial K} (hp : ntLinearized R K p)
    (hq : ntLinearized R K q) : ntLinearized R K (p + q) := by
  apply s9228_w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_add] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9228_w490_coeff_support hq (by simpa [h1] using hn)
  · exact s9228_w490_coeff_support hp h1

theorem s9228_w490_sub {p q : Polynomial K} (hp : ntLinearized R K p)
    (hq : ntLinearized R K q) : ntLinearized R K (p - q) := by
  apply s9228_w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_sub] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9228_w490_coeff_support hq (by simpa [h1] using hn)
  · exact s9228_w490_coeff_support hp h1

theorem s9228_w490_monomial (n : ℕ) (c : K) :
    ntLinearized R K (Polynomial.monomial (Fintype.card R ^ n) c) := by
  apply s9228_w490_of_coeff_support
  intro m hm
  rw [Polynomial.coeff_monomial] at hm
  by_cases he : Fintype.card R ^ n = m
  · exact ⟨n, he.symm⟩
  · simp [he] at hm

theorem s9228_w490_C_mul {c : K} {p : Polynomial K} (hp : ntLinearized R K p) :
    ntLinearized R K (Polynomial.C c * p) := by
  apply s9228_w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_C_mul] at hn
  exact s9228_w490_coeff_support hp (fun h0 => hn (by rw [h0, mul_zero]))

theorem s9228_w490_natDegree_pow {p : Polynomial K} (hp : ntLinearized R K p) (h0 : p ≠ 0) :
    ∃ t, p.natDegree = Fintype.card R ^ t :=
  s9228_w490_coeff_support hp (by
    have := Polynomial.leadingCoeff_ne_zero.mpr h0
    rwa [Polynomial.leadingCoeff] at this)

theorem s9228_w490_coeff_zero {p : Polynomial K} (hp : ntLinearized R K p) : p.coeff 0 = 0 := by
  by_contra hc
  rcases s9228_w490_coeff_support hp hc with ⟨i, hi⟩
  have hq : 0 < Fintype.card R := Fintype.card_pos
  have : 0 < Fintype.card R ^ i := pow_pos hq i
  omega

theorem s9228_w490_of_sum_monomial {k : ℕ} {e : Fin k → ℕ} {d : Fin k → K}
    (he : ∀ j, ∃ i, e j = Fintype.card R ^ i) :
    ntLinearized R K (∑ j, Polynomial.monomial (e j) (d j)) := by
  apply s9228_w490_of_coeff_support
  intro m hm
  by_contra hcon
  push_neg at hcon
  apply hm
  have hcoeff : (∑ j, Polynomial.monomial (e j) (d j)).coeff m
      = ∑ j, (Polynomial.monomial (e j) (d j)).coeff m := by
    simp only [Polynomial.finsetSum_coeff]
  rw [hcoeff]
  apply Finset.sum_eq_zero
  intro j _
  rcases he j with ⟨i, hi⟩
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg]
  intro heq
  exact hcon i (by rw [← hi, heq])

theorem s9228_w490_char_pow [Algebra R K] : ∃ p s : ℕ, Nat.Prime p ∧ CharP K p ∧ Fintype.card R = p ^ s := by
  obtain ⟨s, hp, hcard⟩ := FiniteField.card R (ringChar R)
  refine ⟨ringChar R, (s : ℕ), hp, ?_, hcard⟩
  refine ⟨fun x => ?_⟩
  have hinj : Function.Injective (algebraMap R K) := (algebraMap R K).injective
  have hcast : (x : K) = algebraMap R K (x : R) :=
    (map_natCast (algebraMap R K) x).symm
  rw [hcast, ← map_zero (algebraMap R K)]
  constructor
  · intro h
    exact (CharP.cast_eq_zero_iff R (ringChar R) x).mp (hinj h)
  · intro h
    rw [(CharP.cast_eq_zero_iff R (ringChar R) x).mpr h, map_zero]

theorem s9228_w490_pow_linearized [Algebra R K] {b : Polynomial K} (hb : ntLinearized R K b) (n : ℕ) :
    ntLinearized R K (b ^ (Fintype.card R ^ n)) := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9228_w490_char_pow (R := R) (K := K)
  haveI : CharP K p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  have hexp : Fintype.card R ^ n = p ^ (s * n) := by rw [hcard, pow_mul]
  have hsum : (ntPolynomial R K d) ^ (Fintype.card R ^ n)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ ((j : ℕ) + n))
          ((d j) ^ (Fintype.card R ^ n)) := by
    rw [hexp]
    simp only [ntPolynomial]
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_pow, ← hexp, ← pow_add]
  rw [hsum]
  exact s9228_w490_of_sum_monomial (fun j => ⟨(j : ℕ) + n, rfl⟩)

theorem s9228_w490_monomial_comp_linearized [Algebra R K] {b : Polynomial K} (hb : ntLinearized R K b)
    (n : ℕ) (c : K) :
    ntLinearized R K ((Polynomial.monomial (Fintype.card R ^ n) c).comp b) := by
  rw [Polynomial.monomial_comp]
  exact s9228_w490_C_mul (s9228_w490_pow_linearized hb n)

theorem s9228_w490_comp_monomial_linearized {b : Polynomial K} (hb : ntLinearized R K b)
    (n : ℕ) (c : K) :
    ntLinearized R K (b.comp (Polynomial.monomial (Fintype.card R ^ n) c)) := by
  rcases hb with ⟨k, d, rfl⟩
  have hsum : (ntPolynomial R K d).comp (Polynomial.monomial (Fintype.card R ^ n) c)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ (n + (j : ℕ)))
          (d j * c ^ (Fintype.card R ^ (j : ℕ))) := by
    simp only [ntPolynomial, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_comp, Polynomial.monomial_pow, Polynomial.C_mul_monomial,
      ← pow_add]
  rw [hsum]
  exact s9228_w490_of_sum_monomial (fun j => ⟨n + (j : ℕ), rfl⟩)

theorem s9228_w490_comp_add_of_linearized [Algebra R K] {b : Polynomial K}
    (hb : ntLinearized R K b) (x y : Polynomial K) :
    b.comp (x + y) = b.comp x + b.comp y := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9228_w490_char_pow (R := R) (K := K)
  haveI : CharP K p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [ntPolynomial, Polynomial.sum_comp, Polynomial.monomial_comp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Fintype.card R ^ (j : ℕ) = p ^ (s * (j : ℕ)) := by rw [hcard, pow_mul]
  rw [hexp, add_pow_char_pow, mul_add]

theorem s9228_w490_comp_sub_of_linearized [Algebra R K] {b : Polynomial K}
    (hb : ntLinearized R K b) (x y : Polynomial K) :
    b.comp (x - y) = b.comp x - b.comp y := by
  have h := s9228_w490_comp_add_of_linearized hb (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem s9228_w490_monic_prod_X_sub_C {ι : Type} (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).Monic ∧
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨Polynomial.Monic.mul (Polynomial.monic_X_sub_C (f a)) ih.1, ?_⟩
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (f a)).ne_zero ih.1.ne_zero,
      Polynomial.natDegree_X_sub_C, ih.2]
    omega

theorem s9228_w490_prod_comp {ι : Type} (s : Finset ι) (f : ι → Polynomial K)
    (g : Polynomial K) :
    (∏ i ∈ s, f i).comp g = ∏ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.one_comp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_comp, ih]

theorem s9228_w490_pow_card_iter (c : R) (j : ℕ) :
    c ^ (Fintype.card R ^ j) = c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, FiniteField.pow_card, ih]

theorem s9228_w490_algebraMap_pow_card_iter [Algebra R K] (c : R) (j : ℕ) :
    (algebraMap R K c) ^ (Fintype.card R ^ j) = algebraMap R K c := by
  rw [← map_pow, s9228_w490_pow_card_iter]

theorem s9228_w490_eval_algebraMap_mul [Algebra R K] {p : Polynomial K}
    (hp : ntLinearized R K p) (c : R) (x : K) :
    p.eval (algebraMap R K c * x) = algebraMap R K c * p.eval x := by
  rcases hp with ⟨k, coeff, rfl⟩
  rw [ntPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_monomial, Polynomial.eval_monomial, mul_pow,
    s9228_w490_algebraMap_pow_card_iter]
  ring

theorem s9228_w490_prod_algebraMap [Algebra R K] :
    ∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c)) =
      Polynomial.X ^ Fintype.card R - Polynomial.X := by
  classical
  have hq2 : 2 ≤ Fintype.card R := Fintype.one_lt_card
  obtain ⟨hSmonic, hSdeg⟩ := s9228_w490_monic_prod_X_sub_C (Finset.univ)
    (fun c : R => algebraMap R K c)
  rw [Finset.card_univ] at hSdeg
  by_contra hne
  set D : Polynomial K := (∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c))) - (Polynomial.X ^ Fintype.card R - Polynomial.X) with hD
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hdegD : D.degree < (Fintype.card R : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [hD, Polynomial.coeff_sub]
    have hSm : (∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c))).coeff m = if m = Fintype.card R then 1 else 0 := by
      by_cases hmq : m = Fintype.card R
      · subst hmq
        rw [if_pos rfl, ← hSdeg]
        exact hSmonic.leadingCoeff
      · rw [if_neg hmq]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hSdeg]; omega)
    rw [hSm]
    by_cases hmq : m = Fintype.card R
    · subst m
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        show Fintype.card R ≠ 1 by omega, show (1 : ℕ) ≠ Fintype.card R by omega]
    · have hm1 : m ≠ 1 := by omega
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        hmq, hm1, Ne.symm hmq, Ne.symm hm1]
  have hnatD : D.natDegree < Fintype.card R := by
    rw [Polynomial.degree_eq_natDegree hD0] at hdegD
    exact_mod_cast hdegD
  have hroots : Finset.univ.image (algebraMap R K) ⊆ D.roots.toFinset := by
    intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot, hD,
      Polynomial.eval_sub]
    have hevalS : (∏ c' : R, (Polynomial.X - Polynomial.C (algebraMap R K c'))).eval
        (algebraMap R K c) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp)
    rw [hevalS, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      show (algebraMap R K c) ^ Fintype.card R = algebraMap R K c from by
        simpa using s9228_w490_algebraMap_pow_card_iter (R := R) (K := K) c 1,
      sub_self, sub_zero]
  have hcard : Fintype.card R ≤ D.natDegree := by
    have h1 := Finset.card_le_card hroots
    rw [Finset.card_image_of_injective _ (algebraMap R K).injective,
      Finset.card_univ] at h1
    exact h1.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' D))
  omega

theorem s9228_w490_prod_shift [Algebra R K] (Y : Polynomial K) {d : K} (hd : d ≠ 0) :
    ∏ c : R, (Y - Polynomial.C (algebraMap R K c * d)) =
      Y ^ Fintype.card R - Polynomial.C (d ^ (Fintype.card R - 1)) * Y := by
  classical
  have hq1 : 1 ≤ Fintype.card R := Fintype.card_pos
  have hfactor : ∀ c : R, Y - Polynomial.C (algebraMap R K c * d) =
      Polynomial.C d * (Polynomial.C d⁻¹ * Y - Polynomial.C (algebraMap R K c)) := by
    intro c
    rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hd,
      Polynomial.C_1, one_mul, ← Polynomial.C_mul, mul_comm d (algebraMap R K c)]
  rw [Finset.prod_congr rfl (fun c _ => hfactor c), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Polynomial.C_pow]
  have hinner : ∏ c : R, (Polynomial.C d⁻¹ * Y - Polynomial.C (algebraMap R K c)) =
      (Polynomial.C d⁻¹ * Y) ^ Fintype.card R - Polynomial.C d⁻¹ * Y := by
    calc ∏ c : R, (Polynomial.C d⁻¹ * Y - Polynomial.C (algebraMap R K c))
        = ∏ c : R, ((Polynomial.X - Polynomial.C (algebraMap R K c)).comp
            (Polynomial.C d⁻¹ * Y)) := by
          apply Finset.prod_congr rfl
          intro c _
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      _ = (∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c))).comp
            (Polynomial.C d⁻¹ * Y) :=
          (s9228_w490_prod_comp (Finset.univ)
            (fun c : R => Polynomial.X - Polynomial.C (algebraMap R K c))
            (Polynomial.C d⁻¹ * Y)).symm
      _ = Polynomial.comp (Polynomial.X ^ Fintype.card R - Polynomial.X)
            (Polynomial.C d⁻¹ * Y) := by rw [s9228_w490_prod_algebraMap]
      _ = (Polynomial.C d⁻¹ * Y) ^ Fintype.card R - Polynomial.C d⁻¹ * Y := by
          rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [hinner, mul_sub]
  have e1 : Polynomial.C (d ^ Fintype.card R) * (Polynomial.C d⁻¹ * Y) ^ Fintype.card R = Y ^ Fintype.card R := by
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      ← mul_pow, mul_inv_cancel₀ hd, one_pow, Polynomial.C_1, one_mul]
  have e2 : Polynomial.C (d ^ Fintype.card R) * (Polynomial.C d⁻¹ * Y) =
      Polynomial.C (d ^ (Fintype.card R - 1)) * Y := by
    have hdq : d ^ Fintype.card R * d⁻¹ = d ^ (Fintype.card R - 1) := by
      conv_lhs => rw [show Fintype.card R = (Fintype.card R - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
    rw [← mul_assoc, ← Polynomial.C_mul, hdq]
  rw [e1, e2]

theorem s9228_w490_exists_submodule [Algebra R K] (V : Submodule R K)
    [Module.Finite R V] (k : ℕ) (h : k ≤ Module.finrank R V) :
    ∃ W : Submodule R K, W ≤ V ∧ Module.finrank R W = k := by
  classical
  let b := Module.finBasis R V
  let f : Fin k → V := fun i => b (Fin.castLE h i)
  have f_ind : LinearIndependent R f :=
    b.linearIndependent.comp (Fin.castLE h) (Fin.castLE_injective h)
  have ind : LinearIndependent R (V.subtype ∘ f) :=
    f_ind.map' V.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Submodule.span R (Set.range (V.subtype ∘ f)), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (f i).property
  · simpa using finrank_span_eq_card ind

theorem s9228_w490_subspace_poly [Algebra R K] :
    ∀ d : ℕ, ∀ (V : Submodule R K) [Module.Finite R V] [Fintype V],
      Module.finrank R V = d →
      (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))).Monic ∧
        ntLinearized R K (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))) := by
  intro d
  induction d with
  | zero =>
    intro V _ _ hV
    classical
    have hcard : Fintype.card V = 1 := by
      have h := Module.card_eq_pow_finrank (K := R) (V := V)
      simp only [hV, pow_zero, Nat.card_eq_fintype_card] at h
      exact h
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hcard
    haveI : Unique V := ⟨⟨u⟩, hu⟩
    have hP : (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))) =
        Polynomial.X := by
      rw [Fintype.prod_unique]
      have hdef : ((@default V Unique.instInhabited : V) : K) = 0 := by
        have h := (hu (@default V Unique.instInhabited)).trans (hu 0).symm
        rw [h]
        rfl
      simp only [hdef, Polynomial.C_0, sub_zero]
    rw [hP]
    refine ⟨Polynomial.monic_X, ?_⟩
    have h := s9228_w490_monomial (R := R) (K := K) 0 (1 : K)
    simpa [Polynomial.monomial_one_one_eq_X] using h
  | succ d ih =>
    intro V _ _ hV
    classical
    obtain ⟨W, hWV, hWdim⟩ := s9228_w490_exists_submodule V d (by rw [hV]; omega)
    haveI : Module.Finite R W := Module.Finite.of_injective
      (Submodule.inclusion hWV)
      (Submodule.inclusion_injective hWV)
    haveI : Finite W := Nat.finite_of_card_ne_zero (by
      rw [Module.natCard_eq_pow_finrank (K := R), Nat.card_eq_fintype_card]
      exact pow_ne_zero _ Fintype.card_pos.ne')
    letI : Fintype W := Fintype.ofFinite W
    obtain ⟨hWmonic, hWlin⟩ := ih W hWdim
    set PW : Polynomial K := ∏ w : W, (Polynomial.X - Polynomial.C (w.val : K))
      with hPW
    have hWne : W ≠ V := by
      intro h
      rw [h, hV] at hWdim
      omega
    obtain ⟨v, hvV, hvW⟩ : ∃ v ∈ V, v ∉ W := by
      by_contra h
      push_neg at h
      exact hWne (le_antisymm hWV h)
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hvW W.zero_mem
    have hinf : W ⊓ Submodule.span R {v} = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx.2
      by_cases hc0 : c = 0
      · rw [← hc, hc0, zero_smul]
        exact Submodule.zero_mem _
      · exfalso
        apply hvW
        have h3 := W.smul_mem c⁻¹ hx.1
        rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h3
    have hfin : Module.finrank R ↥(W ⊔ Submodule.span R {v}) = d + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (K := R) (V := K) W
        (Submodule.span R {v})
      rw [hinf] at h
      simpa [hWdim, finrank_span_singleton hv0] using h
    have hVeq : W ⊔ Submodule.span R {v} = V :=
      Submodule.eq_of_le_of_finrank_eq
        (sup_le hWV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV)))
        (by rw [hfin, hV])
    have hd : PW.eval v ≠ 0 := by
      intro h
      rw [hPW, Polynomial.eval_prod] at h
      obtain ⟨w, _, hw⟩ := Finset.prod_eq_zero_iff.mp h
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hw
      exact hvW ((sub_eq_zero.mp hw) ▸ w.property)
    let e : R × W ≃ V := Equiv.ofBijective
      (fun p => ⟨p.2.val + p.1 • v,
        V.add_mem (hWV p.2.property) (V.smul_mem p.1 hvV)⟩)
      ⟨by
        intro p₁ p₂ h
        have hval : p₁.2.val + p₁.1 • v = p₂.2.val + p₂.1 • v :=
          congrArg Subtype.val h
        have hc : p₁.1 = p₂.1 := by
          by_contra hc
          have hmem : (p₁.1 - p₂.1) • v ∈ W := by
            have heq : (p₁.1 - p₂.1) • v = p₂.2.val - p₁.2.val := by
              rw [sub_smul]
              linear_combination hval
            rw [heq]
            exact W.sub_mem p₂.2.property p₁.2.property
          have hne : p₁.1 - p₂.1 ≠ 0 := sub_ne_zero.mpr hc
          have hvW' : v ∈ W := by
            have h3 := W.smul_mem (p₁.1 - p₂.1)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
          exact hvW hvW'
        refine Prod.ext hc (Subtype.ext ?_)
        rw [hc] at hval
        exact add_right_cancel hval,
       by
        intro x
        have hx : x.val ∈ W ⊔ Submodule.span R {v} := hVeq.symm ▸ x.property
        obtain ⟨w, hw, y, hy, hxy⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨(c, ⟨w, hw⟩), Subtype.ext hxy⟩⟩
    have hprod : (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))) =
        ∏ c : R, (PW - Polynomial.C (algebraMap R K c * PW.eval v)) := by
      calc (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K)))
          = ∏ p : R × W, (Polynomial.X - Polynomial.C (p.2.val + p.1 • v)) :=
            (Equiv.prod_comp e
              (fun x : V => Polynomial.X - Polynomial.C (x.val : K))).symm
        _ = ∏ c : R, ∏ w : W,
              (Polynomial.X - Polynomial.C (w.val + c • v)) :=
            Fintype.prod_prod_type _
        _ = ∏ c : R, ∏ w : W,
              ((Polynomial.X - Polynomial.C (algebraMap R K c * v)) -
                Polynomial.C w.val) := by
            apply Finset.prod_congr rfl
            intro c _
            apply Finset.prod_congr rfl
            intro w _
            rw [Algebra.smul_def, map_add]
            abel
        _ = ∏ c : R, PW.comp (Polynomial.X - Polynomial.C (algebraMap R K c * v)) := by
            apply Finset.prod_congr rfl
            intro c _
            rw [hPW, s9228_w490_prod_comp]
            apply Finset.prod_congr rfl
            intro w _
            rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        _ = ∏ c : R, (PW - Polynomial.C (algebraMap R K c * PW.eval v)) := by
            apply Finset.prod_congr rfl
            intro c _
            rw [s9228_w490_comp_sub_of_linearized hWlin, Polynomial.comp_X,
              Polynomial.comp_C, s9228_w490_eval_algebraMap_mul hWlin]
    refine ⟨(s9228_w490_monic_prod_X_sub_C (Finset.univ) (fun x : V => x.val)).1, ?_⟩
    rw [hprod, s9228_w490_prod_shift PW hd]
    refine s9228_w490_sub ?_ (s9228_w490_C_mul hWlin)
    have h := s9228_w490_pow_linearized (R := R) (K := K) hWlin 1
    rwa [pow_one] at h


theorem s9228_w490_claim38 : claim_38 := by
  intro R K _ _ _ _ V _
  haveI : Finite V := Nat.finite_of_card_ne_zero (by
    rw [Module.natCard_eq_pow_finrank (K := R), Nat.card_eq_fintype_card]
    exact pow_ne_zero _ Fintype.card_pos.ne')
  letI : Fintype V := Fintype.ofFinite V
  exact s9228_w490_subspace_poly (R := R) (K := K) (Module.finrank R V) V rfl

theorem prove_claim_38 : Audit.A3788.claim_38 := s9228_w490_claim38

end Sub.S11521
