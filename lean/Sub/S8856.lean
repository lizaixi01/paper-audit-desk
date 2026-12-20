import Mathlib
import Audit.A3801

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8856

private lemma rk_weightKey_shift (k : ℕ) (m : Bool × ℕ) :
    Audit.A3801.ntWeightKey k (Audit.A3801.ntShiftTag m) = Audit.A3801.ntWeightKey k m + 2 := by
  cases m with
  | mk s n =>
    cases s <;> simp [Audit.A3801.ntWeightKey, Audit.A3801.ntShiftTag] <;> omega

private lemma rk_weightKey_mod (k : ℕ) (s : Bool) (n : ℕ) :
    Audit.A3801.ntWeightKey k (s, n) % 2 = if s then 0 else 1 := by
  cases s <;> simp [Audit.A3801.ntWeightKey]
  omega

private lemma rk_shiftTag_injective : Function.Injective Audit.A3801.ntShiftTag := by
  rintro ⟨s₁, n₁⟩ ⟨s₂, n₂⟩ h
  simp only [Audit.A3801.ntShiftTag, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

private lemma rk_le_leadKey_of_ne_zero (F : Type) [Field F] (k : ℕ)
    (p : Audit.A3801.NtBivariate F) (m : Bool × ℕ) (hm : p m ≠ 0) :
    Audit.A3801.ntWeightKey k m ≤ Audit.A3801.ntLeadKey F k p := by
  classical
  exact Finset.le_sup (f := Audit.A3801.ntWeightKey k) (Finsupp.mem_support_iff.mpr hm)

private lemma rk_leadKey_le_iff (F : Type) [Field F] (k : ℕ)
    (p : Audit.A3801.NtBivariate F) (bound : ℕ) :
    Audit.A3801.ntLeadKey F k p ≤ bound ↔
      ∀ m : Bool × ℕ, p m ≠ 0 → Audit.A3801.ntWeightKey k m ≤ bound := by
  classical
  unfold Audit.A3801.ntLeadKey
  rw [Finset.sup_le_iff]
  constructor
  · intro h m hm
    exact h m (Finsupp.mem_support_iff.mpr hm)
  · intro h m hm
    exact h m (Finsupp.mem_support_iff.mp hm)

private lemma rk_leadSide_of_ne_zero (F : Type) [Field F] (k : ℕ)
    (p : Audit.A3801.NtBivariate F) (hp : p ≠ 0) :
    Audit.A3801.ntLeadSide F k p false ∨ Audit.A3801.ntLeadSide F k p true := by
  classical
  obtain ⟨⟨s, n⟩, hmem, hEq⟩ := Audit.A3801.ntLeadKey_attained F k p hp
  cases s
  · exact Or.inl ⟨n, Finsupp.mem_support_iff.mp hmem, hEq.symm⟩
  · exact Or.inr ⟨n, Finsupp.mem_support_iff.mp hmem, hEq.symm⟩

private lemma rk_leadSide_mod (F : Type) [Field F] (k : ℕ)
    (p : Audit.A3801.NtBivariate F) (s : Bool) (hs : Audit.A3801.ntLeadSide F k p s) :
    Audit.A3801.ntLeadKey F k p % 2 = if s then 0 else 1 := by
  obtain ⟨n, _, hEq⟩ := hs
  rw [hEq]
  exact rk_weightKey_mod k s n

private lemma rk_leadKey_neg (F : Type) [Field F] (k : ℕ) (p : Audit.A3801.NtBivariate F) :
    Audit.A3801.ntLeadKey F k (-p) = Audit.A3801.ntLeadKey F k p := by
  classical
  simp [Audit.A3801.ntLeadKey, Finsupp.support_neg]

private lemma rk_leadKey_smul_le (F : Type) [Field F] (k : ℕ)
    (c : F) (p : Audit.A3801.NtBivariate F) :
    Audit.A3801.ntLeadKey F k (c • p) ≤ Audit.A3801.ntLeadKey F k p := by
  rw [rk_leadKey_le_iff]
  intro m hm
  have hpm : p m ≠ 0 := by
    intro hp
    apply hm
    simp [hp]
  exact rk_le_leadKey_of_ne_zero F k p m hpm

private lemma rk_leadKey_add_le (F : Type) [Field F] (k : ℕ)
    (p q : Audit.A3801.NtBivariate F) :
    Audit.A3801.ntLeadKey F k (p + q) ≤
      max (Audit.A3801.ntLeadKey F k p) (Audit.A3801.ntLeadKey F k q) := by
  rw [rk_leadKey_le_iff]
  intro m hm
  by_cases hp : p m = 0
  · have hq : q m ≠ 0 := by
      intro hq0
      apply hm
      simp [hp, hq0]
    exact (rk_le_leadKey_of_ne_zero F k q m hq).trans (le_max_right _ _)
  · exact (rk_le_leadKey_of_ne_zero F k p m hp).trans (le_max_left _ _)

private lemma rk_leadKey_sub_le (F : Type) [Field F] (k : ℕ)
    (p q : Audit.A3801.NtBivariate F) :
    Audit.A3801.ntLeadKey F k (p - q) ≤
      max (Audit.A3801.ntLeadKey F k p) (Audit.A3801.ntLeadKey F k q) := by
  rw [sub_eq_add_neg, ← rk_leadKey_neg F k q]
  exact rk_leadKey_add_le F k p (-q)

private lemma rk_lead_add_of_lt (F : Type) [Field F] (k : ℕ)
    (p q : Audit.A3801.NtBivariate F) (s : Bool)
    (hlt : Audit.A3801.ntLeadKey F k p < Audit.A3801.ntLeadKey F k q)
    (hq : Audit.A3801.ntLeadSide F k q s) :
    p + q ≠ 0 ∧ Audit.A3801.ntLeadKey F k (p + q) = Audit.A3801.ntLeadKey F k q ∧
      Audit.A3801.ntLeadSide F k (p + q) s := by
  obtain ⟨n, hn, hEq⟩ := hq
  have hp0 : p (s, n) = 0 := by
    by_contra hne
    have hle := rk_le_leadKey_of_ne_zero F k p (s, n) hne
    omega
  have hpqn : (p + q) (s, n) ≠ 0 := by
    simp [hp0, hn]
  have hne : p + q ≠ 0 := by
    intro hz
    apply hpqn
    simp [hz]
  have hle : Audit.A3801.ntLeadKey F k (p + q) ≤ Audit.A3801.ntLeadKey F k q :=
    (rk_leadKey_add_le F k p q).trans (max_le hlt.le le_rfl)
  have hge : Audit.A3801.ntLeadKey F k q ≤ Audit.A3801.ntLeadKey F k (p + q) := by
    rw [hEq]
    exact rk_le_leadKey_of_ne_zero F k (p + q) (s, n) hpqn
  have hkey : Audit.A3801.ntLeadKey F k (p + q) = Audit.A3801.ntLeadKey F k q :=
    le_antisymm hle hge
  exact ⟨hne, hkey, ⟨n, hpqn, hkey.trans hEq⟩⟩

private lemma rk_wdeg_le_iff_leadKey_lt (F : Type) [Field F] (k : ℕ)
    (p q : Audit.A3801.NtBivariate F)
    (hp : Audit.A3801.ntLeadSide F k p false)
    (hq : Audit.A3801.ntLeadSide F k q true) :
    Audit.A3801.ntWeightedDegree F k p ≤ Audit.A3801.ntWeightedDegree F k q ↔
      Audit.A3801.ntLeadKey F k p < Audit.A3801.ntLeadKey F k q := by
  have mp := rk_leadSide_mod F k p false hp
  have mq := rk_leadSide_mod F k q true hq
  have hqp : 0 < Audit.A3801.ntLeadKey F k q := by
    obtain ⟨n, _, hEq⟩ := hq
    rw [hEq]
    exact Audit.A3801.ntWeightKey_pos k (true, n)
  simp only [Bool.false_eq_true, ↓reduceIte] at mp mq
  unfold Audit.A3801.ntWeightedDegree
  omega

private lemma rk_leadKey_eq_of_side_lt_add_two (F : Type) [Field F] (k : ℕ)
    (h g : Audit.A3801.NtBivariate F) (s : Bool)
    (hh : Audit.A3801.ntLeadSide F k h s)
    (hg : Audit.A3801.ntLeadSide F k g s)
    (hge : ¬ Audit.A3801.ntPrecedes F k h g)
    (hlt : Audit.A3801.ntLeadKey F k h < Audit.A3801.ntLeadKey F k g + 2) :
    Audit.A3801.ntLeadKey F k h = Audit.A3801.ntLeadKey F k g := by
  have mh := rk_leadSide_mod F k h s hh
  have mg := rk_leadSide_mod F k g s hg
  unfold Audit.A3801.ntPrecedes at hge
  omega

private lemma rk_cancel_lead_lt (F : Type) [Field F] (k : ℕ)
    (p g : Audit.A3801.NtBivariate F) (s : Bool) (n : ℕ)
    (hgn : g (s, n) ≠ 0)
    (hpl : Audit.A3801.ntLeadKey F k p = Audit.A3801.ntWeightKey k (s, n))
    (hgl : Audit.A3801.ntLeadKey F k g = Audit.A3801.ntWeightKey k (s, n)) :
    let c := p (s, n) / g (s, n)
    Audit.A3801.ntLeadKey F k (p - c • g) < Audit.A3801.ntLeadKey F k p := by
  intro c
  have hzero : (p - c • g) (s, n) = 0 := by
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, c]
    field_simp
    ring
  have hpos : 0 < Audit.A3801.ntLeadKey F k p := by
    rw [hpl]
    exact Audit.A3801.ntWeightKey_pos k (s, n)
  have hbound : Audit.A3801.ntLeadKey F k (p - c • g) ≤ Audit.A3801.ntLeadKey F k p - 1 := by
    rw [rk_leadKey_le_iff]
    intro m hm
    have hle : Audit.A3801.ntWeightKey k m ≤ Audit.A3801.ntLeadKey F k p := by
      have hmax := (rk_leadKey_le_iff F k (p - c • g) (Audit.A3801.ntLeadKey F k p)).mp
        ((rk_leadKey_sub_le F k p (c • g)).trans
          (max_le le_rfl ((rk_leadKey_smul_le F k c g).trans (by rw [hgl, hpl]))))
      exact hmax m hm
    have hne : Audit.A3801.ntWeightKey k m ≠ Audit.A3801.ntLeadKey F k p := by
      intro hEq
      have hmEq : m = (s, n) := Audit.A3801.ntWeightKey_injective k (hEq.trans hpl)
      exact hm (by simpa [hmEq] using hzero)
    omega
  omega

private lemma rk_qPower_apply_shift (R F : Type) [Field R] [Fintype R] [Field F]
    (p : Audit.A3801.NtBivariate F) (s : Bool) (n : ℕ) :
    Audit.A3801.ntBivQPower R F p (s, n + 1) = (p (s, n)) ^ Fintype.card R := by
  let q := p.mapRange (fun c => c ^ Fintype.card R) (zero_pow Fintype.card_pos.ne')
  change Finsupp.mapDomain Audit.A3801.ntShiftTag q (s, n + 1) = (p (s, n)) ^ Fintype.card R
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have hsum : ∑ m ∈ q.support, (Finsupp.single (Audit.A3801.ntShiftTag m) (q m)) (s, n + 1) =
      ∑ m ∈ q.support, if m = (s, n) then q m else 0 :=
    Finset.sum_congr rfl fun m _ => by
      rw [Finsupp.single_apply]
      exact if_congr ⟨fun h => rk_shiftTag_injective h, fun h => by rw [h]; rfl⟩ rfl rfl
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hm
  · simp [q, Finsupp.mapRange_apply]
  · simpa [q, Finsupp.mapRange_apply] using (Finsupp.notMem_support_iff.mp hm).symm

private lemma rk_qPower_apply_zero (R F : Type) [Field R] [Fintype R] [Field F]
    (p : Audit.A3801.NtBivariate F) (s : Bool) :
    Audit.A3801.ntBivQPower R F p (s, 0) = 0 := by
  unfold Audit.A3801.ntBivQPower
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨⟨t, m⟩, h⟩
  simp [Audit.A3801.ntShiftTag] at h

private lemma rk_qPower_lead (R F : Type) [Field R] [Fintype R] [Field F] (k : ℕ)
    (p : Audit.A3801.NtBivariate F) (s : Bool) (hs : Audit.A3801.ntLeadSide F k p s) :
    Audit.A3801.ntBivQPower R F p ≠ 0 ∧
      Audit.A3801.ntLeadKey F k (Audit.A3801.ntBivQPower R F p) = Audit.A3801.ntLeadKey F k p + 2 ∧
      Audit.A3801.ntLeadSide F k (Audit.A3801.ntBivQPower R F p) s := by
  obtain ⟨n, hn, hEq⟩ := hs
  have hval : Audit.A3801.ntBivQPower R F p (s, n + 1) ≠ 0 := by
    rw [rk_qPower_apply_shift]
    exact pow_ne_zero _ hn
  have hne : Audit.A3801.ntBivQPower R F p ≠ 0 := by
    intro hz
    apply hval
    simp [hz]
  have hle : Audit.A3801.ntLeadKey F k (Audit.A3801.ntBivQPower R F p) ≤
      Audit.A3801.ntLeadKey F k p + 2 := by
    rw [rk_leadKey_le_iff]
    rintro ⟨t, m⟩ hm
    cases m with
    | zero =>
      rw [rk_qPower_apply_zero] at hm
      exact (hm rfl).elim
    | succ m' =>
      rw [rk_qPower_apply_shift] at hm
      have hpm : p (t, m') ≠ 0 := by
        intro hp0
        apply hm
        simp [hp0, zero_pow Fintype.card_pos.ne']
      have hw : Audit.A3801.ntWeightKey k (t, m' + 1) = Audit.A3801.ntWeightKey k (t, m') + 2 :=
        rk_weightKey_shift k (t, m')
      rw [hw]
      exact Nat.add_le_add_right (rk_le_leadKey_of_ne_zero F k p (t, m') hpm) 2
  have hge : Audit.A3801.ntLeadKey F k p + 2 ≤
      Audit.A3801.ntLeadKey F k (Audit.A3801.ntBivQPower R F p) := by
    have hw : Audit.A3801.ntWeightKey k (s, n + 1) = Audit.A3801.ntLeadKey F k p + 2 := by
      rw [hEq]
      exact rk_weightKey_shift k (s, n)
    rw [← hw]
    exact rk_le_leadKey_of_ne_zero F k _ (s, n + 1) hval
  have hkey : Audit.A3801.ntLeadKey F k (Audit.A3801.ntBivQPower R F p) =
      Audit.A3801.ntLeadKey F k p + 2 := le_antisymm hle hge
  refine ⟨hne, hkey, ⟨n + 1, hval, ?_⟩⟩
  rw [hkey, hEq]
  exact (rk_weightKey_shift k (s, n)).symm

private noncomputable def rk_qIter (R F : Type) [Field R] [Fintype R] [Field F]
    (d : ℕ) (p : Audit.A3801.NtBivariate F) : Audit.A3801.NtBivariate F :=
  (Audit.A3801.ntBivQPower R F)^[d] p

private lemma rk_qIter_apply (R F : Type) [Field R] [Fintype R] [Field F]
    (d : ℕ) (p : Audit.A3801.NtBivariate F) (s : Bool) (n : ℕ) :
    rk_qIter R F d p (s, n + d) = (p (s, n)) ^ (Fintype.card R ^ d) := by
  induction d with
  | zero => simp [rk_qIter]
  | succ d ih =>
    rw [rk_qIter, Function.iterate_succ_apply']
    change Audit.A3801.ntBivQPower R F (rk_qIter R F d p) (s, (n + d) + 1) =
      (p (s, n)) ^ (Fintype.card R ^ (d + 1))
    rw [rk_qPower_apply_shift, ih, ← pow_mul, ← pow_succ]

private lemma rk_qIter_lead (R F : Type) [Field R] [Fintype R] [Field F] (k : ℕ)
    (d : ℕ) (p : Audit.A3801.NtBivariate F) (s : Bool) (hs : Audit.A3801.ntLeadSide F k p s) :
    rk_qIter R F d p ≠ 0 ∧
      Audit.A3801.ntLeadKey F k (rk_qIter R F d p) = Audit.A3801.ntLeadKey F k p + 2 * d ∧
      Audit.A3801.ntLeadSide F k (rk_qIter R F d p) s := by
  induction d with
  | zero =>
    obtain ⟨n, hn, hEq⟩ := hs
    refine ⟨?_, by simp [rk_qIter], ⟨n, hn, hEq⟩⟩
    intro hz
    simp only [rk_qIter, Function.iterate_zero, id_eq] at hz
    apply hn
    simp [hz]
  | succ d ih =>
    obtain ⟨_, hkey, hside⟩ := ih
    rw [rk_qIter, Function.iterate_succ_apply']
    change Audit.A3801.ntBivQPower R F (rk_qIter R F d p) ≠ 0 ∧
      Audit.A3801.ntLeadKey F k (Audit.A3801.ntBivQPower R F (rk_qIter R F d p)) =
        Audit.A3801.ntLeadKey F k p + 2 * (d + 1) ∧
      Audit.A3801.ntLeadSide F k (Audit.A3801.ntBivQPower R F (rk_qIter R F d p)) s
    obtain ⟨hne', hkey', hside'⟩ := rk_qPower_lead R F k (rk_qIter R F d p) s hside
    refine ⟨hne', ?_, hside'⟩
    rw [hkey', hkey]
    omega

private noncomputable def rk_bump (R F : Type) [Field R] [Fintype R] [Field F]
    (f : Audit.A3801.NtBivariate F) (Δ : F) : Audit.A3801.NtBivariate F :=
  Audit.A3801.ntBivQPower R F f - (Δ ^ (Fintype.card R - 1)) • f

private lemma rk_bump_lead (R F : Type) [Field R] [Fintype R] [Field F] (k : ℕ)
    (f : Audit.A3801.NtBivariate F) (Δ : F) (s : Bool) (hs : Audit.A3801.ntLeadSide F k f s) :
    rk_bump R F f Δ ≠ 0 ∧
      Audit.A3801.ntLeadKey F k (rk_bump R F f Δ) = Audit.A3801.ntLeadKey F k f + 2 ∧
      Audit.A3801.ntLeadSide F k (rk_bump R F f Δ) s := by
  obtain ⟨_, hqk, hqs⟩ := rk_qPower_lead R F k f s hs
  have hlt : Audit.A3801.ntLeadKey F k (-((Δ ^ (Fintype.card R - 1)) • f)) <
      Audit.A3801.ntLeadKey F k (Audit.A3801.ntBivQPower R F f) := by
    rw [rk_leadKey_neg, hqk]
    have hsm := rk_leadKey_smul_le F k (Δ ^ (Fintype.card R - 1)) f
    omega
  have hres := rk_lead_add_of_lt F k (-((Δ ^ (Fintype.card R - 1)) • f))
    (Audit.A3801.ntBivQPower R F f) s hlt hqs
  have hEq : rk_bump R F f Δ = -((Δ ^ (Fintype.card R - 1)) • f) +
      Audit.A3801.ntBivQPower R F f := by
    unfold rk_bump
    abel
  rw [hEq]
  exact ⟨hres.1, hres.2.1.trans hqk, hres.2.2⟩

private lemma rk_eval_zero (R F : Type) [Field R] [Fintype R] [Field F] (x y : F) :
    Audit.A3801.ntBivEvaluate R F 0 x y = 0 := by
  simp [Audit.A3801.ntBivEvaluate]

private lemma rk_eval_single (R F : Type) [Field R] [Fintype R] [Field F]
    (m : Bool × ℕ) (c x y : F) :
    Audit.A3801.ntBivEvaluate R F (Finsupp.single m c) x y =
      c * (if m.1 then y else x) ^ (Fintype.card R ^ m.2) := by
  simp [Audit.A3801.ntBivEvaluate, Finsupp.sum_single_index]

private lemma rk_eval_add (R F : Type) [Field R] [Fintype R] [Field F]
    (p q : Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (p + q) x y =
      Audit.A3801.ntBivEvaluate R F p x y + Audit.A3801.ntBivEvaluate R F q x y := by
  unfold Audit.A3801.ntBivEvaluate
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m c₁ c₂; ring

private lemma rk_eval_neg (R F : Type) [Field R] [Fintype R] [Field F]
    (p : Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (-p) x y = - Audit.A3801.ntBivEvaluate R F p x y := by
  have h := rk_eval_add R F p (-p) x y
  rw [add_neg_cancel, rk_eval_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma rk_eval_sub (R F : Type) [Field R] [Fintype R] [Field F]
    (p q : Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (p - q) x y =
      Audit.A3801.ntBivEvaluate R F p x y - Audit.A3801.ntBivEvaluate R F q x y := by
  rw [sub_eq_add_neg, rk_eval_add, rk_eval_neg, sub_eq_add_neg]

private lemma rk_eval_smul (R F : Type) [Field R] [Fintype R] [Field F]
    (c : F) (p : Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (c • p) x y = c * Audit.A3801.ntBivEvaluate R F p x y := by
  unfold Audit.A3801.ntBivEvaluate
  rw [Finsupp.sum_smul_index' (by intro m; simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr ?_
  intro m _
  ring

private lemma rk_eval_qPower (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p : Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (Audit.A3801.ntBivQPower R F p) x y =
      (Audit.A3801.ntBivEvaluate R F p x y) ^ Fintype.card R := by
  let φ := FiniteField.frobeniusAlgHom R F
  have hφ : ∀ a : F, φ a = a ^ Fintype.card R := by
    intro a
    exact congrFun (FiniteField.coe_frobeniusAlgHom R F) a
  rw [← hφ]
  unfold Audit.A3801.ntBivEvaluate Audit.A3801.ntBivQPower
  rw [Finsupp.sum_mapDomain_index (by intro m; simp) (by intro m c₁ c₂; ring)]
  rw [Finsupp.sum_mapRange_index (by intro m; simp)]
  simp only [Finsupp.sum]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [map_mul, hφ, hφ]
  simp only [Audit.A3801.ntShiftTag, ← pow_mul, ← pow_succ]
  convert rfl
  by_cases hm1 : m.1 = true <;> simp [hm1]

private lemma rk_eval_qIter (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (d : ℕ) (p : Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (rk_qIter R F d p) x y =
      (Audit.A3801.ntBivEvaluate R F p x y) ^ (Fintype.card R ^ d) := by
  induction d with
  | zero => simp [rk_qIter]
  | succ d ih =>
    rw [rk_qIter, Function.iterate_succ_apply']
    change Audit.A3801.ntBivEvaluate R F (Audit.A3801.ntBivQPower R F (rk_qIter R F d p)) x y = _
    rw [rk_eval_qPower, ih, ← pow_mul, ← pow_succ]

private lemma rk_eval_bump (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (f : Audit.A3801.NtBivariate F) (Δ x y : F) :
    Audit.A3801.ntBivEvaluate R F (rk_bump R F f Δ) x y =
      (Audit.A3801.ntBivEvaluate R F f x y) ^ Fintype.card R -
        Δ ^ (Fintype.card R - 1) * Audit.A3801.ntBivEvaluate R F f x y := by
  unfold rk_bump
  rw [rk_eval_sub, rk_eval_qPower, rk_eval_smul]

private lemma rk_eval_bump_self (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (f : Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (rk_bump R F f (Audit.A3801.ntBivEvaluate R F f x y)) x y = 0 := by
  rw [rk_eval_bump, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos, sub_self]

private lemma rk_eval_bump_of_zero (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (f : Audit.A3801.NtBivariate F) (Δ x y : F)
    (hz : Audit.A3801.ntBivEvaluate R F f x y = 0) :
    Audit.A3801.ntBivEvaluate R F (rk_bump R F f Δ) x y = 0 := by
  rw [rk_eval_bump, hz, zero_pow Fintype.card_pos.ne', mul_zero, sub_self]

private lemma rk_vanishes_append (R F : Type) [Field R] [Fintype R] [Field F]
    (p : Audit.A3801.NtBivariate F) (pts : List (F × F)) (P : F × F) :
    Audit.A3801.ntVanishesAt R F p (pts ++ [P]) ↔
      Audit.A3801.ntVanishesAt R F p pts ∧ Audit.A3801.ntBivEvaluate R F p P.1 P.2 = 0 := by
  simp [Audit.A3801.ntVanishesAt, List.mem_append, or_imp, forall_and]

private lemma rk_vanishes_qIter (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (d : ℕ) (p : Audit.A3801.NtBivariate F) (pts : List (F × F))
    (hp : Audit.A3801.ntVanishesAt R F p pts) :
    Audit.A3801.ntVanishesAt R F (rk_qIter R F d p) pts := by
  intro x hx
  rw [rk_eval_qIter, hp x hx, zero_pow (pow_pos Fintype.card_pos d).ne']

private lemma rk_vanishes_sub_smul (R F : Type) [Field R] [Fintype R] [Field F]
    (p q : Audit.A3801.NtBivariate F) (c : F) (pts : List (F × F))
    (hp : Audit.A3801.ntVanishesAt R F p pts) (hq : Audit.A3801.ntVanishesAt R F q pts) :
    Audit.A3801.ntVanishesAt R F (p - c • q) pts := by
  intro x hx
  rw [rk_eval_sub, rk_eval_smul, hp x hx, hq x hx, mul_zero, sub_self]

private lemma rk_vanishes_add_smul (R F : Type) [Field R] [Fintype R] [Field F]
    (p q : Audit.A3801.NtBivariate F) (a b : F) (pts : List (F × F))
    (hp : Audit.A3801.ntVanishesAt R F p pts) (hq : Audit.A3801.ntVanishesAt R F q pts) :
    Audit.A3801.ntVanishesAt R F (a • p + b • q) pts := by
  intro x hx
  rw [rk_eval_add, rk_eval_smul, rk_eval_smul, hp x hx, hq x hx, mul_zero, mul_zero, add_zero]

private lemma rk_eval_finset_sum (R F : Type) [Field R] [Fintype R] [Field F]
    {ι : Type} (s : Finset ι) (f : ι → Audit.A3801.NtBivariate F) (x y : F) :
    Audit.A3801.ntBivEvaluate R F (∑ i ∈ s, f i) x y =
      ∑ i ∈ s, Audit.A3801.ntBivEvaluate R F (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rk_eval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, rk_eval_add, ih, Finset.sum_insert ha]

private lemma rk_evalLinear_surjective (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] :
    Function.Surjective
      (Audit.A3801.ntEvaluationLinear R F F (k := Module.finrank R F)) := by
  classical
  let m := Module.finrank R F
  have hm_pos : 0 < m := Module.finrank_pos (R := R) (M := F)
  have hq1 : 1 < Fintype.card R := Fintype.one_lt_card
  have hcardF : Fintype.card F = Fintype.card R ^ m := by
    simpa [m, Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := R) (V := F)
  have hinj : Function.Injective (Audit.A3801.ntEvaluationLinear R F F (k := m)) := by
    intro c₁ c₂ h
    let p := Audit.A3801.ntPolynomial R F (c₁ - c₂)
    have hpeval : ∀ x : F, p.eval x = 0 := by
      intro x
      rw [← Audit.A3801.ntCoeffValue_eq_eval, Audit.A3801.ntCoeffValue_sub,
        Audit.A3801.ntCoeffValue_eq_eval, Audit.A3801.ntCoeffValue_eq_eval]
      have hx := congrArg (fun L : F →ₗ[R] F => L x) h
      rw [Audit.A3801.ntEvaluationLinear_apply, Audit.A3801.ntEvaluationLinear_apply] at hx
      simp only [Algebra.algebraMap_self, Polynomial.eval₂_id] at hx ⊢
      exact sub_eq_zero.mpr hx
    have hp_zero : p = 0 := by
      by_contra hnz
      have hdeg_le : p.natDegree ≤ Fintype.card R ^ (m - 1) := by
        have hsum_le : ∀ s : Finset (Fin m),
            (∑ i ∈ s, Polynomial.monomial (Fintype.card R ^ (i : ℕ)) ((c₁ - c₂) i)).natDegree ≤
              Fintype.card R ^ (m - 1) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ih)
            exact (Polynomial.natDegree_monomial_le _).trans
              (Nat.pow_le_pow_right Fintype.card_pos (by omega))
        exact hsum_le Finset.univ
      have hdeg_lt : p.natDegree < Fintype.card F := by
        rw [hcardF]
        exact hdeg_le.trans_lt (Nat.pow_lt_pow_right hq1 (by omega))
      have hroots : ∀ x : F, x ∈ p.roots.toFinset := by
        intro x
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz, Polynomial.IsRoot]
        exact hpeval x
      have hcard_le : Fintype.card F ≤ p.natDegree := by
        calc
          Fintype.card F = Finset.univ.card := rfl
          _ ≤ p.roots.toFinset.card := Finset.card_le_card (fun x _ => hroots x)
          _ ≤ p.roots.card := Multiset.toFinset_card_le _
          _ ≤ p.natDegree := Polynomial.card_roots' p
      omega
    have hzero_p : Audit.A3801.ntPolynomial R F (0 : Fin m → F) = 0 := by
      simp [Audit.A3801.ntPolynomial]
    exact sub_eq_zero.mp (Audit.A3801.ntPolynomial_injective R F m (hp_zero.trans hzero_p.symm))
  let b : Module.Basis (Fin m) R F := Module.finBasis R F
  let e : (F →ₗ[R] F) ≃ Matrix (Fin m) (Fin m) R := (LinearMap.toMatrix b b).toEquiv
  let : Fintype (F →ₗ[R] F) := Fintype.ofEquiv _ e.symm
  have hcard_dom : Fintype.card (Fin m → F) = Fintype.card R ^ (m * m) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardF, ← pow_mul]
  have hcard_cod : Fintype.card (F →ₗ[R] F) = Fintype.card R ^ (m * m) := by
    rw [Fintype.card_congr e]
    change Fintype.card (Fin m → Fin m → R) = Fintype.card R ^ (m * m)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_dom.trans hcard_cod.symm⟩).2

private lemma rk_exists_separator (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] (pts : List (F × F)) (P : F × F)
    (hP : P ∉ Submodule.span R {x | x ∈ pts}) :
    ∃ h : Audit.A3801.NtBivariate F,
      Audit.A3801.ntVanishesAt R F h pts ∧ Audit.A3801.ntBivEvaluate R F h P.1 P.2 ≠ 0 := by
  classical
  let W : Submodule R (F × F) := Submodule.span R {x | x ∈ pts}
  have hv_ne : W.mkQ P ≠ 0 := by
    intro hz
    exact hP ((Submodule.Quotient.mk_eq_zero W).mp hz)
  let b := Module.Basis.ofVectorSpace R ((F × F) ⧸ W)
  have hcoord_ex : ∃ i, b.coord i (W.mkQ P) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv_ne
    apply b.repr.injective
    ext i
    simpa [Module.Basis.coord_apply] using hall i
  obtain ⟨i, hi⟩ := hcoord_ex
  let ψ : (F × F) →ₗ[R] F := (Algebra.linearMap R F).comp ((b.coord i).comp W.mkQ)
  have hψ_P : ψ P ≠ 0 := by
    intro hz
    apply hi
    apply (algebraMap R F).injective
    simpa [ψ] using hz
  have hψ_pts : ∀ x ∈ pts, ψ x = 0 := by
    intro x hx
    have hxW : x ∈ W := Submodule.subset_span hx
    simp [ψ, (Submodule.Quotient.mk_eq_zero W).mpr hxW]
  let m := Module.finrank R F
  obtain ⟨c₀, hc₀⟩ := rk_evalLinear_surjective R F (ψ.comp (LinearMap.inl R F F))
  obtain ⟨c₁, hc₁⟩ := rk_evalLinear_surjective R F (ψ.comp (LinearMap.inr R F F))
  let h : Audit.A3801.NtBivariate F :=
    (∑ j : Fin m, Finsupp.single (false, j.val) (c₀ j)) +
    (∑ j : Fin m, Finsupp.single (true, j.val) (c₁ j))
  have heval : ∀ x y : F, Audit.A3801.ntBivEvaluate R F h x y = ψ (x, y) := by
    intro x y
    have hx := congrArg (fun L : F →ₗ[R] F => L x) hc₀
    have hy := congrArg (fun L : F →ₗ[R] F => L y) hc₁
    rw [Audit.A3801.ntEvaluationLinear_apply] at hx hy
    have h0 : Audit.A3801.ntBivEvaluate R F
        (∑ j : Fin m, Finsupp.single (false, j.val) (c₀ j)) x y = ψ (x, 0) := by
      rw [rk_eval_finset_sum]
      calc
        ∑ j : Fin m, Audit.A3801.ntBivEvaluate R F (Finsupp.single (false, j.val) (c₀ j)) x y
          = ∑ j : Fin m, c₀ j * x ^ (Fintype.card R ^ j.val) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [rk_eval_single]
        _ = (Audit.A3801.ntPolynomial R F c₀).eval₂ (algebraMap F F) x := by
              simp only [Algebra.algebraMap_self, Polynomial.eval₂_id]
              exact Audit.A3801.ntCoeffValue_eq_eval R F c₀ x
        _ = ψ (x, 0) := by simpa using hx
    have h1 : Audit.A3801.ntBivEvaluate R F
        (∑ j : Fin m, Finsupp.single (true, j.val) (c₁ j)) x y = ψ (0, y) := by
      rw [rk_eval_finset_sum]
      calc
        ∑ j : Fin m, Audit.A3801.ntBivEvaluate R F (Finsupp.single (true, j.val) (c₁ j)) x y
          = ∑ j : Fin m, c₁ j * y ^ (Fintype.card R ^ j.val) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [rk_eval_single]
        _ = (Audit.A3801.ntPolynomial R F c₁).eval₂ (algebraMap F F) y := by
              simp only [Algebra.algebraMap_self, Polynomial.eval₂_id]
              exact Audit.A3801.ntCoeffValue_eq_eval R F c₁ y
        _ = ψ (0, y) := by simpa using hy
    calc
      Audit.A3801.ntBivEvaluate R F h x y = ψ (x, 0) + ψ (0, y) := by
        rw [rk_eval_add, h0, h1]
      _ = ψ ((x, 0) + (0, y)) := (map_add ψ _ _).symm
      _ = ψ (x, y) := by simp
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    rw [heval]
    exact hψ_pts x hx
  · rw [heval]
    exact hψ_P

private lemma rk_reduce_eval_zero (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) (pts : List (F × F)) (P : F × F)
    (g₀ g₁ : Audit.A3801.NtBivariate F)
    (hm₀ : Audit.A3801.ntSideMinimal R F k g₀ pts false)
    (hm₁ : Audit.A3801.ntSideMinimal R F k g₁ pts true)
    (useF : Bool) (useT : Bool)
    (hzF : useF = true → Audit.A3801.ntBivEvaluate R F g₀ P.1 P.2 = 0)
    (hzT : useT = true → Audit.A3801.ntBivEvaluate R F g₁ P.1 P.2 = 0)
    (f : Audit.A3801.NtBivariate F) (hfv : Audit.A3801.ntVanishesAt R F f pts)
    (hbF : useF = false → Audit.A3801.ntLeadKey F k f < Audit.A3801.ntLeadKey F k g₀)
    (hbT : useT = false → Audit.A3801.ntLeadKey F k f < Audit.A3801.ntLeadKey F k g₁) :
    Audit.A3801.ntBivEvaluate R F f P.1 P.2 = 0 := by
  have main : ∀ N : ℕ, ∀ f : Audit.A3801.NtBivariate F,
      Audit.A3801.ntLeadKey F k f = N →
      Audit.A3801.ntVanishesAt R F f pts →
      (useF = false → Audit.A3801.ntLeadKey F k f < Audit.A3801.ntLeadKey F k g₀) →
      (useT = false → Audit.A3801.ntLeadKey F k f < Audit.A3801.ntLeadKey F k g₁) →
      Audit.A3801.ntBivEvaluate R F f P.1 P.2 = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro f hN hfv hbF' hbT'
      by_cases hf0 : f = 0
      · rw [hf0, rk_eval_zero]
      · have hside := rk_leadSide_of_ne_zero F k f hf0
        have step_side : ∀ (s : Bool) (g : Audit.A3801.NtBivariate F),
            Audit.A3801.ntSideMinimal R F k g pts s →
            Audit.A3801.ntBivEvaluate R F g P.1 P.2 = 0 →
            Audit.A3801.ntLeadSide F k f s →
            Audit.A3801.ntBivEvaluate R F f P.1 P.2 = 0 := by
          intro s g hmg hzg hsf
          obtain ⟨nf, hfn, hfEq⟩ := hsf
          obtain ⟨ng, hgn, hgEq⟩ := hmg.2.2.1
          have hle_key : Audit.A3801.ntLeadKey F k g ≤ Audit.A3801.ntLeadKey F k f := by
            have hnp := hmg.2.2.2 f hf0 hfv ⟨nf, hfn, hfEq⟩
            unfold Audit.A3801.ntPrecedes at hnp
            omega
          have hng_le : ng ≤ nf := by
            rw [hgEq, hfEq] at hle_key
            cases s <;> simp [Audit.A3801.ntWeightKey] at hle_key <;> omega
          let d := nf - ng
          let gs := rk_qIter R F d g
          have hgs_n : gs (s, nf) ≠ 0 := by
            have hEqn : ng + d = nf := by omega
            have happ := rk_qIter_apply R F d g s ng
            rw [hEqn] at happ
            rw [happ]
            exact pow_ne_zero _ hgn
          have hgs_key : Audit.A3801.ntLeadKey F k gs = Audit.A3801.ntWeightKey k (s, nf) := by
            have hlk := (rk_qIter_lead R F k d g s hmg.2.2.1).2.1
            rw [hlk, hgEq]
            have hEqn : ng + d = nf := by omega
            cases s <;> simp [Audit.A3801.ntWeightKey] <;> omega
          let c := f (s, nf) / gs (s, nf)
          let f' := f - c • gs
          have hlt : Audit.A3801.ntLeadKey F k f' < Audit.A3801.ntLeadKey F k f :=
            rk_cancel_lead_lt F k f gs s nf hgs_n hfEq hgs_key
          have hfv' : Audit.A3801.ntVanishesAt R F f' pts :=
            rk_vanishes_sub_smul R F f gs c pts hfv (rk_vanishes_qIter R F d g pts hmg.2.1)
          have hf'_zero : Audit.A3801.ntBivEvaluate R F f' P.1 P.2 = 0 :=
            ih (Audit.A3801.ntLeadKey F k f') (by omega) f' rfl hfv'
              (fun h => hlt.trans (hbF' h)) (fun h => hlt.trans (hbT' h))
          have hgs_zero : Audit.A3801.ntBivEvaluate R F gs P.1 P.2 = 0 := by
            rw [rk_eval_qIter, hzg, zero_pow (pow_pos Fintype.card_pos d).ne']
          have heq : Audit.A3801.ntBivEvaluate R F f' P.1 P.2 =
              Audit.A3801.ntBivEvaluate R F f P.1 P.2 - c * Audit.A3801.ntBivEvaluate R F gs P.1 P.2 := by
            rw [rk_eval_sub, rk_eval_smul]
          rw [hf'_zero, hgs_zero, mul_zero, sub_zero] at heq
          exact heq.symm
        rcases hside with hsf | hst
        · cases hu : useF
          · have hlt := hbF' hu
            exact (hm₀.2.2.2 f hf0 hfv hsf (by unfold Audit.A3801.ntPrecedes; exact hlt)).elim
          · exact step_side false g₀ hm₀ (hzF hu) hsf
        · cases hu : useT
          · have hlt := hbT' hu
            exact (hm₁.2.2.2 f hf0 hfv hst (by unfold Audit.A3801.ntPrecedes; exact hlt)).elim
          · exact step_side true g₁ hm₁ (hzT hu) hst
  exact main (Audit.A3801.ntLeadKey F k f) f rfl hfv hbF hbT

private lemma rk_bump_sideMinimal (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) (pts : List (F × F)) (P : F × F)
    (g : Audit.A3801.NtBivariate F) (s : Bool)
    (hmg : Audit.A3801.ntSideMinimal R F k g pts s)
    (hΔ : Audit.A3801.ntBivEvaluate R F g P.1 P.2 ≠ 0)
    (hsmall : ∀ f : Audit.A3801.NtBivariate F, Audit.A3801.ntVanishesAt R F f pts →
      Audit.A3801.ntLeadKey F k f < Audit.A3801.ntLeadKey F k g →
      Audit.A3801.ntBivEvaluate R F f P.1 P.2 = 0) :
    Audit.A3801.ntSideMinimal R F k
      (rk_bump R F g (Audit.A3801.ntBivEvaluate R F g P.1 P.2)) (pts ++ [P]) s := by
  let Δ := Audit.A3801.ntBivEvaluate R F g P.1 P.2
  obtain ⟨hb_ne, hb_key, hb_side⟩ := rk_bump_lead R F k g Δ s hmg.2.2.1
  refine ⟨hb_ne, ?_, hb_side, ?_⟩
  · rw [rk_vanishes_append]
    refine ⟨?_, rk_eval_bump_self R F g P.1 P.2⟩
    intro x hx
    exact rk_eval_bump_of_zero R F g Δ x.1 x.2 (hmg.2.1 x hx)
  · intro h hh_ne hh_van hh_side hprec
    have hh_pts : Audit.A3801.ntVanishesAt R F h pts := ((rk_vanishes_append R F h pts P).mp hh_van).1
    have hh_P : Audit.A3801.ntBivEvaluate R F h P.1 P.2 = 0 :=
      ((rk_vanishes_append R F h pts P).mp hh_van).2
    have hlt_add : Audit.A3801.ntLeadKey F k h < Audit.A3801.ntLeadKey F k g + 2 := by
      unfold Audit.A3801.ntPrecedes at hprec
      rwa [hb_key] at hprec
    have hge : ¬ Audit.A3801.ntPrecedes F k h g := hmg.2.2.2 h hh_ne hh_pts hh_side
    have heq_key : Audit.A3801.ntLeadKey F k h = Audit.A3801.ntLeadKey F k g :=
      rk_leadKey_eq_of_side_lt_add_two F k h g s hh_side hmg.2.2.1 hge hlt_add
    obtain ⟨nh, hhn, hhEq⟩ := hh_side
    obtain ⟨ng, hgn, hgEq⟩ := hmg.2.2.1
    have hng_eq : nh = ng := by
      have hw : Audit.A3801.ntWeightKey k (s, nh) = Audit.A3801.ntWeightKey k (s, ng) :=
        hhEq.symm.trans (heq_key.trans hgEq)
      exact congrArg Prod.snd (Audit.A3801.ntWeightKey_injective k hw)
    subst ng
    let c := h (s, nh) / g (s, nh)
    have hc_ne : c ≠ 0 := div_ne_zero hhn hgn
    let h' := h - c • g
    have hh'_lt : Audit.A3801.ntLeadKey F k h' < Audit.A3801.ntLeadKey F k g := by
      rw [← heq_key]
      exact rk_cancel_lead_lt F k h g s nh hgn hhEq hgEq
    have hh'_pts : Audit.A3801.ntVanishesAt R F h' pts :=
      rk_vanishes_sub_smul R F h g c pts hh_pts hmg.2.1
    have hh'_P : Audit.A3801.ntBivEvaluate R F h' P.1 P.2 = 0 := hsmall h' hh'_pts hh'_lt
    rw [rk_eval_sub, rk_eval_smul, hh_P, zero_sub, neg_eq_zero] at hh'_P
    exact mul_ne_zero hc_ne hΔ hh'_P

private lemma rk_cmb_sideMinimal (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (pts : List (F × F)) (P : F × F)
    (g_o g_s : Audit.A3801.NtBivariate F) (s : Bool) (a b : F)
    (hmg : Audit.A3801.ntSideMinimal R F k g_s pts s)
    (ho_van : Audit.A3801.ntVanishesAt R F g_o pts)
    (hlt : Audit.A3801.ntLeadKey F k g_o < Audit.A3801.ntLeadKey F k g_s)
    (hb : b ≠ 0)
    (hcancel : a * Audit.A3801.ntBivEvaluate R F g_o P.1 P.2 +
      b * Audit.A3801.ntBivEvaluate R F g_s P.1 P.2 = 0) :
    Audit.A3801.ntSideMinimal R F k (a • g_o + b • g_s) (pts ++ [P]) s := by
  have hbg_lead : Audit.A3801.ntLeadSide F k (b • g_s) s := by
    obtain ⟨n, hn, hEq⟩ := hmg.2.2.1
    have hbn : (b • g_s) (s, n) ≠ 0 := by simp [hb, hn]
    have hle := rk_leadKey_smul_le F k b g_s
    have hge : Audit.A3801.ntLeadKey F k g_s ≤ Audit.A3801.ntLeadKey F k (b • g_s) := by
      rw [hEq]
      exact rk_le_leadKey_of_ne_zero F k (b • g_s) (s, n) hbn
    have hkey : Audit.A3801.ntLeadKey F k (b • g_s) = Audit.A3801.ntLeadKey F k g_s :=
      le_antisymm hle hge
    exact ⟨n, hbn, hkey.trans hEq⟩
  have hbg_key : Audit.A3801.ntLeadKey F k (b • g_s) = Audit.A3801.ntLeadKey F k g_s := by
    have hle := rk_leadKey_smul_le F k b g_s
    have hge : Audit.A3801.ntLeadKey F k g_s ≤ Audit.A3801.ntLeadKey F k (b • g_s) := by
      obtain ⟨n', hn', hEq''⟩ := hmg.2.2.1
      rw [hEq'']
      exact rk_le_leadKey_of_ne_zero F k (b • g_s) (s, n') (by simp [hb, hn'])
    exact le_antisymm hle hge
  have hlt' : Audit.A3801.ntLeadKey F k (a • g_o) < Audit.A3801.ntLeadKey F k (b • g_s) := by
    rw [hbg_key]
    exact (rk_leadKey_smul_le F k a g_o).trans_lt hlt
  obtain ⟨hne, hkey, hside⟩ := rk_lead_add_of_lt F k (a • g_o) (b • g_s) s hlt' hbg_lead
  refine ⟨hne, ?_, hside, ?_⟩
  · rw [rk_vanishes_append]
    refine ⟨rk_vanishes_add_smul R F g_o g_s a b pts ho_van hmg.2.1, ?_⟩
    rw [rk_eval_add, rk_eval_smul, rk_eval_smul]
    exact hcancel
  · intro h hh_ne hh_van hh_side hprec
    have hh_pts := ((rk_vanishes_append R F h pts P).mp hh_van).1
    apply hmg.2.2.2 h hh_ne hh_pts hh_side
    unfold Audit.A3801.ntPrecedes at hprec ⊢
    rwa [hkey, hbg_key] at hprec

private lemma rk_step_invariant (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] (k : ℕ) (pts : List (F × F)) (P : F × F)
    (st : Audit.A3801.NtBivariate F × Audit.A3801.NtBivariate F)
    (hP : P ∉ Submodule.span R {x | x ∈ pts})
    (hm₀ : Audit.A3801.ntSideMinimal R F k st.1 pts false)
    (hm₁ : Audit.A3801.ntSideMinimal R F k st.2 pts true) :
    let st' := Audit.A3801.ntInterpolationStep R F k st P
    Audit.A3801.ntSideMinimal R F k st'.1 (pts ++ [P]) false ∧
      Audit.A3801.ntSideMinimal R F k st'.2 (pts ++ [P]) true := by
  classical
  dsimp only [Audit.A3801.ntInterpolationStep]
  let Δ₀ := Audit.A3801.ntBivEvaluate R F st.1 P.1 P.2
  let Δ₁ := Audit.A3801.ntBivEvaluate R F st.2 P.1 P.2
  by_cases hΔ₀ : Δ₀ = 0
  · have hΔ₁ : Δ₁ ≠ 0 := by
      intro hΔ₁0
      obtain ⟨h, hh_pts, hh_P⟩ := rk_exists_separator R F pts P hP
      exact hh_P (rk_reduce_eval_zero R F k pts P st.1 st.2 hm₀ hm₁ true true
        (fun _ => hΔ₀) (fun _ => hΔ₁0) h hh_pts (by simp) (by simp))
    rw [ite_eq_left hΔ₀]
    refine ⟨⟨hm₀.1, (rk_vanishes_append R F st.1 pts P).mpr ⟨hm₀.2.1, hΔ₀⟩, hm₀.2.2.1, ?_⟩, ?_⟩
    · intro h hh_ne hh_van hh_side
      exact hm₀.2.2.2 h hh_ne ((rk_vanishes_append R F h pts P).mp hh_van).1 hh_side
    · exact rk_bump_sideMinimal R F k pts P st.2 true hm₁ hΔ₁ (fun f hfv hlt =>
        rk_reduce_eval_zero R F k pts P st.1 st.2 hm₀ hm₁ true false
          (fun _ => hΔ₀) (by simp) f hfv (by simp) (fun _ => hlt))
  · by_cases hΔ₁ : Δ₁ = 0
    · rw [ite_eq_right hΔ₀, ite_eq_left hΔ₁]
      refine ⟨?_, ⟨hm₁.1, (rk_vanishes_append R F st.2 pts P).mpr ⟨hm₁.2.1, hΔ₁⟩, hm₁.2.2.1, ?_⟩⟩
      · exact rk_bump_sideMinimal R F k pts P st.1 false hm₀ hΔ₀ (fun f hfv hlt =>
          rk_reduce_eval_zero R F k pts P st.1 st.2 hm₀ hm₁ false true
            (by simp) (fun _ => hΔ₁) f hfv (fun _ => hlt) (by simp))
      · intro h hh_ne hh_van hh_side
        exact hm₁.2.2.2 h hh_ne ((rk_vanishes_append R F h pts P).mp hh_van).1 hh_side
    · by_cases hdeg : Audit.A3801.ntWeightedDegree F k st.1 ≤
          Audit.A3801.ntWeightedDegree F k st.2
      · rw [ite_eq_right hΔ₀, ite_eq_right hΔ₁, ite_eq_left hdeg]
        have hlt : Audit.A3801.ntLeadKey F k st.1 < Audit.A3801.ntLeadKey F k st.2 :=
          (rk_wdeg_le_iff_leadKey_lt F k st.1 st.2 hm₀.2.2.1 hm₁.2.2.1).mp hdeg
        refine ⟨?_, ?_⟩
        · exact rk_bump_sideMinimal R F k pts P st.1 false hm₀ hΔ₀ (fun f hfv hltf =>
            rk_reduce_eval_zero R F k pts P st.1 st.2 hm₀ hm₁ false false
              (by simp) (by simp) f hfv (fun _ => hltf) (fun _ => hltf.trans hlt))
        · have hcmb : Δ₁ • st.1 - Δ₀ • st.2 = Δ₁ • st.1 + (-Δ₀) • st.2 := by
            rw [sub_eq_add_neg, neg_smul]
          rw [hcmb]
          exact rk_cmb_sideMinimal R F k pts P st.1 st.2 true Δ₁ (-Δ₀) hm₁ hm₀.2.1 hlt
            (neg_ne_zero.mpr hΔ₀) (by dsimp [Δ₀, Δ₁]; ring)
      · rw [ite_eq_right hΔ₀, ite_eq_right hΔ₁, ite_eq_right hdeg]
        have hnotlt : ¬ Audit.A3801.ntLeadKey F k st.1 < Audit.A3801.ntLeadKey F k st.2 :=
          fun h => hdeg ((rk_wdeg_le_iff_leadKey_lt F k st.1 st.2 hm₀.2.2.1 hm₁.2.2.1).mpr h)
        have hne_mod : Audit.A3801.ntLeadKey F k st.1 ≠ Audit.A3801.ntLeadKey F k st.2 := by
          intro hEq
          have m0 := rk_leadSide_mod F k st.1 false hm₀.2.2.1
          have m1 := rk_leadSide_mod F k st.2 true hm₁.2.2.1
          simp only [Bool.false_eq_true, ↓reduceIte] at m0 m1
          omega
        have hlt : Audit.A3801.ntLeadKey F k st.2 < Audit.A3801.ntLeadKey F k st.1 := by omega
        refine ⟨?_, ?_⟩
        · have hcmb : Δ₁ • st.1 - Δ₀ • st.2 = (-Δ₀) • st.2 + Δ₁ • st.1 := by
            rw [sub_eq_add_neg, neg_smul, add_comm]
          rw [hcmb]
          exact rk_cmb_sideMinimal R F k pts P st.2 st.1 false (-Δ₀) Δ₁ hm₀ hm₁.2.1 hlt
            hΔ₁ (by dsimp [Δ₀, Δ₁]; ring)
        · exact rk_bump_sideMinimal R F k pts P st.2 true hm₁ hΔ₁ (fun f hfv hltf =>
            rk_reduce_eval_zero R F k pts P st.1 st.2 hm₀ hm₁ false false
              (by simp) (by simp) f hfv (fun _ => hltf.trans hlt) (fun _ => hltf))

private lemma rk_base_sideMinimal (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (s : Bool) :
    Audit.A3801.ntSideMinimal R F k (Audit.A3801.ntByVariable F s) [] s := by
  have hne : Audit.A3801.ntByVariable F s ≠ 0 := by
    simp [Audit.A3801.ntByVariable]
  have hkey : Audit.A3801.ntLeadKey F k (Audit.A3801.ntByVariable F s) =
      Audit.A3801.ntWeightKey k (s, 0) := by
    simp [Audit.A3801.ntLeadKey, Audit.A3801.ntByVariable]
  have hside : Audit.A3801.ntLeadSide F k (Audit.A3801.ntByVariable F s) s :=
    ⟨0, by simp [Audit.A3801.ntByVariable], hkey⟩
  refine ⟨hne, by simp [Audit.A3801.ntVanishesAt], hside, ?_⟩
  intro q _ _ hqs hprec
  obtain ⟨n, _, hqEq⟩ := hqs
  unfold Audit.A3801.ntPrecedes at hprec
  rw [hqEq, hkey] at hprec
  cases s <;> simp [Audit.A3801.ntWeightKey] at hprec

private def rk_prefixIndep (R F : Type) [Field R] [Field F] [Algebra R F]
    (pts : List (F × F)) : Prop :=
  ∀ (l₁ l₂ : List (F × F)) (p : F × F), pts = l₁ ++ p :: l₂ →
    p ∉ Submodule.span R {x | x ∈ l₁}

private lemma rk_interpolate_of_prefixIndep (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] (k : ℕ) (pts : List (F × F)) (hind : rk_prefixIndep R F pts) :
    let st := Audit.A3801.ntInterpolationState R F k pts
    Audit.A3801.ntSideMinimal R F k st.1 pts false ∧
      Audit.A3801.ntSideMinimal R F k st.2 pts true := by
  induction pts using List.reverseRecOn with
  | nil =>
    exact ⟨rk_base_sideMinimal R F k false, rk_base_sideMinimal R F k true⟩
  | append_singleton l P ih =>
    have hind_l : rk_prefixIndep R F l := by
      intro l₁ l₂ p hp
      exact hind l₁ (l₂ ++ [P]) p (by simp [hp, List.append_assoc])
    have hP : P ∉ Submodule.span R {x | x ∈ l} := hind l [] P rfl
    obtain ⟨hm₀, hm₁⟩ := ih hind_l
    have hfold : Audit.A3801.ntInterpolationState R F k (l ++ [P]) =
        Audit.A3801.ntInterpolationStep R F k (Audit.A3801.ntInterpolationState R F k l) P := by
      simp [Audit.A3801.ntInterpolationState, List.foldl_append]
    rw [hfold]
    exact rk_step_invariant R F k l P _ hP hm₀ hm₁

theorem solution : Audit.A3801.claim_16 := by
  intro R F _ _ _ _ _ ℓ k r A basis _ _ _ hbasis
  let pts := List.ofFn (fun i => ((basis i).1.val, (basis i).2))
  let π : Audit.A3801.ntAmbient R F A →ₗ[R] (F × F) :=
    ((Audit.A3801.ntAlphaSpan R F A).subtype.comp (LinearMap.fst R _ _)).prod (LinearMap.snd R _ _)
  have hπ_inj : Function.Injective π := by
    intro u v h
    have h1 : u.1.val = v.1.val := by simpa [π] using congrArg Prod.fst h
    have h2 : u.2 = v.2 := by simpa [π] using congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  let v : Fin r → (F × F) := fun i => π (basis i)
  have hv_ind : LinearIndependent R v :=
    hbasis.map' π (LinearMap.ker_eq_bot.mpr hπ_inj)
  have hpts_eq : pts = List.ofFn v := rfl
  have hpref : rk_prefixIndep R F pts := by
    intro l₁ l₂ p hp
    have hlen : l₁.length < r := by
      have hL := congrArg List.length hp
      simp [pts] at hL
      omega
    let i : Fin r := ⟨l₁.length, hlen⟩
    have hv_list : List.ofFn v = l₁ ++ p :: l₂ := hpts_eq.symm.trans hp
    have hvi : v i = p := by
      have hget : (List.ofFn v)[l₁.length]'(by simp; exact hlen) = p := by
        simp [hv_list]
      exact (List.getElem_ofFn _).symm.trans hget
    have hsub : ({x | x ∈ l₁} : Set (F × F)) ⊆ v '' {j : Fin r | j ≠ i} := by
      intro x hx
      obtain ⟨k, hk_lt, hxk⟩ := List.getElem_of_mem hx
      let j : Fin r := ⟨k, hk_lt.trans hlen⟩
      have hji : j ≠ i := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp [j, i] at this
        omega
      refine ⟨j, hji, ?_⟩
      have hget : (List.ofFn v)[k]'(by simp; exact hk_lt.trans hlen) = x := by
        simp [hv_list, List.getElem_append_left hk_lt, hxk]
      exact (List.getElem_ofFn _).symm.trans hget
    intro hmem
    have hmem' : v i ∈ Submodule.span R (v '' {j : Fin r | j ≠ i}) := by
      rw [hvi]
      exact Submodule.span_mono hsub hmem
    exact (hv_ind.notMem_span_image (s := {j : Fin r | j ≠ i}) (by simp)) hmem'
  exact rk_interpolate_of_prefixIndep R F k pts hpref

end Sub.S8856
