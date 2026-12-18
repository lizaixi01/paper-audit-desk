import Mathlib
import Audit.A2741

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7380

open Polynomial
open Audit.A2741
open Module

variable {F : Type} [Field F] {n : ℕ}

lemma p1606_qWord_coeff (v : Fin n → F) (i : Fin n) : (qWord v).coeff i.val = v i := by
  rw [qWord, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [if_neg]
    intro h
    exact hji (Fin.ext h.symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma p1606_qWord_injective : Function.Injective (qWord (F := F) (n := n)) := by
  intro x y h
  funext i
  rw [← p1606_qWord_coeff x i, ← p1606_qWord_coeff y i, h]

lemma p1606_qWord_add (x y : Fin n → F) : qWord (x + y) = qWord x + qWord y := by
  simp only [qWord, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma p1606_qWord_smul (a : F) (x : Fin n → F) : qWord (a • x) = C a * qWord x := by
  rw [qWord, qWord, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

noncomputable def p1606_qWordLM : (Fin n → F) →ₗ[F] F[X] where
  toFun := qWord
  map_add' := p1606_qWord_add
  map_smul' := by
    intro a x
    rw [p1606_qWord_smul, smul_eq_C_mul]
    simp

lemma p1606_qWord_mem (x : Fin n → F) : qWord x ∈ degreeLT F n := by
  rw [mem_degreeLT]
  exact qWordDeg x

noncomputable def p1606_qWordEquiv : (Fin n → F) ≃ₗ[F] degreeLT F n :=
  LinearEquiv.ofBijective (p1606_qWordLM.codRestrict (degreeLT F n) p1606_qWord_mem)
    ⟨fun x y h => p1606_qWord_injective (Subtype.ext_iff.mp h),
     fun p => ⟨fun i => (p : F[X]).coeff i.val, by
       apply Subtype.ext
       exact qWordRecover (p : F[X]) (mem_degreeLT.mp p.2)⟩⟩

lemma p1606_qWordEquiv_coe (x : Fin n → F) :
    (degreeLT F n).subtype (p1606_qWordEquiv x) = qWord x := rfl

lemma p1606_finrank_degreeLT (m : ℕ) : finrank F (degreeLT F m) = m := by
  rw [LinearEquiv.finrank_eq (degreeLTEquiv F m)]
  simp

noncomputable def p1606_ideal (p : F[X]) : Submodule F (Fin n → F) :=
  Submodule.comap p1606_qWordLM (Submodule.restrictScalars F (Ideal.span {p}))

lemma p1606_mem_ideal (p : F[X]) (x : Fin n → F) :
    x ∈ p1606_ideal p ↔ p ∣ qWord x := by
  rw [p1606_ideal, Submodule.mem_comap]
  change qWord x ∈ Submodule.restrictScalars F (Ideal.span {p}) ↔ _
  rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]

noncomputable def p1606_mulP (p : F[X]) (m : ℕ) : degreeLT F m →ₗ[F] F[X] where
  toFun z := p * z
  map_add' x y := by simp [mul_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_C_mul]
    ring

lemma p1606_range_mulP (p : F[X]) (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) :
    LinearMap.range (p1606_mulP p (n - p.natDegree)) =
      Submodule.restrictScalars F (Ideal.span {p}) ⊓ degreeLT F n := by
  have hpn : p.natDegree + (n - p.natDegree) = n := Nat.add_sub_of_le hdeg
  ext r
  constructor
  · rintro ⟨z, rfl⟩
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right p (z : F[X])
    · rw [mem_degreeLT]
      change (p * (z : F[X])).degree < (n : WithBot ℕ)
      by_cases hz : (z : F[X]) = 0
      · rw [hz, mul_zero]
        exact WithBot.bot_lt_coe n
      · have hzn : ((z : F[X])).natDegree < n - p.natDegree :=
          (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.2)
        exact (natDegree_lt_iff_degree_lt (mul_ne_zero hp hz)).mp
          (by rw [natDegree_mul hp hz]; omega)
  · intro hr
    obtain ⟨hr1, hr2⟩ := Submodule.mem_inf.mp hr
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hr1
    rw [mem_degreeLT] at hr2
    obtain ⟨z, rfl⟩ := hr1
    refine ⟨⟨z, ?_⟩, rfl⟩
    rw [mem_degreeLT]
    by_cases hz : z = 0
    · rw [hz]
      exact WithBot.bot_lt_coe _
    · have hlt : (p * z).natDegree < n :=
        (natDegree_lt_iff_degree_lt (mul_ne_zero hp hz)).mpr hr2
      have hzdeg : z.natDegree < n - p.natDegree := by
        rw [natDegree_mul hp hz] at hlt
        omega
      exact (natDegree_lt_iff_degree_lt hz).mp hzdeg

lemma p1606_mulP_injective (p : F[X]) (hp : p ≠ 0) (m : ℕ) :
    Function.Injective (p1606_mulP p m) := by
  intro x y h
  have h' : p * ((x : F[X]) - (y : F[X])) = 0 := by
    rw [mul_sub, show p * (x : F[X]) = p * (y : F[X]) from h, sub_self]
  have h'' := (mul_eq_zero.mp h').resolve_left hp
  exact Subtype.ext (sub_eq_zero.mp h'')

lemma p1606_finrank_ideal (p : F[X]) (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) :
    finrank F (p1606_ideal (n := n) p) = n - p.natDegree := by
  have hmap : Submodule.map p1606_qWordEquiv.toLinearMap (p1606_ideal (n := n) p) =
      Submodule.comap (degreeLT F n).subtype (Submodule.restrictScalars F (Ideal.span {p})) := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap]
      change qWord x ∈ Submodule.restrictScalars F (Ideal.span {p})
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
      exact (p1606_mem_ideal p x).mp hx
    · intro hr
      rw [Submodule.mem_comap] at hr
      refine ⟨p1606_qWordEquiv.symm r, ?_, p1606_qWordEquiv.apply_symm_apply r⟩
      apply (p1606_mem_ideal p _).mpr
      have hcoe : qWord (p1606_qWordEquiv.symm r) = (degreeLT F n).subtype r := by
        rw [← p1606_qWordEquiv_coe, LinearEquiv.apply_symm_apply]
      rw [hcoe]
      rwa [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hr
  rw [← LinearEquiv.finrank_map_eq (p1606_qWordEquiv : (Fin n → F) ≃ₗ[F] degreeLT F n)
    (p1606_ideal p), hmap]
  rw [← Submodule.finrank_map_subtype_eq (degreeLT F n)
    (Submodule.comap (degreeLT F n).subtype (Submodule.restrictScalars F (Ideal.span {p})))]
  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm, ← p1606_range_mulP p hp hdeg,
    LinearMap.finrank_range_of_inj (p1606_mulP_injective p hp _), p1606_finrank_degreeLT]


lemma p1606_polyWord_eq (x : Fin n → F) : polyWord x = qWord x := rfl

lemma p1606_dual_one_eq (C : Code F n) : dual 1 C = qEuclid C := by
  ext v
  simp only [dual, qEuclid, qPerp, Set.mem_ofPred_eq, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq, pow_one, RingHom.id_apply]
  have hsum : ∀ w : Fin n → F, (∑ x, v x * w x) = (∑ x, w x * v x) :=
    fun w => Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro h w hw
    rw [← hsum w]
    exact h w hw
  · intro h y hy
    rw [hsum y]
    exact h y hy

lemma p1606_monic_X_pow_sub_one (hn : 0 < n) : (X ^ n - 1 : F[X]).Monic :=
  monic_X_pow_sub_one hn.ne'

lemma p1606_X_pow_sub_one_ne_zero (hn : 0 < n) : (X ^ n - 1 : F[X]) ≠ 0 :=
  (p1606_monic_X_pow_sub_one hn).ne_zero


lemma p1606_natDegree_X_pow_sub_one (hn : 0 < n) : (X ^ n - 1 : F[X]).natDegree = n := by
  simpa using natDegree_X_pow_sub_C (n := n) (a := (1 : F))

lemma p1606_degree_X_pow_sub_one (hn : 0 < n) : (X ^ n - 1 : F[X]).degree = n := by
  rw [degree_eq_natDegree (p1606_X_pow_sub_one_ne_zero hn), p1606_natDegree_X_pow_sub_one hn]

lemma p1606_reverse_Q (hn : 0 < n) : (X ^ n - 1 : F[X]).reverse = -(X ^ n - 1) := by
  rw [reverse, p1606_natDegree_X_pow_sub_one hn]
  have h : (X ^ n - 1 : F[X]) = X ^ n + C (-1) := by rw [map_neg, map_one, sub_eq_add_neg]
  rw [h, reflect_add, reflect_monomial, reflect_C, revAt_le (le_refl n)]
  simp only [Nat.sub_self, pow_zero, map_neg, map_one]
  ring

lemma p1606_reverse_mul {g h : F[X]} (hn : 0 < n) (hgh : g * h = (X ^ n - 1 : F[X])) :
    g.reverse * h.reverse = -(X ^ n - 1) := by
  rw [← reverse_mul_of_domain, hgh, p1606_reverse_Q hn]

lemma p1606_squarefree_Q (hchar : (n : F) ≠ 0) : Squarefree (X ^ n - 1 : F[X]) :=
  (X_pow_sub_one_separable_iff.mpr hchar).squarefree

lemma p1606_reverse_deg {g : F[X]} (h0 : g.coeff 0 ≠ 0) :
    g.reverse.natDegree = g.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]

lemma p1606_natCast_ne_zero [Fintype F] (hcop : Nat.Coprime n (Fintype.card F)) :
    (n : F) ≠ 0 := by
  obtain ⟨p, hchar, m, hpm, hcard⟩ := FiniteField.card' F
  haveI := hchar
  intro h0
  have hpn : p ∣ n := (CharP.cast_eq_zero_iff F p n).mp h0
  have hpq : p ∣ Fintype.card F := by
    rw [hcard]
    exact dvd_pow_self p m.pos.ne'
  have hg : p ∣ n.gcd (Fintype.card F) := Nat.dvd_gcd hpn hpq
  rw [hcop] at hg
  exact hpm.not_dvd_one hg

def p1606_selfRecip (g : F[X]) : Prop := ∃ c : F, c ≠ 0 ∧ g.reverse = C c * g

lemma p1606_selfRecip_iff {g : F[X]} (hg : g.Monic) (h0 : g.coeff 0 ≠ 0) :
    reciprocal g ↔ p1606_selfRecip g := by
  have he : g.eval 0 = g.coeff 0 := by
    rw [eval_eq_sum_range]
    have h := Finset.sum_eq_single (f := fun i => g.coeff i * 0 ^ i)
      (s := Finset.range (g.natDegree + 1)) 0
      (fun i _ hi => by simp [hi])
      (fun h => by simp at h)
    simpa using h
  have hane : g.eval 0 ≠ 0 := by rw [he]; exact h0
  constructor
  · rintro ⟨_, hgr⟩
    refine ⟨g.eval 0, hane, ?_⟩
    have hC : C (g.eval 0) * C (g.eval 0)⁻¹ = (1 : F[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hane, C_1]
    calc g.reverse = C (g.eval 0) * (C (g.eval 0)⁻¹ * g.reverse) := by
          rw [← mul_assoc, hC, one_mul]
      _ = C (g.eval 0) * g := by rw [← hgr]
  · rintro ⟨c, hc, hrev⟩
    have hc_eq : c = g.coeff 0 := by
      have hh := congrArg leadingCoeff hrev
      rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h0, leadingCoeff_mul,
        hg.leadingCoeff, leadingCoeff_C, mul_one] at hh
      exact hh.symm
    subst hc_eq
    refine ⟨?_, ?_⟩
    · rwa [he]
    · rw [he]
      have h2 : C (g.coeff 0)⁻¹ * C (g.coeff 0) = (1 : F[X]) := by
        rw [← C_mul, inv_mul_cancel₀ h0, C_1]
      rw [hrev, ← mul_assoc, h2, one_mul]


lemma p1606_X_pow_sub_mod (hn : 0 < n) (s : ℕ) :
    (X ^ n - 1 : F[X]) ∣ X ^ s - X ^ (s % n) := by
  have h : (X : F[X]) ^ s - X ^ (s % n) = X ^ (s % n) * ((X ^ n) ^ (s / n) - 1) := by
    rw [mul_sub, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [h]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one (X ^ n) (s / n)) _

lemma p1606_mod_X_pow (hn : 0 < n) (s : ℕ) :
    (X ^ s : F[X]) %ₘ (X ^ n - 1) = X ^ (s % n) := by
  have hQ : (X ^ n - 1 : F[X]).Monic := monic_X_pow_sub_one hn.ne'
  have h1 : X ^ (s % n) %ₘ (X ^ n - 1) = X ^ (s % n) :=
    modByMonic_eq_self_iff hQ |>.mpr (lt_of_le_of_lt (degree_X_pow_le _) (by
      rw [degree_eq_natDegree (p1606_X_pow_sub_one_ne_zero hn),
        p1606_natDegree_X_pow_sub_one hn]
      exact_mod_cast Nat.mod_lt _ hn))
  rw [← h1]
  exact modByMonic_eq_of_dvd_sub hQ (p1606_X_pow_sub_mod hn s)

lemma p1606_mod_eq_sum (p : F[X]) (hn : 0 < n) :
    p %ₘ (X ^ n - 1) = ∑ s ∈ p.support, C (p.coeff s) * X ^ (s % n) := by
  have hQ : (X ^ n - 1 : F[X]).Monic := monic_X_pow_sub_one hn.ne'
  have hdvd : (X ^ n - 1 : F[X]) ∣
      p - ∑ s ∈ p.support, C (p.coeff s) * X ^ (s % n) := by
    nth_rewrite 1 [← sum_C_mul_X_pow_eq p]
    rw [Polynomial.sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro s _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (p1606_X_pow_sub_mod hn s) _
  have hdeg : (∑ s ∈ p.support, C (p.coeff s) * X ^ (s % n) : F[X]).degree < (n : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro s _
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst h
      exact absurd (Nat.mod_lt s hn) (not_lt.mpr hm)
    · simp
  rw [modByMonic_eq_of_dvd_sub hQ hdvd,
    modByMonic_eq_self_iff hQ |>.mpr (by rw [p1606_degree_X_pow_sub_one hn]; exact hdeg)]

lemma p1606_coeff_mod_zero (p : F[X]) (hn : 0 < n) :
    (p %ₘ (X ^ n - 1)).coeff 0 =
      ∑ s ∈ p.support, if s % n = 0 then p.coeff s else 0 := by
  rw [p1606_mod_eq_sum p hn, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_C_mul, coeff_X_pow]
  by_cases h : s % n = 0
  · rw [if_pos h.symm, if_pos h, mul_one]
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

lemma p1606_mod_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (hn : 0 < n) :
    (∑ i ∈ s, f i) %ₘ (X ^ n - 1) = ∑ i ∈ s, f i %ₘ (X ^ n - 1) := by
  classical
  have hQ : (X ^ n - 1 : F[X]).Monic := monic_X_pow_sub_one hn.ne'
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, ih]

lemma p1606_C_mul_mod (hn : 0 < n) (c : F) (t : ℕ) :
    (C c * X ^ t : F[X]) %ₘ (X ^ n - 1) = C c * X ^ (t % n) := by
  have h := map_smul (modByMonicHom (X ^ n - 1 : F[X])) c (X ^ t)
  rw [modByMonicHom_apply, modByMonicHom_apply, p1606_mod_X_pow hn] at h
  rw [← smul_eq_C_mul]
  rw [show C c * X ^ (t % n) = c • X ^ (t % n) by rw [smul_eq_C_mul]]
  exact h

lemma p1606_cond (hn : 0 < n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + (n - 1) * b) % n = 0 ↔ a = b := by
  have hcast : ((a + (n - 1) * b : ℕ) : ZMod n) = 0 ↔ (a + (n - 1) * b) % n = 0 := by
    rw [show (0 : ZMod n) = ((0 : ℕ) : ZMod n) by simp, ZMod.natCast_eq_natCast_iff,
      Nat.modEq_zero_iff_dvd, Nat.dvd_iff_mod_eq_zero]
  have hsub : ((a + (n - 1) * b : ℕ) : ZMod n) = ((a : ℕ) : ZMod n) - ((b : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_mul]
    have h1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      simp
    rw [h1]
    ring
  rw [← hcast, hsub, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h => h.eq_of_lt_of_lt ha hb, fun h => h ▸ Nat.ModEq.refl _⟩

noncomputable def p1606_cj (n : ℕ) (p : F[X]) : F[X] := aeval (X ^ (n - 1)) p

lemma p1606_cj_mul (p r : F[X]) :
    p1606_cj n (p * r) = p1606_cj n p * p1606_cj n r := by
  rw [p1606_cj, p1606_cj, p1606_cj, map_mul]

lemma p1606_cj_qWord (y : Fin n → F) :
    p1606_cj n (qWord y) = ∑ b : Fin n, C (y b) * X ^ ((n - 1) * b.val) := by
  rw [p1606_cj, qWord, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq]
  rw [← pow_mul]

lemma p1606_dot (x y : Fin n → F) (hn : 0 < n) :
    (∑ i, x i * y i) = ((qWord x * p1606_cj n (qWord y)) %ₘ (X ^ n - 1)).coeff 0 := by
  have hexp : qWord x * p1606_cj n (qWord y) =
      ∑ a : Fin n, ∑ b : Fin n, C (x a * y b) * X ^ (a.val + (n - 1) * b.val) := by
    rw [p1606_cj_qWord, qWord, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_mul_mul_comm, ← C_mul, ← pow_add]
  rw [hexp]
  have hmod : (∑ a : Fin n, ∑ b : Fin n, C (x a * y b) * X ^ (a.val + (n - 1) * b.val)) %ₘ
      (X ^ n - 1) =
      ∑ a : Fin n, ∑ b : Fin n, C (x a * y b) * X ^ ((a.val + (n - 1) * b.val) % n) := by
    rw [p1606_mod_sum _ _ hn]
    apply Finset.sum_congr rfl
    intro a _
    rw [p1606_mod_sum _ _ hn]
    apply Finset.sum_congr rfl
    intro b _
    exact p1606_C_mul_mod hn _ _
  rw [hmod]
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single a]
  · rw [coeff_C_mul, coeff_X_pow, if_pos ?_, mul_one]
    rw [show a.val + (n - 1) * a.val = n * a.val by
      rw [Nat.sub_mul, one_mul]
      exact Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hn)]
    exact (Nat.mul_mod_right n a.val).symm
  · intro b _ hba
    rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
    intro hc
    exact hba (Fin.ext ((p1606_cond hn a.isLt b.isLt).mp hc.symm)).symm
  · intro h
    exact absurd (Finset.mem_univ a) h


lemma p1606_reverse_eq_sum {g : F[X]} :
    g.reverse = ∑ b ∈ g.support, C (g.coeff b) * X ^ (g.natDegree - b) := by
  ext i
  rw [coeff_reverse, finsetSum_coeff]
  by_cases hi : i ≤ g.natDegree
  · rw [revAt_le hi]
    rw [Finset.sum_eq_single (g.natDegree - i)]
    · rw [coeff_C_mul, coeff_X_pow, Nat.sub_sub_self hi, if_pos rfl, mul_one]
    · intro b hb hne
      rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      intro h
      have hb' := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hb)
      exact hne (by omega)
    · intro hmiss
      have hzero : g.coeff (g.natDegree - i) = 0 := by
        by_contra hc
        exact hmiss ((Polynomial.mem_support_iff).mpr hc)
      rw [coeff_C_mul, coeff_X_pow, hzero, zero_mul]
  · rw [revAt_eq_self_of_lt (by omega)]
    have hzero : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
    intro h
    have hb' := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hb)
    omega

lemma p1606_X_pow_mul_reverse {g : F[X]} (hg0 : g ≠ 0) (hdeg : g.natDegree ≤ n) :
    X ^ (n - g.natDegree) * g.reverse =
      ∑ b ∈ g.support, C (g.coeff b) * X ^ (n - b) := by
  rw [p1606_reverse_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hbdeg : b ≤ g.natDegree := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hb)
  have hexp : (n - g.natDegree) + (g.natDegree - b) = n - b := by omega
  rw [← mul_assoc, mul_comm (X ^ (n - g.natDegree)) (C (g.coeff b)), mul_assoc, ← pow_add, hexp]

lemma p1606_cj_sum (g : F[X]) :
    p1606_cj n g = ∑ b ∈ g.support, C (g.coeff b) * X ^ ((n - 1) * b) := by
  nth_rewrite 1 [← sum_C_mul_X_pow_eq g]
  rw [p1606_cj, Polynomial.sum, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq, ← pow_mul]


lemma p1606_exp_identity (hn : 0 < n) {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    (n - 1) * b = (n - b) + n * (b - 1) := by
  have h : (((n - 1) * b : ℕ) : ℤ) = (((n - b) + n * (b - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub hbn,
      Nat.cast_sub hb1]
    ring
  exact_mod_cast h

lemma p1606_Q_dvd_pow_sub (hn : 0 < n) {b : ℕ} (hbn : b < n) :
    (X ^ n - 1 : F[X]) ∣ X ^ ((n - 1) * b) - X ^ (n - b) := by
  rcases Nat.eq_zero_or_pos b with hb0 | hb1
  · subst hb0
    rw [Nat.mul_zero, Nat.sub_zero, pow_zero]
    rw [show (1 : F[X]) - X ^ n = -(X ^ n - 1) by ring]
    exact dvd_neg.mpr (dvd_refl _)
  · rw [p1606_exp_identity hn hb1 hbn.le, pow_add, pow_mul]
    have hfac : X ^ (n - b) * (X ^ n) ^ (b - 1) - X ^ (n - b)
        = X ^ (n - b) * ((X ^ n) ^ (b - 1) - (1 : F[X])) := by rw [mul_sub, mul_one]
    rw [hfac, mul_comm]
    exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one (x := (X ^ n : F[X])) (n := b - 1)) _

lemma p1606_Q_dvd_cj_sub {g : F[X]} (hn : 0 < n) (hg0 : g ≠ 0) (hdeg : g.natDegree < n) :
    (X ^ n - 1) ∣ p1606_cj n g - X ^ (n - g.natDegree) * g.reverse := by
  rw [p1606_cj_sum, p1606_X_pow_mul_reverse hg0 hdeg.le, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro b hb
  have hbdeg : b ≤ g.natDegree := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hb)
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (p1606_Q_dvd_pow_sub hn (lt_of_le_of_lt hbdeg hdeg)) _


lemma p1606_Q_dvd_hstar_cj {g h : F[X]} (hn : 0 < n) (hgh : g * h = X ^ n - 1)
    (hgdeg : g.natDegree < n) :
    (X ^ n - 1) ∣ h.reverse * p1606_cj n g := by
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (by rw [hgh]; exact p1606_X_pow_sub_one_ne_zero hn)
  have h1 : (X ^ n - 1) ∣ p1606_cj n g - X ^ (n - g.natDegree) * g.reverse :=
    p1606_Q_dvd_cj_sub hn hg0 hgdeg
  have h2 : g.reverse * h.reverse = -(X ^ n - 1) := p1606_reverse_mul hn hgh
  have hsplit : h.reverse * p1606_cj n g =
      X ^ (n - g.natDegree) * (h.reverse * g.reverse) +
        h.reverse * (p1606_cj n g - X ^ (n - g.natDegree) * g.reverse) := by ring
  rw [hsplit, mul_comm h.reverse g.reverse, h2]
  apply dvd_add
  · rw [mul_comm]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _
  · rw [mul_comm]
    exact dvd_mul_of_dvd_left h1 _

lemma p1606_ideal_le_dual {g h : F[X]} (hn : 0 < n) (hgh : g * h = X ^ n - 1)
    (hgdeg : g.natDegree < n) :
    p1606_ideal (n := n) h.reverse ≤ qEuclid (p1606_ideal (n := n) g) := by
  intro x hx y hy
  rw [p1606_mem_ideal] at hx hy
  have hQ : (X ^ n - 1 : F[X]).Monic := monic_X_pow_sub_one hn.ne'
  have hsum : (∑ i, y i * x i) = ∑ i, x i * y i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [RingHom.id_apply] at hsum ⊢
  rw [hsum, p1606_dot x y hn]
  have hdiv : (X ^ n - 1) ∣ qWord x * p1606_cj n (qWord y) := by
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    rw [hz, hw, p1606_cj_mul]
    calc (X ^ n - 1) ∣ (h.reverse * p1606_cj n g) * (z * p1606_cj n w) :=
          dvd_mul_of_dvd_left (p1606_Q_dvd_hstar_cj hn hgh hgdeg) _
      _ = h.reverse * z * (p1606_cj n g * p1606_cj n w) := by ring
  rw [show qWord x * p1606_cj n (qWord y) %ₘ (X ^ n - 1) = 0 by
    rw [modByMonic_eq_zero_iff_dvd hQ]
    exact hdiv]
  simp



lemma p1606_gcd_natDegree_zero_of_selfRecip [DecidableEq F] {g h : F[X]} (hn : 0 < n)
    (hgh : g * h = (X ^ n - 1 : F[X])) (hsf : Squarefree (X ^ n - 1 : F[X]))
    (hsr : p1606_selfRecip g) :
    (EuclideanDomain.gcd g h.reverse).natDegree = 0 := by
  let p := EuclideanDomain.gcd g h.reverse
  obtain ⟨c, hc, hrev⟩ := hsr
  have hgg : g ∣ g.reverse := by
    rw [hrev]
    exact dvd_mul_left _ _
  have hpg : p ∣ g.reverse := (EuclideanDomain.gcd_dvd_left g h.reverse).trans hgg
  have hph : p ∣ h.reverse := EuclideanDomain.gcd_dvd_right g h.reverse
  have hsq : p * p ∣ (X ^ n - 1 : F[X]) := by
    have h1 : p * p ∣ g.reverse * h.reverse := mul_dvd_mul hpg hph
    rw [p1606_reverse_mul hn hgh] at h1
    exact dvd_neg.mp h1
  exact natDegree_eq_zero_of_isUnit (hsf _ hsq)

lemma p1606_selfRecip_of_gcd_natDegree_zero [DecidableEq F] {g h : F[X]} (hn : 0 < n)
    (hg : g ≠ 0) (hgrev : g.reverse ≠ 0) (hgh : g * h = (X ^ n - 1 : F[X]))
    (hdeg : (EuclideanDomain.gcd g h.reverse).natDegree = 0) : p1606_selfRecip g := by
  let p := EuclideanDomain.gcd g h.reverse
  have hgcd0 : p ≠ 0 := by
    intro h0
    have h1 := EuclideanDomain.gcd_dvd_left g h.reverse
    rw [show EuclideanDomain.gcd g h.reverse = 0 from h0] at h1
    exact hg (zero_dvd_iff.mp h1)
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    exact hgcd0 (by rw [hC, h0, map_zero])
  obtain ⟨u, hu⟩ : IsUnit p := by
    rw [hC]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcop : IsCoprime g h.reverse := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab g h.reverse
    rw [show (EuclideanDomain.gcd g h.reverse : F[X]) = (u : F[X]) from hu.symm] at hbez
    refine ⟨↑u⁻¹ * EuclideanDomain.gcdA g h.reverse,
      ↑u⁻¹ * EuclideanDomain.gcdB g h.reverse, ?_⟩
    rw [show ↑u⁻¹ * EuclideanDomain.gcdA g h.reverse * g +
        ↑u⁻¹ * EuclideanDomain.gcdB g h.reverse * h.reverse
      = (g * EuclideanDomain.gcdA g h.reverse + h.reverse * EuclideanDomain.gcdB g h.reverse)
        * ↑u⁻¹ by ring, ← hbez]
    rw [Units.mul_inv]
  have hgdvd : g ∣ g.reverse := by
    apply hcop.dvd_of_dvd_mul_right
    rw [p1606_reverse_mul hn hgh]
    exact dvd_neg.mpr (hgh ▸ dvd_mul_right g h)
  obtain ⟨v, hv⟩ := hgdvd
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hv
    exact hgrev hv
  have hdegv : v.natDegree = 0 := by
    have h1 : (g * v).natDegree = g.natDegree + v.natDegree := natDegree_mul hg hv0
    rw [← hv] at h1
    have h2 : g.reverse.natDegree ≤ g.natDegree := reverse_natDegree_le g
    omega
  refine ⟨v.coeff 0, ?_, ?_⟩
  · rintro h0
    exact hv0 (by rw [eq_C_of_natDegree_eq_zero hdegv, h0, map_zero])
  · calc g.reverse = g * v := hv
      _ = g * C (v.coeff 0) := by nth_rewrite 1 [eq_C_of_natDegree_eq_zero hdegv]; rfl
      _ = C (v.coeff 0) * g := mul_comm _ _



theorem solution : Audit.A2741.claim_23 := by
  intro q n k d F _ _ hal hcop C g hlin hcyc hgen
  classical
  obtain ⟨hmono, hdvd, hmem⟩ := hgen
  have hn : 0 < n := lt_of_lt_of_le hlin.1.1 hlin.1.2.1
  have hk : 0 < k := hlin.1.1
  have hkn : k ≤ n := hlin.1.2.1
  have hdim : finrank F C = k := hlin.1.2.2
  have hg0 : g ≠ 0 := hmono.ne_zero
  have hQ0 : (X ^ n - 1 : F[X]) ≠ 0 := p1606_X_pow_sub_one_ne_zero hn
  have hcop' : Nat.Coprime n (Fintype.card F) := by rw [hal.2]; exact hcop
  have hCeq : C = p1606_ideal (n := n) g := by
    ext x
    rw [p1606_mem_ideal]
    exact hmem x
  have hgdeg_le : g.natDegree ≤ n := by
    have h2 := natDegree_le_of_dvd hdvd hQ0
    rwa [p1606_natDegree_X_pow_sub_one hn] at h2
  have hdegg : g.natDegree = n - k := by
    have h1 := p1606_finrank_ideal (n := n) g hg0 hgdeg_le
    have hdim' : finrank F (p1606_ideal (n := n) g) = k := by rw [← hCeq]; exact hdim
    omega
  rcases eq_or_lt_of_le hkn with hkn' | hkn'
  · have htop : C = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim, hkn']
      simp
    have hg1 : g = 1 := by
      have h0 : g.natDegree = 0 := by omega
      exact (hmono.natDegree_eq_zero).mp h0
    refine ⟨?_, ?_⟩
    · intro _
      subst hg1
      refine ⟨by simp, ?_⟩
      rw [show (1 : F[X]) = Polynomial.C (1 : F) by simp, reverse_C]
      simp
    · intro _
      rw [LCD, htop]
      have hdual : dual 1 (⊤ : Code F n) = ⊥ := by
        rw [p1606_dual_one_eq, eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        funext i
        have h1 := hv (Pi.single i 1) Submodule.mem_top
        rw [Finset.sum_eq_single i] at h1
        · simpa using h1
        · intro j _ hj
          simp only [RingHom.id_apply]
          have hs : (Pi.single i (1 : F) : Fin n → F) j = 0 := by
            rw [Pi.single_apply]
            simp [hj]
          rw [hs, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hdual, top_inf_eq]
  · have hkl : k < n := hkn'
    have hgdeg : g.natDegree < n := by rw [hdegg]; exact Nat.sub_lt hn hk
    have hgcoeff : g.coeff 0 ≠ 0 := by
      intro h0
      have hX : X ∣ g := X_dvd_iff.mpr h0
      have h2 : X ∣ (X ^ n - 1 : F[X]) := by
        obtain ⟨t, ht⟩ := hdvd
        rw [ht]
        exact dvd_mul_of_dvd_left hX t
      rw [X_dvd_iff] at h2
      have h3 : (X ^ n - 1 : F[X]).coeff 0 = -1 := by
        rw [coeff_sub, coeff_X_pow, coeff_one, if_neg (by omega : ¬ 0 = n), if_pos rfl]
        ring
      rw [h3] at h2
      exact one_ne_zero (neg_eq_zero.mp h2)
    let h : F[X] := (X ^ n - 1) / g
    have hgh : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg0 hdvd
    have hh0 : h ≠ 0 := by
      intro hh0
      rw [hh0, mul_zero] at hgh
      exact hQ0 hgh.symm
    have hdegh : h.natDegree = k := by
      have hmul : (g * h).natDegree = g.natDegree + h.natDegree := natDegree_mul hg0 hh0
      rw [hgh, p1606_natDegree_X_pow_sub_one hn] at hmul
      omega
    have hhdvd : h ∣ (X ^ n - 1 : F[X]) := ⟨g, by rw [mul_comm, hgh]⟩
    have hhcoeff : h.coeff 0 ≠ 0 := by
      intro h0
      have hX : X ∣ h := X_dvd_iff.mpr h0
      have h2 : X ∣ (X ^ n - 1 : F[X]) := hX.trans hhdvd
      rw [X_dvd_iff] at h2
      have h3 : (X ^ n - 1 : F[X]).coeff 0 = -1 := by
        rw [coeff_sub, coeff_X_pow, coeff_one, if_neg (by omega : ¬ 0 = n), if_pos rfl]
        ring
      rw [h3] at h2
      exact one_ne_zero (neg_eq_zero.mp h2)
    have hrev0 : h.reverse ≠ 0 := by
      intro h0
      exact hh0 (reverse_eq_zero.mp h0)
    have hgrev0 : g.reverse ≠ 0 := by
      intro h0
      exact hg0 (reverse_eq_zero.mp h0)
    have hdual : qEuclid C = p1606_ideal (n := n) h.reverse := by
      rw [hCeq]
      have hle := p1606_ideal_le_dual hn hgh hgdeg
      have hfr : finrank F (p1606_ideal (n := n) h.reverse) =
          finrank F (qEuclid (p1606_ideal (n := n) g)) := by
        rw [p1606_finrank_ideal (n := n) h.reverse hrev0 (by
              rw [p1606_reverse_deg hhcoeff, hdegh]
              exact hkn),
          p1606_reverse_deg hhcoeff, hdegh]
        have h1 := qEuclidDim (p1606_ideal (n := n) g)
        rw [p1606_finrank_ideal (n := n) g hg0 hgdeg_le] at h1
        omega
      exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
    have hlcm0 : EuclideanDomain.lcm g h.reverse ≠ 0 := by
      intro h0
      have h1 : EuclideanDomain.lcm g h.reverse ∣ g * h.reverse :=
        EuclideanDomain.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
      rw [h0] at h1
      exact mul_ne_zero hg0 hrev0 (zero_dvd_iff.mp h1)
    have hlcmdeg : (EuclideanDomain.lcm g h.reverse).natDegree ≤ n := by
      have h1 : EuclideanDomain.lcm g h.reverse ∣ g * h.reverse :=
        EuclideanDomain.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
      have h2 : (g * h.reverse) ≠ 0 := mul_ne_zero hg0 hrev0
      have h3 := natDegree_le_of_dvd h1 h2
      rw [natDegree_mul hg0 hrev0, hdegg, p1606_reverse_deg hhcoeff, hdegh] at h3
      omega
    have hinter : C ⊓ dual 1 C = p1606_ideal (n := n) (EuclideanDomain.lcm g h.reverse) := by
      rw [p1606_dual_one_eq, hdual, hCeq]
      ext x
      rw [Submodule.mem_inf, p1606_mem_ideal, p1606_mem_ideal, p1606_mem_ideal,
        EuclideanDomain.lcm_dvd_iff]
    have hfin : (C ⊓ dual 1 C = ⊥) ↔ (EuclideanDomain.lcm g h.reverse).natDegree = n := by
      rw [hinter]
      constructor
      · intro hbot
        have h1 := p1606_finrank_ideal (n := n) (EuclideanDomain.lcm g h.reverse) hlcm0 hlcmdeg
        rw [hbot, finrank_bot] at h1
        omega
      · intro hnd
        have h1 := p1606_finrank_ideal (n := n) (EuclideanDomain.lcm g h.reverse) hlcm0 hlcmdeg
        rw [hnd, Nat.sub_self] at h1
        exact Submodule.finrank_eq_zero.mp h1
    have hgcd0 : EuclideanDomain.gcd g h.reverse ≠ 0 := by
      intro h0
      have h1 := EuclideanDomain.gcd_dvd_left g h.reverse
      rw [h0] at h1
      exact hg0 (zero_dvd_iff.mp h1)
    have hgl : (EuclideanDomain.gcd g h.reverse).natDegree +
        (EuclideanDomain.lcm g h.reverse).natDegree = n := by
      have h1 : EuclideanDomain.gcd g h.reverse * EuclideanDomain.lcm g h.reverse = g * h.reverse :=
        EuclideanDomain.gcd_mul_lcm g h.reverse
      have h2 := congrArg natDegree h1
      rw [natDegree_mul hgcd0 hlcm0, natDegree_mul hg0 hrev0,
        hdegg, p1606_reverse_deg hhcoeff, hdegh] at h2
      omega
    have hrecip : reciprocal g ↔ (EuclideanDomain.gcd g h.reverse).natDegree = 0 := by
      rw [p1606_selfRecip_iff hmono hgcoeff]
      exact ⟨p1606_gcd_natDegree_zero_of_selfRecip hn hgh
          (p1606_squarefree_Q (p1606_natCast_ne_zero hcop')),
        p1606_selfRecip_of_gcd_natDegree_zero hn hg0 hgrev0 hgh⟩
    have hiff1 : (EuclideanDomain.lcm g h.reverse).natDegree = n →
        (EuclideanDomain.gcd g h.reverse).natDegree = 0 := by omega
    have hiff2 : (EuclideanDomain.gcd g h.reverse).natDegree = 0 →
        (EuclideanDomain.lcm g h.reverse).natDegree = n := by omega
    rw [LCD, hfin]
    exact ⟨fun h1 => hrecip.mpr (hiff1 h1), fun h1 => hiff2 (hrecip.mp h1)⟩

end Sub.S7380
