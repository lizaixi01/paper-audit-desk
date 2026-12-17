import Mathlib
import Audit.A4197
import Audit.A4197s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6230

noncomputable def mkModXn (n p : ℕ) :
    Polynomial (ZMod p) →+* Polynomial (ZMod p) ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod p))) :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod p))))

lemma mkModXn_X_pow_eq_one (n p : ℕ) :
    mkModXn n p (Polynomial.X ^ n) = 1 := by
  have hmem : (Polynomial.X ^ n - 1 : Polynomial (ZMod p)) ∈
      Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod p))) :=
    Ideal.subset_span (Set.mem_singleton _)
  have hzero : mkModXn n p (Polynomial.X ^ n - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_one, sub_eq_zero] at hzero
  exact hzero

lemma mkModXn_X_pow_mod (n p : ℕ) (k : ℕ) :
    mkModXn n p (Polynomial.X ^ k) = mkModXn n p (Polynomial.X ^ (k % n)) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, map_mul, map_pow, mkModXn_X_pow_eq_one, one_pow, one_mul]

lemma mkModXn_vecToPoly_cycConv {n p : ℕ} [NeZero n] (q g : Fin n → ZMod p) :
    mkModXn n p (Audit.A4197s11.vecToPoly (Audit.A4197.cycConv q g)) =
      mkModXn n p (Audit.A4197s11.vecToPoly q) * mkModXn n p (Audit.A4197s11.vecToPoly g) := by
  have hn : 0 < n := NeZero.pos n
  have hmon : ∀ (k : ℕ) (a : ZMod p),
      mkModXn n p (Polynomial.monomial k a) =
        mkModXn n p (Polynomial.C a) * mkModXn n p (Polynomial.X ^ (k % n)) := by
    intro k a
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mkModXn_X_pow_mod]
  unfold Audit.A4197s11.vecToPoly Audit.A4197.cycConv
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, hmon, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_bij (fun (i : Fin n) _ => ⟨(i.val + n - j.val) % n, Nat.mod_lt _ hn⟩)
    ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ heq
    have hval : (i₁.val + n - j.val) % n = (i₂.val + n - j.val) % n := congrArg Fin.val heq
    have h1 : i₁.val + n - j.val + j.val = i₁.val + n := Nat.sub_add_cancel (by omega)
    have h2 : i₂.val + n - j.val + j.val = i₂.val + n := Nat.sub_add_cancel (by omega)
    have hmod : (i₁.val + n) % n = (i₂.val + n) % n := by
      rw [← h1, ← h2, Nat.add_mod, hval, ← Nat.add_mod]
    rw [Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact Fin.ext hmod
  · intro k _
    refine ⟨⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    have hsum : ((j.val + k.val) % n + n - j.val) % n = k.val := by
      have h1 : (j.val + k.val) % n + n - j.val + j.val = (j.val + k.val) % n + n :=
        Nat.sub_add_cancel (by omega)
      have h2 : ((j.val + k.val) % n + n - j.val + j.val) % n = (j.val + k.val) % n := by
        rw [h1, Nat.add_mod_right, Nat.mod_mod]
      have h3 : ((j.val + k.val) % n + n - j.val) % n =
          ((j.val + k.val) % n + n - j.val + j.val + (n - j.val)) % n := by
        have hlt : j.val < n := j.isLt
        have heq1 : (j.val + k.val) % n + n - j.val + j.val + (n - j.val) =
            (j.val + k.val) % n + n - j.val + n := by omega
        rw [heq1, Nat.add_mod_right]
      rw [h3, Nat.add_mod, h2, ← Nat.add_mod]
      have hlt : j.val < n := j.isLt
      have heq2 : j.val + k.val + (n - j.val) = k.val + n := by omega
      rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    exact hsum
  · intro i _
    dsimp only
    have hexp : mkModXn n p (Polynomial.X ^ (i.val % n)) =
        mkModXn n p (Polynomial.X ^ (j.val % n)) *
          mkModXn n p (Polynomial.X ^ ((i.val + n - j.val) % n)) := by
      symm
      rw [← map_mul, ← pow_add, mkModXn_X_pow_mod]
      congr 2
      have hlt : j.val < n := j.isLt
      have hlti : i.val < n := i.isLt
      have h1 : (j.val % n + (i.val + n - j.val) % n) % n = (j.val + (i.val + n - j.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : j.val + (i.val + n - j.val) = i.val + n := by omega
      rw [h2, Nat.add_mod_right]
    rw [map_mul, map_mul, hexp, Nat.mod_mod]
    ring

lemma mkModXn_vecToPoly_cycPow {n p : ℕ} [NeZero n] (g : Fin n → ZMod p) (k : ℕ) :
    mkModXn n p (Audit.A4197s11.vecToPoly (Audit.A4197.cycPow g k)) =
      (mkModXn n p (Audit.A4197s11.vecToPoly g)) ^ k := by
  induction k with
  | zero =>
    have hn : 0 < n := NeZero.pos n
    unfold Audit.A4197s11.vecToPoly Audit.A4197.cycPow
    rw [pow_zero]
    have hsum : (∑ i : Fin n, Polynomial.monomial i.val (if i.val = 0 then (1 : ZMod p) else 0)) = 1 := by
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, map_one]
  | succ k ih =>
    rw [Audit.A4197.cycPow, mkModXn_vecToPoly_cycConv, ih, pow_succ]

lemma vecToPoly_vecXSub {n p : ℕ} (hn : 2 ≤ n) (a : ZMod p) :
    Audit.A4197s11.vecToPoly (Audit.A4197.vecXSub (n := n) a) = Polynomial.X - Polynomial.C a := by
  unfold Audit.A4197s11.vecToPoly Audit.A4197.vecXSub
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    simp only [i0, i1, ite_true, Nat.one_ne_zero, ite_false]
    rw [Polynomial.monomial_zero_left, map_neg, Polynomial.monomial_one_one_eq_X, sub_eq_neg_add]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
    simp [h0, h1]

lemma mkModXn_vecToPoly_gen3p {p : ℕ} (hp : p.Prime) [NeZero (3 * p)]
    (r₁ r₂ r₃ : ℕ) (ω : ZMod p) :
    mkModXn (3 * p) p (Audit.A4197s11.vecToPoly (Audit.A4197.gen3p (n := 3 * p) r₁ r₂ r₃ ω)) =
      mkModXn (3 * p) p (Audit.A4197s11.genPoly3p p ω r₁ r₂ r₃) := by
  have hn2 : 2 ≤ 3 * p := by have := hp.two_le; omega
  unfold Audit.A4197.gen3p Audit.A4197s11.genPoly3p
  rw [mkModXn_vecToPoly_cycConv, mkModXn_vecToPoly_cycConv,
    mkModXn_vecToPoly_cycPow, mkModXn_vecToPoly_cycPow, mkModXn_vecToPoly_cycPow,
    vecToPoly_vecXSub hn2, vecToPoly_vecXSub hn2, vecToPoly_vecXSub hn2]
  simp only [map_mul, map_pow]

lemma vecToPoly_coeff {n p : ℕ} (c : Fin n → ZMod p) (k : ℕ) :
    (Audit.A4197s11.vecToPoly c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  unfold Audit.A4197s11.vecToPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases h : k < n
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨k, h⟩ : Fin n)]
    · simp [Polynomial.coeff_monomial]
    · intro i _ hi
      have hne : i.val ≠ k := fun heq => hi (Fin.ext heq)
      simp [Polynomial.coeff_monomial, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hne : i.val ≠ k := fun heq => h (heq ▸ i.isLt)
    simp [Polynomial.coeff_monomial, hne]

lemma vecToPoly_eq_of_mkModXn_eq {n p : ℕ} (hp : p.Prime) (hn : 0 < n)
    {c₁ c₂ : Fin n → ZMod p}
    (heq : mkModXn n p (Audit.A4197s11.vecToPoly c₁) = mkModXn n p (Audit.A4197s11.vecToPoly c₂)) :
    c₁ = c₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : Audit.A4197s11.vecToPoly c₁ - Audit.A4197s11.vecToPoly c₂ ∈
      Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod p))) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mkModXn n p (Audit.A4197s11.vecToPoly c₁ - Audit.A4197s11.vecToPoly c₂) = 0
    rw [map_sub, heq, sub_self]
  rw [Ideal.mem_span_singleton] at hsub
  have hmonic : (Polynomial.X ^ n - 1 : Polynomial (ZMod p)).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn)
  have hdeg_mod : (Polynomial.X ^ n - 1 : Polynomial (ZMod p)).natDegree = n := by
    rw [← map_one (Polynomial.C : ZMod p →+* Polynomial (ZMod p))]
    exact Polynomial.natDegree_X_pow_sub_C (1 : ZMod p)
  have hzero : Audit.A4197s11.vecToPoly c₁ - Audit.A4197s11.vecToPoly c₂ = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ := hsub
    have hqne : q ≠ 0 := by
      intro hq0; subst hq0; simp at hq; exact hne hq
    have hdeg_ge : n ≤ (Audit.A4197s11.vecToPoly c₁ - Audit.A4197s11.vecToPoly c₂).natDegree := by
      rw [hq, hmonic.natDegree_mul' hqne, hdeg_mod]
      exact Nat.le_add_right _ _
    have hcoeff0 : (Audit.A4197s11.vecToPoly c₁ - Audit.A4197s11.vecToPoly c₂).coeff
        (Audit.A4197s11.vecToPoly c₁ - Audit.A4197s11.vecToPoly c₂).natDegree = 0 := by
      rw [Polynomial.coeff_sub, vecToPoly_coeff, vecToPoly_coeff]
      have hnotlt : ¬ (Audit.A4197s11.vecToPoly c₁ - Audit.A4197s11.vecToPoly c₂).natDegree < n := by omega
      simp [hnotlt]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hcoeff0
  ext i
  have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff i.val) hzero
  rw [Polynomial.coeff_sub, Polynomial.coeff_zero, vecToPoly_coeff, vecToPoly_coeff,
    dite_eq_left i.isLt, dite_eq_left i.isLt, sub_eq_zero] at hc
  exact hc

lemma exists_vecToPoly_mkModXn_eq {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (f : Polynomial (ZMod p)) :
    ∃ q : Fin n → ZMod p, mkModXn n p (Audit.A4197s11.vecToPoly q) = mkModXn n p f := by
  have : Fact p.Prime := ⟨hp⟩
  let m : Polynomial (ZMod p) := Polynomial.X ^ n - 1
  have hmonic : m.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn)
  have hdeg : m.natDegree = n := by
    show (Polynomial.X ^ n - 1 : Polynomial (ZMod p)).natDegree = n
    rw [← map_one (Polynomial.C : ZMod p →+* Polynomial (ZMod p))]
    exact Polynomial.natDegree_X_pow_sub_C (1 : ZMod p)
  let r : Polynomial (ZMod p) := f %ₘ m
  refine ⟨fun i => r.coeff i.val, ?_⟩
  have hreq : Audit.A4197s11.vecToPoly (fun i : Fin n => r.coeff i.val) = r := by
    ext k
    rw [vecToPoly_coeff]
    by_cases hk : k < n
    · simp [hk]
    · simp only [dite_eq_right hk]
      symm
      by_cases hr0 : r = 0
      · simp [hr0]
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        have hlt : r.degree < m.degree := Polynomial.degree_modByMonic_lt f hmonic
        rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg] at hlt
        exact lt_of_lt_of_le hlt (Nat.cast_le.mpr (by omega))
  rw [hreq]
  have hdiv : r + m * (f /ₘ m) = f := Polynomial.modByMonic_add_div f m
  have hm0 : mkModXn n p m = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  calc mkModXn n p r
      = mkModXn n p r + mkModXn n p m * mkModXn n p (f /ₘ m) := by rw [hm0, zero_mul, add_zero]
    _ = mkModXn n p (r + m * (f /ₘ m)) := by rw [map_add, map_mul]
    _ = mkModXn n p f := by rw [hdiv]

lemma codeOf_gen3p_eq_code3p {p : ℕ} (hp : p.Prime) [NeZero (3 * p)]
    (ω : ZMod p) (r₁ r₂ r₃ : ℕ) :
    Audit.A4197.codeOf (Audit.A4197.gen3p (n := 3 * p) r₁ r₂ r₃ ω) =
      Audit.A4197s11.code3p p ω r₁ r₂ r₃ := by
  have hn : 0 < 3 * p := NeZero.pos (3 * p)
  ext c
  constructor
  · rintro ⟨q, rfl⟩
    have hmk : mkModXn (3 * p) p (Audit.A4197s11.vecToPoly (Audit.A4197.cycConv q (Audit.A4197.gen3p (n := 3 * p) r₁ r₂ r₃ ω))) =
        mkModXn (3 * p) p (Audit.A4197s11.vecToPoly q * Audit.A4197s11.genPoly3p p ω r₁ r₂ r₃) := by
      rw [mkModXn_vecToPoly_cycConv, mkModXn_vecToPoly_gen3p hp, map_mul]
    have hmem : Audit.A4197s11.vecToPoly (Audit.A4197.cycConv q (Audit.A4197.gen3p (n := 3 * p) r₁ r₂ r₃ ω)) -
        Audit.A4197s11.vecToPoly q * Audit.A4197s11.genPoly3p p ω r₁ r₂ r₃ ∈
        Ideal.span ({Polynomial.X ^ (3 * p) - 1} : Set (Polynomial (ZMod p))) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkModXn (3 * p) p _ = 0
      rw [map_sub, hmk, sub_self]
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨h, hh⟩ := hmem
    refine ⟨Audit.A4197s11.vecToPoly q, h, ?_⟩
    rw [mul_comm (Polynomial.X ^ (3 * p) - 1) h] at hh
    exact eq_add_of_sub_eq' hh
  · rintro ⟨q, h, hpoly⟩
    obtain ⟨qv, hqv⟩ := exists_vecToPoly_mkModXn_eq hp hn q
    refine ⟨qv, ?_⟩
    apply vecToPoly_eq_of_mkModXn_eq hp hn
    rw [mkModXn_vecToPoly_cycConv, mkModXn_vecToPoly_gen3p hp, hqv, hpoly, map_add, map_mul, map_mul]
    have hm0 : mkModXn (3 * p) p (Polynomial.X ^ (3 * p) - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hm0, mul_zero, add_zero]

lemma code3p_zero_mem (p : ℕ) (ω : ZMod p) (r₁ r₂ r₃ : ℕ) :
    (0 : Fin (3 * p) → ZMod p) ∈ Audit.A4197s11.code3p p ω r₁ r₂ r₃ := by
  refine ⟨0, 0, ?_⟩
  simp [Audit.A4197s11.vecToPoly]

lemma code3p_sub_mem (p : ℕ) (ω : ZMod p) (r₁ r₂ r₃ : ℕ)
    {x y : Fin (3 * p) → ZMod p}
    (hx : x ∈ Audit.A4197s11.code3p p ω r₁ r₂ r₃)
    (hy : y ∈ Audit.A4197s11.code3p p ω r₁ r₂ r₃) :
    x - y ∈ Audit.A4197s11.code3p p ω r₁ r₂ r₃ := by
  obtain ⟨q₁, h₁, hx1⟩ := hx
  obtain ⟨q₂, h₂, hy1⟩ := hy
  refine ⟨q₁ - q₂, h₁ - h₂, ?_⟩
  have hsub : Audit.A4197s11.vecToPoly (x - y) =
      Audit.A4197s11.vecToPoly x - Audit.A4197s11.vecToPoly y := by
    unfold Audit.A4197s11.vecToPoly
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [map_sub]
  rw [hsub, hx1, hy1]
  ring

lemma pairDist_eq_pairWeight_sub {n p : ℕ} [NeZero n] (hn : 0 < n) (x y : Fin n → ZMod p) :
    Audit.A4197s11.pairDist hn x y = Audit.A4197.pairWeight (x - y) := by
  unfold Audit.A4197s11.pairDist Audit.A4197.pairWeight Audit.A4197.cycShift
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq,
    not_and_or, Pi.sub_apply, sub_eq_zero]

lemma pairMinEq_iff_minPairDistIs {p : ℕ} [NeZero (3 * p)] (hn : 0 < 3 * p)
    (ω : ZMod p) (r₁ r₂ r₃ d : ℕ) :
    Audit.A4197.pairMinEq (Audit.A4197s11.code3p p ω r₁ r₂ r₃) d ↔
      Audit.A4197s11.minPairDistIs hn (Audit.A4197s11.code3p p ω r₁ r₂ r₃) d := by
  unfold Audit.A4197.pairMinEq Audit.A4197s11.minPairDistIs IsLeast
  constructor
  · rintro ⟨hle, c, hc, hc0, hwt⟩
    refine ⟨⟨c, hc, 0, code3p_zero_mem p ω r₁ r₂ r₃, hc0, ?_⟩, ?_⟩
    · rw [pairDist_eq_pairWeight_sub hn, sub_zero, hwt]
    · rintro w ⟨x, hx, y, hy, hxy, rfl⟩
      rw [pairDist_eq_pairWeight_sub hn]
      exact hle (x - y) (code3p_sub_mem p ω r₁ r₂ r₃ hx hy) (sub_ne_zero.mpr hxy)
  · rintro ⟨⟨x, hx, y, hy, hxy, hdist⟩, hlb⟩
    refine ⟨fun c hc hc0 => ?_, x - y, code3p_sub_mem p ω r₁ r₂ r₃ hx hy, sub_ne_zero.mpr hxy, ?_⟩
    · have hmem : Audit.A4197.pairWeight c ∈
          {w : ℕ | ∃ a ∈ Audit.A4197s11.code3p p ω r₁ r₂ r₃,
            ∃ b ∈ Audit.A4197s11.code3p p ω r₁ r₂ r₃, a ≠ b ∧ Audit.A4197s11.pairDist hn a b = w} := by
        refine ⟨c, hc, 0, code3p_zero_mem p ω r₁ r₂ r₃, hc0, ?_⟩
        rw [pairDist_eq_pairWeight_sub hn, sub_zero]
      exact hlb hmem
    · rw [← pairDist_eq_pairWeight_sub hn, hdist]

lemma seven_le_of_primRoot_three {p : ℕ} (hp : p.Prime) {ω : ZMod p}
    (hω : IsPrimitiveRoot ω 3) : 7 ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hω0 : ω ≠ 0 := by
    intro h0
    have hpow := hω.pow_eq_one
    rw [h0, zero_pow (by decide)] at hpow
    exact zero_ne_one hpow
  have hdvd : 3 ∣ p - 1 :=
    hω.dvd_of_pow_eq_one (p - 1) (ZMod.pow_card_sub_one_eq_one hω0)
  by_contra hlt
  have hle : p ≤ 6 := by omega
  interval_cases p
  all_goals first | exact absurd hp (by decide) | exact absurd hdvd (by decide)

theorem solution : Audit.A4197.claim_11 ↔ Audit.A4197s11.claim_1 := by
  constructor
  · intro h p hp ω hodd hω r₂ r₃ hr32 hr23 hsum1 hsum2
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (3 * p) := ⟨by have := hp.pos; omega⟩
    have hn : 0 < 3 * p := by have := hp.pos; omega
    have hp7 : 7 ≤ p := seven_le_of_primRoot_three hp hω
    have h1 := h p hp hodd ω hω inferInstance r₂ r₃ hsum1 hsum2 hr23 hr32 (by omega) (by omega)
    rw [codeOf_gen3p_eq_code3p hp, pairMinEq_iff_minPairDistIs hn] at h1
    exact h1
  · intro h p _ hp hodd ω hω hn r2 r3 hsum1 hsum2 hr23 hr32 _ _
    have hn' : 0 < 3 * p := NeZero.pos (3 * p)
    have h1 := h p hp ω hodd hω r2 r3 hr32 hr23 hsum1 hsum2
    rw [codeOf_gen3p_eq_code3p hp, pairMinEq_iff_minPairDistIs hn']
    exact h1

end Sub.S6230
