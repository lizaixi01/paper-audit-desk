import Audit.A3416

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6460

-- Proof of Audit.A3416.claim_12 (Tamo-Ye-Barg Theorem 2: asymptotic & explicit sub-packetization bounds)
-- Uses Audit.A3416.prove_claim_6/7/8, arbitrary finite-field generalization of Tamo-Ye-Barg's construction,
-- elementary factorial lower bound, and Mathlib's PNT in arithmetic progressions (WeakPNT).

-- ============================================================
-- Section 1: Basic finite-field & dimension helpers
-- ============================================================

private lemma card_eq_pow_finrank' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] :
    Fintype.card E = Fintype.card F ^ Module.finrank F E := by
  have e := Module.finBasis F E
  have h1 : Fintype.card E = Fintype.card (Fin (Module.finrank F E) → F) :=
    Fintype.card_congr e.equivFun.toEquiv
  rw [h1, Fintype.card_fun, Fintype.card_fin]

private lemma nthPrimeMod1_spec' {s : ℕ} (hs : s ≠ 0) (i : ℕ) :
    Nat.Prime (Audit.A3416.nthPrimeMod1 s i) ∧ Audit.A3416.nthPrimeMod1 s i ≡ 1 [MOD s] :=
  Nat.nth_mem_of_infinite (Nat.infinite_setOfPred_prime_modEq_one hs) i

private lemma nthPrimeMod1_strictMono' {s : ℕ} (hs : s ≠ 0) :
    StrictMono (Audit.A3416.nthPrimeMod1 s) :=
  Nat.nth_strictMono (Nat.infinite_setOfPred_prime_modEq_one hs)

private lemma finset_lcm_of_distinct_primes' {ι : Type*} (S : Finset ι)
    (ps : ι → ℕ) (hprime : ∀ i ∈ S, Nat.Prime (ps i))
    (hinj : Set.InjOn ps S) :
    S.lcm ps = ∏ i ∈ S, ps i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.lcm_insert, Finset.prod_insert ha]
    have hprimeT : ∀ i ∈ T, Nat.Prime (ps i) := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjT : Set.InjOn ps T := hinj.mono (Finset.subset_insert a T)
    rw [ih hprimeT hinjT]
    have hcop : Nat.Coprime (ps a) (∏ i ∈ T, ps i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hpa := hprime a (Finset.mem_insert_self a T)
      have hpi := hprimeT i hi
      have hne : ps a ≠ ps i := fun heq => ha (hinj (Finset.mem_insert_self a T)
        (Finset.mem_insert_of_mem hi) heq ▸ hi)
      exact (Nat.coprime_primes hpa hpi).mpr hne
    exact hcop.lcm_eq_mul

private lemma finrank_span_range_le' {R V ι : Type*} [Field R] [AddCommGroup V] [Module R V]
    [Fintype ι] (f : ι → V) :
    Module.finrank R (Submodule.span R (Set.range f)) ≤ Fintype.card ι := by
  classical
  let φ : (ι → R) →ₗ[R] V :=
    { toFun := fun c => ∑ i : ι, c i • f i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, mul_smul] }
  have hle : Submodule.span R (Set.range f) ≤ LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [φ, Pi.single_apply]
  calc Module.finrank R (Submodule.span R (Set.range f))
      ≤ Module.finrank R (LinearMap.range φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank R (ι → R) := LinearMap.finrank_range_le φ
    _ = Fintype.card ι := Module.finrank_pi R

private lemma finrank_span_singleton_le_one' {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (v : V) :
    Module.finrank R (Submodule.span R ({v} : Set V)) ≤ 1 := by
  have h : ({v} : Set V) = Set.range (fun _ : Fin 1 => v) := by
    ext x; simp [eq_comm]
  rw [h]
  simpa using finrank_span_range_le' (R := R) (fun _ : Fin 1 => v)

private lemma finrank_iSup_le_sum' {R V ι : Type*} [Field R] [AddCommGroup V] [Module R V]
    [FiniteDimensional R V] (T : Finset ι) (S : ι → Submodule R V) :
    Module.finrank R ↥(⨆ t ∈ T, S t) ≤ ∑ t ∈ T, Module.finrank R (S t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ t ∈ U, S t)
    omega

private lemma trace_eq_zero_of_mul_all' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x : E}
    (h : ∀ y : E, Algebra.trace F E (y * x) = 0) : x = 0 := by
  have hnd := traceForm_nondegenerate F E
  exact hnd.1 x fun y => by
    rw [Algebra.traceForm_apply, mul_comm]
    exact h y

-- ============================================================
-- Section 2: Generalization of Tamo-Ye-Barg RS construction to any finite field F
-- ============================================================

private lemma RSCode_isMDS' {E : Type*} [Field E] {n k : ℕ} (hkn : k ≤ n)
    {ω : Fin n → E} (hω : Function.Injective ω) :
    Audit.A3416.IsMDS E n k (Audit.A3416.RSCode E n k ω) := by
  classical
  let evalMap : Polynomial.degreeLT E k →ₗ[E] (Fin n → E) :=
    { toFun := fun f i => (1 : E) * f.1.eval (ω i)
      map_add' := fun f g => by ext i; simp [mul_add]
      map_smul' := fun a f => by ext i; simp [mul_left_comm] }
  have heval_inj_on : ∀ (S : Finset (Fin n)), S.card = k →
      ∀ f : Polynomial.degreeLT E k, (∀ j ∈ S, f.1.eval (ω j) = 0) → f = 0 := by
    intro S hS f hf
    apply Subtype.ext
    by_contra hne
    have hdeg : f.1.natDegree < k := by
      have hfdeg : f.1.degree < k := Polynomial.mem_degreeLT.mp f.2
      rwa [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hfdeg
    have hroots_sub : S.image ω ⊆ f.1.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hf j hj
    have hcard_le : k ≤ f.1.natDegree := by
      calc k = S.card := hS.symm
        _ = (S.image ω).card := (Finset.card_image_of_injective S hω).symm
        _ ≤ f.1.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ f.1.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.1.natDegree := Polynomial.card_roots' f.1
    omega
  have heval_inj : Function.Injective evalMap := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
      (by simpa using hkn : k ≤ (Finset.univ : Finset (Fin n)).card)
    apply heval_inj_on S hS f
    intro j _
    have := congrFun hf j
    simpa [evalMap] using this
  constructor
  · have hrange : Audit.A3416.RSCode E n k ω = LinearMap.range evalMap := rfl
    rw [hrange, LinearMap.finrank_range_of_inj heval_inj]
    rw [(Polynomial.degreeLTEquiv E k).finrank_eq, Module.finrank_fin_fun]
  · intro S hS c₁ c₂ hEq
    apply Subtype.ext
    obtain ⟨f₁, hf₁⟩ := c₁.2
    obtain ⟨f₂, hf₂⟩ := c₂.2
    have hzero : f₁ - f₂ = 0 := by
      apply heval_inj_on S hS (f₁ - f₂)
      intro j hj
      have h1 := congrFun hf₁ j
      have h2 := congrFun hf₂ j
      have h3 : c₁.1 j = c₂.1 j := congrFun hEq ⟨j, hj⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] at h1 h2
      change (f₁.1 - f₂.1).eval (ω j) = 0
      rw [Polynomial.eval_sub, h1, h2, h3, sub_self]
    have hf_eq : f₁ = f₂ := sub_eq_zero.mp hzero
    rw [← hf₁, ← hf₂, hf_eq]

private lemma lagrange_sum_eq_zero' {E : Type*} [Field E] {n : ℕ}
    {ω : Fin n → E} (hω : Function.Injective ω)
    {P : Polynomial E} (hP : P.degree < (n - 1 : ℕ)) :
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹ * P.eval (ω i) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hP_lt_n : P.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    exact lt_of_lt_of_le hP (by exact_mod_cast Nat.sub_le n 1)
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := ω) (f := P)
    (fun a _ b _ h => hω h) hP_lt_n
  have hcoeff0 : P.coeff (n - 1) = 0 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rwa [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt] at hP
  have hcoeff_eq := congrArg (fun q : Polynomial E => q.coeff (n - 1)) hinterp
  rw [hcoeff0] at hcoeff_eq
  rw [Lagrange.interpolate_apply] at hcoeff_eq
  have hsum_coeff :
      (∑ i : Fin n, Polynomial.C (P.eval (ω i)) * Lagrange.basis Finset.univ ω i).coeff (n - 1) =
      ∑ i : Fin n, P.eval (ω i) * (Lagrange.basis Finset.univ ω i).coeff (n - 1) := by
    change (Polynomial.lcoeff E (n - 1))
      (∑ i : Fin n, Polynomial.C (P.eval (ω i)) * Lagrange.basis Finset.univ ω i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.lcoeff_apply]
  rw [hsum_coeff] at hcoeff_eq
  have hbasis_coeff : ∀ i : Fin n,
      (Lagrange.basis Finset.univ ω i).coeff (n - 1) =
      (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹ := by
    intro i
    have hdeg := Lagrange.natDegree_basis (s := Finset.univ) (v := ω)
      (fun a _ b _ h => hω h) (Finset.mem_univ i)
    rw [Finset.card_fin] at hdeg
    rw [← hdeg]
    exact Lagrange.leadingCoeff_basis (s := Finset.univ) (v := ω)
      (fun a _ b _ h => hω h) (Finset.mem_univ i)
  calc ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹ * P.eval (ω i)
      = ∑ i : Fin n, P.eval (ω i) * (Lagrange.basis Finset.univ ω i).coeff (n - 1) := by
          apply Finset.sum_congr rfl; intro i _; rw [hbasis_coeff i, mul_comm]
    _ = 0 := hcoeff_eq.symm

private lemma GRSCode_le_dualCode_RSCode' {E : Type*} [Field E] {n k : ℕ}
    {ω : Fin n → E} (hω : Function.Injective ω) :
    let v : Fin n → E := fun i => (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹
    Audit.A3416.GRSCode E n (n - k) ω v ≤
      Audit.A3416.dualCode E n (Audit.A3416.RSCode E n k ω) := by
  intro v x hx c hc
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨f, rfl⟩ := hc
  change ∑ i : Fin n, (v i * g.1.eval (ω i)) * (1 * f.1.eval (ω i)) = 0
  by_cases hfg : f.1 * g.1 = 0
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hev : f.1.eval (ω i) * g.1.eval (ω i) = 0 := by
      rw [← Polynomial.eval_mul, hfg, Polynomial.eval_zero]
    calc (v i * g.1.eval (ω i)) * (1 * f.1.eval (ω i))
        = v i * (f.1.eval (ω i) * g.1.eval (ω i)) := by ring
      _ = 0 := by rw [hev, mul_zero]
  · have hf_ne : f.1 ≠ 0 := left_ne_zero_of_mul hfg
    have hg_ne : g.1 ≠ 0 := right_ne_zero_of_mul hfg
    have hf_deg : f.1.natDegree < k := by
      have h := Polynomial.mem_degreeLT.mp f.2
      rwa [Polynomial.degree_eq_natDegree hf_ne, Nat.cast_lt] at h
    have hg_deg : g.1.natDegree < n - k := by
      have h := Polynomial.mem_degreeLT.mp g.2
      rwa [Polynomial.degree_eq_natDegree hg_ne, Nat.cast_lt] at h
    have hP_deg : (f.1 * g.1).degree < (n - 1 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hfg, Polynomial.natDegree_mul hf_ne hg_ne, Nat.cast_lt]
      omega
    have hsum := lagrange_sum_eq_zero' hω hP_deg
    have hEq : ∑ i : Fin n, (v i * g.1.eval (ω i)) * (1 * f.1.eval (ω i)) =
        ∑ i : Fin n, v i * (f.1 * g.1).eval (ω i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.eval_mul]
      ring
    rw [hEq]
    exact hsum

private lemma RSCode_hasLinearRepair_of_subspace' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E]
    (Fi : IntermediateField F E) {n k d : ℕ} (hkd : k < d) (hdn : d < n)
    {ω : Fin n → E} (hω : Function.Injective ω)
    (i : Fin n) (hω_Fi : ∀ j : Fin n, j ≠ i → ω j ∈ Fi)
    (Si : Submodule Fi E)
    (hSi_span : (⨆ t : Fin (d - k + 1), Si.map (LinearMap.mulRight Fi ((ω i) ^ t.1))) = ⊤)
    (R : Finset (Fin n)) (hiR : i ∉ R) (hR : R.card = d) :
    Audit.A3416.HasLinearRepair F E (Audit.A3416.RSCode E n k ω) i R
      (d * Module.finrank Fi Si * Module.finrank F Fi) := by
  classical
  have : Fintype Fi := Fintype.ofFinite Fi
  let s := d - k + 1
  let r := Module.finrank Fi Si
  let f := Module.finrank F Fi
  let eSi := Module.finBasis Fi Si
  let bFi := Module.finBasis F Fi
  let v : Fin n → E := fun j => (∏ u ∈ Finset.univ.erase j, (ω j - ω u))⁻¹
  let S_miss : Finset (Fin n) := (Finset.univ.erase i) \ R
  let hpoly : Polynomial E := ∏ u ∈ S_miss, (Polynomial.X - Polynomial.C (ω u))
  have hS_miss_card : S_miss.card = n - 1 - d := by
    have hR_sub : R ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hji => hiR (hji ▸ hj), Finset.mem_univ j⟩
    rw [Finset.card_sdiff_of_subset hR_sub, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, hR]
  have hh_deg : hpoly.natDegree = n - 1 - d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C (ω u))]
    simp [hS_miss_card]
  have hdual_t : ∀ (t : Fin s) (c : Fin n → E), c ∈ Audit.A3416.RSCode E n k ω →
      ∑ j : Fin n, v j * (ω j) ^ t.1 * hpoly.eval (ω j) * c j = 0 := by
    intro t c hc
    let g : Polynomial E := Polynomial.X ^ t.1 * hpoly
    have hg_mem : g ∈ Polynomial.degreeLT E (n - k) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hg0 : g = 0
      · simp [hg0]
      · rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt]
        have hle := Polynomial.natDegree_mul_le (p := Polynomial.X ^ t.1) (q := hpoly)
        rw [Polynomial.natDegree_X_pow, hh_deg] at hle
        have ht : t.1 < d - k + 1 := t.2
        change (Polynomial.X ^ t.1 * hpoly).natDegree < n - k
        omega
    have hgrs : (fun j : Fin n => v j * g.eval (ω j)) ∈ Audit.A3416.GRSCode E n (n - k) ω v :=
      ⟨⟨g, hg_mem⟩, rfl⟩
    have hsum0 := GRSCode_le_dualCode_RSCode' (k := k) hω hgrs c hc
    refine (Eq.trans ?_ hsum0)
    apply Finset.sum_congr rfl
    intro j _
    simp only [g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hvi_ne : v i ≠ 0 := by
    apply inv_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun u hu =>
      sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hu).1 (hω heq).symm
  have hhi_ne : hpoly.eval (ω i) ≠ 0 := by
    simp only [hpoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun u hu =>
      sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 (hω heq).symm
  have hvhi_ne : v i * hpoly.eval (ω i) ≠ 0 := mul_ne_zero hvi_ne hhi_ne
  let T : E →ₗ[Fi] (Fin r × Fin s → Fi) :=
    { toFun := fun y p => Algebra.trace Fi E ((eSi p.1).1 * (ω i) ^ p.2.1 * (v i * hpoly.eval (ω i)) * y)
      map_add' := fun y₁ y₂ => by ext p; simp [mul_add, map_add]
      map_smul' := fun c y => by
        ext p
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul_comm, map_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hmul_y : (v i * hpoly.eval (ω i)) * y = 0 := by
      apply trace_eq_zero_of_mul_all' (F := Fi)
      intro z
      have hz_top : z ∈ ⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((ω i) ^ t.1)) := by
        rw [hSi_span]; trivial
      have hle_ker : (⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((ω i) ^ t.1))) ≤
          LinearMap.ker ((Algebra.trace Fi E).comp (LinearMap.mulRight Fi ((v i * hpoly.eval (ω i)) * y))) := by
        rw [iSup_le_iff]
        intro t
        rw [Submodule.map_le_iff_le_comap]
        have hSi_eq : Si = Submodule.span Fi (Set.range (fun m : Fin r => (eSi m).1)) := by
          apply le_antisymm
          · intro w hw
            have hrepr := eSi.sum_repr ⟨w, hw⟩
            have hval := congrArg Subtype.val hrepr
            simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
            rw [← hval]
            exact Submodule.sum_mem _ fun m _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
          · rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact (eSi m).2
        rw [hSi_eq, Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        change Algebra.trace Fi E (((eSi m).1 * (ω i) ^ t.1) * ((v i * hpoly.eval (ω i)) * y)) = 0
        rw [← mul_assoc]
        exact congrFun hy (m, t)
      exact hle_ker hz_top
    exact (mul_eq_zero.mp hmul_y).resolve_left hvhi_ne
  obtain ⟨T_left, hT_left⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT_inj)
  let pairEquiv : Fin r × Fin f ≃ Fin (r * f) := finProdFinEquiv
  let dims : R → ℕ := fun _ => r * f
  let queries : ∀ j : R, E →ₗ[F] (Fin (r * f) → F) := fun j =>
    { toFun := fun y idx =>
        let pq := pairEquiv.symm idx
        bFi.repr (Algebra.trace Fi E ((eSi pq.1).1 * v j.1 * hpoly.eval (ω j.1) * y)) pq.2
      map_add' := fun y₁ y₂ => by
        ext idx
        simp [mul_add, map_add]
      map_smul' := fun c y => by
        funext idx
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have hsmul : (eSi (pairEquiv.symm idx).1).1 * v j.1 * hpoly.eval (ω j.1) * (c • y) =
            (algebraMap F Fi c) • ((eSi (pairEquiv.symm idx).1).1 * v j.1 * hpoly.eval (ω j.1) * y) := by
          rw [mul_smul_comm, IsScalarTower.algebraMap_smul]
        rw [hsmul, map_smul, IsScalarTower.algebraMap_smul, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul] }
  let rebuild : (∀ j : R, Fin (r * f) → F) →ₗ[F] (Fin r × Fin s → Fi) :=
    { toFun := fun vals p =>
        - ∑ j : R,
            (⟨ω j.1, hω_Fi j.1 (fun hji => hiR (hji ▸ j.2))⟩ : Fi) ^ p.2.1 *
              ∑ q : Fin f, vals j (pairEquiv (p.1, q)) • bFi q
      map_add' := fun v₁ v₂ => by
        funext p
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add, neg_add]
      map_smul' := fun c v => by
        funext p
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [smul_neg, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_smul_comm]
        congr 1
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_smul] }
  let recover : (∀ j : R, Fin (r * f) → F) →ₗ[F] E :=
    (T_left.restrictScalars F).comp rebuild
  refine ⟨dims, queries, recover, ?_, ?_⟩
  · simp only [dims, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hR, smul_eq_mul]
    rw [mul_assoc]
  · intro c hc
    have hreb : rebuild (fun j : R => queries j (c j.1)) = T (c i) := by
      funext p
      have hsum_val : ∀ j : R,
          ∑ q : Fin f, queries j (c j.1) (pairEquiv (p.1, q)) • bFi q =
          Algebra.trace Fi E ((eSi p.1).1 * v j.1 * hpoly.eval (ω j.1) * c j.1) := by
        intro j
        have h1 : ∀ q : Fin f,
            queries j (c j.1) (pairEquiv (p.1, q)) =
            bFi.repr (Algebra.trace Fi E ((eSi p.1).1 * v j.1 * hpoly.eval (ω j.1) * c j.1)) q := by
          intro q
          simp [queries]
        simp_rw [h1]
        exact bFi.sum_repr _
      change (- ∑ j : R,
          (⟨ω j.1, hω_Fi j.1 (fun hji => hiR (hji ▸ j.2))⟩ : Fi) ^ p.2.1 *
            ∑ q : Fin f, queries j (c j.1) (pairEquiv (p.1, q)) • bFi q) =
          Algebra.trace Fi E ((eSi p.1).1 * (ω i) ^ p.2.1 * (v i * hpoly.eval (ω i)) * c i)
      simp_rw [hsum_val]
      have hdual := hdual_t p.2 c hc
      have htr0 : Algebra.trace Fi E ((eSi p.1).1 *
          ∑ j : Fin n, v j * (ω j) ^ p.2.1 * hpoly.eval (ω j) * c j) = 0 := by
        rw [hdual, mul_zero, map_zero]
      rw [Finset.mul_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htr0
      have hi_eq : Algebra.trace Fi E ((eSi p.1).1 * (v i * (ω i) ^ p.2.1 * hpoly.eval (ω i) * c i)) =
          - ∑ j ∈ Finset.univ.erase i,
              Algebra.trace Fi E ((eSi p.1).1 * (v j * (ω j) ^ p.2.1 * hpoly.eval (ω j) * c j)) :=
        eq_neg_of_add_eq_zero_left htr0
      have hi_rearr : (eSi p.1).1 * (ω i) ^ p.2.1 * (v i * hpoly.eval (ω i)) * c i =
          (eSi p.1).1 * (v i * (ω i) ^ p.2.1 * hpoly.eval (ω i) * c i) := by ring
      rw [hi_rearr, hi_eq]
      congr 1
      have hR_sub : R ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨fun hji => hiR (hji ▸ hj), Finset.mem_univ j⟩
      rw [← Finset.sum_subset hR_sub]
      · rw [← Finset.sum_coe_sort R]
        apply Finset.sum_congr rfl
        intro j _
        let ωj_Fi : Fi := ⟨ω j.1, hω_Fi j.1 (fun hji => hiR (hji ▸ j.2))⟩
        have hsmul_in : (eSi p.1).1 * (v j.1 * (ω j.1) ^ p.2.1 * hpoly.eval (ω j.1) * c j.1) =
            (ωj_Fi ^ p.2.1) • ((eSi p.1).1 * v j.1 * hpoly.eval (ω j.1) * c j.1) := by
          change _ = ((ωj_Fi ^ p.2.1 : Fi) : E) * _
          have hcoe : ((ωj_Fi ^ p.2.1 : Fi) : E) = (ω j.1) ^ p.2.1 := by simp [ωj_Fi]
          rw [hcoe]; ring
        rw [hsmul_in, map_smul, smul_eq_mul]
      · intro j hj_erase hj_notR
        have hj_miss : j ∈ S_miss := Finset.mem_sdiff.mpr ⟨hj_erase, hj_notR⟩
        have hh0 : hpoly.eval (ω j) = 0 := by
          simp only [hpoly, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hj_miss (by simp)
        simp [hh0]
    change T_left (rebuild (fun j : R => queries j (c j.1))) = c i
    rw [hreb]
    exact LinearMap.congr_fun hT_left (c i)

-- Generalization of claim_4 (Lemma 1) to any finite base field F0
private lemma repair_subspace_over_F
    (F0 : Type) [Field F0] [Fintype F0]
    (k d n : ℕ) (hk : 0 < k) (hkd : k < d) (hdn : d < n)
    (ps : Fin n → ℕ) (hps_inj : Function.Injective ps)
    (hps_prime : ∀ j : Fin n, Nat.Prime (ps j))
    (hps_mod : ∀ j : Fin n, ps j ≡ 1 [MOD (d - k + 1)])
    (K : Type) [Field K] [Fintype K] [Algebra F0 K]
    (α : Fin n → K)
    (hα_deg : ∀ j : Fin n,
      Module.finrank F0 (IntermediateField.adjoin F0 ({α j} : Set K)) = ps j)
    (hK_deg : Module.finrank (IntermediateField.adjoin F0 (Set.range α)) K = d - k + 1)
    (β : K)
    (hβ_gen : IntermediateField.adjoin (IntermediateField.adjoin F0 (Set.range α)) ({β} : Set K) = ⊤)
    (i : Fin n) :
    let s := d - k + 1
    let Fi := IntermediateField.adjoin F0 (α '' {j : Fin n | j ≠ i})
    let S₁ : Submodule Fi K := Submodule.span Fi
      {x : K | ∃ (u : Fin s) (q : Fin ((ps i - 1) / s)), x = β ^ u.1 * (α i) ^ (u.1 + q.1 * s)}
    let S₂ : Submodule Fi K := Submodule.span Fi
      {∑ t : Fin s, β ^ t.1 * (α i) ^ (ps i - 1)}
    let Si : Submodule Fi K := S₁ ⊔ S₂
    Module.finrank Fi Si = ps i ∧
    (⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))) = ⊤ := by
  intro s Fi S₁ S₂ Si
  have hs_pos : 0 < s := by omega
  let F := IntermediateField.adjoin F0 (Set.range α)
  let m := (ps i - 1) / s
  have hpi_gt : 1 < ps i := (hps_prime i).one_lt
  have hms : m * s = ps i - 1 := by
    have hdvd : s ∣ ps i - 1 := (Nat.modEq_iff_dvd' (by omega)).mp (hps_mod i).symm
    exact Nat.div_mul_cancel hdvd
  have hFi_le_F : Fi ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    rintro x ⟨j, _, rfl⟩
    exact IntermediateField.subset_adjoin F0 _ ⟨j, rfl⟩)
  have hF_deg : Module.finrank F0 F = ∏ j : Fin n, ps j := by
    have h8 := Audit.A3416.prove_claim_8 F0 K n α (fun j => Algebra.IsIntegral.isIntegral (α j))
    rw [h8]
    have hcongr : Finset.univ.lcm (fun j : Fin n =>
        Module.finrank F0 (IntermediateField.adjoin F0 ({α j} : Set K))) =
        Finset.univ.lcm ps := by
      congr 1; funext j; exact hα_deg j
    rw [hcongr]
    exact finset_lcm_of_distinct_primes' Finset.univ ps (fun j _ => hps_prime j)
      (fun a _ b _ h => hps_inj h)
  have hFi_deg : Module.finrank F0 Fi = ∏ j ∈ Finset.univ.erase i, ps j := by
    let e : Fin (n - 1) ≃ {j : Fin n // j ≠ i} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
    let α' : Fin (n - 1) → K := fun t => α (e t).1
    have hrange : Set.range α' = α '' {j : Fin n | j ≠ i} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(e t).1, (e t).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨e.symm ⟨j, hj⟩, by simp [α']⟩
    have hFi_eq : Fi = IntermediateField.adjoin F0 (Set.range α') := by rw [hrange]
    have h8 := Audit.A3416.prove_claim_8 F0 K (n - 1) α' (fun t => Algebra.IsIntegral.isIntegral (α' t))
    rw [hFi_eq, h8]
    have hcongr : Finset.univ.lcm (fun t : Fin (n - 1) =>
        Module.finrank F0 (IntermediateField.adjoin F0 ({α' t} : Set K))) =
        Finset.univ.lcm (fun t : Fin (n - 1) => ps (e t).1) := by
      congr 1; funext t; exact hα_deg (e t).1
    rw [hcongr]
    rw [finset_lcm_of_distinct_primes' Finset.univ (fun t : Fin (n - 1) => ps (e t).1)
      (fun t _ => hps_prime (e t).1)
      (fun a _ b _ hab => e.injective (Subtype.ext (hps_inj hab)))]
    rw [← Finset.prod_coe_sort (Finset.univ.erase i) ps]
    refine Fintype.prod_equiv (e.trans (Equiv.subtypeEquivRight (by simp))) _ _ (fun _ => rfl)
  have hK_over_F0 : Module.finrank F0 K = s * ∏ j : Fin n, ps j := by
    have hmul := Module.finrank_mul_finrank F0 F K
    rw [hF_deg, hK_deg, mul_comm] at hmul
    exact hmul.symm
  have hK_over_Fi : Module.finrank Fi K = s * ps i := by
    have hmul := Module.finrank_mul_finrank F0 Fi K
    rw [hFi_deg, hK_over_F0, ← Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i)] at hmul
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, ps j :=
      Finset.prod_pos fun j _ => (hps_prime j).pos
    have hmul' : (∏ j ∈ Finset.univ.erase i, ps j) * Module.finrank Fi K =
        (∏ j ∈ Finset.univ.erase i, ps j) * (s * ps i) := by
      calc (∏ j ∈ Finset.univ.erase i, ps j) * Module.finrank Fi K
          = s * (ps i * ∏ j ∈ Finset.univ.erase i, ps j) := hmul
        _ = (∏ j ∈ Finset.univ.erase i, ps j) * (s * ps i) := by ring
    exact Nat.eq_of_mul_eq_mul_left hprod_pos hmul'
  have hαi_ne : α i ≠ 0 := by
    intro h0
    have hdeg1 := hα_deg i
    rw [h0] at hdeg1
    have hadj : IntermediateField.adjoin F0 ({(0 : K)} : Set K) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact (⊥ : IntermediateField F0 K).zero_mem
    rw [hadj, IntermediateField.finrank_bot] at hdeg1
    omega
  let Kspan : Submodule Fi K := ⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))
  have hKspan_top : Kspan = ⊤ := by
    let F_submod : Submodule Fi K :=
      { carrier := (F : Set K)
        add_mem' := fun ha hb => F.add_mem ha hb
        zero_mem' := F.zero_mem
        smul_mem' := fun c x hx => F.mul_mem (hFi_le_F c.2) hx }
    have hF_submod_fin : Module.finrank Fi F_submod = ps i := by
      classical
      have : Fintype F := Fintype.ofFinite F
      have : Fintype Fi := Fintype.ofFinite Fi
      have : Fintype F_submod := Fintype.ofFinite F_submod
      have hcardF : Fintype.card F_submod = (Fintype.card F0) ^ (∏ j : Fin n, ps j) := by
        have h1 : Fintype.card F_submod = Fintype.card F := rfl
        rw [h1, card_eq_pow_finrank' (F := F0) (E := F), hF_deg]
      have hcardFi : Fintype.card Fi = (Fintype.card F0) ^ (∏ j ∈ Finset.univ.erase i, ps j) := by
        rw [card_eq_pow_finrank' (F := F0) (E := Fi), hFi_deg]
      have hcard_rel : Fintype.card F_submod =
          (Fintype.card Fi) ^ Module.finrank Fi F_submod := by
        have e := Module.finBasis Fi F_submod
        have h1 : Fintype.card F_submod = Fintype.card (Fin (Module.finrank Fi F_submod) → Fi) :=
          Fintype.card_congr e.equivFun.toEquiv
        rw [h1, Fintype.card_fun, Fintype.card_fin]
      rw [hcardF, hcardFi, ← pow_mul] at hcard_rel
      have hq2 : 2 ≤ Fintype.card F0 := Fintype.one_lt_card
      have hexp := Nat.pow_right_injective hq2 hcard_rel
      rw [← Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i), mul_comm (ps i)] at hexp
      have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, ps j :=
        Finset.prod_pos fun j _ => (hps_prime j).pos
      exact (Nat.eq_of_mul_eq_mul_left hprod_pos hexp).symm
    have hli_pow : LinearIndependent Fi (fun t : Fin (ps i) => (α i) ^ t.1) := by
      let Fiα : IntermediateField Fi K := IntermediateField.adjoin Fi ({α i} : Set K)
      have hFiα_le : Fiα ≤ IntermediateField.extendScalars hFi_le_F :=
        IntermediateField.adjoin_le_iff.mpr (by
          rintro _ rfl
          exact IntermediateField.subset_adjoin F0 _ ⟨i, rfl⟩)
      have hF_le : F ≤ Fiα.restrictScalars F0 :=
        IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨j, rfl⟩
          by_cases hji : j = i
          · subst hji; exact IntermediateField.subset_adjoin Fi _ rfl
          · exact Fiα.algebraMap_mem
              ⟨α j, IntermediateField.subset_adjoin F0 _ ⟨j, hji, rfl⟩⟩)
      have hFiα_mem_iff : ∀ x : K, x ∈ Fiα ↔ x ∈ F :=
        fun x => ⟨fun hx => hFiα_le hx, fun hx => hF_le hx⟩
      have hFiα_fin : Module.finrank Fi Fiα = ps i := by
        let e : Fiα ≃ₗ[Fi] F_submod :=
          { toFun := fun x => ⟨x.1, (hFiα_mem_iff x.1).mp x.2⟩
            invFun := fun x => ⟨x.1, (hFiα_mem_iff x.1).mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [e.finrank_eq, hF_submod_fin]
      let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := Fi) (α i))
      have hpb_dim : pb.dim = ps i := by
        have h1 : Module.finrank Fi Fiα = pb.dim := pb.finrank
        omega
      have hli_pb : LinearIndependent Fi (fun t : Fin (ps i) => (pb.gen : Fiα) ^ t.1) := by
        have h := pb.basis.linearIndependent.comp (Fin.cast hpb_dim.symm) (Fin.cast_injective _)
        have hfun : (fun t : Fin (ps i) => (pb.gen : Fiα) ^ t.1) =
            (⇑pb.basis ∘ Fin.cast hpb_dim.symm) := by
          funext t; simp [pb]
        rw [hfun]; exact h
      have hinj : Function.Injective (Fiα.val.toLinearMap) := Fiα.val.injective
      have hliK := hli_pb.map' Fiα.val.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
      have hfunK : (fun t : Fin (ps i) => (α i) ^ t.1) =
          (⇑Fiα.val.toLinearMap ∘ fun t : Fin (ps i) => (pb.gen : Fiα) ^ t.1) := by
        funext t
        change (α i) ^ t.1 = ((pb.gen ^ t.1 : Fiα) : K)
        simp [pb]
      rw [hfunK]; exact hliK
    have hF_sub : ∀ (u : ℕ) (hu : u < s),
        ∀ y : K, y ∈ F → β ^ u * y ∈ Kspan := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro hu
        have hlt : ∀ t : ℕ, t < ps i - 1 → β ^ u * (α i) ^ (u + t) ∈ Kspan := by
          intro t ht
          have hq_lt : t / s < m := by
            rw [← hms] at ht
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hr_lt : t % s < s := Nat.mod_lt t hs_pos
          have hmemS1 : β ^ u * (α i) ^ (u + (t / s) * s) ∈ Si :=
            Submodule.mem_sup_left (Submodule.subset_span ⟨⟨u, hu⟩, ⟨t / s, hq_lt⟩, rfl⟩)
          have heq : β ^ u * (α i) ^ (u + t) =
              (β ^ u * (α i) ^ (u + (t / s) * s)) * (α i) ^ (t % s) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            have hdiv := Nat.div_add_mod t s
            rw [mul_comm] at hdiv
            omega
          rw [heq]
          exact Submodule.mem_iSup_of_mem ⟨t % s, hr_lt⟩ ⟨_, hmemS1, rfl⟩
        have hlast : β ^ u * (α i) ^ (u + (ps i - 1)) ∈ Kspan := by
          have hsum_in : (∑ t : Fin s, β ^ t.1 * (α i) ^ (u + (ps i - 1))) ∈ Kspan := by
            have hmemS2 : (∑ t : Fin s, β ^ t.1 * (α i) ^ (ps i - 1)) ∈ Si :=
              Submodule.mem_sup_right (Submodule.subset_span rfl)
            have heq : (∑ t : Fin s, β ^ t.1 * (α i) ^ (u + (ps i - 1))) =
                (∑ t : Fin s, β ^ t.1 * (α i) ^ (ps i - 1)) * (α i) ^ u := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro t _
              rw [mul_assoc, ← pow_add, add_comm]
            rw [heq]
            exact Submodule.mem_iSup_of_mem ⟨u, hu⟩ ⟨_, hmemS2, rfl⟩
          have hbelow : ∀ t : Fin s, t.1 < u → β ^ t.1 * (α i) ^ (u + (ps i - 1)) ∈ Kspan := by
            intro t ht
            exact ih t.1 ht (lt_trans ht hu) ((α i) ^ (u + (ps i - 1)))
              (F.toSubalgebra.pow_mem (IntermediateField.subset_adjoin F0 _ ⟨i, rfl⟩)
                (u + (ps i - 1)))
          have habove : ∀ t : Fin s, u < t.1 → β ^ t.1 * (α i) ^ (u + (ps i - 1)) ∈ Kspan := by
            intro t ht
            let r := t.1 - u
            have hm_pos : 0 < m := by
              rcases Nat.eq_zero_or_pos m with hm0 | hm'
              · rw [hm0, zero_mul] at hms; omega
              · exact hm'
            let q' := m - 1
            let j' := s - r
            have hq'_lt : q' < m := by omega
            have hj'_lt : j' < s := by omega
            have hmemS1 : β ^ t.1 * (α i) ^ (t.1 + q' * s) ∈ Si :=
              Submodule.mem_sup_left (Submodule.subset_span ⟨t, ⟨q', hq'_lt⟩, rfl⟩)
            have heq : β ^ t.1 * (α i) ^ (u + (ps i - 1)) =
                (β ^ t.1 * (α i) ^ (t.1 + q' * s)) * (α i) ^ j' := by
              rw [mul_assoc, ← pow_add]
              congr 2
              have hms' : (m - 1) * s + s = ps i - 1 := by
                calc (m - 1) * s + s = (m - 1 + 1) * s := by ring
                  _ = m * s := by rw [Nat.sub_add_cancel hm_pos]
                  _ = ps i - 1 := hms
              dsimp only [q', j', r]
              omega
            rw [heq]
            exact Submodule.mem_iSup_of_mem
              (p := fun k : Fin s => Si.map (LinearMap.mulRight Fi ((α i) ^ k.1)))
              ⟨j', hj'_lt⟩ ⟨β ^ t.1 * (α i) ^ (t.1 + q' * s), hmemS1, rfl⟩
          have hother : (∑ t ∈ Finset.univ.erase (⟨u, hu⟩ : Fin s),
              β ^ t.1 * (α i) ^ (u + (ps i - 1))) ∈ Kspan := by
            refine Kspan.sum_mem fun t ht => ?_
            have hne : t ≠ ⟨u, hu⟩ := (Finset.mem_erase.mp ht).1
            have hne_val : t.1 ≠ u := fun h => hne (Fin.ext h)
            rcases lt_or_gt_of_ne hne_val with hlt' | hgt'
            · exact hbelow t hlt'
            · exact habove t hgt'
          have hsplit : β ^ u * (α i) ^ (u + (ps i - 1)) =
              (∑ t : Fin s, β ^ t.1 * (α i) ^ (u + (ps i - 1))) -
              (∑ t ∈ Finset.univ.erase (⟨u, hu⟩ : Fin s),
                β ^ t.1 * (α i) ^ (u + (ps i - 1))) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨u, hu⟩)]
            ring
          rw [hsplit]
          exact Kspan.sub_mem hsum_in hother
        have hall : ∀ t : ℕ, t < ps i → β ^ u * (α i) ^ (u + t) ∈ Kspan := by
          intro t ht
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with h1 | h2
          · exact hlt t h1
          · rw [h2]; exact hlast
        have hF_span : ∀ y : K, y ∈ F → y ∈ Submodule.span Fi
            (Set.range (fun t : Fin (ps i) => (α i) ^ (u + t.1))) := by
          let B : Submodule Fi K := Submodule.span Fi
            (Set.range (fun t : Fin (ps i) => (α i) ^ (u + t.1)))
          have hB_le : B ≤ F_submod := by
            rw [Submodule.span_le]
            rintro _ ⟨t, rfl⟩
            exact F.toSubalgebra.pow_mem
              (IntermediateField.subset_adjoin F0 _ ⟨i, rfl⟩) (u + t.1)
          have hli_shift : LinearIndependent Fi (fun t : Fin (ps i) => (α i) ^ (u + t.1)) := by
            have hmul_inj : Function.Injective (LinearMap.mulLeft Fi ((α i) ^ u)) :=
              fun x y h => mul_left_cancel₀ (pow_ne_zero u hαi_ne) h
            have hli' := hli_pow.map' (LinearMap.mulLeft Fi ((α i) ^ u))
              (LinearMap.ker_eq_bot.mpr hmul_inj)
            have hfun : (fun t : Fin (ps i) => (α i) ^ (u + t.1)) =
                (⇑(LinearMap.mulLeft Fi ((α i) ^ u)) ∘ fun t : Fin (ps i) => (α i) ^ t.1) := by
              funext t; simp [pow_add]
            rw [hfun]; exact hli'
          have hB_fin : Module.finrank Fi B = ps i := by
            rw [finrank_span_eq_card hli_shift, Fintype.card_fin]
          have hB_eq : B = F_submod :=
            Submodule.eq_of_le_of_finrank_eq hB_le (by rw [hB_fin, hF_submod_fin])
          intro y hy
          change y ∈ B
          rw [hB_eq]; exact hy
        intro y hy
        have hy_span := hF_span y hy
        refine Submodule.span_induction
          (p := fun w _ => β ^ u * w ∈ Kspan)
          (fun _ hw => by rcases hw with ⟨t, rfl⟩; exact hall t.1 t.2)
          (by rw [mul_zero]; exact Kspan.zero_mem)
          (fun a b _ _ ha hb => by rw [mul_add]; exact Kspan.add_mem ha hb)
          (fun c a _ ha => by
            have hcomm : β ^ u * (c • a) = c • (β ^ u * a) := by
              change β ^ u * (c.1 * a) = c.1 * (β ^ u * a); ring
            rw [hcomm]; exact Kspan.smul_mem c ha)
          hy_span
    rw [eq_top_iff]
    intro x _
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) β)
    have hpb_dim : pb.dim = s := by
      have h1 : Module.finrank F (IntermediateField.adjoin F ({β} : Set K)) = pb.dim := pb.finrank
      have h2 : Module.finrank F (IntermediateField.adjoin F ({β} : Set K)) = Module.finrank F K := by
        rw [hβ_gen, IntermediateField.finrank_top']
      change Module.finrank F K = s at hK_deg
      omega
    have hx_mem : x ∈ IntermediateField.adjoin F ({β} : Set K) := by rw [hβ_gen]; trivial
    have hx_repr := pb.basis.sum_repr ⟨x, hx_mem⟩
    have hx_eq : x = ∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * β ^ u.1 := by
      have hval := congrArg (IntermediateField.adjoin F ({β} : Set K)).val hx_repr
      rw [map_sum] at hval
      change (∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * ((pb.basis u : _) : K)) = x at hval
      calc x = ∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * ((pb.basis u : _) : K) := hval.symm
        _ = ∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * β ^ u.1 := by
            apply Finset.sum_congr rfl
            intro u _
            simp [pb]
    rw [hx_eq]
    refine Kspan.sum_mem fun u _ => ?_
    rw [mul_comm]
    exact hF_sub u.1 (hpb_dim ▸ u.2) _ (pb.basis.repr ⟨x, hx_mem⟩ u).2
  have hSi_le : Module.finrank Fi Si ≤ ps i := by
    have hS1_le : Module.finrank Fi S₁ ≤ s * m := by
      let f : Fin s × Fin ((ps i - 1) / s) → K :=
        fun q => β ^ q.1.1 * (α i) ^ (q.1.1 + q.2.1 * s)
      have hsub : S₁ ≤ Submodule.span Fi (Set.range f) := by
        rw [Submodule.span_le]
        rintro _ ⟨u, q, rfl⟩
        exact Submodule.subset_span ⟨(u, q), rfl⟩
      have hcard_le : Module.finrank Fi (Submodule.span Fi (Set.range f)) ≤
          Fintype.card (Fin s × Fin ((ps i - 1) / s)) := finrank_span_range_le' f
      have hcard_eq : Fintype.card (Fin s × Fin ((ps i - 1) / s)) = s * m := by
        simp [m]
      exact (Submodule.finrank_mono hsub).trans (hcard_le.trans hcard_eq.le)
    have hS2_le : Module.finrank Fi S₂ ≤ 1 := finrank_span_singleton_le_one' _
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hms' : s * m + 1 = ps i := by rw [mul_comm, hms]; omega
    change Module.finrank Fi ↥(S₁ ⊔ S₂) ≤ ps i
    omega
  have hSi_ge : ps i ≤ Module.finrank Fi Si := by
    have htop_le : Module.finrank Fi Kspan ≤ ∑ t : Fin s,
        Module.finrank Fi (Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))) := by
      have hEq : Kspan = ⨆ t ∈ (Finset.univ : Finset (Fin s)),
          Si.map (LinearMap.mulRight Fi ((α i) ^ t.1)) := by
        simp [Kspan]
      rw [hEq]
      exact finrank_iSup_le_sum' Finset.univ
        (fun t : Fin s => Si.map (LinearMap.mulRight Fi ((α i) ^ t.1)))
    have hsum_le : ∑ t : Fin s,
        Module.finrank Fi (Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))) ≤
        s * Module.finrank Fi Si := by
      calc ∑ t : Fin s, Module.finrank Fi (Si.map (LinearMap.mulRight Fi ((α i) ^ t.1)))
          ≤ ∑ _t : Fin s, Module.finrank Fi Si :=
            Finset.sum_le_sum fun t _ => Submodule.finrank_map_le _ _
        _ = s * Module.finrank Fi Si := by simp
    have hKspan_fin : Module.finrank Fi Kspan = s * ps i := by
      rw [hKspan_top, finrank_top, hK_over_Fi]
    have hmul_le : s * ps i ≤ s * Module.finrank Fi Si := by
      rw [← hKspan_fin]
      exact htop_le.trans hsum_le
    exact Nat.le_of_mul_le_mul_left hmul_le hs_pos
  exact ⟨le_antisymm hSi_le hSi_ge, hKspan_top⟩

-- Existence of a finite extension E/F0 of exact degree L over any finite field F0
private lemma exists_fin_ext_of_degree (F0 : Type) [Field F0] [Fintype F0] (L : ℕ) (hL : 0 < L) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F0 E),
      Module.finrank F0 E = L := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists F0
  haveI : CharP F0 p := hchar
  obtain ⟨m, hp_prime, hcardF0⟩ := FiniteField.card F0 p
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  let q := Fintype.card F0
  have hq_pos : 0 < q := Fintype.card_pos
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let f : Polynomial F0 := Polynomial.X ^ (q ^ L) - Polynomial.X
  let E : Type := f.SplittingField
  haveI : FiniteDimensional F0 E := Polynomial.IsSplittingField.finiteDimensional E f
  letI : Fintype E := Fintype.ofFinite E
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap F0 E).injective p
  have hqL_eq : q ^ L = p ^ ((m : ℕ) * L) := by
    rw [pow_mul]
    congr 1
  have hqL_pos : 0 < q ^ L := pow_pos hq_pos L
  have hp_dvd : p ∣ q ^ L := by
    rw [hqL_eq]
    exact dvd_pow_self p (Nat.mul_ne_zero m.pos.ne' hL.ne')
  have hqL_zero_F : ((q ^ L : ℕ) : F0) = 0 := (CharP.cast_eq_zero_iff F0 p _).mpr hp_dvd
  have hderiv : Polynomial.derivative f = -1 := by
    simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hqL_zero_F, map_zero, zero_mul, zero_sub]
  have hsep : f.Separable := by
    rw [Polynomial.Separable]
    exact ⟨0, -1, by rw [hderiv]; ring⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have := congrArg Polynomial.derivative h0
    rw [hderiv, Polynomial.derivative_zero] at this
    exact neg_ne_zero.mpr one_ne_zero this
  have hdeg_f : f.natDegree = q ^ L := by
    have hlt : (Polynomial.X : Polynomial F0).natDegree < (Polynomial.X ^ (q ^ L) : Polynomial F0).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have : 2 ≤ q ^ L := le_trans hq2 (Nat.le_self_pow hL.ne' q)
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  -- Subfield R of roots of X^(q^L) - X in E
  have hadd_pow : ∀ x y : E, (x + y) ^ (q ^ L) = x ^ (q ^ L) + y ^ (q ^ L) := by
    intro x y
    rw [hqL_eq]
    exact add_pow_char_pow (p := p) (n := (m : ℕ) * L) x y
  have halg_pow : ∀ a : F0, (algebraMap F0 E a) ^ (q ^ L) = algebraMap F0 E a := by
    intro a
    rw [← map_pow]
    congr 1
    have hpow_q : ∀ r : ℕ, 0 < r → a ^ (q ^ r) = a := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ihr =>
        cases r with
        | zero => simp [q, FiniteField.pow_card]
        | succ t =>
          rw [pow_succ, pow_mul, ihr (Nat.succ_pos t)]
          exact FiniteField.pow_card a
    exact hpow_q L hL
  let R : IntermediateField F0 E :=
    { carrier := {x : E | x ^ (q ^ L) = x}
      mul_mem' := fun {x y} hx hy => by
        change (x * y) ^ (q ^ L) = x * y
        rw [mul_pow, hx, hy]
      one_mem' := by change (1 : E) ^ (q ^ L) = 1; exact one_pow _
      add_mem' := fun {x y} hx hy => by
        change (x + y) ^ (q ^ L) = x + y
        rw [hadd_pow, hx, hy]
      zero_mem' := by change (0 : E) ^ (q ^ L) = 0; exact zero_pow hqL_pos.ne'
      inv_mem' := fun {x} hx => by
        change x⁻¹ ^ (q ^ L) = x⁻¹
        rw [inv_pow, hx]
      algebraMap_mem' := fun a => halg_pow a }
  have hR_top : R = ⊤ := by
    rw [eq_top_iff]
    have hsub : Algebra.adjoin F0 (f.rootSet E) ≤ R.toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne hf_ne] at hx
      change x ^ (q ^ L) = x
      simp only [f, Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X] at hx
      exact sub_eq_zero.mp hx
    have htop := Polynomial.SplittingField.adjoin_rootSet f
    intro x _
    have hx' : x ∈ Algebra.adjoin F0 (f.rootSet E) := by rw [htop]; trivial
    exact hsub hx'
  have hroots_all : ∀ x : E, x ∈ (f.map (algebraMap F0 E)).roots := by
    intro x
    have hfE_ne : f.map (algebraMap F0 E) ≠ 0 := Polynomial.map_ne_zero hf_ne
    rw [Polynomial.mem_roots hfE_ne, Polynomial.IsRoot]
    have hxR : x ∈ R := by rw [hR_top]; trivial
    change (f.map (algebraMap F0 E)).eval x = 0
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hxR
  have hnodup : (f.map (algebraMap F0 E)).roots.Nodup :=
    Polynomial.nodup_roots (hsep.map)
  have hsplits : (f.map (algebraMap F0 E)).Splits :=
    Polynomial.IsSplittingField.splits E f
  have hroots_card : (f.map (algebraMap F0 E)).roots.card = q ^ L := by
    rw [← hsplits.natDegree_eq_card_roots, Polynomial.natDegree_map, hdeg_f]
  have hcardE : Fintype.card E = q ^ L := by
    have huniv : (f.map (algebraMap F0 E)).roots.toFinset = Finset.univ := by
      ext x; simp [hroots_all x]
    calc Fintype.card E = (Finset.univ : Finset E).card := (Finset.card_univ).symm
      _ = (f.map (algebraMap F0 E)).roots.toFinset.card := by rw [huniv]
      _ = (f.map (algebraMap F0 E)).roots.card := Multiset.toFinset_card_of_nodup hnodup
      _ = q ^ L := hroots_card
  have hfinE : Module.finrank F0 E = L := by
    have hc := card_eq_pow_finrank' (F := F0) (E := E)
    rw [hcardE] at hc
    exact Nat.pow_right_injective hq2 hc.symm
  exact ⟨E, inferInstance, inferInstance, inferInstance, hfinE⟩

-- Existence of an element α ∈ E of exact degree d over F0 whenever d ∣ [E : F0]
private lemma exists_elem_of_finrank_over_F
    (F0 E : Type) [Field F0] [Fintype F0] [Field E] [Fintype E] [Algebra F0 E]
    (L d : ℕ) (hL : 0 < L) (hfinE : Module.finrank F0 E = L) (hd : 0 < d) (hdvd : d ∣ L) :
    ∃ α : E, Module.finrank F0 (IntermediateField.adjoin F0 ({α} : Set E)) = d := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists F0
  haveI : CharP F0 p := hchar
  obtain ⟨m, hp_prime, hcardF0⟩ := FiniteField.card F0 p
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hm_pos : 0 < (m : ℕ) := m.pos
  have hcardE : Fintype.card E = p ^ ((m : ℕ) * L) := by
    rw [card_eq_pow_finrank' (F := F0) (E := E), hfinE, hcardF0, ← pow_mul]
  have hmL_pos : 0 < (m : ℕ) * L := Nat.mul_pos hm_pos hL
  have hmd_pos : 0 < (m : ℕ) * d := Nat.mul_pos hm_pos hd
  have hmd_dvd : (m : ℕ) * d ∣ (m : ℕ) * L := mul_dvd_mul_left (m : ℕ) hdvd
  have h7E := Audit.A3416.prove_claim_7 p ((m : ℕ) * L) hmL_pos E hcardE
  obtain ⟨K, hKcard, _⟩ := h7E.2 ((m : ℕ) * d) hmd_pos hmd_dvd
  -- Show (algebraMap F0 E).fieldRange ≤ K using uniqueness in prove_claim_7!
  haveI : Fintype K := Fintype.ofFinite K
  have hKcard' : Fintype.card K = p ^ ((m : ℕ) * d) := by
    rw [← Nat.card_eq_fintype_card]; exact hKcard
  have h7K := Audit.A3416.prove_claim_7 p ((m : ℕ) * d) hmd_pos K hKcard'
  obtain ⟨K0, hK0card, _⟩ := h7K.2 (m : ℕ) hm_pos (dvd_mul_right (m : ℕ) d)
  let K0E : Subfield E := K0.map K.subtype
  have hK0E_card : Nat.card K0E = p ^ (m : ℕ) := by
    have heq : Nat.card K0E = Nat.card K0 :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : K0 => (⟨K.subtype x.1, ⟨x.1, x.2, rfl⟩⟩ : K0E))
        ⟨fun a b h => by
          have hv := congrArg Subtype.val h
          dsimp only at hv
          exact Subtype.ext (K.subtype.injective hv),
         fun ⟨y, ⟨x, hx, hxy⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).symm
    rw [heq, hK0card]
  let F0E : Subfield E := (algebraMap F0 E).fieldRange
  have hF0E_card : Nat.card F0E = p ^ (m : ℕ) := by
    have heq : Nat.card F0E = Nat.card F0 :=
      Nat.card_congr (Equiv.ofBijective
        (fun a : F0 => (⟨algebraMap F0 E a, ⟨a, rfl⟩⟩ : F0E))
        ⟨fun a b h => (algebraMap F0 E).injective (congrArg Subtype.val h),
         fun ⟨y, ⟨a, hay⟩⟩ => ⟨a, Subtype.ext hay⟩⟩).symm
    rw [heq, Nat.card_eq_fintype_card, hcardF0]
  have hF0E_eq_K0E : F0E = K0E := by
    obtain ⟨U, _, hUuniq⟩ := h7E.2 (m : ℕ) hm_pos (dvd_mul_right (m : ℕ) L)
    exact (hUuniq F0E hF0E_card).trans (hUuniq K0E hK0E_card).symm
  have halg_in_K : ∀ a : F0, algebraMap F0 E a ∈ K := by
    intro a
    have hmem : algebraMap F0 E a ∈ F0E := ⟨a, rfl⟩
    rw [hF0E_eq_K0E] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    rw [← hx]
    exact x.2
  -- Now generator g of Kˣ generates K over F0!
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : E := (g : K).1
  let Adj : IntermediateField F0 E := IntermediateField.adjoin F0 ({α} : Set E)
  have hAdj_le_K : (Adj : Set E) ⊆ (K : Set E) := by
    let K_if : IntermediateField F0 E := { K with algebraMap_mem' := halg_in_K }
    have hle : Adj ≤ K_if := IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact (g : K).2)
    exact fun x hx => hle hx
  have hK_le_Adj : (K : Set E) ⊆ (Adj : Set E) := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Adj.zero_mem
    · let u : Kˣ := Units.mk0 ⟨x, hx⟩ (fun h => hx0 (congrArg Subtype.val h))
      obtain ⟨r, hr⟩ := hg u
      have hpow_in : α ^ r ∈ Adj := by
        cases r with
        | ofNat t =>
          simpa using Adj.toSubalgebra.pow_mem (IntermediateField.subset_adjoin F0 _ rfl) t
        | negSucc t =>
          rw [zpow_negSucc]
          exact Adj.inv_mem (Adj.toSubalgebra.pow_mem (IntermediateField.subset_adjoin F0 _ rfl) (t + 1))
      have heq : α ^ r = x := by
        have h1 : ((g ^ r : Kˣ) : K) = (u : K) := congrArg Units.val hr
        have h2 : (((g ^ r : Kˣ) : K) : E) = x := congrArg Subtype.val h1
        rw [← h2]
        cases r with
        | ofNat t => simp [α]
        | negSucc t => simp [α]
      rwa [heq] at hpow_in
  haveI : Fintype Adj := Fintype.ofFinite Adj
  have hAdj_card : Fintype.card Adj = (Fintype.card F0) ^ d := by
    have heq : Fintype.card Adj = Fintype.card K :=
      Fintype.card_congr
        { toFun := fun x => ⟨x.1, hAdj_le_K x.2⟩
          invFun := fun x => ⟨x.1, hK_le_Adj x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, hKcard', hcardF0, ← pow_mul]
  have hAdj_card2 : Fintype.card Adj = (Fintype.card F0) ^ Module.finrank F0 Adj :=
    card_eq_pow_finrank' (F := F0) (E := Adj)
  exact ⟨α, Nat.pow_right_injective Fintype.one_lt_card (hAdj_card2.symm.trans hAdj_card)⟩

-- Main explicit construction over ANY finite field F0 with l = s * ∏_{i < n} nthPrimeMod1 s i
private lemma exists_optimalScalarMSR_general
    (F0 : Type) [Field F0] [Fintype F0] (n k d : ℕ)
    (hk : 0 < k) (hkd : k + 1 ≤ d) (hdn : d + 1 ≤ n) :
    let s := d + 1 - k
    Audit.A3416.HasOptimalScalarMSR F0 n k d
      (s * ∏ i ∈ Finset.range n, Audit.A3416.nthPrimeMod1 s i) := by
  classical
  intro s
  have hs_pos : 0 < s := by omega
  have hs_ne : s ≠ 0 := by omega
  have hs_eq : s = d - k + 1 := by omega
  let ps : Fin n → ℕ := fun j => Audit.A3416.nthPrimeMod1 s j.1
  have hps_prime : ∀ j : Fin n, Nat.Prime (ps j) := fun j => (nthPrimeMod1_spec' hs_ne j.1).1
  have hps_mod : ∀ j : Fin n, ps j ≡ 1 [MOD (d - k + 1)] := fun j => by
    rw [← hs_eq]; exact (nthPrimeMod1_spec' hs_ne j.1).2
  have hps_inj : Function.Injective ps := fun a b h =>
    Fin.ext ((nthPrimeMod1_strictMono' hs_ne).injective h)
  have hprod_eq : ∏ j : Fin n, ps j = ∏ i ∈ Finset.range n, Audit.A3416.nthPrimeMod1 s i := by
    rw [← Fin.prod_univ_eq_prod_range (Audit.A3416.nthPrimeMod1 s) n]
  let L : ℕ := s * ∏ j : Fin n, ps j
  have hL_pos : 0 < L :=
    Nat.mul_pos hs_pos (Finset.prod_pos fun j _ => (hps_prime j).pos)
  obtain ⟨E, _, _, _, hfinE⟩ := exists_fin_ext_of_degree F0 L hL_pos
  have hα_ex : ∀ j : Fin n,
      ∃ a : E, Module.finrank F0 (IntermediateField.adjoin F0 ({a} : Set E)) = ps j := by
    intro j
    have hdvd : ps j ∣ L := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem ps (Finset.mem_univ j)) s
    exact exists_elem_of_finrank_over_F F0 E L (ps j) hL_pos hfinE (hps_prime j).pos hdvd
  choose α hα_deg using hα_ex
  have hα_inj : Function.Injective α := by
    intro a b hab
    have hdeg_eq : ps a = ps b := by rw [← hα_deg a, ← hα_deg b, hab]
    exact hps_inj hdeg_eq
  let F := IntermediateField.adjoin F0 (Set.range α)
  have hF_deg : Module.finrank F0 F = ∏ j : Fin n, ps j := by
    have h8 := Audit.A3416.prove_claim_8 F0 E n α (fun j => Algebra.IsIntegral.isIntegral (α j))
    rw [h8]
    have hcongr : Finset.univ.lcm (fun j : Fin n =>
        Module.finrank F0 (IntermediateField.adjoin F0 ({α j} : Set E))) =
        Finset.univ.lcm ps := by
      congr 1; funext j; exact hα_deg j
    rw [hcongr]
    exact finset_lcm_of_distinct_primes' Finset.univ ps (fun j _ => hps_prime j)
      (fun a _ b _ h => hps_inj h)
  have hE_over_F : Module.finrank F E = d - k + 1 := by
    have hmul := Module.finrank_mul_finrank F0 F E
    rw [hF_deg, hfinE] at hmul
    have hprod_pos : 0 < ∏ j : Fin n, ps j := Finset.prod_pos fun j _ => (hps_prime j).pos
    have hmul' : (∏ j : Fin n, ps j) * Module.finrank F E = (∏ j : Fin n, ps j) * s := by
      rw [hmul, mul_comm]
    have := Nat.eq_of_mul_eq_mul_left hprod_pos hmul'
    omega
  -- Primitive element β of E over F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  let β : E := (g : E)
  have hβ_gen : IntermediateField.adjoin F ({β} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · rw [hx0]; exact (IntermediateField.adjoin F ({β} : Set E)).zero_mem
    · let u : Eˣ := Units.mk0 x hx0
      obtain ⟨r, hr⟩ := hg u
      have hpow : β ^ r ∈ IntermediateField.adjoin F ({β} : Set E) := by
        cases r with
        | ofNat t =>
          rw [Int.ofNat_eq_natCast, zpow_natCast]
          exact (IntermediateField.adjoin F ({β} : Set E)).toSubalgebra.pow_mem
            (IntermediateField.subset_adjoin F _ rfl) t
        | negSucc t =>
          rw [zpow_negSucc]
          exact (IntermediateField.adjoin F ({β} : Set E)).inv_mem
            ((IntermediateField.adjoin F ({β} : Set E)).toSubalgebra.pow_mem
              (IntermediateField.subset_adjoin F _ rfl) (t + 1))
      have heq : β ^ r = x := by
        have h1 : ((g ^ r : Eˣ) : E) = (u : E) := congrArg Units.val hr
        simpa [β, u] using h1
      rwa [heq] at hpow
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_, Audit.A3416.RSCode E n k α,
    RSCode_isMDS' (by omega : k ≤ n) hα_inj, ?_⟩
  · rw [hfinE, ← hprod_eq]
  · intro i R hiR hR
    obtain ⟨hSi_fin, hSi_span⟩ := repair_subspace_over_F F0 k d n hk (by omega) (by omega)
      ps hps_inj hps_prime hps_mod E α hα_deg hE_over_F β hβ_gen i
    let Fi := IntermediateField.adjoin F0 (α '' {j : Fin n | j ≠ i})
    let S₁ : Submodule Fi E := Submodule.span Fi
      {x : E | ∃ (u : Fin (d - k + 1)) (q : Fin ((ps i - 1) / (d - k + 1))),
        x = β ^ u.1 * (α i) ^ (u.1 + q.1 * (d - k + 1))}
    let S₂ : Submodule Fi E := Submodule.span Fi
      {∑ t : Fin (d - k + 1), β ^ t.1 * (α i) ^ (ps i - 1)}
    let Si : Submodule Fi E := S₁ ⊔ S₂
    have hα_in_Fi : ∀ j : Fin n, j ≠ i → α j ∈ Fi := fun j hji =>
      IntermediateField.subset_adjoin F0 _ ⟨j, hji, rfl⟩
    have hrep := RSCode_hasLinearRepair_of_subspace' (F := F0) Fi (by omega : k < d)
      (by omega : d < n) hα_inj i hα_in_Fi Si hSi_span R hiR hR
    have hFi_deg : Module.finrank F0 Fi = ∏ j ∈ Finset.univ.erase i, ps j := by
      let e : Fin (n - 1) ≃ {j : Fin n // j ≠ i} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
      let α' : Fin (n - 1) → E := fun t => α (e t).1
      have hrange : Set.range α' = α '' {j : Fin n | j ≠ i} := by
        ext x
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨(e t).1, (e t).2, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨e.symm ⟨j, hj⟩, by simp [α']⟩
      have hFi_eq : Fi = IntermediateField.adjoin F0 (Set.range α') := by rw [hrange]
      have h8 := Audit.A3416.prove_claim_8 F0 E (n - 1) α' (fun t => Algebra.IsIntegral.isIntegral (α' t))
      rw [hFi_eq, h8]
      have hcongr : Finset.univ.lcm (fun t : Fin (n - 1) =>
          Module.finrank F0 (IntermediateField.adjoin F0 ({α' t} : Set E))) =
          Finset.univ.lcm (fun t : Fin (n - 1) => ps (e t).1) := by
        congr 1; funext t; exact hα_deg (e t).1
      rw [hcongr]
      rw [finset_lcm_of_distinct_primes' Finset.univ (fun t : Fin (n - 1) => ps (e t).1)
        (fun t _ => hps_prime (e t).1)
        (fun a _ b _ hab => e.injective (Subtype.ext (hps_inj hab)))]
      rw [← Finset.prod_coe_sort (Finset.univ.erase i) ps]
      refine Fintype.prod_equiv (e.trans (Equiv.subtypeEquivRight (by simp))) _ _ (fun _ => rfl)
    refine ⟨d * Module.finrank Fi Si * Module.finrank F0 Fi, ?_, hrep⟩
    rw [hSi_fin, hFi_deg, ← hprod_eq]
    have hprod : ps i * ∏ j ∈ Finset.univ.erase i, ps j = ∏ j : Fin n, ps j :=
      Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i)
    calc d * ps i * (∏ j ∈ Finset.univ.erase i, ps j) * s
        = d * (s * (ps i * ∏ j ∈ Finset.univ.erase i, ps j)) := by ring
      _ = d * (s * ∏ j : Fin n, ps j) := by rw [hprod]

-- ============================================================
-- Section 3: Asymptotic lower bound exp((1 - ε) k log k) ≤ ∏_{i < k - 1} p_i
-- ============================================================

private lemma nth_prime_ge_succ (i : ℕ) : i + 1 ≤ Nat.nth Nat.Prime i := by
  induction i with
  | zero =>
    have h0 : Nat.Prime (Nat.nth Nat.Prime 0) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 0
    have := h0.two_le
    omega
  | succ i ih =>
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self i)
    omega

private lemma factorial_le_prod_nth_prime (m : ℕ) :
    m.factorial ≤ ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, mul_comm]
    exact Nat.mul_le_mul ih (nth_prime_ge_succ m)

private lemma exp_lower_bound_factorial (ε : ℝ) (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ k : ℕ, N₁ ≤ k →
      Real.exp ((1 - ε) * (k : ℝ) * Real.log (k : ℝ)) ≤ ((k - 1).factorial : ℝ) := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
  -- Choose N₁ large enough so that:
  --   log k ≥ max (4 / ε) (4 * (-log δ) / ε) and k ≥ max 4 (4 / ε)
  let M : ℝ := max 4 (max (8 / ε) (8 * |Real.log δ| / ε))
  let N₁ : ℕ := max 4 (Nat.ceil (Real.exp M))
  refine ⟨N₁, fun k hk => ?_⟩
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_exp : Real.exp M ≤ (k : ℝ) := by
    have h1 : Nat.ceil (Real.exp M) ≤ k := le_trans (le_max_right _ _) hk
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogk_ge : M ≤ Real.log (k : ℝ) := by
    have := Real.log_le_log (Real.exp_pos M) hk_exp
    rwa [Real.log_exp] at this
  have hlogk_pos : 0 < Real.log (k : ℝ) := by
    have : (4 : ℝ) ≤ M := le_max_left _ _
    linarith
  -- Drop the first a := ⌊δ * k⌋₊ factors of (k - 1)!
  let a : ℕ := Nat.floor (δ * (k : ℝ))
  have ha_le : a ≤ k - 1 := by
    have h1 : (a : ℝ) ≤ δ * (k : ℝ) := Nat.floor_le (by positivity)
    have h2 : δ * (k : ℝ) ≤ (1 / 2) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le2 (by positivity)
    have h3 : (a : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      linarith
    have h4 : (a : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simpa using h3
    exact_mod_cast h4
  have hfac_ge : ((a + 1 : ℕ) : ℝ) ^ (k - 1 - a) ≤ ((k - 1).factorial : ℝ) := by
    have hnat : (a + 1) ^ (k - 1 - a) ≤ (k - 1).factorial := by
      have hfac_prod : (k - 1).factorial = ∏ j ∈ Finset.Icc 1 (k - 1), j := by
        have h := Finset.prod_Ico_id_eq_factorial (k - 1)
        have hIco : Finset.Ico 1 (k - 1 + 1) = Finset.Icc 1 (k - 1) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [← h, hIco]
      rw [hfac_prod]
      have hsub : Finset.Icc (a + 1) (k - 1) ⊆ Finset.Icc 1 (k - 1) := by
        intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      have h1 : ∏ j ∈ Finset.Icc (a + 1) (k - 1), j ≤ ∏ j ∈ Finset.Icc 1 (k - 1), j :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun j hj _ => (Finset.mem_Icc.mp hj).1)
      have h2 : (a + 1) ^ (k - 1 - a) ≤ ∏ j ∈ Finset.Icc (a + 1) (k - 1), j := by
        have hcard : (Finset.Icc (a + 1) (k - 1)).card = k - 1 - a := by
          rw [Nat.card_Icc]; omega
        calc (a + 1) ^ (k - 1 - a)
            = ∏ _j ∈ Finset.Icc (a + 1) (k - 1), (a + 1) := by rw [Finset.prod_const, hcard]
          _ ≤ ∏ j ∈ Finset.Icc (a + 1) (k - 1), j :=
              Finset.prod_le_prod' fun j hj => (Finset.mem_Icc.mp hj).1
      exact h2.trans h1
    exact_mod_cast hnat
  have hbase_gt : δ * (k : ℝ) < ((a + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (δ * (k : ℝ))
  have hexp_ge : (1 - δ) * (k : ℝ) - 1 ≤ ((k - 1 - a : ℕ) : ℝ) := by
    have h1 : (a : ℝ) ≤ δ * (k : ℝ) := Nat.floor_le (by positivity)
    rw [Nat.cast_sub ha_le, Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    linarith
  have hlog_base : Real.log (δ * (k : ℝ)) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (le_of_lt hbase_gt)
  have hlog_prod : Real.log (δ * (k : ℝ)) = Real.log δ + Real.log (k : ℝ) :=
    Real.log_mul hδ_pos.ne' hk_pos.ne'
  have hlog_base_pos : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
    exact this
  have hlog_dk_pos : 0 ≤ Real.log (δ * (k : ℝ)) := by
    rw [hlog_prod]
    have h1 : 8 * |Real.log δ| / ε ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : |Real.log δ| ≤ (ε / 8) * Real.log (k : ℝ) := by
      have : 8 * |Real.log δ| / ε ≤ Real.log (k : ℝ) := le_trans h1 hlogk_ge
      rw [div_le_iff₀ hε] at this
      linarith
    have h3 : -Real.log δ ≤ |Real.log δ| := neg_le_abs _
    have h4 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
      have : (4 : ℝ) ≤ M := le_max_left _ _; linarith
    have h5 : (ε / 8) ≤ 1 ∨ 1 < (ε / 8) := le_or_gt _ _
    -- Actually simpler: if δ = 1/2, |log δ| < 1 < log k; if δ = ε/2, use |log δ| ≤ (ε/8) log k when ε ≤ 2!
    by_cases hε2 : ε ≤ 2
    · nlinarith
    · have hδ_half : δ = 1 / 2 := min_eq_right (by linarith)
      have hlog2 : -Real.log (1 / 2 : ℝ) < 1 := by
        rw [one_div, Real.log_inv, neg_neg]
        exact Real.log_two_lt_d9.trans (by norm_num)
      rw [hδ_half]; linarith
  have hbound : (1 - ε) * (k : ℝ) * Real.log (k : ℝ) ≤
      ((k - 1 - a : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := by
    have hstep1 : ((1 - δ) * (k : ℝ) - 1) * Real.log (δ * (k : ℝ)) ≤
        ((k - 1 - a : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := by
      calc ((1 - δ) * (k : ℝ) - 1) * Real.log (δ * (k : ℝ))
          ≤ ((k - 1 - a : ℕ) : ℝ) * Real.log (δ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp_ge hlog_dk_pos
        _ ≤ ((k - 1 - a : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_base (Nat.cast_nonneg _)
    refine le_trans ?_ hstep1
    rw [hlog_prod]
    -- Show (1 - ε) k log k ≤ ((1 - δ) k - 1) (log δ + log k)
    have hM1 : 8 / ε ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM2 : 8 * |Real.log δ| / ε ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlog_ge_8 : 8 / ε ≤ Real.log (k : ℝ) := le_trans hM1 hlogk_ge
    have hlog_ge_abs : 8 * |Real.log δ| / ε ≤ Real.log (k : ℝ) := le_trans hM2 hlogk_ge
    have hk_ge_M : M ≤ (k : ℝ) := by
      have : M ≤ Real.exp M := le_trans (by linarith) (Real.add_one_le_exp M)
      linarith
    have hk_ge_8 : 8 / ε ≤ (k : ℝ) := le_trans hM1 hk_ge_M
    have hterm1 : (1 : ℝ) ≤ (ε / 8) * (k : ℝ) := by
      rw [div_le_iff₀ hε] at hk_ge_8; linarith
    have hterm2 : |Real.log δ| ≤ (ε / 8) * Real.log (k : ℝ) := by
      rw [div_le_iff₀ hε] at hlog_ge_abs; linarith
    have hneg_logδ : -Real.log δ ≤ (ε / 8) * Real.log (k : ℝ) :=
      (neg_le_abs _).trans hterm2
    have h1mδ : (1 - δ) * (k : ℝ) - 1 ≥ 0 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      nlinarith
    have hprod_le : (1 - δ) * (k : ℝ) - 1 ≤ (k : ℝ) := by nlinarith
    -- ((1 - δ) k - 1) * log δ ≥ - k * (ε / 8) * log k
    have hA : -((ε / 8) * (k : ℝ) * Real.log (k : ℝ)) ≤ ((1 - δ) * (k : ℝ) - 1) * Real.log δ := by
      have hneg1 : -((ε / 8) * Real.log (k : ℝ)) ≤ Real.log δ := by linarith
      have hpos1 : 0 ≤ (ε / 8) * Real.log (k : ℝ) := by positivity
      calc -((ε / 8) * (k : ℝ) * Real.log (k : ℝ))
          = (k : ℝ) * -((ε / 8) * Real.log (k : ℝ)) := by ring
        _ ≤ ((1 - δ) * (k : ℝ) - 1) * -((ε / 8) * Real.log (k : ℝ)) := by nlinarith
        _ ≤ ((1 - δ) * (k : ℝ) - 1) * Real.log δ :=
            mul_le_mul_of_nonneg_left hneg1 h1mδ
    have hB : (1 - ε / 2 - ε / 8) * (k : ℝ) * Real.log (k : ℝ) ≤
        ((1 - δ) * (k : ℝ) - 1) * Real.log (k : ℝ) := by
      have hcoef : (1 - ε / 2 - ε / 8) * (k : ℝ) ≤ (1 - δ) * (k : ℝ) - 1 := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoef hlogk_pos.le
    nlinarith
  calc Real.exp ((1 - ε) * (k : ℝ) * Real.log (k : ℝ))
      ≤ Real.exp (((k - 1 - a : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr hbound
    _ = ((a + 1 : ℕ) : ℝ) ^ (k - 1 - a) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ ((k - 1).factorial : ℝ) := hfac_ge

-- ============================================================
-- Section 4: Asymptotic upper bound s * ∏_{i < n} p_i^(s) ≤ exp((1 + ε) n log n)
-- ============================================================

private lemma nthPrimeMod1_le_of_card_ge {s n M : ℕ} (hs : s ≠ 0)
    (hcard : n ≤ ((Finset.Ioc 0 M).filter (fun p => p.Prime ∧ p ≡ 1 [MOD s])).card) :
    ∀ i < n, Audit.A3416.nthPrimeMod1 s i ≤ M := by
  intro i hi
  by_contra hgt
  push Not at hgt
  have hsub : (Finset.Ioc 0 M).filter (fun p => p.Prime ∧ p ≡ 1 [MOD s]) ⊆
      (Finset.range i).image (Audit.A3416.nthPrimeMod1 s) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨_, hpM⟩, hpPrime, hpMod⟩ := hp
    have hp_lt : p < Audit.A3416.nthPrimeMod1 s i := lt_of_le_of_lt hpM hgt
    have hj_lt : Nat.count (fun q => q.Prime ∧ q ≡ 1 [MOD s]) p < i := by
      by_contra hge
      push Not at hge
      have hle := (nthPrimeMod1_strictMono' hs).monotone hge
      have heq : Audit.A3416.nthPrimeMod1 s (Nat.count (fun q => q.Prime ∧ q ≡ 1 [MOD s]) p) = p :=
        Nat.nth_count (⟨hpPrime, hpMod⟩ : (fun q => q.Prime ∧ q ≡ 1 [MOD s]) p)
      rw [heq] at hle
      omega
    exact Finset.mem_image.mpr ⟨Nat.count (fun q => q.Prime ∧ q ≡ 1 [MOD s]) p,
      Finset.mem_range.mpr hj_lt,
      Nat.nth_count (⟨hpPrime, hpMod⟩ : (fun q => q.Prime ∧ q ≡ 1 [MOD s]) p)⟩
  have hle_i : ((Finset.Ioc 0 M).filter (fun p => p.Prime ∧ p ≡ 1 [MOD s])).card ≤ i :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  omega

private lemma prod_nthPrimeMod1_le_exp (s : ℕ) (hs : 2 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n →
      ((s * ∏ i ∈ Finset.range n, Audit.A3416.nthPrimeMod1 s i : ℕ) : ℝ) ≤
        Real.exp ((1 + ε) * (n : ℝ) * Real.log (n : ℝ)) := by
  haveI : NeZero s := ⟨by omega⟩
  have hs_ne : s ≠ 0 := by omega
  have hφ_pos : (0 : ℝ) < (Nat.totient s : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htend := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := s) (a := 1) (Nat.coprime_one_left s)
  have hev := (tendsto_order.mp htend).1 (1 / (2 * (Nat.totient s : ℝ))) (by
    rw [one_div, inv_lt_inv₀ (by positivity) hφ_pos]; linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  let M : ℝ := max 4 (max (6 * (Nat.totient s : ℝ)) (max ((8 / ε) ^ 2) (2 * Real.log (s : ℝ) / ε)))
  let N₂ : ℕ := max 4 (max (Nat.ceil (max X₀ 1)) (Nat.ceil (Real.exp M)))
  refine ⟨N₂, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_exp : Real.exp M ≤ (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp M) ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogn_ge : M ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos M) hn_exp
    rwa [Real.log_exp] at this
  have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ge
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  let x : ℝ := (n : ℝ) * (Real.log (n : ℝ)) ^ 2
  have hx_ge_n : (n : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    dsimp only [x]; nlinarith
  have hx_ge_X0 : X₀ ≤ x := by
    have h1 : Nat.ceil (max X₀ 1) ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have h2 : max X₀ 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith [le_max_left X₀ 1]
  have hx_pos : 0 < x := by positivity
  have hlogx_eq : Real.log x = Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ)) := by
    dsimp only [x]
    rw [Real.log_mul hn_pos.ne' (pow_ne_zero 2 hlogn_pos.ne'), Real.log_pow]
    ring
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hlogn_pos
    linarith
  have hlogx_le : Real.log x ≤ 3 * Real.log (n : ℝ) := by
    rw [hlogx_eq]; linarith
  have hlogx_pos : 0 < Real.log x := by
    apply Real.log_pos
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hpi_lb := hX₀ x hx_ge_X0
  have hpi_ge_n : (n : ℝ) ≤ (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD s])).card : ℝ) := by
    have hmul : x / (2 * (Nat.totient s : ℝ) * Real.log x) ≤
        (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD s])).card : ℝ) := by
      have h1 : 1 / (2 * (Nat.totient s : ℝ)) * x / Real.log x ≤
          (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD s])).card : ℝ) := by
        rw [div_le_iff₀ hlogx_pos]
        have h2 := (lt_div_iff₀ hx_pos).mp hpi_lb
        linarith
      calc x / (2 * (Nat.totient s : ℝ) * Real.log x)
          = 1 / (2 * (Nat.totient s : ℝ)) * x / Real.log x := by field_simp
        _ ≤ _ := h1
    refine le_trans ?_ hmul
    rw [le_div_iff₀ (by positivity)]
    have hlog6 : 6 * (Nat.totient s : ℝ) ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogn_ge)
    dsimp only [x]
    calc (n : ℝ) * (2 * (Nat.totient s : ℝ) * Real.log x)
        ≤ (n : ℝ) * (2 * (Nat.totient s : ℝ) * (3 * Real.log (n : ℝ))) := by
          gcongr
      _ = (n : ℝ) * (6 * (Nat.totient s : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ) := by
          gcongr
      _ = (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
  have hpi_ge_n_nat : n ≤ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD s])).card := by
    exact_mod_cast hpi_ge_n
  have hp_le : ∀ i < n, (Audit.A3416.nthPrimeMod1 s i : ℝ) ≤ x := by
    intro i hi
    have h1 := nthPrimeMod1_le_of_card_ge hs_ne hpi_ge_n_nat i hi
    have h2 : (Audit.A3416.nthPrimeMod1 s i : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le hx_pos.le)
  -- Bound product by x ^ n and take logs!
  have hprod_le : ((s * ∏ i ∈ Finset.range n, Audit.A3416.nthPrimeMod1 s i : ℕ) : ℝ) ≤
      (s : ℝ) * x ^ n := by
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg s)
    calc (∏ i ∈ Finset.range n, (Audit.A3416.nthPrimeMod1 s i : ℝ))
        ≤ ∏ _i ∈ Finset.range n, x := by
          gcongr with i hi
          exact hp_le i (Finset.mem_range.mp hi)
      _ = x ^ n := by simp
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hlog_bound : Real.log ((s : ℝ) * x ^ n) ≤ (1 + ε) * (n : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_mul hs_pos.ne' (pow_ne_zero n hx_pos.ne'), Real.log_pow, hlogx_eq]
    -- Show 2 * log(log n) ≤ (ε / 2) * log n via log t = 2 log(sqrt t) ≤ 2 sqrt t!
    have hloglog_sqrt : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogn_pos.le
      have h1 : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]
        push_cast
        ring
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogn_pos)
      linarith
    have hsqrt_le : 4 * Real.sqrt (Real.log (n : ℝ)) ≤ (ε / 2) * Real.log (n : ℝ) := by
      have h8 : (8 / ε) ^ 2 ≤ Real.log (n : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogn_ge))
      have hsq8 : 8 / ε ≤ Real.sqrt (Real.log (n : ℝ)) := by
        have := Real.sqrt_le_sqrt h8
        rwa [Real.sqrt_sq (by positivity)] at this
      have hmul : (8 / ε) * Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsq8 (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hlogn_pos.le] at hmul
      have hmul' : 8 * Real.sqrt (Real.log (n : ℝ)) ≤ ε * Real.log (n : ℝ) := by
        have : (8 / ε) * Real.sqrt (Real.log (n : ℝ)) * ε ≤ Real.log (n : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hmul hε.le
        have hsimpl : (8 / ε) * Real.sqrt (Real.log (n : ℝ)) * ε = 8 * Real.sqrt (Real.log (n : ℝ)) := by
          field_simp
        linarith
      linarith
    have hlogs_le : Real.log (s : ℝ) ≤ (ε / 2) * (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : 2 * Real.log (s : ℝ) / ε ≤ Real.log (n : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogn_ge))
      have h2 : 2 * Real.log (s : ℝ) ≤ ε * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hε] at h1; linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hpos_el : 0 ≤ ε * Real.log (n : ℝ) := by positivity
      nlinarith
    nlinarith
  calc ((s * ∏ i ∈ Finset.range n, Audit.A3416.nthPrimeMod1 s i : ℕ) : ℝ)
      ≤ (s : ℝ) * x ^ n := hprod_le
    _ = Real.exp (Real.log ((s : ℝ) * x ^ n)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp ((1 + ε) * (n : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_bound

-- ============================================================
-- Section 5: Final assembly of Audit.A3416.claim_12
-- ============================================================

theorem solution : Audit.A3416.claim_12 := by
  constructor
  · intro s hs ε hε
    obtain ⟨N₁, hN₁⟩ := exp_lower_bound_factorial ε hε
    obtain ⟨N₂, hN₂⟩ := prod_nthPrimeMod1_le_exp s hs ε hε
    refine ⟨max N₁ N₂, fun n k d hk hkN hkd hdn hds F _ _ => ?_⟩
    constructor
    · intro l hl
      obtain ⟨E, _, _, _, hfinE, C, hMDS, hrep⟩ := hl
      rw [← hfinE] at hrep
      have h6 := Audit.A3416.prove_claim_6 F E n k d hkd hdn C hMDS hrep
      rw [hfinE] at h6
      have hfac := factorial_le_prod_nth_prime (k - 1)
      have hle : ((k - 1).factorial : ℝ) ≤ (l : ℝ) := by exact_mod_cast hfac.trans h6
      exact (hN₁ k (le_trans (le_max_left _ _) hkN)).trans hle
    · refine ⟨s * ∏ i ∈ Finset.range n, Audit.A3416.nthPrimeMod1 s i, ?_, ?_⟩
      · have hmsr := exists_optimalScalarMSR_general F n k d hk hkd hdn
        simpa only [hds] using hmsr
      · exact hN₂ n (by omega)
  · refine ⟨2, fun F _ _ n k d hk hkd hdn hs => ?_⟩
    exact ⟨(d + 1 - k) * ∏ i ∈ Finset.range n, Audit.A3416.nthPrimeMod1 (d + 1 - k) i,
      exists_optimalScalarMSR_general F n k d hk hkd hdn, le_rfl⟩

end Sub.S6460
