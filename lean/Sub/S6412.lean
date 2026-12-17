import Audit.A4037
import Audit.A4037s137

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6412

private lemma c137_two_eq_zero : (2 : Audit.A4037.QfrFourField) = 0 := by
  haveI : CharP Audit.A4037.QfrFourField 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    infer_instance
  exact CharP.cast_eq_zero Audit.A4037.QfrFourField 2

private lemma c137_char2_qfr (x : Audit.A4037.QfrFourField) : x + x = 0 := by
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [c137_two_eq_zero, zero_mul]

private lemma c137_exists_prim :
    ∃ α : Audit.A4037.QfrFourField, α ^ 2 = 1 + α := by
  obtain ⟨α, h0, h1⟩ := Audit.A4037.qfrChooseNontrivialUnit
  refine ⟨α, ?_⟩
  letI : Fintype Audit.A4037.QfrFourField := Fintype.ofFinite _
  have hcard : Fintype.card Audit.A4037.QfrFourField = 4 := by
    rw [← Nat.card_eq_fintype_card]
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact GaloisField.card 2 2 (by decide : (2 : ℕ) ≠ 0)
  have hpow : α ^ 3 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one α h0
    rw [hcard] at h
    exact h
  have hfac : (α - 1) * (α ^ 2 + α + 1) = 0 := by
    calc (α - 1) * (α ^ 2 + α + 1) = α ^ 3 - 1 := by ring
      _ = 0 := by rw [hpow, sub_self]
  have hne : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hzero : α ^ 2 + α + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
  have hadd : α ^ 2 + (1 + α) = 0 := by
    calc α ^ 2 + (1 + α) = α ^ 2 + α + 1 := by ring
      _ = 0 := hzero
  calc α ^ 2 = α ^ 2 + 0 := (add_zero _).symm
    _ = α ^ 2 + ((1 + α) + (1 + α)) := by rw [c137_char2_qfr (1 + α)]
    _ = (α ^ 2 + (1 + α)) + (1 + α) := by ring
    _ = 1 + α := by rw [hadd, zero_add]

private lemma c137_gf4_mul_re (x y : Audit.A4037s137.GF4) :
    (x * y).re = x.re * y.re + x.im * y.im := by
  revert x y
  decide

private lemma c137_gf4_mul_im (x y : Audit.A4037s137.GF4) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := by
  revert x y
  decide

private noncomputable def c137_z2ToQfr : ZMod 2 →+* Audit.A4037.QfrFourField := by
  haveI : CharP Audit.A4037.QfrFourField 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    infer_instance
  exact ZMod.castHom (dvd_refl 2) Audit.A4037.QfrFourField

private noncomputable def c137_gf4ToQfrHom (α : Audit.A4037.QfrFourField)
    (hα : α ^ 2 = 1 + α) : Audit.A4037s137.GF4 →+* Audit.A4037.QfrFourField where
  toFun x := c137_z2ToQfr x.re + c137_z2ToQfr x.im * α
  map_one' := by
    change c137_z2ToQfr 1 + c137_z2ToQfr 0 * α = 1
    simp
  map_zero' := by
    change c137_z2ToQfr 0 + c137_z2ToQfr 0 * α = 0
    simp
  map_add' := by
    intro x y
    change c137_z2ToQfr (x.re + y.re) + c137_z2ToQfr (x.im + y.im) * α =
      (c137_z2ToQfr x.re + c137_z2ToQfr x.im * α) +
        (c137_z2ToQfr y.re + c137_z2ToQfr y.im * α)
    rw [map_add, map_add]
    ring
  map_mul' := by
    intro x y
    rw [c137_gf4_mul_re, c137_gf4_mul_im]
    simp only [map_add, map_mul]
    calc c137_z2ToQfr x.re * c137_z2ToQfr y.re + c137_z2ToQfr x.im * c137_z2ToQfr y.im +
          (c137_z2ToQfr x.re * c137_z2ToQfr y.im + c137_z2ToQfr x.im * c137_z2ToQfr y.re +
            c137_z2ToQfr x.im * c137_z2ToQfr y.im) * α
        = c137_z2ToQfr x.re * c137_z2ToQfr y.re +
          (c137_z2ToQfr x.re * c137_z2ToQfr y.im + c137_z2ToQfr x.im * c137_z2ToQfr y.re) * α +
          c137_z2ToQfr x.im * c137_z2ToQfr y.im * (1 + α) := by ring
      _ = c137_z2ToQfr x.re * c137_z2ToQfr y.re +
          (c137_z2ToQfr x.re * c137_z2ToQfr y.im + c137_z2ToQfr x.im * c137_z2ToQfr y.re) * α +
          c137_z2ToQfr x.im * c137_z2ToQfr y.im * α ^ 2 := by rw [hα]
      _ = (c137_z2ToQfr x.re + c137_z2ToQfr x.im * α) *
          (c137_z2ToQfr y.re + c137_z2ToQfr y.im * α) := by ring

private noncomputable def c137_fieldEquiv :
    Audit.A4037.QfrFourField ≃+* Audit.A4037s137.GF4 := by
  letI : Fintype Audit.A4037.QfrFourField := Fintype.ofFinite _
  let α := Classical.choose c137_exists_prim
  have hα : α ^ 2 = 1 + α := Classical.choose_spec c137_exists_prim
  let f := c137_gf4ToQfrHom α hα
  have hcard1 : Fintype.card Audit.A4037s137.GF4 = 4 := by decide
  have hcard2 : Fintype.card Audit.A4037.QfrFourField = 4 := by
    rw [← Nat.card_eq_fintype_card]
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact GaloisField.card 2 2 (by decide : (2 : ℕ) ≠ 0)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard1.trans hcard2.symm⟩
  exact (RingEquiv.ofBijective f hbij).symm

private noncomputable def c137_conjLaurentGF4 (n : ℕ) (κ : Audit.A4037s137.GF4)
    (g : Polynomial Audit.A4037s137.GF4) : Polynomial Audit.A4037s137.GF4 :=
  Polynomial.C (Audit.A4037s137.conj4 (g.coeff 0)) +
    ∑ j ∈ Finset.Ico 1 n,
      Polynomial.C (κ⁻¹ * Audit.A4037s137.conj4 (g.coeff (n - j))) * Polynomial.X ^ j

private lemma c137_xInv_pow (n : ℕ) (κ : Audit.A4037s137.GF4) (hκ : κ ≠ 0)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) :
    (Audit.A4037s137.quotMk n κ (Polynomial.C κ⁻¹ * Polynomial.X ^ (n - 1))) ^ j =
      Audit.A4037s137.quotMk n κ (Polynomial.C κ⁻¹ * Polynomial.X ^ (n - j)) := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk1 : 1 ≤ k := by omega
      have hkn : k < n := by omega
      rw [pow_succ, ih hk1 hkn, ← map_mul]
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      refine ⟨Polynomial.C (κ⁻¹ * κ⁻¹) * Polynomial.X ^ (n - (k + 1)), ?_⟩
      have hexp : n - k + (n - 1) = n + (n - (k + 1)) := by omega
      have hsub :
          Polynomial.C κ⁻¹ * Polynomial.X ^ (n - k) * (Polynomial.C κ⁻¹ * Polynomial.X ^ (n - 1)) -
            Polynomial.C κ⁻¹ * Polynomial.X ^ (n - (k + 1)) =
          (Polynomial.X ^ n - Polynomial.C κ) *
            (Polynomial.C (κ⁻¹ * κ⁻¹) * Polynomial.X ^ (n - (k + 1))) := by
        have h1 :
            Polynomial.C κ⁻¹ * Polynomial.X ^ (n - k) *
              (Polynomial.C κ⁻¹ * Polynomial.X ^ (n - 1)) =
            Polynomial.C (κ⁻¹ * κ⁻¹) * Polynomial.X ^ (n - k + (n - 1)) := by
          rw [map_mul, pow_add]
          ring
        have h2 : κ * (κ⁻¹ * κ⁻¹) = κ⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
        rw [h1, hexp, pow_add]
        calc Polynomial.C (κ⁻¹ * κ⁻¹) * (Polynomial.X ^ n * Polynomial.X ^ (n - (k + 1))) -
              Polynomial.C κ⁻¹ * Polynomial.X ^ (n - (k + 1))
            = Polynomial.C (κ⁻¹ * κ⁻¹) * (Polynomial.X ^ n * Polynomial.X ^ (n - (k + 1))) -
              Polynomial.C (κ * (κ⁻¹ * κ⁻¹)) * Polynomial.X ^ (n - (k + 1)) := by rw [h2]
          _ = (Polynomial.X ^ n - Polynomial.C κ) *
              (Polynomial.C (κ⁻¹ * κ⁻¹) * Polynomial.X ^ (n - (k + 1))) := by
            simp only [Polynomial.C_mul]
            ring
      simpa [Audit.A4037s137.modPoly] using hsub

private lemma c137_gBarInv_eq_quotMk (n : ℕ) (hn : 1 ≤ n) (κ : Audit.A4037s137.GF4)
    (hκ : κ ≠ 0) (g : Polynomial Audit.A4037s137.GF4) :
    Audit.A4037s137.gBarInv n κ g =
      Audit.A4037s137.quotMk n κ (c137_conjLaurentGF4 n κ g) := by
  unfold Audit.A4037s137.gBarInv c137_conjLaurentGF4
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, mul_one, map_add, map_sum]
  refine congrArg
    (fun t => Audit.A4037s137.quotMk n κ (Polynomial.C (Audit.A4037s137.conj4 (g.coeff 0))) + t) ?_
  have hstep :
      ∑ j ∈ Finset.Ico 1 n,
        Audit.A4037s137.quotMk n κ (Polynomial.C (Audit.A4037s137.conj4 (g.coeff j))) *
          Audit.A4037s137.quotMk n κ (Polynomial.C κ⁻¹ * Polynomial.X ^ (n - 1)) ^ j =
      ∑ j ∈ Finset.Ico 1 n,
        Audit.A4037s137.quotMk n κ
          (Polynomial.C (κ⁻¹ * Audit.A4037s137.conj4 (g.coeff j)) * Polynomial.X ^ (n - j)) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    rw [c137_xInv_pow n κ hκ j hj1 hjn, ← map_mul]
    refine congrArg (Audit.A4037s137.quotMk n κ) ?_
    simp only [Polynomial.C_mul]
    ring
  rw [hstep]
  refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    dsimp only at hab
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk
    refine ⟨n - k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
    dsimp only
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    have hnn : n - (n - j) = j := by omega
    rw [hnn]

private noncomputable def c137_polyMap :
    Audit.A4037.QfrPoly →+* Polynomial Audit.A4037s137.GF4 :=
  Polynomial.mapRingHom c137_fieldEquiv.toRingHom

private noncomputable def c137_polyMapInv :
    Polynomial Audit.A4037s137.GF4 →+* Audit.A4037.QfrPoly :=
  Polynomial.mapRingHom c137_fieldEquiv.symm.toRingHom

private lemma c137_polyMap_left_inv (p : Audit.A4037.QfrPoly) :
    c137_polyMapInv (c137_polyMap p) = p := by
  ext j
  simp [c137_polyMap, c137_polyMapInv, Polynomial.coeff_map]

private lemma c137_map_modPoly (n : ℕ) (κ : Audit.A4037.QfrFourField) :
    c137_polyMap (Polynomial.X ^ n - Polynomial.C κ) =
      Audit.A4037s137.modPoly n (c137_fieldEquiv κ) := by
  simp [c137_polyMap, Audit.A4037s137.modPoly]

private lemma c137_map_dag (n : ℕ) (κ : Audit.A4037.QfrFourField) (g : Audit.A4037.QfrPoly) :
    c137_polyMap (Audit.A4037.qfrPrintedDag n κ g) =
      Audit.A4037s137.gDagger n (c137_fieldEquiv κ) (c137_polyMap g) := by
  unfold Audit.A4037.qfrPrintedDag Audit.A4037s137.gDagger Audit.A4037s137.conj4
  simp only [c137_polyMap, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, Polynomial.coeff_map]

private lemma c137_map_conjLaurent (n : ℕ) (κ : Audit.A4037.QfrFourField)
    (g : Audit.A4037.QfrPoly) :
    c137_polyMap (Audit.A4037.qfrConjLaurentResidue n κ g) =
      c137_conjLaurentGF4 n (c137_fieldEquiv κ) (c137_polyMap g) := by
  unfold Audit.A4037.qfrConjLaurentResidue c137_conjLaurentGF4 Audit.A4037s137.conj4
  simp only [c137_polyMap, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_inv₀, map_pow, Polynomial.coeff_map]

private lemma c137_odd_pos {n : ℕ} (hn : Odd n) : 1 ≤ n := by
  obtain ⟨k, rfl⟩ := hn
  omega

theorem solution : Audit.A4037.claim_137 ↔ Audit.A4037s137.claim_1 := by
  constructor
  · intro h n hn κ hκ g _
    have hn1 : 1 ≤ n := c137_odd_pos hn
    let κ0 : Audit.A4037.QfrFourField := c137_fieldEquiv.symm κ
    have hκ0 : κ0 ≠ 0 := by
      intro hz
      apply hκ
      have := congrArg c137_fieldEquiv hz
      simpa [κ0] using this
    have hdiv := h n hn κ0 hκ0 1 (one_dvd _) (by simp; omega)
    have hdag1 : Audit.A4037.qfrPrintedDag n κ0 1 = Polynomial.C κ0 := by
      unfold Audit.A4037.qfrPrintedDag
      have hsum :
          ∑ j ∈ Finset.Ico 1 n,
            Polynomial.C ((1 : Audit.A4037.QfrPoly).coeff (n - j) ^ 2) * Polynomial.X ^ j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hnj : n - j ≠ 0 := by
          have := Finset.mem_Ico.mp hj
          omega
        simp [Polynomial.coeff_one, hnj]
      rw [hsum, add_zero]
      simp
    have hres1 : Audit.A4037.qfrConjLaurentResidue n κ0 1 = Polynomial.C 1 := by
      unfold Audit.A4037.qfrConjLaurentResidue
      have hsum :
          ∑ j ∈ Finset.Ico 1 n,
            Polynomial.C (κ0⁻¹ * (1 : Audit.A4037.QfrPoly).coeff (n - j) ^ 2) *
              Polynomial.X ^ j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hnj : n - j ≠ 0 := by
          have := Finset.mem_Ico.mp hj
          omega
        simp [Polynomial.coeff_one, hnj]
      rw [hsum, add_zero]
      simp
    rw [hdag1, hres1, ← map_sub] at hdiv
    have hκ0_eq : κ0 = 1 := by
      by_contra hne
      have hcne : Polynomial.C (κ0 - 1) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hne)
      have hdegle := Polynomial.natDegree_le_of_dvd hdiv hcne
      have hdegL : (Polynomial.X ^ n - Polynomial.C κ0).natDegree = n := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow n
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          omega
      rw [hdegL, Polynomial.natDegree_C] at hdegle
      omega
    have hκ1 : κ = 1 := by
      have := congrArg c137_fieldEquiv hκ0_eq
      simpa [κ0] using this
    subst hκ1
    rw [c137_gBarInv_eq_quotMk n hn1 1 one_ne_zero g]
    refine congrArg (Audit.A4037s137.quotMk n 1) ?_
    unfold Audit.A4037s137.gDagger c137_conjLaurentGF4
    simp
  · intro h n hn κ hκ g _ hdeg
    have hn1 : 1 ≤ n := c137_odd_pos hn
    have hκ' : c137_fieldEquiv κ ≠ 0 := by
      intro hz
      exact hκ (c137_fieldEquiv.injective (hz.trans (map_zero c137_fieldEquiv).symm))
    let g' := c137_polyMap g
    have hg' : ∀ j : ℕ, n ≤ j → g'.coeff j = 0 := by
      intro j hj
      have hlt : g.natDegree < j := lt_of_lt_of_le hdeg hj
      simp [g', c137_polyMap, Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    have hq := h n hn (c137_fieldEquiv κ) hκ' g' hg'
    rw [c137_gBarInv_eq_quotMk n hn1 (c137_fieldEquiv κ) hκ' g'] at hq
    have hmem := Ideal.Quotient.eq.mp hq
    have hdiv' :
        Audit.A4037s137.modPoly n (c137_fieldEquiv κ) ∣
          (Audit.A4037s137.gDagger n (c137_fieldEquiv κ) g' -
            c137_conjLaurentGF4 n (c137_fieldEquiv κ) g') :=
      Ideal.mem_span_singleton.mp hmem
    rw [← c137_map_modPoly, ← c137_map_dag, ← c137_map_conjLaurent, ← map_sub] at hdiv'
    obtain ⟨q, hqeq⟩ := hdiv'
    refine ⟨c137_polyMapInv q, ?_⟩
    have hback := congrArg c137_polyMapInv hqeq
    rw [map_mul, c137_polyMap_left_inv, c137_polyMap_left_inv] at hback
    exact hback

end Sub.S6412
