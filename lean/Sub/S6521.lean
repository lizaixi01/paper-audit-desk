import Mathlib
import Audit.A2386

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6521

-- Proof of Audit.A2386.claim_1 (Sun's determinant congruence mod n^2)

private lemma dvd_det_of_rows_dvd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n)) (q : ℤ) (hS : ∀ i ∈ S, ∀ j, q ∣ M i j) :
    q ^ S.card ∣ M.det := by
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => ?_
  apply dvd_mul_of_dvd_right
  have hprod : ∏ i : Fin n, M (σ i) i = ∏ i : Fin n, M i (σ⁻¹ i) := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp
  rw [hprod, ← Finset.prod_mul_prod_compl S]
  apply dvd_mul_of_dvd_left
  have hq : q ^ S.card = ∏ _i ∈ S, q := by simp
  rw [hq]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => hS i hi (σ⁻¹ i)

private def subShiftMat (n p : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 1 else if i.val = j.val + p then -1 else 0

private lemma det_subShiftMat (n p : ℕ) (hp : 0 < p) : (subShiftMat n p).det = 1 := by
  have hlow : (subShiftMat n p).BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp only [OrderDual.toDual_lt_toDual] at hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := ne_of_lt hij
    simp only [subShiftMat, if_neg hne]
    have hne2 : i.val ≠ j.val + p := by omega
    rw [if_neg hne2]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  simp [subShiftMat]

private lemma mul_subShiftMat_row {n p : ℕ} (hp : 0 < p) (M : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) (hi : p ≤ i.val) :
    (subShiftMat n p * M) i j = M i j - M ⟨i.val - p, by have := i.isLt; omega⟩ j := by
  let k : Fin n := ⟨i.val - p, by have := i.isLt; omega⟩
  have hki : k ≠ i := fun h => by
    have := congrArg Fin.val h; simp only [k] at this; omega
  have hval : i.val = k.val + p := by simp only [k]; omega
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase _ _ hkmem]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase k, subShiftMat n p i x * M x j = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
    have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hne1 : i ≠ x := hxi.symm
    have hne2 : i.val ≠ x.val + p := fun h => hxk (Fin.ext (by simp only [k]; omega))
    simp [subShiftMat, hne1, hne2]
  rw [hrest, add_zero]
  have h1 : subShiftMat n p i i = 1 := by simp [subShiftMat]
  have h2 : subShiftMat n p i k = -1 := by simp [subShiftMat, hki.symm, hval]
  rw [h1, h2]
  ring

private def sunMat (n : ℕ) (c d : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((i.val : ℤ) ^ 2 + c * (i.val : ℤ) * (j.val : ℤ) + d * (j.val : ℤ) ^ 2) ^ (n - 2)

private lemma sunMat_n4 (c d : ℤ) : ((4 : ℤ) ^ 2) ∣ (sunMat 4 c d).det := by
  let L := subShiftMat 4 2
  have hdet : (L * sunMat 4 c d).det = (sunMat 4 c d).det := by
    rw [Matrix.det_mul, det_subShiftMat 4 2 (by omega), one_mul]
  rw [← hdet]
  let S : Finset (Fin 4) := {2, 3}
  have hcard : S.card = 2 := by decide
  rw [← hcard]
  apply dvd_det_of_rows_dvd (L * sunMat 4 c d) S 4
  intro i hi j
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · rw [mul_subShiftMat_row (by omega) (sunMat 4 c d) 2 j (by decide)]
    simp only [sunMat, Fin.val_two]
    refine ⟨(2 + c * (j.val : ℤ)) ^ 2 + d * (j.val : ℤ) ^ 2 * (2 + c * (j.val : ℤ)), ?_⟩
    ring
  · rw [mul_subShiftMat_row (by omega) (sunMat 4 c d) 3 j (by decide)]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [sunMat, h3]
    refine ⟨(4 + c * (j.val : ℤ)) * (5 + 2 * c * (j.val : ℤ) + d * (j.val : ℤ) ^ 2), ?_⟩
    ring

private lemma pow_sub_dvd_sunMat {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (c d : ℤ) :
    ((p : ℤ) ^ (n - p)) ∣ (sunMat n c d).det := by
  let L := subShiftMat n p
  have hdet : (L * sunMat n c d).det = (sunMat n c d).det := by
    rw [Matrix.det_mul, det_subShiftMat n p hp, one_mul]
  rw [← hdet]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => p ≤ i.val
  have hcard : S.card = n - p := by
    have hbij : S.card = (Finset.Ico p n).card := by
      apply Finset.card_bij (fun i _ => i.val)
      · intro i hi
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk
        obtain ⟨hpk, hkn⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [← hcard]
  apply dvd_det_of_rows_dvd (L * sunMat n c d) S (p : ℤ)
  intro i hi j
  have hpi : p ≤ i.val := (Finset.mem_filter.mp hi).2
  rw [mul_subShiftMat_row hp (sunMat n c d) i j hpi]
  simp only [sunMat]
  have hbase : (p : ℤ) ∣
      ((i.val : ℤ) ^ 2 + c * (i.val : ℤ) * (j.val : ℤ) + d * (j.val : ℤ) ^ 2) -
      (((i.val - p : ℕ) : ℤ) ^ 2 + c * ((i.val - p : ℕ) : ℤ) * (j.val : ℤ) + d * (j.val : ℤ) ^ 2) := by
    have hi_eq : (i.val : ℤ) = ((i.val - p : ℕ) : ℤ) + (p : ℤ) := by omega
    rw [hi_eq]
    refine ⟨2 * ((i.val - p : ℕ) : ℤ) + (p : ℤ) + c * (j.val : ℤ), ?_⟩
    ring
  exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ (n - 2))

private lemma two_mul_le_pow_sub_two : ∀ e : ℕ, 3 ≤ e → 2 * e + 2 ≤ 2 ^ e
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | e + 1, h => by
    by_cases he : 3 ≤ e
    · have ih := two_mul_le_pow_sub_two e he
      have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
      omega
    · have : e = 2 := by omega
      subst this; norm_num

private lemma two_mul_le_prime_pow_sub {p : ℕ} (hp : 3 ≤ p) : ∀ e : ℕ, 2 ≤ e → 2 * e + p ≤ p ^ e
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by nlinarith
  | e + 1, h => by
    by_cases he : 2 ≤ e
    · have ih := two_mul_le_prime_pow_sub hp e he
      have hpow : p ^ (e + 1) = p * p ^ e := by ring
      have hpe : p ≤ p ^ e := le_self_pow₀ (by omega) (by omega)
      nlinarith
    · have : e = 1 := by omega
      subst this
      have hsq : p ^ (1 + 1) = p * p := by ring
      nlinarith

private lemma two_mul_le_two_mul_pow_sub {p : ℕ} (hp : 2 ≤ p) :
    ∀ e : ℕ, 1 ≤ e → 2 * e + p ≤ 2 * p ^ e
  | 0, h => by omega
  | 1, _ => by rw [pow_one]; omega
  | e + 1, _ => by
    by_cases he : 1 ≤ e
    · have ih := two_mul_le_two_mul_pow_sub hp e he
      have hpow : p ^ (e + 1) = p * p ^ e := by ring
      have hpe : p ≤ p ^ e := le_self_pow₀ (by omega) (by omega)
      nlinarith
    · have : e = 0 := by omega
      subst this; rw [pow_one]; omega

private lemma sunMat_composite {n : ℕ} (hn : 3 < n) (hnp : ¬ n.Prime) (c d : ℤ) :
    ((n : ℤ) ^ 2) ∣ (sunMat n c d).det := by
  by_cases hn4 : n = 4
  · subst hn4; exact sunMat_n4 c d
  by_cases hzero : (sunMat n c d).det = 0
  · rw [hzero]; exact dvd_zero _
  have hnat_ne : (sunMat n c d).det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hzero
  have hn2_ne : (n ^ 2 : ℕ) ≠ 0 := by positivity
  have hdvd_nat : n ^ 2 ∣ (sunMat n c d).det.natAbs := by
    rw [← Nat.factorization_le_iff_dvd hn2_ne hnat_ne]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    set e := n.factorization p
    by_cases he : e = 0
    · simp [he]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr he |>
      fun h => by rwa [Nat.support_factorization] at h)
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hpe_le : p ^ e ≤ n := Nat.le_of_dvd (by omega) hpe_dvd
    have hpn : p ≤ n := le_trans (le_self_pow₀ hp.one_lt.le he) hpe_le
    have h2e : 2 * e ≤ n - p := by
      by_cases heq : p ^ e = n
      · have he2 : 2 ≤ e := by
          by_contra hlt
          have : e = 1 := by omega
          rw [this, pow_one] at heq
          exact hnp (heq ▸ hp)
        by_cases hp2 : p = 2
        · subst hp2
          have he3 : 3 ≤ e := by
            by_contra hlt
            have : e = 2 := by omega
            rw [this] at heq; exact hn4 heq.symm
          have := two_mul_le_pow_sub_two e he3; omega
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have := two_mul_le_prime_pow_sub hp3 e he2; omega
      · obtain ⟨m, hm⟩ := hpe_dvd
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm01 : m = 0 ∨ m = 1 := by omega
          rcases hm01 with rfl | rfl
          · omega
          · rw [mul_one] at hm; exact heq hm.symm
        have hn2p : 2 * p ^ e ≤ n := by nlinarith
        have h := two_mul_le_two_mul_pow_sub hp.two_le e (by omega)
        omega
    have hd1 : ((p : ℤ) ^ (n - p)) ∣ (sunMat n c d).det :=
      pow_sub_dvd_sunMat hp.pos hpn c d
    have hd2 : ((p : ℤ) ^ (2 * e)) ∣ (sunMat n c d).det :=
      dvd_trans (pow_dvd_pow (p : ℤ) h2e) hd1
    have hd3 : p ^ (2 * e) ∣ (sunMat n c d).det.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hd2
      simpa [Int.natAbs_pow] using this
    exact (hp.pow_dvd_iff_le_factorization hnat_ne).mp hd3
  have hdvd_int : (((n ^ 2 : ℕ) : ℤ)) ∣ ((sunMat n c d).det.natAbs : ℤ) :=
    Int.natCast_dvd_natCast.mpr hdvd_nat
  have h1 : (((n ^ 2 : ℕ) : ℤ)) ∣ (sunMat n c d).det :=
    Int.dvd_natAbs.mp hdvd_int
  simpa using h1

-- Prime case: nullity >= 2 over ZMod p via Vandermonde factorization + Euler's criterion

private lemma sq_dvd_det_of_two_indep_left_ker {p : ℕ} (hp : p.Prime) (hp2 : 2 ≤ p)
    (M : Matrix (Fin p) (Fin p) ℤ) (u₀ u₁ : Fin p → ZMod p)
    (hindep : ∀ a b : ZMod p, a • u₀ + b • u₁ = 0 → a = 0 ∧ b = 0)
    (hker0 : Matrix.vecMul u₀ (M.map Int.cast) = 0)
    (hker1 : Matrix.vecMul u₁ (M.map Int.cast) = 0) :
    ((p : ℤ) ^ 2) ∣ M.det := by
  haveI : Fact p.Prime := ⟨hp⟩
  let f : Fin 2 → (Fin p → ZMod p) := ![u₀, u₁]
  have hf : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have ⟨h0, h1⟩ := hindep (g 0) (g 1) hg
    fin_cases i
    · exact h0
    · exact h1
  let W : Submodule (ZMod p) (Fin p → ZMod p) := Submodule.span (ZMod p) (Set.range f)
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let bW' := Module.finBasis (ZMod p) W'
  let k := Module.finrank (ZMod p) W'
  have hdimW : Module.finrank (ZMod p) W = 2 := by
    rw [finrank_span_eq_card hf, Fintype.card_fin]
  have hdim_sum : 2 + k = p := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hdimW, Module.finrank_fin_fun] at h
    exact h
  let rowsSum : Fin 2 ⊕ Fin k → (Fin p → ZMod p) := Sum.elim f (fun j => (bW' j : Fin p → ZMod p))
  have hrowsSum_indep : LinearIndependent (ZMod p) rowsSum := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [rowsSum, Sum.elim_inl, Sum.elim_inr] at hg
    have hmemW : ∑ a : Fin 2, g (Sum.inl a) • f a ∈ W :=
      Submodule.sum_mem W fun a _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨a, rfl⟩)
    have hmemW' : ∑ b : Fin k, g (Sum.inr b) • (bW' b : Fin p → ZMod p) ∈ W' :=
      Submodule.sum_mem W' fun b _ => Submodule.smul_mem W' _ (bW' b).2
    have hW0 : ∑ a : Fin 2, g (Sum.inl a) • f a = 0 := by
      have hneg : ∑ a : Fin 2, g (Sum.inl a) • f a = -(∑ b : Fin k, g (Sum.inr b) • (bW' b : Fin p → ZMod p)) :=
        eq_neg_of_add_eq_zero_left hg
      have hboth : ∑ a : Fin 2, g (Sum.inl a) • f a ∈ W ⊓ W' :=
        ⟨hmemW, hneg ▸ Submodule.neg_mem W' hmemW'⟩
      rw [hcompl.inf_eq_bot] at hboth
      simpa using hboth
    have hW'0 : ∑ b : Fin k, g (Sum.inr b) • (bW' b : Fin p → ZMod p) = 0 := by
      rw [hW0, zero_add] at hg; exact hg
    have hW'0_sub : ∑ b : Fin k, g (Sum.inr b) • bW' b = 0 := by
      apply Subtype.ext
      simpa using hW'0
    intro x
    cases x with
    | inl a => exact Fintype.linearIndependent_iff.mp hf (fun t => g (Sum.inl t)) hW0 a
    | inr b => exact Fintype.linearIndependent_iff.mp bW'.linearIndependent (fun t => g (Sum.inr t)) hW'0_sub b
  let e : Fin p ≃ Fin 2 ⊕ Fin k := (finCongr hdim_sum.symm).trans finSumFinEquiv.symm
  let U_p : Matrix (Fin p) (Fin p) (ZMod p) := fun i => rowsSum (e i)
  have hU_indep : LinearIndependent (ZMod p) U_p := hrowsSum_indep.comp e e.injective
  have hU_det_ne : U_p.det ≠ 0 := by
    intro hdet0
    have hdetT : U_p.transpose.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨c, hcne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hvm : Matrix.vecMul c U_p = 0 := by
      rw [← Matrix.mulVec_transpose]; exact hc0
    have hsum0 : ∑ i : Fin p, c i • U_p i = 0 := by
      funext j
      have := congrFun hvm j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    apply hcne
    funext i
    exact Fintype.linearIndependent_iff.mp hU_indep c hsum0 i
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have he0 : e i0 = Sum.inl 0 := by
    apply finSumFinEquiv.injective
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
    ext; simp [i0]
  have he1 : e i1 = Sum.inl 1 := by
    apply finSumFinEquiv.injective
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
    ext; simp [i1]
  have hU0 : U_p i0 = u₀ := by simp [U_p, he0, rowsSum, f]
  have hU1 : U_p i1 = u₁ := by simp [U_p, he1, rowsSum, f]
  let U : Matrix (Fin p) (Fin p) ℤ := fun i j => ((U_p i j).val : ℤ)
  have hUmap : U.map (Int.cast : ℤ → ZMod p) = U_p := by
    ext i j
    change (((U_p i j).val : ℤ) : ZMod p) = U_p i j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hUM_dvd : ∀ i ∈ ({i0, i1} : Finset (Fin p)), ∀ j, (p : ℤ) ∣ (U * M) i j := by
    intro i hi j
    have hmod0 : (((U * M) i j : ℤ) : ZMod p) = 0 := by
      have hmap : (((U * M) i j : ℤ) : ZMod p) =
          Matrix.vecMul (U_p i) (M.map (Int.cast : ℤ → ZMod p)) j := by
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.vecMul, dotProduct,
          Matrix.map_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := congrFun (congrFun hUmap i) k
        simp only [Matrix.map_apply] at hk
        rw [hk]
      rw [hmap]
      rcases Finset.mem_insert.mp hi with rfl | h1
      · rw [hU0, hker0]; rfl
      · rw [Finset.mem_singleton.mp h1, hU1, hker1]; rfl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod0
  have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have hdvd_prod : ((p : ℤ) ^ 2) ∣ (U * M).det := by
    have hcard : ({i0, i1} : Finset (Fin p)).card = 2 := Finset.card_pair hi01
    rw [← hcard]
    exact dvd_det_of_rows_dvd (U * M) {i0, i1} (p : ℤ) hUM_dvd
  rw [Matrix.det_mul] at hdvd_prod
  have hnot_dvd : ¬ ((p : ℤ) ∣ U.det) := by
    intro hd
    apply hU_det_ne
    have h1 : ((U.det : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    have h2 : ((U.det : ℤ) : ZMod p) = U_p.det := by
      rw [← hUmap]
      exact (Int.castRingHom (ZMod p)).map_det U
    exact h2.symm.trans h1
  have hcop : IsCoprime ((p : ℤ) ^ 2) U.det :=
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hnot_dvd).pow_left
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

private def redExp (p : ℕ) (hp : 1 < p) (m : ℕ) : Fin p :=
  if m = 0 then ⟨0, by omega⟩ else ⟨(m - 1) % (p - 1) + 1, by
    have h := Nat.mod_lt (m - 1) (show 0 < p - 1 by omega); omega⟩

private lemma redExp_val_of_ne_zero {p : ℕ} (hp : 1 < p) {m : ℕ} (hm : m ≠ 0) :
    (redExp p hp m).val = (m - 1) % (p - 1) + 1 := by
  simp [redExp, hm]

private lemma pow_eq_pow_redExp {p : ℕ} (hp : p.Prime) (x : ZMod p) (m : ℕ) :
    x ^ m = x ^ (redExp p hp.one_lt m).val := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hm : m = 0
  · subst hm; simp [redExp]
  · simp only [redExp, if_neg hm]
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow hm, zero_pow (by omega)]
    · have hdiv : m = (p - 1) * ((m - 1) / (p - 1)) + ((m - 1) % (p - 1) + 1) := by
        have := Nat.div_add_mod (m - 1) (p - 1); omega
      conv_lhs => rw [hdiv, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

private lemma euler_nonresidue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (d : ℤ)
    (hnon : ∀ x : ℤ, x ^ 2 % (p : ℤ) ≠ d % (p : ℤ)) :
    (d : ZMod p) ≠ 0 ∧ (1 : ZMod p) + (d : ZMod p) ^ ((p - 1) / 2) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h
    have hdvd : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h
    have h0 := hnon 0
    simp [Int.emod_eq_zero_of_dvd hdvd] at h0
  have hnsq : ¬ IsSquare (d : ZMod p) := by
    rintro ⟨y, hy⟩
    apply hnon (y.val : ℤ)
    have heq : (((y.val : ℤ) ^ 2 : ℤ) : ZMod p) = (d : ZMod p) := by
      push_cast; simp [sq, hy.symm]
    exact (ZMod.intCast_eq_intCast_iff _ _ p).mp heq
  have hleg : legendreSym p d = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    exact hnsq
  have heul := legendreSym.eq_pow p d
  rw [hleg] at heul
  refine ⟨hd0, ?_⟩
  have hneg : (d : ZMod p) ^ (p / 2) = -1 := by simpa using heul.symm
  have hdiv : p / 2 = (p - 1) / 2 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  rw [← hdiv, hneg]
  ring

private lemma sunMat_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (c d : ℤ)
    (hnon : ∀ x : ℤ, x ^ 2 % (p : ℤ) ≠ d % (p : ℤ)) :
    ((p : ℤ) ^ 2) ∣ (sunMat p c d).det := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have : p = 4 := by omega
    rw [this] at hp; norm_num at hp
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨hd0, heul⟩ := euler_nonresidue hp hp2 d hnon
  let c' : ZMod p := (c : ZMod p)
  let d' : ZMod p := (d : ZMod p)
  -- Coefficient matrix C in Vandermonde factorization M_p = V * C * V^T
  let coeff (b a : ℕ) : ZMod p :=
    (((p - 2).choose b : ℕ) : ZMod p) * (((p - 2 - b).choose a : ℕ) : ZMod p) *
      c' ^ b * d' ^ (p - 2 - b - a)
  let C : Matrix (Fin p) (Fin p) (ZMod p) := fun r s =>
    ∑ b ∈ Finset.range (p - 1), ∑ a ∈ Finset.range (p - 1 - b),
      if redExp p hp.one_lt (2 * a + b) = r ∧
         redExp p hp.one_lt (b + 2 * (p - 2 - b - a)) = s
      then coeff b a else 0
  let V : Matrix (Fin p) (Fin p) (ZMod p) := Matrix.vandermonde fun i : Fin p => (i.val : ZMod p)
  -- Step 1: (sunMat p c d).map Int.cast = V * C * Vᵀ
  have hfact : (sunMat p c d).map (Int.cast : ℤ → ZMod p) = V * C * V.transpose := by
    ext i j
    simp only [Matrix.map_apply, sunMat, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hxp : ((i.val : ZMod p) ^ 2 + c' * (i.val : ZMod p) * (j.val : ZMod p) +
        d' * (j.val : ZMod p) ^ 2) ^ (p - 2) =
        ∑ b ∈ Finset.range (p - 1), ∑ a ∈ Finset.range (p - 1 - b),
          coeff b a * (i.val : ZMod p) ^ (2 * a + b) * (j.val : ZMod p) ^ (b + 2 * (p - 2 - b - a)) := by
      have hre : (i.val : ZMod p) ^ 2 + c' * (i.val : ZMod p) * (j.val : ZMod p) +
          d' * (j.val : ZMod p) ^ 2 =
          c' * (i.val : ZMod p) * (j.val : ZMod p) + ((i.val : ZMod p) ^ 2 + d' * (j.val : ZMod p) ^ 2) := by
        ring
      rw [hre, add_pow, show p - 2 + 1 = p - 1 by omega]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hblt : b < p - 1 := Finset.mem_range.mp hb
      rw [add_pow, show p - 2 - b + 1 = p - 1 - b by omega, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have halt : a < p - 1 - b := Finset.mem_range.mp ha
      simp only [coeff, mul_pow, ← pow_mul]
      rw [pow_add, pow_add]
      ring
    change ((i.val : ZMod p) ^ 2 + c' * (i.val : ZMod p) * (j.val : ZMod p) +
        d' * (j.val : ZMod p) ^ 2) ^ (p - 2) = (V * C * V.transpose) i j
    rw [hxp]
    have hrhs : (V * C * V.transpose) i j =
        ∑ r : Fin p, ∑ s : Fin p, C r s * (i.val : ZMod p) ^ r.val * (j.val : ZMod p) ^ s.val := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hrhs]
    symm
    let term (r s : Fin p) (b a : ℕ) : ZMod p :=
      (if redExp p hp.one_lt (2 * a + b) = r ∧ redExp p hp.one_lt (b + 2 * (p - 2 - b - a)) = s
       then coeff b a else 0) * (i.val : ZMod p) ^ r.val * (j.val : ZMod p) ^ s.val
    calc ∑ r : Fin p, ∑ s : Fin p, C r s * (i.val : ZMod p) ^ r.val * (j.val : ZMod p) ^ s.val
        = ∑ r : Fin p, ∑ s : Fin p, ∑ b ∈ Finset.range (p - 1),
            ∑ a ∈ Finset.range (p - 1 - b), term r s b a := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [C, term, Finset.sum_mul]
      _ = ∑ r : Fin p, ∑ b ∈ Finset.range (p - 1), ∑ s : Fin p,
            ∑ a ∈ Finset.range (p - 1 - b), term r s b a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b ∈ Finset.range (p - 1), ∑ r : Fin p, ∑ s : Fin p,
            ∑ a ∈ Finset.range (p - 1 - b), term r s b a :=
          Finset.sum_comm
      _ = ∑ b ∈ Finset.range (p - 1), ∑ r : Fin p, ∑ a ∈ Finset.range (p - 1 - b),
            ∑ s : Fin p, term r s b a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b ∈ Finset.range (p - 1), ∑ a ∈ Finset.range (p - 1 - b),
            ∑ r : Fin p, ∑ s : Fin p, term r s b a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b ∈ Finset.range (p - 1), ∑ a ∈ Finset.range (p - 1 - b),
            coeff b a * (i.val : ZMod p) ^ (2 * a + b) * (j.val : ZMod p) ^ (b + 2 * (p - 2 - b - a)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          let r0 := redExp p hp.one_lt (2 * a + b)
          let s0 := redExp p hp.one_lt (b + 2 * (p - 2 - b - a))
          have hinner : ∀ r : Fin p, (∑ s : Fin p, term r s b a) =
              if r0 = r then coeff b a * (i.val : ZMod p) ^ r.val * (j.val : ZMod p) ^ s0.val else 0 := by
            intro r
            by_cases hr : r0 = r
            · rw [if_pos hr, Finset.sum_eq_single s0]
              · simp [term, r0, s0, hr]
              · intro s _ hs; simp [term, r0, s0, hr, Ne.symm hs]
              · intro h; exact absurd (Finset.mem_univ s0) h
            · rw [if_neg hr]
              exact Finset.sum_eq_zero fun s _ => by simp [term, r0, hr]
          simp_rw [hinner]
          rw [Finset.sum_eq_single r0]
          · simp only [↓reduceIte, r0, s0]
            rw [← pow_eq_pow_redExp hp (i.val : ZMod p) (2 * a + b),
              ← pow_eq_pow_redExp hp (j.val : ZMod p) (b + 2 * (p - 2 - b - a))]
          · intro r _ hr; simp [Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ r0) h
  -- Step 2: V is invertible over ZMod p
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hji : j < i := Finset.mem_Ioi.mp hi
    intro hsub
    have heq : (i.val : ZMod p) = (j.val : ZMod p) := sub_eq_zero.mp hsub
    have hval := (ZMod.natCast_eq_natCast_iff' i.val j.val p).mp heq
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hval
    have : j.val < i.val := hji
    omega
  -- Step 3: Structure of rows 0, k = (p - 3)/2, and p - 1 of C
  let r0 : Fin p := ⟨0, by omega⟩
  let rk : Fin p := ⟨(p - 3) / 2, by omega⟩
  let rl : Fin p := ⟨p - 1, by omega⟩
  let r3 : Fin p := ⟨p - 3, by omega⟩
  have hC0_supp : ∀ s : Fin p, s ≠ r3 → C r0 s = 0 := by
    intro s hs
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => ?_
    have hblt : b < p - 1 := Finset.mem_range.mp hb
    have halt : a < p - 1 - b := Finset.mem_range.mp ha
    split_ifs with hc
    · exfalso
      have h2ab : 2 * a + b = 0 := by
        by_contra hne
        have hval := congrArg Fin.val hc.1
        simp only [redExp, if_neg hne, r0] at hval
        omega
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hs_eq : s = r3 := by
        rw [← hc.2]
        apply Fin.ext
        rw [redExp_val_of_ne_zero hp.one_lt (by omega)]
        have hmod : (b + 2 * (p - 2 - b - a) - 1) % (p - 1) = p - 4 := by
          have : b + 2 * (p - 2 - b - a) - 1 = (p - 1) * 1 + (p - 4) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; simp only [r3]; omega
      exact hs hs_eq
    · rfl
  have hC0_val : C r0 r3 = d' ^ (p - 2) := by
    dsimp only [C]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · have h1 : redExp p hp.one_lt (2 * 0 + 0) = r0 := by ext; simp [redExp, r0]
        have h2 : redExp p hp.one_lt (0 + 2 * (p - 2 - 0 - 0)) = r3 := by
          apply Fin.ext
          rw [redExp_val_of_ne_zero hp.one_lt (by omega)]
          have : 0 + 2 * (p - 2 - 0 - 0) - 1 = (p - 1) * 1 + (p - 4) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp only [r3]; omega
        rw [if_pos ⟨h1, h2⟩]
        simp [coeff]
      · intro a ha ha0
        have hne : redExp p hp.one_lt (2 * a + 0) ≠ r0 := fun h => by
          have hv := congrArg Fin.val h
          simp only [redExp, if_neg (show 2 * a + 0 ≠ 0 by omega), r0] at hv; omega
        rw [if_neg (fun hc => hne hc.1)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro b hb hb0
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : redExp p hp.one_lt (2 * a + b) ≠ r0 := fun h => by
        have hv := congrArg Fin.val h
        simp only [redExp, if_neg (show 2 * a + b ≠ 0 by omega), r0] at hv; omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hCl_supp : ∀ s : Fin p, s ≠ r3 → C rl s = 0 := by
    intro s hs
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => ?_
    have hblt : b < p - 1 := Finset.mem_range.mp hb
    have halt : a < p - 1 - b := Finset.mem_range.mp ha
    split_ifs with hc
    · exfalso
      have hne0 : 2 * a + b ≠ 0 := fun h => by
        have hv := congrArg Fin.val hc.1; simp [redExp, h, rl] at hv; omega
      have hval1 := congrArg Fin.val hc.1
      simp only [redExp, if_neg hne0, rl] at hval1
      have h2ab_eq : 2 * a + b = p - 1 := by
        have hmod : (2 * a + b - 1) % (p - 1) = p - 2 := by omega
        have hle : 2 * a + b - 1 < 2 * (p - 1) := by omega
        have hdiv := Nat.div_add_mod (2 * a + b - 1) (p - 1)
        have hqlt : (2 * a + b - 1) / (p - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
        generalize (2 * a + b - 1) / (p - 1) = q at hqlt hdiv
        have hq : q = 0 ∨ q = 1 := by omega
        rcases hq with hq0 | hq1
        · rw [hq0, mul_zero, zero_add, hmod] at hdiv; omega
        · rw [hq1, mul_one, hmod] at hdiv; omega
      have hb2e : b + 2 * (p - 2 - b - a) = p - 3 := by omega
      have hs_eq : s = r3 := by
        rw [← hc.2]; apply Fin.ext
        rw [redExp_val_of_ne_zero hp.one_lt (by omega), hb2e, Nat.mod_eq_of_lt (by omega)]
        simp only [r3]; omega
      exact hs hs_eq
    · rfl
  have hCk_zero : ∀ s : Fin p, C rk s = 0 := by
    intro s
    refine Finset.sum_eq_zero fun b hb => ?_
    have hblt : b < p - 1 := Finset.mem_range.mp hb
    -- Inside fixed b, the inner sum vanishes (paired by a <-> p - 2 - b - a)
    let m := p - 2 - b
    have hterm_eq : ∀ a ∈ Finset.range (m + 1),
        (if redExp p hp.one_lt (2 * a + b) = rk ∧
            redExp p hp.one_lt (b + 2 * (m - a)) = s then coeff b a else 0) =
        if (2 * a + b = (p - 3) / 2 ∨ 2 * a + b = (p - 3) / 2 + (p - 1)) ∧ s = rk
        then coeff b a else 0 := by
      intro a ha
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hiff : (redExp p hp.one_lt (2 * a + b) = rk ∧ redExp p hp.one_lt (b + 2 * (m - a)) = s) ↔
          ((2 * a + b = (p - 3) / 2 ∨ 2 * a + b = (p - 3) / 2 + (p - 1)) ∧ s = rk) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hne0 : 2 * a + b ≠ 0 := fun h => by
            have hv := congrArg Fin.val h1; simp [redExp, h, rk] at hv; omega
          have hv1 := congrArg Fin.val h1
          simp only [redExp, if_neg hne0, rk] at hv1
          have hmod : (2 * a + b - 1) % (p - 1) = (p - 3) / 2 - 1 := by omega
          have hdiv := Nat.div_add_mod (2 * a + b - 1) (p - 1)
          have hqlt : (2 * a + b - 1) / (p - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
          generalize (2 * a + b - 1) / (p - 1) = q at hqlt hdiv
          have hq : q = 0 ∨ q = 1 := by omega
          have hor : 2 * a + b = (p - 3) / 2 ∨ 2 * a + b = (p - 3) / 2 + (p - 1) := by
            rcases hq with hq0 | hq1
            · left; rw [hq0, mul_zero, zero_add, hmod] at hdiv; omega
            · right; rw [hq1, mul_one, hmod] at hdiv; omega
          refine ⟨hor, ?_⟩
          rw [← h2]; apply Fin.ext
          rcases hor with hlo | hhi
          · have hb2e : b + 2 * (m - a) = (p - 3) / 2 + (p - 1) := by omega
            rw [redExp_val_of_ne_zero hp.one_lt (by omega), hb2e]
            have : (p - 3) / 2 + (p - 1) - 1 = (p - 1) * 1 + ((p - 3) / 2 - 1) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp only [rk]; omega
          · have hb2e : b + 2 * (m - a) = (p - 3) / 2 := by omega
            rw [redExp_val_of_ne_zero hp.one_lt (by omega), hb2e, Nat.mod_eq_of_lt (by omega)]
            simp only [rk]; omega
        · rintro ⟨hor, rfl⟩
          constructor
          · apply Fin.ext
            rcases hor with hlo | hhi
            · rw [redExp_val_of_ne_zero hp.one_lt (by omega), hlo, Nat.mod_eq_of_lt (by omega)]
              simp only [rk]; omega
            · rw [redExp_val_of_ne_zero hp.one_lt (by omega), hhi]
              have : (p - 3) / 2 + (p - 1) - 1 = (p - 1) * 1 + ((p - 3) / 2 - 1) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp only [rk]; omega
          · apply Fin.ext
            rcases hor with hlo | hhi
            · have hb2e : b + 2 * (m - a) = (p - 3) / 2 + (p - 1) := by omega
              rw [redExp_val_of_ne_zero hp.one_lt (by omega), hb2e]
              have : (p - 3) / 2 + (p - 1) - 1 = (p - 1) * 1 + ((p - 3) / 2 - 1) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp only [rk]; omega
            · have hb2e : b + 2 * (m - a) = (p - 3) / 2 := by omega
              rw [redExp_val_of_ne_zero hp.one_lt (by omega), hb2e, Nat.mod_eq_of_lt (by omega)]
              simp only [rk]; omega
      simp only [hiff]
    rw [show p - 1 - b = m + 1 by omega]
    rw [Finset.sum_congr rfl hterm_eq]
    by_cases hs : s = rk
    · subst hs
      by_cases hpar : b ≤ (p - 3) / 2 ∧ ((p - 3) / 2 - b) % 2 = 0
      · let a₁ := ((p - 3) / 2 - b) / 2
        let a₂ := a₁ + (p - 1) / 2
        have ha₁_eq : 2 * a₁ + b = (p - 3) / 2 := by omega
        have ha₂_eq : 2 * a₂ + b = (p - 3) / 2 + (p - 1) := by omega
        have ha₁_mem : a₁ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have ha₂_mem : a₂ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hne12 : a₁ ≠ a₂ := by omega
        have honly : ∀ a ∈ Finset.range (m + 1), a ≠ a₁ → a ≠ a₂ →
            (if (2 * a + b = (p - 3) / 2 ∨ 2 * a + b = (p - 3) / 2 + (p - 1)) ∧ rk = rk
             then coeff b a else 0) = 0 := by
          intro a _ h1 h2
          rw [if_neg (by omega)]
        rw [← Finset.add_sum_erase _ _ ha₁_mem]
        have ha₂_er : a₂ ∈ (Finset.range (m + 1)).erase a₁ := Finset.mem_erase.mpr ⟨hne12.symm, ha₂_mem⟩
        rw [← Finset.add_sum_erase _ _ ha₂_er]
        have hrest : ∑ x ∈ ((Finset.range (m + 1)).erase a₁).erase a₂,
            (if (2 * x + b = (p - 3) / 2 ∨ 2 * x + b = (p - 3) / 2 + (p - 1)) ∧ rk = rk
             then coeff b x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx =>
            honly x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
              (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
        rw [hrest, add_zero, if_pos ⟨Or.inl ha₁_eq, rfl⟩, if_pos ⟨Or.inr ha₂_eq, rfl⟩]
        have hsym : m - a₁ = a₂ := by omega
        have hsym2 : m - a₂ = a₁ := by omega
        have hch : m.choose a₂ = m.choose a₁ := by
          rw [← hsym, Nat.choose_symm (by omega)]
        simp only [coeff, show p - 2 - b = m from rfl, hsym, hsym2, hch]
        have hpow_split : d' ^ a₂ = d' ^ a₁ * d' ^ ((p - 1) / 2) := by rw [← pow_add]
        rw [hpow_split]
        calc (((p - 2).choose b : ℕ) : ZMod p) * ((m.choose a₁ : ℕ) : ZMod p) * c' ^ b *
                (d' ^ a₁ * d' ^ ((p - 1) / 2)) +
              (((p - 2).choose b : ℕ) : ZMod p) * ((m.choose a₁ : ℕ) : ZMod p) * c' ^ b * d' ^ a₁
            = (((p - 2).choose b : ℕ) : ZMod p) * ((m.choose a₁ : ℕ) : ZMod p) * c' ^ b * d' ^ a₁ *
                (1 + d' ^ ((p - 1) / 2)) := by ring
          _ = 0 := by rw [heul, mul_zero]
      · refine Finset.sum_eq_zero fun a ha => ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hno : ¬ ((2 * a + b = (p - 3) / 2 ∨ 2 * a + b = (p - 3) / 2 + (p - 1)) ∧ rk = rk) := by
          rintro ⟨h1 | h2, _⟩ <;> omega
        rw [if_neg hno]
    · refine Finset.sum_eq_zero fun a _ => ?_
      simp [hs]
  -- Step 4: Two linearly independent left-kernel vectors of C, pulled back by V⁻¹
  let w₀ : Fin p → ZMod p := Pi.single rk 1
  let w₁ : Fin p → ZMod p := C rl r3 • Pi.single r0 1 - C r0 r3 • Pi.single rl 1
  have hw₀C : Matrix.vecMul w₀ C = 0 := by
    funext s
    simp only [Matrix.vecMul, dotProduct, w₀, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    exact hCk_zero s
  have hw₁C : Matrix.vecMul w₁ C = 0 := by
    funext s
    have hsum : Matrix.vecMul w₁ C s = C rl r3 * C r0 s - C r0 r3 * C rl s := by
      simp only [Matrix.vecMul, dotProduct, w₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, Pi.zero_apply]
    by_cases hs : s = r3
    · subst hs; ring
    · rw [hC0_supp s hs, hCl_supp s hs]; ring
  have hwindep : ∀ a b : ZMod p, a • w₀ + b • w₁ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hrk_ne0 : rk ≠ r0 := fun h => by have := congrArg Fin.val h; simp [rk, r0] at this; omega
    have hrk_nel : rk ≠ rl := fun h => by have := congrArg Fin.val h; simp [rk, rl] at this; omega
    have hr0_nel : r0 ≠ rl := fun h => by have := congrArg Fin.val h; simp [r0, rl] at this; omega
    have hak := congrFun hab rk
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, w₀, w₁, Pi.sub_apply, Pi.single_apply,
      ↓reduceIte, if_neg hrk_ne0, if_neg hrk_nel, smul_eq_mul, mul_one, mul_zero, sub_self,
      add_zero] at hak
    have hbl := congrFun hab rl
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, w₀, w₁, Pi.sub_apply, Pi.single_apply,
      ↓reduceIte, if_neg hrk_nel.symm, if_neg hr0_nel.symm, smul_eq_mul, mul_one, mul_zero,
      zero_sub, mul_neg, zero_add, neg_eq_zero] at hbl
    have hC0_ne : C r0 r3 ≠ 0 := by rw [hC0_val]; exact pow_ne_zero _ hd0
    exact ⟨hak, (mul_eq_zero.mp hbl).resolve_right hC0_ne⟩
  let u₀ := Matrix.vecMul w₀ V⁻¹
  let u₁ := Matrix.vecMul w₁ V⁻¹
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
  have hu₀_ker : Matrix.vecMul u₀ ((sunMat p c d).map Int.cast) = 0 := by
    rw [hfact]
    simp only [u₀, Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc V⁻¹ V, hVinv,
      Matrix.one_mul]
    rw [← Matrix.vecMul_vecMul, hw₀C, Matrix.zero_vecMul]
  have hu₁_ker : Matrix.vecMul u₁ ((sunMat p c d).map Int.cast) = 0 := by
    rw [hfact]
    simp only [u₁, Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc V⁻¹ V, hVinv,
      Matrix.one_mul]
    rw [← Matrix.vecMul_vecMul, hw₁C, Matrix.zero_vecMul]
  have hu_indep : ∀ a b : ZMod p, a • u₀ + b • u₁ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    apply hwindep a b
    have h1 : Matrix.vecMul (a • u₀ + b • u₁) V = 0 := by rw [hab, Matrix.zero_vecMul]
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul] at h1
    simpa only [u₀, u₁, Matrix.vecMul_vecMul, hVinv, Matrix.vecMul_one] using h1
  exact sq_dvd_det_of_two_indep_left_ker hp (by omega) (sunMat p c d) u₀ u₁ hu_indep hu₀_ker hu₁_ker

theorem solution : Audit.A2386.claim_1 := by
  intro n c d hn hcond
  have hdvd : ((n : ℤ) ^ 2) ∣ (sunMat n c d).det := by
    rcases hcond with hnp | ⟨hp, hnon⟩
    · exact sunMat_composite hn hnp c d
    · exact sunMat_prime hp hn c d hnon
  exact Int.emod_eq_zero_of_dvd hdvd

end Sub.S6521
