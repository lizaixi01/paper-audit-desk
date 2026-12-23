import Mathlib
import Audit.A8889
import Audit.A8889s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9420

open Finset Matrix Audit.A8889

set_option maxHeartbeats 1000000 in
lemma w520_hermitian_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} :
    hermitianH30 M ↔ M.IsHermitian := by
  constructor
  · intro h
    ext i j
    simp only [Matrix.conjTranspose_apply]
    exact (h i j).symm
  · intro h i j
    have hji := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X j i) h
    simp only [Matrix.conjTranspose_apply] at hji
    rw [← hji, star_star]

set_option maxHeartbeats 1000000 in
lemma w520_equation_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    {x : Fin n → ℂ} :
    equationH30 M t x ↔ M *ᵥ x = (t : ℂ) • x := by
  constructor
  · intro h
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact h i
  · intro h i
    have hi := congrFun h i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    exact hi

set_option maxHeartbeats 1000000 in
lemma w520_common_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {u v w : ℝ} :
    (∃ x, commonH30 A B u v w x) ↔
      ∃ x : Fin n → ℂ, x ≠ 0 ∧ A *ᵥ x = (u : ℂ) • x ∧
        B *ᵥ x = (v : ℂ) • x ∧ (A + B) *ᵥ x = (w : ℂ) • x := by
  constructor
  · rintro ⟨x, hx, h1, h2, h3⟩
    exact ⟨x, hx, w520_equation_iff.mp h1, w520_equation_iff.mp h2,
      w520_equation_iff.mp h3⟩
  · rintro ⟨x, hx, h1, h2, h3⟩
    exact ⟨x, hx, w520_equation_iff.mpr h1, w520_equation_iff.mpr h2,
      w520_equation_iff.mpr h3⟩

set_option maxHeartbeats 1000000 in
noncomputable def w520_seq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : ℕ → ℝ :=
  fun k => if h : k - 1 < n then
    hM.eigenvalues₀ ⟨k - 1, by simp [h]⟩ else 0

set_option maxHeartbeats 1000000 in
lemma w520_seq_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {i : Fin (Fintype.card (Fin n))} (hi : i.val = k - 1) :
    w520_seq hM k = hM.eigenvalues₀ i := by
  unfold w520_seq
  rw [dite_eq_left (by omega : k - 1 < n)]
  congr 1
  exact Fin.ext hi.symm


set_option maxHeartbeats 1000000 in
lemma w520_sum_Icc (F : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, F k = ∑ i : Fin n, F (i.val + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Fin.sum_univ_castSucc]
    simp [add_comm]

set_option maxHeartbeats 1000000 in
lemma w520_spectrum_seq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : spectrumH30 M (w520_seq hM) := by
  set e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have heig : ∀ i : Fin n, hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) :=
    fun i => rfl
  refine ⟨?_, fun k => if h : k - 1 < n then
    (hM.eigenvectorBasis (e ⟨k - 1, by simp [h]⟩)).ofLp else 0, ?_, ?_, ?_⟩
  · intro i j hi hij hjn
    rw [w520_seq_eq hM (by omega) hjn (i := ⟨j - 1, by simp; omega⟩) rfl,
      w520_seq_eq hM hi (by omega) (i := ⟨i - 1, by simp; omega⟩) rfl]
    apply hM.eigenvalues₀_antitone
    show i - 1 ≤ j - 1
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    dsimp only
    rw [dite_eq_left (by omega : k - 1 < n), w520_equation_iff,
      w520_seq_eq hM hk.1 hk.2 (i := ⟨k - 1, by simp; omega⟩) rfl]
    have hmul := hM.mulVec_eigenvectorBasis (e ⟨k - 1, by simp; omega⟩)
    rw [heig, Equiv.symm_apply_apply] at hmul
    exact hmul
  · intro i hi j hj
    rw [Finset.mem_Icc] at hi hj
    dsimp only
    rw [dite_eq_left (by omega : i - 1 < n), dite_eq_left (by omega : j - 1 < n)]
    have hdot : dotH30 (hM.eigenvectorBasis (e ⟨i - 1, by simp; omega⟩)).ofLp
        (hM.eigenvectorBasis (e ⟨j - 1, by simp; omega⟩)).ofLp =
        inner ℂ (hM.eigenvectorBasis (e ⟨i - 1, by simp; omega⟩))
          (hM.eigenvectorBasis (e ⟨j - 1, by simp; omega⟩)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      unfold dotH30 dotProduct
      apply Finset.sum_congr rfl
      intro t _
      simp only [Pi.star_apply]
      rw [mul_comm]
    rw [hdot,
      (orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal)
        (e ⟨i - 1, by simp; omega⟩) (e ⟨j - 1, by simp; omega⟩)]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right hij, ite_eq_right]
      intro hcon
      apply hij
      have hval := congrArg Fin.val (e.injective hcon)
      simp only at hval
      omega
  · intro x
    refine ⟨fun k => if h : k - 1 < n then
      inner ℂ (hM.eigenvectorBasis (e ⟨k - 1, by simp [h]⟩))
        (WithLp.toLp 2 x) else 0, ?_⟩
    intro j
    rw [w520_sum_Icc]
    dsimp only
    set φ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e with hφdef
    have hφ : ∀ i : Fin n, φ i = e ⟨i.val, by simp [i.isLt]⟩ := by
      intro i
      rw [hφdef]
      simp only [Equiv.trans_apply]
      exact congrArg e (Fin.ext rfl)
    have hterm : ∀ i : Fin n,
        (if h : i.val + 1 - 1 < n then
          inner ℂ (hM.eigenvectorBasis (e ⟨i.val + 1 - 1, by simp [h]⟩))
            (WithLp.toLp 2 x) else 0) *
          (if h : i.val + 1 - 1 < n then
            (hM.eigenvectorBasis (e ⟨i.val + 1 - 1, by simp [h]⟩)).ofLp
            else 0) j =
        inner ℂ (hM.eigenvectorBasis (φ i)) (WithLp.toLp 2 x) *
          (hM.eigenvectorBasis (φ i)).ofLp j := by
      intro i
      rw [hφ i]
      simp only [Nat.add_sub_cancel, dite_eq_left i.isLt]
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Equiv.sum_comp φ (fun p => inner ℂ (hM.eigenvectorBasis p)
        (WithLp.toLp 2 x) * (hM.eigenvectorBasis p).ofLp j)]
    have hsum : (∑ p, inner ℂ (hM.eigenvectorBasis p) (WithLp.toLp 2 x) •
        hM.eigenvectorBasis p) = WithLp.toLp 2 x := by
      have h := hM.eigenvectorBasis.sum_repr (WithLp.toLp 2 x)
      simpa only [OrthonormalBasis.repr_apply_apply] using h
    have hj := congrFun (congrArg WithLp.ofLp hsum) j
    simp only [WithLp.ofLp_sum, Finset.sum_apply] at hj
    rw [← hj]
    apply Finset.sum_congr rfl
    intro p _
    simp [smul_eq_mul]

set_option maxHeartbeats 1000000 in
lemma w520_unique {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {a : ℕ → ℝ} (ha : spectrumH30 M a)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {i : Fin (Fintype.card (Fin n))} (hi : i.val = k - 1) :
    a k = hM.eigenvalues₀ i := by
  obtain ⟨hanti, e, heq, horth, -⟩ := ha
  set U : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of (fun p q => e (q.val + 1) p) with hUdef
  have hmem : ∀ q : Fin n, q.val + 1 ∈ Finset.Icc 1 n := by
    intro q
    rw [Finset.mem_Icc]
    have := q.isLt
    omega
  have hUhU : Uᴴ * U = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hUdef,
      Matrix.of_apply, Matrix.one_apply]
    have h := horth (p.val + 1) (hmem p) (q.val + 1) (hmem q)
    unfold dotH30 at h
    rw [h]
    by_cases hpq : p = q
    · subst hpq
      simp
    · rw [ite_eq_right hpq, ite_eq_right]
      intro hcon
      apply hpq
      apply Fin.ext
      omega
  have hUUh : U * Uᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hUhU
  have hMU : M * U = U * Matrix.diagonal (fun q => (a (q.val + 1) : ℂ)) := by
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [hUdef, Matrix.of_apply]
    rw [heq (q.val + 1) (hmem q) p, mul_comm]
  have hchar : M.charpoly =
      ∏ q : Fin n, (Polynomial.X - Polynomial.C (a (q.val + 1) : ℂ)) := by
    have hMeq : M = U * Matrix.diagonal (fun q => (a (q.val + 1) : ℂ)) * Uᴴ := by
      calc M = M * (U * Uᴴ) := by rw [hUUh, Matrix.mul_one]
        _ = (M * U) * Uᴴ := by rw [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun q => (a (q.val + 1) : ℂ)) * Uᴴ := by
          rw [hMU]
    have hconj := Matrix.charpoly_units_conj
      (⟨U, Uᴴ, hUUh, hUhU⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
      (Matrix.diagonal (fun q => (a (q.val + 1) : ℂ)))
    rw [Matrix.inv_eq_right_inv hUUh] at hconj
    rw [hMeq]
    exact hconj.trans (Matrix.charpoly_diagonal _)
  have hroots : M.charpoly.roots =
      Multiset.map (fun q : Fin n => (a (q.val + 1) : ℂ)) Finset.univ.val := by
    rw [hchar]
    have hprod : (∏ q : Fin n,
        (Polynomial.X - Polynomial.C (a (q.val + 1) : ℂ))) =
        (Multiset.map (fun w : ℂ => Polynomial.X - Polynomial.C w)
          (Multiset.map (fun q : Fin n => (a (q.val + 1) : ℂ))
            Finset.univ.val)).prod := by
      rw [Multiset.map_map]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hmap : Multiset.map RCLike.re
      (Multiset.map (fun q : Fin n => (a (q.val + 1) : ℂ)) Finset.univ.val) =
      Multiset.map (fun q : Fin n => a (q.val + 1)) Finset.univ.val := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro q _
    simp
  rw [hmap] at hsort
  have hlist : List.ofFn (fun q : Fin n => a (q.val + 1)) =
      List.ofFn hM.eigenvalues₀ := by
    rw [← hsort]
    have hpair : List.Pairwise (fun x y : ℝ => x ≥ y)
        (List.ofFn (fun q : Fin n => a (q.val + 1))) := by
      rw [List.pairwise_ofFn]
      intro p q hpq
      show a (q.val + 1) ≤ a (p.val + 1)
      apply hanti
      · omega
      · have := hpq
        simp only [Fin.lt_def] at this
        omega
      · have := q.isLt
        omega
    have hcoe : (↑(List.ofFn (fun q : Fin n => a (q.val + 1))) : Multiset ℝ) =
        Multiset.map (fun q : Fin n => a (q.val + 1)) Finset.univ.val := by
      simp
    rw [← hcoe, Multiset.coe_sort, List.mergeSort_of_pairwise]
    exact hpair.imp (fun h => by simpa using h)
  have hget := congrArg (fun l : List ℝ => l[k - 1]?) hlist
  simp only [List.getElem?_ofFn] at hget
  rw [dite_eq_left (by omega : k - 1 < n),
    dite_eq_left (by simp; omega : k - 1 < Fintype.card (Fin n))] at hget
  have hval := Option.some.inj hget
  rw [show k - 1 + 1 = k by omega] at hval
  rw [hval]
  congr 1
  exact Fin.ext hi.symm

set_option maxHeartbeats 1000000 in
theorem w520_equiv : Audit.A8889.claim_7 ↔ Audit.A8889s7.claim_1 := by
  constructor
  · intro h n A B hA hB
    obtain ⟨hupper, hlower⟩ := h n A B
      (w520_hermitian_iff.mpr hA) (w520_hermitian_iff.mpr hB)
      (w520_seq hA) (w520_seq hB) (w520_seq (hA.add hB))
      (w520_spectrum_seq hA) (w520_spectrum_seq hB)
      (w520_spectrum_seq (hA.add hB))
    refine ⟨?_, ?_⟩
    · intro i j hji
      have hjiv : j.val ≤ i.val := hji
      obtain ⟨hle, hiff⟩ := hupper (i.val + 1) (j.val + 1) (by omega)
        (by omega) (by have := i.isLt; omega)
      have hidx : i.val + 1 - (j.val + 1) + 1 = i.val - j.val + 1 := by omega
      rw [hidx] at hle hiff
      rw [w520_seq_eq (hA.add hB) (k := i.val + 1) (by omega) (by have := i.isLt; omega)
          (i := Fin.cast (by simp) i) (by simp),
        w520_seq_eq hA (k := j.val + 1) (by omega) (by have := j.isLt; omega)
          (i := Fin.cast (by simp) j) (by simp),
        w520_seq_eq hB (k := i.val - j.val + 1) (by omega) (by have := i.isLt; omega)
          (i := Fin.cast (by simp) (⟨i.val - j.val, by have := i.isLt; omega⟩ : Fin n))
          (by simp)] at hle hiff
      exact ⟨hle, hiff.trans w520_common_iff⟩
    · intro i j hij
      have hijv : i.val ≤ j.val := hij
      obtain ⟨hge, hiff⟩ := hlower (i.val + 1) (j.val + 1) (by omega)
        (by omega) (by have := j.isLt; omega)
      have hidx : i.val + 1 + n - (j.val + 1) = i.val + n - j.val := by
        have := j.isLt
        omega
      rw [hidx] at hge hiff
      rw [w520_seq_eq (hA.add hB) (k := i.val + 1) (by omega) (by have := i.isLt; omega)
          (i := Fin.cast (by simp) i) (by simp),
        w520_seq_eq hA (k := j.val + 1) (by omega) (by have := j.isLt; omega)
          (i := Fin.cast (by simp) j) (by simp),
        w520_seq_eq hB (k := i.val + n - j.val) (by have := j.isLt; omega) (by omega)
          (i := Fin.cast (by simp)
            (⟨n + i.val - j.val - 1, by have := j.isLt; omega⟩ : Fin n))
          (by simp; have := j.isLt; omega)] at hge hiff
      exact ⟨hge, hiff.trans w520_common_iff⟩
  · intro h n A B hA hB a b c ha hb hc
    have hA' : Matrix.IsHermitian A := w520_hermitian_iff.mp hA
    have hB' : Matrix.IsHermitian B := w520_hermitian_iff.mp hB
    obtain ⟨hupper, hlower⟩ := h n A B hA' hB'
    refine ⟨?_, ?_⟩
    · intro i j hj hji hin
      obtain ⟨hle, hiff⟩ := hupper (⟨i - 1, by omega⟩ : Fin n) (⟨j - 1, by omega⟩ : Fin n)
        (by show j - 1 ≤ i - 1; omega)
      dsimp only at hle hiff
      rw [w520_unique (hA'.add hB') hc (k := i) (by omega) hin
          (i := Fin.cast (by simp) (⟨i - 1, by omega⟩ : Fin n)) (by simp),
        w520_unique hA' ha (k := j) hj (by omega)
          (i := Fin.cast (by simp) (⟨j - 1, by omega⟩ : Fin n)) (by simp),
        w520_unique hB' hb (k := i - j + 1) (by omega) (by omega)
          (i := Fin.cast (by simp) (⟨i - 1 - (j - 1), by omega⟩ : Fin n))
          (by simp; omega)]
      exact ⟨hle, hiff.trans w520_common_iff.symm⟩
    · intro i j hi hij hjn
      obtain ⟨hge, hiff⟩ := hlower (⟨i - 1, by omega⟩ : Fin n) (⟨j - 1, by omega⟩ : Fin n)
        (by show i - 1 ≤ j - 1; omega)
      dsimp only at hge hiff
      rw [w520_unique (hA'.add hB') hc (k := i) hi (by omega)
          (i := Fin.cast (by simp) (⟨i - 1, by omega⟩ : Fin n)) (by simp),
        w520_unique hA' ha (k := j) (by omega) hjn
          (i := Fin.cast (by simp) (⟨j - 1, by omega⟩ : Fin n)) (by simp),
        w520_unique hB' hb (k := i + n - j) (by omega) (by omega)
          (i := Fin.cast (by simp) (⟨n + (i - 1) - (j - 1) - 1, by omega⟩ : Fin n))
          (by simp; omega)]
      exact ⟨hge, hiff.trans w520_common_iff.symm⟩
set_option maxHeartbeats 1000000 in
theorem solution : Audit.A8889.claim_7 ↔ Audit.A8889s7.claim_1 := w520_equiv

end Sub.S9420
