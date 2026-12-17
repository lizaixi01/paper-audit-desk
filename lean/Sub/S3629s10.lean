import Mathlib
import Audit.A3629
import Audit.A3629s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3629s10

private lemma stdBasis_eq_pi_single {n : ℕ} (i : Fin n) :
    Audit.A3629s10.stdBasis n i = Pi.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [Audit.A3629s10.stdBasis]
  · simp [Audit.A3629s10.stdBasis, Pi.single_apply, hk, Ne.symm hk]

private lemma boundaryEmbed_eq_castLE {k n : ℕ} (h : k ≤ n) (i : Fin k) :
    Audit.A3629.boundaryEmbed h i = Fin.castLE h i :=
  Fin.ext rfl

private lemma submatrix_eq_dirichlet {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    L.submatrix (Audit.A3629.boundaryEmbed (Nat.sub_le n 1))
        (Audit.A3629.boundaryEmbed (Nat.sub_le n 1)) =
      Audit.A3629s10.dirichletLaplacian L := by
  ext i j
  rfl

private lemma isMoorePenrose_unique {n : ℕ} {A X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : Audit.A3629.IsMoorePenrose A X) (hY : Audit.A3629.IsMoorePenrose A Y) :
    X = Y := by
  rcases hX with ⟨hAXA, hXAX, hAXt, hXAt⟩
  rcases hY with ⟨hAYA, hYAY, hAYt, hYAt⟩
  have hAX_eq : A * X = A * Y := by
    calc
      A * X = (A * Y * A) * X := by rw [hAYA]
      _ = (A * Y) * (A * X) := by simp only [mul_assoc]
      _ = (A * Y).transpose * (A * X).transpose := by rw [hAYt, hAXt]
      _ = ((A * X) * (A * Y)).transpose := by rw [← Matrix.transpose_mul]
      _ = (A * X * A * Y).transpose := by simp only [mul_assoc]
      _ = (A * Y).transpose := by rw [hAXA]
      _ = A * Y := hAYt
  have hXA_eq : X * A = Y * A := by
    calc
      X * A = X * (A * Y * A) := by rw [hAYA]
      _ = (X * A) * (Y * A) := by simp only [mul_assoc]
      _ = (X * A).transpose * (Y * A).transpose := by rw [hXAt, hYAt]
      _ = ((Y * A) * (X * A)).transpose := by rw [← Matrix.transpose_mul]
      _ = (Y * (A * X * A)).transpose := by simp only [mul_assoc]
      _ = (Y * A).transpose := by rw [hAXA]
      _ = Y * A := hYAt
  calc
    X = X * A * X := hXAX.symm
    _ = (Y * A) * X := by rw [hXA_eq]
    _ = Y * (A * X) := by simp only [mul_assoc]
    _ = Y * (A * Y) := by rw [hAX_eq]
    _ = Y * A * Y := by simp only [mul_assoc]
    _ = Y := hYAY

private lemma isMoorePenrose_of_reg_inv {n : ℕ} (hn : 0 < n)
    {L M : Matrix (Fin n) (Fin n) ℝ}
    (hsym : L.transpose = L) (hsum : ∀ i, ∑ j : Fin n, L i j = 0)
    (hunit : IsUnit (L + ((1 : ℝ) / (n : ℝ)) • Audit.A3629.onesMat n).det)
    (hinv : (L + ((1 : ℝ) / (n : ℝ)) • Audit.A3629.onesMat n)⁻¹ =
      M + ((1 : ℝ) / (n : ℝ)) • Audit.A3629.onesMat n) :
    Audit.A3629.IsMoorePenrose L M := by
  set K : Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / (n : ℝ)) • Audit.A3629.onesMat n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hKt : K.transpose = K := by
    ext i j
    simp [K, Audit.A3629.onesMat]
  have hKK : K * K = K := by
    ext i j
    simp only [K, Audit.A3629.onesMat, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hn_ne, one_mul]
  have hLK : L * K = 0 := by
    ext i j
    simp only [K, Audit.A3629.onesMat, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, Matrix.zero_apply]
    rw [← Finset.sum_mul, hsum i, zero_mul]
  have hKL : K * L = 0 := by
    ext i j
    have hcol : ∑ k : Fin n, L k j = 0 := by
      have hcol' : ∀ k : Fin n, L k j = L j k := fun k => congr_fun (congr_fun hsym j) k
      simp_rw [hcol']
      exact hsum j
    simp only [K, Audit.A3629.onesMat, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, Matrix.zero_apply]
    rw [← Finset.mul_sum, hcol, mul_zero]
  have hR : (L + K) * (M + K) = 1 := by
    rw [← hinv]
    exact Matrix.mul_nonsing_inv (L + K) hunit
  have hL_mul : (M + K) * (L + K) = 1 := by
    rw [← hinv]
    exact Matrix.nonsing_inv_mul (L + K) hunit
  have hR' : L * M + K * M + K = 1 := by
    calc
      L * M + K * M + K = L * M + L * K + (K * M + K * K) := by
        rw [hLK, hKK]
        abel
      _ = (L + K) * (M + K) := by
        rw [← mul_add, ← mul_add, ← add_mul]
      _ = 1 := hR
  have hKM : K * M = 0 := by
    have h1 : K * (L * M + K * M + K) = K * 1 := congrArg (K * ·) hR'
    rw [mul_add, mul_add, ← mul_assoc, hKL, zero_mul, zero_add,
        ← mul_assoc, hKK, mul_one] at h1
    exact add_right_cancel (b := K) (by simpa [zero_add] using h1)
  have hLM : L * M = 1 - K := by
    rw [hKM, add_zero] at hR'
    exact eq_sub_of_add_eq hR'
  have hL' : M * L + M * K + K = 1 := by
    calc
      M * L + M * K + K = M * L + M * K + (K * L + K * K) := by
        rw [hKL, hKK, zero_add]
      _ = (M + K) * (L + K) := by
        rw [← mul_add, ← mul_add, ← add_mul]
      _ = 1 := hL_mul
  have hMK : M * K = 0 := by
    have h1 : (M * L + M * K + K) * K = 1 * K := congrArg (· * K) hL'
    rw [add_mul, add_mul, mul_assoc, hLK, mul_zero, zero_add,
        mul_assoc, hKK, one_mul] at h1
    exact add_right_cancel (b := K) (by simpa [zero_add] using h1)
  have hML : M * L = 1 - K := by
    rw [hMK, add_zero] at hL'
    exact eq_sub_of_add_eq hL'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLM, sub_mul, one_mul, hKL, sub_zero]
  · rw [hML, sub_mul, one_mul, hKM, sub_zero]
  · simp [hLM, hKt]
  · simp [hML, hKt]

private lemma walk_crosses_cut {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    {S : Finset (Fin n)} :
    ∀ {a b : Fin n}, (Audit.A3629.graphOf L).Walk a b → a ∈ S → b ∉ S →
      ∃ i ∈ S, ∃ j ∉ S, L i j ≠ 0
  | _, _, SimpleGraph.Walk.nil, ha, hb => (hb ha).elim
  | a, _, SimpleGraph.Walk.cons (v := y) hadj w', ha, hb =>
    if hy : y ∈ S then walk_crosses_cut w' hy hb
    else ⟨a, ha, y, hy, hadj.2.1.ne⟩

theorem solution : Audit.A3629.claim_10 ↔ Audit.A3629s10.claim_1 := by
  constructor
  · intro h10 n hn L hL
    rcases hL with ⟨hsym, hoff, hsum, hcut⟩
    have hirr : Audit.A3629.IsIrreducibleLaplacian L := by
      refine ⟨⟨hsym, hoff, fun i => (hsum i).ge⟩, ?_⟩
      refine { preconnected := ?_, nonempty := ⟨⟨0, hn⟩⟩ }
      intro u v
      classical
      let S : Finset (Fin n) :=
        Finset.univ.filter (fun x => (Audit.A3629.graphOf L).Reachable u x)
      have hSne : S.Nonempty :=
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩
      have hS : S = Finset.univ := by
        by_contra hSnu
        obtain ⟨i, hiS, j, hjS, hij_ne⟩ := hcut S hSne hSnu
        have hreach_ui : (Audit.A3629.graphOf L).Reachable u i :=
          (Finset.mem_filter.mp hiS).2
        have hij_neq : i ≠ j := fun h => hjS (h ▸ hiS)
        have hij_lt : L i j < 0 := lt_of_le_of_ne (hoff i j hij_neq) hij_ne
        have hji_lt : L j i < 0 := by
          have hji_eq : L j i = L i j := congr_fun (congr_fun hsym i) j
          rw [hji_eq]
          exact hij_lt
        have hadj : (Audit.A3629.graphOf L).Adj i j := ⟨hij_neq, hij_lt, hji_lt⟩
        have hreach_uj : (Audit.A3629.graphOf L).Reachable u j :=
          hreach_ui.trans hadj.reachable
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hreach_uj⟩)
      exact (Finset.mem_filter.mp (hS ▸ Finset.mem_univ v)).2
    have hloopless : Audit.A3629.IsLooplessLaplacian L :=
      ⟨⟨hsym, hoff, fun i => (hsum i).ge⟩, hsum⟩
    rcases h10 n L hirr hloopless with ⟨h1, h2, h3⟩
    have hmp : Audit.A3629.moorePenrose L = Audit.A3629s10.moorePenrose L := by
      obtain ⟨hunit1, hinv1⟩ := h1 1 one_ne_zero
      rw [one_mul] at hinv1
      have hMP_A : Audit.A3629.IsMoorePenrose L (Audit.A3629.moorePenrose L) :=
        isMoorePenrose_of_reg_inv hn hsym hsum hunit1 hinv1
      have hex : ∃ B, Audit.A3629s10.isMoorePenrose L B :=
        ⟨Audit.A3629.moorePenrose L, hMP_A⟩
      have hMP_B : Audit.A3629s10.isMoorePenrose L (Audit.A3629s10.moorePenrose L) :=
        Classical.epsilon_spec hex
      exact isMoorePenrose_unique hMP_A hMP_B
    refine ⟨?_, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨hunit, hinv⟩ := h1 δ hδ
      refine ⟨isUnit_iff_ne_zero.mp hunit, ?_⟩
      rw [← hmp]
      exact hinv
    · intro δ hδ i j
      refine ⟨rfl, ?_⟩
      unfold Audit.A3629s10.quadForm
      simp only [stdBasis_eq_pi_single, ← hmp]
      exact h2 δ hδ i j
    · intro hn3
      obtain ⟨hunit, hsub⟩ := h3 hn3
      refine ⟨?_, ?_⟩
      · rw [← submatrix_eq_dirichlet L]
        exact isUnit_iff_ne_zero.mp hunit
      · intro i j
        refine ⟨rfl, ?_⟩
        unfold Audit.A3629s10.quadForm
        rw [← submatrix_eq_dirichlet L]
        simp only [stdBasis_eq_pi_single, ← boundaryEmbed_eq_castLE (Nat.sub_le n 1), ← hmp]
        exact hsub i j
  · intro h1 n L hirr hloopless
    rcases hirr with ⟨⟨hsym, hoff, _⟩, hconn⟩
    rcases hloopless with ⟨_, hsum⟩
    have hn : 0 < n := by
      obtain ⟨x⟩ := hconn.nonempty
      exact x.pos
    have hL : Audit.A3629s10.isSymmIrredLooplessLaplacian L := by
      refine ⟨hsym, hoff, hsum, ?_⟩
      intro S hSne hSnu
      obtain ⟨u, hu⟩ := hSne
      have ⟨v, hv⟩ : ∃ v, v ∉ S := by
        by_contra h_all
        apply hSnu
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        exact h_all ⟨x, hx⟩
      obtain ⟨w⟩ := hconn.preconnected u v
      exact walk_crosses_cut w hu hv
    rcases h1 n hn L hL with ⟨hc1, hc2, hc3⟩
    have hmp : Audit.A3629.moorePenrose L = Audit.A3629s10.moorePenrose L := by
      obtain ⟨hdet1, hinv1⟩ := hc1 1 one_ne_zero
      rw [one_mul] at hinv1
      have hMP_B : Audit.A3629.IsMoorePenrose L (Audit.A3629s10.moorePenrose L) :=
        isMoorePenrose_of_reg_inv hn hsym hsum (isUnit_iff_ne_zero.mpr hdet1) hinv1
      have hex : ∃ X, Audit.A3629.IsMoorePenrose L X :=
        ⟨Audit.A3629s10.moorePenrose L, hMP_B⟩
      have hMP_A : Audit.A3629.IsMoorePenrose L (Audit.A3629.moorePenrose L) := by
        simp only [Audit.A3629.moorePenrose, dif_pos hex]
        exact Classical.choose_spec hex
      exact isMoorePenrose_unique hMP_A hMP_B
    refine ⟨?_, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨hdet, hinv⟩ := hc1 δ hδ
      refine ⟨isUnit_iff_ne_zero.mpr hdet, ?_⟩
      rw [hmp]
      exact hinv
    · intro δ hδ i j
      simp only [Audit.A3629.effRes, ← stdBasis_eq_pi_single, hmp]
      exact (hc2 δ hδ i j).2
    · intro hn3
      obtain ⟨hdet, hsub_eq⟩ := hc3 hn3
      refine ⟨?_, ?_⟩
      · rw [submatrix_eq_dirichlet L]
        exact isUnit_iff_ne_zero.mpr hdet
      · intro i j
        simp only [Audit.A3629.effRes, submatrix_eq_dirichlet L,
          ← stdBasis_eq_pi_single, boundaryEmbed_eq_castLE (Nat.sub_le n 1), hmp]
        exact (hsub_eq i j).2

end Sub.S3629s10
