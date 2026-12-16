import Mathlib
import Audit.A3908
import Audit.A3908s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3908s11

private lemma nat_dist_eq_one_iff (a b : ℕ) :
    Nat.dist a b = 1 ↔ a + 1 = b ∨ b + 1 = a := by
  dsimp [Nat.dist]
  omega

private lemma triA_eq_paperA (N p : ℕ) :
    Audit.A3908.triA (N * p + 1) = Audit.A3908s11.paperA N p := by
  ext i j
  simp only [Audit.A3908.triA, Audit.A3908s11.paperA, nat_dist_eq_one_iff]

private lemma blockB_eq_paperBk (N p : ℕ) (k : Fin N) :
    Audit.A3908.blockB N p k.val = Audit.A3908s11.paperBk N p (k.val + 1) := by
  ext i j
  simp only [Audit.A3908.blockB, Audit.A3908s11.paperBk, Nat.add_sub_cancel, nat_dist_eq_one_iff]
  have hmul : (k.val + 1) * p = k.val * p + p := by ring
  rw [hmul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, true_and]
    split_ifs <;> first | rfl | omega
  · simp only [hij, ↓reduceIte, false_and]
    split_ifs <;> first | rfl | omega

private lemma blockA_eq_paperAk (N p : ℕ) (hN : 1 < N) (k : Fin N) :
    Audit.A3908.blockA N p k.val = Audit.A3908s11.paperAk N p (k.val + 1) := by
  ext i j
  simp only [Audit.A3908.blockA, Audit.A3908s11.paperAk, blockB_eq_paperBk]
  have h1N : (1 : ℕ) ≠ N := by omega
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte, h1N, zero_add, Audit.A3908s11.paperE,
      Matrix.add_apply]
    simp only [false_and, ↓reduceIte, add_zero]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj]
  · by_cases hkN : k.val + 1 = N
    · simp only [hk0, hkN, ↓reduceIte, false_and, add_zero, h1N.symm, Audit.A3908s11.paperE,
        Matrix.add_apply]
      by_cases hi : i.val = N * p <;> by_cases hj : j.val = N * p <;> simp [hi, hj]
    · simp [hk0, hkN]

private lemma rhs_eq_paperBvec (N p : ℕ) :
    Audit.A3908.rhs (N * p + 1) = Audit.A3908s11.paperBvec N p := by
  ext i
  simp [Audit.A3908.rhs, Audit.A3908s11.paperBvec]

private lemma printedW_eq_paperWStar (N p : ℕ) :
    Audit.A3908.printedW N p = Audit.A3908s11.paperWStar N p := by
  ext i
  simp only [Audit.A3908.printedW, Audit.A3908s11.paperWStar]
  push_cast
  rfl

private lemma paddedW_eq_paperTildeW (N p : ℕ) :
    Audit.A3908.paddedW N p = Audit.A3908s11.paperTildeW N p := by
  ext i
  simp [Audit.A3908.paddedW, Audit.A3908s11.paperTildeW]

private lemma euclidNorm_eq_paperNorm2 {m : ℕ} (v : Fin m → ℝ) :
    Audit.A3908.euclidNorm v = Audit.A3908s11.paperNorm2 v := by
  simp only [Audit.A3908.euclidNorm, Audit.A3908s11.paperNorm2, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs]

private lemma quadF_eq_paperF (N p : ℕ) (mu : ℝ) (w : Fin (N * p + 1) → ℝ) :
    Audit.A3908.quadF N p mu w = Audit.A3908s11.paperF N p mu w := by
  simp only [Audit.A3908.quadF, Audit.A3908s11.paperF, Audit.A3908s11.paperDot,
    triA_eq_paperA, rhs_eq_paperBvec]

private lemma sum_blockA_eq_Icc (N p : ℕ) (hN : 1 < N) :
    (∑ k : Fin N, Audit.A3908.blockA N p k.val) =
      ∑ k ∈ Finset.Icc 1 N, Audit.A3908s11.paperAk N p k := by
  refine Finset.sum_bij (fun (k : Fin N) _ => k.val + 1) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
  · intro k1 _ k2 _ h
    exact Fin.ext (by omega)
  · intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN⟩
    refine ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro k _
    exact blockA_eq_paperAk N p hN k

private lemma sum_ranks (N p : ℕ) (hN : 1 < N)
    (hrank : ∀ k : Fin N, (Audit.A3908.blockA N p k.val).rank =
      if k.val = 0 ∨ k.val + 1 = N then p + 1 else p) :
    (∑ k : Fin N, (Audit.A3908.blockA N p k.val).rank) = N * p + 2 := by
  have h1 : ∀ k : Fin N, (Audit.A3908.blockA N p k.val).rank =
      p + (if k.val = 0 then 1 else 0) + (if k.val + 1 = N then 1 else 0) := by
    intro k
    rw [hrank k]
    split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have hz : (∑ k : Fin N, if k.val = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [hk0]
    · simp
  have hlast : (∑ k : Fin N, if k.val + 1 = N then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
    · simp [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    · intro k _ hk
      have hkN : k.val + 1 ≠ N := fun h => hk (Fin.ext (by dsimp only; omega))
      simp [hkN]
    · simp
  rw [hz, hlast]

theorem solution : Audit.A3908.claim_11 ↔ Audit.A3908s11.claim_1 := by
  unfold Audit.A3908.claim_11 Audit.A3908s11.claim_1
  constructor
  · intro h N p mu hp hN hmu
    rcases h N p hN hp mu hmu with ⟨hpsd, hrank, hX, hW, hmin, hpad⟩
    rcases hX with ⟨X, hX_eq, hsum_rank, htri_sum, htri_X⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hkN
      let kf : Fin N := ⟨k - 1, by omega⟩
      have hkf : kf.val + 1 = k := by dsimp [kf]; omega
      have hAk : Audit.A3908.blockA N p kf.val = Audit.A3908s11.paperAk N p k := by
        rw [← hkf]; exact blockA_eq_paperAk N p hN kf
      rw [← hAk]
      refine ⟨(hpsd kf).1, ?_⟩
      intro v
      simpa only [euclidNorm_eq_paperNorm2] using (hpsd kf).2 v
    · intro k hk2 hkN
      let kf : Fin N := ⟨k - 1, by omega⟩
      have hkf : kf.val + 1 = k := by dsimp [kf]; omega
      have hAk : Audit.A3908.blockA N p kf.val = Audit.A3908s11.paperAk N p k := by
        rw [← hkf]; exact blockA_eq_paperAk N p hN kf
      rw [← hAk, hrank kf]
      have h0 : kf.val ≠ 0 := by dsimp [kf]; omega
      have hN' : kf.val + 1 ≠ N := by omega
      simp [h0, hN']
    · let k0 : Fin N := ⟨0, by omega⟩
      have hAk : Audit.A3908.blockA N p k0.val = Audit.A3908s11.paperAk N p 1 :=
        blockA_eq_paperAk N p hN k0
      rw [← hAk, hrank k0]
      simp [k0]
    · let klast : Fin N := ⟨N - 1, by omega⟩
      have hklast : klast.val + 1 = N := by dsimp [klast]; omega
      have hAk : Audit.A3908.blockA N p klast.val = Audit.A3908s11.paperAk N p N := by
        convert blockA_eq_paperAk N p hN klast
        exact hklast.symm
      rw [← hAk, hrank klast]
      simp [klast, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    · intro k hk1 hkN
      let kf : Fin N := ⟨k - 1, by omega⟩
      have hkf : kf.val + 1 = k := by dsimp [kf]; omega
      have hAk : Audit.A3908.blockA N p kf.val = Audit.A3908s11.paperAk N p k := by
        rw [← hkf]; exact blockA_eq_paperAk N p hN kf
      let e : Fin (Audit.A3908s11.paperAk N p k).rank ≃
          Fin (Audit.A3908.blockA N p kf.val).rank :=
        Equiv.cast (congrArg Fin (congrArg Matrix.rank hAk.symm))
      let Xk : Matrix (Fin (Audit.A3908s11.paperAk N p k).rank) (Fin (N * p + 1)) ℝ :=
        fun r c => X kf (e r) c
      have hXk_mul : Audit.A3908s11.paperAk N p k = Xk.transpose * Xk := by
        calc Audit.A3908s11.paperAk N p k
            = Audit.A3908.blockA N p kf.val := hAk.symm
          _ = (X kf).transpose * X kf := (hX_eq kf).1
          _ = Xk.transpose * Xk := by
              ext i j
              simp only [Xk, Matrix.mul_apply, Matrix.transpose_apply]
              exact (Equiv.sum_comp e (fun r => X kf r i * X kf r j)).symm
      refine ⟨Xk, hXk_mul, ?_⟩
      intro r c hc
      refine ⟨?_, fun hk1' => ?_⟩
      · have hc' : c.val < kf.val * p ∨ (kf.val + 1) * p < c.val := by
          simpa [kf, hkf] using hc
        exact (hX_eq kf).2 (e r) c hc'
      · subst hk1'
        have hkf0 : kf = ⟨0, by omega⟩ := Fin.ext (by simp [kf])
        refine ⟨by rw [← hXk_mul], ?_⟩
        rw [← hAk, hkf0, ← paddedW_eq_paperTildeW, ← rhs_eq_paperBvec]
        exact hpad
    · let e : Fin (N * p + 2) ≃
          (k : Fin N) × Fin (Audit.A3908.blockA N p k.val).rank :=
        (Equiv.cast (congrArg Fin hsum_rank.symm)).trans finSigmaFinEquiv.symm
      refine ⟨fun r i => X (e r).1 (e r).2 i, ?_, ?_⟩
      · rw [← triA_eq_paperA, htri_sum, sum_blockA_eq_Icc N p hN]
      · rw [← triA_eq_paperA, htri_X]
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        exact (Equiv.sum_comp e (fun r => X r.1 r.2 i * X r.1 r.2 j)).symm
    · rw [← printedW_eq_paperWStar, ← triA_eq_paperA, ← rhs_eq_paperBvec]
      exact hW
    · intro i
      simp only [Audit.A3908s11.paperWStar]
    · intro w
      rw [← printedW_eq_paperWStar, ← quadF_eq_paperF, ← quadF_eq_paperF]
      exact hmin (Set.mem_univ w)
    · let k0 : Fin N := ⟨0, by omega⟩
      have hAk : Audit.A3908.blockA N p k0.val = Audit.A3908s11.paperAk N p 1 :=
        blockA_eq_paperAk N p hN k0
      let e : Fin (Audit.A3908s11.paperAk N p 1).rank ≃
          Fin (Audit.A3908.blockA N p k0.val).rank :=
        Equiv.cast (congrArg Fin (congrArg Matrix.rank hAk.symm))
      let X1 : Matrix (Fin (Audit.A3908s11.paperAk N p 1).rank) (Fin (N * p + 1)) ℝ :=
        fun r c => X k0 (e r) c
      have hX1 : Audit.A3908s11.paperAk N p 1 = X1.transpose * X1 := by
        calc Audit.A3908s11.paperAk N p 1
            = Audit.A3908.blockA N p k0.val := hAk.symm
          _ = (X k0).transpose * X k0 := (hX_eq k0).1
          _ = X1.transpose * X1 := by
              ext i j
              simp only [X1, Matrix.mul_apply, Matrix.transpose_apply]
              exact (Equiv.sum_comp e (fun r => X k0 r i * X k0 r j)).symm
      have hpad1 : Matrix.mulVec (Audit.A3908s11.paperAk N p 1) (Audit.A3908s11.paperTildeW N p) =
          Audit.A3908s11.paperBvec N p := by
        rw [← hAk, ← paddedW_eq_paperTildeW, ← rhs_eq_paperBvec]
        exact hpad
      exact ⟨X1, hX1, by rw [← hX1], by rw [← hX1]; exact hpad1⟩
  · intro h N p hN hp mu hmu
    rcases h N p mu hp hN hmu with
      ⟨hpsd, hrank_mid, hrank_1, hrank_N, hXk, hX_sum, hW, _, hmin, hX1⟩
    have hrank_all : ∀ k : Fin N, (Audit.A3908.blockA N p k.val).rank =
        if k.val = 0 ∨ k.val + 1 = N then p + 1 else p := by
      intro k
      rw [blockA_eq_paperAk N p hN k]
      by_cases hk0 : k.val = 0
      · simp [hk0, hrank_1]
      · by_cases hkN : k.val + 1 = N
        · simp [hk0, hkN, hrank_N]
        · simp only [hk0, hkN, or_self, ↓reduceIte]
          exact hrank_mid (k.val + 1) (by omega) (by omega)
    refine ⟨?_, hrank_all, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [blockA_eq_paperAk N p hN k]
      have h1 := hpsd (k.val + 1) (by omega) k.isLt
      refine ⟨h1.1, ?_⟩
      intro x
      simpa only [euclidNorm_eq_paperNorm2] using h1.2 x
    · choose Xk hXk_eq hXk_supp using fun k : Fin N => hXk (k.val + 1) (by omega) k.isLt
      let X : (k : Fin N) → Matrix (Fin (Audit.A3908.blockA N p k.val).rank) (Fin (N * p + 1)) ℝ :=
        fun k r c =>
          let e : Fin (Audit.A3908.blockA N p k.val).rank ≃
              Fin (Audit.A3908s11.paperAk N p (k.val + 1)).rank :=
            Equiv.cast (congrArg Fin (congrArg Matrix.rank (blockA_eq_paperAk N p hN k)))
          Xk k (e r) c
      have hX_prop : ∀ k : Fin N, Audit.A3908.blockA N p k.val = (X k).transpose * X k ∧
          ∀ r i, i.val < k.val * p ∨ (k.val + 1) * p < i.val → X k r i = 0 := by
        intro k
        let e : Fin (Audit.A3908.blockA N p k.val).rank ≃
            Fin (Audit.A3908s11.paperAk N p (k.val + 1)).rank :=
          Equiv.cast (congrArg Fin (congrArg Matrix.rank (blockA_eq_paperAk N p hN k)))
        refine ⟨?_, ?_⟩
        · calc Audit.A3908.blockA N p k.val
              = Audit.A3908s11.paperAk N p (k.val + 1) := blockA_eq_paperAk N p hN k
            _ = (Xk k).transpose * Xk k := hXk_eq k
            _ = (X k).transpose * X k := by
                ext i j
                simp only [X, Matrix.mul_apply, Matrix.transpose_apply]
                exact (Equiv.sum_comp e (fun r => Xk k r i * Xk k r j)).symm
        · intro r i hi
          have hi' : i.val < (k.val + 1 - 1) * p ∨ (k.val + 1) * p < i.val := by
            simpa only [Nat.add_sub_cancel] using hi
          exact (hXk_supp k (e r) i hi').1
      have htri_sum : Audit.A3908.triA (N * p + 1) = ∑ k : Fin N, Audit.A3908.blockA N p k.val := by
        rw [triA_eq_paperA, sum_blockA_eq_Icc N p hN]
        exact hX_sum.choose_spec.1
      refine ⟨X, hX_prop, sum_ranks N p hN hrank_all, htri_sum, ?_⟩
      rw [htri_sum]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sum_apply]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [congrFun (congrFun (hX_prop k).1 i) j]
      dsimp only
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    · rw [printedW_eq_paperWStar, triA_eq_paperA, rhs_eq_paperBvec]
      exact hW
    · intro w _
      change Audit.A3908.quadF N p mu (Audit.A3908.printedW N p) ≤ Audit.A3908.quadF N p mu w
      rw [quadF_eq_paperF, quadF_eq_paperF, printedW_eq_paperWStar]
      exact hmin w
    · rcases hX1 with ⟨X1, hX1_eq, h1, h2⟩
      rw [blockA_eq_paperAk N p hN ⟨0, by omega⟩, paddedW_eq_paperTildeW, rhs_eq_paperBvec]
      simpa [hX1_eq] using h2

end Sub.S3908s11
