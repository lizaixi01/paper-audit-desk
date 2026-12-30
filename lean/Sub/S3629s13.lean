import Mathlib
import Audit.A3629
import Audit.A3629s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3629s13

open Audit.A3629 Audit.A3629s13

private theorem lineSum (n : ℕ) (a b : ℝ) (i : Fin n) :
    adjOf (uniformLaplacian n a b) i i = b := by
  simp only [adjOf, if_true, uniformLaplacian, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, onesMat, Matrix.of_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem asBlock (n : ℕ) (a b : ℝ) :
    augmentedLaplacian (uniformLaplacian n a b) =
      augBlockMat n (uniMat n a b) b ((n : ℝ) * b) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [augmentedLaplacian, lineSum, augBlockMat, Fin.isLt] <;> rfl

-- In the first formulation the inverse defaults to zero if the defining
-- predicate has no witness. The formula must rule out that case.
private theorem identify {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hz : moorePenrose M = 0 → M = 0) : isMP M (moorePenrose M) := by
  by_cases e : ∃ Y, IsMoorePenrose M Y
  · obtain ⟨Y,h⟩ := e
    rw [Audit.A3629.moorePenrose_eq_of_is h]
    exact h
  · have H : moorePenrose M = 0 := by
      unfold moorePenrose
      exact dif_neg e
    rw [H, hz H]
    simp [isMP]

private theorem loopMP (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (h : moorePenrose (uniformLaplacian n a 0) =
      (1 / ((n : ℝ) ^ 2 * a ^ 2)) • uniformLaplacian n a 0) :
    isMP (uniformLaplacian n a 0) (moorePenrose (uniformLaplacian n a 0)) := by
  apply identify
  intro e
  have hpos : (n : ℝ) > 0 := by exact_mod_cast (show 0 < n from hn)
  have nz : 1 / ((n : ℝ) ^ 2 * a ^ 2) ≠ 0 := by positivity
  exact (smul_eq_zero.mp (h.symm.trans e)).resolve_left nz

private theorem addNodeMP (n : ℕ) (hn : 1 ≤ n) (a b c d : ℝ) (hd : 0 < d)
    (h : moorePenrose (augmentedLaplacian (uniformLaplacian n a b)) =
      augmentedLaplacian (uniformLaplacian n c d)) :
    isMP (augmentedLaplacian (uniformLaplacian n a b))
      (moorePenrose (augmentedLaplacian (uniformLaplacian n a b))) := by
  apply identify
  intro e
  have hn' : (n : ℝ) > 0 := by exact_mod_cast (show 0 < n from hn)
  have eqn := congrArg (fun P : Matrix (Fin (n+1)) (Fin (n+1)) ℝ =>
    P (Fin.last n) (Fin.last n)) (h.symm.trans e)
  simp only [augmentedLaplacian_last_last, lineSum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.zero_apply] at eqn
  exact ((mul_pos hn' hd).ne' eqn).elim

private theorem emptyBlock (M : Matrix (Fin 0) (Fin 0) ℝ) (b : ℝ) :
    augBlockMat 0 M b ((0 : ℕ) * b) = 0 := by
  ext i j
  simp [augBlockMat]

theorem solution : Audit.A3629.claim_13 ↔ Audit.A3629s13.claim_1 := by
  constructor
  · intro H n a b ha hb
    by_cases k : n = 0
    · subst n
      refine ⟨fun _ => ⟨0, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
        fun _ => ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _⟩, ?_⟩
      · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
          Subsingleton.elim _ _⟩
      · intro _
        dsimp only
        rw [emptyBlock, emptyBlock]
        exact ⟨0, by simp [isMP], rfl⟩
    have hn := Nat.one_le_iff_ne_zero.mpr k
    obtain ⟨⟨h, h'⟩, inv, aug⟩ := H n hn a ha
    refine ⟨?_, ?_, ?_⟩
    · intro be
      subst b
      exact ⟨_, loopMP n hn a ha h, h, h'⟩
    · intro bp
      obtain ⟨_, eqn, pos⟩ := inv b bp
      rw [eqn] at pos
      exact ⟨pos,eqn⟩
    · intro bp
      let d := 1 / (b * ((n : ℝ) + 1) ^ 2)
      let c := -d * (a - ((n : ℝ) + 2) * b) / (a * (n : ℝ) + b)
      have hd : 0 < d := by unfold d; positivity
      have e := addNodeMP n hn a b c d hd (aug b bp)
      rw [← asBlock n a b]
      exact ⟨_, e, (aug b bp).trans (asBlock n c d)⟩
  · intro H n hn a ha
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨P, hp, e, e'⟩ := (H n a 0 ha le_rfl).1 rfl
      have t := Audit.A3629.moorePenrose_eq_of_is (A := uniMat n a 0) (X := P) hp
      exact ⟨t.trans e, t.trans e'⟩
    · intro b hb
      obtain ⟨pos, e⟩ := (H n a b ha hb.le).2.1 hb
      have p : ∀ i j : Fin n, 0 < (uniMat n a b)⁻¹ i j := by
        rw [e]
        exact pos
      refine ⟨?_, e, p⟩
      by_contra d
      let i : Fin n := ⟨0, hn⟩
      have f : 0 < (uniformLaplacian n a b)⁻¹ i i := p i i
      rw [Matrix.nonsing_inv_apply_not_isUnit _ d, Matrix.zero_apply] at f
      exact (lt_irrefl _) f
    · intro b hb
      let d := 1 / (b * ((n : ℝ) + 1) ^ 2)
      let c := -d * (a - ((n : ℝ) + 2) * b) / (a * (n : ℝ) + b)
      obtain ⟨P,hp,e⟩ := (H n a b ha hb.le).2.2 hb
      have q : IsMoorePenrose (augmentedLaplacian (uniformLaplacian n a b)) P := by
        rw [asBlock]
        exact hp
      exact (Audit.A3629.moorePenrose_eq_of_is q).trans (e.trans (asBlock n c d).symm)

end Sub.S3629s13
