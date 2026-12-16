import Mathlib
import Audit.A2883
import Audit.A2883s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2883s11

private lemma rank_map_ringHom {m F L : Type*} [Fintype m] [DecidableEq m]
    [Field F] [Field L] (f : F →+* L) (M : Matrix m m F) :
    (M.map f).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, hVU⟩ := M.exists_rank_normal_form
  have hVf : IsUnit (f.mapMatrix V).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hV.map f.mapMatrix)
  have hUf : IsUnit (f.mapMatrix U).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hU.map f.mapMatrix)
  have h1 : (M.map f).rank = ((f.mapMatrix V) * (M.map f) * (f.mapMatrix U)).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (f.mapMatrix U) _ hUf,
      Matrix.rank_mul_eq_right_of_isUnit_det (f.mapMatrix V) _ hVf]
  have h2 : (f.mapMatrix V) * (M.map f) * (f.mapMatrix U) =
      (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) L) 0 0 0).submatrix e e := by
    have hmul : (f.mapMatrix V) * (M.map f) * (f.mapMatrix U) = f.mapMatrix (V * M * U) := by
      simp [RingHom.mapMatrix_apply, Matrix.map_mul]
    rw [hmul, hVU]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  rw [h1, h2, Matrix.rank_submatrix]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
    Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin M.rank ⊕ Fin (Fintype.card m - M.rank) //
      Sum.elim (fun _ => (1 : L)) (fun _ => (0 : L)) i ≠ 0} = Fintype.card (Fin M.rank) :=
    Fintype.card_congr
      { toFun := fun x => match x with
          | ⟨Sum.inl a, _⟩ => a
          | ⟨Sum.inr _, h⟩ => absurd rfl h
        invFun := fun a => ⟨Sum.inl a, by simp⟩
        left_inv := by rintro ⟨a | a, ha⟩ <;> [rfl; exact absurd rfl ha]
        right_inv := fun _ => rfl }
  simpa using hcard

theorem solution : Audit.A2883.claim_11 ↔ Audit.A2883s11.claim_1 := by
  unfold Audit.A2883.claim_11 Audit.A2883s11.claim_1
  constructor
  · intro h r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨fun i _ => Fin.elim0 (i.cast (by decide)), ?_, ?_, ?_⟩
      · intro i; exact Fin.elim0 (i.cast (by decide))
      · have hle := Matrix.rank_le_card_width
          (Matrix.map (fun i _ => Fin.elim0 (i.cast (by decide)) :
            Matrix (Fin (Nat.choose (0 + 1) 2)) (Fin (Nat.choose (0 + 1) 2)) ℤ)
            (Int.cast : ℤ → ℝ))
        have hcard : Fintype.card (Fin (Nat.choose (0 + 1) 2)) = 0 := by decide
        omega
      · intro i; exact Fin.elim0 (i.cast (by decide))
    · have : CharZero (ULift ℝ) :=
        ⟨fun a b hab => Nat.cast_injective (congrArg ULift.down hab)⟩
      obtain ⟨A', h1, h2, h3⟩ := h (ULift ℝ) r (Nat.succ_le_of_lt hr)
      choose A hA_cast hA_abs using fun i j => h3 i j
      refine ⟨A, ?_, ?_, ?_⟩
      · intro i j
        have h_had := congr_fun (congr_fun h1 i) j
        simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.one_apply] at h_had
        rw [hA_cast i j, hA_cast j i] at h_had
        have h_had' : ((A i j * A j i : ℤ) : ℝ) =
            ((if i = j then (1 : ℤ) else 0 : ℤ) : ℝ) := by
          have := congrArg (ULift.ringEquiv (R := ℝ)) h_had
          simpa [map_mul, apply_ite] using this
        exact Int.cast_injective h_had'
      · have h_eq : Matrix.map A (Int.cast : ℤ → ℝ) =
            Matrix.map A' (ULift.ringEquiv (R := ℝ)).toRingHom := by
          ext i j
          rw [Matrix.map_apply, hA_cast i j]
          exact (map_intCast _ (A i j)).symm
        change (Matrix.map A (Int.cast : ℤ → ℝ)).rank = r
        rw [h_eq]
        exact (rank_map_ringHom _ A').trans h2
      · intro i j
        obtain ⟨n, k, hnk⟩ := hA_abs i j
        refine ⟨n, k, ?_⟩
        rcases Int.natAbs_eq (A i j) with hpos | hneg
        · left; omega
        · right; omega
  · intro h K _ _ r _
    obtain ⟨A, h1, h2, h3⟩ := h r
    refine ⟨A.map (Int.cast : ℤ → K), ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.one_apply]
      have hij := h1 i j
      split_ifs at hij ⊢
      · exact_mod_cast hij
      · exact_mod_cast hij
    · have hQ_K : A.map (Int.cast : ℤ → K) =
          (A.map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) := by
        ext i j; simp
      have hQ_R : A.map (Int.cast : ℤ → ℝ) =
          (A.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) := by
        ext i j; simp
      rw [hQ_K, rank_map_ringHom]
      rw [hQ_R, rank_map_ringHom] at h2
      exact h2
    · intro i j
      refine ⟨A i j, rfl, ?_⟩
      obtain ⟨a, b, hab | hab⟩ := h3 i j
      · exact ⟨a, b, by omega⟩
      · exact ⟨a, b, by omega⟩

end Sub.S2883s11
