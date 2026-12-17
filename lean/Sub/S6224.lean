import Audit.A1681
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6224

open Audit.A1681
open scoped BigOperators

/- Helper lemmas -/

lemma symm_pow_transpose {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (hs : M.transpose = M) (k : ℕ) :
    (M ^ k).transpose = M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (M ^ (k + 1)).transpose = (M ^ k * M).transpose := by rw [pow_succ]
      _ = M.transpose * (M ^ k).transpose := Matrix.transpose_mul _ _
      _ = M * M ^ k := by rw [hs, ih]
      _ = M ^ (k + 1) := (pow_succ' M k).symm

lemma poly_finset_sum_coeff {ι R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff R m) f s

/- Part 1: Rank-1 determinant, power-series walk-count equality, and rational orthogonal Q -/

lemma det_one_add_vecMulVec {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R) :
    (1 + Matrix.vecMulVec u v).det = 1 + dotProduct v u := by
  let U : Matrix (Fin n) Unit R := Matrix.of (fun i _ => u i)
  let V : Matrix Unit (Fin n) R := Matrix.of (fun _ j => -v j)
  let B : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) U V (1 : Matrix Unit Unit R)
  let _ : Invertible (1 : Matrix (Fin n) (Fin n) R) := invertibleOne
  let _ : Invertible (1 : Matrix Unit Unit R) := invertibleOne
  have h1 : B.det = ((1 : Matrix Unit Unit R) - V * (1 : Matrix (Fin n) (Fin n) R) * U).det := by
    have := Matrix.det_fromBlocks₁₁ (1 : Matrix (Fin n) (Fin n) R) U V (1 : Matrix Unit Unit R)
    simpa [B] using this
  have h2 : B.det = ((1 : Matrix (Fin n) (Fin n) R) - U * (1 : Matrix Unit Unit R) * V).det := by
    simp [B, Matrix.det_fromBlocks₂₂]
  have hLHS : (1 : Matrix (Fin n) (Fin n) R) - U * (1 : Matrix Unit Unit R) * V =
      1 + Matrix.vecMulVec u v := by
    ext i j
    simp [U, V, Matrix.mul_apply, Matrix.vecMulVec_apply, sub_neg_eq_add]
  have hRHS : ((1 : Matrix Unit Unit R) - V * (1 : Matrix (Fin n) (Fin n) R) * U).det =
      1 + dotProduct v u := by
    rw [Matrix.det_unique]
    simp [U, V, Matrix.mul_apply, dotProduct, sub_neg_eq_add, mul_comm]
  rw [← hLHS, ← h2, h1, hRHS]

lemma compl_adjMatrix_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    Gᶜ.adjMatrix ℤ = Matrix.of (fun _ _ => (1 : ℤ)) - 1 - G.adjMatrix ℤ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
  · by_cases hadj : G.Adj i j
    · simp [SimpleGraph.adjMatrix_apply, hij, hadj, SimpleGraph.compl_adj]
    · simp [SimpleGraph.adjMatrix_apply, hij, hadj, SimpleGraph.compl_adj]

lemma eval_det_one_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) (ht : t ≠ 0) :
    Polynomial.eval t ((1 - ((Polynomial.X : Polynomial ℚ) • A.map Polynomial.C)).det) =
      t ^ n * Polynomial.eval t⁻¹ A.charpoly := by
  have h1 : Polynomial.eval t ((1 - ((Polynomial.X : Polynomial ℚ) • A.map Polynomial.C)).det) =
      (1 - t • A).det := by
    have hmap := RingHom.map_det (Polynomial.evalRingHom t)
      (1 - ((Polynomial.X : Polynomial ℚ) • A.map Polynomial.C))
    rw [Polynomial.coe_evalRingHom] at hmap
    rw [hmap]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  have h2 : Polynomial.eval t⁻¹ A.charpoly = (t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℚ) - A).det := by
    rw [Matrix.charpoly]
    have hmap := RingHom.map_det (Polynomial.evalRingHom t⁻¹) (Matrix.charmatrix A)
    rw [Polynomial.coe_evalRingHom] at hmap
    rw [hmap]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [h1, h2]
  have hmat : (1 : Matrix (Fin n) (Fin n) ℚ) - t • A =
      t • (t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℚ) - A) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_sub, mul_inv_cancel₀ ht]
    · simp [hij]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

lemma eval_det_one_sub_smul_add_J {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (t : ℚ) (ht : t ≠ 0) :
    Polynomial.eval t
      ((1 - (Polynomial.X : Polynomial ℚ) • (G.adjMatrix ℚ).map Polynomial.C +
        (Polynomial.X : Polynomial ℚ) • (Matrix.of (fun _ _ : Fin n => (1 : ℚ))).map Polynomial.C).det) =
      (-t) ^ n * Polynomial.eval (-t⁻¹ - 1) (Gᶜ.adjMatrix ℚ).charpoly := by
  let J : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun _ _ => (1 : ℚ))
  have hcomp : Gᶜ.adjMatrix ℚ = J - 1 - G.adjMatrix ℚ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [J, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
    · by_cases ha : G.Adj i j <;> simp [J, SimpleGraph.adjMatrix_apply, h, ha, SimpleGraph.compl_adj]
  have h1 : Polynomial.eval t
      ((1 - (Polynomial.X : Polynomial ℚ) • (G.adjMatrix ℚ).map Polynomial.C +
        (Polynomial.X : Polynomial ℚ) • J.map Polynomial.C).det) =
      (1 - t • G.adjMatrix ℚ + t • J).det := by
    have hmap := RingHom.map_det (Polynomial.evalRingHom t)
      (1 - (Polynomial.X : Polynomial ℚ) • (G.adjMatrix ℚ).map Polynomial.C +
        (Polynomial.X : Polynomial ℚ) • J.map Polynomial.C)
    rw [Polynomial.coe_evalRingHom] at hmap
    rw [hmap]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [J, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
    · by_cases ha : G.Adj i j <;> simp [hij, J, SimpleGraph.adjMatrix_apply, ha]
  have h2 : Polynomial.eval (-t⁻¹ - 1) (Gᶜ.adjMatrix ℚ).charpoly =
      ((-t⁻¹ - 1) • (1 : Matrix (Fin n) (Fin n) ℚ) - Gᶜ.adjMatrix ℚ).det := by
    rw [Matrix.charpoly]
    have hmap := RingHom.map_det (Polynomial.evalRingHom (-t⁻¹ - 1))
      (Matrix.charmatrix (Gᶜ.adjMatrix ℚ))
    rw [Polynomial.coe_evalRingHom] at hmap
    rw [hmap]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix, Matrix.scalar_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
    · by_cases ha : G.Adj i j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, ha]
  rw [h1, h2, hcomp]
  have hmat : (1 : Matrix (Fin n) (Fin n) ℚ) - t • G.adjMatrix ℚ + t • J =
      (-t) • ((-t⁻¹ - 1) • (1 : Matrix (Fin n) (Fin n) ℚ) - (J - 1 - G.adjMatrix ℚ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, J, Matrix.of_apply]
      field_simp [ht]
      ring
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_eq_mul, J, Matrix.of_apply]
      ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

lemma charpoly_int_cast_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).charpoly = M.charpoly.map (Int.castRingHom ℚ) := by
  have h := Matrix.charpoly_map M (Int.castRingHom ℚ)
  simpa using h

lemma adjMatrix_int_map_rat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).map (Int.cast : ℤ → ℚ) = G.adjMatrix ℚ := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

lemma walk_counts_eq_of_genCospectral {n : ℕ}
    (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel Gᶜ.Adj] [DecidableRel Hᶜ.Adj]
    (hcos : isGenCospectral G H) :
    ∀ k : ℕ,
      dotProduct (fun _ => (1 : ℚ)) (((G.adjMatrix ℚ) ^ k).mulVec (fun _ => 1)) =
      dotProduct (fun _ => (1 : ℚ)) (((H.adjMatrix ℚ) ^ k).mulVec (fun _ => 1)) := by
  have hcpA : (G.adjMatrix ℚ).charpoly = (H.adjMatrix ℚ).charpoly := by
    rw [← adjMatrix_int_map_rat G, ← adjMatrix_int_map_rat H,
      charpoly_int_cast_rat, charpoly_int_cast_rat, hcos.1]
  have hcpC : (Gᶜ.adjMatrix ℚ).charpoly = (Hᶜ.adjMatrix ℚ).charpoly := by
    rw [← adjMatrix_int_map_rat Gᶜ, ← adjMatrix_int_map_rat Hᶜ,
      charpoly_int_cast_rat, charpoly_int_cast_rat, hcos.2]
  let J : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun _ _ => (1 : ℚ))
  have hpoly1 :
      (1 - (Polynomial.X : Polynomial ℚ) • (G.adjMatrix ℚ).map Polynomial.C).det =
      (1 - (Polynomial.X : Polynomial ℚ) • (H.adjMatrix ℚ).map Polynomial.C).det := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : ({t : ℚ | t ≠ 0}).Infinite :=
      Set.infinite_of_finite_compl (by simp [Set.compl_def])
    refine hinf.mono ?_
    intro t ht
    change Polynomial.eval t _ = Polynomial.eval t _
    rw [eval_det_one_sub_smul _ t ht, eval_det_one_sub_smul _ t ht, hcpA]
  have hpoly2 :
      (1 - (Polynomial.X : Polynomial ℚ) • (G.adjMatrix ℚ).map Polynomial.C +
        (Polynomial.X : Polynomial ℚ) • J.map Polynomial.C).det =
      (1 - (Polynomial.X : Polynomial ℚ) • (H.adjMatrix ℚ).map Polynomial.C +
        (Polynomial.X : Polynomial ℚ) • J.map Polynomial.C).det := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : ({t : ℚ | t ≠ 0}).Infinite :=
      Set.infinite_of_finite_compl (by simp [Set.compl_def])
    refine hinf.mono ?_
    intro t ht
    change Polynomial.eval t _ = Polynomial.eval t _
    rw [eval_det_one_sub_smul_add_J G t ht, eval_det_one_sub_smul_add_J H t ht, hcpC]
  let toPS : Polynomial ℚ →+* PowerSeries ℚ :=
    (Polynomial.aeval (PowerSeries.X : PowerSeries ℚ)).toRingHom
  have htoPS_C : ∀ c : ℚ, toPS (Polynomial.C c) = PowerSeries.C c := fun c => by
    simp [toPS]
  have htoPS_X : toPS Polynomial.X = PowerSeries.X := by
    simp [toPS]
  let Xp : PowerSeries ℚ := PowerSeries.X
  let MG : Matrix (Fin n) (Fin n) (PowerSeries ℚ) :=
    1 - Xp • (G.adjMatrix ℚ).map PowerSeries.C
  let MH : Matrix (Fin n) (Fin n) (PowerSeries ℚ) :=
    1 - Xp • (H.adjMatrix ℚ).map PowerSeries.C
  let JP : Matrix (Fin n) (Fin n) (PowerSeries ℚ) := J.map PowerSeries.C
  have hps1 : MG.det = MH.det := by
    have h := congrArg toPS hpoly1
    rw [RingHom.map_det, RingHom.map_det] at h
    convert h using 2 <;> (ext i j; by_cases hij : i = j <;>
      simp only [MG, MH, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, ↓reduceIte,
        map_sub, map_mul, map_one, map_zero, htoPS_C, htoPS_X, Xp])
  have hps2 : (MG + Xp • JP).det = (MH + Xp • JP).det := by
    have h := congrArg toPS hpoly2
    rw [RingHom.map_det, RingHom.map_det] at h
    convert h using 2 <;> (ext i j; by_cases hij : i = j <;>
      simp only [MG, MH, JP, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, ↓reduceIte,
        map_sub, map_add, map_mul, map_one, map_zero, htoPS_C, htoPS_X, Xp])
  have hSeries : ∀ A : Matrix (Fin n) (Fin n) ℚ,
      let S : Matrix (Fin n) (Fin n) (PowerSeries ℚ) :=
        fun i j => PowerSeries.mk (fun k => (A ^ k) i j)
      (1 - Xp • A.map PowerSeries.C) * S = 1 := by
    intro A S
    ext i j m
    rw [Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    rw [map_sum]
    have hsum :
        (∑ r : Fin n,
          (PowerSeries.coeff m)
            (((1 : Matrix (Fin n) (Fin n) (PowerSeries ℚ)) i r -
              Xp * PowerSeries.C (A i r)) * S r j)) =
        (PowerSeries.coeff m) (S i j) -
          ∑ r : Fin n, (PowerSeries.coeff m) (Xp * PowerSeries.C (A i r) * S r j) := by
      simp_rw [sub_mul, map_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Matrix.one_apply_ne (Ne.symm hri)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    cases m with
    | zero =>
      have h0 : ∀ r : Fin n,
          (PowerSeries.coeff 0) (Xp * PowerSeries.C (A i r) * S r j) = 0 := by
        intro r
        rw [mul_assoc, PowerSeries.coeff_zero_X_mul]
      simp_rw [h0, Finset.sum_const_zero, sub_zero]
      by_cases hij : i = j
      · subst hij; simp [S, PowerSeries.coeff_mk, pow_zero, PowerSeries.coeff_one]
      · simp [S, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply_ne hij]
    | succ m =>
      have hsucc : ∀ r : Fin n,
          (PowerSeries.coeff (m + 1)) (Xp * PowerSeries.C (A i r) * S r j) =
            A i r * (A ^ m) r j := by
        intro r
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      simp_rw [hsucc]
      simp only [S, PowerSeries.coeff_mk, pow_succ', Matrix.mul_apply, sub_self]
      by_cases hij : i = j
      · subst hij; simp [PowerSeries.coeff_one]
      · simp [Matrix.one_apply_ne hij]
  have hDetFormula : ∀ A : Matrix (Fin n) (Fin n) ℚ,
      let S : Matrix (Fin n) (Fin n) (PowerSeries ℚ) :=
        fun i j => PowerSeries.mk (fun k => (A ^ k) i j)
      ((1 - Xp • A.map PowerSeries.C) + Xp • JP).det =
        (1 - Xp • A.map PowerSeries.C).det *
          (1 + Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (S.mulVec (fun _ => 1))) := by
    intro A S
    have hinv := hSeries A
    have hfac : (1 - Xp • A.map PowerSeries.C) + Xp • JP =
        (1 - Xp • A.map PowerSeries.C) *
          (1 + Matrix.vecMulVec (Xp • S.mulVec (fun _ => 1)) (fun _ => 1)) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      congr 1
      have hvec : Matrix.vecMulVec (Xp • S.mulVec (fun _ => 1)) (fun _ => 1) =
          S * (Xp • JP) := by
        refine Matrix.ext (fun i j => ?_)
        simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          mul_one, Matrix.mul_apply, Matrix.smul_apply, JP, Matrix.map_apply, J, Matrix.of_apply,
          map_one, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      rw [hvec, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [hfac, Matrix.det_mul, det_one_add_vecMulVec]
    congr 2
    simp [dotProduct, Finset.mul_sum]
  let SG : Matrix (Fin n) (Fin n) (PowerSeries ℚ) :=
    fun i j => PowerSeries.mk (fun k => ((G.adjMatrix ℚ) ^ k) i j)
  let SH : Matrix (Fin n) (Fin n) (PowerSeries ℚ) :=
    fun i j => PowerSeries.mk (fun k => ((H.adjMatrix ℚ) ^ k) i j)
  have hdetEq :
      MG.det * (1 + Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (SG.mulVec (fun _ => 1))) =
      MG.det * (1 + Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (SH.mulVec (fun _ => 1))) := by
    calc
      MG.det * (1 + Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (SG.mulVec (fun _ => 1)))
        = (MG + Xp • JP).det := (hDetFormula (G.adjMatrix ℚ)).symm
      _ = (MH + Xp • JP).det := hps2
      _ = MH.det * (1 + Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (SH.mulVec (fun _ => 1))) :=
          hDetFormula (H.adjMatrix ℚ)
      _ = MG.det * (1 + Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (SH.mulVec (fun _ => 1))) := by
          rw [hps1]
  have hUnit : IsUnit MG.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have hconst : (PowerSeries.constantCoeff.mapMatrix MG) = 1 := by
      ext i j
      by_cases hij : i = j <;>
        simp only [MG, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, ↓reduceIte,
          map_sub, map_mul, map_one, Xp, PowerSeries.constantCoeff_X,
          zero_mul, sub_zero]
    rw [hconst, Matrix.det_one]
    exact isUnit_one
  have hSumEq :
      Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (SG.mulVec (fun _ => 1)) =
      Xp * dotProduct (fun _ => (1 : PowerSeries ℚ)) (SH.mulVec (fun _ => 1)) := by
    have h1 := hUnit.mul_left_cancel hdetEq
    exact add_left_cancel h1
  intro k
  have hk := congrArg (PowerSeries.coeff (k + 1)) hSumEq
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hk
  simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, map_sum, SG, SH, PowerSeries.coeff_mk] at hk
  simpa [dotProduct, Matrix.mulVec] using hk

lemma walkMatrix_mul_transpose_entry {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) :
    ((walkMatrix G).transpose * walkMatrix G) i j =
      dotProduct (fun _ => (1 : ℤ)) (((G.adjMatrix ℤ) ^ (i.val + j.val)).mulVec (fun _ => 1)) := by
  have hpowSym : ∀ k : ℕ, ((G.adjMatrix ℤ) ^ k).transpose = (G.adjMatrix ℤ) ^ k :=
    symm_pow_transpose (G.adjMatrix ℤ) G.isSymm_adjMatrix
  rw [Matrix.mul_apply]
  have h1 : ∑ r : Fin n, (walkMatrix G).transpose i r * walkMatrix G r j =
      dotProduct (((G.adjMatrix ℤ) ^ i.val).mulVec (fun _ => 1))
        (((G.adjMatrix ℤ) ^ j.val).mulVec (fun _ => 1)) := rfl
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hpowSym,
    Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm j.val i.val]
  simp [dotProduct, Matrix.mulVec]

lemma exists_rational_orthogonal_Q {n : ℕ} (hn : 1 ≤ n)
    (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel Gᶜ.Adj] [DecidableRel Hᶜ.Adj]
    (hctrl : isControllableGraph G)
    (hcos : isGenCospectral G H) :
    ∃ Q : Matrix (Fin n) (Fin n) ℚ,
      Q * Q.transpose = 1 ∧
      Q.transpose * Q = 1 ∧
      Q.mulVec (fun _ => 1) = (fun _ => 1) ∧
      Q.transpose * G.adjMatrix ℚ * Q = H.adjMatrix ℚ ∧
      ((walkMatrix G).map (Int.cast : ℤ → ℚ)).transpose * Q =
        ((walkMatrix H).map (Int.cast : ℤ → ℚ)).transpose := by
  let WG : Matrix (Fin n) (Fin n) ℚ := (walkMatrix G).map (Int.cast : ℤ → ℚ)
  let WH : Matrix (Fin n) (Fin n) ℚ := (walkMatrix H).map (Int.cast : ℤ → ℚ)
  have hGram : WG.transpose * WG = WH.transpose * WH := by
    ext i j
    have hG := walkMatrix_mul_transpose_entry G i j
    have hH := walkMatrix_mul_transpose_entry H i j
    have hGm : (WG.transpose * WG) i j =
        (((walkMatrix G).transpose * walkMatrix G) i j : ℚ) := by
      simp [WG, Matrix.mul_apply]
    have hHm : (WH.transpose * WH) i j =
        (((walkMatrix H).transpose * walkMatrix H) i j : ℚ) := by
      simp [WH, Matrix.mul_apply]
    rw [hGm, hHm, hG, hH]
    have hcast : ∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (k : ℕ),
        ((dotProduct (fun _ => (1 : ℤ)) (((K.adjMatrix ℤ) ^ k).mulVec (fun _ => 1)) : ℤ) : ℚ) =
        dotProduct (fun _ => (1 : ℚ)) (((K.adjMatrix ℚ) ^ k).mulVec (fun _ => 1)) := by
      intro K _ k
      have hpow : ((K.adjMatrix ℤ) ^ k).map (Int.castRingHom ℚ) = (K.adjMatrix ℚ) ^ k := by
        rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
        congr 1
        exact adjMatrix_int_map_rat K
      simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, Int.cast_sum]
      congr 1; ext r; congr 1; ext s
      have := congrFun (congrFun hpow r) s
      simpa using this
    rw [hcast G, hcast H]
    exact walk_counts_eq_of_genCospectral G H hcos (i.val + j.val)
  have hdetG : WG.det ≠ 0 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) (walkMatrix G)
    change ((walkMatrix G).det : ℚ) = WG.det at h
    rw [← h]
    exact_mod_cast hctrl
  have hdetH : WH.det ≠ 0 := by
    intro h0
    have hsq := congrArg Matrix.det hGram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, h0, mul_zero] at hsq
    exact hdetG (mul_self_eq_zero.mp hsq)
  have hWH_unit : IsUnit WH.det := isUnit_iff_ne_zero.mpr hdetH
  let Q : Matrix (Fin n) (Fin n) ℚ := WG * WH⁻¹
  have hQWH : Q * WH = WG := by
    dsimp [Q]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul WH hWH_unit, Matrix.mul_one]
  have hQTQ : Q.transpose * Q = 1 := by
    calc
      Q.transpose * Q = (WH⁻¹).transpose * (WG.transpose * WG) * WH⁻¹ := by
        simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (WH⁻¹).transpose * (WH.transpose * WH) * WH⁻¹ := by rw [hGram]
      _ = ((WH⁻¹).transpose * WH.transpose) * (WH * WH⁻¹) := by simp [Matrix.mul_assoc]
      _ = (WH * WH⁻¹).transpose * (WH * WH⁻¹) := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.mul_nonsing_inv WH hWH_unit, Matrix.transpose_one, Matrix.one_mul]
  have hQdet : Q.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hQTQ
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h
    exact zero_ne_one h
  have hQQT : Q * Q.transpose = 1 := by
    have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
    have hQT_eq : Q.transpose = Q⁻¹ := by
      calc
        Q.transpose = Q.transpose * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQu, Matrix.mul_one]
        _ = (Q.transpose * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = Q⁻¹ := by rw [hQTQ, Matrix.one_mul]
    rw [hQT_eq, Matrix.mul_nonsing_inv Q hQu]
  have hWcol : ∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (j : Fin n),
      (fun i => ((walkMatrix K).map (Int.cast : ℤ → ℚ)) i j) =
        ((K.adjMatrix ℚ) ^ j.val).mulVec (fun _ => 1) := by
    intro K _ j
    have hpow : ((K.adjMatrix ℤ) ^ j.val).map (Int.castRingHom ℚ) = (K.adjMatrix ℚ) ^ j.val := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
      congr 1; exact adjMatrix_int_map_rat K
    ext i
    simp only [Matrix.map_apply, walkMatrix, Matrix.mulVec, dotProduct, mul_one, Int.cast_sum]
    congr 1; ext r
    have := congrFun (congrFun hpow i) r
    simpa using this
  have hQpow : ∀ j : Fin n,
      Q.mulVec (((H.adjMatrix ℚ) ^ j.val).mulVec (fun _ => 1)) =
        ((G.adjMatrix ℚ) ^ j.val).mulVec (fun _ => 1) := by
    intro j
    rw [← hWcol H j, ← hWcol G j]
    ext i
    have hij := congrFun (congrFun hQWH i) j
    simpa [WG, WH, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij
  have hQone : Q.mulVec (fun _ => 1) = (fun _ => 1) := by
    have h0 := hQpow ⟨0, hn⟩
    simpa [pow_zero] using h0
  have hQpow_n :
      Q.mulVec (((H.adjMatrix ℚ) ^ n).mulVec (fun _ => 1)) =
        ((G.adjMatrix ℚ) ^ n).mulVec (fun _ => 1) := by
    have hcp : (G.adjMatrix ℚ).charpoly = (H.adjMatrix ℚ).charpoly := by
      rw [← adjMatrix_int_map_rat G, ← adjMatrix_int_map_rat H,
        charpoly_int_cast_rat, charpoly_int_cast_rat, hcos.1]
    have hmon : (G.adjMatrix ℚ).charpoly.Monic := Matrix.charpoly_monic _
    have hdeg : (G.adjMatrix ℚ).charpoly.natDegree = n := by
      simp [Fintype.card_fin]
    have haeval : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (p : Polynomial ℚ),
        p.Monic → p.natDegree = n → Polynomial.aeval M p = 0 →
        M ^ n = - ∑ k : Fin n, p.coeff k.val • M ^ k.val := by
      intro M p hp hd h0
      have hdecomp : p = Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (p.coeff k.val) * Polynomial.X ^ k.val := by
        ext m
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, poly_finset_sum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hm : m < n
        · have hne : m ≠ n := ne_of_lt hm
          simp only [hne, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro k _ hk
            have hkne : m ≠ k.val := fun heq => hk (Fin.ext heq.symm)
            simp [hkne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hsum0 : ∑ k : Fin n, p.coeff k.val * (if m = k.val then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            have hne : m ≠ k.val := by omega
            simp [hne]
          rw [hsum0, add_zero]
          by_cases hmeq : m = n
          · subst hmeq
            simp only [↓reduceIte, ← hd]
            exact hp.leadingCoeff
          · simp only [hmeq, ↓reduceIte]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := congrArg (Polynomial.aeval M) hdecomp
      rw [h0, map_add, map_pow, Polynomial.aeval_X, map_sum] at h1
      simp_rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    have hGn := haeval (G.adjMatrix ℚ) (G.adjMatrix ℚ).charpoly hmon hdeg (Matrix.aeval_self_charpoly _)
    have hHn := haeval (H.adjMatrix ℚ) (G.adjMatrix ℚ).charpoly hmon hdeg (by rw [hcp]; exact Matrix.aeval_self_charpoly _)
    rw [hGn, hHn]
    simp only [Matrix.neg_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_sum, Matrix.mulVec_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hQpow k]
  have hQAH : Q * H.adjMatrix ℚ = G.adjMatrix ℚ * Q := by
    have hmul : (Q * H.adjMatrix ℚ) * WH = (G.adjMatrix ℚ * Q) * WH := by
      ext i j
      have hL : ((Q * H.adjMatrix ℚ) * WH) i j =
          (Q.mulVec (((H.adjMatrix ℚ) ^ (j.val + 1)).mulVec (fun _ => 1))) i := by
        rw [Matrix.mul_assoc]
        have hcol : (fun r => (H.adjMatrix ℚ * WH) r j) =
            ((H.adjMatrix ℚ) ^ (j.val + 1)).mulVec (fun _ => 1) := by
          ext r
          rw [pow_succ', ← Matrix.mulVec_mulVec, ← hWcol H j]
          simp [WH, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have : ((Q * (H.adjMatrix ℚ * WH)) i j) =
            (Q.mulVec (fun r => (H.adjMatrix ℚ * WH) r j)) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [this, hcol]
      have hR : ((G.adjMatrix ℚ * Q) * WH) i j =
          (((G.adjMatrix ℚ) ^ (j.val + 1)).mulVec (fun _ => 1)) i := by
        rw [Matrix.mul_assoc, hQWH]
        have hcol : (fun r => (G.adjMatrix ℚ * WG) r j) =
            ((G.adjMatrix ℚ) ^ (j.val + 1)).mulVec (fun _ => 1) := by
          ext r
          rw [pow_succ', ← Matrix.mulVec_mulVec, ← hWcol G j]
          simp [WG, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        exact congrFun hcol i
      rw [hL, hR]
      by_cases hlt : j.val + 1 < n
      · exact congrFun (hQpow ⟨j.val + 1, hlt⟩) i
      · have heq : j.val + 1 = n := by omega
        rw [heq]
        exact congrFun hQpow_n i
    calc
      Q * H.adjMatrix ℚ = (Q * H.adjMatrix ℚ) * (WH * WH⁻¹) := by
        rw [Matrix.mul_nonsing_inv WH hWH_unit, Matrix.mul_one]
      _ = ((Q * H.adjMatrix ℚ) * WH) * WH⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = ((G.adjMatrix ℚ * Q) * WH) * WH⁻¹ := by rw [hmul]
      _ = (G.adjMatrix ℚ * Q) * (WH * WH⁻¹) := Matrix.mul_assoc _ _ _
      _ = G.adjMatrix ℚ * Q := by rw [Matrix.mul_nonsing_inv WH hWH_unit, Matrix.mul_one]
  have hconj : Q.transpose * G.adjMatrix ℚ * Q = H.adjMatrix ℚ := by
    rw [Matrix.mul_assoc, ← hQAH, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  have hWTQ : WG.transpose * Q = WH.transpose := by
    dsimp [Q]
    rw [← Matrix.mul_assoc, hGram, Matrix.mul_assoc, Matrix.mul_nonsing_inv WH hWH_unit,
      Matrix.mul_one]
  exact ⟨Q, hQQT, hQTQ, hQone, hconj, hWTQ⟩

/- Part 2: Level l divides det(walkMatrix G), and l = 1 yields graph isomorphism -/

lemma exists_level_dvd_det {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hctrl : isControllableGraph G)
    (Q : Matrix (Fin n) (Fin n) ℚ)
    (hWTQ : ((walkMatrix G).map (Int.cast : ℤ → ℚ)).transpose * Q =
      ((walkMatrix H).map (Int.cast : ℤ → ℚ)).transpose) :
    ∃ l : ℕ, hasLevel Q l ∧ (l : ℤ) ∣ (walkMatrix G).det := by
  let D : ℕ := (walkMatrix G).det.natAbs
  have hDpos : 1 ≤ D := by
    have : 0 < D := Int.natAbs_pos.mpr hctrl
    omega
  have hDint : ∀ i j : Fin n, ∃ z : ℤ, (D : ℚ) * Q i j = (z : ℚ) := by
    let Z : Matrix (Fin n) (Fin n) ℤ := (walkMatrix G).transpose.adjugate * (walkMatrix H).transpose
    have hmul : (walkMatrix G).det • Q = Z.map (Int.cast : ℤ → ℚ) := by
      have hadj : ((walkMatrix G).transpose.adjugate.map (Int.cast : ℤ → ℚ)) *
          ((walkMatrix G).map (Int.cast : ℤ → ℚ)).transpose =
          ((walkMatrix G).det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
        ext i j
        have hZ := congrFun (congrFun (Matrix.adjugate_mul (walkMatrix G).transpose) i) j
        rw [Matrix.det_transpose] at hZ
        have hZq := congrArg (Int.cast : ℤ → ℚ) hZ
        by_cases h : i = j
        · subst h; simpa [Matrix.mul_apply] using hZq
        · simpa [Matrix.mul_apply, h] using hZq
      calc
        (walkMatrix G).det • Q
          = (((walkMatrix G).det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) * Q := by
            rw [Matrix.smul_mul, Matrix.one_mul]; ext i j; simp [zsmul_eq_mul]
        _ = ((walkMatrix G).transpose.adjugate.map (Int.cast : ℤ → ℚ)) *
              (((walkMatrix G).map (Int.cast : ℤ → ℚ)).transpose * Q) := by
            rw [← hadj, Matrix.mul_assoc]
        _ = ((walkMatrix G).transpose.adjugate.map (Int.cast : ℤ → ℚ)) *
              ((walkMatrix H).map (Int.cast : ℤ → ℚ)).transpose := by rw [hWTQ]
        _ = Z.map (Int.cast : ℤ → ℚ) := by
            ext i j; simp [Z, Matrix.mul_apply]
    intro i j
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, zsmul_eq_mul] at hij
    rcases Int.natAbs_eq (walkMatrix G).det with hpos | hneg
    · refine ⟨Z i j, ?_⟩
      have hcastZ : (D : ℤ) = (walkMatrix G).det := hpos.symm
      have hcast : (D : ℚ) = ((walkMatrix G).det : ℚ) := by exact_mod_cast hcastZ
      rw [hcast, hij]
    · refine ⟨-Z i j, ?_⟩
      have hcastZ : (walkMatrix G).det = -(D : ℤ) := hneg
      have hcast : (D : ℚ) = -((walkMatrix G).det : ℚ) := by
        have : ((walkMatrix G).det : ℚ) = -(D : ℚ) := by exact_mod_cast hcastZ
        linarith
      rw [hcast, neg_mul, hij, Int.cast_neg]
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ ∀ i j : Fin n, ∃ z : ℤ, (m : ℚ) * Q i j = (z : ℚ)}
  have hne : S.Nonempty := ⟨D, hDpos, hDint⟩
  classical
  let l := Nat.find hne
  have hl_mem : l ∈ S := Nat.find_spec hne
  have hl_least : hasLevel Q l := by
    refine ⟨hl_mem, ?_⟩
    intro m hm
    exact Nat.find_min' hne hm
  have hl_dvd_D : l ∣ D := by
    by_contra hndvd
    let r := D % l
    have hr_pos : 1 ≤ r := by
      have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hr_lt : r < l := Nat.mod_lt D (by have := hl_mem.1; omega)
    have hr_int : ∀ i j : Fin n, ∃ z : ℤ, (r : ℚ) * Q i j = (z : ℚ) := by
      intro i j
      obtain ⟨zD, hzD⟩ := hDint i j
      obtain ⟨zl, hzl⟩ := hl_mem.2 i j
      let q := D / l
      refine ⟨zD - (q : ℤ) * zl, ?_⟩
      have hdiv : (D : ℚ) = (l : ℚ) * (q : ℚ) + (r : ℚ) := by
        have hnat : l * q + r = D := Nat.div_add_mod D l
        exact_mod_cast hnat.symm
      have hrQ : (r : ℚ) = (D : ℚ) - (q : ℚ) * (l : ℚ) := by linarith
      rw [hrQ, sub_mul, mul_assoc, hzD, hzl]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    exact absurd (Nat.find_min' hne ⟨hr_pos, hr_int⟩) (not_le_of_gt hr_lt)
  have hl_dvd_det : (l : ℤ) ∣ (walkMatrix G).det := by
    have h1 : (l : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr hl_dvd_D
    exact Int.dvd_natAbs.mp h1
  exact ⟨l, hl_least, hl_dvd_det⟩

lemma iso_of_level_one {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (Q : Matrix (Fin n) (Fin n) ℚ)
    (hQQT : Q * Q.transpose = 1)
    (hQTQ : Q.transpose * Q = 1)
    (hQone : Q.mulVec (fun _ => 1) = (fun _ => 1))
    (hconj : Q.transpose * G.adjMatrix ℚ * Q = H.adjMatrix ℚ)
    (hl1 : hasLevel Q 1) :
    Nonempty (G ≃g H) := by
  have hint : ∀ i j : Fin n, ∃ z : ℤ, Q i j = (z : ℚ) := by
    intro i j
    obtain ⟨z, hz⟩ := hl1.1.2 i j
    rw [Nat.cast_one, one_mul] at hz
    exact ⟨z, hz⟩
  classical
  let Z : Matrix (Fin n) (Fin n) ℤ := fun i j => Classical.choose (hint i j)
  have hZQ : ∀ i j : Fin n, Q i j = (Z i j : ℚ) :=
    fun i j => Classical.choose_spec (hint i j)
  have hrowSq : ∀ i : Fin n, ∑ j : Fin n, Z i j ^ 2 = 1 := by
    intro i
    have h := congrFun (congrFun hQQT i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have hQ : (∑ j : Fin n, (Z i j : ℚ) ^ 2) = 1 := by
      simpa [sq, hZQ] using h
    exact_mod_cast hQ
  have hrowSum : ∀ i : Fin n, ∑ j : Fin n, Z i j = 1 := by
    intro i
    have h := congrFun hQone i
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    have hQ : (∑ j : Fin n, (Z i j : ℚ)) = 1 := by
      simpa [hZQ] using h
    exact_mod_cast hQ
  have hcolSq : ∀ j : Fin n, ∑ i : Fin n, Z i j ^ 2 = 1 := by
    intro j
    have h := congrFun (congrFun hQTQ j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have hQ : (∑ i : Fin n, (Z i j : ℚ) ^ 2) = 1 := by
      simpa [sq, hZQ] using h
    exact_mod_cast hQ
  have hZ_unique_row : ∀ i : Fin n, ∃ j : Fin n, Z i j = 1 ∧ ∀ k : Fin n, k ≠ j → Z i k = 0 := by
    intro i
    have hex : ∃ j : Fin n, Z i j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin n, Z i j ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp [hall j]
      linarith [hrowSq i]
    obtain ⟨j, hj⟩ := hex
    have hsq_ge : 1 ≤ Z i j ^ 2 := by
      have : Z i j * Z i j ≥ 1 := by
        rcases lt_or_gt_of_ne hj with hlt | hgt <;> nlinarith
      nlinarith
    have hrest : ∀ k : Fin n, k ≠ j → Z i k = 0 := by
      intro k hkj
      have hle : Z i j ^ 2 + Z i k ^ 2 ≤ ∑ r : Fin n, Z i r ^ 2 := by
        have hsub : ({j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sq_nonneg (Z i r))
        rwa [Finset.sum_pair hkj.symm] at this
      have hk0 : Z i k ^ 2 ≤ 0 := by linarith [hrowSq i]
      exact sq_eq_zero_iff.mp (le_antisymm hk0 (sq_nonneg _))
    have hsum1 : Z i j = 1 := by
      have hs := hrowSum i
      rw [Finset.sum_eq_single j] at hs
      · exact hs
      · intro k _ hkj; exact hrest k hkj
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    exact ⟨j, hsum1, hrest⟩
  let f : Fin n → Fin n := fun i => Classical.choose (hZ_unique_row i)
  have hf_spec : ∀ i : Fin n, Z i (f i) = 1 ∧ ∀ k : Fin n, k ≠ f i → Z i k = 0 :=
    fun i => Classical.choose_spec (hZ_unique_row i)
  have hf_inj : Function.Injective f := by
    intro i1 i2 hEq
    by_contra hne
    have hle : Z i1 (f i1) ^ 2 + Z i2 (f i1) ^ 2 ≤ ∑ r : Fin n, Z r (f i1) ^ 2 := by
      have hsub : ({i1, i2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sq_nonneg (Z r (f i1)))
      rwa [Finset.sum_pair hne] at this
    have h1 := (hf_spec i1).1
    have h2 : Z i2 (f i1) = 1 := by rw [hEq]; exact (hf_spec i2).1
    rw [h1, h2] at hle
    linarith [hcolSq (f i1)]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hQ_perm : ∀ i j : Fin n, Q i j = if σ i = j then 1 else 0 := by
    intro i j
    rw [hZQ]
    by_cases h : σ i = j
    · rw [if_pos h, ← h]
      change (Z i (f i) : ℚ) = 1
      rw [(hf_spec i).1]; norm_num
    · have hne : j ≠ f i := Ne.symm h
      rw [if_neg h, (hf_spec i).2 j hne]; norm_num
  refine ⟨{
    toEquiv := σ
    map_rel_iff' := ?_
  }⟩
  intro i j
  have hEntry := congrFun (congrFun hconj (σ i)) (σ j)
  have hLHS : (Q.transpose * G.adjMatrix ℚ * Q) (σ i) (σ j) = G.adjMatrix ℚ i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hQ_perm]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        have hne : σ r ≠ σ i := fun h => hri (σ.injective h)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro s _ hsj
      have hne : σ s ≠ σ j := fun h => hsj (σ.injective h)
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hLHS] at hEntry
  by_cases hG : G.Adj i j <;> by_cases hH : H.Adj (σ i) (σ j)
  · simp [hG, hH]
  · simp [SimpleGraph.adjMatrix_apply, hG, hH] at hEntry
  · simp [SimpleGraph.adjMatrix_apply, hG, hH] at hEntry
  · simp [hG, hH]

/- Part 3: Kernel-rank divisibility over ZMod p and Krylov column independence -/

lemma prime_pow_dvd_det_of_finrank_ker {n : ℕ} (p : ℕ) [Fact p.Prime] :
    ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
      k ≤ Module.finrank (ZMod p) (LinearMap.ker (M.map (Int.castRingHom (ZMod p))).mulVecLin) →
      (p : ℤ) ^ k ∣ M.det := by
  intro k
  induction k with
  | zero => intro M _; simp
  | succ k ih =>
    intro M hk
    let Mp : Matrix (Fin n) (Fin n) (ZMod p) := M.map (Int.castRingHom (ZMod p))
    have hk' : k + 1 ≤ Module.finrank (ZMod p) (LinearMap.ker Mp.mulVecLin) := hk
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.ker Mp.mulVecLin) := by omega
    have hne_bot : LinearMap.ker Mp.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      omega
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hex_coord : ∃ i0 : Fin n, v0 i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0_ne (funext h)
    obtain ⟨i0, hi0⟩ := hex_coord
    let v : Fin n → ZMod p := (v0 i0)⁻¹ • v0
    have hv_ker : Mp.mulVec v = 0 := by
      have hv0_eq : Mp.mulVec v0 = 0 := hv0_mem
      simp [v, Matrix.mulVec_smul, hv0_eq]
    have hv_i0 : v i0 = 1 := by
      simp [v, inv_mul_cancel₀ hi0]
    let w : Fin n → ℤ := fun j => if j = i0 then 1 else (v j).val
    have hw_cast : ∀ j : Fin n, (w j : ZMod p) = v j := by
      intro j
      by_cases h : j = i0
      · subst h; simp [w, hv_i0]
      · simp [w, h]
    have hdvd_col : ∀ r : Fin n, (p : ℤ) ∣ (M.mulVec w) r := by
      intro r
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcast : ((M.mulVec w r : ℤ) : ZMod p) = (Mp.mulVec v) r := by
        simp only [Matrix.mulVec, dotProduct, Mp, Matrix.map_apply, Int.coe_castRingHom,
          Int.cast_sum, Int.cast_mul, hw_cast]
      rw [hcast, hv_ker]
      rfl
    let M' : Matrix (Fin n) (Fin n) ℤ :=
      fun r j => if j = i0 then (M.mulVec w) r / (p : ℤ) else M r j
    have hdet_eq : M.det = (p : ℤ) * M'.det := by
      have hupd1 : M.updateCol i0 (M.mulVec w) = M.updateCol i0 (fun r => ∑ j, w j • M r j) := by
        ext r j
        by_cases h : j = i0
        · subst h; simp [Matrix.updateCol_self, Matrix.mulVec, dotProduct, mul_comm]
        · simp [Matrix.updateCol_ne h]
      have h1 : (M.updateCol i0 (M.mulVec w)).det = M.det := by
        rw [hupd1, Matrix.det_updateCol_sum]
        simp [w]
      have hupd2 : M.updateCol i0 (M.mulVec w) =
          M'.updateCol i0 ((p : ℤ) • fun r => M' r i0) := by
        ext r j
        by_cases h : j = i0
        · subst h
          rw [Matrix.updateCol_self, Matrix.updateCol_self]
          simp only [Pi.smul_apply, smul_eq_mul, M', ↓reduceIte]
          exact (Int.mul_ediv_cancel' (hdvd_col r)).symm
        · rw [Matrix.updateCol_ne h, Matrix.updateCol_ne h]
          simp [M', h]
      have hM'_eq : M'.updateCol i0 (fun r => M' r i0) = M' := by
        ext r j
        by_cases h : j = i0
        · subst h; simp [Matrix.updateCol_self]
        · simp [Matrix.updateCol_ne h]
      rw [← h1, hupd2, Matrix.det_updateCol_smul, hM'_eq]
    let M'p : Matrix (Fin n) (Fin n) (ZMod p) := M'.map (Int.castRingHom (ZMod p))
    let eval_i0 : LinearMap.ker Mp.mulVecLin →ₗ[ZMod p] ZMod p :=
      { toFun := fun x => x.1 i0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker eval_i0
    have hrange_le : Module.finrank (ZMod p) (LinearMap.range eval_i0) ≤ 1 := by
      calc
        Module.finrank (ZMod p) (LinearMap.range eval_i0)
          ≤ Module.finrank (ZMod p) (ZMod p) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod p)
    have hker_le : k ≤ Module.finrank (ZMod p) (LinearMap.ker eval_i0) := by omega
    let K0 : Submodule (ZMod p) (Fin n → ZMod p) :=
      (LinearMap.ker eval_i0).map (LinearMap.ker Mp.mulVecLin).subtype
    have hK0_dim : Module.finrank (ZMod p) K0 = Module.finrank (ZMod p) (LinearMap.ker eval_i0) :=
      Submodule.finrank_map_subtype_eq _ _
    have hK0_sub : K0 ≤ LinearMap.ker M'p.mulVecLin := by
      intro x hx
      obtain ⟨⟨y, hy_ker⟩, hy_eval, rfl⟩ := hx
      change M'p.mulVec y = 0
      have hy0 : y i0 = 0 := hy_eval
      have hyMp : Mp.mulVec y = 0 := hy_ker
      ext r
      have hEq : (M'p.mulVec y) r = (Mp.mulVec y) r := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = i0
        · subst hj; simp [hy0]
        · congr 1
          rw [show M'p r j = (M' r j : ZMod p) from rfl, show Mp r j = (M r j : ZMod p) from rfl]
          simp only [M', hj, ↓reduceIte]
      rw [hEq, hyMp]
    have hk'' : k ≤ Module.finrank (ZMod p) (LinearMap.ker M'p.mulVecLin) := by
      calc
        k ≤ Module.finrank (ZMod p) (LinearMap.ker eval_i0) := hker_le
        _ = Module.finrank (ZMod p) K0 := hK0_dim.symm
        _ ≤ Module.finrank (ZMod p) (LinearMap.ker M'p.mulVecLin) := Submodule.finrank_mono hK0_sub
    have hih := ih M' hk''
    rw [hdet_eq, pow_succ']
    exact mul_dvd_mul_left (p : ℤ) hih

lemma krylov_cols_linearIndependent {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (e : Fin n → K) (r : ℕ) (_hr_le : r ≤ n)
    (hrank : r ≤ Module.finrank K
      (Submodule.span K (Set.range (fun j : Fin n => (A ^ j.val).mulVec e)))) :
    LinearIndependent K (fun j : Fin r => (A ^ j.val).mulVec e) := by
  by_contra hdep
  have hex : ∃ m : ℕ, m < r ∧
      (A ^ m).mulVec e ∈ Submodule.span K
        (Set.range (fun j : Fin m => (A ^ j.val).mulVec e)) := by
    by_contra hnone
    push Not at hnone
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hex_nz : ∃ j : Fin r, g j ≠ 0 := by
      by_contra h0; push Not at h0; exact hne h0
    classical
    let S : Finset (Fin r) := Finset.univ.filter (fun j => g j ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := hex_nz
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let jmax := S.max' hS
    have hjmax_mem : jmax ∈ S := Finset.max'_mem S hS
    have hjmax_ne : g jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
    have hgt_zero : ∀ j : Fin r, jmax < j → g j = 0 := by
      intro j hj
      by_contra hgnz
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgnz⟩
      exact not_le_of_gt hj (Finset.le_max' S j hmem)
    have hsum_split : g jmax • (A ^ jmax.val).mulVec e +
        ∑ j : Fin jmax.val, g ⟨j.val, lt_trans j.isLt jmax.isLt⟩ • (A ^ j.val).mulVec e = 0 := by
      rw [← hg]
      have hEq : ∑ j : Fin r, g j • (A ^ j.val).mulVec e =
          g jmax • (A ^ jmax.val).mulVec e +
            ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < jmax), g j • (A ^ j.val).mulVec e := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jmax)]
        congr 1
        symm
        apply Finset.sum_subset
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          exact Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ j⟩
        · intro j hj hnot
          have hne' := (Finset.mem_erase.mp hj).1
          have hnotlt : ¬ j < jmax := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          have hgt : jmax < j := lt_of_le_of_ne (not_lt.mp hnotlt) hne'.symm
          simp [hgt_zero j hgt]
      rw [hEq]
      congr 1
      apply Finset.sum_nbij (fun j : Fin jmax.val => (⟨j.val, lt_trans j.isLt jmax.isLt⟩ : Fin r))
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro j1 _ j2 _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
      · intro j hj
        have hlt : j.val < jmax.val := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    have hmem_span : (A ^ jmax.val).mulVec e ∈
        Submodule.span K (Set.range (fun j : Fin jmax.val => (A ^ j.val).mulVec e)) := by
      have h1 : (A ^ jmax.val).mulVec e =
          (-(g jmax)⁻¹) • ∑ j : Fin jmax.val,
            g ⟨j.val, lt_trans j.isLt jmax.isLt⟩ • (A ^ j.val).mulVec e := by
        have h2 := eq_neg_of_add_eq_zero_left hsum_split
        calc
          (A ^ jmax.val).mulVec e = (g jmax)⁻¹ • (g jmax • (A ^ jmax.val).mulVec e) := by
            rw [smul_smul, inv_mul_cancel₀ hjmax_ne, one_smul]
          _ = (g jmax)⁻¹ • (- ∑ j : Fin jmax.val,
              g ⟨j.val, lt_trans j.isLt jmax.isLt⟩ • (A ^ j.val).mulVec e) := by rw [h2]
          _ = (-(g jmax)⁻¹) • ∑ j : Fin jmax.val,
              g ⟨j.val, lt_trans j.isLt jmax.isLt⟩ • (A ^ j.val).mulVec e := by
            rw [smul_neg, neg_smul]
      rw [h1]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hnone jmax.val jmax.isLt hmem_span
  obtain ⟨m, hm_lt, hm_mem⟩ := hex
  let V : Submodule K (Fin n → K) :=
    Submodule.span K (Set.range (fun j : Fin m => (A ^ j.val).mulVec e))
  have hA_inv : ∀ v ∈ V, A.mulVec v ∈ V := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hlt : j.val + 1 < m
      · exact Submodule.subset_span ⟨⟨j.val + 1, hlt⟩, rfl⟩
      · have heq : j.val + 1 = m := by omega
        rw [heq]
        exact hm_mem
    · simp [V]
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem V hx hy
    · intro c x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem V c hx
  have hall : ∀ k : ℕ, (A ^ k).mulVec e ∈ V := by
    intro k
    induction k with
    | zero =>
      by_cases hm0 : m = 0
      · subst hm0; exact hm_mem
      · exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, rfl⟩
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hA_inv _ ih
  have hsub : Submodule.span K (Set.range (fun j : Fin n => (A ^ j.val).mulVec e)) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hall j.val
  have hdim_le : Module.finrank K V ≤ m := by
    classical
    calc
      Module.finrank K V ≤ (Set.range (fun j : Fin m => (A ^ j.val).mulVec e)).toFinset.card :=
        finrank_span_le_card _
      _ = (Finset.univ.image (fun j : Fin m => (A ^ j.val).mulVec e)).card := by
        rw [Set.toFinset_range]
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hdim_span : Module.finrank K
      (Submodule.span K (Set.range (fun j : Fin n => (A ^ j.val).mulVec e))) ≤ m :=
    le_trans (Submodule.finrank_mono hsub) hdim_le
  omega

lemma range_mulVecLin_eq_span_cols {n : ℕ} {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K) :
    LinearMap.range M.mulVecLin =
      Submodule.span K (Set.range (fun j : Fin n => fun i : Fin n => M i j)) := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]

/- Part 4: Showing ¬ (2 ∣ l) without Smith Normal Form -/

lemma zmod2_symm_zero_diag_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : M.transpose = M) (hdiag : ∀ i : Fin n, M i i = 0) (v : Fin n → ZMod 2) :
    dotProduct v (M.mulVec v) = 0 := by
  have h1 : dotProduct v (M.mulVec v) = ∑ p : Fin n × Fin n, v p.1 * M p.1 p.2 * v p.2 := by
    rw [Fintype.sum_prod_type]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [h1]
  have hsplit : (∑ p : Fin n × Fin n, v p.1 * M p.1 p.2 * v p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), v p.1 * M p.1 p.2 * v p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), v p.1 * M p.1 p.2 * v p.2) := by
    have hU : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hd2 : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have heq := (Finset.mem_filter.mp hp2).2
      rcases Finset.mem_union.mp hp1 with h | h
      · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
    conv_lhs => rw [hU]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hdiagSum : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
        v p.1 * M p.1 p.2 * v p.2 = 0 := by
      apply Finset.sum_eq_zero
      intro ⟨i, j⟩ hp
      have heq : i = j := (Finset.mem_filter.mp hp).2
      subst heq
      simp only [hdiag i, mul_zero, zero_mul]
    rw [hdiagSum, add_zero]
  rw [hsplit]
  have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
      v p.1 * M p.1 p.2 * v p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      v p.1 * M p.1 p.2 * v p.2) := by
    apply Finset.sum_nbij Prod.swap
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro ⟨i, j⟩ _
      have hMij : M j i = M i j := congrFun (congrFun hsym i) j
      simp only [Prod.swap_prod_mk, hMij]
      ring
  rw [hswap]
  exact CharTwo.add_self_eq_zero _

lemma walk_count_even_mod2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ k : ℕ, 1 ≤ k →
      dotProduct (fun _ => (1 : ZMod 2))
        ((((G.adjMatrix ℤ).map (Int.castRingHom (ZMod 2))) ^ k).mulVec (fun _ => (1 : ZMod 2))) = 0 := by
  let A2 : Matrix (Fin n) (Fin n) (ZMod 2) := (G.adjMatrix ℤ).map (Int.castRingHom (ZMod 2))
  have hsym : A2.transpose = A2 := by
    ext i j
    have := congrFun (congrFun (G.isSymm_adjMatrix (α := ℤ)) i) j
    simpa [A2] using congrArg (Int.castRingHom (ZMod 2)) this
  have hdiag : ∀ i : Fin n, A2 i i = 0 := by
    intro i; simp [A2, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
  have hpowSym : ∀ m : ℕ, (A2 ^ m).transpose = A2 ^ m := symm_pow_transpose A2 hsym
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hmlt : m < m + m := by omega
      have h1 : dotProduct (fun _ => (1 : ZMod 2)) ((A2 ^ (m + m)).mulVec (fun _ => (1 : ZMod 2))) =
          dotProduct ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2))) ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2))) := by
        rw [pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hpowSym]
      rw [h1]
      have hsq : ∀ x : ZMod 2, x * x = x := by decide
      have h2 : dotProduct ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2))) ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2))) =
          dotProduct (fun _ => (1 : ZMod 2)) ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2))) := by
        simp [dotProduct, hsq]
      rw [h2]
      exact ih m hmlt hm1
    · have h1 : dotProduct (fun _ => (1 : ZMod 2)) ((A2 ^ (2 * m + 1)).mulVec (fun _ => (1 : ZMod 2))) =
          dotProduct ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2)))
            (A2.mulVec ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2)))) := by
        rw [show 2 * m + 1 = m + (1 + m) by omega, pow_add, pow_add, pow_one,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hpowSym]
      rw [h1]
      exact zmod2_symm_zero_diag_quad A2 hsym hdiag ((A2 ^ m).mulVec (fun _ => (1 : ZMod 2)))

lemma walk_count_even_int {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℤ) ∣ dotProduct (fun _ => (1 : ℤ)) (((G.adjMatrix ℤ) ^ k).mulVec (fun _ => 1)) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hpow : ((G.adjMatrix ℤ) ^ k).map (Int.castRingHom (ZMod 2)) =
      ((G.adjMatrix ℤ).map (Int.castRingHom (ZMod 2))) ^ k := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
  have hcast :
      ((dotProduct (fun _ => (1 : ℤ)) (((G.adjMatrix ℤ) ^ k).mulVec (fun _ => 1)) : ℤ) : ZMod 2) =
      dotProduct (fun _ => (1 : ZMod 2))
        ((((G.adjMatrix ℤ).map (Int.castRingHom (ZMod 2))) ^ k).mulVec (fun _ => (1 : ZMod 2))) := by
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, Int.cast_sum]
    congr 1; ext i; congr 1; ext j
    have := congrFun (congrFun hpow i) j
    simpa using this
  rw [hcast]
  exact walk_count_even_mod2 G k hk

lemma not_two_dvd_level {n : ℕ} (hn : 1 ≤ n)
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hF : inFamilyF G)
    (Q : Matrix (Fin n) (Fin n) ℚ) (l : ℕ)
    (hQTQ : Q.transpose * Q = 1)
    (hconj : Q.transpose * G.adjMatrix ℚ * Q = H.adjMatrix ℚ)
    (hWTQ : ((walkMatrix G).map (Int.cast : ℤ → ℚ)).transpose * Q =
      ((walkMatrix H).map (Int.cast : ℤ → ℚ)).transpose)
    (hl : hasLevel Q l) :
    ¬ (2 ∣ l) := by
  intro h2l
  obtain ⟨_, b, hb_odd, _, hdetW⟩ := hF
  let W : Matrix (Fin n) (Fin n) ℤ := walkMatrix G
  let A : Matrix (Fin n) (Fin n) ℤ := G.adjMatrix ℤ
  let W2 : Matrix (Fin n) (Fin n) (ZMod 2) := W.map (Int.castRingHom (ZMod 2))
  let A2 : Matrix (Fin n) (Fin n) (ZMod 2) := A.map (Int.castRingHom (ZMod 2))
  have hW2_col : ∀ j : Fin n, (fun i : Fin n => W2 i j) = (A2 ^ j.val).mulVec (fun _ => 1) := by
    intro j
    have hpow : (A ^ j.val).map (Int.castRingHom (ZMod 2)) = A2 ^ j.val := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    ext i
    simp only [W2, W, walkMatrix, Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec, dotProduct,
      mul_one, Int.cast_sum]
    congr 1; ext r
    have := congrFun (congrFun hpow i) r
    simpa using this
  have hGram2 : ∀ i j : Fin n,
      (W2.transpose * W2) i j = if i.val = 0 ∧ j.val = 0 then (n : ZMod 2) else 0 := by
    intro i j
    have h1 : (W2.transpose * W2) i j = (((W.transpose * W) i j : ℤ) : ZMod 2) := by
      simp [W2, Matrix.mul_apply]
    rw [h1, walkMatrix_mul_transpose_entry G i j]
    by_cases h0 : i.val = 0 ∧ j.val = 0
    · rw [if_pos h0, h0.1, h0.2]
      simp [pow_zero, dotProduct]
    · rw [if_neg h0]
      have hpos : 1 ≤ i.val + j.val := by omega
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (walk_count_even_int G _ hpos)
  -- Rank of W2 is (n + 1) / 2 and dim ker W2^T = n / 2
  have hnot_dvd : ¬ ((2 : ℤ) ^ (n / 2 + 1) ∣ W.det) := by
    rw [hdetW, pow_succ]
    intro hdvd
    have hpow_ne : (2 : ℤ) ^ (n / 2) ≠ 0 := by positivity
    exact hb_odd (mul_dvd_mul_iff_left hpow_ne |>.mp hdvd)
  have hker_lt : Module.finrank (ZMod 2) (LinearMap.ker W2.mulVecLin) < n / 2 + 1 := by
    by_contra hge
    push Not at hge
    exact hnot_dvd (prime_pow_dvd_det_of_finrank_ker 2 (n / 2 + 1) W hge)
  have hrnW : Module.finrank (ZMod 2) (LinearMap.range W2.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.ker W2.mulVecLin) = n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker W2.mulVecLin
  have hrank_ge : (n + 1) / 2 ≤ Module.finrank (ZMod 2) (LinearMap.range W2.mulVecLin) := by
    omega
  have hrank_T : Module.finrank (ZMod 2) (LinearMap.range W2.transpose.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range W2.mulVecLin) :=
    Matrix.rank_transpose W2
  have hrnWT : Module.finrank (ZMod 2) (LinearMap.range W2.transpose.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.ker W2.transpose.mulVecLin) = n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker W2.transpose.mulVecLin
  have hkerT_le : Module.finrank (ZMod 2) (LinearMap.ker W2.transpose.mulVecLin) ≤ n / 2 := by
    omega
  -- First r = (n + 1) / 2 columns of W2 are linearly independent
  let r := (n + 1) / 2
  let m := n / 2
  let δ := n % 2
  have hr_def : r = (n + 1) / 2 := rfl
  have hm_def : m = n / 2 := rfl
  have hδ_def : δ = n % 2 := rfl
  have hr_le_n : r ≤ n := by omega
  have hli_r : LinearIndependent (ZMod 2) (fun j : Fin r => (A2 ^ j.val).mulVec (fun _ => 1)) := by
    apply krylov_cols_linearIndependent A2 (fun _ => 1) r hr_le_n
    have hsp : Submodule.span (ZMod 2) (Set.range (fun j : Fin n => (A2 ^ j.val).mulVec (fun _ => 1))) =
        LinearMap.range W2.mulVecLin := by
      rw [range_mulVecLin_eq_span_cols]
      congr 1; ext v; simp [hW2_col]
    rw [hsp]
    exact hrank_ge
  -- Columns j.val + δ (j : Fin m) lie in ker W2ᵀ and are linearly independent, hence span ker W2ᵀ
  have hcol_in_kerT : ∀ j : Fin m,
      W2.transpose.mulVec ((A2 ^ (j.val + δ)).mulVec (fun _ => 1)) = 0 := by
    intro j
    have hj_lt : j.val + δ < n := by omega
    let cj : Fin n := ⟨j.val + δ, hj_lt⟩
    rw [← hW2_col cj]
    ext i
    have h1 : (W2.transpose.mulVec (fun r => W2 r cj)) i = (W2.transpose * W2) i cj := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, hGram2 i cj]
    by_cases h0 : i.val = 0 ∧ (j.val + δ) = 0
    · rw [if_pos h0]
      have hδ0 : δ = 0 := by omega
      have h2n : (2 : ℕ) ∣ n := Nat.dvd_of_mod_eq_zero hδ0
      exact (ZMod.natCast_eq_zero_iff n 2).mpr h2n
    · rw [if_neg h0]; rfl
  have hli_m : LinearIndependent (ZMod 2) (fun j : Fin m => (A2 ^ (j.val + δ)).mulVec (fun _ => 1)) := by
    let emb : Fin m → Fin r := fun j => ⟨j.val + δ, by omega⟩
    have hemb : Function.Injective emb := by
      intro j1 j2 h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    exact hli_r.comp emb hemb
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun j : Fin m => (A2 ^ (j.val + δ)).mulVec (fun _ => 1)))
  have hU_le : U ≤ LinearMap.ker W2.transpose.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hcol_in_kerT j
  have hU_dim : Module.finrank (ZMod 2) U = m := by
    rw [finrank_span_eq_card hli_m, Fintype.card_fin]
  have hU_eq_kerT : U = LinearMap.ker W2.transpose.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hU_le
    omega
  -- Extract odd column q of Q1 = l • Q
  have hQ1_ex : ∀ i j : Fin n, ∃ z : ℤ, (l : ℚ) * Q i j = (z : ℚ) := hl.1.2
  classical
  let Q1 : Matrix (Fin n) (Fin n) ℤ := fun i j => Classical.choose (hQ1_ex i j)
  have hQ1_eq : ∀ i j : Fin n, (l : ℚ) * Q i j = (Q1 i j : ℚ) :=
    fun i j => Classical.choose_spec (hQ1_ex i j)
  have hex_odd : ∃ i0 j0 : Fin n, ¬ ((2 : ℤ) ∣ Q1 i0 j0) := by
    by_contra hall
    push Not at hall
    have hl2_pos : 1 ≤ l / 2 := by
      have hl1 := hl.1.1
      omega
    have hl2_lt : l / 2 < l := by
      have hl1 := hl.1.1
      omega
    have hl2_int : ∀ i j : Fin n, ∃ z : ℤ, ((l / 2 : ℕ) : ℚ) * Q i j = (z : ℚ) := by
      intro i j
      obtain ⟨z, hz⟩ := hall i j
      refine ⟨z, ?_⟩
      have h2lQ : (l : ℚ) = 2 * ((l / 2 : ℕ) : ℚ) := by
        have hnat : l = 2 * (l / 2) := (Nat.mul_div_cancel' h2l).symm
        exact_mod_cast hnat
      have hq := hQ1_eq i j
      rw [h2lQ, hz, Int.cast_mul, Int.cast_ofNat] at hq
      linarith
    exact absurd (hl.2 ⟨hl2_pos, hl2_int⟩) (not_le_of_gt hl2_lt)
  obtain ⟨i0, j0, hi0j0⟩ := hex_odd
  let q : Fin n → ℤ := fun i => Q1 i j0
  let q2 : Fin n → ZMod 2 := fun i => (q i : ZMod 2)
  have hq2_ne : q2 ≠ 0 := by
    intro h0
    have := congrFun h0 i0
    exact hi0j0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this)
  -- Wᵀ *ᵥ q ≡ 0 (mod 2)
  have hWTQ1 : W.transpose * Q1 = (l : ℤ) • (walkMatrix H).transpose := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hij := congrFun (congrFun hWTQ i) j
    have hmul := congrArg (· * (l : ℚ)) hij
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at hmul
    calc
      ∑ r : Fin n, (W r i : ℚ) * (Q1 r j : ℚ)
        = ∑ r : Fin n, (W r i : ℚ) * ((l : ℚ) * Q r j) := by simp_rw [← hQ1_eq]
      _ = (∑ r : Fin n, (W r i : ℚ) * Q r j) * (l : ℚ) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
      _ = (walkMatrix H j i : ℚ) * (l : ℚ) := hmul
      _ = (l : ℚ) * (walkMatrix H j i : ℚ) := mul_comm _ _
  have hq2_kerT : q2 ∈ LinearMap.ker W2.transpose.mulVecLin := by
    change W2.transpose.mulVec q2 = 0
    ext i
    have h1 : (W2.transpose.mulVec q2) i = (((W.transpose * Q1) i j0 : ℤ) : ZMod 2) := by
      simp [W2, q2, q, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, hWTQ1]
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hl2_zero : (l : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff l 2).mpr h2l
    simp [hl2_zero]
  -- 4 ∣ qᵀ A^k q for all k
  have hq_quad4 : ∀ k : ℕ, (4 : ℤ) ∣ dotProduct q ((A ^ k).mulVec q) := by
    intro k
    have hconj_pow : Q.transpose * (G.adjMatrix ℚ) ^ k * Q = (H.adjMatrix ℚ) ^ k := by
      induction k with
      | zero => simp [hQTQ]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        have hQQT : Q * Q.transpose = 1 := by
          have hQdet : Q.det ≠ 0 := by
            intro h0
            have h := congrArg Matrix.det hQTQ
            rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h
            exact zero_ne_one h
          have hQu := isUnit_iff_ne_zero.mpr hQdet
          have hQT_eq : Q.transpose = Q⁻¹ := by
            calc
              Q.transpose = Q.transpose * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQu, Matrix.mul_one]
              _ = (Q.transpose * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
              _ = Q⁻¹ := by rw [hQTQ, Matrix.one_mul]
          rw [hQT_eq, Matrix.mul_nonsing_inv Q hQu]
        calc
          Q.transpose * ((G.adjMatrix ℚ) ^ k * G.adjMatrix ℚ) * Q
            = Q.transpose * (G.adjMatrix ℚ) ^ k * (Q * Q.transpose) * G.adjMatrix ℚ * Q := by
              simp [hQQT, Matrix.mul_assoc]
          _ = (Q.transpose * (G.adjMatrix ℚ) ^ k * Q) * (Q.transpose * G.adjMatrix ℚ * Q) := by
              simp [Matrix.mul_assoc]
          _ = (Q.transpose * (G.adjMatrix ℚ) ^ k * Q) * H.adjMatrix ℚ := by rw [hconj]
    have hQ1_quad : dotProduct q ((A ^ k).mulVec q) = (l : ℤ) ^ 2 * ((H.adjMatrix ℤ) ^ k) j0 j0 := by
      apply Int.cast_injective (α := ℚ)
      have hpowG : (A ^ k).map (Int.castRingHom ℚ) = (G.adjMatrix ℚ) ^ k := by
        rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
        congr 1; exact adjMatrix_int_map_rat G
      have hpowH : ((H.adjMatrix ℤ) ^ k).map (Int.castRingHom ℚ) = (H.adjMatrix ℚ) ^ k := by
        rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
        congr 1; exact adjMatrix_int_map_rat H
      have hEntry := congrFun (congrFun hconj_pow j0) j0
      have hLHS : ((dotProduct q ((A ^ k).mulVec q) : ℤ) : ℚ) =
          (l : ℚ) ^ 2 * (Q.transpose * ((G.adjMatrix ℚ) ^ k * Q)) j0 j0 := by
        simp only [dotProduct, Matrix.mulVec, q, Matrix.mul_apply, Matrix.transpose_apply,
          Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        have hArs : ((A ^ k) r s : ℚ) = ((G.adjMatrix ℚ) ^ k) r s := by
          have := congrFun (congrFun hpowG r) s; simpa using this
        rw [hArs, ← hQ1_eq r j0, ← hQ1_eq s j0]
        ring
      have hRHS : (((l : ℤ) ^ 2 * ((H.adjMatrix ℤ) ^ k) j0 j0 : ℤ) : ℚ) =
          (l : ℚ) ^ 2 * ((H.adjMatrix ℚ) ^ k) j0 j0 := by
        have hHjj : (((H.adjMatrix ℤ) ^ k) j0 j0 : ℚ) = ((H.adjMatrix ℚ) ^ k) j0 j0 := by
          have := congrFun (congrFun hpowH j0) j0; simpa using this
        push_cast; rw [hHjj]
      rw [hLHS, ← Matrix.mul_assoc, hEntry, hRHS]
    rw [hQ1_quad]
    have h4l2 : (4 : ℤ) ∣ (l : ℤ) ^ 2 := by
      obtain ⟨c, hc⟩ := h2l
      refine ⟨(c : ℤ) ^ 2, ?_⟩
      have : (l : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
      rw [this]; ring
    exact dvd_mul_of_dvd_left h4l2 _
  -- Express q2 in terms of the m basis columns of U = ker W2ᵀ
  rw [← hU_eq_kerT, Submodule.mem_span_range_iff_exists_fun] at hq2_kerT
  obtain ⟨x2, hx2⟩ := hq2_kerT
  have hx2_ne : x2 ≠ 0 := by
    intro h0
    rw [h0] at hx2
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hx2
    exact hq2_ne hx2.symm
  let x : Fin m → ℤ := fun j => (x2 j).val
  have hx_cast : ∀ j : Fin m, (x j : ZMod 2) = x2 j := fun j => by simp [x]
  let y : Fin n → ℤ := fun i => ∑ j : Fin m, x j * W i ⟨j.val + δ, by omega⟩
  have hqy_mod2 : ∀ i : Fin n, (2 : ℤ) ∣ q i - y i := by
    intro i
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := congrFun hx2 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hy_cast : (y i : ZMod 2) = ∑ j : Fin m, x2 j * ((A2 ^ (j.val + δ)).mulVec (fun _ => 1)) i := by
      simp only [y, Int.cast_sum, Int.cast_mul, hx_cast]
      apply Finset.sum_congr rfl
      intro j _
      have := congrFun (hW2_col ⟨j.val + δ, by omega⟩) i
      simpa [W2] using congrArg (x2 j * ·) this
    simp only [Int.cast_sub, hy_cast, h1]
    exact sub_self _
  -- Hence 4 ∣ yᵀ A^k y for all k
  have hy_quad4 : ∀ k : ℕ, (4 : ℤ) ∣ dotProduct y ((A ^ k).mulVec y) := by
    intro k
    let z : Fin n → ℤ := fun i => (q i - y i) / 2
    have hq_eq : q = y + (2 : ℤ) • z := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z]
      have hd := Int.mul_ediv_cancel' (hqy_mod2 i)
      linarith
    have hpowSym : (A ^ k).transpose = A ^ k := symm_pow_transpose A G.isSymm_adjMatrix k
    have hcross : dotProduct z ((A ^ k).mulVec y) = dotProduct y ((A ^ k).mulVec z) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hpowSym, dotProduct_comm]
    have hexpand : dotProduct q ((A ^ k).mulVec q) =
        dotProduct y ((A ^ k).mulVec y) +
        4 * (dotProduct y ((A ^ k).mulVec z) + dotProduct z ((A ^ k).mulVec z)) := by
      rw [hq_eq, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        hcross]
      simp only [smul_eq_mul]
      ring
    have h4q := hq_quad4 k
    rw [hexpand] at h4q
    exact (dvd_add_left (dvd_mul_right 4 _)).mp h4q
  -- Expand yᵀ A^k y mod 4 to get linear dependence of even columns of (Wᵀ W)/2 mod 2
  have hEvenEntry : ∀ (k : Fin n) (j : Fin m),
      (2 : ℤ) ∣ (W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ := by
    intro k j
    rw [walkMatrix_mul_transpose_entry]
    by_cases h0 : k.val + 2 * (j.val + δ) = 0
    · have hδ0 : δ = 0 := by omega
      have h2n : (2 : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hδ0)
      change (2 : ℤ) ∣ dotProduct (fun _ => (1 : ℤ)) (((G.adjMatrix ℤ) ^ (k.val + 2 * (j.val + δ))).mulVec (fun _ => 1))
      rw [h0]
      simpa [pow_zero, dotProduct] using h2n
    · change (2 : ℤ) ∣ dotProduct (fun _ => (1 : ℤ)) (((G.adjMatrix ℤ) ^ (k.val + 2 * (j.val + δ))).mulVec (fun _ => 1))
      exact walk_count_even_int G _ (by omega)
  have hcol_dep : ∀ k : Fin n,
      ∑ j : Fin m, (((W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ / 2 : ℤ) : ZMod 2) * x2 j = 0 := by
    intro k
    have h4y := hy_quad4 k.val
    have hpowSym : ∀ t : ℕ, (A ^ t).transpose = A ^ t := symm_pow_transpose A G.isSymm_adjMatrix
    have hterm_eq : ∀ i j : Fin m,
        dotProduct (fun r => W r ⟨i.val + δ, by omega⟩)
          ((A ^ k.val).mulVec (fun r => W r ⟨j.val + δ, by omega⟩)) =
        dotProduct (fun _ => (1 : ℤ))
          ((A ^ (k.val + (i.val + δ) + (j.val + δ))).mulVec (fun _ => 1)) := by
      intro i j
      have hWi : (fun r => W r ⟨i.val + δ, by omega⟩) = (A ^ (i.val + δ)).mulVec (fun _ => 1) := rfl
      have hWj : (fun r => W r ⟨j.val + δ, by omega⟩) = (A ^ (j.val + δ)).mulVec (fun _ => 1) := rfl
      rw [hWi, hWj, Matrix.mulVec_mulVec, ← pow_add, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hpowSym, Matrix.mulVec_mulVec, ← pow_add]
      have hexp : k.val + (j.val + δ) + (i.val + δ) = k.val + (i.val + δ) + (j.val + δ) := by omega
      rw [hexp, dotProduct_comm]
    have hquad_expand : dotProduct y ((A ^ k.val).mulVec y) =
        ∑ p : Fin m × Fin m,
          x p.1 * x p.2 *
            dotProduct (fun _ => (1 : ℤ))
              ((A ^ (k.val + (p.1.val + δ) + (p.2.val + δ))).mulVec (fun _ => 1)) := by
      rw [Fintype.sum_prod_type]
      have h1 : dotProduct y ((A ^ k.val).mulVec y) =
          ∑ i : Fin m, ∑ j : Fin m, x i * x j *
            dotProduct (fun r => W r ⟨i.val + δ, by omega⟩)
              ((A ^ k.val).mulVec (fun s => W s ⟨j.val + δ, by omega⟩)) := by
        have hy_sum : y = ∑ i : Fin m, x i • (fun r => W r ⟨i.val + δ, by omega⟩) := by
          ext r; simp [y]
        conv_lhs => rw [hy_sum]
        rw [Matrix.mulVec_sum, sum_dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        rw [dotProduct_sum]
        simp_rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h1]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hterm_eq i j]
    -- Split off-diagonal pairs (which are divisible by 4) from diagonal terms
    have h4diag : (4 : ℤ) ∣ ∑ j : Fin m,
        x j ^ 2 * (W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ := by
      rw [hquad_expand] at h4y
      let f : Fin m × Fin m → ℤ := fun p =>
        x p.1 * x p.2 *
          dotProduct (fun _ => (1 : ℤ))
            ((A ^ (k.val + (p.1.val + δ) + (p.2.val + δ))).mulVec (fun _ => 1))
      have hU : (Finset.univ : Finset (Fin m × Fin m)) =
          (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
            Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) ∪
          Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint
          (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
          (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hd2 : Disjoint
          (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
            Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1))
          (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have heq := (Finset.mem_filter.mp hp2).2
        rcases Finset.mem_union.mp hp1 with h | h
        · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
        · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
      have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), f p) := by
        apply Finset.sum_nbij Prod.swap
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.swap_injective h
        · intro p hp
          refine ⟨p.swap, ?_, Prod.swap_swap p⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro ⟨i, j⟩ _
          dsimp [f]
          have hexp : k.val + (j.val + δ) + (i.val + δ) = k.val + (i.val + δ) + (j.val + δ) := by omega
          rw [hexp, mul_comm (x j) (x i)]
      have hoff4 : (4 : ℤ) ∣
          (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), f p) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p) := by
        rw [hswap, ← two_mul]
        have h2sum : (2 : ℤ) ∣ ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), f p := by
          apply Finset.dvd_sum
          intro ⟨i, j⟩ hp
          have hlt : i < j := (Finset.mem_filter.mp hp).2
          have hpos : 1 ≤ k.val + (i.val + δ) + (j.val + δ) := by
            have : i.val < j.val := hlt; omega
          exact dvd_mul_of_dvd_right (walk_count_even_int G _ hpos) _
        obtain ⟨c, hc⟩ := h2sum
        rw [hc]
        exact ⟨c, by ring⟩
      have hdiagEq : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), f p) =
          ∑ j : Fin m, x j ^ 2 * (W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ := by
        apply Finset.sum_nbij (fun p : Fin m × Fin m => p.1)
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
          have e1 : i1 = j1 := (Finset.mem_filter.mp h1).2
          have e2 : i2 = j2 := (Finset.mem_filter.mp h2).2
          dsimp at heq
          subst e1; subst e2; subst heq; rfl
        · intro j _
          exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro ⟨i, j⟩ hp
          have heq : i = j := (Finset.mem_filter.mp hp).2
          subst heq
          dsimp [f]
          rw [walkMatrix_mul_transpose_entry G k ⟨2 * (i.val + δ), by omega⟩, sq]
          have hexp : k.val + (i.val + δ) + (i.val + δ) = k.val + 2 * (i.val + δ) := by omega
          rw [hexp]
      have htot : (∑ p : Fin m × Fin m, f p) =
          ((∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), f p) +
           (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p)) +
          (∑ j : Fin m, x j ^ 2 * (W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩) := by
        conv_lhs => rw [hU]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, hdiagEq]
      change (4 : ℤ) ∣ ∑ p : Fin m × Fin m, f p at h4y
      rw [htot] at h4y
      exact (dvd_add_right hoff4).mp h4y
    have h2div : (2 : ℤ) ∣ ∑ j : Fin m,
        x j ^ 2 * ((W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ / 2) := by
      obtain ⟨c, hc⟩ := h4diag
      refine ⟨c, ?_⟩
      have hfactor : ∑ j : Fin m, x j ^ 2 * (W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ =
          2 * ∑ j : Fin m, x j ^ 2 * ((W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ / 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have he := Int.mul_ediv_cancel' (hEvenEntry k j)
        calc
          x j ^ 2 * (W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩
            = x j ^ 2 * (2 * ((W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ / 2)) := by rw [he]
          _ = 2 * (x j ^ 2 * ((W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ / 2)) := by ring
      linarith
    have hzmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2div
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, hx_cast] at hzmod
    have hsq2 : ∀ a : ZMod 2, a ^ 2 = a := by decide
    simpa [hsq2, mul_comm] using hzmod
  -- Construct M_half : Matrix (Fin n) (Fin n) ℤ with det M_half = b^2 (odd)
  let Mhalf : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if δ = 1 ∧ i.val = 0 then (W.transpose * W) i j
    else (W.transpose * W) i j / 2
  have hRowEven : ∀ i j : Fin n, ¬ (δ = 1 ∧ i.val = 0) → (2 : ℤ) ∣ (W.transpose * W) i j := by
    intro i j hnot
    rw [walkMatrix_mul_transpose_entry]
    by_cases h0 : i.val + j.val = 0
    · have hi0 : i.val = 0 := by omega
      have hδ0 : δ = 0 := by omega
      rw [h0]
      simpa [pow_zero, dotProduct] using Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hδ0)
    · exact walk_count_even_int G _ (by omega)
  have hMhalf_det : Mhalf.det = b ^ 2 := by
    let Ddiag : Fin n → ℤ := fun i => if δ = 1 ∧ i.val = 0 then 1 else 2
    have hmul : Matrix.diagonal Ddiag * Mhalf = W.transpose * W := by
      ext i j
      rw [Matrix.diagonal_mul]
      dsimp only [Ddiag, Mhalf]
      by_cases h : δ = 1 ∧ i.val = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact Int.mul_ediv_cancel' (hRowEven i j h)
    have hdetD : (Matrix.diagonal Ddiag).det = (2 : ℤ) ^ (2 * m) := by
      rw [Matrix.det_diagonal]
      by_cases hδ : δ = 1
      · have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ h0]
        have hf0 : Ddiag ⟨0, hn⟩ = 1 := by simp [Ddiag, hδ]
        have hrest : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Ddiag i = 2 := by
          intro i hi
          have hne : i.val ≠ 0 := fun h0' => (Finset.mem_erase.mp hi).1 (Fin.ext h0')
          simp [Ddiag, hne]
        rw [hf0, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
          Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
        congr 1; omega
      · have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), Ddiag i = 2 := by
          intro i _; simp [Ddiag, hδ]
        rw [Finset.prod_congr rfl hall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; omega
    have hdetEq := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdetD, Matrix.det_mul, Matrix.det_transpose, hdetW] at hdetEq
    have hRHS : (2 ^ m * b) * (2 ^ m * b) = (2 : ℤ) ^ (2 * m) * b ^ 2 := by
      rw [show 2 * m = m + m by omega, pow_add]; ring
    rw [hRHS] at hdetEq
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (2 * m) ≠ 0) hdetEq
  -- Yet Mhalf mod 2 has a nontrivial kernel vector built from x2!
  let Mhalf2 : Matrix (Fin n) (Fin n) (ZMod 2) := Mhalf.map (Int.castRingHom (ZMod 2))
  let v2 : Fin n → ZMod 2 := fun c =>
    if h : ∃ j : Fin m, c.val = 2 * (j.val + δ) then x2 (Classical.choose h) else 0
  have hv2_ne : v2 ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin m, x2 j ≠ 0 := by
      by_contra h0; push Not at h0; exact hx2_ne (funext h0)
    intro h0
    let c : Fin n := ⟨2 * (j.val + δ), by omega⟩
    have hc := congrFun h0 c
    have hex : ∃ j' : Fin m, c.val = 2 * (j'.val + δ) := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := by
      have hspec := Classical.choose_spec hex
      exact Fin.ext (by dsimp [c] at hspec; omega)
    simp only [v2, dif_pos hex, hch] at hc
    exact hj hc
  have hv2_ker : Mhalf2.mulVec v2 = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    let fcol : Fin m → Fin n := fun j => ⟨2 * (j.val + δ), by omega⟩
    have hfcol_inj : Function.Injective fcol := by
      intro j1 j2 h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [fcol] at this; omega)
    have hsum : ∑ c : Fin n, Mhalf2 k c * v2 c = ∑ j : Fin m, Mhalf2 k (fcol j) * x2 j := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fcol))]
      · rw [Finset.sum_image (fun j1 _ j2 _ h => hfcol_inj h)]
        apply Finset.sum_congr rfl
        intro j _
        have hex : ∃ j' : Fin m, (fcol j).val = 2 * (j'.val + δ) := ⟨j, rfl⟩
        have hch : Classical.choose hex = j :=
          Fin.ext (by have := Classical.choose_spec hex; dsimp [fcol] at this; omega)
        simp only [v2, dif_pos hex, hch]
      · intro c _ hnot
        have hno : ¬ ∃ j : Fin m, c.val = 2 * (j.val + δ) := by
          rintro ⟨j, hj⟩
          exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext hj.symm⟩)
        simp [v2, dif_neg hno]
    rw [hsum]
    by_cases hk0 : δ = 1 ∧ k.val = 0
    · apply Finset.sum_eq_zero
      intro j _
      have hEntry : Mhalf2 k (fcol j) = 0 := by
        dsimp only [Mhalf2]
        rw [Matrix.map_apply]
        simp only [Int.coe_castRingHom, Mhalf, hk0, and_self, ↓reduceIte]
        rw [walkMatrix_mul_transpose_entry]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          (walk_count_even_int G _ (by dsimp [fcol]; omega))
      simp [hEntry]
    · have hmatch : ∑ j : Fin m, Mhalf2 k (fcol j) * x2 j =
          ∑ j : Fin m, (((W.transpose * W) k ⟨2 * (j.val + δ), by omega⟩ / 2 : ℤ) : ZMod 2) * x2 j := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [Mhalf2]
        rw [Matrix.map_apply]
        simp [Mhalf, hk0, fcol]
      rw [hmatch]
      exact hcol_dep k
  have hdet0 : Mhalf2.det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Mhalf2)).mp ⟨v2, hv2_ne, hv2_ker⟩
  have hdet_cast : Mhalf2.det = (b ^ 2 : ZMod 2) := by
    have h := RingHom.map_det (Int.castRingHom (ZMod 2)) Mhalf
    rw [hMhalf_det] at h
    simpa [Mhalf2] using h.symm
  rw [hdet_cast] at hdet0
  have hb0 : (b : ZMod 2) = 0 := sq_eq_zero_iff.mp hdet0
  exact hb_odd ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb0)

/- Part 5: Showing ¬ (p ∣ l) for odd prime p without Smith Normal Form -/

lemma not_odd_prime_dvd_level {n : ℕ} (hn : 1 ≤ n)
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hF : inFamilyF G)
    (Q : Matrix (Fin n) (Fin n) ℚ) (l p : ℕ)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hQQT : Q * Q.transpose = 1)
    (hQTQ : Q.transpose * Q = 1)
    (hconj : Q.transpose * G.adjMatrix ℚ * Q = H.adjMatrix ℚ)
    (hWTQ : ((walkMatrix G).map (Int.cast : ℤ → ℚ)).transpose * Q =
      ((walkMatrix H).map (Int.cast : ℤ → ℚ)).transpose)
    (hl : hasLevel Q l)
    (hl_dvd : (l : ℤ) ∣ (walkMatrix G).det) :
    ¬ (p ∣ l) := by
  intro hpl
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, b, hb_odd, hb_sqf, hdetW⟩ := hF
  let W : Matrix (Fin n) (Fin n) ℤ := walkMatrix G
  let A : Matrix (Fin n) (Fin n) ℤ := G.adjMatrix ℤ
  let Wp : Matrix (Fin n) (Fin n) (ZMod p) := W.map (Int.castRingHom (ZMod p))
  let Ap : Matrix (Fin n) (Fin n) (ZMod p) := A.map (Int.castRingHom (ZMod p))
  have hp_dvd_det : (p : ℤ) ∣ W.det := dvd_trans (Int.ofNat_dvd.mpr hpl) hl_dvd
  have hp2_not_dvd_det : ¬ ((p : ℤ) ^ 2 ∣ W.det) := by
    rw [hdetW]
    intro hdvd
    have hcop : IsCoprime ((p : ℤ) ^ 2) ((2 : ℤ) ^ (n / 2)) := by
      have hcop1 : IsCoprime (p : ℤ) (2 : ℤ) := by
        have hnat : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by decide) h; omega)
        rw [Int.isCoprime_iff_gcd_eq_one]
        change Int.gcd (p : ℤ) ((2 : ℕ) : ℤ) = 1
        rw [Int.gcd_natCast_natCast]
        exact hnat
      exact (hcop1.pow_left).pow_right
    have hp2_dvd_b : (p : ℤ) ^ 2 ∣ b := hcop.dvd_of_dvd_mul_left hdvd
    rw [sq] at hp2_dvd_b
    have hunit : IsUnit (p : ℤ) := hb_sqf (p : ℤ) hp2_dvd_b
    have hp_abs := Int.isUnit_iff.mp hunit
    omega
  -- If n = 1, det W = 1, contradicting p ∣ det W
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hdet1 : W.det = 1 := by
      rw [Matrix.det_unique]
      simp [W, walkMatrix, pow_zero]
    rw [hdet1] at hp_dvd_det
    have hp_unit := Int.isUnit_iff.mp (isUnit_of_dvd_one hp_dvd_det)
    omega
  -- dim ker Wpᵀ = 1 and rank Wp = n - 1
  have hdetWpT : Wp.transpose.det = 0 := by
    rw [Matrix.det_transpose]
    have h := RingHom.map_det (Int.castRingHom (ZMod p)) W
    change (W.det : ZMod p) = Wp.det at h
    rw [← h]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_dvd_det
  have hkerT_ge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker Wp.transpose.mulVecLin) := by
    obtain ⟨v0, hv0_ne, hv0_ker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Wp.transpose)).mpr hdetWpT
    have hne_bot : LinearMap.ker Wp.transpose.mulVecLin ≠ ⊥ := by
      intro hbot
      have : v0 ∈ (⊥ : Submodule (ZMod p) (Fin n → ZMod p)) := by rw [← hbot]; exact hv0_ker
      exact hv0_ne this
    by_contra h0
    have hdim0 : Module.finrank (ZMod p) (LinearMap.ker Wp.transpose.mulVecLin) = 0 := by omega
    exact hne_bot (Submodule.finrank_eq_zero.mp hdim0)
  have hkerT_lt2 : Module.finrank (ZMod p) (LinearMap.ker Wp.transpose.mulVecLin) < 2 := by
    by_contra hge
    push Not at hge
    have hdvd2 := prime_pow_dvd_det_of_finrank_ker p 2 W.transpose (by
      have hmap : W.transpose.map (Int.castRingHom (ZMod p)) = Wp.transpose := by
        ext i j; rfl
      rw [hmap]; exact hge)
    rw [Matrix.det_transpose] at hdvd2
    exact hp2_not_dvd_det hdvd2
  have hkerT_eq1 : Module.finrank (ZMod p) (LinearMap.ker Wp.transpose.mulVecLin) = 1 := by omega
  have hrnWT : Module.finrank (ZMod p) (LinearMap.range Wp.transpose.mulVecLin) +
      Module.finrank (ZMod p) (LinearMap.ker Wp.transpose.mulVecLin) = n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker Wp.transpose.mulVecLin
  have hrank_eq : Module.finrank (ZMod p) (LinearMap.range Wp.mulVecLin) = n - 1 := by
    have hrt : Module.finrank (ZMod p) (LinearMap.range Wp.transpose.mulVecLin) =
        Module.finrank (ZMod p) (LinearMap.range Wp.mulVecLin) := Matrix.rank_transpose Wp
    omega
  -- First n - 1 columns of Wp are linearly independent
  have hWp_col : ∀ j : Fin n, (fun i : Fin n => Wp i j) = (Ap ^ j.val).mulVec (fun _ => 1) := by
    intro j
    have hpow : (A ^ j.val).map (Int.castRingHom (ZMod p)) = Ap ^ j.val := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    ext i
    simp only [Wp, W, walkMatrix, Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec, dotProduct,
      mul_one, Int.cast_sum]
    congr 1; ext r
    have := congrFun (congrFun hpow i) r
    simpa using this
  have hli_nm1 : LinearIndependent (ZMod p) (fun j : Fin (n - 1) => (Ap ^ j.val).mulVec (fun _ => 1)) := by
    apply krylov_cols_linearIndependent Ap (fun _ => 1) (n - 1) (by omega)
    have hsp : Submodule.span (ZMod p) (Set.range (fun j : Fin n => (Ap ^ j.val).mulVec (fun _ => 1))) =
        LinearMap.range Wp.mulVecLin := by
      rw [range_mulVecLin_eq_span_cols]
      congr 1; ext x; simp [hWp_col]
    rw [hsp, hrank_eq]
  have hspan_nm1 : Submodule.span (ZMod p) (Set.range (fun j : Fin (n - 1) => (Ap ^ j.val).mulVec (fun _ => 1))) =
      LinearMap.range Wp.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [range_mulVecLin_eq_span_cols]
      refine Submodule.subset_span ⟨⟨j.val, by omega⟩, ?_⟩
      exact hWp_col ⟨j.val, by omega⟩
    · rw [finrank_span_eq_card hli_nm1, Fintype.card_fin, hrank_eq]
  -- Extract Q1 = l • Q and nonzero mod-p column u / v
  have hQ1_ex : ∀ i j : Fin n, ∃ z : ℤ, (l : ℚ) * Q i j = (z : ℚ) := hl.1.2
  classical
  let Q1 : Matrix (Fin n) (Fin n) ℤ := fun i j => Classical.choose (hQ1_ex i j)
  have hQ1_eq : ∀ i j : Fin n, (l : ℚ) * Q i j = (Q1 i j : ℚ) :=
    fun i j => Classical.choose_spec (hQ1_ex i j)
  have hex_ndvd : ∃ i0 j0 : Fin n, ¬ ((p : ℤ) ∣ Q1 i0 j0) := by
    by_contra hall
    push Not at hall
    have hlp_pos : 1 ≤ l / p := by
      have hl1 := hl.1.1
      have hge : p ≤ l := Nat.le_of_dvd (by omega) hpl
      exact Nat.div_pos hge hp.pos
    have hlp_lt : l / p < l := Nat.div_lt_self (by have := hl.1.1; omega) hp.one_lt
    have hlp_int : ∀ i j : Fin n, ∃ z : ℤ, ((l / p : ℕ) : ℚ) * Q i j = (z : ℚ) := by
      intro i j
      obtain ⟨z, hz⟩ := hall i j
      refine ⟨z, ?_⟩
      have hplQ : (l : ℚ) = (p : ℚ) * ((l / p : ℕ) : ℚ) := by
        have hnat : l = p * (l / p) := (Nat.mul_div_cancel' hpl).symm
        exact_mod_cast hnat
      have hq := hQ1_eq i j
      rw [hplQ, hz, Int.cast_mul, Int.cast_natCast] at hq
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact mul_left_cancel₀ hpQ (by linarith)
    exact absurd (hl.2 ⟨hlp_pos, hlp_int⟩) (not_le_of_gt hlp_lt)
  obtain ⟨i0, j0, hi0j0⟩ := hex_ndvd
  let u : Fin n → ℤ := fun i => Q1 i j0
  let v : Fin n → ZMod p := fun i => (u i : ZMod p)
  have hv_ne : v ≠ 0 := by
    intro h0
    exact hi0j0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i0))
  -- Every column of Q1 mod p lies in ker Wpᵀ = span {v}
  have hWTQ1 : W.transpose * Q1 = (l : ℤ) • (walkMatrix H).transpose := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hij := congrFun (congrFun hWTQ i) j
    have hmul := congrArg (· * (l : ℚ)) hij
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at hmul
    calc
      ∑ r : Fin n, (W r i : ℚ) * (Q1 r j : ℚ)
        = ∑ r : Fin n, (W r i : ℚ) * ((l : ℚ) * Q r j) := by simp_rw [← hQ1_eq]
      _ = (∑ r : Fin n, (W r i : ℚ) * Q r j) * (l : ℚ) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
      _ = (walkMatrix H j i : ℚ) * (l : ℚ) := hmul
      _ = (l : ℚ) * (walkMatrix H j i : ℚ) := mul_comm _ _
  have hQ1_col_kerT : ∀ j : Fin n, (fun i => (Q1 i j : ZMod p)) ∈ LinearMap.ker Wp.transpose.mulVecLin := by
    intro j
    change Wp.transpose.mulVec (fun i => (Q1 i j : ZMod p)) = 0
    ext i
    have h1 : (Wp.transpose.mulVec (fun r => (Q1 r j : ZMod p))) i =
        (((W.transpose * Q1) i j : ℤ) : ZMod p) := by
      simp [Wp, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, hWTQ1]
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hlp0 : (l : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff l p).mpr hpl
    simp [hlp0]
  have hv_kerT : v ∈ LinearMap.ker Wp.transpose.mulVecLin := hQ1_col_kerT j0
  have hspan_v_eq : Submodule.span (ZMod p) {v} = LinearMap.ker Wp.transpose.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]; exact hv_kerT
    · rw [finrank_span_singleton hv_ne, hkerT_eq1]
  -- A * Q1 = Q1 * A_H ⇒ Ap *ᵥ v = λ • v
  have hAQ1 : A * Q1 = Q1 * H.adjMatrix ℤ := by
    have hQAH : G.adjMatrix ℚ * Q = Q * H.adjMatrix ℚ := by
      calc
        G.adjMatrix ℚ * Q = (Q * Q.transpose) * (G.adjMatrix ℚ * Q) := by rw [hQQT, Matrix.one_mul]
        _ = Q * (Q.transpose * G.adjMatrix ℚ * Q) := by simp [Matrix.mul_assoc]
        _ = Q * H.adjMatrix ℚ := by rw [hconj]
    ext i j
    apply Int.cast_injective (α := ℚ)
    have hEntry := congrFun (congrFun hQAH i) j
    have hmul := congrArg (· * (l : ℚ)) hEntry
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] at hmul ⊢
    have hL : ∑ r : Fin n, (A i r : ℚ) * (Q1 r j : ℚ) =
        (∑ r : Fin n, G.adjMatrix ℚ i r * Q r j) * (l : ℚ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      have hAir : (A i r : ℚ) = G.adjMatrix ℚ i r := by
        have := congrFun (congrFun (adjMatrix_int_map_rat G) i) r; simp [A]
      rw [hAir, ← hQ1_eq r j]; ring
    have hR : ∑ r : Fin n, (Q1 i r : ℚ) * (H.adjMatrix ℤ r j : ℚ) =
        (∑ r : Fin n, Q i r * H.adjMatrix ℚ r j) * (l : ℚ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      have hHrj : (H.adjMatrix ℤ r j : ℚ) = H.adjMatrix ℚ r j := by
        have := congrFun (congrFun (adjMatrix_int_map_rat H) r) j; simp
      rw [hHrj, ← hQ1_eq i r]; ring
    rw [hL, hR, hmul]
  have hApv_mem : Ap.mulVec v ∈ Submodule.span (ZMod p) {v} := by
    rw [hspan_v_eq]
    have hcol : Ap.mulVec v = ∑ r : Fin n, (H.adjMatrix ℤ r j0 : ZMod p) • (fun i => (Q1 i r : ZMod p)) := by
      ext i
      have h1 : (Ap.mulVec v) i = (((A * Q1) i j0 : ℤ) : ZMod p) := by
        simp [Ap, v, u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [h1, hAQ1]
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hcol]
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    exact hQ1_col_kerT r
  rw [Submodule.mem_span_singleton] at hApv_mem
  obtain ⟨lamP, hlamP⟩ := hApv_mem
  have hApv : Ap.mulVec v = lamP • v := hlamP.symm
  -- Lift lamP to lam : ℤ and define η with A *ᵥ u = lam • u + p • η
  let lam : ℤ := lamP.val
  have hlam_cast : (lam : ZMod p) = lamP := by simp [lam]
  have hAul_dvd : ∀ i : Fin n, (p : ℤ) ∣ (A.mulVec u - lam • u) i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((A.mulVec u i : ℤ) : ZMod p) = (Ap.mulVec v) i := by
      simp [Ap, v, Matrix.mulVec, dotProduct]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, h1,
      hlam_cast, hApv]
    simp only [v, sub_self]
  let η : Fin n → ℤ := fun i => (A.mulVec u - lam • u) i / (p : ℤ)
  have hAu_eq : A.mulVec u = lam • u + (p : ℤ) • η := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, η]
    have hd := Int.mul_ediv_cancel' (hAul_dvd i)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd
    linarith
  -- dotProduct u u = l^2 and dotProduct u (A *ᵥ u) = 0 ⇒ dotProduct v v = 0 and dotProduct v (η mod p) = 0
  have huu : dotProduct u u = (l : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    have hEntry := congrFun (congrFun hQTQ j0) j0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hEntry
    have hL : ((dotProduct u u : ℤ) : ℚ) = (l : ℚ) ^ 2 * ∑ r : Fin n, Q r j0 * Q r j0 := by
      simp only [dotProduct, u, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [← hQ1_eq r j0]; ring
    rw [hL, hEntry, mul_one]
    push_cast; rfl
  have huAu : dotProduct u (A.mulVec u) = 0 := by
    apply Int.cast_injective (α := ℚ)
    have hEntry := congrFun (congrFun hconj j0) j0
    have hH0 : H.adjMatrix ℚ j0 j0 = 0 := by simp [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
    rw [hH0] at hEntry
    have hL : ((dotProduct u (A.mulVec u) : ℤ) : ℚ) =
        (l : ℚ) ^ 2 * (Q.transpose * (G.adjMatrix ℚ * Q)) j0 j0 := by
      simp only [dotProduct, Matrix.mulVec, u, Matrix.mul_apply, Matrix.transpose_apply,
        Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      have hArs : (A r s : ℚ) = G.adjMatrix ℚ r s := by
        have := congrFun (congrFun (adjMatrix_int_map_rat G) r) s; simpa [A] using this
      rw [hArs, ← hQ1_eq r j0, ← hQ1_eq s j0]; ring
    rw [hL, ← Matrix.mul_assoc, hEntry, mul_zero, Int.cast_zero]
  have hp_dvd_uη : (p : ℤ) ∣ dotProduct u η := by
    have h0 := huAu
    rw [hAu_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, huu] at h0
    simp only [smul_eq_mul] at h0
    have hp2_l2 : (p : ℤ) ^ 2 ∣ (l : ℤ) ^ 2 := pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hpl) 2
    obtain ⟨c, hc⟩ := hp2_l2
    have hpeq : (p : ℤ) * ((p : ℤ) * (lam * c) + dotProduct u η) = 0 := by
      calc
        (p : ℤ) * ((p : ℤ) * (lam * c) + dotProduct u η)
          = lam * ((p : ℤ) ^ 2 * c) + (p : ℤ) * dotProduct u η := by ring
        _ = lam * (l : ℤ) ^ 2 + (p : ℤ) * dotProduct u η := by rw [← hc]
        _ = 0 := h0
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hzero := (mul_eq_zero.mp hpeq).resolve_left hp_ne
    refine ⟨-(lam * c), by linarith⟩
  have hv_eta : dotProduct v (fun i => (η i : ZMod p)) = 0 := by
    have h1 : dotProduct v (fun i => (η i : ZMod p)) = ((dotProduct u η : ℤ) : ZMod p) := by
      simp [dotProduct, v]
    rw [h1]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_dvd_uη
  have hvv : dotProduct v v = 0 := by
    have h1 : dotProduct v v = ((dotProduct u u : ℤ) : ZMod p) := by simp [dotProduct, v]
    rw [h1, huu]
    have hp_l2 : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow (Int.ofNat_dvd.mpr hpl) (by decide)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_l2
  -- range Wp = {x | dotProduct v x = 0}, so v ∈ range Wp
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x => dotProduct v x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hrange_le_kerφ : LinearMap.range Wp.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    change dotProduct v (Wp.mulVec x) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hv0 : Wp.transpose.mulVec v = 0 := hv_kerT
    rw [hv0, zero_dotProduct]
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hex_i : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne (funext h0)
    obtain ⟨i, hi⟩ := hex_i
    refine ⟨Pi.single i ((v i)⁻¹ * y), ?_⟩
    change dotProduct v (Pi.single i ((v i)⁻¹ * y)) = y
    simp [dotProduct_single, ← mul_assoc, mul_inv_cancel₀ hi]
  have hkerφ_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  have hrange_eq_kerφ : LinearMap.range Wp.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_le hrange_le_kerφ (by rw [hkerφ_dim, hrank_eq])
  have hv_in_span : v ∈ Submodule.span (ZMod p)
      (Set.range (fun j : Fin (n - 1) => (Ap ^ j.val).mulVec (fun _ => 1))) := by
    rw [hspan_nm1, hrange_eq_kerφ]
    exact hvv
  -- Express v = (aeval Ap f) *ᵥ e_p with deg f < n - 1
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_in_span
  obtain ⟨fc, hfc⟩ := hv_in_span
  let fpoly : Polynomial (ZMod p) := ∑ k : Fin (n - 1), Polynomial.C (fc k) * Polynomial.X ^ k.val
  have hfpoly_aeval : (Polynomial.aeval Ap fpoly).mulVec (fun _ => 1) = v := by
    rw [← hfc]
    simp only [fpoly, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.sum_mulVec, Matrix.smul_mulVec]
  -- Express A_p^(n-1) *ᵥ e_p in span {0..n-2}, giving monic gpoly of degree n - 1
  have hlast_in_span : (Ap ^ (n - 1)).mulVec (fun _ => 1) ∈ Submodule.span (ZMod p)
      (Set.range (fun j : Fin (n - 1) => (Ap ^ j.val).mulVec (fun _ => 1))) := by
    rw [hspan_nm1, range_mulVecLin_eq_span_cols]
    refine Submodule.subset_span ⟨⟨n - 1, by omega⟩, ?_⟩
    exact hWp_col ⟨n - 1, by omega⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hlast_in_span
  obtain ⟨gc, hgc⟩ := hlast_in_span
  let gpoly : Polynomial (ZMod p) :=
    Polynomial.X ^ (n - 1) - ∑ k : Fin (n - 1), Polynomial.C (gc k) * Polynomial.X ^ k.val
  have hgpoly_aeval : (Polynomial.aeval Ap gpoly).mulVec (fun _ => 1) = 0 := by
    simp only [gpoly, map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, hgc, sub_self]
  -- (X - C lamP) * fpoly = C c * gpoly with c ≠ 0
  have hfpoly_deg : ∀ m : ℕ, n - 1 ≤ m → fpoly.coeff m = 0 := by
    intro m hm
    simp only [fpoly, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro k _
    have hne : m ≠ k.val := by omega
    simp [hne]
  have hprod_deg : ∀ m : ℕ, n ≤ m → ((Polynomial.X - Polynomial.C lamP) * fpoly).coeff m = 0 := by
    intro m hm
    cases m with
    | zero => omega
    | succ m' =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hfpoly_deg m' (by omega), hfpoly_deg (m' + 1) (by omega), mul_zero, sub_zero]
  have hgpoly_coeff_top : gpoly.coeff (n - 1) = 1 := by
    simp only [gpoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      poly_finset_sum_coeff, Polynomial.coeff_C_mul]
    have h0 : ∑ k : Fin (n - 1), gc k * (if n - 1 = k.val then (1 : ZMod p) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : n - 1 ≠ k.val := by omega
      simp [hne]
    rw [h0, sub_zero]
  have hgpoly_coeff_hi : ∀ m : ℕ, n ≤ m → gpoly.coeff m = 0 := by
    intro m hm
    simp only [gpoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      poly_finset_sum_coeff, Polynomial.coeff_C_mul]
    have hne1 : m ≠ n - 1 := by omega
    rw [if_neg hne1, zero_sub]
    have h0 : ∑ k : Fin (n - 1), gc k * (if m = k.val then (1 : ZMod p) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : m ≠ k.val := by omega
      simp [hne]
    rw [h0, neg_zero]
  let c : ZMod p := ((Polynomial.X - Polynomial.C lamP) * fpoly).coeff (n - 1)
  let hrem : Polynomial (ZMod p) := (Polynomial.X - Polynomial.C lamP) * fpoly - Polynomial.C c * gpoly
  have hhrem_hi : ∀ m : ℕ, n - 1 ≤ m → hrem.coeff m = 0 := by
    intro m hm
    simp only [hrem, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hmeq : m = n - 1
    · subst hmeq; rw [hgpoly_coeff_top, mul_one]; exact sub_self _
    · have hge : n ≤ m := by omega
      rw [hprod_deg m hge, hgpoly_coeff_hi m hge, mul_zero, sub_zero]
  have hhrem_eq : hrem = ∑ k : Fin (n - 1), Polynomial.C (hrem.coeff k.val) * Polynomial.X ^ k.val := by
    ext m
    rw [poly_finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hm : m < n - 1
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro k _ hk
        have hne : m ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [hhrem_hi m (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hne : m ≠ k.val := by omega
      simp [hne]
  have hhrem_aeval : (Polynomial.aeval Ap hrem).mulVec (fun _ => 1) = 0 := by
    simp only [hrem, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hfpoly_aeval, hgpoly_aeval, smul_zero, sub_zero]
    rw [hApv, Matrix.one_mulVec, sub_self]
  have hhrem_zero : hrem = 0 := by
    rw [hhrem_eq] at hhrem_aeval
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.sum_mulVec, Matrix.smul_mulVec] at hhrem_aeval
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli_nm1 (fun k : Fin (n - 1) => hrem.coeff k.val) hhrem_aeval
    rw [hhrem_eq]
    apply Finset.sum_eq_zero
    intro k _
    rw [hcoeff0 k, map_zero, zero_mul]
  have hrel_mod : (Polynomial.X - Polynomial.C lamP) * fpoly = Polynomial.C c * gpoly :=
    sub_eq_zero.mp hhrem_zero
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, zero_mul] at hrel_mod
    rcases mul_eq_zero.mp hrel_mod with hX | hf0
    · have h1 := congrArg (fun P : Polynomial (ZMod p) => P.coeff 1) hX
      simp at h1
    · rw [hf0, map_zero, Matrix.zero_mulVec] at hfpoly_aeval
      exact hv_ne hfpoly_aeval.symm
  -- Scale fpoly by c⁻¹ so (X - C lamP) * f' = gpoly
  let f'c : Fin (n - 1) → ZMod p := fun k => c⁻¹ * fc k
  let f'poly : Polynomial (ZMod p) := ∑ k : Fin (n - 1), Polynomial.C (f'c k) * Polynomial.X ^ k.val
  have hf'_eq : f'poly = Polynomial.C c⁻¹ * fpoly := by
    simp only [f'poly, fpoly, f'c, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, ← map_mul]
  have hf'_rel : (Polynomial.X - Polynomial.C lamP) * f'poly = gpoly := by
    rw [hf'_eq, mul_left_comm, hrel_mod, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
  have hf'_aeval : (Polynomial.aeval Ap f'poly).mulVec (fun _ => 1) = c⁻¹ • v := by
    rw [hf'_eq, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hfpoly_aeval]
  -- Lift f'poly and gpoly to ℤ[X]
  let F : Polynomial ℤ := ∑ k : Fin (n - 1), Polynomial.C ((f'c k).val : ℤ) * Polynomial.X ^ k.val
  let Gpoly : Polynomial ℤ :=
    Polynomial.X ^ (n - 1) - ∑ k : Fin (n - 1), Polynomial.C ((gc k).val : ℤ) * Polynomial.X ^ k.val
  have hF_map : F.map (Int.castRingHom (ZMod p)) = f'poly := by
    simp only [F, f'poly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hG_map : Gpoly.map (Int.castRingHom (ZMod p)) = gpoly := by
    simp only [Gpoly, gpoly, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  let Rpoly : Polynomial ℤ := (Polynomial.X - Polynomial.C lam) * F - Gpoly
  have hR_map : Rpoly.map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [Rpoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Int.coe_castRingHom, hlam_cast, hF_map, hG_map, hf'_rel, sub_self]
  have hR_dvd : ∀ m : ℕ, (p : ℤ) ∣ Rpoly.coeff m := by
    intro m
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrArg (fun P : Polynomial (ZMod p) => P.coeff m) hR_map
    simpa [Polynomial.coeff_map] using this
  let Hpoly : Polynomial ℤ :=
    ∑ m ∈ Rpoly.support, Polynomial.C (Rpoly.coeff m / (p : ℤ)) * Polynomial.X ^ m
  have hR_eq_pH : Rpoly = Polynomial.C (p : ℤ) * Hpoly := by
    ext m
    simp only [Hpoly, Finset.mul_sum, poly_finset_sum_coeff, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hm : m ∈ Rpoly.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, mul_one]
        exact (Int.mul_ediv_cancel' (hR_dvd m)).symm
      · intro k _ hkm; simp [Ne.symm hkm]
      · intro hnot; exact absurd hm hnot
    · have h0 : Rpoly.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hne : m ≠ k := fun h => hm (h ▸ hk)
      simp [hne]
  have hpoly_int : (Polynomial.X - Polynomial.C lam) * F = Gpoly + Polynomial.C (p : ℤ) * Hpoly := by
    have : Rpoly + Gpoly = (Polynomial.X - Polynomial.C lam) * F := sub_add_cancel _ _
    rw [← this, hR_eq_pH, add_comm]
  -- Define integer vectors v_tilde, z and relate to u, det W
  let vTilde : Fin n → ℤ := (Polynomial.aeval A F).mulVec (fun _ => 1)
  have hAe_map : ∀ (P : Polynomial ℤ),
      (fun i => ((Polynomial.aeval A P).mulVec (fun _ => 1) i : ZMod p)) =
      (Polynomial.aeval Ap (P.map (Int.castRingHom (ZMod p)))).mulVec (fun _ => 1) := by
    intro P
    have hmat : (Polynomial.aeval A P).map (Int.castRingHom (ZMod p)) =
        Polynomial.aeval Ap (P.map (Int.castRingHom (ZMod p))) := by
      have hhom : ((Int.castRingHom (ZMod p)).mapMatrix (Polynomial.aeval A P)) =
          Polynomial.aeval Ap (P.map (Int.castRingHom (ZMod p))) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp := Polynomial.hom_eval₂ P (algebraMap ℤ (Matrix (Fin n) (Fin n) ℤ))
          ((Int.castRingHom (ZMod p)).mapMatrix) A
        rw [hcomp]
        congr 1
        apply RingHom.ext
        intro x
        ext i j
        by_cases h : i = j <;> simp [h]
      simpa [RingHom.mapMatrix_apply] using hhom
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Int.cast_sum]
    congr 1; ext j
    have := congrFun (congrFun hmat i) j
    simpa using this
  have hG_dvd : ∀ i : Fin n, (p : ℤ) ∣ ((Polynomial.aeval A Gpoly).mulVec (fun _ => 1)) i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := congrFun (hAe_map Gpoly) i
    rw [hG_map, hgpoly_aeval] at h1
    exact h1
  let z : Fin n → ℤ := fun i => ((Polynomial.aeval A Gpoly).mulVec (fun _ => 1)) i / (p : ℤ)
  have hpz : (Polynomial.aeval A Gpoly).mulVec (fun _ => 1) = (p : ℤ) • z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, z]
    exact (Int.mul_ediv_cancel' (hG_dvd i)).symm
  -- det W = p * det W' where W' replaces last column of W with z
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let W' : Matrix (Fin n) (Fin n) ℤ := W.updateCol lastIdx z
  have hdetW_eq : W.det = (p : ℤ) * W'.det := by
    let coeffVec : Fin n → ℤ := fun k =>
      if h : k.val < n - 1 then -((gc ⟨k.val, h⟩).val : ℤ) else 1
    have hcol_pz : (p : ℤ) • z = fun i => ∑ k : Fin n, coeffVec k • W i k := by
      rw [← hpz]
      simp only [Gpoly, map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
      have hlast : coeffVec lastIdx * W i lastIdx = ((A ^ (n - 1)).mulVec (fun _ => 1)) i := by
        simp [coeffVec, W, walkMatrix, lastIdx, A]
      rw [hlast, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_nbij (fun k : Fin (n - 1) => (⟨k.val, by omega⟩ : Fin n))
      · intro k _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq; have := congrArg Fin.val heq; dsimp [lastIdx] at this; omega
      · intro k1 _ k2 _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      · intro k hk
        have hne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
        have hlt : k.val < n - 1 := by
          have : k.val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _
        simp [coeffVec, k.isLt, W, walkMatrix, A]
    have hupd1 : W.updateCol lastIdx ((p : ℤ) • z) = W'.updateCol lastIdx ((p : ℤ) • z) := by
      ext i j; by_cases h : j = lastIdx <;> simp [W', h]
    have hW'_self : W'.updateCol lastIdx z = W' := by
      ext i j; by_cases h : j = lastIdx <;> simp [W', h]
    have h1 : (W.updateCol lastIdx ((p : ℤ) • z)).det = W.det := by
      rw [hcol_pz, Matrix.det_updateCol_sum]
      have hnot : ¬ lastIdx.val < n - 1 := by simp [lastIdx]
      simp [coeffVec, hnot]
    rw [← h1, hupd1, Matrix.det_updateCol_smul, hW'_self]
  -- Lift c to cInt : ℤ; show cInt • vTilde = u + p • w
  let cInt : ℤ := c.val
  have hcInt_cast : (cInt : ZMod p) = c := by simp [cInt]
  have hcw_dvd : ∀ i : Fin n, (p : ℤ) ∣ (cInt • vTilde - u) i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hvT : (vTilde i : ZMod p) = c⁻¹ * v i := by
      have := congrFun (hAe_map F) i
      rw [hF_map, hf'_aeval] at this
      simpa [vTilde] using this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
      hcInt_cast, hvT, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    exact sub_self _
  let w : Fin n → ℤ := fun i => (cInt • vTilde - u) i / (p : ℤ)
  have hcvT_eq : cInt • vTilde = u + (p : ℤ) • w := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
    have hd := Int.mul_ediv_cancel' (hcw_dvd i)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd
    linarith
  -- Cancel p from (A - lam • 1) *ᵥ (cInt • vTilde)
  have hpoly_vec : (A - lam • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec vTilde =
      (p : ℤ) • z + (p : ℤ) • ((Polynomial.aeval A Hpoly).mulVec (fun _ => 1)) := by
    have h1 := congrArg (fun P => (Polynomial.aeval A P).mulVec (fun _ => 1)) hpoly_int
    simp only [map_mul, map_sub, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec] at h1
    simpa [vTilde, hpz] using h1
  have hcancel_p : cInt • z + cInt • ((Polynomial.aeval A Hpoly).mulVec (fun _ => 1)) =
      η + (A - lam • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec w := by
    have hL : (p : ℤ) • (cInt • z + cInt • ((Polynomial.aeval A Hpoly).mulVec (fun _ => 1))) =
        (A - lam • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec (cInt • vTilde) := by
      rw [Matrix.mulVec_smul, hpoly_vec, smul_add, smul_comm (p : ℤ) cInt, smul_comm (p : ℤ) cInt,
        ← smul_add]
    have hR : (A - lam • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec (cInt • vTilde) =
        (p : ℤ) • (η + (A - lam • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec w) := by
      rw [hcvT_eq, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
      congr 1
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu_eq, add_sub_cancel_left]
    have heq := hL.trans hR
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hp_ne hi
  -- Dot with v mod p to show dotProduct v (z mod p) = 0
  have hv_Hpoly : dotProduct v ((Polynomial.aeval Ap (Hpoly.map (Int.castRingHom (ZMod p)))).mulVec (fun _ => 1)) = 0 := by
    have hAp_symm : Ap.transpose = Ap := by
      ext i j
      have := congrFun (congrFun (G.isSymm_adjMatrix (α := ℤ)) i) j
      simpa [Ap, A] using congrArg (Int.castRingHom (ZMod p)) this
    have hv_pow : ∀ k : ℕ, (Ap ^ k).mulVec v = lamP ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hApv, smul_smul, pow_succ]
    have hv_pow_symm : ∀ k : ℕ, (Ap ^ k).transpose = Ap ^ k := symm_pow_transpose Ap hAp_symm
    have hv_e : dotProduct v (fun _ => (1 : ZMod p)) = 0 := by
      have h0 : (Wp.transpose.mulVec v) ⟨0, hn⟩ = 0 := congrFun hv_kerT ⟨0, hn⟩
      have hcol0 : ∀ i : Fin n, Wp i ⟨0, hn⟩ = 1 := fun i => by
        simpa [pow_zero] using congrFun (hWp_col ⟨0, hn⟩) i
      change ∑ i : Fin n, Wp i ⟨0, hn⟩ * v i = 0 at h0
      simpa [dotProduct, hcol0] using h0
    have hv_mon : ∀ k : ℕ, dotProduct v ((Ap ^ k).mulVec (fun _ => 1)) = 0 := by
      intro k
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv_pow_symm, hv_pow,
        smul_dotProduct, hv_e, smul_zero]
    let Qp := Hpoly.map (Int.castRingHom (ZMod p))
    change dotProduct v ((Polynomial.aeval Ap Qp).mulVec (fun _ => 1)) = 0
    refine Polynomial.induction_on' Qp ?_ ?_
    · intro P1 P2 h1 h2
      rw [map_add, Matrix.add_mulVec, dotProduct_add, h1, h2, add_zero]
    · intro k a
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec, dotProduct_smul, hv_mon k, smul_zero]
  have hv_Aw : dotProduct v ((Ap - lamP • (1 : Matrix (Fin n) (Fin n) (ZMod p))).mulVec (fun i => (w i : ZMod p))) = 0 := by
    have hAp_symm : Ap.transpose = Ap := by
      ext i j
      have := congrFun (congrFun (G.isSymm_adjMatrix (α := ℤ)) i) j
      simpa [Ap, A] using congrArg (Int.castRingHom (ZMod p)) this
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_sub, hAp_symm, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mulVec, hApv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, zero_dotProduct]
  have hv_z : dotProduct v (fun i => (z i : ZMod p)) = 0 := by
    have hmod : c • (fun i => (z i : ZMod p)) +
        c • ((Polynomial.aeval Ap (Hpoly.map (Int.castRingHom (ZMod p)))).mulVec (fun _ => 1)) =
        (fun i => (η i : ZMod p)) +
        (Ap - lamP • (1 : Matrix (Fin n) (Fin n) (ZMod p))).mulVec (fun i => (w i : ZMod p)) := by
      ext i
      have hi := congrArg (Int.castRingHom (ZMod p)) (congrFun hcancel_p i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.coe_castRingHom,
        Int.cast_add, Int.cast_mul, hcInt_cast] at hi ⊢
      have hH := congrFun (hAe_map Hpoly) i
      have hAw : (((A - lam • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec w i : ℤ) : ZMod p) =
          ((Ap - lamP • (1 : Matrix (Fin n) (Fin n) (ZMod p))).mulVec (fun r => (w r : ZMod p))) i := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, hlam_cast]
        congr 1
        simp [Ap, Matrix.mulVec, dotProduct]
      rw [hH, hAw] at hi
      exact hi
    have hdot := congrArg (dotProduct v) hmod
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add,
      hv_Hpoly, smul_zero, add_zero, hv_eta, hv_Aw, add_zero] at hdot
    simp only [smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hc_ne
  -- Show (W'p)ᵀ *ᵥ v = 0 ⇒ p ∣ det W' ⇒ p^2 ∣ det W, contradiction
  let W'p : Matrix (Fin n) (Fin n) (ZMod p) := W'.map (Int.castRingHom (ZMod p))
  have hv_kerW'T : W'p.transpose.mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    by_cases hj : j = lastIdx
    · subst hj
      have hcol : ∀ i : Fin n, W'p i lastIdx = (z i : ZMod p) := fun i => by
        simp [W'p, W', Matrix.updateCol_self]
      simpa [dotProduct, hcol, mul_comm] using hv_z
    · have hcol : ∀ i : Fin n, W'p i j = Wp i j := fun i => by
        simp [W'p, Wp, W', Matrix.updateCol_ne hj]
      have h0 : (Wp.transpose.mulVec v) j = 0 := congrFun hv_kerT j
      change ∑ i : Fin n, Wp i j * v i = 0 at h0
      simpa [hcol] using h0
  have hdetW'p : W'p.det = 0 := by
    rw [← Matrix.det_transpose]
    exact (Matrix.exists_mulVec_eq_zero_iff (M := W'p.transpose)).mp ⟨v, hv_ne, hv_kerW'T⟩
  have hp_dvd_W' : (p : ℤ) ∣ W'.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := RingHom.map_det (Int.castRingHom (ZMod p)) W'
    change (W'.det : ZMod p) = W'p.det at h
    rw [h, hdetW'p]
  have hp2_dvd_W : (p : ℤ) ^ 2 ∣ W.det := by
    rw [hdetW_eq, sq]
    exact mul_dvd_mul_left (p : ℤ) hp_dvd_W'
  exact hp2_not_dvd_det hp2_dvd_W

/- Part 6: Assemble main theorem Audit.A1681.claim_1 -/

theorem solution : Audit.A1681.claim_1 := by
  intro n hn G instG hF H hcos
  let : DecidableRel H.Adj := Classical.decRel H.Adj
  let : DecidableRel Gᶜ.Adj := Classical.decRel Gᶜ.Adj
  let : DecidableRel Hᶜ.Adj := Classical.decRel Hᶜ.Adj
  have hcos' : isGenCospectral G H := by
    have heq : instG = Classical.decRel G.Adj := Subsingleton.elim _ _
    subst heq
    exact hcos
  obtain ⟨Q, hQQT, hQTQ, hQone, hconj, hWTQ⟩ :=
    exists_rational_orthogonal_Q hn G H hF.1 hcos'
  obtain ⟨l, hl, hl_dvd⟩ := exists_level_dvd_det G H hF.1 Q hWTQ
  have hl_eq_one : l = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd hne1
    by_cases hp2 : p = 2
    · subst hp2
      exact not_two_dvd_level hn G H hF Q l hQTQ hconj hWTQ hl hpl
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      exact not_odd_prime_dvd_level hn G H hF Q l p hp hp_gt2 hQQT hQTQ hconj hWTQ hl hl_dvd hpl
  rw [hl_eq_one] at hl
  exact iso_of_level_one G H Q hQQT hQTQ hQone hconj hl

end Sub.S6224
