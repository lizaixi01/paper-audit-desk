import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Audit.A4849
import Audit.A4849s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4885

open Audit.A4849

theorem eigenList_eq_ofFn {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    eigenList M hM = List.ofFn hM.eigenvalues₀ := by
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hM.roots_charpoly_eq_eigenvalues]
  simp only [eigenList, Multiset.map_map, Function.comp_def, RCLike.ofReal_re]

theorem lambdaK_eq_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    lambdaK M hM i = hM.eigenvalues₀ i := by
  unfold lambdaK
  simp only [List.get_eq_getElem, eigenList_eq_ofFn, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp
  have hc {m n : ℕ} (e : m = n) (j : Fin m) :
      (cast (congrArg Fin e) j).val = j.val := by
    subst n
    rfl
  exact hc (eigenList_length M hM).symm i

theorem kth_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (k : Fin n) :
    Audit.A4849.lambdaKG G a (Fin.cast (Fintype.card_fin n).symm k) =
      Audit.A4849s8.kth G a k := by
  exact lambdaK_eq_eigenvalues₀ (aMatrix G a) (aMatrix_isHermitian G a) _

open Audit.A4849

theorem same_rank_get {n m : ℕ} (l r : List ℝ) (hl : l.length = n)
    (hr : r.length = m) (h : n = m) (k : Fin n) (he : l = r) :
    l.get (by rw [hl]; exact k) = r.get (by rw [hr]; exact Fin.cast h k) := by
  subst r
  subst n
  subst m
  rfl

theorem lambda_reindex {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (a : ℝ)
    (k : Fin (Fintype.card V)) :
    Audit.A4849.lambdaKG G a k =
      Audit.A4849.lambdaKG H a (Fin.cast (Fintype.card_congr e.toEquiv) k) := by
  have hre : Matrix.reindex e.toEquiv.symm e.toEquiv.symm (aMatrix H a) = aMatrix G a := by
    ext i j
    change aMatrix H a (e i) (e j) = aMatrix G a i j
    simp [aMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply, e.injective.eq_iff,
      e.map_adj_iff, e.degree_eq]
  have hcp : (aMatrix G a).charpoly = (aMatrix H a).charpoly :=
    (congrArg Matrix.charpoly hre.symm).trans (Matrix.charpoly_reindex _ _)
  have hev : Finset.univ.val.map (aMatrix_isHermitian G a).eigenvalues =
      Finset.univ.val.map (aMatrix_isHermitian H a).eigenvalues := by
    have hr := congrArg Polynomial.roots hcp
    rw [(aMatrix_isHermitian G a).roots_charpoly_eq_eigenvalues,
        (aMatrix_isHermitian H a).roots_charpoly_eq_eigenvalues] at hr
    exact hr
  unfold lambdaKG lambdaK
  apply same_rank_get _ _ (eigenList_length _ _) (eigenList_length _ _)
  unfold eigenList
  rw [hev]

open Audit.A4849 Audit.A4849s8

theorem adjacency_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    lambdaKAdj G k = lambdaKG G 0 k := by
  have hm : aMatrix G 0 = G.adjMatrix ℝ := by simp [aMatrix]
  unfold lambdaKAdj lambdaKG
  exact (show ∀ (M N : Matrix V V ℝ) (h : M = N) (p : M.IsHermitian) (q : N.IsHermitian),
    lambdaK M p k = lambdaK N q k from by
      intro M N h p q
      subst N
      rfl) _ _ hm.symm _ _

theorem convert_k {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (e : G ≃g H) (a : ℝ)
    (k : Fin (Fintype.card V)) (i : Fin n) (hi : k.val = i.val) :
    lambdaKG G a k = kth H a i := by
  rw [lambda_reindex e a k, ← kth_eq H a i]
  exact congrArg (lambdaKG H a) (Fin.ext hi)

universe u

theorem solution : Audit.A4849.claim_8.{u} ↔ Audit.A4849s8.claim_1 := by
  classical
  constructor
  · intro h n H inst a ha hb i
    let f : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G := H.comap f
    let : DecidableRel G.Adj := Classical.decRel _
    let e : G ≃g H := SimpleGraph.Iso.comap f H
    let k := Fin.cast ((Fintype.card_congr f).trans (Fintype.card_fin n)).symm i
    have hx := h _ inferInstance inferInstance G inferInstance a ha hb k
    rw [adjacency_zero, convert_k e 0 k i rfl, convert_k e a k i rfl,
      e.minDegree_eq, e.maxDegree_eq] at hx
    exact hx
  · intro h V F D G R a ha hb k
    let : Fintype V := F
    let : DecidableEq V := D
    let : DecidableRel G.Adj := R
    let f := Fintype.equivFin V
    let H := G.comap f.symm
    let : DecidableRel H.Adj := Classical.decRel _
    let e : G ≃g H := (SimpleGraph.Iso.comap f.symm G).symm
    rw [adjacency_zero, convert_k e 0 k k rfl, convert_k e a k k rfl,
      e.minDegree_eq, e.maxDegree_eq]
    exact h _ H a ha hb k

end Sub.S4885
