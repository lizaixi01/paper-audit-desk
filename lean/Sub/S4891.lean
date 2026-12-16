import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Audit.A4849
import Audit.A4849s4
import Mathlib.LinearAlgebra.Eigenspace.Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4891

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
      Audit.A4849s4.kth G a k := by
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

open Audit.A4849s4
theorem convert_k {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (e : G ≃g H) (a : ℝ)
    (k : Fin (Fintype.card V)) (i : Fin n) (hi : k.val = i.val) :
    lambdaKG G a k = kth H a i := by
  rw [lambda_reindex e a k, ← kth_eq H a i]
  exact congrArg (lambdaKG H a) (Fin.ext hi)



open Audit.A4849

theorem eigenSet_eq_range_lambdaK {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    eigenSet M = Set.range (lambdaK M hM) := by
  have hs : eigenSet M = spectrum ℝ M := by
    rw [← Matrix.spectrum_toLin' M]
    ext μ
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · rintro ⟨x, hx, h⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (x := x) ⟨Module.End.mem_eigenspace_iff.mpr h, hx⟩
    · intro h
      obtain ⟨x, hx⟩ := h.exists_hasEigenvector
      exact ⟨x, hx.2, hx.apply_eq_smul⟩
  rw [hs, hM.spectrum_real_eq_range_eigenvalues, funext (lambdaK_eq_eigenvalues₀ M hM)]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact e.symm.surjective.range_comp hM.eigenvalues₀

theorem extremes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    lambdaMaxG G a = sSup (Set.range (lambdaKG G a)) ∧
    lambdaMinG G a = sInf (Set.range (lambdaKG G a)) := by
  have h := eigenSet_eq_range_lambdaK (aMatrix G a) (aMatrix_isHermitian G a)
  exact ⟨congrArg sSup h, congrArg sInf h⟩

open Audit.A4849 Audit.A4849s4

theorem range_transport {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (e : G ≃g H) (a : ℝ) :
    Set.range (lambdaKG G a) = Set.range (kth H a) := by
  have hc := (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin n)
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨Fin.cast hc k, (convert_k e a k (Fin.cast hc k) rfl).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.cast hc.symm i, convert_k e a (Fin.cast hc.symm i) i rfl⟩

theorem endpoints {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (e : G ≃g H) (a : ℝ) :
    lambdaMaxG G a = kth H a 0 ∧ lambdaMinG G a = kth H a (Fin.rev 0) := by
  have hmono : Antitone (kth H a) := by
    intro i j hij
    rw [← kth_eq H a i, ← kth_eq H a j]
    unfold lambdaKG
    rw [lambdaK_eq_eigenvalues₀, lambdaK_eq_eigenvalues₀]
    exact (aMatrix_isHermitian H a).eigenvalues₀_antitone (show
      Fin.cast (Fintype.card_fin n).symm i ≤ Fin.cast (Fintype.card_fin n).symm j from hij)
  have hi : IsGreatest (Set.range (kth H a)) (kth H a 0) := by
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hmono (Fin.zero_le i)
  have lo : IsLeast (Set.range (kth H a)) (kth H a (Fin.rev 0)) := by
    refine ⟨⟨Fin.rev 0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hmono (Fin.le_rev_iff.mpr (Fin.zero_le _))
  rw [(extremes G a).1, (extremes G a).2, range_transport e, hi.csSup_eq, lo.csInf_eq]
  exact ⟨rfl, rfl⟩

universe u

theorem solution : Audit.A4849.claim_4.{u} ↔ Audit.A4849s4.claim_1 := by
  classical
  constructor
  · intro h n nz H inst
    let f : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G := H.comap f
    let : DecidableRel G.Adj := Classical.decRel _
    let e : G ≃g H := SimpleGraph.Iso.comap f H
    obtain ⟨hl,hu,hd⟩ := h _ inferInstance inferInstance G inferInstance
    refine ⟨?_, ?_, ?_⟩
    · intro i
      let k := Fin.cast ((Fintype.card_congr f).trans (Fintype.card_fin n)).symm i
      have he : (fun a => lambdaKG G a k) = (fun a => kth H a i) :=
        funext fun a => convert_k e a k i rfl
      rw [← he]
      exact hl k
    · rw [← show (fun a => lambdaMaxG G a) = (fun a => kth H a 0) from
        funext fun a => (endpoints e a).1]
      exact hu
    · rw [← show (fun a => lambdaMinG G a) = (fun a => kth H a (Fin.rev 0)) from
        funext fun a => (endpoints e a).2]
      exact hd
  · intro h V F D G R
    let : Fintype V := F
    let : DecidableEq V := D
    let : DecidableRel G.Adj := R
    by_cases hz : Fintype.card V = 0
    · have hem : ∀ a : ℝ, Set.range (lambdaKG G a) = ∅ := by
        intro a
        ext x
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, _⟩
        exact (Nat.not_lt_zero _ (lt_of_lt_of_eq k.isLt hz))
      refine ⟨fun k => (Nat.not_lt_zero _ (lt_of_lt_of_eq k.isLt hz)).elim, ?_, ?_⟩
      · have he : (fun a => lambdaMaxG G a) = fun _ : ℝ => sSup (∅ : Set ℝ) := by
          funext a
          rw [(extremes G a).1, hem]
        rw [he]
        exact convexOn_const _ (convex_Icc _ _)
      · have he : (fun a => lambdaMinG G a) = fun _ : ℝ => sInf (∅ : Set ℝ) := by
          funext a
          rw [(extremes G a).2, hem]
        rw [he]
        exact concaveOn_const _ (convex_Icc _ _)
    let : NeZero (Fintype.card V) := ⟨hz⟩
    let f := Fintype.equivFin V
    let H := G.comap f.symm
    let : DecidableRel H.Adj := Classical.decRel _
    let e : G ≃g H := (SimpleGraph.Iso.comap f.symm G).symm
    obtain ⟨hl,hu,hd⟩ := h _ H
    refine ⟨?_, ?_, ?_⟩
    · intro k
      rw [show (fun a => lambdaKG G a k) = (fun a => kth H a k) from
        funext fun a => convert_k e a k k rfl]
      exact hl k
    · rw [show (fun a => lambdaMaxG G a) = (fun a => kth H a 0) from
        funext fun a => (endpoints e a).1]
      exact hu
    · rw [show (fun a => lambdaMinG G a) = (fun a => kth H a (Fin.rev 0)) from
        funext fun a => (endpoints e a).2]
      exact hd

end Sub.S4891
