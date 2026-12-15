import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s7

noncomputable def adjMat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

noncomputable def cardDeg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun u => G.Adj v u).card

noncomputable def degMat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v => if u = v then (cardDeg G u : ℝ) else 0

noncomputable def aAlphaMat {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  α • degMat G + (1 - α) • adjMat G

noncomputable def specMat {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Multiset ℝ :=
  if h : M.IsHermitian then Finset.univ.val.map (fun i => h.eigenvalues i) else 0

noncomputable def tkMat (α : ℝ) (d k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      if i.val = 0 then α
      else if i.val + 1 = k then α * (d : ℝ)
      else α * ((d : ℝ) + 1)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 - α) * Real.sqrt (d : ℝ)
    else 0

noncomputable def tMat (α : ℝ) (d k j : ℕ) (hj : j ≤ k) : Matrix (Fin j) (Fin j) ℝ :=
  (tkMat α d k).submatrix (Fin.castLE hj) (Fin.castLE hj)

noncomputable def wtMat (d k s : ℕ) : ℕ :=
  if s < k then d ^ (k - s - 1) * (d - 1) else 1

noncomputable def scaleSpec (m : ℕ) (S : Multiset ℝ) : Multiset ℝ :=
  S.bind fun x => Multiset.replicate m x

noncomputable def isBethe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ) (root : V) : Prop :=
  ∃ lev : V → ℕ,
    lev root = 0 ∧
    (∀ v, lev v < k) ∧
    (∀ v u, G.Adj v u → lev u = lev v + 1 ∨ lev v = lev u + 1) ∧
    cardDeg G root = d ∧
    (∀ v, 0 < lev v → lev v + 1 < k → cardDeg G v = d + 1) ∧
    (∀ v, lev v + 1 = k → cardDeg G v = 1) ∧
    G.IsTree

noncomputable def claim_1 : Prop :=
  ∀ (α : ℝ) (d k : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V),
    0 ≤ α → α < 1 →
    isBethe G d k root →
    (specMat (aAlphaMat α G) =
      ∑ i : Fin k, scaleSpec (wtMat d k (i.val + 1))
        (specMat (tMat α d k (i.val + 1) (Nat.succ_le_of_lt i.isLt)))) ∧
    (∀ (i : Fin k) (lam : ℝ),
      lam ∈ specMat (tMat α d k (i.val + 1) (Nat.succ_le_of_lt i.isLt)) →
      Multiset.count lam (specMat (aAlphaMat α G)) =
        ∑ t : Fin k, wtMat d k (t.val + 1) *
          Multiset.count lam
            (specMat (tMat α d k (t.val + 1) (Nat.succ_le_of_lt t.isLt)))) ∧
    (∃ L : ℝ,
      L ∈ specMat (tkMat α d k) ∧
      (∀ x ∈ specMat (tkMat α d k), x ≤ L) ∧
      L ∈ specMat (aAlphaMat α G) ∧
      (∀ x ∈ specMat (aAlphaMat α G), x ≤ L))

end Audit.A2192s7
