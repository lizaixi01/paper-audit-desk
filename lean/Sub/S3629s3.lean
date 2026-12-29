import Mathlib
import Audit.A3629
import Audit.A3629s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3629s3

open Audit.A3629
open Audit.A3629s3 hiding IsLoopyLaplacian IsStrictlyLoopyLaplacian IsLooplessLaplacian kronRed
open Matrix Quiver

theorem irrBridge {n : ℕ} (hn : 2 ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsIrreducibleLaplacian Q ↔ IsIrreducibleLoopyLaplacian Q := by
  letI : Quiver (Fin n) := (adjOfLoopy Q).toQuiver
  have back {i j : Fin n} (hs : Q.IsSymm) (p : Quiver.Path i j) :
      Relation.ReflTransGen (graphOf Q).Adj i j := by
    induction p with
    | nil => exact .refl
    | @cons u v p e ih =>
      by_cases h : u = v
      · subst v; exact ih
      · have he : 0 < adjOfLoopy Q u v := e.down
        have hq : Q u v < 0 := by simpa [adjOfLoopy, h] using he
        exact ih.tail ⟨h,hq,by rwa [hs.apply u v]⟩
  constructor
  · rintro ⟨hl,hg⟩
    refine ⟨hl,fun i j => ?_,?_⟩
    · by_cases he : i = j
      · subst j; simpa [adjOfLoopy] using hl.2.2 i
      · simpa [adjOfLoopy,he] using hl.2.1 i j he
    · have paths (i j : Fin n) : Nonempty (Quiver.Path i j) := by
        have ht := (SimpleGraph.reachable_iff_reflTransGen i j).mp (hg i j)
        induction ht with
        | refl => exact ⟨.nil⟩
        | @tail u v _ e ih =>
          obtain ⟨p⟩ := ih
          have he : 0 < adjOfLoopy Q u v := by simpa [adjOfLoopy,e.1] using e.2.1
          exact ⟨p.cons (PLift.up he)⟩
      intro i j
      let t : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have hne : i ≠ t := by intro he; have := congrArg Fin.val he; unfold t at this; split at this <;> simp at this <;> omega
      obtain ⟨p⟩ := paths i t
      obtain ⟨q⟩ := paths t j
      have hne0 : p.length ≠ 0 := fun he => hne (p.eq_of_length_zero he)
      exact ⟨p.comp q,by rw [Quiver.Path.length_comp]; omega⟩
  · rintro ⟨hl,hi⟩
    refine ⟨hl,?_⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,⟨⟨0,by omega⟩⟩⟩
    intro i j
    obtain ⟨p,_⟩ := hi.connected i j
    exact (SimpleGraph.reachable_iff_reflTransGen i j).mpr (back hl.1 p)

theorem iterSame {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) :
    kronIter Q l = iterKron l Q := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [kronIter, iterKron, ih]
    split <;> rfl

theorem detNeeded {n k : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hi : IsIrreducibleLaplacian Q) :
    (kronBlock22 h Q).det ≠ 0 := (blockBB_det_isUnit h hk Q hi).ne_zero

theorem rowOfA {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, adjOfLoopy M i j = M i i := by
  have entry (j : Fin n) : adjOfLoopy M i j =
      (if i = j then (∑ k, M i k) + M i i else 0) - M i j := by
    by_cases he : i = j
    · subst j; simp [adjOfLoopy]
    · simp [adjOfLoopy,he]
  simp_rw [entry]
  rw [Finset.sum_sub_distrib]
  simp
  <;> ring

theorem transported {a b : ℕ} (ht : a = b) (M : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin a) :
    adjOf (M.submatrix (Fin.cast ht) (Fin.cast ht)) i j =
      adjOfLoopy M (Fin.cast ht i) (Fin.cast ht j) := by
  subst b; rfl

theorem transportedDiag {a b : ℕ} (ht : a = b) (M : Matrix (Fin b) (Fin b) ℝ)
    (i : Fin a) :
    looplessOf (M.submatrix (Fin.cast ht) (Fin.cast ht)) i i =
      looplessLaplacian (adjOfLoopy M) (Fin.cast ht i) (Fin.cast ht i) := by
  subst b
  change looplessOf M i i = looplessLaplacian (adjOfLoopy M) i i
  simp [looplessOf,looplessLaplacian, rowOfA]
  simp [adjOfLoopy]

theorem strictBridge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Audit.A3629s3.IsStrictlyLoopyLaplacian M ↔ IsStrictlyLoopyLaplacian M := by
  simp only [Audit.A3629s3.IsStrictlyLoopyLaplacian,IsStrictlyLoopyLaplacian, adjOfLoopy,
    of_apply, if_true]
  rfl

theorem loopBridge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Audit.A3629s3.IsLooplessLaplacian M ↔ IsLooplessLaplacian M := by
  simp only [Audit.A3629s3.IsLooplessLaplacian,IsLooplessLaplacian, adjOfLoopy,of_apply,if_true]
  rfl

theorem diagonalSign {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : IsLoopyLaplacian M)
    (i : Fin n) : 0 ≤ M i i := by
  have hb : (∑ j, M i j) ≤ ∑ j ∈ ({i} : Finset (Fin n)), M i j := by
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
    intro j _ hj
    exact h.2.1 i j (Ne.symm (by simpa using hj))
  simpa using (h.2.2 i).trans hb

theorem solution : Audit.A3629.claim_3 ↔ Audit.A3629s3.claim_1 := by
  constructor
  · intro h n m hm hmn Q hq
    have hi := (irrBridge (by omega) Q).mpr hq
    obtain ⟨ha,hb,hc⟩ := h n m hm hmn Q hi
    dsimp only
    simp only [iterSame, strictBridge, loopBridge]
    refine ⟨?_,⟨detNeeded _ (by omega) Q hi,?_⟩,?_⟩
    · intro l hl hu
      obtain ⟨hp,rest⟩ := ha l hl hu
      exact ⟨hp.ne',rest⟩
    · intro i j
      exact congrFun (congrFun hb i) j
    · intro l hl hu i
      have hh := hc l hl hu i
      dsimp only at hh
      simp only [transported, transportedDiag] at hh
      exact hh
  · intro h n m hm hmn Q hi
    have hq := (irrBridge (by omega) Q).mp hi
    have hh := h n m hm hmn Q hq
    dsimp only at hh
    simp only [iterSame, strictBridge, loopBridge] at hh
    obtain ⟨ha,⟨_,hb⟩,hc⟩ := hh
    refine ⟨?_,?_,?_⟩
    · intro l hl hu
      obtain ⟨hne,rest⟩ := ha l hl hu
      have prev : IsLoopyLaplacian (iterKron (l-1) Q) := by
        by_cases he : l = 1
        · subst l; exact hi.1
        · exact (ha (l-1) (by omega) (by omega)).2.1
      exact ⟨lt_of_le_of_ne (diagonalSign _ prev _) hne.symm,rest⟩
    · ext i j
      exact hb i j
    · intro l hl hu i
      dsimp only
      simp only [transported, transportedDiag]
      exact hc l hl hu i

end Sub.S3629s3
