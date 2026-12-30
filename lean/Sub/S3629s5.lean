import Mathlib
import Audit.A3629
import Audit.A3629s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3629s5

open Audit.A3629 Audit.A3629s5

private theorem atRoot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.IsHermitian)
    (r : ℕ) (hr : r < n) :
    lam (r+1) M = eigAsc h ⟨r, by simpa using hr⟩ := by
  have desc : M.charpoly.roots.sort (· ≥ ·) = List.ofFn h.eigenvalues₀ := by
    simpa using h.sort_roots_charpoly_eq_eigenvalues₀
  have rev (s : Multiset ℝ) : s.sort (· ≤ ·) = (s.sort (· ≥ ·)).reverse := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    · exact Multiset.pairwise_sort _ _
    · rw [List.pairwise_reverse]
      exact Multiset.pairwise_sort _ (· ≥ ·)
    · exact ((Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, Multiset.sort_eq] :
           (↑(s.sort (· ≤ ·)) : Multiset ℝ) = ↑(s.sort (· ≥ ·))))).trans (List.reverse_perm _).symm
  have hi : r < Fintype.card (Fin n) := by simpa using hr
  unfold lam eigAsc
  rw [rev,desc,Nat.add_sub_cancel,List.getD_reverse r (by simpa using hr),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.rev, List.length_ofFn]
  omega

private theorem topIndex {n : ℕ} (f : Fin n → ℝ) (hn : (Finset.univ : Finset (Fin n)).Nonempty) :
    mxOver f = Finset.univ.sup' hn f := by
  unfold mxOver
  rw [← Finset.coe_max' (hn.image f), Finset.max'_eq_sup', Finset.sup'_image]
  rfl

private theorem botIndex {n : ℕ} (f : Fin n → ℝ) (hn : (Finset.univ : Finset (Fin n)).Nonempty) :
    mnOver f = Finset.univ.inf' hn f := by
  unfold mnOver
  rw [← Finset.coe_min' (hn.image f), Finset.min'_eq_inf', Finset.inf'_image]
  rfl

private def MatrixAdj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = A ∧
    (∀ i j, 0 ≤ A i j) ∧
    (∀ i j, Q i j = if i = j then ∑ x, A i x else - A i j) ∧
    ∀ i j, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < A x y) i j

private theorem adjRule {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j : Fin n, Q i j = if i = j then ∑ x : Fin n, A i x else -A i j) :
    ∀ i, ∑ j, Q i j = A i i := by
  intro i
  have e (j : Fin n) : Q i j = (if i = j then A i i + ∑ k, A i k else 0) - A i j := by
    rw [h]; split_ifs with he <;> simp_all only [he, add_sub_cancel_left, zero_sub]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    add_sub_cancel_right]

private theorem graphRel {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ)
    (sym : Q.IsSymm) (neg : ∀ i j : Fin n, i ≠ j → Q i j = -A i j) :
    (graphOf Q).Adj = (fun i j => i ≠ j ∧ 0 < A i j) := by
  funext i j
  change (i ≠ j ∧ Q i j < 0 ∧ Q j i < 0) = _
  by_cases k : i = j
  · simp [k]
  rw [sym.apply i j, neg i j k]
  simp

private theorem asAdj {n : ℕ} (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsIrreducibleLaplacian Q ↔ MatrixAdj Q := by
  constructor
  · rintro ⟨⟨sym, neg, row⟩, connected⟩
    have edge (i j : Fin n) (k : i ≠ j) : Q i j = -adjOf Q i j := by
      simp [adjOf,k]
    refine ⟨adjOf Q, ?_, ?_, ?_, ?_⟩
    · ext i j
      by_cases k : i = j
      · subst i; rfl
      simp [adjOf,k,(Ne.symm k),sym.apply i j]
    · intro i j
      by_cases k : i = j
      · simpa only [adjOf,k, ite_true] using row j
      simpa [adjOf,k] using neg i j k
    · intro i j
      split_ifs with k
      · subst j
        have e (t : Fin n) : adjOf Q i t =
            (if i = t then (∑ l, Q i l) + Q i i else 0) - Q i t := by
          by_cases hit : i = t
          · subst t; simp [adjOf]
          simp [adjOf,hit]
        simp [e, Finset.sum_sub_distrib]
      exact edge i j k
    · intro i j
      rw [← graphRel Q (adjOf Q) sym edge, ← SimpleGraph.reachable_iff_reflTransGen]
      exact connected.preconnected i j
  · rintro ⟨A, hs, ha, h, rel⟩
    have off (i j : Fin n) (k : i ≠ j) : Q i j = -A i j := (h i j).trans (if_neg k)
    have sym : Q.IsSymm := by
      ext i j
      change Q j i = Q i j
      by_cases k : i = j
      · rw [k]
      rw [off i j k, off j i (Ne.symm k), (show A j i = A i j from congrFun (congrFun hs i) j)]
    refine ⟨⟨sym, fun i j k => ?_, fun i => ?_⟩, ?_⟩
    · rw [off i j k]; exact neg_nonpos.mpr (ha i j)
    · rw [adjRule Q A h]; exact ha i i
    · rw [SimpleGraph.connected_iff]
      refine ⟨fun i j => ?_, ⟨⟨0,hn⟩⟩⟩
      rw [SimpleGraph.reachable_iff_reflTransGen, graphRel Q A sym off]
      exact rel i j

private theorem entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    loopyLaplacianOf A i j = if i = j then ∑ x, A i x else - A i j := by
  by_cases same : i = j
  · subst j; simp [loopyLaplacianOf, laplacianOf]
  simp [loopyLaplacianOf, laplacianOf,same]

private theorem back {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    adjOf (loopyLaplacianOf A) = A := by
  ext i j
  by_cases same : i = j
  · subst j
    exact (if_pos rfl).trans (adjRule _ _ (entries A) i)
  simp [adjOf,entries,same]

private theorem forward {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    laplacianOf (adjOf Q) = looplessOf Q := by
  have e : ∀ i, ∑ t, adjOf Q i t = Q i i := by
    intro i
    have sum (t : Fin n) : adjOf Q i t =
        (if i = t then (∑ l, Q i l) + Q i i else 0) - Q i t := by
      by_cases hit : i = t
      · subst t; simp [adjOf]
      simp [adjOf,hit]
    simp [sum,Finset.sum_sub_distrib]
  ext i j
  by_cases same : i = j
  · subst j
    simp only [laplacianOf,looplessOf,Matrix.sub_apply,Matrix.diagonal_apply_eq, e]
    simp [adjOf]
  simp [laplacianOf,looplessOf,adjOf,same]

private theorem interval {k : ℕ} (p : ℕ → Prop) :
    (∀ r : ℕ, 1 ≤ r → r ≤ k → p r) ↔ ∀ r : Fin k, p (r.val+1) := by
  constructor
  · exact fun H r => H _ (by omega) r.isLt
  · rintro H (_|r) h hk
    · omega
    exact H ⟨r,hk⟩

private def window {k n : ℕ} (h : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  let C := kronRed h M
  (∀ r : ℕ, 1 ≤ r → r ≤ k →
    lam r M ≤ lam r C ∧ lam r C ≤ lam r (blockAA h M) ∧
      lam r (blockAA h M) ≤ lam (r+n-k) M) ∧
  (∀ r : ℕ, 1 ≤ r → r ≤ k →
    (lam r (looplessOf C) + mxOver (fun i => adjOf C i i) ≥
     lam r (looplessOf M) + mnOver (fun i => adjOf M i i)) ∧
    (lam r (looplessOf C) + mnOver (fun i => adjOf C i i) ≤
     lam (r+n-k) (looplessOf M) + mxOver (fun i => adjOf M i i)))

private def viaLaplacian : Prop :=
  ∀ n k : ℕ, 2 ≤ k → ∀ h : k < n, ∀ M : Matrix (Fin n) (Fin n) ℝ,
    IsIrreducibleLaplacian M → window (le_of_lt h) M

private theorem orderIff : Audit.A3629.claim_5 ↔ viaLaplacian := by
  unfold Audit.A3629.claim_5 viaLaplacian
  refine forall_congr' fun n => forall_congr' fun k => forall_congr' fun hk =>
    forall_congr' fun kn => forall_congr' fun M => forall_congr' fun irr => ?_
  have pos : 0 < k := by omega
  have normk : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  have normn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let h := le_of_lt kn
  have base := isSymm_to_isHermitian irr.1.1
  have red := Audit.A3629.kronRed_isLoopyLaplacian h pos M irr
  have cut : (blockAA h M).IsHermitian := by
    apply isSymm_to_isHermitian
    ext i j
    exact irr.1.1.apply _ _
  have ll := isSymm_to_isHermitian (Audit.A3629.looplessOf_isLoopless M irr.1).1.1
  have lc := isSymm_to_isHermitian (Audit.A3629.looplessOf_isLoopless _ red).1.1
  dsimp only [window]
  rw [interval,interval,← forall_and]
  apply forall_congr'
  intro i
  have shift : i.val + 1 + n - k = i.val + (n-k) + 1 := by omega
  rw [shift, atRoot M base i.val (by omega), atRoot _ (isSymm_to_isHermitian red.1) i.val i.isLt,
    atRoot _ cut i.val i.isLt, atRoot M base (i.val+(n-k)) (by omega),
    atRoot _ ll i.val (by omega), atRoot _ lc i.val i.isLt, atRoot _ ll (i.val+(n-k)) (by omega),
    topIndex _ normk, botIndex _ normk, topIndex _ normn, botIndex _ normn]

private theorem links {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, 0 ≤ A i j) :
    (fun a b => a ≠ b ∧ A a b ≠ 0) = (fun a b => a ≠ b ∧ 0 < A a b) := by
  funext i j
  rw [lt_iff_le_and_ne]
  simp [ha,ne_comm (a := (0:ℝ))]

theorem solution : Audit.A3629.claim_5 ↔ Audit.A3629s5.claim_1 := by
  rw [orderIff]
  constructor
  · intro H n k A sym ha conn hk kn
    let M := loopyLaplacianOf A
    let h := le_of_lt kn
    have irr : IsIrreducibleLaplacian M := by
      apply (asAdj (by omega) M).mpr
      rw [links ha] at conn
      exact ⟨A,by ext i j; exact sym j i,ha,entries A,conn⟩
    have result := H n k hk kn M irr
    dsimp only [window] at result
    rw [← forward (kronRed h M), ← forward M, show adjOf M = A from back A] at result
    exact result
  · intro H n k hk kn M irr
    obtain ⟨A, sym, ha, entry, conn⟩ := (asAdj (by omega) M).mp irr
    have e : loopyLaplacianOf A = M := by
      ext i j
      exact (entries A i j).trans (entry i j).symm
    rw [← links ha] at conn
    have result := H n k A (fun i j => congrFun (congrFun sym j) i) ha conn hk kn
    dsimp only at result
    rw [e] at result
    have backA : adjOf M = A := e ▸ back A
    let h := le_of_lt kn
    dsimp only [window]
    rw [← forward (kronRed h M), ← forward M, backA]
    exact result

end Sub.S3629s5
