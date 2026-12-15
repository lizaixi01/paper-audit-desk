import Mathlib
import Audit.A2399
import Audit.A2399s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2399s1

theorem solution : Audit.A2399.claim_1 ↔ Audit.A2399s1.claim_1 := by
  have hlist : ∀ (n : ℕ) (p : Fin n → ℝ),
      Audit.A2399.listedCompletion (List.ofFn p) =
        ∑ j : Fin n, ((j : ℕ) + 1) * (1 + p j) := by
    intro n p
    have hz : (List.ofFn p).zipIdx =
        List.ofFn (fun i : Fin n => (p i, (i : ℕ))) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    simp [Audit.A2399.listedCompletion, hz, List.map_ofFn, List.sum_ofFn]
  have hprint : ∀ (n : ℕ) (p : Fin n → ℝ),
      Audit.A2399.printedCompletion (List.ofFn p) =
        (n : ℝ) * ((n : ℝ) + 1) / 2 + ∑ j : Fin n, p j := by
    intro n p
    simp [Audit.A2399.printedCompletion, List.sum_ofFn]
  constructor
  · intro hA n p C hpnn hpmono hC
    have hpzero : ∀ j : Fin n, p j = 0 := by
      intro j
      have hpair_const : ([p j, p j] : List ℝ).Pairwise (· ≥ ·) := by simp
      have hnn_const : ∀ q ∈ ([p j, p j] : List ℝ), 0 ≤ q := by
        intro q hq
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact hpnn j
      have hconst := hA [p j, p j] hpair_const hnn_const
      simp [Audit.A2399.listedCompletion, Audit.A2399.printedCompletion] at hconst
      linarith
    constructor
    · have hCj : ∀ j : Fin n, C j = ((j : ℕ) : ℝ) + 1 := by
        intro j
        rw [hC j]
        simp only [hpzero, add_zero]
        rw [Finset.sum_boole]
        have hfilter : Finset.univ.filter (· ≤ j) = Finset.Iic j := by
          ext i
          simp
        rw [hfilter]
        simp
      simp [hCj, hpzero]
    · have hpair_ofFn : (List.ofFn p).Pairwise (· ≥ ·) := by
        rw [List.pairwise_ofFn]
        intro i j hij
        exact hpmono i j hij
      have hnn_ofFn : ∀ q ∈ List.ofFn p, 0 ≤ q := by
        intro q hq
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
        exact hpnn i
      have happ := hA (List.ofFn p) hpair_ofFn hnn_ofFn
      rw [hlist n p, hprint n p] at happ
      exact happ
  · intro hB ps hpair hnn
    have hnn' : ∀ j : Fin ps.length, 0 ≤ ps.get j := by
      intro j
      apply hnn
      simp
    have hmono : ∀ i j : Fin ps.length, i < j → ps.get j ≤ ps.get i := by
      intro i j hij
      have h := (List.pairwise_iff_getElem.mp hpair) i.val j.val i.isLt j.isLt hij
      exact h
    have hCdef : ∀ j : Fin ps.length,
        (fun j => ∑ i : Fin ps.length, if i ≤ j then 1 + ps.get i else 0) j =
          ∑ i : Fin ps.length, if i ≤ j then 1 + ps.get i else 0 := by
      intro j
      rfl
    have happ := hB ps.length (fun i => ps.get i)
      (fun j => ∑ i : Fin ps.length, if i ≤ j then 1 + ps.get i else 0) hnn' hmono hCdef
    have hof : List.ofFn (fun i : Fin ps.length => ps.get i) = ps := List.ofFn_get ps
    rw [← hof, hlist, hprint]
    exact happ.2

end Sub.S2399s1
