import Mathlib
import Audit.A1892
import Audit.A1892s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1892s5

open Audit.A1892 Audit.A1892s5 Finset

private theorem edge (k n i j : ℕ) (a : i < n) (b : j < n) :
    pathEdge k i j = true ↔ kPathEdge k n (i+1) (j+1) := by
  simp [pathEdge,kPathEdge]
  omega

private theorem shift (k n j r : ℕ) (a : j < n) (b : r ≤ n) (i : ℕ) :
    i ∈ (range r).filter (fun x => pathEdge k j x = true) ↔
    i+1 ∈ (Icc 1 n).filter (fun x => x ≤ r ∧ kPathEdge k n (j+1) x) := by
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨ir,e⟩
    exact ⟨⟨by omega,by omega⟩,by omega,(edge k n j i a (by omega)).mp e⟩
  · rintro ⟨⟨_,li⟩,le,e⟩
    exact ⟨by omega,(edge k n j i a (by omega)).mpr e⟩

private theorem degree (k n j : ℕ) (a : j < n) :
    graphDegree n (pathEdge k) j = kPathDegree k n (j+1) := by
  rw [graphDegree, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range, kPathDegree]
  have e : ∀ i, i ∈ (range n).filter (fun x => pathEdge k j x = true) ↔
      i+1 ∈ (Icc 1 n).filter (fun x => kPathEdge k n (j+1) x) := by
    intro i
    rw [shift k n j n a le_rfl]
    simp only [mem_filter,mem_Icc]
    tauto
  refine Finset.card_bij (fun x _ => x+1) (fun x h => (e x).mp h)
    (fun _ _ _ _ h => Nat.succ.inj h) ?_
  rintro (_ | i) hi
  · simp at hi
  · exact ⟨i,(e i).mpr hi,rfl⟩

private theorem allEdges (k n : ℕ) : edgeProduct n (pathEdge k) = kPathProd2 k n := by
  rw [edgeProduct,← List.prod_toFinset _ List.nodup_range,List.toFinset_range,
    kPathProd2, Finset.prod_filter,Finset.prod_product_right]
  refine Finset.prod_bij (fun j _ => j+1) ?_ (fun _ _ _ _ h => Nat.succ.inj h) ?_ ?_
  · intro j hj
    simp at hj ⊢
    omega
  · rintro (_ | j) hj
    · simp at hj
    · exact ⟨j,mem_range.mpr (mem_Icc.mp hj).2,rfl⟩
  intro j hj
  have a := mem_range.mp hj
  rw [← List.prod_toFinset _ (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]
  change _ = ∏ i ∈ Icc 1 n, if i < j+1 ∧ kPathEdge k n i (j+1) then
    kPathDegree k n i * kPathDegree k n (j+1) else 1
  rw [← Finset.prod_filter]
  have e : ∀ i, i ∈ (range j).filter (fun x => pathEdge k j x = true) ↔
      i+1 ∈ (Icc 1 n).filter (fun x => x < j+1 ∧ kPathEdge k n x (j+1)) := by
    intro i
    rw [shift k n j j a a.le]
    simp only [mem_filter]
    apply and_congr Iff.rfl
    apply and_congr (by omega)
    unfold kPathEdge
    omega
  refine Finset.prod_bij (fun i _ => i+1) (fun i h => (e i).mp h)
    (fun _ _ _ _ h => Nat.succ.inj h) ?_ ?_
  · rintro (_ | i) hi
    · simp at hi
    · exact ⟨i,(e i).mpr hi,rfl⟩
  intro i hi
  have p := mem_range.mp (mem_filter.mp hi).1
  rw [degree k n i (by omega),degree k n j a]

private theorem factors (k n : ℕ) (hn : 2 ≤ n) :
    ((shortFactors k n).map (fun i => i^(2*i))).prod =
      ∏ i ∈ Icc k (n-2), i^(2*i) := by
  have h : Icc k (n-2) = Ico k (n-1) := by
    ext a
    simp only [mem_Icc,mem_Ico]
    omega
  rw [h, Finset.prod_Ico_eq_prod_range,shortFactors,List.map_map,
    ← List.prod_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.prod_congr rfl
  intro i _
  simp [Nat.add_comm]

theorem solution : Audit.A1892.claim_5 ↔ Audit.A1892s5.claim_1 := by
  constructor
  · intro h k n a _ _ b c
    rw [← allEdges,← factors k n (by omega)]
    exact h k n a b c
  · intro h k n a b c
    rw [allEdges,factors k n (by omega)]
    exact h k n a (by omega) (by omega) b c

end Sub.S1892s5
