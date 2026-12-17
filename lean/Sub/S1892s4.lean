import Mathlib
import Audit.A1892
import Audit.A1892s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1892s4

private theorem pathEdge_iff_kPath (n k : ℕ) (v w : Fin n) :
    Audit.A1892.pathEdge k v.val w.val = true ↔ Audit.A1892s4.kPath n k w v := by
  rw [Audit.A1892.pathEdge, Audit.A1892s4.kPath]
  rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hdist : Nat.dist w.val v.val = max v.val w.val - min v.val w.val := by
    by_cases h : v.val ≤ w.val
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le (Nat.le_of_not_le h)]
      omega
  rw [hdist, ne_comm]

private theorem list_filter_length_eq_map_sum (l : List ℕ) (p : ℕ → Bool) :
    (l.filter p).length = (l.map (fun x => if p x = true then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a
    · simp [h, ih]
    · simp [h, ih, Nat.add_comm]

private theorem list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, ih, Fin.sum_univ_castSucc]

private theorem list_range_map_prod (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, ih, Fin.prod_univ_castSucc]

private theorem graphDegree_eq_kPathDegree (n k : ℕ) (v : Fin n) :
    Audit.A1892.graphDegree n (Audit.A1892.pathEdge k) v.val = Audit.A1892s4.kPathDegree n k v := by
  rw [Audit.A1892.graphDegree, Audit.A1892s4.kPathDegree]
  rw [list_filter_length_eq_map_sum, list_range_map_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : Audit.A1892s4.kPath n k w v
  · have hw' : Audit.A1892.pathEdge k v.val w.val = true := (pathEdge_iff_kPath n k v w).mpr hw
    simp [hw, hw']
  · have hw' : Audit.A1892.pathEdge k v.val w.val ≠ true := fun h => hw ((pathEdge_iff_kPath n k v w).mp h)
    simp [hw, hw']

private theorem degreeProduct_cast_eq_prod_1c_kPath (n k : ℕ) :
    ((Audit.A1892.degreeProduct n (Audit.A1892.pathEdge k) : ℕ) : ℝ) =
      Audit.A1892s4.prod_1c_kPath n k 1 := by
  rw [Audit.A1892.degreeProduct, Audit.A1892s4.prod_1c_kPath]
  rw [list_range_map_prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [graphDegree_eq_kPathDegree n k v, Real.rpow_one]

private theorem list_range_shift_map_prod (k m : ℕ) (f : ℕ → ℕ) :
    (((List.range m).map (· + k)).map f).prod = ∏ i ∈ Finset.Ico k (k + m), f i := by
  induction m with
  | zero =>
    have h0 : Finset.Ico k (k + 0) = ∅ := by
      ext x
      simp <;> omega
    simp [h0]
  | succ m ih =>
    have hIco : Finset.Ico k (k + (m + 1)) = insert (k + m) (Finset.Ico k (k + m)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k + m ∉ Finset.Ico k (k + m) := by simp
    rw [hIco, Finset.prod_insert hnot, ← ih, mul_comm (f (k + m))]
    simp [List.range_succ, Nat.add_comm m k]

private theorem rhs_cast_eq (k n : ℕ) (hk : 0 < k) (hkn : k + 1 ≤ n) :
    (((n - 1) * ((Audit.A1892.shortFactors k n).map (· ^ 2)).prod : ℕ) : ℝ) =
      ((n - 1 : ℕ) : ℝ) ^ (1 : ℝ) *
        Finset.prod (Finset.Icc k (n - 2)) (fun i => ((i : ℕ) : ℝ) ^ (2 : ℝ)) := by
  have hIco : Finset.Ico k (k + (n - 1 - k)) = Finset.Icc k (n - 2) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hprod : ((Audit.A1892.shortFactors k n).map (· ^ 2)).prod =
      ∏ i ∈ Finset.Icc k (n - 2), i ^ 2 := by
    rw [Audit.A1892.shortFactors, list_range_shift_map_prod, hIco]
  rw [Nat.cast_mul, hprod, Nat.cast_prod, Real.rpow_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : ((i : ℕ) : ℝ) ^ (2 : ℝ) = ((i ^ 2 : ℕ) : ℝ) := by
    have hr := Real.rpow_natCast ((i : ℕ) : ℝ) 2
    simp only [Nat.cast_ofNat] at hr
    rw [hr, ← Nat.cast_pow]
  exact h2.symm

private theorem pointwise_equiv (k n : ℕ) (hk : 0 < k) (hkn : k + 1 ≤ n) :
    (Audit.A1892.degreeProduct n (Audit.A1892.pathEdge k) =
      (n - 1) * ((Audit.A1892.shortFactors k n).map (· ^ 2)).prod) ↔
    (Audit.A1892s4.prod_1c_kPath n k 1 =
      ((n - 1 : ℕ) : ℝ) ^ (1 : ℝ) *
        Finset.prod (Finset.Icc k (n - 2)) (fun i => ((i : ℕ) : ℝ) ^ (2 : ℝ))) := by
  have hcast : ∀ a b : ℕ, a = b ↔ ((a : ℝ) = (b : ℝ)) := fun a b => Nat.cast_inj.symm
  rw [hcast, degreeProduct_cast_eq_prod_1c_kPath, rhs_cast_eq k n hk hkn]

theorem solution : Audit.A1892.claim_4 ↔ Audit.A1892s4.claim_1 := by
  constructor
  · intro h n k hk hkn hnk
    exact (pointwise_equiv k n hk hkn).mp (h k n hk hkn hnk)
  · intro h k n hk hkn hnk
    exact (pointwise_equiv k n hk hkn).mpr (h n k hk hkn hnk)

end Sub.S1892s4
