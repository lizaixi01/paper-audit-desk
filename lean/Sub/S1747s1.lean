import Mathlib
import Audit.A1747
import Audit.A1747s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1747s1

open Audit.A1747 Audit.A1747s1

set_option maxHeartbeats 100000 in
theorem adj_levels (u v : ℕ) (h : octagonAdj u v = true) : u/2 ≤ v/2+1 ∧ v/2 ≤ u/2+1 := by
  unfold octagonAdj at h
  simp only [Bool.or_eq_true, Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  omega

set_option maxHeartbeats 100000 in
theorem adj_next (u v : ℕ) (h : u/2+1=v/2 ∨ v/2+1=u/2) : octagonAdj u v = true := by
  unfold octagonAdj
  simp only [Bool.or_eq_true,beq_iff_eq]
  rcases h with h|h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

set_option maxHeartbeats 100000 in
theorem reach_bound (n u v k : ℕ) (h : reachOctagon n u v k = true) : u/2 ≤ v/2+k ∧ v/2 ≤ u/2+k := by
  induction k generalizing u with
  | zero =>
    simp only [reachOctagon,beq_iff_eq] at h
    subst u; omega
  | succ k ih =>
    simp only [reachOctagon,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at h
    rcases h with rfl|⟨w,_,ha,hr⟩
    · omega
    · have hb := adj_levels u w ha
      have hc := ih w hr
      omega

set_option maxHeartbeats 100000 in
theorem reach_step (n u v w k : ℕ) (hw : w < 6*n+2) (ha : octagonAdj u w = true)
    (hr : reachOctagon n w v k = true) : reachOctagon n u v (k+1) = true := by
  simp only [reachOctagon,Bool.or_eq_true,beq_iff_eq,octagonVertices,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  exact Or.inr ⟨w,hw,ha,hr⟩

set_option maxHeartbeats 100000 in
theorem reach_refl (n u : ℕ) : reachOctagon n u u 0 = true := by simp only [reachOctagon,beq_self_eq_true]

set_option maxHeartbeats 100000 in
theorem reach_up (n k u v : ℕ) (hu : u<6*n+2) (hv : v<6*n+2)
    (hk : 0<k) (he : v/2=u/2+k) : reachOctagon n u v k = true := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k
      exact reach_step n u v v 0 hv (adj_next u v (Or.inl (by omega))) (reach_refl n v)
    · let w := 2*(u/2+1)
      have hwlev : w/2=u/2+1 := by dsimp only [w]; omega
      have hw : w<6*n+2 := by dsimp only [w]; omega
      exact reach_step n u v w k hw (adj_next u w (Or.inl hwlev.symm)) (ih w hw (by omega) (by omega))

set_option maxHeartbeats 100000 in
theorem reach_down (n k u v : ℕ) (hu : u<6*n+2) (hv : v<6*n+2)
    (hk : 0<k) (he : u/2=v/2+k) : reachOctagon n u v k = true := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k
      exact reach_step n u v v 0 hv (adj_next u v (Or.inr (by omega))) (reach_refl n v)
    · let w := 2*(u/2-1)
      have hwlev : w/2=u/2-1 := by dsimp only [w]; omega
      have hw : w<6*n+2 := by dsimp only [w]; omega
      exact reach_step n u v w k hw (adj_next u w (Or.inr (by omega))) (ih w hw (by omega) (by omega))

set_option maxHeartbeats 100000 in
theorem find_dist (n u v d : ℕ) (hd : d<6*n+2) (hr : reachOctagon n u v d = true)
    (hmin : ∀ j<d, reachOctagon n u v j ≠ true) : octagonDistance n u v = d := by
  unfold octagonDistance
  have he : (List.range (6*n+2)).find? (reachOctagon n u v) = some d := by
    apply List.find?_range_eq_some.mpr
    refine ⟨hr,List.mem_range.mpr hd,?_⟩
    intro j hj
    have hh := hmin j hj
    cases h : reachOctagon n u v j
    · rfl
    · exact absurd h hh
  rw [he]; rfl

set_option maxHeartbeats 100000 in
theorem dist_up (n u v : ℕ) (hu : u<6*n+2) (hv : v<6*n+2) (h : u/2<v/2) :
    octagonDistance n u v = v/2-u/2 := by
  refine find_dist n u v _ (by omega) (reach_up n _ u v hu hv (by omega) (by omega)) ?_
  intro j hj hr
  have hb := reach_bound n u v j hr
  omega

set_option maxHeartbeats 100000 in
theorem dist_down (n u v : ℕ) (hu : u<6*n+2) (hv : v<6*n+2) (h : v/2<u/2) :
    octagonDistance n u v = u/2-v/2 := by
  refine find_dist n u v _ (by omega) (reach_down n _ u v hu hv (by omega) (by omega)) ?_
  intro j hj hr
  have hb := reach_bound n u v j hr
  omega

set_option maxHeartbeats 100000 in
theorem dist_same (n u : ℕ) : octagonDistance n u u = 0 :=
  find_dist n u u 0 (by omega) (reach_refl n u) (by intro j hj; omega)

set_option maxHeartbeats 100000 in
theorem dist_partner (n j : ℕ) (hj : j<n) : octagonDistance n (2*(3*j+1)) (2*(3*j+1)+1) = 2 := by
  let u := 2*(3*j+1)
  let v := u+1
  let w := 2*(3*j+2)
  have hu : u/2=3*j+1 := by dsimp [u]; omega
  have hv : v/2=3*j+1 := by dsimp [v,u]; omega
  have hw : w/2=3*j+2 := by dsimp [w]; omega
  have hwb : w<6*n+2 := by dsimp [w]; omega
  have hvb : v<6*n+2 := by dsimp [v,u]; omega
  have hr := reach_step n u v w 1 hwb (adj_next u w (Or.inl (by omega)))
    (reach_step n w v v 0 hvb (adj_next w v (Or.inr (by omega))) (reach_refl n v))
  refine find_dist n u v 2 (by omega) hr ?_
  intro k hk he
  have hneq : u≠v := by dsimp [v]; omega
  have hadj : octagonAdj u v ≠ true := by
    intro h
    unfold octagonAdj at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,hu,hv] at h
    omega
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with rfl|rfl
  · simp only [reachOctagon,beq_iff_eq] at he
    exact hneq he
  · simp only [reachOctagon,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at he
    rcases he with h|⟨z,_,hz,rfl⟩
    · exact hneq h
    · exact hadj hz

set_option maxHeartbeats 100000 in
theorem sum_pairs (m : ℕ) (f : ℕ → ℕ) :
    (∑ v ∈ Finset.range (2*m),f v) = ∑ l ∈ Finset.range m,(f (2*l)+f (2*l+1)) := by
  induction m with
  | zero => simp only [mul_zero,Finset.range_zero,Finset.sum_empty]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    omega

set_option maxHeartbeats 100000 in
theorem row_sum (n j : ℕ) (hj : j<n) :
    ((octagonVertices n).map (octagonDistance n (2*(3*j+1)))).sum =
       2+(∑ k ∈ Finset.Icc 1 (3*(j+1)-2),2*k)+(∑ k ∈ Finset.Icc 1 (3*n+2-3*(j+1)),2*k) := by
  let u := 2*(3*j+1)
  let l := 3*j+1
  have hu : u<6*n+2 := by dsimp [u]; omega
  have hul : u/2=l := by dsimp [u,l]; omega
  unfold octagonVertices
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,show 6*n+2=2*(3*n+1) by omega,sum_pairs]
  change (∑ i ∈ Finset.range (3*n+1),(octagonDistance n u (2*i)+octagonDistance n u (2*i+1))) = _
  have he : (∑ i ∈ Finset.range (3*n+1),(octagonDistance n u (2*i)+octagonDistance n u (2*i+1))) =
      ∑ i ∈ Finset.range (3*n+1), if i=l then 2 else if i<l then 2*(l-i) else 2*(i-l) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hib := Finset.mem_range.mp hi
    by_cases h : i=l
    · subst i
      change octagonDistance n u u + octagonDistance n u (u+1) = _
      rw [dist_same,dist_partner n j hj,if_pos rfl,zero_add]
    · rw [if_neg h]
      by_cases hl : i<l
      · rw [if_pos hl,dist_down n u (2*i) hu (by omega) (by omega),dist_down n u (2*i+1) hu (by omega) (by omega)]
        omega
      · rw [if_neg hl,dist_up n u (2*i) hu (by omega) (by omega),dist_up n u (2*i+1) hu (by omega) (by omega)]
        omega
  rw [he,show 3*n+1=l+1+(3*n-l) by dsimp [l]; omega,Finset.sum_range_add,Finset.sum_range_succ]
  have hleft : (∑ i ∈ Finset.range l, if i=l then 2 else if i<l then 2*(l-i) else 2*(i-l)) =
      ∑ k ∈ Finset.Icc 1 l,2*k := by
    refine Finset.sum_bij' (fun i _ => l-i) (fun k _ => l-k) ?_ ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro i hi; have := Finset.mem_range.mp hi; omega
    · intro k hk; have := Finset.mem_Icc.mp hk; omega
    · intro i hi; have h' := Finset.mem_range.mp hi; rw [if_neg h'.ne,if_pos h']
  have hright : (∑ i ∈ Finset.range (3*n-l), if l+1+i=l then 2 else if l+1+i<l then 2*(l-(l+1+i)) else 2*(l+1+i-l)) =
      ∑ k ∈ Finset.Icc 1 (3*n-l),2*k := by
    refine Finset.sum_bij' (fun i _ => i+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro i hi; omega
    · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
    · intro i hi; rw [if_neg (by omega : l+1+i≠l),if_neg (by omega : ¬ l+1+i<l),show l+1+i-l=i+1 by omega]
  rw [hleft,if_pos rfl,hright]
  rw [show 3*(j+1)-2=l by dsimp [l]; omega,show 3*n+2-3*(j+1)=3*n-l by dsimp [l]; omega]
  omega

set_option maxHeartbeats 100000 in
theorem distance_bridge (n : ℕ) : secondTypeDistance n = g₂ n := by
  unfold secondTypeDistance g₂
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine Finset.sum_bij' (fun j _ => j+1) (fun s _ => s-1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro s hs; have := Finset.mem_Icc.mp hs; exact Finset.mem_range.mpr (by omega)
  · intro j hj; omega
  · intro s hs; have := (Finset.mem_Icc.mp hs).1; omega
  · intro j hj
    have he : 2*(3*(j+1)-2)=2*(3*j+1) := by omega
    rw [he,row_sum n j (Finset.mem_range.mp hj)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1747.claim_1 ↔ Audit.A1747s1.claim_1 := by
  unfold Audit.A1747.claim_1 Audit.A1747s1.claim_1
  simp only [distance_bridge]

end Sub.S1747s1
