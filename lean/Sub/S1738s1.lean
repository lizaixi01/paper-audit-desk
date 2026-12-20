import Mathlib
import Audit.A1738
import Audit.A1738s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1738s1

open scoped BigOperators

set_option maxHeartbeats 100000 in
noncomputable def asBool {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : Bool := by
  classical
  exact if G.Adj i j then true else false

set_option maxHeartbeats 100000 in
def asGraph {n : ℕ} (adj : Fin n → Fin n → Bool) (hdiag : ∀ i, adj i i = false)
    (hsymm : ∀ i j, adj i j = adj j i) : SimpleGraph (Fin n) where
  Adj i j := adj i j = true
  symm := ⟨fun {i j} h => (hsymm i j).symm.trans h⟩
  loopless := ⟨fun i hi => Bool.false_ne_true ((hdiag i).symm.trans hi)⟩

set_option maxHeartbeats 100000 in
theorem degree_bridge {n : ℕ} (adj : Fin n → Fin n → Bool) (G : SimpleGraph (Fin n))
    (h : ∀ i j, adj i j = true ↔ G.Adj i j) (i : Fin n) :
    Audit.A1738.lapDegree adj i = Audit.A1738s1.vertexDegree n G i := by
  classical
  unfold Audit.A1738.lapDegree Audit.A1738s1.vertexDegree
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (adj i)),List.toFinset_filter,List.toFinset_finRange]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact h i j

set_option maxHeartbeats 100000 in
theorem adj_bridge {n : ℕ} (adj : Fin n → Fin n → Bool) (G : SimpleGraph (Fin n))
    (h : ∀ i j, adj i j = true ↔ G.Adj i j) :
    Audit.A1738.adjacencyMatrix adj = Audit.A1738s1.adjacencyMatrix n G := by
  classical
  ext i j
  change (if adj i j = true then (1:ℝ) else 0) = if G.Adj i j then 1 else 0
  by_cases ha : G.Adj i j
  · rw [if_pos ((h i j).mpr ha),if_pos ha]
  · rw [if_neg (fun hh => ha ((h i j).mp hh)),if_neg ha]

set_option maxHeartbeats 100000 in
theorem degmat_bridge {n : ℕ} (adj : Fin n → Fin n → Bool) (G : SimpleGraph (Fin n))
    (h : ∀ i j, adj i j = true ↔ G.Adj i j) :
    Audit.A1738.degreeMatrix adj = Audit.A1738s1.degreeMatrix n G := by
  unfold Audit.A1738.degreeMatrix Audit.A1738s1.degreeMatrix
  exact congrArg Matrix.diagonal (funext fun i => congrArg (fun x : ℕ => (x:ℝ)) (degree_bridge adj G h i))

set_option maxHeartbeats 100000 in
theorem norm_bridge {n : ℕ} (adj : Fin n → Fin n → Bool) (G : SimpleGraph (Fin n))
    (h : ∀ i j, adj i j = true ↔ G.Adj i j) (hd : ∀ i, 0 < Audit.A1738s1.vertexDegree n G i) :
    Audit.A1738.normalizedLaplacian adj = Audit.A1738s1.normalizedLaplacian n G := by
  classical
  ext i j
  unfold Audit.A1738.normalizedLaplacian Audit.A1738s1.normalizedLaplacian
  by_cases hij : i=j
  · subst j
    simp only [ite_true,(hd i).ne',ite_false]
  · simp only [if_neg hij,adj_bridge adj G h,degree_bridge adj G h]
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    change -(if G.Adj i j then (1:ℝ) else 0) / _ = _
    by_cases ha : G.Adj i j
    · rw [if_pos ha,if_pos ha,neg_div]
    · rw [if_neg ha,if_neg ha,neg_zero,zero_div]

set_option maxHeartbeats 100000 in
theorem first_step (n : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) :
    Audit.A1738s1.adjacencyMatrix n G + ((-lam-1) • Audit.A1738s1.degreeMatrix n G) =
      (Audit.A1738s1.adjacencyMatrix n G - Audit.A1738s1.degreeMatrix n G) - (lam • Audit.A1738s1.degreeMatrix n G) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 100000 in
theorem third_step (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Audit.A1738s1.sqrtDegreeMatrix n G * M * Audit.A1738s1.sqrtDegreeMatrix n G).det =
      (∏ i : Fin n, (Audit.A1738s1.vertexDegree n G i : ℝ)) * M.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Audit.A1738s1.sqrtDegreeMatrix,Matrix.det_diagonal]
  calc
    _ = ((∏ i : Fin n, Real.sqrt (Audit.A1738s1.vertexDegree n G i : ℝ)) *
        (∏ i : Fin n, Real.sqrt (Audit.A1738s1.vertexDegree n G i : ℝ))) * M.det := by ring
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)

set_option maxHeartbeats 100000 in
theorem isolated_row (n : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (i : Fin n)
    (hi : Audit.A1738s1.vertexDegree n G i = 0) :
    (Audit.A1738s1.adjacencyMatrix n G + ((-lam-1) • Audit.A1738s1.degreeMatrix n G)).det = 0 := by
  classical
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  have hAdj : ¬ G.Adj i j := by
    intro hj
    have hem : (Finset.univ.filter (fun j => G.Adj i j) : Finset (Fin n)) = ∅ := Finset.card_eq_zero.mp hi
    have hm : j ∈ (Finset.univ.filter (fun j => G.Adj i j) : Finset (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [hem] at hm
    exact Finset.notMem_empty _ hm
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Audit.A1738s1.adjacencyMatrix,
    if_neg hAdj,Audit.A1738s1.degreeMatrix,Matrix.diagonal_apply]
  split
  · rw [hi,Nat.cast_zero,mul_zero,add_zero]
  · rw [mul_zero,add_zero]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1738.claim_1 ↔ Audit.A1738s1.claim_1 := by
  unfold Audit.A1738.claim_1 Audit.A1738s1.claim_1
  constructor
  · intro H n G lam
    classical
    let A := Audit.A1738s1.adjacencyMatrix n G
    let D := Audit.A1738s1.degreeMatrix n G
    let M := Audit.A1738s1.normalizedLaplacian n G - lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    have eq1 : (A+(-lam-1)•D).det = ((A-D)-lam•D).det := congrArg Matrix.det (first_step n G lam)
    have eq3 := third_step n G M
    have eqfull : (A+(-lam-1)•D).det = (∏ i : Fin n,(Audit.A1738s1.vertexDegree n G i : ℝ))*M.det := by
      by_cases hd : ∀ i, 0 < Audit.A1738s1.vertexDegree n G i
      · have h : ∀ i j, asBool G i j = true ↔ G.Adj i j := by intro i j; unfold asBool; by_cases hh : G.Adj i j <;> simp only [hh,if_true,if_false,Bool.false_eq_true]
        have hdiag : ∀ i, asBool G i i = false := by intro i; unfold asBool; rw [if_neg (G.loopless.irrefl i)]
        have hs : ∀ i j, asBool G i j = asBool G j i := by
          intro i j
          unfold asBool
          rw [G.adj_comm]
        have hh := H n (asBool G) lam hdiag hs (fun i => (degree_bridge (asBool G) G h i).symm ▸ hd i)
        simp only [adj_bridge (asBool G) G h,degmat_bridge (asBool G) G h,norm_bridge (asBool G) G h hd,degree_bridge (asBool G) G h] at hh
        exact hh
      · push_neg at hd
        obtain ⟨i,hi⟩ := hd
        have hz : Audit.A1738s1.vertexDegree n G i = 0 := by omega
        change (Audit.A1738s1.adjacencyMatrix n G + ((-lam-1) • Audit.A1738s1.degreeMatrix n G)).det = _
        rw [isolated_row n G lam i hz]
        have hp : (∏ j : Fin n,(Audit.A1738s1.vertexDegree n G j : ℝ)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [hz,Nat.cast_zero]
        rw [hp,zero_mul]
    exact ⟨eq1,eq1.symm.trans (eqfull.trans eq3.symm),eq3⟩
  · intro H n adj lam hdiag hsymm hd
    let G := asGraph adj hdiag hsymm
    have h : ∀ i j, adj i j = true ↔ G.Adj i j := fun _ _ => Iff.rfl
    have hd' (i : Fin n) : 0 < Audit.A1738s1.vertexDegree n G i := degree_bridge adj G h i ▸ hd i
    rw [adj_bridge adj G h,degmat_bridge adj G h,norm_bridge adj G h hd']
    simp only [degree_bridge adj G h]
    obtain ⟨h1,h2,h3⟩ := H n G lam
    exact h1.trans (h2.trans h3)

end Sub.S1738s1
