import Mathlib
import Audit.A1747
import Audit.A1747s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1747s3

open Audit.A1747 SimpleGraph

private abbrev Node (n : ℕ) := Fin (6 * n + 2)

private def network (n : ℕ) : SimpleGraph (Node n) where
  Adj i j := octagonAdj i j = true
  symm := by
    constructor
    intro i j
    simp only [octagonAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    grind
  loopless := by
    constructor
    intro i
    simp [octagonAdj]

private theorem adj_iff {n : ℕ} {i j : Node n} :
    (network n).Adj i j ↔ octagonAdj i j = true := Iff.rfl

private theorem toOrigin (n : ℕ) (u : Node n) :
    (network n).Reachable u (⟨0, by omega⟩ : Node n) := by
  induction u using WellFounded.induction (measure (fun x : Node n => x.val)).wf with
  | h i ih =>
    by_cases hi : i.val = 0
    · have heq : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [heq]
    by_cases hi' : i.val = 1
    · apply Adj.reachable
      simp [adj_iff,octagonAdj,hi']
    let w : Node n := ⟨i.val - 2, by omega⟩
    have hw : (network n).Adj i w := by
      rw [adj_iff]
      simp only [octagonAdj, Bool.or_eq_true, beq_iff_eq]
      left
      right
      dsimp [w]
      omega
    exact hw.reachable.trans (ih w (show w.val < i.val by dsimp [w]; omega))

private theorem nearAll {n : ℕ} (u v : Node n) : (network n).Reachable u v :=
  (toOrigin n u).trans (toOrigin n v).symm

private theorem reach_iff (n : ℕ) (u v : Node n) (k : ℕ) :
    reachOctagon n u v k = true ↔ ∃ p : (network n).Walk u v, p.length ≤ k := by
  induction k generalizing u with
  | zero =>
    rw [reachOctagon,beq_iff_eq]
    constructor
    · intro he
      have huv := Fin.ext he
      subst v
      exact ⟨.nil,by simp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ k ih =>
    rw [reachOctagon,Bool.or_eq_true,beq_iff_eq,List.any_eq_true]
    constructor
    · rintro (he|⟨w,hw,ha⟩)
      · have huv := Fin.ext he
        subst v
        exact ⟨.nil,by simp⟩
      · let z : Node n := ⟨w,List.mem_range.mp hw⟩
        obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp ha
        obtain ⟨p,hp⟩ := (ih z).mp h2
        exact ⟨Walk.cons (adj_iff.mpr h1) p,by simpa using hp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons a b c hab p =>
        exact Or.inr ⟨b.val,List.mem_range.mpr b.isLt,
          Bool.and_eq_true _ _ |>.mpr ⟨adj_iff.mp hab,(ih b).mpr ⟨p,by simpa using hp⟩⟩⟩

private theorem dist_network {n : ℕ} (u v : Node n) :
    octagonDistance n u v = (network n).dist u v := by
  let k := (network n).dist u v
  obtain ⟨p,hp⟩ := (nearAll u v).exists_walk_length_eq_dist
  have hk : k < 6 * n + 2 := by
    simpa [k,hp,Node] using (p.isPath_of_length_eq_dist hp).length_lt
  have he : (List.range (6*n+2)).find? (reachOctagon n u v) = some k := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨(reach_iff n u v k).mpr ⟨p,hp.le⟩,k,by simpa,by simp,?_⟩
    intro j hj
    rw [List.getElem_range]
    simp only [Bool.not_eq_true',← Bool.not_eq_true]
    intro hr
    obtain ⟨q,hq⟩ := (reach_iff n u v j).mp hr
    exact (Nat.not_le_of_lt hj) ((dist_le q).trans hq)
  exact congrArg (fun x => x.getD (6*n+2)) he

private theorem vertex_sum (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (((octagonVertices n).filter p).map f).sum =
      ∑ i : Node n, if p i then f i else 0 := by
  have h : ((octagonVertices n).filter p).toFinset =
      (Finset.range (6 * n + 2)).filter (fun i => p i = true) := by
    ext i
    simp [octagonVertices]
  rw [← List.sum_toFinset f ((show (octagonVertices n).Nodup from List.nodup_range).filter _),h,Finset.sum_filter]
  exact (Fin.sum_univ_eq_sum_range (fun i => if p i then f i else 0) _).symm

private theorem pairs {V : Type} [Fintype V] [LinearOrder V]
    (f : V → V → ℕ) (s : ∀ i j, f i j = f j i) (z : ∀ i, f i i = 0) :
    2 * (∑ i, ∑ j, if i < j then f i j else 0) = ∑ i, ∑ j, f i j := by
  rw [two_mul]
  conv => lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h
  · simp [h,not_lt_of_ge h.le]
  · subst j; simp [z]
  · simp [h,not_lt_of_ge h.le,s j i]

private theorem pair_map {V W : Type} [Fintype V] [Fintype W] [LinearOrder V] [LinearOrder W]
    (e : V ≃ W) (f : V → V → ℕ) (g : W → W → ℕ)
    (s : ∀ i j, g i j = g j i) (z : ∀ i, g i i = 0)
    (hf : ∀ i j, f i j = g (e i) (e j)) :
    (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ i, ∑ j, if i < j then g i j else 0 := by
  have sf : ∀ i j, f i j = f j i := fun i j => by rw [hf,hf j i,s]
  have zf : ∀ i, f i i = 0 := fun i => by rw [hf,z]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [pairs f sf zf,pairs g s z]
  apply Fintype.sum_equiv e
  intro i
  exact Fintype.sum_equiv e _ _ (hf i)

private theorem unpack (n : ℕ) (b : Bool) :
    totalDistance n b =
      ∑ i : Node n, ∑ j : Node n, if i < j then
        (network n).dist i j * (if b then octagonDegree n i * octagonDegree n j else 1)
        else 0 := by
  unfold totalDistance
  rw [← List.sum_toFinset _ (show (octagonVertices n).Nodup from List.nodup_range)]
  have he : (octagonVertices n).toFinset = Finset.range (6*n+2) := by
    ext i
    simp [octagonVertices]
  rw [he,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [vertex_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [decide_eq_true_eq,dist_network i j]
  rfl

private def renumber (n : ℕ) : Node n ≃ Node n where
  toFun i := ⟨if i.val % 2 = 0 then i.val / 2 else i.val / 2 + (3*n+1),by
    have hi := i.isLt
    split <;> omega⟩
  invFun j := ⟨if j.val < 3*n+1 then 2*j.val else 2*(j.val - (3*n+1))+1,by
    have hj := j.isLt
    split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    dsimp
    split_ifs <;> omega

open Audit.A1747s3

private theorem renumber_pos (n : ℕ) (i : Node n) :
    octPos n (renumber n i) = i.val / 2 := by
  simp only [octPos,renumber,Equiv.coe_fn_mk]
  split_ifs <;> omega

private theorem renumber_side (n : ℕ) (i : Node n) :
    octSide n (renumber n i) = decide (i.val % 2 = 0) := by
  simp only [octSide,renumber,Equiv.coe_fn_mk]
  apply decide_eq_decide.mpr
  split <;> omega

private theorem adj_change (n : ℕ) (i j : Node n) :
    octAdj n (renumber n i) (renumber n j) ↔ octagonAdj i j = true := by
  simp only [octAdj,renumber_pos,renumber_side,Nat.dist,octagonAdj,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_decide,ne_eq]
  omega

private def toOn (n : ℕ) : network n ≃g OnGraph n where
  toEquiv := renumber n
  map_rel_iff' := by
    intro i j
    exact adj_change n i j

private theorem degree_change (n : ℕ) (i : Node n) :
    octagonDegree n i = degOn n (renumber n i) := by
  let p := (octagonVertices n).filter (octagonAdj i)
  have h : (p.map (fun _ => (1 : ℕ))).sum = p.length := by simp
  change p.length = _
  rw [← h]
  unfold p
  rw [vertex_sum,degOn,Finset.card_filter]
  apply Fintype.sum_equiv (renumber n)
  intro j
  simp only [adj_change n i j]

private theorem total_eq (n : ℕ) : totalDistance n true = GutOn n := by
  rw [unpack]
  simp only [↓reduceIte]
  unfold GutOn
  simp only [Finset.sum_filter]
  refine pair_map (renumber n)
    (fun i j : Node n => (network n).dist i j * (octagonDegree n i * octagonDegree n j))
    (fun i j : Node n => degOn n i * degOn n j * (OnGraph n).dist i j) ?_ ?_ ?_
  · intro i j
    rw [mul_comm (degOn n i),dist_comm]
  · intro i; simp
  · intro i j
    rw [degree_change,degree_change,mul_comm]
    exact congrArg (fun d => degOn n (renumber n i) * degOn n (renumber n j) * d)
      ((toOn n).dist_eq i j).symm

theorem solution : Audit.A1747.claim_3 ↔ Audit.A1747s3.claim_1 := by
  unfold Audit.A1747.claim_3 Audit.A1747s3.claim_1
  simp only [total_eq]

end Sub.S1747s3
