import Mathlib
import Audit.A1747
import Audit.A1747s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1747s2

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

open Audit.A1747s2

private abbrev RowNode (n : ℕ) := Fin (2 * (3 * n + 1))
private def encodeRow (n : ℕ) : Node n ≃ RowNode n :=
  (renumber n).trans (finCongr (by omega))

private theorem rowLeft (n : ℕ) (i : Node n) :
    (encodeRow n i).val / (3*n+1) = i.val % 2 ∧
    (encodeRow n i).val % (3*n+1) = i.val / 2 := by
  have hi : i.val / 2 < 3*n+1 := by omega
  have he : (encodeRow n i).val =
      (if i.val % 2 = 0 then i.val / 2 else i.val / 2 + (3*n+1)) := rfl
  rw [he]
  split
  · rw [Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.add_div_right _ (by omega : 0 < 3*n+1),Nat.div_eq_of_lt hi,
        Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    omega

private theorem aligns (n : ℕ) (i j : Node n) :
    crossedAdj n (encodeRow n i) (encodeRow n j) ↔ (network n).Adj i j := by
  rw [adj_iff,crossedAdj,(rowLeft n i).1,(rowLeft n i).2,(rowLeft n j).1,(rowLeft n j).2]
  simp only [octagonAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  omega

private theorem walkRow {n : ℕ} {i j : Node n} (p : (network n).Walk i j) :
    CrossedWalk n (encodeRow n i) (encodeRow n j) p.length := by
  induction p with
  | nil => exact .refl _
  | cons h p ih => exact .step ((aligns n _ _).mpr h) ih

private theorem walkBack {n : ℕ} {x y : RowNode n} {k : ℕ} (p : CrossedWalk n x y k) :
    ∃ q : (network n).Walk ((encodeRow n).symm x) ((encodeRow n).symm y), q.length = k := by
  induction p with
  | refl => exact ⟨.nil,rfl⟩
  | @step a b c l ha _ ih =>
    obtain ⟨q,hq⟩ := ih
    have hadj : (network n).Adj ((encodeRow n).symm a) ((encodeRow n).symm b) := by
      rw [← aligns]
      simpa only [Equiv.apply_symm_apply] using ha
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

private theorem sameDistance (n : ℕ) (i j : Node n) :
    (network n).dist i j = crossedDistance n (encodeRow n i) (encodeRow n j) := by
  classical
  obtain ⟨p,hp⟩ := (nearAll i j).exists_walk_length_eq_dist
  have he : ∃ k, CrossedWalk n (encodeRow n i) (encodeRow n j) k :=
    ⟨p.length,walkRow p⟩
  unfold crossedDistance
  rw [dif_pos he]
  apply le_antisymm
  · obtain ⟨q,hq⟩ := walkBack (Nat.find_spec he)
    have t := (dist_le q).trans hq.le
    simpa only [Equiv.symm_apply_apply] using t
  · exact (Nat.find_min' he (walkRow p)).trans hp.le

private theorem total_eq (n : ℕ) : totalDistance n false = wienerIndex n := by
  rw [unpack]
  simp only [Bool.false_eq_true,↓reduceIte,mul_one]
  unfold wienerIndex
  refine pair_map (encodeRow n) (fun i j : Node n => (network n).dist i j)
    (fun x y : RowNode n => crossedDistance n x y) ?_ ?_ (sameDistance n)
  · intro x y
    obtain ⟨i,rfl⟩ := (encodeRow n).surjective x
    obtain ⟨j,rfl⟩ := (encodeRow n).surjective y
    rw [← sameDistance,← sameDistance,dist_comm]
  · intro x
    obtain ⟨i,rfl⟩ := (encodeRow n).surjective x
    rw [← sameDistance]
    simp

theorem solution : Audit.A1747.claim_2 ↔ Audit.A1747s2.claim_1 := by
  unfold Audit.A1747.claim_2 Audit.A1747s2.claim_1
  simp only [total_eq]

end Sub.S1747s2
