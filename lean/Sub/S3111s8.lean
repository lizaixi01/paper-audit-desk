import Mathlib
import Audit.A3111
import Audit.A3111s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s8

open Finset SimpleGraph Audit.A3111 Audit.A3111s8

private theorem nextAdj {r : ℕ} (a b : Fin (r+3)) :
    (cycleGraph (r+3)).Adj a b ↔ a = b+1 ∨ b = a+1 := by
  rw [cycleGraph_adj,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm (1 : Fin (r+3)) b,add_comm (1 : Fin (r+3)) a]

private theorem notSame {r : ℕ} (x : Fin (r+3)) : x ≠ x+1 :=
  ((nextAdj x _).mpr (Or.inr rfl)).ne

private theorem notBack {r : ℕ} (x y : Fin (r+3)) (a : x = y+1) (b : y = x+1) : False := by
  have ha := congrArg Fin.val a
  have hb := congrArg Fin.val b
  rw [Fin.val_add_one] at ha hb
  simp only [Fin.ext_iff,Fin.val_last] at ha hb
  split at ha <;> split at hb <;> omega

private theorem edgeInj {r : ℕ} (x y : Fin (r+3))
    (e : ({x,x+1} : Finset _) = {y,y+1}) : x = y := by
  have h : x ∈ ({y,y+1} : Finset _) := by rw [← e];simp
  have k : y ∈ ({x,x+1} : Finset _) := by rw [e];simp
  simp only [mem_insert,mem_singleton] at h k
  rcases h with eq|h
  · exact eq
  rcases k with eq|k
  · exact eq.symm
  exact (notBack _ _ h k).elim

private theorem form (r : ℕ) :
    IsCycleGraph (r+3) (cycleGraph (r+3)) ∧
      IsEdgeEnumeration (r+3) (cycleGraph (r+3)) (fun i => {i,i+1}) := by
  refine ⟨⟨by omega,?_,?_⟩,?_,?_⟩
  · exact fun u v => (reachable_iff_reflTransGen u v).mp (preconnected_cycleGraph u v)
  · intro v
    refine ⟨v-1,v+1,?_,(nextAdj _ _).mpr (Or.inl (sub_add_cancel _ _).symm),
      (nextAdj _ _).mpr (Or.inr rfl),?_⟩
    · intro eq
      exact notBack v (v-1) (sub_add_cancel _ _).symm eq
    · intro w h
      rcases (nextAdj _ _).mp h with hw|hw
      · exact Or.inl (eq_sub_iff_add_eq.mpr hw.symm)
      · exact Or.inr hw
  · intro j
    refine ⟨card_pair (notSame j),?_⟩
    intro u hu v hv hn
    simp only [mem_insert,mem_singleton] at hu hv
    rw [nextAdj]
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all
  · intro u v h
    obtain ⟨j,hj⟩ : ∃ j : Fin (r+3), ({u,v} : Finset _) = {j,j+1} := by
      rcases (nextAdj _ _).mp h with a|b
      · exact ⟨v,by rw [a,pair_comm]⟩
      · exact ⟨u,by rw [b]⟩
    refine ⟨j,?_,?_⟩
    · change u ∈ ({j,j+1} : Finset _) ∧ v ∈ ({j,j+1} : Finset _)
      rw [← hj]
      simp
    · intro k hk
      apply edgeInj
      rw [← hj]
      symm
      apply eq_of_subset_of_card_le
      · intro a ha
        simp only [mem_insert,mem_singleton] at ha
        exact ha.elim (fun eq => eq.symm ▸ hk.1) (fun eq => eq.symm ▸ hk.2)
      · rw [card_pair h.ne,card_pair (notSame k)]

private theorem cyclic {r : ℕ} {G : SimpleGraph (Fin (r+3))} (h : IsCycleGraph (r+3) G) :
    ∃ p : Equiv.Perm (Fin (r+3)), ∀ i, G.Adj (p i) (p (i+1)) := by
  have c : G.IsCycles := by
    intro v _
    obtain ⟨a,b,ne,ha,hb,all⟩ := h.2.2 v
    apply Set.ncard_eq_two.mpr
    refine ⟨a,b,ne,?_⟩
    ext x
    simp only [mem_neighborSet,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact ⟨all x,fun hx => hx.elim (fun t => t.symm ▸ ha) (fun t => t.symm ▸ hb)⟩
  obtain ⟨a,_,_,ha,_,_⟩ := h.2.2 0
  obtain ⟨P,hp,hs⟩ := c.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk 0) (v := 0) rfl ⟨a,ha⟩
  have hamilton : P.IsHamiltonianCycle := by
    apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    refine ⟨hp,?_⟩
    intro v
    rw [← Walk.mem_verts_toSubgraph,hs,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
    exact (reachable_iff_reflTransGen v 0).mpr (h.2.1 _ _)
  have len := (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hamilton).2
  rw [Fintype.card_fin] at len
  obtain ⟨j⟩ := (cycleGraph_isContained_iff (G := G) (show 2 < r+3 by omega)).mpr ⟨0,P,hp,len⟩
  refine ⟨Equiv.ofBijective j.toHom ((Fintype.bijective_iff_injective_and_card _).mpr ⟨j.injective,rfl⟩),?_⟩
  intro i
  exact j.toHom.map_adj ((nextAdj i _).mpr (Or.inr rfl))

private theorem entry {r : ℕ} (i j : Fin (r+3)) :
    cycleN r i j = if i = j ∨ i = j+1 then 1 else 0 := by
  change cycleEntry _ _ _ = _
  unfold cycleEntry
  have eq : i.val = j.val ∨ i.val = j.val + 1 ∧ j.val + 1 < r+3 ∨
      j.val + 1 = r+3 ∧ i.val = 0 ↔ i = j ∨ i = j+1 := by
    simp only [Fin.ext_iff,Fin.val_add_one,Fin.val_last]
    split <;> omega
  simp only [eq]

private theorem ordered {r : ℕ} {G : SimpleGraph (Fin (r+3))} {e : Fin (r+3) → Finset (Fin (r+3))}
    (h : IsCycleGraph (r+3) G) (he : IsEdgeEnumeration (r+3) G e) :
    relabelN ((incidenceMatrix _ e).map (Int.castRingHom ℝ)) (cycleN r) := by
  obtain ⟨p,hp⟩ := cyclic h
  have ex (i) : ∃ j, e j = {p i,p (i+1)} := by
    obtain ⟨j,⟨hi,hj⟩,_⟩ := he.2 _ _ (hp i)
    refine ⟨j,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      exact hx.elim (fun t => t.symm ▸ hi) (fun t => t.symm ▸ hj)
    · rw [(he.1 _).1,card_pair (hp i).ne]
  choose q hq using ex
  have inj : Function.Injective q := by
    intro i j hij
    apply edgeInj
    apply Finset.map_injective p.toEmbedding
    have eg := (hq i).symm.trans ((congrArg e hij).trans (hq j))
    simpa using eg
  let b := Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨p,b,?_⟩
  ext i j
  rw [entry]
  change (Int.castRingHom ℝ) (incidenceMatrix _ e (p i) (q j)) = _
  simp [incidenceMatrix,hq,p.injective.eq_iff]

private def good (n : ℕ) (x : ℝ) :=
  (Odd n → x = 2 ∨ x = -2) ∧ (Even n → x = 0)

private theorem perm {n : ℕ} (M N : GM n n) (h : relabelN M N) :
    good n M.det ↔ good n N.det := by
  obtain ⟨p,q,rfl⟩ := h
  have eq : M.submatrix p q = (M.submatrix p id).submatrix id q := rfl
  rw [eq,Matrix.det_permute',Matrix.det_permute]
  have neg (a : ℝ) : good n (-a) ↔ good n a := by
    unfold good
    have e : -a = (2 : ℝ) ↔ a = -2 := by constructor <;> intro h <;> linarith
    simp only [e,neg_inj,neg_eq_zero,or_comm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp|hp <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with hq|hq <;> simp [hp,hq,neg]

private theorem liftDet {n} (M : Matrix (Fin n) (Fin n) ℤ) :
    good n (M.map (Int.castRingHom ℝ)).det ↔
      (Odd n → M.det = 2 ∨ M.det = -2) ∧ (Even n → M.det = 0) := by
  have e : (M.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) M.det :=
    ((Int.castRingHom ℝ).map_det M).symm
  rw [e]
  change good n (M.det : ℝ) ↔ _
  unfold good
  push_cast
  norm_cast

theorem solution : Audit.A3111.claim_8 ↔ Audit.A3111s8.claim_1 := by
  constructor
  · intro h n G e hg he
    obtain ⟨r,rfl⟩ : ∃ r, n = r+3 := ⟨n-3,by have := hg.1;omega⟩
    exact (liftDet _).mp (h r _ (ordered hg he))
  · intro h r N hn
    obtain ⟨hg,he⟩ := form r
    have hr := (liftDet _).mpr (h _ _ _ hg he)
    exact (perm _ _ hn).mpr ((perm _ _ (ordered hg he)).mp hr)

end Sub.S3111s8
