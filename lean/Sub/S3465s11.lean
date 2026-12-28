import Mathlib
import Audit.A3465
import Audit.A3465s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s11

open SimpleGraph Finset Audit.A3465 Audit.A3465s11
open scoped Classical

private theorem cycles {V : Type} (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) :
    containsCycle G k ↔ HasCycleOfLength V G k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  have nxt (i : Fin (m+2)) :
      (⟨(i.val+1)%(m+2),Nat.mod_lt _ (by omega)⟩ : Fin (m+2)) = i+1 := by
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_one]
  unfold containsCycle
  rw [← cycleGraph_isContained_iff hk]
  constructor
  · rintro ⟨f⟩
    refine ⟨hk, f.toHom, f.injective, fun i => f.toHom.map_rel' ?_⟩
    rw [nxt, cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left i 1)
  · rintro ⟨_,f,inj,adj⟩
    have step (i : Fin (m+2)) : G.Adj (f i) (f (i+1)) := by
      rw [← nxt]
      exact adj i
    refine ⟨⟨f, ?_⟩, inj⟩
    intro i j h
    rw [cycleGraph_adj,sub_eq_iff_eq_add',sub_eq_iff_eq_add'] at h
    rcases h with rfl|rfl
    · exact (step _).symm
    · exact step _

private theorem cycleBound {V : Type} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (h : HasCycleOfLength V G k) : k ≤ Fintype.card V := by
  obtain ⟨_, f, inj,_⟩ := h
  simpa using Fintype.card_le_of_injective f inj

private theorem allCycles {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) : isPancyclic G ↔ Pancyclic V G := by
  constructor
  · intro h
    have all (k : ℕ) (p : 3 ≤ k) (q : k ≤ Fintype.card V) :=
      (cycles G k p).mp (h k p q)
    have small : IsGirth V G 3 := by
      refine ⟨all 3 le_rfl hn, ?_⟩
      rintro k lt ⟨b,_⟩
      omega
    have big : IsCircumference V G (Fintype.card V) :=
      ⟨all _ hn le_rfl, fun _ lt e => lt.not_ge (cycleBound e)⟩
    exact ⟨⟨3,_,small,big,all⟩,small,big⟩
  · rintro ⟨⟨g,c,hg,hc,all⟩,s,b⟩ k p q
    have low : g ≤ 3 := le_of_not_gt (fun t => hg.2 3 t s.1)
    have high : Fintype.card V ≤ c := le_of_not_gt (fun t => hc.2 _ t b.1)
    exact (cycles G k p).mpr (all k (low.trans p) (q.trans high))

private theorem bip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    isCompleteBalancedBipartite G ↔
      ∃ r : ℕ, Fintype.card V = 2 * r ∧ IsKRR V G r := by
  constructor
  · rintro ⟨r,A,B,card,dis,cover,a,b,adj⟩
    refine ⟨r,card,A,B,?_,?_,?_,?_,adj⟩
    · intro x
      exact mem_union.mp (cover.symm ▸ mem_univ x : x ∈ A ∪ B)
    · exact fun x hx => Finset.disjoint_left.mp dis hx.1 hx.2
    · change Nat.card (↥(A : Set V)) = r
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,a]
    · change Nat.card (↥(B : Set V)) = r
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,b]
  · rintro ⟨r,card,A,B,cover,dis,a,b,adj⟩
    refine ⟨r,A.toFinset,B.toFinset,card,?_,?_,?_,?_,?_⟩
    · simp only [Finset.disjoint_left,Set.mem_toFinset]
      exact fun {x} hx hy => dis x ⟨hx,hy⟩
    · ext x
      simpa using cover x
    · simpa [Nat.card_eq_fintype_card] using a
    · simpa [Nat.card_eq_fintype_card] using b
    · simpa only [Set.mem_toFinset] using adj

private theorem degrees {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V : ℝ)/2 ≤ (G.minDegree : ℝ) ↔
      ∀ v : V, Fintype.card V ≤ 2 * Nat.card {w : V // G.Adj v w} := by
  have count (v : V) : Nat.card {w : V // G.Adj v w} = G.degree v := by
    change Nat.card (G.neighborSet v) = G.degree v
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  simp_rw [count]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  constructor
  · intro h v
    have d : Fintype.card V ≤ 2 * G.minDegree := by exact_mod_cast h
    exact d.trans (Nat.mul_le_mul_left _ (G.minDegree_le_degree v))
  · intro h
    cases isEmpty_or_nonempty V with
    | inl e => simp
    | inr e =>
      obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
      rw [hv]
      exact_mod_cast h v

private theorem tiny {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lt : Fintype.card V < 3)
    (d : (Fintype.card V : ℝ)/2 ≤ (G.minDegree : ℝ)) :
    isCompleteBalancedBipartite G := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    refine ⟨0,∅,∅,by simp,by simp,?_,rfl,rfl,fun x => isEmptyElim x⟩
    ext x
    exact isEmptyElim x
  | inr e =>
    have high : Fintype.card V ≤ 2 * G.minDegree := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm] at d
      exact_mod_cast d
    obtain ⟨z⟩ := e
    have lo := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨z⟩)
    have two : Fintype.card V = 2 := by
      have := G.minDegree_le_degree z
      have := G.degree_lt_card_verts z
      omega
    obtain ⟨x,y,ne,un⟩ := card_eq_two.mp (show (univ : Finset V).card = 2 by simpa)
    have xy (v : V) : v = x ∨ v = y := by
      have h := mem_univ v
      rw [un] at h
      simpa using h
    have pd := G.minDegree_le_degree x
    obtain ⟨w,ew⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
    have edge : G.Adj x y := (Or.resolve_left (xy w) ew.ne.symm) ▸ ew
    refine ⟨1,{x},{y},two,by simp [ne],by rw [un]; simp,by simp,by simp,?_⟩
    intro u v
    rcases xy u with rfl|rfl <;> rcases xy v with rfl|rfl <;>
      simp [edge,edge.symm,ne,ne.symm]

theorem solution : Audit.A3465.claim_11 ↔ Audit.A3465s11.claim_1 := by
  constructor
  · intro h n V inst G card d
    subst n
    have hd := (degrees G).mpr d
    by_cases hn : 3 ≤ Fintype.card V
    · exact (h V G hd).imp (allCycles G hn).mp (bip G).mp
    · exact Or.inr ((bip G).mp (tiny G (by omega) hd))
  · intro h V inst dec G rel d
    rcases h _ V G rfl ((degrees G).mp d) with good|kr
    · have low := cycleBound good.2.1.1
      exact Or.inl ((allCycles G low).mpr good)
    · exact Or.inr ((bip G).mpr kr)

end Sub.S3465s11
