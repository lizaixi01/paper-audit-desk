import Audit.A4337
import Audit.A4337s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4337s23

theorem bridge {V : Type} [DecidableEq V] (P : List V → Prop) (Q : Finset V → Prop)
    (m : ℕ) (hmpos : 0 < m) (rel : ∀ D, P D ↔ Q D.toFinset) :
    Audit.A4337.MinimumSize P m ↔ sInf {k : ℕ | ∃ S : Finset V, Q S ∧ S.card = k} = m := by
  let K : Set ℕ := {k : ℕ | ∃ S : Finset V, Q S ∧ S.card = k}
  change Audit.A4337.MinimumSize P m ↔ sInf K = m
  constructor
  · rintro ⟨⟨D,hd,hp,hlen⟩,hmin⟩
    have hm : m ∈ K := ⟨D.toFinset, (rel D).mp hp, (List.toFinset_card_of_nodup hd).trans hlen⟩
    apply le_antisymm (Nat.sInf_le hm)
    apply le_csInf ⟨m,hm⟩
    intro k hk
    obtain ⟨S,hS,hsize⟩ := hk
    have hp' : P S.toList := (rel S.toList).mpr (by rw [Finset.toList_toFinset]; exact hS)
    rw [← hsize, ← Finset.length_toList]
    exact hmin S.toList S.nodup_toList hp'
  · intro hm
    have hn : K.Nonempty := by
      by_contra hi
      have he : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hi
      rw [he, Nat.sInf_empty] at hm
      exact (Nat.ne_of_gt hmpos) hm.symm
    have mem : m ∈ K := by rw [← hm]; exact Nat.sInf_mem hn
    obtain ⟨S,hS,hsize⟩ := mem
    have hp : P S.toList := (rel S.toList).mpr (by rw [Finset.toList_toFinset]; exact hS)
    refine ⟨⟨S.toList,S.nodup_toList,hp,S.length_toList.trans hsize⟩,?_⟩
    intro E hd hE
    have he : E.length ∈ K := ⟨E.toFinset, (rel E).mp hE, List.toFinset_card_of_nodup hd⟩
    rw [← hm]
    exact Nat.sInf_le he

theorem domBridge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : ℕ) (hmpos : 0 < m) :
    Audit.A4337.MinimumSize (Audit.A4337.Dominates G.Adj) m ↔ Audit.A4337s23.domNum G = m := by
  unfold Audit.A4337s23.domNum
  apply bridge _ _ m hmpos
  intro D
  constructor
  · intro h v
    rcases h v with hv | ⟨u,hu,hadj⟩
    · exact Or.inl (List.mem_toFinset.mpr hv)
    · exact Or.inr ⟨u,List.mem_toFinset.mpr hu,hadj.symm⟩
  · intro h v
    rcases h v with hv | ⟨u,hu,hadj⟩
    · exact Or.inl (List.mem_toFinset.mp hv)
    · exact Or.inr ⟨u,List.mem_toFinset.mp hu,hadj.symm⟩

theorem totalBridge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : ℕ) (hmpos : 0 < m) :
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates G.Adj) m ↔ Audit.A4337s23.totalDomNum G = m := by
  unfold Audit.A4337s23.totalDomNum
  apply bridge _ _ m hmpos
  intro D
  constructor
  · intro h v
    obtain ⟨u,hu,hadj⟩ := h v
    exact ⟨u,List.mem_toFinset.mpr hu,hadj.symm⟩
  · intro h v
    obtain ⟨u,hu,hadj⟩ := h v
    exact ⟨u,List.mem_toFinset.mp hu,hadj.symm⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4337.claim_23 ↔ Audit.A4337s23.claim_1 := by
  change
    Audit.A4337.MinimumSize (Audit.A4337.Dominates (Audit.A4337s23.pathGraph 3).Adj) 2 ∧
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337s23.cartProd (Audit.A4337s23.pathGraph 3) (Audit.A4337s23.completeGraph 3)).Adj) 4 ∧
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337s23.cartProd (Audit.A4337s23.pathGraph 3) (Audit.A4337s23.pathGraph 3)).Adj) 4 ∧
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337s23.cartProd (Audit.A4337s23.pathGraph 3) (Audit.A4337s23.completeGraph 4)).Adj) 4 ∧
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337s23.cartProd (Audit.A4337s23.pathGraph 3) (Audit.A4337s23.pathGraph 4)).Adj) 6 ↔ _
  unfold Audit.A4337s23.claim_1
  exact and_congr (domBridge _ 2 (Nat.succ_pos 1))
    (and_congr (totalBridge _ 4 (Nat.succ_pos 3))
      (and_congr (totalBridge _ 4 (Nat.succ_pos 3))
        (and_congr (totalBridge _ 4 (Nat.succ_pos 3)) (totalBridge _ 6 (Nat.succ_pos 5)))))

end Sub.S4337s23
