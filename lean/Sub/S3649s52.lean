import Audit.A3649
import Audit.A3649s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s52

private theorem real_bound (n d k l : ℕ) :
    ((d : ℤ) ^ 2 - (d : ℤ) * ((k : ℤ) - (l : ℤ) + 1) > (l : ℤ) * ((n : ℤ) - 1)) ↔
    (d : ℝ) ^ 2 - (d : ℝ) * Audit.A3649.coeffA k l > Audit.A3649.coeffB n l := by
  unfold Audit.A3649.coeffA Audit.A3649.coeffB
  change (l : ℤ) * ((n : ℤ) - 1) < (d : ℤ) ^ 2 - (d : ℤ) * ((k : ℤ) - (l : ℤ) + 1) ↔
    ((n : ℝ) - 1) * (l : ℝ) < (d : ℝ) ^ 2 - (d : ℝ) * ((k : ℝ) + 1 - (l : ℝ))
  rw [← Int.cast_lt (R := ℝ)]
  rw [Int.cast_sub, Int.cast_mul ((l : ℤ)) ((n : ℤ) - 1), Int.cast_sub (n : ℤ) 1,
    Int.cast_pow, Int.cast_mul (d : ℤ) ((k : ℤ) - (l : ℤ) + 1), Int.cast_add,
    Int.cast_sub (k : ℤ) (l : ℤ), Int.cast_one, Int.cast_natCast d, Int.cast_natCast k,
    Int.cast_natCast l, Int.cast_natCast n, sub_add_eq_add_sub, mul_comm (l : ℝ) ((n : ℝ) - 1)]

private theorem common_count {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Audit.A3649s52.commonNeighborCount G u v = Audit.A3649.cn G u v := by
  unfold Audit.A3649s52.commonNeighborCount Audit.A3649.cn
  exact Nat.card_eq_fintype_card

private theorem degree_count {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Audit.A3649s52.vertexDegreeCount G u = G.degree u := by
  unfold Audit.A3649s52.vertexDegreeCount
  change Nat.card (G.neighborSet u) = G.degree u
  exact Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree u)

private theorem iso_common_count {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (i : G ≃g H) (u v : V) :
    Audit.A3649s52.commonNeighborCount G u v = Audit.A3649s52.commonNeighborCount H (i u) (i v) := by
  unfold Audit.A3649s52.commonNeighborCount
  exact Nat.card_congr (i.toEquiv.subtypeEquiv fun _ => i.map_adj_iff.symm.and i.map_adj_iff.symm)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3649.claim_52 ↔ Audit.A3649s52.claim_1 := by
  unfold Audit.A3649.claim_52 Audit.A3649s52.claim_1
  constructor
  · intro first n k l d G hkl hc hd hcounts
    classical
    haveI : Nonempty (Fin n) := hc.nonempty
    have hreg : G.IsRegularOfDegree d := fun u => (degree_count G u).symm.trans (hd u)
    have hsrg : G.IsSRGWith (Fintype.card (Fin n)) d k l := by
      refine ⟨rfl, hreg, ?_, ?_⟩
      · intro u v ha
        exact (common_count G u v).symm.trans ((hcounts u v ha.ne).1 ha)
      · intro u v huv ha
        exact (common_count G u v).symm.trans ((hcounts u v huv).2 ha)
    have bound := (first (Fin n) G d k l hkl hc hsrg).1
    rw [hreg.maxDegree_eq, Fintype.card_fin] at bound
    exact ⟨(real_bound n d k l).mpr bound, hcounts⟩
  · intro second V fv nv dv G da d k l hkl hc hsrg
    let e := Fintype.equivFin V
    let H := G.comap e.symm
    let i : H ≃g G := SimpleGraph.Iso.comap e.symm G
    haveI : DecidableRel H.Adj := fun u v => da (i u) (i v)
    have hd (u : Fin (Fintype.card V)) : Audit.A3649s52.vertexDegreeCount H u = d := by
      rw [degree_count, ← i.degree_eq u, hsrg.regular.degree_eq]
    have hcounts (u v : Fin (Fintype.card V)) (hne : u ≠ v) :
        (H.Adj u v → Audit.A3649s52.commonNeighborCount H u v = k) ∧
        (¬ H.Adj u v → Audit.A3649s52.commonNeighborCount H u v = l) := by
      rw [iso_common_count i u v, common_count]
      constructor
      · intro ha
        exact hsrg.of_adj _ _ (i.map_adj_iff.mpr ha)
      · intro ha
        exact hsrg.of_not_adj (i.injective.ne hne) (fun hadj => ha (i.map_adj_iff.mp hadj))
    have bound := (second (Fintype.card V) k l d H hkl (i.connected_iff.mpr hc) hd hcounts).1
    refine ⟨?_, ?_⟩
    · rw [hsrg.regular.maxDegree_eq]
      exact (real_bound _ _ _ _).mp bound
    · intro u v hne
      by_cases ha : G.Adj u v
      · rw [if_pos ha]
        exact hsrg.of_adj u v ha
      · rw [if_neg ha]
        exact hsrg.of_not_adj hne ha

end Sub.S3649s52
