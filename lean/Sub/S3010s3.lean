import Mathlib
import Audit.A3010
import Audit.A3010s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3010s3

private lemma mem_rem_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ Audit.A3010.rem G S ↔ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v := by
  rw [Audit.A3010.mem_rem, Audit.A3010.mem_nbh]
  push_neg
  constructor
  · rintro ⟨hv, hu⟩
    exact ⟨hv, fun u hus hadj => hu u hus hadj.symm⟩
  · rintro ⟨hv, hu⟩
    exact ⟨hv, fun u hus hadj => hu u hus hadj.symm⟩

private lemma isolSetK_iff_isIsolatingK {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    Audit.A3010.IsolSetK G k S ↔ Audit.A3010s3.IsIsolatingK k G S := by
  classical
  simp only [Audit.A3010.IsolSetK, Audit.A3010.MaxDegOn, Audit.A3010s3.IsIsolatingK]
  constructor
  · intro h v hv hu
    have hmem : v ∈ Audit.A3010.rem G S := (mem_rem_iff G S v).mpr ⟨hv, hu⟩
    have hcard := h v hmem
    have hset :
        {w : Fin n | G.Adj v w ∧ w ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u w} =
          ↑(Audit.A3010.nbIn G (Audit.A3010.rem G S) v) := by
      ext w
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Audit.A3010.mem_nbIn, mem_rem_iff]
      tauto
    rw [hset, Set.ncard_coe_finset]
    exact hcard
  · intro h v hv
    obtain ⟨hvS, huS⟩ := (mem_rem_iff G S v).mp hv
    have hncard := h v hvS huS
    have hset :
        {w : Fin n | G.Adj v w ∧ w ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u w} =
          ↑(Audit.A3010.nbIn G (Audit.A3010.rem G S) v) := by
      ext w
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Audit.A3010.mem_nbIn, mem_rem_iff]
      tauto
    rw [hset, Set.ncard_coe_finset] at hncard
    exact hncard

private lemma iotak_eq_iotaK {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) :
    Audit.A3010.iotak G k = Audit.A3010s3.iotaK k G := by
  apply le_antisymm
  · obtain ⟨S, hcard, hiso⟩ := Audit.A3010.iotak_spec G k
    have hne : {m : ℕ | ∃ T : Finset (Fin n), Audit.A3010s3.IsIsolatingK k G T ∧ T.card = m}.Nonempty :=
      ⟨S.card, S, (isolSetK_iff_isIsolatingK k G S).mp hiso, rfl⟩
    obtain ⟨T, hTiso, hTcard⟩ := Nat.sInf_mem hne
    exact (Audit.A3010.iotak_le G k ((isolSetK_iff_isIsolatingK k G T).mpr hTiso)).trans_eq hTcard
  · obtain ⟨S, hcard, hiso⟩ := Audit.A3010.iotak_spec G k
    rw [← hcard]
    exact Nat.sInf_le ⟨S, (isolSetK_iff_isIsolatingK k G S).mp hiso, rfl⟩

private lemma compl_top_eq_bot (n : ℕ) : (⊤ᶜ : SimpleGraph (Fin n)) = ⊥ := by
  ext u v
  simp [SimpleGraph.compl_adj, SimpleGraph.top_adj, SimpleGraph.bot_adj]

theorem solution : Audit.A3010.claim_3 ↔ Audit.A3010s3.claim_1 := by
  simp only [Audit.A3010.claim_3, Audit.A3010s3.claim_1]
  refine forall₄_congr fun n k _ _ => ?_
  rw [iotak_eq_iotaK k (⊤ : SimpleGraph (Fin n)), iotak_eq_iotaK k (⊥ : SimpleGraph (Fin n)),
    compl_top_eq_bot n]
  exact and_comm

end Sub.S3010s3
