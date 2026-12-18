import Mathlib
import Audit.A3551
import Audit.A3551s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s3

open Finset

private theorem covered_iff {m : ℕ} (H : Finset (Finset (Fin m))) :
    (∀ v : Fin m, ∃ e ∈ H, v ∈ e) ↔ H.biUnion id = univ := by
  rw [Finset.eq_univ_iff_forall]
  exact forall_congr' fun v => (Finset.mem_biUnion (s := H) (t := id) (b := v)).symm

private theorem newEdges_eq {m : ℕ} (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) :
    Audit.A3551.extNewEdges H F = H.filter (fun e => ¬ e ⊆ F) := by
  unfold Audit.A3551.extNewEdges Audit.A3551.extInduced
  ext e
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
  constructor
  · intro ⟨he, hn⟩
    exact ⟨he, fun hs => hn ⟨he,hs⟩⟩
  · intro ⟨he, hn⟩
    exact ⟨he, fun hs => hn hs.2⟩

private theorem sameCount {r n m : ℕ} (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
    (φ : ↥F → Fin n) (J : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = r) :
    ((Audit.A3551.extEmbeddings (Finset.powersetCard r Finset.univ) H F φ).filter
      (fun ψ => ∃ e ∈ Audit.A3551.extNewEdges H F, e.image ψ ∈ J)).card =
      Set.ncard {ψ : Fin m → Fin n |
        Function.Injective ψ ∧ (∀ x : ↥F, ψ x = φ x) ∧
        ∃ f ∈ H, ¬ f ⊆ F ∧ Finset.image ψ f ∈ J} := by
  classical
  let embeddings := (Audit.A3551.extEmbeddings (Finset.powersetCard r Finset.univ) H F φ).filter
      (fun ψ => ∃ e ∈ Audit.A3551.extNewEdges H F, e.image ψ ∈ J)
  have he : (embeddings : Set (Fin m → Fin n)) = {ψ : Fin m → Fin n |
      Function.Injective ψ ∧ (∀ x : ↥F, ψ x = φ x) ∧
        ∃ f ∈ H, ¬ f ⊆ F ∧ Finset.image ψ f ∈ J} := by
    ext ψ
    change ψ ∈ embeddings ↔ _
    unfold embeddings Audit.A3551.extEmbeddings
    rw [Finset.mem_filter, Finset.mem_filter]
    change (_ ∧ _) ↔ (_ ∧ _ ∧ _)
    constructor
    · intro ⟨⟨_, hinj, hagree, _⟩, e, he, hj⟩
      have hm := Finset.mem_filter.mp ((newEdges_eq H F) ▸ he)
      exact ⟨hinj, hagree, e, hm.1, hm.2, hj⟩
    · intro ⟨hinj, hagree, e, he, hn, hj⟩
      refine ⟨⟨mem_univ _, hinj, hagree, ?_⟩, e,
        (newEdges_eq H F).symm ▸ Finset.mem_filter.mpr ⟨he, hn⟩, hj⟩
      intro f hf
      have hh := (Finset.mem_filter.mp ((newEdges_eq H F) ▸ hf)).1
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_image_of_injective f hinj).trans (hH f hh)⟩
  calc
    _ = (embeddings : Set (Fin m → Fin n)).ncard := (Set.ncard_coe_finset _).symm
    _ = _ := congrArg Set.ncard he

private theorem sameBound {r n m : ℕ} (c : ℝ) (H : Finset (Finset (Fin m)))
    (F : Finset (Fin m)) (φ : ↥F → Fin n) (J : Finset (Finset (Fin n)))
    (hH : ∀ e ∈ H, e.card = r) :
    ((((Audit.A3551.extEmbeddings (Finset.powersetCard r Finset.univ) H F φ).filter
      (fun ψ => ∃ e ∈ Audit.A3551.extNewEdges H F, e.image ψ ∈ J)).card : ℝ) <
      c * ((Audit.A3551.extNewEdges H F).card : ℝ) * (n : ℝ) ^ (Finset.univ \ F).card) ↔
    (Set.ncard {ψ : Fin m → Fin n | Function.Injective ψ ∧ (∀ x : ↥F, ψ x = φ x) ∧
        ∃ f ∈ H, ¬ f ⊆ F ∧ Finset.image ψ f ∈ J} : ℝ) <
      c * ((H.filter (fun f => ¬ f ⊆ F)).card : ℝ) * (n : ℝ) ^ (m - F.card) := by
  rw [sameCount H F φ J hH, newEdges_eq, Finset.card_sdiff_of_subset (subset_univ _),
      Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3551.claim_3 ↔ Audit.A3551s3.claim_1 := by
  constructor
  · intro h r n m c hr hc H F φ J hH hcover hφ hJ hcJ
    exact (sameBound c H F φ J hH).mp
      (h r n m c J H F φ hr ⟨hH, (covered_iff H).mpr hcover, hφ⟩ ⟨hc, hJ, hcJ⟩)
  · intro h r n m c J H F φ hr he hc
    exact (sameBound c H F φ J he.1).mpr
      (h r n m c hr hc.1 H F φ J he.1 ((covered_iff H).mp he.2.1) he.2.2 hc.2.1 hc.2.2)

end Sub.S3551s3
