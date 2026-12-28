import Mathlib
import Audit.A2947
import Audit.A2947s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s8

open Audit.A2947

theorem solution : Audit.A2947.claim_8 ↔ Audit.A2947s8.claim_1 := by
  classical
  have orderCounts {k n : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) (x : Fin n)
      (S : Finset (Fin n)) (hs : Finset.univ.image f = S) :
      (S.filter (· < x)).card = (Finset.univ.filter (fun i => f i < x)).card := by
    rw [← hs, Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  have images {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n))
      (a b : Fin k → Fin n) (he : ∀ i, τ (a i) = b (π i)) :
      Finset.univ.image b = (Finset.univ.image a).image τ := by
    ext y
    simp only [Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, he]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨π.symm j, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨π i, rfl⟩
  have mesh {n : ℕ} (τ : Equiv.Perm (Fin n)) (p : Audit.A2947s8.MeshPattern) :
      (meshOccs p.k p.perm p.shaded n τ).Nonempty ↔ Audit.A2947s8.meshOccurs p τ := by
    constructor
    · rintro ⟨S, hS⟩
      obtain ⟨hc, ho, hb⟩ := (Finset.mem_filter.mp hS).2
      let a : Fin p.k → Fin n := S.orderEmbOfFin hc
      let b : Fin p.k → Fin n := fun j => τ (a (p.perm.symm j))
      have ha : StrictMono a := (S.orderEmbOfFin hc).strictMono
      have he (i) : τ (a i) = b (p.perm i) := by simp [b]
      have hm : StrictMono b := by
        intro i j hij
        exact (ho _ _).mpr (by simpa using hij)
      have hs : Finset.univ.image a = S := Finset.image_orderEmbOfFin_univ S hc
      have ht : Finset.univ.image b = S.image τ := (images p.perm τ a b he).trans (congrArg (Finset.image τ) hs)
      refine ⟨a, b, (fun _ _ h => ha h), (fun _ _ h => hm h), he, ?_⟩
      rintro ⟨u, v⟩ huv x hax _ ⟨hu, hv⟩
      have hx : x ∉ S := by
        rw [← hs]
        rintro h
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        exact hax i hi
      apply hb x hx
      have e₁ : boxCoord S hc x = u := Fin.ext ((orderCounts a ha x S hs).trans hu)
      have e₂ : boxCoord (S.image τ) (by rw [Finset.card_image_of_injective S τ.injective, hc]) (τ x) = v :=
        Fin.ext ((orderCounts b hm (τ x) _ ht).trans hv)
      rw [e₁, e₂]
      exact huv
    · rintro ⟨a, b, ha, hm, he, hb⟩
      have hma : StrictMono a := fun {_ _} h => ha _ _ h
      have hmb : StrictMono b := fun {_ _} h => hm _ _ h
      let S := Finset.univ.image a
      have hc : S.card = p.k := by
        unfold S
        rw [Finset.card_image_of_injective _ hma.injective]
        simp
      have ea : a = ⇑(S.orderEmbOfFin hc) :=
        Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)) hma
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩,
        hc, ?_, ?_⟩⟩
      · intro i j
        change τ (S.orderEmbOfFin hc i) < τ (S.orderEmbOfFin hc j) ↔ _
        rw [← ea, he, he, hmb.lt_iff_lt]
      · intro x hx hxbox
        have ax (i) : a i ≠ x := fun eq => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, eq⟩)
        have bx (j) : b j ≠ τ x := by
          intro h
          exact ax (p.perm.symm j) (τ.injective (by rw [he, Equiv.apply_symm_apply, h]))
        apply hb _ hxbox x ax bx
        exact ⟨(orderCounts a hma x S rfl).symm,
          (orderCounts b hmb (τ x) (S.image τ) (images p.perm τ a b he)).symm⟩
  have first (n : ℕ) :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => meshCount 3 pat321 andreR n τ = 0).card =
        Audit.A2947s8.andreAvoidingCount n := by
    rw [Audit.A2947s8.andreAvoidingCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    apply Finset.filter_congr
    intro τ _
    simp only [meshCount, ← mesh,
      ← Finset.card_pos, not_lt, Nat.le_zero]
    rfl
  have second (n : ℕ) : eulerNum n = Audit.A2947s8.eulerNumber n := by
    rw [eulerNum, Audit.A2947s8.eulerNumber, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Audit.A2947.isAlternating,
      Audit.A2947s8.isAlternating, Nat.even_iff, gt_iff_lt]
  unfold Audit.A2947.claim_8 Audit.A2947s8.claim_1
  exact forall_congr' (fun n => by rw [first, second])

end Sub.S2947s8
