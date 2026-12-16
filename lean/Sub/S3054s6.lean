import Mathlib
import Audit.A3054
import Audit.A3054s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3054s6

theorem solution : Audit.A3054.claim_6 ↔ Audit.A3054s6.claim_1 := by
  classical
  have hclique_eq : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Audit.A3054.cliqueNum G = Audit.A3054s6.omegaNat G := by
    intro V _ _ G
    apply le_antisymm
    · unfold Audit.A3054.cliqueNum
      apply Finset.sup_le
      intro s _
      by_cases hs : G.IsClique (s : Set V)
      · rw [if_pos hs]
        unfold Audit.A3054s6.omegaNat
        apply Finset.le_sup
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro u hu v hv huv
        exact hs (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
      · rw [if_neg hs]
        exact Nat.zero_le _
    · unfold Audit.A3054s6.omegaNat
      apply Finset.sup_le
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hsC : G.IsClique (s : Set V) := by
        intro u hu v hv huv
        exact hs u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
      unfold Audit.A3054.cliqueNum
      have hle := Finset.le_sup (s := Finset.univ)
        (f := fun S : Finset V => if G.IsClique (S : Set V) then S.card else 0)
        (Finset.mem_univ s)
      rwa [if_pos hsC] at hle
  have homega_equiv : ∀ {V V' : Type} [Fintype V] [Fintype V'] (e : V ≃ V') (G : SimpleGraph V),
      Audit.A3054s6.omegaNat G = Audit.A3054s6.omegaNat (G.comap e.symm) := by
    intro V V' _ _ e G
    apply le_antisymm
    · unfold Audit.A3054s6.omegaNat
      apply Finset.sup_le
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hcard : (s.image e).card = s.card :=
        Finset.card_image_of_injective s e.injective
      rw [← hcard]
      apply Finset.le_sup
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu v hv huv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      have hne : u' ≠ v' := fun h => huv (by rw [h])
      have hadj := hs u' hu' v' hv' hne
      simpa using hadj
    · unfold Audit.A3054s6.omegaNat
      apply Finset.sup_le
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hcard : (s.image e.symm).card = s.card :=
        Finset.card_image_of_injective s e.symm.injective
      rw [← hcard]
      apply Finset.le_sup
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu v hv huv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      have hne : u' ≠ v' := fun h => huv (by rw [h])
      have hadj := hs u' hu' v' hv' hne
      simpa using hadj
  have hfree_equiv : ∀ {W V W' V' : Type} [Fintype W] [Fintype V]
      (eW : W ≃ W') (eV : V ≃ V') (H : SimpleGraph W) (G : SimpleGraph V),
      Audit.A3054s6.HFree G H ↔
        Audit.A3054.IsInducedFree (G.comap eV.symm) (H.comap eW.symm) := by
    intro W V W' V' _ _ eW eV H G
    constructor
    · intro hfree hbad
      obtain ⟨φ, hφ⟩ := hbad
      apply hfree
      refine ⟨fun u => eV.symm (φ (eW u)), ?_, ?_⟩
      · exact eV.symm.injective.comp (φ.injective.comp eW.injective)
      · intro u v
        simpa using (hφ (eW u) (eW v)).symm
    · intro hfree hbad
      obtain ⟨f, hinj, hadj⟩ := hbad
      apply hfree
      refine ⟨⟨fun x => eV (f (eW.symm x)), ?_⟩, ?_⟩
      · exact eV.injective.comp (hinj.comp eW.symm.injective)
      · intro x y
        simpa using (hadj (eW.symm x) (eW.symm y)).symm
  have hcomap_id : ∀ {V : Type} (G : SimpleGraph V), G.comap (Equiv.refl V).symm = G := by
    intro V G
    ext x y
    simp
  constructor
  · intro h6 W _ H
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    obtain ⟨δ, hδpos, hδ⟩ := h6 (Fintype.card W) (H.comap eW.symm)
    refine ⟨δ, hδpos, ?_⟩
    intro V _ G hfree hlt
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hfree' : Audit.A3054.IsInducedFree (G.comap eV.symm) (H.comap eW.symm) :=
      (hfree_equiv eW eV H G).mp hfree
    have hlt' : (Audit.A3054.cliqueNum (G.comap eV.symm) : ℝ) <
        ((Fintype.card V : ℕ) : ℝ) ^ δ := by
      simpa [hclique_eq (G.comap eV.symm), homega_equiv eV G] using hlt
    obtain ⟨A', B', hdisj, hA, hB, nanti⟩ :=
      hδ (Fintype.card V) (G.comap eV.symm) hfree' hlt'
    refine ⟨A'.image eV.symm, B'.image eV.symm, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', hb'eq⟩ := Finset.mem_image.mp hb
      have hab : b' = a' := eV.symm.injective hb'eq
      subst hab
      exact Finset.disjoint_left.mp hdisj ha' hb'
    · rw [Finset.card_image_of_injective _ eV.symm.injective]
      exact hA
    · rw [Finset.card_image_of_injective _ eV.symm.injective]
      exact hB
    · intro a ha b hb hadj
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact nanti a' ha' b' hb' hadj
  · intro h1 m H
    obtain ⟨δ, hδpos, hδ⟩ := h1 (Fin m) H
    refine ⟨δ, hδpos, ?_⟩
    intro n G hfreeInd hlt
    have hid := hfree_equiv (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) H G
    rw [hcomap_id, hcomap_id] at hid
    have hfree : Audit.A3054s6.HFree G H := hid.mpr hfreeInd
    have hlt' : (Audit.A3054s6.omegaNat G : ℝ) < (Fintype.card (Fin n) : ℝ) ^ δ := by
      simpa [Fintype.card_fin, hclique_eq G] using hlt
    obtain ⟨A, B, hdisj, hA, hB, nanti⟩ := hδ (Fin n) G hfree hlt'
    refine ⟨A, B, hdisj, ?_, ?_, ?_⟩
    · simpa [Fintype.card_fin] using hA
    · simpa [Fintype.card_fin] using hB
    · exact nanti

end Sub.S3054s6
