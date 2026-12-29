import Mathlib
import Audit.A2861
import Audit.A2861s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2861s1

open Audit.A2861 Audit.A2861s1 Set

private theorem relabel {A B : Type} (e : A ≃ B)
    (h : ∀ G : Set (Set A),
      (∀ (r : ℕ) (c : A → Fin r), ∃ i : Fin r, ∃ S ∈ G, ∀ x ∈ S, c x = i) ↔
        ∃ U : Ultrafilter A, ∀ T ∈ U, ∃ S ∈ G, S ⊆ T) :
    ∀ G : Set (Set B),
      (∀ (r : ℕ) (c : B → Fin r), ∃ i : Fin r, ∃ S ∈ G, ∀ x ∈ S, c x = i) ↔
        ∃ U : Ultrafilter B, ∀ T ∈ U, ∃ S ∈ G, S ⊆ T := by
  intro G
  let F := {S : Set A | e '' S ∈ G}
  constructor
  · intro col
    have cF : ∀ (r : ℕ) (c : A → Fin r), ∃ i : Fin r, ∃ S ∈ F, ∀ x ∈ S, c x = i := by
      intro r c
      obtain ⟨i,T,mem,p⟩ := col r (c ∘ e.symm)
      refine ⟨i,e ⁻¹' T,?_,?_⟩
      · change e '' (e ⁻¹' T) ∈ G
        rwa [image_preimage_eq T e.surjective]
      · intro x hx
        simpa only [Function.comp_apply, e.symm_apply_apply] using p (e x) hx
    obtain ⟨U,p⟩ := (h F).mp cF
    refine ⟨U.map e,?_⟩
    intro T m
    obtain ⟨S,s,a⟩ := p (e ⁻¹' T) (Ultrafilter.mem_map.mp m)
    exact ⟨e '' S,s,image_subset_iff.mpr a⟩
  · rintro ⟨U,p⟩
    have uF : ∃ V : Ultrafilter A, ∀ T ∈ V, ∃ S ∈ F, S ⊆ T := by
      refine ⟨U.map e.symm,?_⟩
      intro T m
      obtain ⟨S,s,a⟩ := p (e.symm ⁻¹' T) (Ultrafilter.mem_map.mp m)
      refine ⟨e ⁻¹' S,?_,?_⟩
      · change e '' (e ⁻¹' S) ∈ G
        rwa [image_preimage_eq S e.surjective]
      · intro x hx
        have y : e.symm (e x) ∈ T := a hx
        rwa [e.symm_apply_apply] at y
    intro r c
    obtain ⟨i,T,mem,q⟩ := (h F).mpr uF r (c ∘ e)
    refine ⟨i,e '' T,mem,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact q x hx

private theorem partitions (G : Set (Set ℕ)) :
    (∀ (r : ℕ) (c : ℕ → Fin r), ∃ i : Fin r, ∃ S ∈ G, ∀ x ∈ S, c x = i) ↔
    (∀ (r : ℕ), 0 < r → ∀ (c : Fin r → Set ℕ), IsFinitePartition c →
      ∃ i : Fin r, ∃ S ∈ G, S ⊆ c i) := by
  constructor
  · intro h r _ c p
    choose f hf using p.1
    obtain ⟨i,S,a,q⟩ := h r f
    exact ⟨i,S,a, fun x hx => (q x hx) ▸ hf x⟩
  · intro h r f
    let c := fun i => {x | f x = i}
    have p : IsFinitePartition c :=
      ⟨fun x => ⟨f x,rfl⟩, fun x => ⟨f x,rfl, fun _ e => Eq.symm e⟩⟩
    exact h r (Nat.zero_le _ |>.trans_lt (f 0).isLt) c p

theorem solution : Audit.A2861.claim_1 ↔ Audit.A2861s1.claim_1 := by
  constructor
  · intro h G
    exact (partitions G).symm.trans (relabel Equiv.pnatEquivNat h G)
  · intro h
    exact relabel Equiv.pnatEquivNat.symm (fun G => (partitions G).trans (h G))

end Sub.S2861s1
