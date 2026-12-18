import Audit.A3140
import Audit.A3140s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3140s7

private theorem special_agrees (p m : ℕ) {F : Type} [Field F] (π : F → F) :
    Audit.A3140.IsPlanarAB p m π ↔ Audit.A3140s7.specialFamily p m π := by
  constructor
  · rintro (h | ⟨k,hk,h⟩)
    · exact Or.inl (congrFun h)
    · exact Or.inr ⟨k,hk,congrFun h⟩
  · rintro (h | ⟨k,hk,h⟩)
    · exact Or.inl (funext h)
    · exact Or.inr ⟨k,hk,funext h⟩

private theorem planar_agrees (p m : ℕ) {F : Type} [Field F] (π : F → F) :
    Audit.A3140.IsPlanarListed p m π ↔ Audit.A3140s7.planarFamily p m π := by
  constructor
  · rintro (h | ⟨hp,hm,h⟩ | ⟨hp,hm,u,hu,h⟩ | ⟨k,s,u,hm,hk,hmod,hs,ho,hprim,h⟩)
    · exact Or.inl ((special_agrees p m π).mp h)
    · exact Or.inr (Or.inl ⟨hp,hm,congrFun h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp,hm,u,hu,congrFun h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k,s,u,hm,hk,hmod,hs,ho,hprim,congrFun h⟩))
  · rintro (h | ⟨hp,hm,h⟩ | ⟨hp,hm,u,hu,h⟩ | ⟨k,s,u,hm,hk,hmod,hs,ho,hprim,h⟩)
    · exact Or.inl ((special_agrees p m π).mpr h)
    · exact Or.inr (Or.inl ⟨hp,hm,funext h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp,hm,u,hu,funext h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k,s,u,hm,hk,hmod,hs,ho,hprim,funext h⟩))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3140.claim_7 ↔ Audit.A3140s7.claim_1 := by
  unfold Audit.A3140.claim_7 Audit.A3140s7.claim_1
  dsimp only
  constructor
  · intro h p m _ hp hm F _ _ _ hc π c hπ hn
    have h' := h p m hp hm F hc π ((planar_agrees _ _ _).mpr hπ) c hn
    refine ⟨h'.1,?_⟩
    intro he
    obtain ⟨ε,hε,h1,h2,h3,h4,hs⟩ := h'.2 he
    exact ⟨ε,hε,⟨h1,h2,h3,h4⟩,fun hh => hs ((special_agrees _ _ _).mpr hh)⟩
  · intro h p m _ hp hm F _ _ _ hc π hπ c hn
    have h' := h p m hp hm F hc π c ((planar_agrees _ _ _).mp hπ) hn
    refine ⟨h'.1,?_⟩
    intro he
    obtain ⟨ε,hε,⟨h1,h2,h3,h4⟩,hs⟩ := h'.2 he
    exact ⟨ε,hε,h1,h2,h3,h4,fun hh => hs ((special_agrees _ _ _).mp hh)⟩

end Sub.S3140s7
