import Mathlib
import Audit.A5056
import Audit.A5056s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5056s16

-- Structural revalidation and bounded arithmetic normalization of Sub.S7669 by Cicardo4657.
open Audit.A5056 Audit.A5056s16

theorem translate_laws {L : Type} [PartialOrder L] {A : Set L} {e : L} {F : Bin L}
    (mem : e ∈ A) : opOn (fun x => x ∈ A) e F ↔ Neutral A e F := by
  constructor
  · rintro ⟨closure,comm,assoc,inc,unit⟩
    refine ⟨⟨⟨fun x i y j => closure _ _ i j,fun x i y j => comm _ _ i j,
      fun x i y j z k => assoc _ _ _ i j k⟩,?_⟩,mem,fun x i => unit _ i⟩
    intro x i y j z k l
    rw [comm _ _ i j,comm x z i k]
    exact inc _ _ _ j k i l
  intro p
  exact ⟨fun x y i j => p.mul _ i _ j,fun x y i j => p.comm _ i _ j,
    fun x y z i j k => p.assoc _ i _ j _ k,fun x y z i j k => p.toRegular.incL i j k,
    fun x i => p.unit _ i⟩

theorem global_laws {L : Type} [PartialOrder L] (e : L) (F : Bin L) :
    opOn (fun _ => True) e F ↔ Uni e F := translate_laws (A:=Set.univ) (Set.mem_univ _)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5056.claim_16 ↔ Audit.A5056s16.claim_1 := by
  constructor
  · intro h L inst bo a ha ht W w z hz
    obtain ⟨_,_,p,q⟩ := h L a W ⟨ha,ht⟩ ((translate_laws (A:=Low a) bot_le).mp w)
    have hi := (side_bottom (a:=a) (x:=z)).mpr hz
    constructor
    · exact fun x y bx xa by' ya u v =>
        p _ hi _ _ (mixed_bottom.mpr ⟨bx,xa⟩) u (mixed_bottom.mpr ⟨by',ya⟩) v
    intro x y xa ya inc
    apply q z hi x y
    rcases inc with ⟨bx,nx⟩|⟨by',ny⟩
    · exact Or.inr ⟨mixed_bottom.mpr ⟨bx,xa⟩,nx,ya⟩
    exact Or.inl ⟨xa,mixed_bottom.mpr ⟨by',ya⟩,ny⟩
  intro h L inst bo a W ma w
  have e := h L a ma.1 ma.2 W ((translate_laws (A:=Low a) bot_le).mpr w)
  refine ⟨fun z m => by have hbad := no_both_bottom _ _ m; contradiction,
    fun z m => by have hbad := no_both_bottom _ _ m; contradiction,?_,?_⟩
  · intro z hz x y xm cx ym cy
    obtain ⟨bx,xa⟩ := mixed_bottom.mp xm
    obtain ⟨by',ya⟩ := mixed_bottom.mp ym
    exact (e z hz.1).1 _ _ bx xa by' ya cx cy
  intro z hz x y alt
  rcases alt with ⟨xa,ym,ny⟩|⟨xm,nx,ya⟩
  · obtain ⟨by',ya⟩ := mixed_bottom.mp ym
    exact (e z hz.1).2 x y xa ya (Or.inr ⟨by',ny⟩)
  obtain ⟨bx,xa⟩ := mixed_bottom.mp xm
  exact (e z hz.1).2 x y xa ya (Or.inl ⟨bx,nx⟩)

end Sub.S5056s16
