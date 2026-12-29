import Mathlib
import Audit.A3056
import Audit.A3056s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3056s2

open Audit.A3056
open Audit.A3056s2 (GenSubcat FiltSubcat)

private abbrev Raw (A : Type) [Ring A] :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop

private def onModule {A : Type} [Ring A] (W : Set (FGModuleCat.{0} A)) : Raw A :=
  fun M _ _ _ => FGModuleCat.of A M ∈ W

private def onObject {A : Type} [Ring A] (W : Raw A) : Set (FGModuleCat.{0} A) :=
  {X | W X}

private theorem wideRaw {A : Type} [Ring A] (W : Set (FGModuleCat.{0} A)) (h : IsWide W) :
    Audit.A3056s2.IsWide A (onModule W) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro M N _ _ _ _ _ _ he hm
    exact h.1 (X:=FGModuleCat.of A M) (Y:=FGModuleCat.of A N) he hm
  · intro M _ _ _ hs
    exact h.2.1 (X:=FGModuleCat.of A M) hs
  · intro M N _ _ _ _ _ _ hm hn
    exact isWide_prod h (X:=FGModuleCat.of A M) (Y:=FGModuleCat.of A N) hm hn
  · intro M N K _ _ _ _ _ _ _ _ _ f hm hn he
    exact h.2.2.1 (X:=FGModuleCat.of A M) (Y:=FGModuleCat.of A N) f hm hn (FGModuleCat.of A K) he
  · intro M N _ _ _ _ _ _ f hm hn
    exact h.2.2.2.1 (X:=FGModuleCat.of A M) (Y:=FGModuleCat.of A N) f hm hn
      (FGModuleCat.of A (N ⧸ LinearMap.range f)) ⟨LinearEquiv.refl A _⟩
  · intro X Y Z _ _ _ _ _ _ _ _ _ f g hf hg he hx hz
    exact h.2.2.2.2 (X:=FGModuleCat.of A X) (Y:=FGModuleCat.of A Y)
      (Z:=FGModuleCat.of A Z) f g hf hg he hx hz

private theorem wideObj {A : Type} [Ring A] (W : Raw A) (h : Audit.A3056s2.IsWide A W) :
    IsWide (onObject W) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro M N he hm
    exact h.1 (M:=M) (N:=N) he hm
  · intro M hs
    exact h.2.1 (M:=M) hs
  · intro M N f hm hn K he
    exact h.2.2.2.1 (K:=K) f hm hn he
  · intro M N f hm hn Q he
    exact h.1 (M:=N ⧸ LinearMap.range f) (N:=Q) (he.map LinearEquiv.symm) (h.2.2.2.2.1 f hm hn)
  · intro X Y Z f g hf hg he hx hz
    exact h.2.2.2.2.2 f g hf hg he hx hz

private theorem genObj {A : Type} [Ring A] {W : Raw A}
    (hW : Audit.A3056s2.IsWide A W)
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : GenSubcat A W M) : FGModuleCat.of A M ∈ genClass (onObject W) := by
  have hw := wideObj W hW
  induction h with
  | zero h => exact mem_genClass_of_mem (hw.2.1 h)
  | of h => exact mem_genClass_of_mem h
  | @quot M N _ _ _ _ _ _ p hp _ ih =>
    exact genClass_quot (X:=FGModuleCat.of A M) (Y:=FGModuleCat.of A N) p hp ih
  | @prod M N _ _ _ _ _ _ _ _ hm hn =>
    obtain ⟨X,hx,p,hp⟩ := (genClass_of_isWide hw).mp hm
    obtain ⟨Y,hy,q,hq⟩ := (genClass_of_isWide hw).mp hn
    refine (genClass_of_isWide hw).mpr ⟨fgProd X Y,isWide_prod hw hx hy,
      LinearMap.prodMap p q,?_⟩
    rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := hp x
    obtain ⟨v,hv⟩ := hq y
    exact ⟨(u,v),Prod.ext hu hv⟩

private theorem filtObj {A : Type} [Ring A] {W : Raw A}
    (hW : Audit.A3056s2.IsWide A W)
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : FiltSubcat A (GenSubcat A W) M) :
    FGModuleCat.of A M ∈ torsOfWide (onObject W) := by
  induction h with
  | zero hs => exact ⟨0,hasFiltOfLen_zero hs⟩
  | of hx => exact ⟨1,hasFiltOfLen_one (genObj hW hx)⟩
  | @ext X Y Z _ _ _ _ _ _ _ _ _ f g hf hg he _ _ hx hz =>
    exact filtClass_ext (X:=FGModuleCat.of A X) (Y:=FGModuleCat.of A Y)
      (Z:=FGModuleCat.of A Z) f g hf hg he hx hz

private theorem genRaw {A : Type} [Ring A] {W : Set (FGModuleCat.{0} A)}
    (hw : IsWide W) {M : FGModuleCat.{0} A} (hm : M ∈ genClass W) :
    GenSubcat A (onModule W) M := by
  obtain ⟨X,hx,p,hp⟩ := (genClass_of_isWide hw).mp hm
  exact .quot p hp (.of hx)

private theorem filtRaw {A : Type} [Ring A] [IsNoetherianRing A]
    {W : Set (FGModuleCat.{0} A)} (hw : IsWide W)
    {M : FGModuleCat.{0} A} (hm : M ∈ torsOfWide W) :
    FiltSubcat A (GenSubcat A (onModule W)) M := by
  obtain ⟨n,h⟩ := (mem_filtClass_iff (genClass W) M).mp hm
  clear hm
  induction n generalizing M with
  | zero =>
    obtain ⟨F,hz,ht,_⟩ := h
    have eq : (⊤ : Submodule A M) = ⊥ := ht.symm.trans hz
    refine .zero ⟨?_⟩
    intro x y
    have hz' (z : M) : z = 0 := by
      have hh : z ∈ (⊤ : Submodule A M) := Submodule.mem_top
      rw [eq,Submodule.mem_bot] at hh
      exact hh
    exact (hz' x).trans (hz' y).symm
  | succ n ih =>
    obtain ⟨N,hN,hQ⟩ := hasFiltOfLen_succ_split genClass_replete h
    haveI : Module.Finite A N := finite_submodule_of_noetherian M N
    exact FiltSubcat.ext N.subtype N.mkQ N.subtype_injective N.mkQ_surjective
      (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
      (.of (genRaw hw hN)) (ih hQ)

theorem solution : Audit.A3056.claim_2 ↔ Audit.A3056s2.claim_1 := by
  constructor
  · intro h K A _ _ _ _ _ W hw M X _ _ _ _ _ _ i hi hm hx
    exact h K A (onObject W) (wideObj W hw) (FGModuleCat.of A M) (FGModuleCat.of A X)
      i hi hm (filtObj hw hx)
  · intro h K _ _ A _ _ _ W hw M X i hi hm hx
    haveI : IsNoetherianRing A := isNoetherianRing_of_finite_algebra K A
    exact h (K:=K) (A:=A) (onModule W) (wideRaw W hw) i hi hm (filtRaw hw hx)

end Sub.S3056s2
