import Audit.A9799
import Audit.A9799s1
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Order.CompleteLattice.Lemmas
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10030

open Audit.A9799 Audit.A9799s1
universe u

theorem preSupMul {Q : Type} [CompleteLattice Q] [Monoid Q]
    (h : distributesSuprema Q) : distributesSuprema (ULift.{u} Q) := by
  have im (g : ULift.{u} Q → ULift.{u} Q) (S : Set (ULift.{u} Q)) :
      ULift.up ⁻¹' (g '' S) = (fun q : Q => (g ⟨q⟩).down) '' (ULift.up ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨⟨a⟩,ha,e⟩
      exact ⟨a,ha,congrArg ULift.down e⟩
    · rintro ⟨a,ha,e⟩
      exact ⟨⟨a⟩,ha,congrArg ULift.up e⟩
  constructor
  · rintro ⟨x⟩ S
    apply ULift.ext
    rw [ULift.down_sSup, im]
    exact h.1 x _
  · rintro ⟨x⟩ S
    apply ULift.ext
    rw [ULift.down_sSup, im]
    exact h.2 x _

theorem liftDirection (h : Audit.A9799.claim_1.{u}) : Audit.A9799s1.claim_1 := by
  intro Q lat _ op k hq x y z
  let mon : Monoid Q := { mul := op, one := k, mul_assoc := hq.1, one_mul := hq.2.1, mul_one := hq.2.2.1 }
  have hd : distributesSuprema Q := hq.2.2.2
  obtain ⟨a,b,c,d,e,f⟩ := h (ULift.{u} Q) (preSupMul hd) ⟨x⟩ ⟨y⟩ ⟨z⟩
  exact ⟨a,⟨congrArg ULift.down b.1,congrArg ULift.down b.2.symm⟩,congrArg ULift.down c,d,
    ⟨congrArg ULift.down e.1,congrArg ULift.down e.2⟩,f⟩

abbrev Wd := List (Fin 14)
abbrev Lang := Set Wd

def catLang (S T : Lang) : Lang := Set.image2 (· ++ ·) S T

theorem wordProduct : unitalProduct catLang {[]} := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c
    exact Set.image2_assoc (fun x y z : Wd => List.append_assoc x y z)
  · intro a
    simp [catLang]
  · intro a
    simp [catLang]
  · intro a S
    change Set.image2 (· ++ ·) a (⋃₀ S) = ⋃₀ ((fun t => Set.image2 (· ++ ·) a t) '' S)
    rw [Set.image2_sUnion_right, Set.sUnion_image]
  · intro a S
    change Set.image2 (· ++ ·) (⋃₀ S) a = ⋃₀ ((fun t => Set.image2 (· ++ ·) t a) '' S)
    rw [Set.image2_sUnion_left, Set.sUnion_image]

variable {Q : Type u} [CompleteLattice Q] [Monoid Q]

omit [Monoid Q] in
theorem galoisBound (m : Q → Q) (hm : ∀ S : Set Q, m (sSup S) = sSup (m '' S))
    (r a : Q) : a ≤ sSup {p | m p ≤ r} ↔ m a ≤ r := by
  constructor
  · intro h
    let S : Set Q := {p | m p ≤ r}
    have hx : sSup (insert a S) = sSup S := by rw [sSup_insert, sup_eq_right.mpr h]
    have hu : m (sSup S) ≤ r := by
      rw [hm]
      apply sSup_le
      rintro _ ⟨v,hv,rfl⟩
      exact hv
    refine le_trans ?_ hu
    rw [← hx, hm]
    exact le_sSup (Set.mem_image_of_mem m (Set.mem_insert a S))
  · exact fun h => le_sSup (show a ∈ {p | m p ≤ r} from h)

theorem leftBound (d : distributesSuprema Q) (a b r : Q) :
    a ≤ leftResidual r b ↔ a*b ≤ r :=
  galoisBound (· * b) (d.2 b) r a

theorem rightBound (d : distributesSuprema Q) (a b r : Q) :
    b ≤ rightResidual a r ↔ a*b ≤ r :=
  galoisBound (a * ·) (d.1 a) r b

theorem bothMono (d : distributesSuprema Q) {a b c e : Q} (ha : a ≤ c) (hb : b ≤ e) :
    a*b ≤ c*e := by
  apply le_trans (b := c*b)
  · exact (leftBound d _ _ _).mp (ha.trans ((leftBound d _ _ _).mpr le_rfl))
  · exact (rightBound d _ _ _).mp (hb.trans ((rightBound d _ _ _).mpr le_rfl))

def value (g : Fin 14 → Q) (w : Wd) : Q := (w.map g).prod

def belowLang (g : Fin 14 → Q) (a : Q) : Lang := {w | value g w ≤ a}

def realizes (g : Fin 14 → Q) (S : Lang) (a : Q) : Prop :=
  (∀ w ∈ S, value g w ≤ a) ∧ ∃ w ∈ S, value g w = a

variable {g : Fin 14 → Q} {S T : Lang} {a b r : Q}

theorem wordLetter (g : Fin 14 → Q) (i : Fin 14) :
    realizes g (belowLang g (g i)) (g i) := by
  have e : value g [i] = g i := by simp [value]
  exact ⟨fun _ h => h, [i], e.le, e⟩

theorem wordUnit (g : Fin 14 → Q) : realizes g {[]} 1 := by
  refine ⟨?_,[], rfl, rfl⟩
  rintro w rfl
  exact le_rfl

theorem wordCat (d : distributesSuprema Q) (hs : realizes g S a) (ht : realizes g T b) :
    realizes g (catLang S T) (a*b) := by
  have cat (s t : Wd) : value g (s++t) = value g s * value g t := by
    simp [value, List.prod_append]
  constructor
  · rintro _ ⟨s,hs',t,ht',rfl⟩
    rw [cat]
    exact bothMono d (hs.1 s hs') (ht.1 t ht')
  · obtain ⟨s,hs',he⟩ := hs.2
    obtain ⟨t,ht',hf⟩ := ht.2
    exact ⟨s++t,⟨s,hs',t,ht',rfl⟩,by rw [cat,he,hf]⟩

theorem reflectLe (hs : realizes g S a) (b : Q) :
    S ≤ belowLang g b ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := hs.2
    exact e.ge.trans (show value g w ≤ b from h hw)
  · intro h w hw
    exact (hs.1 w hw).trans h

theorem reflectEq (ha : realizes g (belowLang g a) a) (hb : realizes g (belowLang g b) b)
    (e : belowLang g a = belowLang g b) : a = b :=
  le_antisymm ((reflectLe ha b).mp e.le) ((reflectLe hb a).mp e.ge)

theorem leftLang (d : distributesSuprema Q) (ht : realizes g T b) (r : Q) :
    lImp catLang (belowLang g r) T = belowLang g (leftResidual r b) := by
  ext w
  change w ∈ ⋃₀ {V : Lang | catLang V T ≤ belowLang g r} ↔ value g w ≤ leftResidual r b
  rw [leftBound d]
  constructor
  · rintro ⟨V,hV,hw⟩
    obtain ⟨t,ht',he⟩ := ht.2
    have e : value g (w++t) ≤ r := (show catLang V T ≤ belowLang g r from hV)
      (show w++t ∈ catLang V T from ⟨w,hw,t,ht',rfl⟩)
    have e' : value g (w++t) = value g w * value g t := by simp [value,List.prod_append]
    rwa [e',he] at e
  · intro h
    have hw : realizes g {w} (value g w) := by
      refine ⟨?_,w,rfl,rfl⟩
      rintro s (e : s = w)
      rw [e]
    exact ⟨{w},(reflectLe (wordCat d hw ht) _).mpr h,rfl⟩

theorem rightLang (d : distributesSuprema Q) (hs : realizes g S a) (r : Q) :
    rImp catLang S (belowLang g r) = belowLang g (rightResidual a r) := by
  ext w
  change w ∈ ⋃₀ {V : Lang | catLang S V ≤ belowLang g r} ↔ value g w ≤ rightResidual a r
  rw [rightBound d]
  constructor
  · rintro ⟨V,hV,hw⟩
    obtain ⟨s,hs',he⟩ := hs.2
    have e : value g (s++w) ≤ r := (show catLang S V ≤ belowLang g r from hV)
      (show s++w ∈ catLang S V from ⟨s,hs',w,hw,rfl⟩)
    have e' : value g (s++w) = value g s * value g w := by simp [value,List.prod_append]
    rwa [e',he] at e
  · intro h
    have hw : realizes g {w} (value g w) := by
      refine ⟨?_,w,rfl,rfl⟩
      rintro s (e : s = w)
      rw [e]
    exact ⟨{w},(reflectLe (wordCat d hs hw) _).mpr h,rfl⟩

theorem languageDirection (h : Audit.A9799s1.claim_1) : Audit.A9799.claim_1.{u} := by
  intro R lat mon d x y z
  let g : Fin 14 → R := ![x, y, leftResidual y x, rightResidual x y, leftResidual z y,
    rightResidual y z, leftResidual x 1, rightResidual 1 x,
    leftResidual (rightResidual y z) x, rightResidual y (leftResidual z x),
    leftResidual (leftResidual z y) x, leftResidual z (x*y),
    rightResidual x (rightResidual y z), rightResidual (y*x) z]
  have hx : realizes g (belowLang g x) x := wordLetter g 0
  have hy : realizes g (belowLang g y) y := wordLetter g 1
  have hxy := wordCat d hx hy
  have hyx := wordCat d hy hx
  have ho := wordUnit g
  obtain ⟨i,ii,iii,iv,v,vi⟩ := h Lang catLang {[]} wordProduct
    (belowLang g x) (belowLang g y) (belowLang g z)
  simp only [leftLang d hx, rightLang d hx, leftLang d hy, rightLang d hy,
    leftLang d ho, rightLang d ho, leftLang d hxy, rightLang d hyx] at i ii iii iv v vi
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [reflectLe ho, reflectLe hx, reflectLe ho] at i
    exact i
  · exact ⟨reflectEq (wordLetter g 6) hx ii.1, reflectEq (wordLetter g 7) hx ii.2.symm⟩
  · exact reflectEq (wordLetter g 8) (wordLetter g 9) iii
  · exact ⟨(reflectLe (wordCat d (wordLetter g 2) hx) y).mp iv.1,
      (reflectLe (wordCat d hx (wordLetter g 3)) y).mp iv.2⟩
  · exact ⟨reflectEq (wordLetter g 10) (wordLetter g 11) v.1,
      reflectEq (wordLetter g 12) (wordLetter g 13) v.2⟩
  · exact ⟨(reflectLe (wordCat d (wordLetter g 4) (wordLetter g 2)) (leftResidual z x)).mp vi.1,
      (reflectLe (wordCat d (wordLetter g 3) (wordLetter g 5)) (rightResidual x z)).mp vi.2⟩

theorem solution : Audit.A9799.claim_1.{u} ↔ Audit.A9799s1.claim_1 :=
  ⟨liftDirection, languageDirection⟩

end Sub.S10030
