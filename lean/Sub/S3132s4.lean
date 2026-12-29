import Mathlib
import Audit.A3132
import Audit.A3132s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s4

open Audit.A3132s4 Finset
variable {G : Type} [Group G] [Fintype G]

private theorem dc (A B : Subgroup G) :
    doubleCosetSetoid A B = Audit.A3132.doubleCosetSetoid G A B := by
  apply Setoid.ext
  intro a b
  constructor
  · rintro ⟨g,p,h,q,e⟩
    exact ⟨g,p,h,q,e.symm⟩
  · rintro ⟨g,p,h,q,e⟩
    exact ⟨g,p,h,q,e.symm⟩

private theorem sameClass (x y : G) :
    ConjClasses.mk x = ConjClasses.mk y ↔ ∃ g : G, g*x*g⁻¹ = y :=
  ConjClasses.mk_eq_mk_iff_isConj.trans isConj_iff

private theorem countH (H : Subgroup G) (r : G) :
    zCount H r = Nat.card {h : H // ConjClasses.mk (h:G) = ConjClasses.mk r} := by
  apply Nat.card_congr
  exact {
    toFun := fun h => ⟨⟨h.val,h.property.1⟩,(sameClass _ r).mpr h.property.2⟩
    invFun := fun h => ⟨h.val.val,h.val.property,(sameClass _ r).mp h.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem countSym (r : G) :
    (symCount r : ℚ) = (Fintype.card G : ℚ) /
      (Nat.card {x : G // ConjClasses.mk x = ConjClasses.mk r} : ℚ) := by
  let Y := {x : G // ConjClasses.mk x = ConjClasses.mk r}
  let Z := {x : G // x*r = r*x}
  have lift (y : Y) : ∃ g : G, g*r*g⁻¹ = y.val := (sameClass _ _).mp y.property.symm
  choose p hp using lift
  let f : Y × Z → G := fun yz => p yz.1 * yz.2.val
  have conjugate (y : Y) (z : Z) : f (y,z)*r*(f (y,z))⁻¹ = y.val := by
    change p y*z.val*r*(p y*z.val)⁻¹ = y.val
    rw [mul_assoc (p y),z.property,← mul_assoc, mul_inv_rev]
    calc
      _ = p y*r*(p y)⁻¹ := by group
      _ = y.val := hp y
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨y,z⟩ ⟨w,a⟩ eq
      have t : y = w := by
        apply Subtype.ext
        rw [← conjugate y z,← conjugate w a,eq]
      subst w
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel (a := p y) eq))
    · intro g
      let y : Y := ⟨g*r*g⁻¹,(sameClass _ _).mpr ⟨g,rfl⟩ |>.symm⟩
      have c : p y*r*(p y)⁻¹ = g*r*g⁻¹ := hp y
      have ok : (p y)⁻¹*g*r = r*((p y)⁻¹*g) := by
        calc
          _ = (p y)⁻¹*(g*r*g⁻¹)*g := by group
          _ = _ := by rw [← c];group
      exact ⟨(y,⟨_,ok⟩),show p y*((p y)⁻¹*g)=g by group⟩
  have card := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_prod,mul_comm,Nat.card_eq_fintype_card (α := G)] at card
  have ne : Nonempty Y := ⟨⟨r,rfl⟩⟩
  have pY := Nat.card_pos (α := Y)
  apply (eq_div_iff (by exact_mod_cast pY.ne')).mpr
  change (Nat.card Z : ℚ) * Nat.card Y = Fintype.card G
  exact_mod_cast card

open Classical

private theorem classSum [DecidableEq G] (A B : Subgroup G) :
    (∑ C ∈ classFinset (G := G), (zCount A C.out : ℚ) * (zCount B C.out : ℚ) * (symCount C.out : ℚ)) =
      ∑ C : ConjClasses G, (Nat.card {h : A // ConjClasses.mk (h:G) = C} : ℚ) *
        (Nat.card {h : B // ConjClasses.mk (h:G) = C} : ℚ) *
        ((Fintype.card G : ℚ) / (Nat.card {x : G // ConjClasses.mk x = C} : ℚ)) := by
  classical
  let Q := conjSetoid (G := G)
  apply Finset.sum_bij (fun C _ => ConjClasses.mk C.out)
  · exact fun C _ => mem_univ _
  · intro C _ D _ eq
    have e : Quotient.mk Q C.out = Quotient.mk Q D.out :=
      Quotient.sound ((sameClass _ _).mp eq)
    rwa [Quotient.out_eq,Quotient.out_eq] at e
  · intro C _
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective C
    let T := Quotient.mk Q x
    refine ⟨T,?_,?_⟩
    · exact (@Finset.mem_image G (Quotient Q) (Classical.decEq _) (fun y => Quotient.mk Q y) univ T).mpr ⟨x,mem_univ _,rfl⟩
    exact (sameClass _ _).mpr (Quotient.exact (s := Q) (a := T.out) (b := x) (Quotient.out_eq T))
  · intro C _
    rw [countH,countH,countSym]

private theorem restrictTo (A : Subgroup G) [DecidablePred (fun x => x ∈ A)] (a : G → ℚ) :
    (∑ x : G, if x ∈ A then a x else 0) = ∑ x : A, a x := by
  rw [← Finset.sum_filter]
  exact sum_subtype _ (fun _ => mem_filter.trans (and_iff_right (mem_univ _))) a

private theorem groupSum [DecidableEq G] (A B : Subgroup G) :
    (∑ x : G, ∑ y : G, ∑ z : G, inTerm A B x y z) =
    ∑ x : A, ∑ y : B, ∑ z : G, Audit.A3132.gDelta ((x:G)*z*(y:G)*z⁻¹) := by
  classical
  let a := fun x y z : G => Audit.A3132.gDelta (x*z*y*z⁻¹)
  rw [← restrictTo A (fun x => ∑ y : B, ∑ z : G, a x y z)]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · rw [if_pos hx,← restrictTo B (fun y => ∑ z : G, a x y z)]
    apply sum_congr rfl
    intro y _
    by_cases hy : y ∈ B
    · rw [if_pos hy]
      exact sum_congr rfl fun z _ => if_pos ⟨hx,hy⟩
    · simp [inTerm,hy]
  · simp [inTerm,hx]

theorem solution : Audit.A3132.claim_4 ↔ Audit.A3132s4.claim_1 := by
  constructor
  · intro h G _ _ _ A B
    rw [dc,groupSum,classSum]
    have f := h G A B
    exact ⟨f.2,f.1⟩
  · intro h G _ _ _ A B
    have f := h G A B
    rw [dc,groupSum,classSum] at f
    exact ⟨f.2,f.1⟩

end Sub.S3132s4
