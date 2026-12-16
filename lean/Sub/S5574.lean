import Audit.A4292
import Audit.A4292s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5574

open Audit.A4292.Friedman0405020FiniteTypesReadback
open Audit.A4292s48

def e48Graph (T : Typ) : Endpoints T.nv T.ne := ⟨T.src,T.dst⟩

def e48Pack : Typ ≃ NumberedType where
  toFun T := ⟨T.nv,T.ne,e48Graph T⟩
  invFun N := ⟨N.1,N.2.1,N.2.2.src,N.2.2.dst⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem e48Reverse {T : Typ} {x y : Fin T.nv} (p : Relation.ReflTransGen (neighbors T) x y) :
    Relation.ReflTransGen (neighbors T) y x := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,he⟩ := h
    exact .head ⟨e,he.symm⟩ ih

theorem e48Type (T : Typ) :
    Audit.A4292.Friedman0405020FiniteTypesReadback.isType (e48Graph T) ↔
      Audit.A4292s48.isType T := by
  constructor
  · rintro ⟨⟨x,h⟩,hd⟩
    exact ⟨Nat.zero_lt_of_lt x.isLt,fun u v => (e48Reverse (T := T) (h u)).trans (h v),hd⟩
  · rintro ⟨hn,h,hd⟩
    exact ⟨⟨⟨0,hn⟩,h _⟩,hd⟩

theorem e48Int (T : Typ) (r : ℕ) :
    (order (e48Pack T).1 (e48Pack T).2.1 : ℝ) ≤ (r : ℝ) ↔ (T.ne : ℤ) - T.nv ≤ r := by
  change (((T.ne : ℤ) - T.nv : ℤ) : ℝ) ≤ (r : ℝ) ↔ _
  norm_cast

theorem e48Real (N : NumberedType) (r : ℝ) (n : ℕ)
    (h : (order N.1 N.2.1 : ℝ) ≤ r) (hr : r < n) :
    ((e48Pack.symm N).ne : ℤ) - (e48Pack.symm N).nv ≤ n := by
  exact (e48Int _ _).mp (h.trans hr.le)

def e48Drop {T : Typ} {d : ℕ} (U : DataB T d) : NewTypeData (Ltr d) T.ne :=
  ⟨U.first,U.last,U.fixed⟩

theorem e48DropInj (T : Typ) (d : ℕ) : Function.Injective (@e48Drop T d) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  simpa only [e48Drop,NewTypeData.mk.injEq,DataB.mk.injEq] using h

theorem e48DropBound {T : Typ} {d B : ℕ} {U : DataB T d} (h : newType T d B U) :
    admissibleData (B : ℝ) (e48Drop U) := by
  intro e w hw
  obtain ⟨hp,hB,_⟩ := h e w hw
  exact ⟨hp,by exact_mod_cast hB⟩

def e48Pad {α : Type} {d : ℕ} (j : α → Ltr d) (a b : α) (w : List α) : List (Ltr d) :=
  j a :: (w.map j ++ [j b])

theorem e48PadInj {α : Type} {d : ℕ} {j : α → Ltr d} (hj : Function.Injective j)
    (a b : α) : Function.Injective (e48Pad j a b) := by
  intro w z h
  exact hj.list_map (List.append_cancel_right (List.cons.inj h).2)

def e48Grow {α : Type} {d : ℕ} (T : Typ) (j : α → Ltr d)
    (N : NewTypeData α T.ne) : DataB T d :=
  ⟨j ∘ N.first,j ∘ N.last,fun e => (N.fixed e).map (e48Pad j (N.first e) (N.last e))⟩

theorem e48GrowInj {α : Type} {d : ℕ} (T : Typ) {j : α → Ltr d} (hj : Function.Injective j) :
    Function.Injective (e48Grow T j) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  simp only [e48Grow,DataB.mk.injEq] at h
  obtain ⟨ha,hb,hc⟩ := h
  have ea : a = a' := funext fun e => hj (congrFun ha e)
  have eb : b = b' := funext fun e => hj (congrFun hb e)
  subst a' b'
  have ec : c = c' := funext fun e =>
    Option.map_injective (e48PadInj hj (a e) (b e)) (congrFun hc e)
  rw [ec]

theorem e48GrowBound {α : Type} {d : ℕ} (T : Typ) (j : α → Ltr d)
    {N : NewTypeData α T.ne} {B : ℝ} {n : ℕ} (hB : B < (n : ℝ)) (h : admissibleData B N) :
    newType T d (n+2) (e48Grow T j N) := by
  intro e w hw
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hw
  have hlt : u.length < n := by exact_mod_cast ((h e u hu).2.trans hB)
  refine ⟨by simp [e48Pad],?_,rfl,?_⟩
  · simp only [e48Pad,List.length_cons,List.length_append,List.length_map,List.length_nil]
    omega
  · exact List.getLast?_concat (l := j (N.first e) :: u.map j) (a := j (N.last e))

theorem e48Alphabet (α : Type) [Fintype α] :
    ∃ d : ℕ, 4 ≤ d ∧ Even d ∧ ∃ j : α → Ltr d, Function.Injective j := by
  let d := 2*(Fintype.card α+2)
  have le : Fintype.card α ≤ d/2 := by unfold d; omega
  refine ⟨d,by unfold d; omega,⟨Fintype.card α + 2,by unfold d; omega⟩,
     (fun x => (Fin.castLE le (Fintype.equivFin α x),false)),?_⟩
  intro x y h
  exact (Fintype.equivFin α).injective (Fin.castLE_injective le (congrArg Prod.fst h))

theorem solution : Audit.A4292.claim_48 ↔ Audit.A4292s48.claim_1 := by
  constructor
  · rintro ⟨hf,hg⟩
    constructor
    · intro r hr
      refine Set.Finite.of_injOn (f := e48Pack) ?_ e48Pack.injective.injOn
        (hf r (by exact_mod_cast hr))
      intro T hT
      exact ⟨(e48Type T).mpr hT.1,(e48Int T r).mpr hT.2⟩
    · intro T hT d B _ _ hb
      refine Set.Finite.of_injOn ?_ (e48DropInj T d).injOn
        (hg T.nv T.ne (e48Graph T) ((e48Type T).mpr hT) (Ltr d) B (by exact_mod_cast hb))
      exact fun _ hu => e48DropBound hu
  · rintro ⟨hf,hg⟩
    constructor
    · intro r hr
      obtain ⟨n,hn⟩ := exists_nat_gt r
      have hp : 0 < n := by exact_mod_cast (hr.trans hn)
      refine Set.Finite.of_injOn (f := e48Pack.symm) ?_ e48Pack.symm.injective.injOn (hf n hp)
      intro N hN
      exact ⟨(e48Type (e48Pack.symm N)).mp hN.1,e48Real N r n hN.2 hn⟩
    · intro nv ne G hG α _ B _
      let T : Typ := ⟨nv,ne,G.src,G.dst⟩
      have hT := (e48Type T).mp hG
      obtain ⟨d,hd,he,j,hj⟩ := e48Alphabet α
      obtain ⟨n,hn⟩ := exists_nat_gt B
      refine Set.Finite.of_injOn ?_ (e48GrowInj T hj).injOn
        (hg T hT d (n+2) hd he (by omega))
      exact fun _ hN => e48GrowBound T j hn hN

end Sub.S5574
