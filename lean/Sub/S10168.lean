import Audit.A9795
import Audit.A9795s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10168

open Audit.A9795 Audit.A9795s1
variable {L : Type} [Lattice L] [BoundedOrder L] {e t : L} {S : L → L → L}

omit [BoundedOrder L] in
theorem onMatch : Neutral (High t) e S ↔ uniOnTop t e S := by
  constructor
  · intro h
    refine ⟨h.mem,fun x hx => ⟨h.unit x hx,?_⟩,
      fun x y hx hy => ⟨h.mul x hx y hy, h.comm x hx y hy⟩,?_,?_⟩
    · exact (h.comm x hx e h.mem).trans (h.unit x hx)
    · exact fun x y z hx hy hz => h.assoc x hx y hy z hz
    · intro x y z hx hy hyz
      have hz := hy.trans hyz
      have hle := h.inc x hx y hy z hz hyz
      exact ⟨hle, by rw [h.comm y hy x hx,h.comm z hz x hx]; exact hle⟩
  · rintro ⟨he,hu,hc,ha,hi⟩
    exact { mem := he, unit := fun x hx => (hu x hx).1
            mul := fun x hx y hy => (hc x y hx hy).1
            comm := fun x hx y hy => (hc x y hx hy).2
            assoc := fun x hx y hy z hz => ha x y z hx hy hz
            inc := fun x hx y hy z _ hyz => (hi x y z hx hy hyz).1 }

theorem uniMatch : Uni e S ↔ uniOnTop ⊥ e S := by
  have h := onMatch (t:=(⊥:L)) (e:=e) (S:=S)
  rw [High, Set.Ici_bot] at h
  exact h

omit [BoundedOrder L] in
theorem closMatch {c : L → L} : Closing c ↔ closedMap c :=
  ⟨fun h => ⟨h.ext,h.join,h.idem⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem sepMatch : (diagonalHyp e ∨ thinBelow e) ↔ separated e := by
  have wrap (P : L → Prop) (h : Audit.A9795.anti P) : Audit.A9795s1.anti P :=
    fun x y hx hy hne => ⟨(h x y hx hy hne).2,(h x y hx hy hne).1⟩
  have unwrap (P : L → Prop) (h : Audit.A9795s1.anti P) : Audit.A9795.anti P :=
    fun x y hx hy hne => ⟨(h x y hx hy hne).2,(h x y hx hy hne).1⟩
  constructor
  · rintro ((h|⟨p,q⟩)|(h|⟨p,q⟩))
    · exact Or.inl h
    · exact Or.inr ⟨wrap _ (fun x y hx hy _ => p x y hx hy),
        wrap _ (fun x y hx hy _ => q x y hx hy)⟩
    · exact Or.inl h
    · exact Or.inr ⟨wrap _ p,wrap _ q⟩
  · rintro (h|⟨p,q⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨unwrap _ p,unwrap _ q⟩)

theorem highAbsorb (h : Neutral (High e) e S) {y : L} (hy : e ≤ y) :
    S ⊤ y = ⊤ ∧ S y ⊤ = ⊤ := by
  have ht : (⊤:L) ∈ High e := le_top
  have u := h.inc ⊤ ht e h.mem y hy hy
  rw [h.comm ⊤ ht e h.mem,h.unit ⊤ ht] at u
  exact ⟨top_unique u,(h.comm y hy ⊤ ht).trans (top_unique u)⟩

set_option maxHeartbeats 800000 in
theorem capMatch (hne : e ≠ ⊤) (h : Neutral (High e) e S) (c d : L → L) :
    capCon e S c d = combine e c d S := by
  funext x y
  by_cases hx : e ≤ x
  · by_cases hy : e ≤ y
    · simp only [capCon,crown,con,merge,combine,hx,hy,ite_true,and_self]
      split
      · rename_i ht
        rcases ht with rfl|rfl
        · exact (highAbsorb h hy).1.symm
        · exact (highAbsorb h hx).2.symm
      · rfl
    · have h1 : y ≠ ⊤ := fun f => hy (f.symm ▸ le_top)
      have h2 : y ≠ e := fun f => hy (le_of_eq f.symm)
      have h3 : ¬ e < y := fun f => hy f.le
      have h4 : ¬ x < e := not_lt_of_ge hx
      have h5 : y < e ∨ (¬ y ≤ e ∧ ¬ e ≤ y) := by
        by_cases hye : y ≤ e
        · exact Or.inl (lt_of_le_not_ge hye hy)
        · exact Or.inr ⟨hye,hy⟩
      simp only [capCon,crown,con,merge,act,liftAt,combine,midLow,midHigh,apart,
        hx,hy,h1,h2,h3,h4,and_false,false_and,or_false,not_true_eq_false,
        ite_true,ite_false]
      split_ifs <;> grind [lt_iff_le_not_ge,bot_lt_iff_ne_bot,lt_top_iff_ne_top]
  · have h1 : x ≠ ⊤ := fun f => hx (f.symm ▸ le_top)
    have h2 : x ≠ e := fun f => hx (le_of_eq f.symm)
    have h3 : ¬ e < x := fun f => hx f.le
    have h5 : x < e ∨ (¬ x ≤ e ∧ ¬ e ≤ x) := by
      by_cases hxe : x ≤ e
      · exact Or.inl (lt_of_le_not_ge hxe hx)
      · exact Or.inr ⟨hxe,hx⟩
    by_cases hy : e ≤ y
    · have h4 : ¬ y < e := not_lt_of_ge hy
      simp only [capCon,crown,con,merge,act,liftAt,combine,midLow,midHigh,apart,
        hx,hy,h1,h2,h3,h4,and_false,false_and,false_or,and_true,
        not_true_eq_false,ite_true,ite_false]
      split_ifs <;> grind [lt_iff_le_not_ge,bot_lt_iff_ne_bot,lt_top_iff_ne_top]
    · have h4 : y ≠ ⊤ := fun f => hy (f.symm ▸ le_top)
      have h6 : y ≠ e := fun f => hy (le_of_eq f.symm)
      have h7 : ¬ e < y := fun f => hy f.le
      simp [capCon,crown,con,merge,combine,midHigh,hx,hy,h1,h2,h3,h4,h6,h7]

theorem solution : Audit.A9795.claim_1 ↔ Audit.A9795s1.claim_1 := by
  constructor
  · intro h K _ _ e S c d he hn hs hc hd hcd U hu ht
    have hS := onMatch.mpr hs
    have eU : capCon e S c d = U := capMatch hn hS c d
    have hinit : Uni e (capCon e S c d) := by rw [eU]; exact uniMatch.mpr hu
    have hres := h K e ⟨bot_lt_iff_ne_bot.mpr he,lt_top_iff_ne_top.mpr hn⟩ S hS
      c d (closMatch.mpr hc) (closMatch.mpr hd) hcd hinit (sepMatch.mpr ht)
    rw [eU] at hres
    exact ⟨he,hn,uniMatch.mp hres.1,hres.2⟩
  · intro h K _ _ e he S hs c d hc hd hcd hu ht
    have hn := lt_top_iff_ne_top.mp he.2
    have eU := capMatch hn hs c d
    have hinit : uniOnTop ⊥ e (combine e c d S) := by rw [← eU]; exact uniMatch.mp hu
    have hres : Audit.A9795s1.minOne e (combine e c d S) :=
      h K e S c d (bot_lt_iff_ne_bot.mp he.1) hn (onMatch.mp hs)
        (closMatch.mp hc) (closMatch.mp hd) hcd hinit (sepMatch.mp ht)
    rw [← eU] at hres
    exact ⟨uniMatch.mpr hres.2.2.1,hres.2.2.2⟩

end Sub.S10168
