import Audit.A4800
import Audit.A4800s19
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8870

open scoped Classical
variable {L : Type} [Lattice L]

private theorem convert27 {A : Set L} {e : L} {P : Audit.A4800.Bin L} (he : e ∈ A) :
    Audit.A4800.Neutral A e P ↔ Audit.A4800s19.laws27 (fun x => x ∈ A) e P := by
  constructor
  · intro h
    refine ⟨fun x y a b => h.mul x a y b, fun x y a b => h.comm x a y b,
      fun x y z a b c => h.assoc x a y b z c, ?_, h.unit⟩
    intro x y z a b c d
    refine ⟨?_, h.inc z c x a y b d⟩
    rw [h.comm x a z c, h.comm y b z c]
    exact h.inc z c x a y b d
  · rintro ⟨m,c,a,i,u⟩
    exact ⟨⟨⟨fun x h y g => m x y h g, fun x h y g => c x y h g,
      fun x h y g z f => a x y z h g f⟩, fun x h y g z f r => (i y z x g f h r).2⟩, he, u⟩

variable [BoundedOrder L] {e : L} {T S : Audit.A4800.Bin L}

private theorem split27 (x e : L) :
    x = ⊥ ∨ (⊥ < x ∧ x < e) ∨ x = e ∨ (e < x ∧ x < ⊤) ∨ x = ⊤ ∨
    (¬ x ≤ e ∧ ¬ e ≤ x) := by
  by_cases a : x = ⊥
  · exact .inl a
  by_cases b : x = ⊤
  · exact .inr (.inr (.inr (.inr (.inl b))))
  by_cases c : x = e
  · exact .inr (.inr (.inl c))
  by_cases d : x ≤ e
  · exact .inr (.inl ⟨bot_lt_iff_ne_bot.mpr a, lt_of_le_of_ne d c⟩)
  by_cases f : e ≤ x
  · exact .inr (.inr (.inr (.inl ⟨lt_of_le_of_ne f (Ne.symm c), lt_top_iff_ne_top.mpr b⟩)))
  exact .inr (.inr (.inr (.inr (.inr ⟨d,f⟩))))

private theorem match27 (he : Audit.A4800.middle e) (ht : Audit.A4800.Neutral (Audit.A4800.Low e) e T)
    (hs : Audit.A4800.Neutral (Audit.A4800.High e) e S) : Audit.A4800.stop (L:=Lᵒᵈ) (Audit.A4800.uOne (L:=Lᵒᵈ) e S T) = Audit.A4800s19.op27 e T S := by
  have tb (z : L) (h : z ≤ e) : T ⊥ z = ⊥ := by
    apply le_bot_iff.mp
    apply le_trans (ht.inc ⊥ bot_le z h e le_rfl h)
    rw [ht.comm ⊥ bot_le e le_rfl, ht.unit ⊥ bot_le]
  have bt (z : L) (h : z ≤ e) : T z ⊥ = ⊥ := (ht.comm z h ⊥ bot_le).trans (tb z h)
  have st (z : L) (h : e ≤ z) : S ⊤ z = ⊤ := by
    apply top_le_iff.mp
    apply le_trans _ (hs.inc ⊤ le_top e le_rfl z h h)
    rw [hs.comm ⊤ le_top e le_rfl, hs.unit ⊤ le_top]
  have ts (z : L) (h : e ≤ z) : S z ⊤ = ⊤ := (hs.comm z h ⊤ le_top).trans (st z h)
  have a : ⊥ < e := he.1
  have b : e < ⊤ := he.2
  have c : ⊥ < (⊤ : L) := a.trans b
  have ut (z : L) (h : z ≤ e) : T e z = z := ht.unit z h
  have tu (z : L) (h : z ≤ e) : T z e = z := (ht.comm z h e le_rfl).trans (ut z h)
  have us (z : L) (h : e ≤ z) : S e z = z := hs.unit z h
  have su (z : L) (h : e ≤ z) : S z e = z := (hs.comm z h e le_rfl).trans (us z h)
  have t : T e e = e := ht.unit e le_rfl
  have s : S e e = e := hs.unit e le_rfl
  change Audit.A4800.prefer ({⊤} : Set L) (fun _ _ => ⊤)
    (Audit.A4800.prefer {z : L | (¬ e ≤ z ∧ ¬ z ≤ e) ∨ z = ⊥} (fun v w => v ⊓ w)
      (Audit.A4800.prefer {z : L | e < z} S T)) = Audit.A4800s19.op27 e T S
  funext x y
  simp only [Audit.A4800.prefer,Set.mem_ofPred_eq,Set.mem_singleton_iff]
  rcases split27 x e with rfl | ⟨xl,xu⟩ | xeq | ⟨xl,xu⟩ | rfl | ⟨xn,xm⟩ <;>
    rcases split27 y e with rfl | ⟨yl,yu⟩ | yeq | ⟨yl,yu⟩ | rfl | ⟨yn,ym⟩
  all_goals
    try subst x
    try have xle := xl.le
    try have xue := xu.le
    try have xln := xl.not_ge
    try have xun := xu.not_ge
    try have xls := xl.not_gt
    try have xus := xu.not_gt
    try have xla := xl.ne'
    try have xua := xu.ne
    try have xlo := a.trans xl
    try have xhi := xu.trans b
    try have xlow := xlo.ne'
    try have xhigh := xhi.ne
    try have xna : x ≠ ⊥ := fun w => xn (le_trans w.le bot_le : x ≤ e)
    try have xnb : x ≠ ⊤ := fun w => xm (le_trans le_top w.ge : e ≤ x)
    try have xnc : ¬ x < e := fun w => xn w.le
    try have xnd : ¬ e < x := fun w => xm w.le
    try subst y
    try have yle := yl.le
    try have yue := yu.le
    try have yln := yl.not_ge
    try have yun := yu.not_ge
    try have yls := yl.not_gt
    try have yus := yu.not_gt
    try have yla := yl.ne'
    try have yua := yu.ne
    try have ylo := a.trans yl
    try have yhi := yu.trans b
    try have ylow := ylo.ne'
    try have yhigh := yhi.ne
    try have yna : y ≠ ⊥ := fun w => yn (le_trans w.le bot_le : y ≤ e)
    try have ynb : y ≠ ⊤ := fun w => ym (le_trans le_top w.ge : e ≤ y)
    try have ync : ¬ y < e := fun w => yn w.le
    try have ynd : ¬ e < y := fun w => ym w.le
    try have xy := inf_eq_left.mpr (xu.le.trans yl.le)
    try have yx := inf_eq_right.mpr (yu.le.trans xl.le)
    try have xyt := sup_eq_right.mpr (xu.le.trans yl.le)
    try have yxt := sup_eq_left.mpr (yu.le.trans xl.le)
    simp [Audit.A4800s19.op27,Audit.A4800s19.inc27,a.not_ge,b.not_ge,a.ne',b.ne,c.ne,c.ne', *]

private theorem unify27 (he : Audit.A4800.middle e) (ht : Audit.A4800.Neutral (Audit.A4800.Low e) e T)
    (hs : Audit.A4800.Neutral (Audit.A4800.High e) e S) :
    Audit.A4800.Uni e (Audit.A4800.stop (L:=Lᵒᵈ) (Audit.A4800.uOne (L:=Lᵒᵈ) e S T)) ↔ Audit.A4800s19.laws27 (fun _ => True) e (Audit.A4800s19.op27 e T S) := by
  rw [match27 he ht hs]
  exact convert27 (A := Set.univ) (Set.mem_univ e)

theorem solution : Audit.A4800.claim_19 ↔ Audit.A4800s19.claim_1 := by
  constructor
  · intro h X _ _ d lo hi p q hp hq sep
    have hd : Audit.A4800.middle d := ⟨bot_lt_iff_ne_bot.mpr lo,lt_top_iff_ne_top.mpr hi⟩
    have P : Audit.A4800.Neutral (Audit.A4800.Low d) d p := (convert27 (A := Audit.A4800.Low d) le_rfl).mpr hp
    have Q : Audit.A4800.Neutral (Audit.A4800.High d) d q := (convert27 (A := Audit.A4800.High d) le_rfl).mpr hq
    have law := unify27 hd P Q
    have criterion := (h X d hd p q P Q (fun x hx y h g => (sep x y hx.symm ⟨g,h⟩).symm))
    exact ⟨fun x => criterion.mp (law.mpr x), fun x => law.mp (criterion.mpr x)⟩
  · intro h X _ _ d hd p q hp hq sep
    have law := unify27 hd hp hq
    have criterion := (h X d hd.1.ne' hd.2.ne p q
      ((convert27 (A := Audit.A4800.Low d) le_rfl).mp hp) ((convert27 (A := Audit.A4800.High d) le_rfl).mp hq)
      (fun x y hx h => (sep x hx.symm y h.2 h.1).symm))
    exact ⟨fun x => criterion.mp (law.mp x), fun x => law.mpr (criterion.mpr x)⟩

end Sub.S8870
