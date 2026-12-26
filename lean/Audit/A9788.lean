import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9788

open Set
open scoped Classical

abbrev Bin (X : Type) := X → X → X

variable {X : Type} {A B C : Set X} {P Q : Bin X}

structure Semi (A : Set X) (P : Bin X) : Prop where
  mul : ∀ x ∈ A, ∀ y ∈ A, P x y ∈ A
  comm : ∀ x ∈ A, ∀ y ∈ A, P x y = P y x
  assoc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, P (P x y) z = P x (P y z)

structure Regular [PartialOrder X] (A : Set X) (P : Bin X) : Prop extends Semi A P where
  inc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, y ≤ z → P x y ≤ P x z

structure Neutral [PartialOrder X] (A : Set X) (e : X) (P : Bin X) : Prop extends Regular A P where
  mem : e ∈ A
  unit : ∀ x ∈ A, P e x = x

def Uni [PartialOrder X] (e : X) (P : Bin X) := Neutral univ e P

theorem Neutral.right [PartialOrder X] {e : X} (p : Neutral A e P) {x : X} (i : x ∈ A) :
    P x e = x := (p.comm x i e p.mem).trans (p.unit x i)

theorem Neutral.flip [PartialOrder X] {e : X} (p : Neutral A e P) :
    Neutral (X:=Xᵒᵈ) A e P :=
  ⟨⟨p.toSemi,fun x i y j z k l => p.inc x i z k y j l⟩,p.mem,p.unit⟩

variable {L : Type} [Lattice L] {e x y z : L} {T S R U : Bin L}

def middle [BoundedOrder L] (e : L) := ⊥ < e ∧ e < ⊤

abbrev Low (e : L) := Iic e
abbrev High (e : L) := Ici e

def sideways {Z : Type} [PartialOrder Z] (e x : Z) := ¬ x ≤ e ∧ ¬ e ≤ x

structure Closing (c : L → L) : Prop where
  ext : ∀ x, x ≤ c x
  join : ∀ x y, c (x ⊔ y) = c x ⊔ c y
  idem : ∀ x, c (c x) = c x

abbrev Inside (d : L → L) := Closing (L:=Lᵒᵈ) d

variable {c d : L → L}

theorem closed_id : Closing (id : L → L) := ⟨fun _ => le_rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem join_neutral (e : L) : Neutral (High e) e (fun x y => x ⊔ y) :=
  ⟨⟨⟨fun _ i _ _ => le_sup_of_le_left i,fun _ _ _ _ => sup_comm _ _,
    fun _ _ _ _ _ _ => sup_assoc _ _ _⟩,fun _ _ _ _ _ _ l => sup_le_sup_left l _⟩,
    le_rfl,fun _ i => sup_eq_right.mpr i⟩

variable [BoundedOrder L]

abbrev StrictLo (e x : L) := ⊥ < x ∧ x < e

abbrev StrictHi (e x : L) := e < x ∧ x < ⊤

def comparable (e : L) (c d : L → L) : Prop :=
  ∀ x, ¬ e ≤ x → c x ≤ d x

noncomputable def liftAt (e : L) (c d : L → L) (x : L) : L :=
  if x = ⊥ then ⊥ else (if x ≤ e then c x else d x) ⊓ (x ⊔ e)

noncomputable def act (e : L) (f : L → L) (t x : L) : L :=
  if t = e then x else f x

noncomputable def merge (e : L) (S : Bin L) (f : L → L) (x y : L) : L :=
  if e ≤ x then (if e ≤ y then S x y else act e f x y)
  else if e ≤ y then act e f y x else ⊥

noncomputable def con (e : L) (S : Bin L) (c d : L → L) : Bin L :=
  merge e S (liftAt e c d)

noncomputable def crown (P : Bin L) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then ⊤ else P x y

noncomputable def capCon (e : L) (S : Bin L) (c d : L → L) : Bin L :=
  crown (con e S c d)

theorem lift_bot : liftAt e c d ⊥ = ⊥ := by simp [liftAt]

theorem lift_lower (p : Closing c) (q : Closing d) : x ≤ liftAt e c d x := by
  unfold liftAt
  split
  · simp_all
  refine le_inf ?_ le_sup_left
  split
  · exact p.ext x
  · exact q.ext x

theorem lift_upper : liftAt e c d x ≤ x ⊔ e := by
  unfold liftAt
  split
  · exact bot_le
  · exact inf_le_right

variable {f : L → L} {t u : L}

theorem merge_left (i : e ≤ x) (j : ¬ e ≤ y) : merge e S f x y = act e f x y := by
  simp [merge,i,j]

theorem merge_right (i : ¬ e ≤ x) (j : e ≤ y) : merge e S f x y = act e f y x := by
  simp [merge,i,j]

theorem merge_zero (i : ¬ e ≤ x) (j : ¬ e ≤ y) : merge e S f x y = ⊥ := by
  simp [merge,i,j]

theorem cause (u : Uni e U) (z : x ≠ ⊥) (r : U x x = ⊥)
    (b : U ⊥ t = ⊥) : ¬ e ≤ U x t := by
  intro h
  have k : Neutral univ e U := u
  have a := k.assoc x trivial x trivial t trivial
  rw [r,b] at a
  have j := k.inc x trivial e trivial _ trivial h
  rw [k.right trivial,← a] at j
  exact z (le_bot_iff.mp j)

theorem con_mixed (o : ¬ e ≤ x) (i : e < y) : con e S c d x y = liftAt e c d x := by
  rw [con,merge_right o i.le,act,ite_eq_right i.ne']

theorem con_bot (w : ⊥ < e) (p : e ≤ t) : con e S c d ⊥ t = ⊥ := by
  rw [con,merge_right w.not_ge p]
  simp [act,lift_bot]

theorem dualUni {Y : Type} [PartialOrder Y] {e : Y} {U : Bin Y} :
    Uni e U ↔ Uni (X:=Yᵒᵈ) e U :=
  ⟨fun h => h.flip,fun h => h.flip⟩

theorem centerDual (a : middle e) : middle (L:=Lᵒᵈ) e := ⟨a.2,a.1⟩

noncomputable abbrev normCon (e : L) (T : Bin L) (c d : L → L) : Bin L :=
  con (L:=Lᵒᵈ) e T c d

def maxStar {Y : Type} [PartialOrder Y] (e : Y) (U : Bin Y) :=
  Uni e U ∧ ∀ x y, x < e → e < y → U x y = y

def minOne (e : L) (U : Bin L) :=
  Uni e U ∧ (∀ x y, StrictHi e x → ¬ e ≤ y → U x y = y) ∧
    ∀ y, ¬ e ≤ y → U ⊤ y = ⊤

def maxZero (e : L) (U : Bin L) :=
  Uni e U ∧ (∀ x y, StrictLo e x → ¬ y ≤ e → U x y = y) ∧
    ∀ y, ¬ y ≤ e → U ⊥ y = ⊥

def small {Y : Type} (D : Y → Prop) := ∃ u, ∀ y, D y → y = u

noncomputable abbrev floorCon (e : L) (T : Bin L) (c d : L → L) : Bin L :=
  capCon (L:=Lᵒᵈ) e T c d

def allIncomparable {Y : Type} [PartialOrder Y] (D : Y → Prop) : Prop :=
  ∀ x y, D x → D y → sideways x y

theorem literal_empty {Y : Type} [PartialOrder Y] {D : Y → Prop}
    (h : allIncomparable D) (x : Y) : ¬ D x :=
  fun a => (h x x a a).1 le_rfl

theorem literal_small {D : L → Prop} (h : allIncomparable D) : small D :=
  ⟨⊥, fun x hx => (literal_empty h x hx).elim⟩

theorem small_flip (h : small (StrictHi e)) :
    small (StrictLo (L:=Lᵒᵈ) e) := by
  obtain ⟨t,k⟩ := h
  exact ⟨t,fun y i => k y i.symm⟩

theorem fix_lower (p : Closing c) (q : Closing d) (s : small (StrictLo e))
    (i : y < e) (o : y ≠ ⊥ → ¬ e ≤ liftAt e c d y) : liftAt e c d y = y := by
  by_cases z : y = ⊥
  · rw [z,lift_bot]
  obtain ⟨t,k⟩ := s
  have j := bot_lt_iff_ne_bot.mpr z
  have a : StrictLo e (liftAt e c d y) :=
    ⟨j.trans_le (lift_lower p q),
      lt_of_le_not_ge (lift_upper.trans (sup_le i.le le_rfl)) (o z)⟩
  exact (k _ a).trans (k _ ⟨j,i⟩).symm

theorem cap_fixed (a : middle e) (p : Closing c) (q : Closing d)
    (u : Uni e (capCon e S c d)) (s : small (StrictLo e)) (b : small (sideways e)) :
    minOne e (capCon e S c d) := by
  refine ⟨u,?_,fun y _ => by simp [capCon,crown]⟩
  intro x y i j
  have t : y ≠ ⊤ := fun l => j (le_top.trans l.ge)
  have v : capCon e S c d y x = liftAt e c d y := by
    simp [capCon,crown,t,i.2.ne,con_mixed j i.1]
  have o : y ≠ ⊥ → ¬ e ≤ liftAt e c d y := by
    intro z
    rw [← v]
    exact cause u z (by simp [capCon,crown,t,con,merge_zero j j])
      (by simp [capCon,crown,(a.1.trans a.2).ne,i.2.ne,con_bot a.1 i.1.le])
  rw [u.comm x trivial y trivial,v]
  by_cases l : y ≤ e
  · exact fix_lower p q s (lt_of_le_not_ge l j) o
  obtain ⟨z,k⟩ := b
  have hy : sideways e y := ⟨l,j⟩
  have hf : sideways e (liftAt e c d y) :=
    ⟨fun w => l ((lift_lower p q).trans w),o (fun h => l (h.le.trans bot_le))⟩
  exact (k _ hf).trans (k _ hy).symm

theorem above_fixed (a : middle e) (p : Closing c) (q : Closing d)
    (u : Uni e (con e S c d)) (s : small (StrictLo e)) (i : e < x) (j : y < e) :
    con e S c d x y = y := by
  rw [u.comm x trivial y trivial,con_mixed j.not_ge i]
  apply fix_lower p q s j
  intro z
  rw [← con_mixed (S:=S) j.not_ge i]
  exact cause u z (merge_zero j.not_ge j.not_ge) (con_bot a.1 i.le)

def literalPair (D E : L → Prop) :=
  (small D ∧ small E) ∨ (allIncomparable D ∧ allIncomparable E)

theorem pair_small {D E : L → Prop} (h : literalPair D E) : small D ∧ small E :=
  h.elim id (fun k => ⟨literal_small k.1,literal_small k.2⟩)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      Uni e (normCon e T c d) → (small (StrictHi e) ∨ allIncomparable (StrictHi e)) →
      maxStar e (normCon e T c d)

def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d → Uni e (capCon e S c d) →
      literalPair (StrictLo e) (sideways e) → minOne e (capCon e S c d)

def claim_3 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      Uni e (floorCon e T c d) → literalPair (StrictHi e) (sideways e) → maxZero e (floorCon e T c d)

theorem prove_claim_1 : claim_1 := by
  intro L _ _ e a T _ c d p q _ u z
  refine ⟨u,fun x y i j => ?_⟩
  exact above_fixed (L:=Lᵒᵈ) (centerDual a) p q (dualUni.mp u)
    (small_flip (z.elim id literal_small)) i j

theorem prove_claim_2 : claim_2 := by
  intro L _ _ e a S _ c d p q _ u z
  exact cap_fixed a p q u (pair_small z).1 (pair_small z).2

theorem prove_claim_3 : claim_3 := by
  intro L _ _ e a T _ c d p q _ u z
  obtain ⟨s,t,h⟩ := pair_small z
  have w : Uni (X:=Lᵒᵈ) e (capCon (L:=Lᵒᵈ) e T c d) := dualUni.mp u
  obtain ⟨_,k,j⟩ := cap_fixed (L:=Lᵒᵈ) (centerDual a) p q w (small_flip s)
    ⟨t,fun y i => h y i.symm⟩
  exact ⟨u,fun x y i v => k x y i.symm v,j⟩

def short (e : L) (S : Bin L) : Prop :=
  ∀ x y, StrictHi e x → StrictHi e y → S x y < ⊤

def crownLaw (e : L) (S : Bin L) (U : Bin L) (K : Prop) :=
  (K → (Uni e U ↔ short e S)) ∧
    ((∃ t, StrictHi e t) → (Uni e U ↔ short e S ∧ K))

abbrev Five := Fin 5

theorem five_center : middle (2 : Five) := by
  unfold middle
  decide

theorem five_only (x : Five) (i : StrictHi 2 x) : x = 3 := by
  have t : ∀ j : Fin 5, (2:Fin 5) < j → j < 4 → j = 3 := by decide
  exact t x i.1 i.2

theorem five_short : short (2 : Five) (fun x y => x ⊔ y) := by
  intro x y i j
  rw [five_only x i,five_only y j]
  decide

def allRows (e : L) (S : Bin L) (d : L → L) (U : Bin L) : Prop :=
  ∀ x y,
    let a := (e ≤ x ∧ x < ⊤) ∧ e ≤ y ∧ y < ⊤
    let b := ((x < e ∨ sideways e x) ∧ y = e) ∨ (StrictLo e x ∧ StrictHi e y)
    let c := (x = e ∧ (y < e ∨ sideways e y)) ∨ (StrictHi e x ∧ StrictHi e y)
    let f := sideways e x ∧ StrictHi e y
    let g := StrictHi e x ∧ sideways e y
    let t := x = ⊤ ∨ y = ⊤
    (a → U x y = S x y) ∧ (b → U x y = x) ∧ (c → U x y = y) ∧
    (f → U x y = d x ⊓ (x ⊔ e)) ∧ (g → U x y = d y ⊓ (y ⊔ e)) ∧
    (t → U x y = ⊤) ∧ (¬ (a ∨ b ∨ c ∨ f ∨ g ∨ t) → U x y = ⊥)

def claim_4 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S → ∀ d : L → L, Closing d →
    ∃ U : Bin L, allRows e S d U ∧ crownLaw e S U (∀ x, sideways e x → ¬ e ≤ d x)

theorem no_operation (U : Bin Five) : ¬ allRows 1 (fun x y => x ⊔ y) id U := by
  intro rows
  have a : U 3 2 = 3 := (rows 3 2).1 (by decide)
  have b : U 3 2 = 2 := (rows 3 2).2.2.1 (.inr (by decide))
  exact (by decide : (3 : Five) ≠ 2) (a.symm.trans b)

def compatible : Bin Five :=
  ![![0,0,0,0,4],![0,0,1,1,4],![0,1,2,3,4],![0,0,3,3,4],![4,4,4,4,4]]

theorem table_exists : allRows 2 (fun x y => x ⊔ y) id compatible := by
  simp only [allRows, sideways, StrictLo, StrictHi]
  intro x y
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> revert y x <;> decide +kernel

theorem not_commutative (U : Bin Five) (rows : allRows 2 (fun x y => x ⊔ y) id U) :
    ¬ Uni 2 U := by
  have a : U 1 3 = 1 := (rows 1 3).2.1 (.inr (by decide))
  have b : U 3 1 = 0 := (rows 3 1).2.2.2.2.2.2 (by unfold sideways StrictLo StrictHi; decide)
  intro u
  exact (by decide : (1 : Five) ≠ 0) (a.symm.trans ((u.comm 1 trivial 3 trivial).trans b))

theorem both_fail (U : Bin Five) (rows : allRows 2 (fun x y => x ⊔ y) id U) :
    ¬ ((∀ x : Five, sideways 2 x → ¬ 2 ≤ id x) → (Uni 2 U ↔ short (2 : Five) (fun x y => x ⊔ y))) ∧
    ¬ ((∃ t : Five, StrictHi 2 t) → (Uni 2 U ↔ short (2 : Five) (fun x y => x ⊔ y) ∧
        (∀ x : Five, sideways 2 x → ¬ 2 ≤ id x))) := by
  have k : ∀ x : Five, sideways 2 x → ¬ 2 ≤ id x := fun _ h => h.2
  exact ⟨fun a => not_commutative U rows ((a k).mpr five_short),
    fun b => not_commutative U rows ((b ⟨3,by decide⟩).mpr ⟨five_short,k⟩)⟩

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  obtain ⟨U,rows,law⟩ := h Five 2 five_center _ (join_neutral _) id closed_id
  exact (both_fail U rows).1 law.1

end Audit.A9788
