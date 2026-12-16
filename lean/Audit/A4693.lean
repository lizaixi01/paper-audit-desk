import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4693

open Set
open scoped Classical

variable {L : Type} [Lattice L]

def modularLaw (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)

def pentagon (L : Type) [Lattice L] : Prop :=
  ∃ p x y q z : L, p < x ∧ x < y ∧ y < q ∧ p < z ∧ z < q ∧
    x ⊓ z = p ∧ y ⊓ z = p ∧ x ⊔ z = q ∧ y ⊔ z = q

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [Nontrivial L], modularLaw L ↔ ¬ pentagon L

theorem prove_claim_1 : claim_1 := by
  intro L _ _
  constructor
  · rintro h ⟨p,x,y,q,z,hp,hx,hy,hz,_,_,hmi,hj,_⟩
    have e := h y x z hx.le
    rw [hj,hmi,inf_eq_left.mpr hy.le,sup_eq_left.mpr hp.le] at e
    exact hx.ne e.symm
  · intro h a b c le
    by_contra bad
    let x := b ⊔ (a ⊓ c)
    let y := a ⊓ (b ⊔ c)
    have xy : x < y := lt_of_le_of_ne
      (sup_le (le_inf le le_sup_left) (inf_le_inf_left a le_sup_right)) (Ne.symm bad)
    have xz : x ⊓ c = a ⊓ c :=
      le_antisymm (inf_le_inf_right c (xy.le.trans inf_le_left)) (le_inf le_sup_right inf_le_right)
    have yz : y ⊓ c = a ⊓ c := by
      exact le_antisymm (inf_le_inf_right c inf_le_left) (xz ▸ inf_le_inf_right c xy.le)
    have xu : x ⊔ c = b ⊔ c := by
      exact le_antisymm (sup_le (xy.le.trans inf_le_right) le_sup_right) (sup_le_sup_right le_sup_left _)
    have yu : y ⊔ c = b ⊔ c :=
      le_antisymm (sup_le inf_le_right le_sup_right) (xu ▸ sup_le_sup_right xy.le _)
    apply h
    refine ⟨a ⊓ c,x,y,b ⊔ c,c,?_,xy,?_,?_,?_,xz,yz,xu,yu⟩
    · refine lt_of_le_of_ne le_sup_right ?_
      intro eq
      have xc : x ≤ c := eq ▸ inf_le_right
      have yc : y ≤ c := (show y ≤ b ⊔ c from inf_le_right).trans
        (by rw [← xu,sup_eq_right.mpr xc])
      exact xy.not_ge ((le_inf (show y ≤ a from inf_le_left) yc).trans le_sup_right)
    · refine lt_of_le_of_ne inf_le_right ?_
      intro eq
      have cy : c ≤ y := by rw [eq];exact le_sup_right
      have cx : c ≤ x := (inf_eq_right.mpr cy).symm.le.trans (yz.le.trans le_sup_right)
      exact xy.not_ge (eq.le.trans (sup_le le_sup_left cx))
    · refine lt_of_le_of_ne inf_le_right ?_
      intro eq
      have cx : c ≤ x := by rw [← eq];exact le_sup_right
      exact xy.not_ge ((show y ≤ b ⊔ c from inf_le_right).trans
        (by rw [← xu,sup_eq_left.mpr cx]))
    · refine lt_of_le_of_ne le_sup_right ?_
      intro eq
      have yc : y ≤ c := (show y ≤ b ⊔ c from inf_le_right).trans eq.ge
      exact xy.not_ge ((le_inf inf_le_left yc).trans le_sup_right)

abbrev Bin (L : Type) := L → L → L

def pseudo {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, T ⊥ x = ⊥) ∧ (∀ x, Monotone (T x)) ∧ ∀ x y, T x y = T y x

def tnorm {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, Monotone (T x)) ∧ (∀ x y, T x y = T y x) ∧
    ∀ x y z, T (T x y) z = T x (T y z)

def joins (T : Bin L) := ∀ x y z, T x (y ⊔ z) = T x y ⊔ T x z

def leftC {X : Type} [CompleteLattice X] (T : Bin X) :=
  ∀ x (S : Set X), S.Nonempty → T x (sSup S) = sSup (T x '' S)

def rightC {X : Type} [CompleteLattice X] (T : Bin X) :=
  ∀ x (S : Set X), S.Nonempty → T x (sInf S) = sInf (T x '' S)

def hasLC (X : Type) [CompleteLattice X] := ∃ T : Bin X, tnorm T ∧ leftC T
def hasCont (X : Type) [CompleteLattice X] := ∃ T : Bin X, tnorm T ∧ leftC T ∧ rightC T
def hasP (X : Type) [CompleteLattice X] := ∃ T : Bin X, pseudo T ∧ leftC T
def hasJoinP (X : Type) [Lattice X] [BoundedOrder X] := ∃ T : Bin X, pseudo T ∧ joins T

theorem toPseudo [BoundedOrder L] {T : Bin L} (h : tnorm T) : pseudo T := by
  refine ⟨h.1,fun x => le_bot_iff.mp ?_,h.2.1,h.2.2.1⟩
  exact (h.2.1 ⊥ (show x ≤ ⊤ from le_top)).trans
    ((h.2.2.1 _ _).le.trans (h.1 ⊥).le)

theorem pseudo.infBound [BoundedOrder L] {T : Bin L} (h : pseudo T) (x y : L) :
    T x y ≤ x ⊓ y := by
  have le (x y : L) : T x y ≤ x :=
    (h.2.2.1 x (show y ≤ ⊤ from le_top)).trans ((h.2.2.2 _ _).le.trans (h.1 x).le)
  exact le_inf (le _ _) ((h.2.2.2 _ _).le.trans (le _ _))

variable {X : Type} [CompleteLattice X]

theorem leftC.joins {T : Bin X} (h : leftC T) : joins T := by
  intro x y z
  simpa using h x {y,z} (by simp)

theorem finiteLeft [Finite X] {T : Bin X} (h : joins T) : leftC T := by
  intro x S hn
  have fin : S.Finite := S.toFinite
  induction S,fin using Set.Finite.induction_on with
  | empty => simp at hn
  | @insert a S _ _ ih =>
    rcases S.eq_empty_or_nonempty with z|p
    · simp [z]
    · rw [sSup_insert,h x,ih p,image_insert_eq,sSup_insert]

def claim_2 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X] [Finite X] (T : Bin X), leftC T ↔ joins T

theorem prove_claim_2 : claim_2 := fun _ _ _ _ _ => ⟨leftC.joins,finiteLeft⟩

def claim_3 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] (T : Bin L),
    (tnorm T → pseudo T) ∧ (pseudo T → (∀ x, T x ⊤ = x) ∧ (∀ x, T x ⊥ = ⊥) ∧
      ∀ x y, T x y ≤ x ⊓ y)

theorem prove_claim_3 : claim_3 :=
  fun _ _ _ _ _ => ⟨toPseudo,fun h => ⟨fun _ => (h.2.2.2 _ _).trans (h.1 _),
    fun _ => (h.2.2.2 _ _).trans (h.2.1 _),h.infBound⟩⟩

def claim_4 : Prop :=
  ∀ (L : Type) [Lattice L] [Nontrivial L],
    (modularLaw L ↔ ∀ x y z : L, (x ⊔ y) ⊓ ((x ⊓ y) ⊔ z) = (x ⊓ y) ⊔ ((x ⊔ y) ⊓ z)) ∧
    (modularLaw L ↔ modularLaw Lᵒᵈ)

theorem dualLaw (h : modularLaw L) : modularLaw Lᵒᵈ := by
  intro a b c e
  change (OrderDual.ofDual a) ⊔ (OrderDual.ofDual b ⊓ OrderDual.ofDual c) =
    OrderDual.ofDual b ⊓ (OrderDual.ofDual a ⊔ OrderDual.ofDual c)
  exact (h _ _ _ e).symm

theorem prove_claim_4 : claim_4 := by
  intro L _ _
  refine ⟨⟨fun h x y z => h _ _ _ (inf_le_left.trans le_sup_left),?_⟩,dualLaw,dualLaw (L:=Lᵒᵈ)⟩
  intro h a b c e
  simpa only [sup_eq_left.mpr e,inf_eq_right.mpr e] using h a b c

noncomputable instance upperComplete (a : X) : CompleteLattice (Ici a) :=
  inferInstanceAs (CompleteLattice (Iic (OrderDual.toDual a))ᵒᵈ)

def seam (b : X) := ∀ x : X, x ≤ b ∨ b ≤ x

def dn (b x : X) : Iic b := ⟨x ⊓ b,inf_le_right⟩
def up (b x : X) : Ici b := ⟨x ⊔ b,le_sup_right⟩

theorem dn_at {b x : X} (h : x ≤ b) : (dn b x).val = x := inf_eq_left.mpr h
theorem up_at {b x : X} (h : b ≤ x) : (up b x).val = x := sup_eq_left.mpr h
theorem dn_hi {b x : X} (h : b ≤ x) : dn b x = ⊤ := Subtype.ext (inf_eq_right.mpr h)
theorem up_lo {b x : X} (h : x ≤ b) : up b x = ⊥ := Subtype.ext (sup_eq_right.mpr h)

variable {b : X}

theorem dn_mono (b : X) : Monotone (dn b) :=
  fun _ _ h => inf_le_inf_right _ h
theorem up_mono (b : X) : Monotone (up b) :=
  fun _ _ h => sup_le_sup_right h _

theorem test_le (h : seam b) (x y : X) : x ≤ y ↔ dn b x ≤ dn b y ∧ up b x ≤ up b y := by
  refine ⟨fun l => ⟨dn_mono _ l,up_mono _ l⟩,?_⟩
  rintro ⟨d,u⟩
  change x ⊓ b ≤ y ⊓ b at d
  change x ⊔ b ≤ y ⊔ b at u
  rcases h x with lo|hi
  · exact (le_inf le_rfl lo).trans (d.trans inf_le_left)
  rcases h y with ly|hy
  · have by' : b ≤ y := (le_inf hi le_rfl).trans (d.trans inf_le_left)
    exact le_sup_left.trans (u.trans (sup_le le_rfl by'))
  · exact le_sup_left.trans (u.trans (sup_le le_rfl hy))

theorem test_eq (h : seam b) {x y : X} (d : dn b x = dn b y) (u : up b x = up b y) : x = y :=
  le_antisymm ((test_le h _ _).mpr ⟨d.le,u.le⟩) ((test_le h _ _).mpr ⟨d.ge,u.ge⟩)

theorem dn_sup (h : seam b) (S : Set X) : dn b (sSup S) = sSup (dn b '' S) := by
  refine le_antisymm ?_ (sSup_le (by rintro _ ⟨x,hx,rfl⟩;exact dn_mono _ (le_sSup hx)))
  by_cases e : ∀ x ∈ S, x ≤ b
  · change sSup S ⊓ b ≤ (sSup (dn b '' S)).val
    apply le_trans inf_le_left
    refine sSup_le (fun x hx => ?_)
    rw [← dn_at (e _ hx)]
    exact show dn b x ≤ sSup (dn b '' S) from le_sSup (mem_image_of_mem _ hx)
  · push Not at e
    obtain ⟨x,hx,hx'⟩ := e
    have ht : (⊤ : Iic b) ∈ dn b '' S := ⟨x,hx,dn_hi ((h x).resolve_left hx')⟩
    exact le_top.trans (le_sSup ht)

theorem up_sup (b : X) (S : Set X) : up b (sSup S) = sSup (up b '' S) := by
  refine le_antisymm ?_ (sSup_le (by rintro _ ⟨x,hx,rfl⟩;exact up_mono _ (le_sSup hx)))
  change sSup S ⊔ b ≤ (sSup (up b '' S)).val
  refine sup_le (sSup_le (fun x hx => ?_)) (sSup (up b '' S)).property
  have u : up b x ≤ sSup (up b '' S) := le_sSup (mem_image_of_mem _ hx)
  exact le_sup_left.trans (show x ⊔ b ≤ _ from u)

noncomputable def combine (D : Bin (Iic b)) (U : Bin (Ici b)) (x y : X) : X :=
  if b ≤ x ∧ b ≤ y then (U (up b x) (up b y)).val else (D (dn b x) (dn b y)).val

theorem dn_val (x : Iic b) : dn b x.val = x := Subtype.ext (dn_at x.property)
theorem up_val (x : Ici b) : up b x.val = x := Subtype.ext (up_at x.property)

variable {D : Bin (Iic b)} {U : Bin (Ici b)}

theorem dn_combine (d : tnorm D) (U : Bin (Ici b)) (x y : X) :
    dn b (combine D U x y) = D (dn b x) (dn b y) := by
  unfold combine
  split
  · next h => rw [dn_hi (U _ _).property,dn_hi h.1,dn_hi h.2,d.1]
  · exact dn_val _

theorem up_combine (h : seam b) (D : Bin (Iic b)) (u : tnorm U) (x y : X) :
    up b (combine D U x y) = U (up b x) (up b y) := by
  unfold combine
  split
  · exact up_val _
  · next n =>
      rw [up_lo (D _ _).property]
      by_cases e : b ≤ x
      · rw [up_lo ((h y).resolve_right (fun p => n ⟨e,p⟩)),u.2.2.1,(toPseudo u).2.1]
      · rw [up_lo ((h x).resolve_right e),(toPseudo u).2.1]

theorem combined (h : seam b) (d : tnorm D) (u : tnorm U) : tnorm (combine D U) := by
  have a := dn_combine d U
  have c := up_combine h D u
  refine ⟨fun x => test_eq h ?_ ?_,fun x y z e => (test_le h _ _).mpr ⟨?_,?_⟩,
    fun x y => test_eq h ?_ ?_,fun x y z => test_eq h ?_ ?_⟩
  · rw [a,dn_hi le_top,d.1]
  · rw [c,show up b ⊤ = ⊤ from Subtype.ext (up_at le_top),u.1]
  · rw [a,a];exact d.2.1 _ (dn_mono _ e)
  · rw [c,c];exact u.2.1 _ (up_mono _ e)
  · rw [a,a,d.2.2.1]
  · rw [c,c,u.2.2.1]
  · simp only [a,d.2.2.2]
  · simp only [c,u.2.2.2]

variable {Y : Type} [CompleteLattice Y] {T : Bin X} {V : Bin Y} {f : X → Y}

theorem projLC (sp : ∀ S, f (sSup S) = sSup (f '' S))
    (hom : ∀ x y, f (T x y) = V (f x) (f y)) (vc : leftC V)
    (x : X) (S : Set X) (n : S.Nonempty) :
    f (T x (sSup S)) = f (sSup (T x '' S)) := by
  rw [hom,sp,sp,vc _ _ (n.image f),image_image,image_image]
  simp only [hom]

theorem quotientLC (sur : Function.Surjective f) (sp : ∀ S, f (sSup S) = sSup (f '' S))
    (hom : ∀ x y, f (T x y) = V (f x) (f y)) (tc : leftC T) : leftC V := by
  intro y S hn
  obtain ⟨x,rfl⟩ := sur y
  have e : f '' (f ⁻¹' S) = S := image_preimage_eq S sur
  have h := congrArg f (tc x _ (hn.preimage sur))
  rw [hom,sp,sp,e,image_image] at h
  simp only [hom] at h
  rw [h,← image_image,e]

theorem glueLC (h : seam b) (d : tnorm D) (u : tnorm U) :
    leftC (combine D U) ↔ leftC D ∧ leftC U := by
  have a := dn_combine d U
  have c := up_combine h D u
  constructor
  · intro l
    exact ⟨quotientLC (fun x => ⟨_,dn_val x⟩) (dn_sup h) a l,
      quotientLC (fun x => ⟨_,up_val x⟩) (up_sup b) c l⟩
  · rintro ⟨dl,ul⟩ x S n
    exact test_eq h (projLC (dn_sup h) a dl x S n) (projLC (up_sup b) c ul x S n)

theorem glue_lower (d : tnorm D) (u : tnorm U) (x y : Iic b) :
    combine D U x.val y.val = (D x y).val := by
  unfold combine
  rw [dn_val,dn_val,up_lo x.property,up_lo y.property,(toPseudo u).2.1]
  split
  · next h =>
      have xt : x = ⊤ := Subtype.ext (le_antisymm x.property h.1)
      have yt : y = ⊤ := Subtype.ext (le_antisymm y.property h.2)
      rw [xt,yt,d.1]
      rfl
  · rfl

theorem glue_upper (D : Bin (Iic b)) (U : Bin (Ici b)) (x y : Ici b) :
    combine D U x.val y.val = (U x y).val := by
  unfold combine
  rw [ite_eq_left ⟨x.property,y.property⟩,up_val,up_val]

theorem glue_cross (d : tnorm D) (u : tnorm U) (h : seam b) (x : Iic b) (y : Ici b) :
    combine D U x.val y.val = x.val ⊓ y.val := by
  rw [inf_eq_left.mpr (x.property.trans y.property)]
  apply test_eq h
  · rw [dn_combine d,dn_hi y.property,d.2.2.1,d.1]
  · rw [up_combine h _ u,up_lo x.property,(toPseudo u).2.1]

def claim_5 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (b : X), seam b →
    ∀ (D : Bin (Iic b)) (U : Bin (Ici b)), tnorm D → tnorm U →
    tnorm (combine D U) ∧
    (∀ (x y : Iic b), combine D U x.val y.val = (D x y).val) ∧
    (∀ (x y : Ici b), combine D U x.val y.val = (U x y).val) ∧
    (∀ (x : Iic b) (y : Ici b), combine D U x.val y.val = x.val ⊓ y.val) ∧
    (leftC (combine D U) ↔ leftC D ∧ leftC U)

theorem prove_claim_5 : claim_5 := fun _ _ _ h _ _ d u =>
  ⟨combined h d u,glue_lower d u,glue_upper _ _,glue_cross d u h,glueLC h d u⟩

def gluedExistence : Prop :=
  ∀ (X : Type) [CompleteLattice X] (b : X), seam b →
    hasLC (Iic b) → hasLC (Ici b) → hasLC X

theorem internalGlued : gluedExistence := by
  rintro X _ b h ⟨D,d,dc⟩ ⟨U,u,uc⟩
  exact ⟨_,combined h d u,(glueLC h d u).mpr ⟨dc,uc⟩⟩

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q
def M (q : L) := ∀ x y, x ⊓ y = q → x = q ∨ y = q
def completeJ (q : X) := ∀ S : Set X, sSup S = q → q ∈ S
def gap (b : X) := ∃ c : X, c < b ∧ ∀ x : X, x < b → x ≤ c
def ordinalCut (b : X) := seam b ∧ gap b

def claim_7 : Prop := ∀ (X : Type) [CompleteLattice X] (q : X), completeJ q → J q

theorem prove_claim_7 : claim_7 := by
  intro X _ q h x y e
  simpa [eq_comm (a:=q)] using h {x,y} (by simpa)

theorem inheritJ (q : Iic b) (h : J q) : J q.val := by
  intro x y e
  have x' : x ≤ b := le_sup_left.trans (e.le.trans q.property)
  have y' : y ≤ b := le_sup_right.trans (e.le.trans q.property)
  exact (h ⟨x,x'⟩ ⟨y,y'⟩ (Subtype.ext e)).imp (congrArg Subtype.val) (congrArg Subtype.val)

theorem gap_completeJ (h : gap b) : completeJ (⊤ : Iic b) := by
  obtain ⟨c,hc,l⟩ := h
  intro S e
  by_contra n
  have lim : sSup S ≤ (⟨c,hc.le⟩ : Iic b) := by
    refine sSup_le (fun x hx => l x.val (lt_of_le_of_ne x.property (fun u => n ?_)))
    exact (show x = ⊤ from Subtype.ext u) ▸ hx
  rw [e] at lim
  exact hc.not_ge lim

noncomputable def weakT [BoundedOrder L] (x y : L) : L :=
  if x = ⊤ then y else if y = ⊤ then x else ⊥

theorem weak_tnorm (L : Type) [Lattice L] [BoundedOrder L] : tnorm (weakT (L:=L)) := by
  refine ⟨by simp [weakT],?_,?_,?_⟩
  · intro x y z e
    by_cases hx : x = ⊤
    · simpa [weakT,hx] using e
    by_cases hy : y = ⊤
    · have hz := top_unique (hy ▸ e : ⊤ ≤ z)
      simp [weakT,hx,hy,hz]
    · simp [weakT,hx,hy]
  · intro x y
    by_cases a : x = ⊤ <;> by_cases c : y = ⊤ <;> simp [weakT,a,c]
  · intro x y z
    by_cases a : x = ⊤
    · simp [weakT,a]
    by_cases c : y = ⊤
    · simp [weakT,a,c]
    by_cases p : z = ⊤
    · simp [weakT,a,c,p]; exact Eq.symm
    have n : (⊥ : L) ≠ ⊤ := fun e => a (top_unique (e ▸ bot_le : ⊤ ≤ x))
    simp [weakT,a,c,p,n]

theorem weakest [BoundedOrder L] (V : Bin L) (v : tnorm V) (x y : L) : weakT x y ≤ V x y := by
  by_cases a : x = ⊤
  · rw [a,v.1,(weak_tnorm L).1]
  by_cases c : y = ⊤
  · rw [c,v.2.2.1,v.1,(weak_tnorm L).2.2.1,(weak_tnorm L).1]
  simp [weakT,a,c]

theorem weak_lc (h : completeJ (⊤ : X)) : leftC (weakT (L:=X)) := by
  intro x S _
  refine le_antisymm ?_ (sSup_le (by rintro _ ⟨y,hy,rfl⟩; exact (weak_tnorm X).2.1 _ (le_sSup hy)))
  by_cases a : x = ⊤
  · subst x
    rw [(weak_tnorm X).1]
    exact sSup_le (fun y hy => le_sSup ⟨y,hy,(weak_tnorm X).1 y⟩)
  by_cases e : sSup S = ⊤
  · rw [e]
    exact le_sSup (mem_image_of_mem _ (h S e))
  simp [weakT,a,e]

def claim_8 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (b : X), ordinalCut b →
    seam b ∧ (⊤ : Iic b).val = b ∧ completeJ (⊤ : Iic b) ∧ J (⊤ : Iic b) ∧
    (∀ q : Iic b, J q → J q.val) ∧ tnorm (weakT (L:=Iic b)) ∧
    (∀ V : Bin (Iic b), tnorm V → ∀ x y, weakT x y ≤ V x y) ∧ leftC (weakT (L:=Iic b))

theorem prove_claim_8 : claim_8 := by
  intro X _ b h
  have j := gap_completeJ h.2
  exact ⟨h.1,rfl,j,prove_claim_7 _ _ j,inheritJ,weak_tnorm _,weakest,weak_lc j⟩

def cutT (b : X) (T : Bin X) (x y : Ici b) : Ici b := up b (T x.val y.val)

theorem cut_hom (h : seam b) (t : tnorm T) (x y : X) :
    up b (T x y) = cutT b T (up b x) (up b y) := by
  have bound := (toPseudo t).infBound
  unfold cutT
  rcases h x with xl|xh
  · rw [up_lo ((bound _ _).trans (inf_le_left.trans xl)),up_lo xl]
    exact (up_lo ((bound _ _).trans inf_le_left)).symm
  rcases h y with yl|yh
  · rw [up_lo ((bound _ _).trans (inf_le_right.trans yl)),up_lo yl]
    exact (up_lo ((bound _ _).trans inf_le_right)).symm
  rw [up_at xh,up_at yh]

theorem cut_t (h : seam b) (t : tnorm T) : tnorm (cutT b T) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    change up b (T ⊤ x.val) = x
    rw [t.1,up_val]
  · intro x y z e
    exact up_mono _ (t.2.1 x.val (show y.val ≤ z.val from e))
  · intro x y
    unfold cutT
    rw [t.2.2.1]
  · intro x y z
    obtain ⟨x,rfl⟩ : ∃ a, up b a = x := ⟨_,up_val x⟩
    obtain ⟨y,rfl⟩ : ∃ a, up b a = y := ⟨_,up_val y⟩
    obtain ⟨z,rfl⟩ : ∃ a, up b a = z := ⟨_,up_val z⟩
    simp only [← cut_hom h t,t.2.2.2]

def ordinalExistence : Prop :=
  ∀ (X : Type) [CompleteLattice X] (b : X), ordinalCut b →
    (hasLC X ↔ hasLC (Ici b))

theorem internalOrdinal : ordinalExistence := by
  intro X _ b h
  constructor
  · rintro ⟨T,t,l⟩
    exact ⟨_,cut_t h.1 t,quotientLC (fun x => ⟨_,up_val x⟩) (up_sup b) (cut_hom h.1 t) l⟩
  · exact internalGlued X b h.1 ⟨_,weak_tnorm _,weak_lc (gap_completeJ h.2)⟩

variable {Z : Type} [PartialOrder Z]

def sumModel (k : Bool) (i : X → Z) (j : Y → Z) :=
  (∀ x y, i x ≤ i y ↔ x ≤ y) ∧ (∀ x y, j x ≤ j y ↔ x ≤ y) ∧
  (∀ x y, i x ≤ j y) ∧ (∀ y x, j y ≤ i x ↔ k = false ∧ y = ⊥ ∧ x = ⊤) ∧
  ∀ z, (∃ x, i x = z) ∨ (∃ y, j y = z)

def sumSpace (k : Bool) (X Y : Type) [CompleteLattice X] [CompleteLattice Y] :=
  {z : X × Bool × Y | (z.2.1 = false ∧ z.2.2 = ⊥) ∨ (z.1 = ⊤ ∧ z.2.1 = k)}

def inL (k : Bool) (x : X) : ↥(sumSpace k X Y) := ⟨(x,false,⊥),Or.inl ⟨rfl,rfl⟩⟩
def inR (k : Bool) (y : Y) : ↥(sumSpace k X Y) := ⟨(⊤,k,y),Or.inr ⟨rfl,rfl⟩⟩

theorem sum_model (k : Bool) (X Y : Type) [CompleteLattice X] [CompleteLattice Y] :
    sumModel k (inL (Y:=Y) k) (inR (X:=X) k) := by
  refine ⟨fun x y => ⟨fun e => e.1,fun e => ⟨e,le_rfl,le_rfl⟩⟩,
    fun x y => ⟨fun e => e.2.2,fun e => ⟨le_rfl,le_rfl,e⟩⟩,?_,?_,?_⟩
  · exact fun x y => ⟨le_top,bot_le,bot_le⟩
  · intro y x
    refine ⟨fun h => ⟨bot_unique h.2.1,bot_unique h.2.2,top_unique h.1⟩,?_⟩
    rintro ⟨rfl,rfl,rfl⟩
    exact le_rfl
  · rintro ⟨⟨x,a,y⟩,p⟩
    change a = false ∧ y = ⊥ ∨ x = ⊤ ∧ a = k at p
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨y,rfl⟩

def completeOrder (Z : Type) [PartialOrder Z] :=
  ∀ S : Set Z, (∃ a, IsLUB S a) ∧ (∃ a, IsGLB S a)

theorem sum_complete {k : Bool} {i : X → Z} {j : Y → Z} (h : sumModel k i j) :
    completeOrder Z := by
  obtain ⟨a,b',c,_,d⟩ := h
  have sup (S : Set Z) : ∃ z, IsLUB S z := by
    by_cases e : ∃ y, j y ∈ S
    · obtain ⟨y,hy⟩ := e
      refine ⟨j (sSup (j ⁻¹' S)),?_,?_⟩
      · intro z hz
        rcases d z with ⟨x,rfl⟩|⟨u,rfl⟩
        · exact c _ _
        · exact (b' _ _).mpr (le_sSup hz)
      · intro z hz
        obtain ⟨v,rfl⟩ : ∃ v, j v = z := by
          rcases d z with ⟨x,rfl⟩|e'
          · exact ⟨_,le_antisymm (hz hy) (c x y)⟩
          · exact e'
        exact (b' _ _).mpr (sSup_le fun w hw => (b' _ _).mp (hz hw))
    · refine ⟨i (sSup (i ⁻¹' S)),?_,?_⟩
      · intro z hz
        rcases d z with ⟨x,rfl⟩|⟨u,rfl⟩
        · exact (a _ _).mpr (le_sSup hz)
        · exact False.elim (e ⟨u,hz⟩)
      · intro z hz
        rcases d z with ⟨x,rfl⟩|⟨u,rfl⟩
        · exact (a _ _).mpr (sSup_le fun w hw => (a _ _).mp (hz hw))
        · exact c _ _
  intro S
  obtain ⟨l,hl⟩ := sup (lowerBounds S)
  exact ⟨sup S,l,fun z hz => hl.2 (fun _ hw => hw hz),hl.1⟩

def claim_10 : Prop :=
  ∀ (X Y : Type) [CompleteLattice X] [CompleteLattice Y] (k : Bool),
    sumModel k (inL (Y:=Y) k) (inR (X:=X) k) ∧
    ∀ (Z : Type) [PartialOrder Z] (i : X → Z) (j : Y → Z), sumModel k i j → completeOrder Z

theorem prove_claim_10 : claim_10 :=
  fun X Y _ _ k => ⟨sum_model k X Y, fun _ _ _ _ => sum_complete⟩

theorem sum_no_swap {k : Bool} (i : Bool → Z) (j : (Bool × Bool) → Z)
    (p : (Bool × Bool) → Z) (q : Bool → Z) (h : sumModel k i j) (g : sumModel k p q) :
    False := by
  obtain ⟨a,_,c,_,d⟩ := h
  obtain ⟨u,_,v,_,w⟩ := g
  have least (z : Z) : i false ≤ z := by
    rcases d z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (a _ _).mpr bot_le
    · exact c _ _
  have lp (z : Z) : p (false,false) ≤ z := by
    rcases w z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (u _ _).mpr bot_le
    · exact v _ _
  have nextB (z : Z) : z ≤ i false ∨ i true ≤ z := by
    rcases d z with ⟨x,rfl⟩|⟨y,rfl⟩
    · cases x
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
    · exact Or.inr (c _ _)
  have h₁ := (nextB (p (true,false))).resolve_left (fun e =>
    Bool.false_lt_true.not_ge ((u _ _).mp (e.trans (least (p (false,false))))).1)
  have h₂ := (nextB (p (false,true))).resolve_left (fun e =>
    Bool.false_lt_true.not_ge ((u _ _).mp (e.trans (least (p (false,false))))).2)
  have bad : i true ≤ p (false,false) := by
    rcases w (i true) with ⟨x,hx⟩|⟨y,hy⟩
    · rw [← hx] at h₁ h₂ ⊢
      exact (u _ _).mpr ⟨((u _ _).mp h₂).1,((u _ _).mp h₁).2⟩
    · rw [← hy] at h₁
      exact False.elim (Bool.false_lt_true.not_ge
        ((u _ _).mp ((v (true,true) y).trans h₁)).2)
  exact Bool.false_lt_true.not_ge ((a _ _).mp (bad.trans (lp _)))

def claim_11 : Prop :=
  ∃ (X Y : Type) (_ : CompleteLattice X) (_ : CompleteLattice Y)
    (_ : Nontrivial X) (_ : Nontrivial Y), ∀ k : Bool,
    ¬ Nonempty (↥(sumSpace k X Y) ≃o ↥(sumSpace k Y X))

theorem prove_claim_11 : claim_11 := by
  refine ⟨Bool,Bool × Bool,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  rintro k ⟨e⟩
  apply sum_no_swap (inL k) (inR k) (e.symm ∘ inL k) (e.symm ∘ inR k)
    (sum_model k Bool (Bool × Bool))
  obtain ⟨a,b',c,d,w⟩ := sum_model k (Bool × Bool) Bool
  refine ⟨fun x y => e.symm.le_iff_le.trans (a _ _),fun x y => e.symm.le_iff_le.trans (b' _ _),
    fun x y => e.symm.monotone (c _ _),fun x y => e.symm.le_iff_le.trans (d _ _),?_⟩
  intro z
  rcases w (e z) with ⟨x,hx⟩|⟨y,hy⟩
  · exact Or.inl ⟨x,by simp [hx]⟩
  · exact Or.inr ⟨y,by simp [hy]⟩

variable {W : Type} [CompleteLattice W]

theorem model_parts {k : Bool} {i : X → W} {j : Y → W} (h : sumModel k i j) :
    seam (j ⊥) ∧ Nonempty (Y ≃o Ici (j ⊥)) ∧
    (k = true → ordinalCut (j ⊥)) ∧ (k = false → Nonempty (X ≃o Iic (j ⊥))) := by
  obtain ⟨a,c,d,r,g⟩ := h
  have t : seam (j ⊥) := by
    intro z
    rcases g z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl (d _ _)
    · exact Or.inr ((c _ _).mpr bot_le)
  refine ⟨t,?_,?_,?_⟩
  · let f : Y → Ici (j ⊥) := fun y => ⟨j y,(c _ _).mpr bot_le⟩
    refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f c) ?_⟩
    rintro ⟨z,hz⟩
    rcases g z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨⊥,Subtype.ext (le_antisymm hz (d _ _))⟩
    · exact ⟨y,rfl⟩
  · rintro rfl
    refine ⟨t,i ⊤,lt_of_le_not_ge (d _ _) (fun e => (by decide : true ≠ false) ((r _ _).mp e).1),?_⟩
    intro z l
    rcases g z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (a _ _).mpr le_top
    · exact False.elim (l.not_ge ((c _ _).mpr bot_le))
  · rintro rfl
    let f : X → Iic (j ⊥) := fun x => ⟨i x,d _ _⟩
    refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f a) ?_⟩
    rintro ⟨z,hz⟩
    rcases g z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨x,rfl⟩
    · exact ⟨⊤,Subtype.ext (le_antisymm (d _ _) (le_trans hz ((r _ _).mpr ⟨rfl,rfl,rfl⟩)))⟩

theorem isoSup (e : X ≃o Y) (S : Set X) : e (sSup S) = sSup (e '' S) := by
  refine IsLUB.sSup_eq ?_ |>.symm
  rw [e.isLUB_image,e.symm_apply_apply]
  exact isLUB_sSup S

theorem hasLC.iso (e : X ≃o Y) (h : hasLC X) : hasLC Y := by
  obtain ⟨T,t,l⟩ := h
  let V : Bin Y := fun x y => e (T (e.symm x) (e.symm y))
  have hom (x y : X) : e (T x y) = V (e x) (e y) := by simp [V]
  refine ⟨V,⟨?_,?_,?_,?_⟩,quotientLC e.surjective (isoSup e) hom l⟩
  · simp [V,t.1]
  · intro x y z hy
    exact e.monotone (t.2.1 _ (e.symm.monotone hy))
  · intro x y
    exact congrArg e (t.2.2.1 _ _)
  · simp [V,t.2.2.2]

def claim_6 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W]
    (i : X → W) (j : Y → W), sumModel false i j → hasLC X → hasLC Y → hasLC W

def claim_9 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W]
    (i : X → W) (j : Y → W), sumModel true i j → (hasLC W ↔ hasLC Y)

def claim_12 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (b : X), ordinalCut b →
    ∀ T : Bin X, tnorm T → leftC T → tnorm (cutT b T) ∧ leftC (cutT b T) ∧
      ∀ x y : Ici b, (T x.val y.val < b → cutT b T x y = ⊥) ∧
        (b ≤ T x.val y.val → (cutT b T x y).val = T x.val y.val)

theorem prove_claim_6 : claim_6 := by
  intro X Y W _ _ _ i j h d u
  obtain ⟨s,⟨e⟩,_,t⟩ := model_parts h
  obtain ⟨p⟩ := t rfl
  exact internalGlued _ _ s (d.iso p) (u.iso e)

theorem prove_claim_9 : claim_9 := by
  intro X Y W _ _ _ i j h
  obtain ⟨_,⟨e⟩,t,_⟩ := model_parts h
  exact (internalOrdinal _ _ (t rfl)).trans ⟨hasLC.iso e.symm,hasLC.iso e⟩

theorem prove_claim_12 : claim_12 := by
  intro X _ b h T t c
  exact ⟨cut_t h.1 t,quotientLC (fun x => ⟨_,up_val x⟩) (up_sup b) (cut_hom h.1 t) c,
    fun _ _ => ⟨fun l => up_lo l.le,fun l => up_at l⟩⟩

def oneDist (L : Type) [Lattice L] [OrderTop L] :=
  ∀ a b : L, a ⊔ b = ⊤ → ∀ c : L, c = (c ⊓ a) ⊔ (c ⊓ b)
def distributive (L : Type) [Lattice L] :=
  ∀ x a b : L, x ⊓ (a ⊔ b) = (x ⊓ a) ⊔ (x ⊓ b)
def boolean (L : Type) [Lattice L] [BoundedOrder L] :=
  distributive L ∧ ∀ x : L, ∃ y : L, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤

def claim_13 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L], (distributive L ∨ J (⊤ : L)) → oneDist L

theorem prove_claim_13 : claim_13 := by
  intro L _ _ h a b e c
  rcases h with d|j
  · rw [← d,e,inf_top_eq]
  rcases j _ _ e with rfl|rfl <;> simp

def claim_14 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L], hasJoinP L → oneDist L

theorem prove_claim_14 : claim_14 := by
  rintro L _ _ ⟨T,t,j⟩ a b e c
  apply le_antisymm _ (sup_le inf_le_left inf_le_left)
  have l := sup_le_sup (t.infBound c a) (t.infBound c b)
  rw [← j,e,t.2.2.2,t.1] at l
  exact l

def claim_15 : Prop := ∀ (X : Type) [CompleteLattice X], hasP X ∨ hasLC X → oneDist X

theorem prove_claim_15 : claim_15 := by
  intro X _ h
  apply prove_claim_14
  rcases h with ⟨T,t,l⟩|⟨T,t,l⟩
  · exact ⟨_,t,l.joins⟩
  · exact ⟨_,toPseudo t,l.joins⟩

theorem distSeam (h : seam b) (hb : b ≠ ⊤) : oneDist X ↔ oneDist (Ici b) := by
  constructor
  · intro g x y e z
    exact Subtype.ext (g _ _ (congrArg Subtype.val e) z.val)
  · intro g x y e z
    have low (x y : X) (l : x ≤ b) (p : x ⊔ y = ⊤) : y = ⊤ := by
      rcases h y with u|u
      · exact False.elim (hb (top_unique (p ▸ sup_le l u : ⊤ ≤ b)))
      rw [sup_eq_right.mpr (l.trans u)] at p
      exact p
    rcases h x with xl|xh
    · rw [low x y xl e];simp
    rcases h y with yl|yh
    · rw [low y x yl ((sup_comm _ _).trans e)];simp
    rcases h z with zl|zh
    · rw [inf_eq_left.mpr (zl.trans xh),inf_eq_left.mpr (zl.trans yh),sup_idem]
    exact congrArg Subtype.val (g ⟨x,xh⟩ ⟨y,yh⟩ (Subtype.ext e) ⟨z,zh⟩)

theorem oneDist.iso (e : X ≃o Y) (h : oneDist X) : oneDist Y := by
  intro a b hab z
  apply e.symm.injective
  simp only [map_sup,map_inf]
  exact h _ _ (by rw [← map_sup,hab,e.symm.map_top]) _

def claim_16 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W]
    [Nontrivial X] [Nontrivial Y] (i : X → W) (j : Y → W),
    sumModel false i j → (oneDist W ↔ oneDist Y)

def claim_17 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W]
    [Nontrivial X] [Nontrivial Y] (i : X → W) (j : Y → W),
    sumModel true i j → (oneDist W ↔ oneDist Y)

theorem model_one [Nontrivial Y] {k : Bool} {i : X → W} {j : Y → W} (h : sumModel k i j) :
    oneDist W ↔ oneDist Y := by
  obtain ⟨s,⟨e⟩,_⟩ := model_parts h
  have ne : j ⊥ ≠ ⊤ := by
    intro v
    exact (bot_lt_top (α:=Y)).not_ge ((h.2.1 ⊤ ⊥).mp (by rw [v];exact le_top))
  exact (distSeam s ne).trans ⟨oneDist.iso e.symm,oneDist.iso e⟩

theorem prove_claim_16 : claim_16 := fun _ _ _ _ _ _ _ _ _ _ => model_one
theorem prove_claim_17 : claim_17 := fun _ _ _ _ _ _ _ _ _ _ => model_one

def closedN (s : Set ℕ) := (s.Finite ∨ s = univ) ∧ (s.Subsingleton ∨ 2 ∈ s)
def ClosedN := {s : Set ℕ // closedN s}

instance closedOrder : PartialOrder ClosedN := inferInstanceAs (PartialOrder {s : Set ℕ // closedN s})

theorem closed_iInf (S : Set ClosedN) :
    closedN {n : ℕ | ∀ s ∈ S, n ∈ s.val} := by
  constructor
  · by_cases h : ∃ s ∈ S, s.val.Finite
    · obtain ⟨s,hs,f⟩ := h
      exact Or.inl (f.subset (fun _ p => p s hs))
    · right
      apply eq_univ_of_forall
      intro n s hs
      rw [s.property.1.resolve_left (fun e => h ⟨s,hs,e⟩)]
      exact mem_univ _
  · by_cases h : ∀ s ∈ S, 2 ∈ s.val
    · exact Or.inr h
    · push Not at h
      obtain ⟨s,hs,n⟩ := h
      exact Or.inl (fun _ e _ p => (s.property.2.resolve_right n) (e s hs) (p s hs))

noncomputable instance closedInf : InfSet ClosedN where
  sInf S := ⟨_,closed_iInf S⟩

noncomputable instance closedLattice : CompleteLattice ClosedN :=
  completeLatticeOfInf ClosedN (fun _ => ⟨fun s hs _ p => p s hs,fun _ p _ e _ hs => p hs e⟩)

def pointN (n : ℕ) : ClosedN :=
  ⟨{n},Or.inl (finite_singleton _),Or.inl subsingleton_singleton⟩

theorem empty_bot : (⊥ : ClosedN).val = ∅ := by
  let t : ClosedN := ⟨∅,Or.inl finite_empty,by simp⟩
  exact Set.eq_empty_of_subset_empty (show (⊥ : ClosedN) ≤ t from bot_le)

theorem univ_top : (⊤ : ClosedN).val = univ := by
  let t : ClosedN := ⟨univ,Or.inr rfl,by simp⟩
  exact Set.eq_univ_of_univ_subset (show t ≤ (⊤ : ClosedN) from le_top)

theorem pt_le (n : ℕ) (x : ClosedN) : pointN n ≤ x ↔ n ∈ x.val := singleton_subset_iff

theorem point_atom (n : ℕ) : IsAtom (pointN n) := by
  constructor
  · intro e
    have h := (pt_le n ⊥).mp e.le
    rw [empty_bot] at h
    exact h
  intro x l
  apply le_bot_iff.mp
  intro k hk
  have e : k = n := l.le hk
  subst k
  exact False.elim (l.not_ge ((pt_le n x).mpr hk))

instance closedAtoms : IsAtomistic ClosedN where
  isLUB_atoms x := by
    refine ⟨pointN '' x.val,⟨?_,?_⟩,?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact (pt_le _ _).mpr hi
    · intro y h i hi
      exact (pt_le _ _).mp (h (mem_image_of_mem _ hi))
    · rintro _ ⟨i,_,rfl⟩
      exact point_atom i

instance closedMany : Nontrivial ClosedN := ⟨_,_,(point_atom 0).1⟩

theorem closedJ : J (⊤ : ClosedN) := by
  intro x y e
  by_contra! v
  have finite' (z : ClosedN) (h : z ≠ ⊤) : z.val.Finite :=
    z.property.1.resolve_right fun hu => h (Subtype.ext (hu.trans univ_top.symm))
  let w : ClosedN := ⟨insert 2 (x.val ∪ y.val),
    Or.inl (((finite' x v.1).union (finite' y v.2)).insert _),Or.inr (mem_insert _ _)⟩
  have l : x ⊔ y ≤ w :=
    sup_le (fun _ hx => mem_insert_of_mem _ (Or.inl hx)) (fun _ hy => mem_insert_of_mem _ (Or.inr hy))
  have g : w = ⊤ := top_unique (e ▸ l : ⊤ ≤ w)
  have wf : w.val.Finite := ((finite' x v.1).union (finite' y v.2)).insert _
  rw [g,univ_top] at wf
  exact infinite_univ wf

theorem point_sep (i j : ℕ) (n : i ≠ j) : pointN i ⊓ pointN j = ⊥ := by
  apply le_bot_iff.mp
  intro k hk
  have f : k = i := (show pointN i ⊓ pointN j ≤ pointN i from inf_le_left) hk
  have g : k = j := (show pointN i ⊓ pointN j ≤ pointN j from inf_le_right) hk
  exact False.elim (n (f.symm.trans g))

theorem closedNonDist : ¬ distributive ClosedN := by
  intro d
  have g : pointN 2 ≤ pointN 0 ⊔ pointN 1 :=
    (pt_le _ _).mpr ((pointN 0 ⊔ pointN 1).property.2.resolve_left
      (fun h => Nat.zero_ne_one (h ((pt_le _ _).mp le_sup_left) ((pt_le _ _).mp le_sup_right))))
  have t := d (pointN 2) (pointN 0) (pointN 1)
  rw [inf_eq_left.mpr g,point_sep _ _ (by decide),point_sep _ _ (by decide),sup_idem] at t
  exact (point_atom 2).1 t

def powersOfAtoms (X : Type) [CompleteLattice X] :=
  Nonempty (X ≃o Set {a : X // IsAtom a})

theorem powerDist {A : Type} (e : X ≃o Set A) : distributive X := by
  intro x a b
  apply e.injective
  simp only [map_inf,map_sup]
  exact inter_union_distrib_left _ _ _

theorem notPower : ¬ powersOfAtoms ClosedN := fun ⟨e⟩ => closedNonDist (powerDist e)

def claim_18 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X] [IsAtomistic X], oneDist X ↔ boolean X

theorem refute_claim_18 : ¬ claim_18 :=
  fun h => closedNonDist (((h ClosedN).mp (prove_claim_13 _ (Or.inr closedJ))).1)

def claim_19 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X] [IsAtomistic X], oneDist X → distributive X

theorem refute_claim_19 : ¬ claim_19 :=
  fun h => closedNonDist (h ClosedN (prove_claim_13 _ (Or.inr closedJ)))

def claim_20 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X] [IsAtomistic X],
    (oneDist X ↔ powersOfAtoms X) ∧ (powersOfAtoms X ↔ hasCont X) ∧
    (hasCont X ↔ hasLC X) ∧ (hasLC X ↔ hasP X)

theorem refute_claim_20 : ¬ claim_20 :=
  fun h => notPower ((h ClosedN).1.mp (prove_claim_13 _ (Or.inr closedJ)))

def four : ClosedN := ⟨{0,1,2,3},Or.inl (by simp),Or.inr (by simp)⟩
abbrev Twelve := Iic four

instance twelveFinite : Finite Twelve := by
  let V := {s : Set ℕ | s ⊆ four.val}
  let f : Twelve → V := fun x => ⟨x.val.val,x.property⟩
  have hv : Finite V := finite_coe_iff.mpr (Set.Finite.finite_subsets
    (show four.val.Finite by change ({0,1,2,3} : Set ℕ).Finite;simp))
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun u : V => u.val) e)))

theorem atoms_under [IsAtomistic X] (b : X) : IsAtomistic (Iic b) := by
  constructor
  intro x
  obtain ⟨S,l,a⟩ := isLUB_atoms x.val
  refine ⟨{t | t.val ∈ S},⟨fun z hz => l.1 hz,?_⟩,?_⟩
  · intro y hy
    apply l.2
    intro z hz
    exact hy (show (⟨z,(l.1 hz).trans x.property⟩ : Iic b) ∈ _ from hz)
  · intro z hz
    refine ⟨fun e => (a _ hz).1 (congrArg Subtype.val e),?_⟩
    intro w hw
    exact Subtype.ext ((a _ hz).2 w.val hw)

instance twelveAtomic : IsAtomistic Twelve := atoms_under four

def p0 : Twelve := ⟨pointN 0,(pt_le _ _).mpr (show 0 ∈ ({0,1,2,3} : Set ℕ) by simp)⟩
def p1 : Twelve := ⟨pointN 1,(pt_le _ _).mpr (show 1 ∈ ({0,1,2,3} : Set ℕ) by simp)⟩
def p2 : Twelve := ⟨pointN 2,(pt_le _ _).mpr (show 2 ∈ ({0,1,2,3} : Set ℕ) by simp)⟩

instance twelveMany : Nontrivial Twelve :=
  ⟨p0,⊥,fun e => (point_atom 0).1 (congrArg Subtype.val e)⟩

theorem twelveNonDist : ¬ distributive Twelve := by
  intro d
  have g : pointN 2 ≤ pointN 0 ⊔ pointN 1 :=
    (pt_le _ _).mpr ((pointN 0 ⊔ pointN 1).property.2.resolve_left
      (fun h => Nat.zero_ne_one (h ((pt_le _ _).mp le_sup_left) ((pt_le _ _).mp le_sup_right))))
  have e := congrArg Subtype.val (d p2 p0 p1)
  change pointN 2 ⊓ (pointN 0 ⊔ pointN 1) = pointN 2 ⊓ pointN 0 ⊔ pointN 2 ⊓ pointN 1 at e
  rw [inf_eq_left.mpr g,point_sep _ _ (by decide),point_sep _ _ (by decide),sup_idem] at e
  exact (point_atom 2).1 e

theorem twelveCover (a b : Twelve) (h : a ⊔ b = ⊤) : four.val ⊆ a.val.val ∪ b.val.val := by
  have fin : four.val.Finite := by change ({0,1,2,3} : Set ℕ).Finite;simp
  let m : ClosedN := ⟨insert 2 (a.val.val ∪ b.val.val),
    Or.inl (((fin.subset a.property).union (fin.subset b.property)).insert _),Or.inr (mem_insert _ _)⟩
  have l : a.val ⊔ b.val ≤ m :=
    sup_le (fun _ e => mem_insert_of_mem _ (Or.inl e)) (fun _ e => mem_insert_of_mem _ (Or.inr e))
  have sub : four ≤ m := (show a.val ⊔ b.val = four from congrArg Subtype.val h) ▸ l
  have away (n : ℕ) (p : n ∈ four.val) (ne : n ≠ 2) : n ∈ a.val.val ∪ b.val.val :=
    (show n = 2 ∨ n ∈ a.val.val ∪ b.val.val from sub p).resolve_left ne
  intro i hi
  by_cases e : i = 2
  · subst i
    by_contra n
    have al := a.val.property.2.resolve_right (fun p => n (Or.inl p))
    have bl := b.val.property.2.resolve_right (fun p => n (Or.inr p))
    have h0 := away 0 (by simp [four]) (by decide)
    have h1 := away 1 (by simp [four]) (by decide)
    have h3 := away 3 (by simp [four]) (by decide)
    rcases h0 with u|u <;> rcases h1 with v|v <;> rcases h3 with w|w
    all_goals first
      | exact Nat.zero_ne_one (al u v)
      | exact Nat.zero_ne_one (bl u v)
      | exact (by decide : 0 ≠ (3:ℕ)) (al u w)
      | exact (by decide : 0 ≠ (3:ℕ)) (bl u w)
      | exact (by decide : 1 ≠ (3:ℕ)) (al v w)
      | exact (by decide : 1 ≠ (3:ℕ)) (bl v w)
  exact away i hi e

theorem twelveOne : oneDist Twelve := by
  intro a b e c
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro i hi
  have u : pointN i ≤ c.val := (pt_le _ _).mpr hi
  apply (pt_le i _).mp
  rcases twelveCover a b e (c.property hi) with l|l
  · exact le_sup_of_le_left (le_inf u ((pt_le _ _).mpr l))
  · exact le_sup_of_le_right (le_inf u ((pt_le _ _).mpr l))

theorem twelve_breaks : ¬ powersOfAtoms Twelve ∧ oneDist Twelve ∧ ¬ boolean Twelve :=
  ⟨fun ⟨e⟩ => twelveNonDist (powerDist e),twelveOne,fun v => twelveNonDist v.1⟩

theorem meetTN (L : Type) [Lattice L] [BoundedOrder L] :
    tnorm (fun a b : L => a ⊓ b) :=
  ⟨top_inf_eq,fun x _ _ e => inf_le_inf_left x e,inf_comm,inf_assoc⟩

theorem meetRight (X : Type) [CompleteLattice X] : rightC (fun a b : X => a ⊓ b) := by
  intro a S n
  obtain ⟨x,hx⟩ := n
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨y,hy,rfl⟩
    exact inf_le_inf_left _ (sInf_le hy)
  · refine le_inf ((sInf_le (mem_image_of_mem _ hx)).trans inf_le_left) (le_sInf ?_)
    intro y hy
    exact (sInf_le (mem_image_of_mem _ hy)).trans inf_le_right

theorem powerLeft {A : Type} (e : X ≃o Set A) : leftC (fun a b : X => a ⊓ b) := by
  intro x S _
  apply e.injective
  rw [map_inf,isoSup,isoSup,image_image]
  ext a
  simp only [sSup_eq_sUnion,mem_inter_iff,mem_sUnion,mem_image,map_inf]
  constructor
  · rintro ⟨ax,_,⟨y,hy,rfl⟩,ay⟩
    exact ⟨_,⟨y,hy,rfl⟩,ax,ay⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,ax,ay⟩
    exact ⟨ax,_,⟨y,hy,rfl⟩,ay⟩

theorem powerCont (h : powersOfAtoms X) : hasCont X := by
  obtain ⟨e⟩ := h
  exact ⟨_,meetTN X,powerLeft e,meetRight X⟩

theorem contLC (h : hasCont X) : hasLC X := by
  obtain ⟨T,t,l,_⟩ := h
  exact ⟨T,t,l⟩

theorem lcP (h : hasLC X) : hasP X := by
  obtain ⟨T,t,l⟩ := h
  exact ⟨T,toPseudo t,l⟩

theorem atomSquare [IsAtomistic X] {a : X} (ha : IsAtom a) (t : pseudo T) (l : leftC T) :
    T a a = a := by
  let S := {x : X | IsAtom x ∧ x ≤ ⊤}
  have n : S.Nonempty := ⟨a,ha,le_top⟩
  refine le_antisymm ((t.infBound a a).trans inf_le_left) ?_
  have w : sSup (T a '' S) = a := by
    rw [← l a S n,show sSup S = ⊤ from sSup_atoms_le_eq _,t.2.2.2,t.1]
  apply le_trans w.ge
  refine sSup_le ?_
  rintro _ ⟨x,hx,rfl⟩
  by_cases e : a = x
  · rw [e]
  · exact (t.infBound _ _).trans (le_trans (disjoint_iff_inf_le.mp (ha.disjoint_of_ne hx.1 e)) bot_le)

theorem atomJoin [IsAtomistic X] (p : hasP X) {a : X} (ha : IsAtom a) (S : Set X) :
    a ≤ sSup S ↔ ∃ x ∈ S, a ≤ x := by
  refine ⟨?_,by rintro ⟨x,hx,l⟩;exact l.trans (le_sSup hx)⟩
  intro le
  obtain ⟨T,t,l⟩ := p
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sSup_empty] at le
    exact False.elim (ha.1 (le_bot_iff.mp le))
  by_contra! n
  have v := t.2.2.1 a le
  rw [atomSquare ha t l,l _ _ h] at v
  apply ha.1
  refine le_bot_iff.mp (v.trans (sSup_le ?_))
  rintro _ ⟨x,hx,rfl⟩
  refine (ha.le_iff.mp ((t.infBound a x).trans inf_le_left)).resolve_right ?_ |>.le
  exact fun e => n x hx (e.ge.trans ((t.infBound a x).trans inf_le_right))

theorem pPower [IsAtomistic X] (p : hasP X) : powersOfAtoms X := by
  let f : X → Set {a : X // IsAtom a} := fun x => {a | a.val ≤ x}
  have ref (x y : X) : f x ≤ f y ↔ x ≤ y := by
    refine ⟨?_,fun l _ h => le_trans h l⟩
    intro h
    exact (sSup_atoms_le_eq x).ge.trans (sSup_le fun a ha => h (show (⟨a,ha.1⟩ : {a : X // IsAtom a}) ∈
      f x from ha.2))
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f ref) ?_⟩
  intro S
  refine ⟨sSup (Subtype.val '' S),Set.ext (fun a => ?_)⟩
  change a.val ≤ sSup (Subtype.val '' S) ↔ _
  rw [atomJoin p a.property]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,l⟩
    have e : a = u := Subtype.ext ((u.property.le_iff.mp l).resolve_left a.property.1)
    exact e ▸ hu
  · exact fun h => ⟨_,mem_image_of_mem _ h,le_rfl⟩

def claim_21 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X] [IsAtomistic X],
    (powersOfAtoms X ↔ hasCont X) ∧ (hasCont X ↔ hasLC X) ∧ (hasLC X ↔ hasP X) ∧
    (hasP X → oneDist X)

theorem prove_claim_21 : claim_21 :=
  fun _ _ _ _ =>
    ⟨⟨powerCont,pPower ∘ lcP ∘ contLC⟩,⟨contLC,powerCont ∘ pPower ∘ lcP⟩,
      ⟨lcP,contLC ∘ powerCont ∘ pPower⟩,fun p => prove_claim_15 _ (Or.inl p)⟩

theorem twelve_fails_even_left : ¬ hasP Twelve := fun h => twelve_breaks.1 (pPower h)

def claim_22 : Prop :=
  ¬∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L], oneDist L → hasJoinP L

theorem prove_claim_22 : claim_22 := by
  intro h
  obtain ⟨T,t,j⟩ := h Twelve twelveOne
  exact twelve_fails_even_left ⟨T,t,finiteLeft j⟩

def claim_23 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X], boolean X →
    oneDist X ∧ tnorm (fun x y : X => x ⊓ y) ∧
      leftC (fun x y : X => x ⊓ y) ∧ rightC (fun x y : X => x ⊓ y)

theorem prove_claim_23 : claim_23 := by
  rintro X _ _ ⟨d,c⟩
  refine ⟨prove_claim_13 _ (Or.inl d),meetTN _,?_,meetRight _⟩
  intro a S _
  obtain ⟨b,i,j⟩ := c a
  let u := sSup ((fun x => a ⊓ x) '' S)
  refine le_antisymm ?_ (sSup_le ?_)
  · have e : sSup S ≤ b ⊔ u := by
      refine sSup_le fun x hx => ?_
      have l : a ⊓ x ≤ u := le_sSup (mem_image_of_mem (fun x => a ⊓ x) hx)
      calc
        x = x ⊓ (a ⊔ b) := by rw [j,inf_top_eq]
        _ = (x ⊓ a) ⊔ (x ⊓ b) := d _ _ _
        _ ≤ b ⊔ u := sup_le ((inf_comm _ _).le.trans (l.trans le_sup_right)) (inf_le_right.trans le_sup_left)
    apply (inf_le_inf_left a e).trans
    rw [d,i,bot_sup_eq]
    exact inf_le_right
  · rintro _ ⟨x,hx,rfl⟩
    exact inf_le_inf_left _ (le_sSup hx)

structure Chart (n : ℕ) where
  base : Fin n
  peak : Fin n
  le : Fin n → Fin n → Bool
  j : Bin (Fin n)
  m : Bin (Fin n)
  single : ∀ x, le x x ∧ le base x ∧ le x peak
  pairs : ∀ x y, (le x y → le y x → x = y) ∧
    le x (j x y) ∧ le y (j x y) ∧ le (m x y) x ∧ le (m x y) y
  trans : ∀ x y z, le x y → le y z → le x z
  upper : ∀ x y z, le x z → le y z → le (j x y) z
  lower : ∀ x y z, le x y → le x z → le x (m y z)

variable {N : ℕ}

structure Dot (C : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {C : Chart N}

theorem dot_inj : Function.Injective (Dot.id (C:=C)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot C) where
  le x y := C.le x.id y.id
  le_refl x := (C.single _).1
  le_trans _ _ _ := C.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((C.pairs _ _).1 h g)
  sup x y := ⟨C.j x.id y.id⟩
  le_sup_left _ _ := (C.pairs _ _).2.1
  le_sup_right _ _ := (C.pairs _ _).2.2.1
  sup_le _ _ _ := C.upper _ _ _
  inf x y := ⟨C.m x.id y.id⟩
  inf_le_left _ _ := (C.pairs _ _).2.2.2.1
  inf_le_right _ _ := (C.pairs _ _).2.2.2.2
  le_inf _ _ _ := C.lower _ _ _

instance chartBounds : BoundedOrder (Dot C) where
  top := ⟨C.peak⟩
  bot := ⟨C.base⟩
  le_top _ := (C.single _).2.2
  bot_le _ := (C.single _).2.1

instance chartFinite : Finite (Dot C) := Finite.of_injective Dot.id dot_inj

theorem chart_1dist (C : Chart N)
    (h : ∀ a b c : Fin N, C.j a b = C.peak → c = C.j (C.m c a) (C.m c b)) :
    oneDist (Dot C) :=
  fun _ _ e _ => dot_inj (h _ _ _ (congrArg Dot.id e))

def fig1 : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,346,500,328,336,480,320,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,4,3,4,6,6,8,8],
    ![2,4,2,6,4,5,6,7,8],
    ![3,3,6,3,6,6,6,8,8],
    ![4,4,4,6,4,6,6,8,8],
    ![5,6,5,6,6,5,6,7,8],
    ![6,6,6,6,6,6,6,8,8],
    ![7,8,7,8,8,7,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,1,0,1,0,1],
    ![0,0,2,0,2,2,2,2,2],
    ![0,1,0,3,1,0,3,0,3],
    ![0,1,2,1,4,2,4,2,4],
    ![0,0,2,0,2,5,5,5,5],
    ![0,1,2,3,4,5,6,5,6],
    ![0,0,2,0,2,5,5,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig1star : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,330,484,328,504,480,320,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,6,3,3,6,6,8,8],
    ![2,6,2,6,5,5,6,7,8],
    ![3,3,6,3,3,6,6,8,8],
    ![4,3,5,3,4,5,6,7,8],
    ![5,6,5,6,5,5,6,7,8],
    ![6,6,6,6,6,6,6,8,8],
    ![7,8,7,8,7,7,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,0,0,1,0,1],
    ![0,0,2,0,0,2,2,2,2],
    ![0,1,0,3,4,4,3,4,3],
    ![0,0,0,4,4,4,4,4,4],
    ![0,0,2,4,4,5,5,5,5],
    ![0,1,2,3,4,5,6,5,6],
    ![0,0,2,4,4,5,5,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def claim_24 : Prop := oneDist (Dot fig1)
def claim_25 : Prop := oneDist (Dot fig1star)

theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  have e := h ⟨1⟩ ⟨7⟩ rfl ⟨3⟩
  exact (by decide : (3 : Fin 9) ≠ 1) (congrArg Dot.id e)

theorem prove_claim_25 : claim_25 := chart_1dist _ (by decide +kernel)

def claim_26 : Prop :=
  (¬distributive (Dot fig1) ∧ ¬J (⊤ : Dot fig1)) ∧
  (¬distributive (Dot fig1star) ∧ ¬J (⊤ : Dot fig1star))

theorem prove_claim_26 : claim_26 := by
  refine ⟨⟨fun d => refute_claim_24 (prove_claim_13 _ (Or.inl d)),
    fun j => refute_claim_24 (prove_claim_13 _ (Or.inr j))⟩,?_,?_⟩
  · intro d
    have e := d ⟨3⟩ ⟨1⟩ ⟨2⟩
    exact (by decide : (3 : Fin 9) ≠ 1) (congrArg Dot.id e)
  · intro j
    rcases j ⟨6⟩ ⟨7⟩ rfl with g|g
    · exact (by decide : (6 : Fin 9) ≠ 8) (congrArg Dot.id g)
    · exact (by decide : (7 : Fin 9) ≠ 8) (congrArg Dot.id g)

def claim_27 : Prop := ¬ hasJoinP (Dot fig1)

theorem prove_claim_27 : claim_27 := fun h => refute_claim_24 (prove_claim_14 _ h)

def diamond (m x y c t : L) :=
  m < x ∧ m < y ∧ m < c ∧ x < t ∧ y < t ∧ c < t ∧
    x ⊓ y = m ∧ x ⊓ c = m ∧ y ⊓ c = m ∧ x ⊔ y = t ∧ x ⊔ c = t ∧ y ⊔ c = t

def wing (x t a A : L) := x < a ∧ t < A ∧ a ⊓ t = x ∧ a ⊔ t = A

def hasM3 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c : L, diamond m x y c ⊤

def hasM32 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c t a : L, diamond m x y c t ∧ wing x t a ⊤

def hasM34 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c t a A b B : L, diamond m x y c t ∧ wing x t a A ∧ wing y t b B ∧
    A ⊓ B = t ∧ A ⊔ B = ⊤

def forbidden (L : Type) [Lattice L] [OrderTop L] := hasM3 L ∨ hasM32 L ∨ hasM34 L

theorem in_wing {x y t a A : L} (w : wing x t a A) (h : y ≤ t) :
    a ⊓ y = x ⊓ y ∧ a ⊔ (x ⊔ y) = a ⊔ y := by
  constructor
  · rw [← w.2.2.1,inf_assoc,inf_eq_right.mpr h]
  · rw [← sup_assoc,sup_eq_left.mpr w.1.le]

theorem one_excludes [OrderTop L] (h : oneDist L) (a b c m : L) (e : a ⊔ b = ⊤)
    (f : a ⊓ c = m) (g : b ⊓ c = m) (l : m < c) : False := by
  have r := h _ _ e c
  rw [inf_comm c,inf_comm c,f,g,sup_idem] at r
  exact l.ne r.symm

theorem no_patterns [OrderTop L] (h : oneDist L) : ¬ forbidden L := by
  rintro (⟨m,x,y,c,d⟩|⟨m,x,y,c,t,a,d,w⟩|⟨m,x,y,c,t,a,A,b,B,d,w,v,_,j⟩)
  · obtain ⟨_,_,l,_,_,_,_,i,k,e,_⟩ := d
    exact one_excludes h x y c m e i k l
  · obtain ⟨_,_,l,_,y',c',_,i,k,e,_⟩ := d
    have ay := (in_wing w y'.le).2.symm.trans ((congrArg (a ⊔ ·) e).trans w.2.2.2)
    exact one_excludes h a y c m ay ((in_wing w c'.le).1.trans i) k l
  · obtain ⟨_,_,l,_,_,c',_,i,k,e,_⟩ := d
    have tl : t ≤ a ⊔ b := e ▸ sup_le_sup w.1.le v.1.le
    have ab : a ⊔ b = ⊤ := by
      apply top_unique
      rw [← j,← w.2.2.2,← v.2.2.2]
      exact sup_le (sup_le le_sup_left tl) (sup_le le_sup_right tl)
    exact one_excludes h a b c m ab ((in_wing w c'.le).1.trans i) ((in_wing v c'.le).1.trans k) l

theorem equal_meets [OrderTop L] (md : modularLaw L) (nd : ¬oneDist L) :
    ∃ a b c m : L, a ⊔ b = ⊤ ∧ a ⊓ b = m ∧ a ⊓ c = m ∧ b ⊓ c = m ∧ m < c := by
  unfold oneDist at nd
  push Not at nd
  obtain ⟨x,y,j,z,n⟩ := nd
  let d := (z ⊓ x) ⊔ (z ⊓ y)
  let a := (z ⊓ y) ⊔ x
  let b := (z ⊓ x) ⊔ y
  let m := a ⊓ b
  have za : z ⊓ a = d := (md _ _ _ inf_le_left).trans (sup_comm _ _)
  have zb : z ⊓ b = d := md _ _ _ inf_le_left
  have dl : d ≤ m := le_inf (za.ge.trans inf_le_right) (zb.ge.trans inf_le_right)
  have bad : ¬ z ≤ m := fun p =>
    n ((inf_eq_left.mpr (p.trans inf_le_left)).symm.trans za)
  refine ⟨a,b,m ⊔ z,m,?_,rfl,?_,?_,lt_of_le_not_ge le_sup_left (fun l => bad (le_sup_right.trans l))⟩
  · exact top_unique (j ▸ (show x ⊔ y ≤ a ⊔ b from sup_le_sup le_sup_right le_sup_right))
  · rw [md a m z inf_le_left,inf_comm a,za,sup_eq_left.mpr dl]
  · rw [md b m z inf_le_right,inf_comm b,zb,sup_eq_left.mpr dl]

theorem make_diamond {m x y c t : L} (h : m < c)
    (xy : x ⊓ y = m) (xc : x ⊓ c = m) (yc : y ⊓ c = m)
    (s : x ⊔ y = t) (u : x ⊔ c = t) (v : y ⊔ c = t) : diamond m x y c t := by
  have mx : m ≤ x := xy.ge.trans inf_le_left
  have my : m ≤ y := xy.ge.trans inf_le_right
  have nx : ¬c ≤ x := fun e => h.not_ge ((inf_eq_right.mpr e).ge.trans xc.le)
  have ny : ¬c ≤ y := fun e => h.not_ge ((inf_eq_right.mpr e).ge.trans yc.le)
  have ct : c ≤ t := le_sup_right.trans u.le
  have xt : x ≤ t := le_sup_left.trans s.le
  have yt : y ≤ t := le_sup_right.trans s.le
  have lx : m < x := lt_of_le_not_ge mx (fun e => ny (ct.trans (s.ge.trans (sup_le (e.trans my) le_rfl))))
  refine ⟨lx,lt_of_le_not_ge my ?_,h,lt_of_le_not_ge xt (fun e => nx (ct.trans e)),
    lt_of_le_not_ge yt (fun e => ny (ct.trans e)),lt_of_le_not_ge ct ?_,xy,xc,yc,s,u,v⟩
  · intro e
    exact nx (ct.trans (s.ge.trans (sup_le le_rfl (e.trans mx))))
  · intro e
    exact lx.not_ge ((inf_eq_left.mpr (xt.trans e)).ge.trans xc.le)

theorem wing_or_eq {x t a A : L} (u : x ≤ t) (i : a ⊓ t = x) (j : a ⊔ t = A) :
    (x = a ∧ t = A) ∨ wing x t a A := by
  by_cases l : a ≤ t
  · exact Or.inl ⟨i.symm.trans (inf_eq_left.mpr l),(sup_eq_right.mpr l).symm.trans j⟩
  exact Or.inr ⟨lt_of_le_not_ge (i.ge.trans inf_le_left) (fun e => l (e.trans u)),
    lt_of_le_not_ge (le_sup_right.trans j.le) (fun e => l (le_sup_left.trans (j.le.trans e))),i,j⟩

theorem get_patterns [OrderTop L] (md : modularLaw L) (nd : ¬oneDist L) : forbidden L := by
  obtain ⟨a,b,c,m,j,ab,ac,bc,mc⟩ := equal_meets md nd
  let A := a ⊔ c
  let B := b ⊔ c
  let x := a ⊓ B
  let y := b ⊓ A
  let t := A ⊓ B
  have ca : c ≤ A := le_sup_right
  have cb : c ≤ B := le_sup_right
  have aa : a ≤ A := le_sup_left
  have bb : b ≤ B := le_sup_left
  have ct : c ≤ t := le_inf ca cb
  have jt : A ⊔ B = ⊤ := top_unique (j ▸ sup_le_sup aa bb)
  have xy : x ⊓ y = m := by
    rw [← ab]
    exact le_antisymm (inf_le_inf inf_le_left inf_le_left)
      (le_inf (le_inf inf_le_left (inf_le_right.trans bb))
        (le_inf inf_le_right (inf_le_left.trans aa)))
  have xc : x ⊓ c = m := by
    unfold x
    rw [inf_assoc,inf_eq_right.mpr cb,ac]
  have yc : y ⊓ c = m := by
    unfold y
    rw [inf_assoc,inf_eq_right.mpr ca,bc]
  have xc' : x ⊔ c = t := by
    unfold x t
    rw [inf_comm a,sup_comm _ c,← md _ c a cb,sup_comm c a,inf_comm B]
  have yc' : y ⊔ c = t := by
    unfold y t
    rw [inf_comm b,sup_comm _ c,← md _ c b ca,sup_comm c b]
  have ay : a ⊔ y = A := by
    unfold y
    rw [inf_comm b,← md _ a b aa,j,inf_top_eq]
  have yb : y ≤ B := inf_le_left.trans bb
  have xy' : x ⊔ y = t := by
    unfold x t
    rw [inf_comm a,sup_comm _ y,← md _ y a yb,sup_comm y a,ay,inf_comm B]
  have d := make_diamond mc xy xc yc xy' xc' yc'
  have i : a ⊓ t = x := by unfold t;rw [← inf_assoc,inf_eq_left.mpr aa]
  have k : b ⊓ t = y := by unfold t;rw [inf_comm A,← inf_assoc,inf_eq_left.mpr bb]
  have u : a ⊔ t = A :=
    le_antisymm (sup_le aa inf_le_left) (sup_le_sup le_rfl ct)
  have v : b ⊔ t = B :=
    le_antisymm (sup_le bb inf_le_right) (sup_le_sup le_rfl ct)
  rcases wing_or_eq (le_sup_left.trans xc'.le) i u with ⟨_,e⟩|wa <;>
    rcases wing_or_eq (le_sup_left.trans yc'.le) k v with ⟨_,f⟩|wb
  · have eq : t = ⊤ := (sup_idem (a:=t)).symm.trans ((congrArg₂ (· ⊔ ·) e f).trans jt)
    exact Or.inl ⟨m,x,y,c,eq ▸ d⟩
  · have eq : B = ⊤ := (sup_eq_right.mpr (e.ge.trans inf_le_right)).symm.trans jt
    have d' := make_diamond mc ((inf_comm _ _).trans xy) yc xc ((sup_comm _ _).trans xy') yc' xc'
    exact Or.inr (Or.inl ⟨m,y,x,c,t,b,d',eq ▸ wb⟩)
  · have eq : A = ⊤ := (sup_eq_left.mpr (f.ge.trans inf_le_left)).symm.trans jt
    exact Or.inr (Or.inl ⟨m,x,y,c,t,a,d,eq ▸ wa⟩)
  · exact Or.inr (Or.inr ⟨m,x,y,c,t,a,A,b,B,d,wa,wb,rfl,jt⟩)

def claim_28 : Prop :=
  ∀ (L : Type) [Lattice L] [OrderTop L] [Nontrivial L] [Finite L],
    modularLaw L → (oneDist L ↔ ¬forbidden L)

theorem prove_claim_28 : claim_28 :=
  fun _ _ _ _ _ md => ⟨no_patterns,fun h => by_contra fun n => h (get_patterns md n)⟩

def claim_29 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L],
    modularLaw L → (hasJoinP L ∨ ∃ T : Bin L, tnorm T ∧ joins T) → ¬forbidden L

theorem prove_claim_29 : claim_29 := by
  intro L _ _ _ _ md h
  apply (prove_claim_28 _ md).mp
  apply prove_claim_14
  rcases h with e|⟨T,t,j⟩
  · exact e
  · exact ⟨T,toPseudo t,j⟩

def fig2small : Chart 5 where
  base := 0
  peak := 4
  le x y := Nat.testBit (![31,18,20,24,16] x) y.val
  j := ![![0,1,2,3,4],
    ![1,1,4,4,4],
    ![2,4,2,4,4],
    ![3,4,4,3,4],
    ![4,4,4,4,4]]
  m := ![![0,0,0,0,0],
    ![0,1,0,0,1],
    ![0,0,2,0,2],
    ![0,0,0,3,3],
    ![0,1,2,3,4]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig2mid : Chart 7 where
  base := 0
  peak := 6
  le x y := Nat.testBit (![127,114,84,88,80,96,64] x) y.val
  j := ![![0,1,2,3,4,5,6],
    ![1,1,4,4,4,5,6],
    ![2,4,2,4,4,6,6],
    ![3,4,4,3,4,6,6],
    ![4,4,4,4,4,6,6],
    ![5,5,6,6,6,5,6],
    ![6,6,6,6,6,6,6]]
  m := ![![0,0,0,0,0,0,0],
    ![0,1,0,0,1,1,1],
    ![0,0,2,0,2,0,2],
    ![0,0,0,3,3,0,3],
    ![0,1,2,3,4,1,4],
    ![0,1,0,0,1,5,5],
    ![0,1,2,3,4,5,6]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig2large : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,882,980,856,848,608,576,896,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,4,4,4,5,6,8,8,9],
    ![2,4,2,4,4,6,6,7,8,9],
    ![3,4,4,3,4,6,6,8,8,9],
    ![4,4,4,4,4,6,6,8,8,9],
    ![5,5,6,6,6,5,6,9,9,9],
    ![6,6,6,6,6,6,6,9,9,9],
    ![7,8,7,8,8,9,9,7,8,9],
    ![8,8,8,8,8,9,9,8,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,0,1,1,1,0,1,1],
    ![0,0,2,0,2,0,2,2,2,2],
    ![0,0,0,3,3,0,3,0,3,3],
    ![0,1,2,3,4,1,4,2,4,4],
    ![0,1,0,0,1,5,5,0,1,5],
    ![0,1,2,3,4,5,6,2,4,6],
    ![0,0,2,0,2,0,2,7,7,7],
    ![0,1,2,3,4,1,4,7,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

theorem chartMod (C : Chart N)
    (h : ∀ a b c, C.le b a → C.m a (C.j b c) = C.j b (C.m a c)) :
    modularLaw (Dot C) := fun _ _ _ e => dot_inj (h _ _ _ e)

theorem chartLT (C : Chart N) (x y : Fin N) (e : C.le x y ∧ ¬C.le y x) :
    (⟨x⟩ : Dot C) < ⟨y⟩ := e

theorem small_pattern : hasM3 (Dot fig2small) := by
  exact ⟨⟨0⟩,⟨1⟩,⟨2⟩,⟨3⟩,make_diamond (chartLT _ 0 3 (by decide +kernel)) rfl rfl rfl rfl rfl rfl⟩

theorem mid_pattern : hasM32 (Dot fig2mid) := by
  exact ⟨⟨0⟩,⟨1⟩,⟨2⟩,⟨3⟩,⟨4⟩,⟨5⟩,
    make_diamond (chartLT _ 0 3 (by decide +kernel)) rfl rfl rfl rfl rfl rfl,
    chartLT _ 1 5 (by decide +kernel),chartLT _ 4 6 (by decide +kernel),rfl,rfl⟩

theorem large_pattern : hasM34 (Dot fig2large) := by
  exact ⟨⟨0⟩,⟨1⟩,⟨2⟩,⟨3⟩,⟨4⟩,⟨5⟩,⟨6⟩,⟨7⟩,⟨8⟩,
    make_diamond (chartLT _ 0 3 (by decide +kernel)) rfl rfl rfl rfl rfl rfl,
    ⟨chartLT _ 1 5 (by decide +kernel),chartLT _ 4 6 (by decide +kernel),rfl,rfl⟩,
    ⟨chartLT _ 2 7 (by decide +kernel),chartLT _ 4 8 (by decide +kernel),rfl,rfl⟩,rfl,rfl⟩

def claim_30 : Prop :=
  (modularLaw (Dot fig2small) ∧ ¬oneDist (Dot fig2small)) ∧
  (modularLaw (Dot fig2mid) ∧ ¬oneDist (Dot fig2mid)) ∧
  (modularLaw (Dot fig2large) ∧ ¬oneDist (Dot fig2large))

theorem prove_claim_30 : claim_30 :=
  ⟨⟨chartMod _ (by decide +kernel),fun h => no_patterns h (Or.inl small_pattern)⟩,
    ⟨chartMod _ (by decide +kernel),fun h => no_patterns h (Or.inr (Or.inl mid_pattern))⟩,
    ⟨chartMod _ (by decide +kernel),fun h => no_patterns h (Or.inr (Or.inr large_pattern))⟩⟩

structure Positions (L : Type) where
  hor : L → ℝ
  ht : L → ℝ

def segment (p : Positions L) (a b : L) (t u : ℝ) :=
  (a = b ∨ a ⋖ b) ∧ ∃ r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧
    t = p.ht a + r * (p.ht b - p.ht a) ∧ u = p.hor a + r * (p.hor b - p.hor a)

def straight (p : Positions L) :=
  StrictMono p.ht ∧ ∀ a b c d t u, segment p a b t u → segment p c d t u →
    a = c ∨ a = d ∨ b = c ∨ b = d

def planar (L : Type) [Lattice L] := ∃ p : Positions L, straight p

def traceBetween (p : Positions L) (a b : L) (f : ℝ → ℝ) :=
  Continuous f ∧ f (p.ht a) = p.hor a ∧ f (p.ht b) = p.hor b ∧
    ∀ t ∈ Icc (p.ht a) (p.ht b), ∃ x y, a ≤ x ∧ y ≤ b ∧ segment p x y t (f t)

noncomputable def splice (p : Positions L) (x : L) (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun t => if t ≤ p.ht x then f t else g t

variable {p : Positions L} {u v w : L} {f₁ f₂ : ℝ → ℝ}

theorem traceJoin (d : straight p) (l : u ≤ v) (r : v ≤ w)
    (f : traceBetween p u v f₁) (g : traceBetween p v w f₂) :
    traceBetween p u w (splice p v f₁ f₂) := by
  refine ⟨continuous_if_le continuous_id continuous_const f.1.continuousOn g.1.continuousOn
    (fun t e => ?_),?_,?_,?_⟩
  · change t = p.ht v at e
    rw [e,f.2.2.1,g.2.1]
  · simp [splice,d.1.monotone l,f.2.1]
  · unfold splice
    split
    · next h =>
      have e := le_antisymm h (d.1.monotone r)
      rw [e,f.2.2.1,← g.2.1,← e,g.2.2.1]
    · exact g.2.2.1
  · intro t ht
    unfold splice
    split
    · next h =>
      obtain ⟨x,y,a,b,c⟩ := f.2.2.2 t ⟨ht.1,h⟩
      exact ⟨x,y,a,b.trans r,c⟩
    · next h =>
      obtain ⟨x,y,a,b,c⟩ := g.2.2.2 t ⟨le_of_not_ge h,ht.2⟩
      exact ⟨x,y,l.trans a,b,c⟩

theorem traceEdge (d : straight p) (h : u ⋖ v) : ∃ f, traceBetween p u v f := by
  let s (t : ℝ) := (t - p.ht u) / (p.ht v - p.ht u)
  have pos := sub_pos.mpr (d.1 h.1)
  refine ⟨fun t => p.hor u + s t * (p.hor v - p.hor u),?_,?_,?_,?_⟩
  · unfold s
    fun_prop
  · simp [s]
  · simp [s,div_self pos.ne']
  · intro t h'
    refine ⟨u,v,le_rfl,le_rfl,Or.inr h,s t,⟨div_nonneg (sub_nonneg.mpr h'.1) pos.le,
      (div_le_one pos).mpr (sub_le_sub h'.2 le_rfl)⟩,?_,rfl⟩
    unfold s
    rw [div_mul_cancel₀ _ pos.ne']
    ring

theorem traceExist [Finite L] (d : straight p) (h : u ≤ v) : ∃ f, traceBetween p u v f := by
  induction u using WellFoundedGT.induction with
  | ind u ih =>
    rcases h.eq_or_lt with e|l
    · subst v
      refine ⟨fun _ => p.hor u,continuous_const,rfl,rfl,?_⟩
      intro t ht
      exact ⟨u,u,le_rfl,le_rfl,Or.inl rfl,0,by simp,by simpa using le_antisymm ht.2 ht.1,by simp⟩
    obtain ⟨z,hz,k⟩ := (Set.toFinite (Ioc u v)).exists_minimal ⟨v,l,le_rfl⟩
    have c : u ⋖ z := ⟨hz.1,fun x hx xz => xz.not_ge (k ⟨hx,xz.le.trans hz.2⟩ xz.le)⟩
    obtain ⟨f,hf⟩ := traceEdge d c
    obtain ⟨g,hg⟩ := ih z c.1 hz.2
    exact ⟨_,traceJoin d c.le hz.2 hf hg⟩

def endpointOutside (p : Positions L) (right : Bool) (x : L) :=
  ∀ a b h, segment p a b (p.ht x) h → if right then h ≤ p.hor x else p.hor x ≤ h

def satChain [BoundedOrder L] (S : Set L) :=
  ⊥ ∈ S ∧ ⊤ ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → ¬z < y) → x ⋖ y)

def boundary [BoundedOrder L] (p : Positions L) (right : Bool) (S : Set L) :=
  satChain S ∧ ∀ x ∈ S, endpointOutside p right x

def incmp (x y : L) := ¬x ≤ y ∧ ¬y ≤ x

theorem segment_le {t z : ℝ} (h : segment p u v t z) : u ≤ v :=
  h.1.elim Eq.le CovBy.le

theorem traceVia [Finite L] (d : straight p) (l : u ≤ v) (r : v ≤ w) :
    ∃ f, traceBetween p u w f ∧ ∀ t ∈ Icc (p.ht u) (p.ht w),
      ∃ a b, u ≤ a ∧ b ≤ w ∧ segment p a b t (f t) ∧ (b ≤ v ∨ v ≤ a) := by
  obtain ⟨f,h⟩ := traceExist d l
  obtain ⟨g,k⟩ := traceExist d r
  refine ⟨_,traceJoin d l r h k,?_⟩
  intro t ht
  unfold splice
  split
  · next e =>
      obtain ⟨a,b,x,y,z⟩ := h.2.2.2 t ⟨ht.1,e⟩
      exact ⟨a,b,x,y.trans r,z,Or.inl y⟩
  · next e =>
      obtain ⟨a,b,x,y,z⟩ := k.2.2.2 t ⟨le_of_not_ge e,ht.2⟩
      exact ⟨a,b,l.trans x,y,z,Or.inr x⟩

theorem crossAt {a b : ℝ} (ab : a ≤ b) (f : Continuous f₁) (g : Continuous f₂)
    (l : f₁ a ≤ f₂ a) (r : f₂ b ≤ f₁ b) :
    ∃ t ∈ Icc a b, f₁ t = f₂ t := by
  obtain ⟨t,h,e⟩ := intermediate_value_Icc ab (f.sub g).continuousOn
    (show (0 : ℝ) ∈ Icc ((f₁ - f₂) a) ((f₁ - f₂) b) from ⟨sub_nonpos.mpr l,sub_nonneg.mpr r⟩)
  exact ⟨t,h,sub_eq_zero.mp e⟩

theorem crossing [Finite L] [BoundedOrder L] (d : straight p) {side : Bool}
    (s : endpointOutside p side u) (k : endpointOutside p side v)
    (e : u ⋖ v) (a : L) (ua : u ≤ a) (av : incmp a v)
    (b : L) (bv : b ≤ v) (bu : incmp b u) : False := by
  obtain ⟨f,hf,mf⟩ := traceVia d ua le_top
  obtain ⟨g,hg,mg⟩ := traceVia d bot_le bv
  have upu := d.1.monotone e.le
  have ub := d.1.monotone (show (⊥:L) ≤ u from bot_le)
  have vt := d.1.monotone (show v ≤ (⊤:L) from le_top)
  have meet : ∃ t ∈ Icc (p.ht u) (p.ht v), f t = g t := by
    obtain ⟨x,y,_,_,h⟩ := hg.2.2.2 _ ⟨ub,upu⟩
    obtain ⟨x',y',_,_,h'⟩ := hf.2.2.2 _ ⟨upu,vt⟩
    have i := s _ _ _ h
    have j := k _ _ _ h'
    rw [← hf.2.1] at i
    rw [← hg.2.2.1] at j
    cases side
    · exact crossAt upu hf.1 hg.1 i j
    · obtain ⟨t,ht,r⟩ := crossAt upu hg.1 hf.1 i j
      exact ⟨t,ht,r.symm⟩
  obtain ⟨t,h,r⟩ := meet
  obtain ⟨x,y,ux,_,ef,q⟩ := mf t ⟨h.1,h.2.trans vt⟩
  obtain ⟨x',y',_,yv,eg,q'⟩ := mg t ⟨ub.trans h.1,h.2⟩
  rw [r] at ef
  have cut (z : L) (xz : x ≤ z) (zy : z ≤ y) (xz' : x' ≤ z) (zy' : z ≤ y') : False := by
    rcases e.eq_or_eq (ux.trans xz) (zy'.trans yv) with rfl|rfl
    · exact q'.elim (fun l => bu.2 (zy'.trans l)) (fun l => bu.1 (l.trans xz'))
    · exact q.elim (fun l => av.2 (zy.trans l)) (fun l => av.1 (l.trans xz))
  have xy := segment_le ef
  have xy' := segment_le eg
  rcases d.2 _ _ _ _ _ _ ef eg with rfl|rfl|rfl|rfl
  · exact cut _ le_rfl xy le_rfl xy'
  · exact cut _ le_rfl xy xy' le_rfl
  · exact cut _ xy le_rfl le_rfl xy'
  · exact cut _ xy le_rfl xy' le_rfl

def doubleIrr (a : L) := J a ∧ M a

theorem avoidTop (e : u ⋖ v) (n : ¬ M u) : ∃ a, u ≤ a ∧ incmp a v := by
  unfold M at n
  push Not at n
  obtain ⟨x,y,h,p',q⟩ := n
  have pick (a : L) (l : u ≤ a) (ne : a ≠ u) (r : ¬ v ≤ a) : ∃ a, u ≤ a ∧ incmp a v :=
    ⟨a,l,fun g => r (e.eq_or_eq l g |>.resolve_left ne).ge,r⟩
  by_cases k : v ≤ x
  · exact pick y (h.ge.trans inf_le_right) q (fun l => e.1.not_ge ((le_inf k l).trans h.le))
  · exact pick x (h.ge.trans inf_le_left) p' k

theorem edgeRule [Finite L] [BoundedOrder L] (d : straight p) {side : Bool}
    (s : endpointOutside p side u) (k : endpointOutside p side v)
    (e : u ⋖ v) : M u ∨ J v := by
  by_contra! n
  obtain ⟨a,h,ha⟩ := avoidTop e n.1
  obtain ⟨b,l,hb⟩ := avoidTop (L:=Lᵒᵈ) (u:=OrderDual.toDual v) (v:=OrderDual.toDual u) ⟨e.1,fun _ i j => e.2 j i⟩ n.2
  exact crossing d s k e a h ha b l ⟨hb.2,hb.1⟩

def singleCorner (S : Set L) (a : L) :=
  a ∈ S ∧ doubleIrr a ∧ ∀ x ∈ S, doubleIrr x → x = a

def narrow (a : L) :=
  (∀ x y, x ≤ a → y ≤ a → x ≤ y ∨ y ≤ x) ∧ (∀ x y, a ≤ x → a ≤ y → x ≤ y ∨ y ≤ x)

theorem stepDown [Finite L] [BoundedOrder L] {S : Set L} (h : satChain S) (hv : v ∈ S)
    (ne : v ≠ ⊥) : ∃ x ∈ S, x ⋖ v := by
  obtain ⟨x,hx,g⟩ := (toFinite (S ∩ Iio v)).exists_maximal ⟨⊥,h.1,bot_lt_iff_ne_bot.mpr ne⟩
  exact ⟨x,hx.1,h.2.2.2 _ hx.1 _ hv hx.2 (fun z hz e t => e.not_ge (g ⟨hz,t⟩ e.le))⟩

theorem stepUp [Finite L] [BoundedOrder L] {S : Set L} (h : satChain S) (hu : u ∈ S)
    (ne : u ≠ ⊤) : ∃ x ∈ S, u ⋖ x := by
  obtain ⟨x,hx,g⟩ := (toFinite (S ∩ Ioi u)).exists_minimal ⟨⊤,h.2.1,lt_top_iff_ne_top.mpr ne⟩
  exact ⟨x,hx.1,h.2.2.2 _ hu _ hx.1 hx.2 (fun z hz e t => t.not_ge (g ⟨hz,e⟩ t.le))⟩

theorem belowCover (e : u ⋖ v) (j : J v) (l : w < v) : w ≤ u := by
  rcases e.eq_or_eq (le_sup_left (b:=w)) (sup_le e.le l.le) with eq|eq
  · exact le_sup_right.trans eq.le
  · exact False.elim ((j u w eq).elim e.1.ne l.ne)

theorem aboveCover (e : u ⋖ v) (j : M u) (l : u < w) : v ≤ w :=
  belowCover (L:=Lᵒᵈ) (v:=OrderDual.toDual u) (u:=OrderDual.toDual v)
    (w:=OrderDual.toDual w) ⟨e.1,fun _ i k => e.2 k i⟩ j l

theorem narrowAt [Finite L] [BoundedOrder L] (d : straight p) {side : Bool} {S : Set L}
    (s : boundary p side S) (a : L) (c : singleCorner S a) : narrow a := by
  have jl (x : L) (hx : x ∈ S) (l : x ≤ a) : J x := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases b : x = ⊥
      · subst x
        exact fun y _ h => Or.inl (le_bot_iff.mp (le_sup_left.trans h.le))
      obtain ⟨z,hz,g⟩ := stepDown s.1 hx b
      have lt := g.1.trans_le l
      exact (edgeRule d (s.2 z hz) (s.2 x hx) g).resolve_left
        (fun m => lt.ne (c.2.2 z hz ⟨ih z g.1 hz lt.le,m⟩))
  have mr (x : L) (hx : x ∈ S) (l : a ≤ x) : M x := by
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      by_cases b : x = ⊤
      · subst x
        exact fun y _ h => Or.inl (top_unique (h.ge.trans inf_le_left))
      obtain ⟨z,hz,g⟩ := stepUp s.1 hx b
      have lt := l.trans_lt g.1
      exact (edgeRule d (s.2 x hx) (s.2 z hz) g).resolve_right
        (fun j => lt.ne' (c.2.2 z hz ⟨j,ih z g.1 hz lt.le⟩))
  have lower (x : L) (hx : x ∈ S) (l : x ≤ a) : ∀ y ≤ x, y ∈ S := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro y e
      rcases e.eq_or_lt with rfl|g
      · exact hx
      obtain ⟨z,hz,k⟩ := stepDown s.1 hx (bot_lt_iff_ne_bot.mp (bot_le.trans_lt g))
      exact ih z k.1 hz (k.le.trans l) y (belowCover k (jl _ hx l) g)
  have upper (x : L) (hx : x ∈ S) (l : a ≤ x) : ∀ y ≥ x, y ∈ S := by
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      intro y e
      rcases e.eq_or_lt with rfl|g
      · exact hx
      obtain ⟨z,hz,k⟩ := stepUp s.1 hx (lt_top_iff_ne_top.mp (g.trans_le le_top))
      exact ih z k.1 hz (l.trans k.le) y (aboveCover k (mr _ hx l) g)
  exact ⟨fun _ _ i j => s.1.2.2.1 _ (lower _ c.1 le_rfl _ i) _ (lower _ c.1 le_rfl _ j),
    fun _ _ i j => s.1.2.2.1 _ (upper _ c.1 le_rfl _ i) _ (upper _ c.1 le_rfl _ j)⟩

def rect (L : Type) [Lattice L] [BoundedOrder L] :=
  ∃ (p : Positions L) (l r : Set L) (a b : L),
    straight p ∧ boundary p false l ∧ boundary p true r ∧
    singleCorner l a ∧ singleCorner r b ∧
    a ≠ ⊥ ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧ b ≠ ⊤ ∧ a ⊓ b = ⊥ ∧ a ⊔ b = ⊤

def oneSide (L : Type) [Lattice L] [BoundedOrder L] :=
  ∃ (p : Positions L) (side : Bool) (s : Set L) (a : L),
    straight p ∧ boundary p side s ∧ singleCorner s a

def grid (L : Type) [Lattice L] :=
  ∃ (C D : Type) (_ : LinearOrder C) (_ : LinearOrder D) (_ : Finite C) (_ : Finite D)
    (_ : Nontrivial C) (_ : Nontrivial D), Nonempty (L ≃o C × D)

theorem distMod (d : distributive L) : modularLaw L := by
  intro a b c e
  rw [d,inf_eq_right.mpr e]

theorem splitProduct [BoundedOrder L] (md : modularLaw L) (d : oneDist L)
    {a b : L} (i : a ⊓ b = ⊥) (j : a ⊔ b = ⊤) :
    Nonempty (L ≃o Iic a × Iic b) := by
  let f : L → Iic a × Iic b := fun x => (⟨x ⊓ a,inf_le_right⟩,⟨x ⊓ b,inf_le_right⟩)
  have ref (x y : L) : f x ≤ f y ↔ x ≤ y := by
    refine ⟨fun h => ?_,fun h => ⟨inf_le_inf_right _ h,inf_le_inf_right _ h⟩⟩
    exact (d _ _ j x).le.trans (sup_le ((show x ⊓ a ≤ y ⊓ a from h.1).trans inf_le_left)
      ((show x ⊓ b ≤ y ⊓ b from h.2).trans inf_le_left))
  have sur : Function.Surjective f := by
    rintro ⟨x,y⟩
    refine ⟨x.val ⊔ y.val,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (x.val ⊔ y.val) ⊓ a = x.val
      have l := le_bot_iff.mp ((inf_le_inf_left a y.property).trans i.le)
      rw [inf_comm,md a _ _ x.property,l,sup_bot_eq]
    · change (x.val ⊔ y.val) ⊓ b = y.val
      have l : b ⊓ x.val = ⊥ := le_bot_iff.mp ((inf_le_inf_left b x.property).trans
        ((inf_comm _ _).le.trans i.le))
      rw [inf_comm,sup_comm,md b _ _ y.property,l,sup_bot_eq]
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f ref) sur⟩

theorem rectGrid [Finite L] [BoundedOrder L] (h : rect L) (md : modularLaw L) (d : oneDist L) :
    grid L := by
  obtain ⟨p,l,r,a,b,w,s,t,c,g,u,_,v,_,i,j⟩ := h
  have a' := (narrowAt w s _ c).1
  have b' := (narrowAt w t _ g).1
  let ta : Std.Total (fun x y : Iic a => x ≤ y) := ⟨fun x y => a' _ _ x.property y.property⟩
  let tb : Std.Total (fun x y : Iic b => x ≤ y) := ⟨fun x y => b' _ _ x.property y.property⟩
  have na : Nontrivial (Iic a) := ⟨⊤,⊥,fun e => u (congrArg Subtype.val e)⟩
  have nb : Nontrivial (Iic b) := ⟨⊤,⊥,fun e => v (congrArg Subtype.val e)⟩
  exact ⟨Iic a,Iic b,Lattice.toLinearOrder _,Lattice.toLinearOrder _,inferInstance,inferInstance,
    na,nb,splitProduct md d i j⟩

theorem gridDist (h : grid L) : distributive L := by
  obtain ⟨C,D,_,_,_,_,_,_,⟨e⟩⟩ := h
  intro x y z
  apply e.injective
  simp only [map_inf,map_sup,inf_sup_left]

def claim_31 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L],
    rect L → distributive L → grid L

theorem prove_claim_31 : claim_31 :=
  fun _ _ _ _ _ h d => rectGrid h (distMod d) (prove_claim_13 _ (Or.inl d))

theorem finiteMeet [Finite X] (h : distributive X) : hasCont X :=
  ⟨_,meetTN X,finiteLeft h,meetRight X⟩

def claim_32 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Finite X] [Nontrivial X], rect X → modularLaw X →
    (oneDist X ↔ distributive X) ∧ (distributive X ↔ hasCont X) ∧
    (hasCont X ↔ hasLC X) ∧ (hasLC X ↔ hasP X)

theorem prove_claim_32 : claim_32 := by
  intro X _ _ _ r m
  have d := fun h => gridDist (rectGrid r m h)
  have a : hasP X → oneDist X := fun h => prove_claim_15 _ (Or.inl h)
  exact ⟨⟨d,fun h => prove_claim_13 _ (Or.inl h)⟩,⟨finiteMeet,d ∘ a ∘ lcP ∘ contLC⟩,
    ⟨contLC,finiteMeet ∘ d ∘ a ∘ lcP⟩,⟨lcP,contLC ∘ finiteMeet ∘ d ∘ a⟩⟩

def joinPrime (b : L) := ∀ x y, b ≤ x ⊔ y → b ≤ x ∨ b ≤ y

theorem choosePartner [OrderTop L] [Finite L] (a : L) (n : narrow a) (d : oneDist L) :
    ∃ b, a ⊔ b = ⊤ ∧ joinPrime b ∧ (∀ x, b ≤ x ↔ a ⊔ x = ⊤) := by
  obtain ⟨b,hb,u⟩ := (toFinite {y | a ⊔ y = ⊤}).exists_minimal ⟨⊤,sup_top_eq _⟩
  change a ⊔ b = ⊤ at hb
  have f (x : L) : b ≤ x ↔ a ⊔ x = ⊤ := by
    refine ⟨fun l => top_unique (hb.ge.trans (sup_le_sup_left l _)),fun e => ?_⟩
    have r := d _ _ e b
    have h : a ⊔ (b ⊓ x) = ⊤ := by
      apply top_unique
      rw [← hb]
      exact sup_le le_sup_left (r.le.trans (sup_le (inf_le_right.trans le_sup_left) le_sup_right))
    exact (u h inf_le_left).trans inf_le_right
  refine ⟨b,hb,?_,f⟩
  intro x y e
  have r := (f _).mp e
  rcases n.2 (a ⊔ x) (a ⊔ y) le_sup_left le_sup_left with l|l
  · exact Or.inr ((f _).mpr (top_unique (r.ge.trans
      (sup_le le_sup_left (sup_le (le_sup_right.trans l) le_sup_right)))))
  · exact Or.inl ((f _).mpr (top_unique (r.ge.trans
      (sup_le le_sup_left (sup_le le_sup_right (le_sup_right.trans l))))))

noncomputable def part (a b x : L) [OrderBot L] :=
  if x ≤ b then ⊥ else a ⊓ x

noncomputable def masking (b x y : L) [OrderBot L] :=
  if b ≤ y then x ⊓ b else ⊥

noncomputable def cornerT [OrderBot L] (a b x y : L) : L :=
  if b ≤ x then x ⊓ y else masking b x y ⊔ (part a b x ⊓ part a b y)

variable {aa bb : L}

theorem split_order [OrderTop L] (d : oneDist L) (j : aa ⊔ bb = ⊤)
    {x y : L} (h : x ⊓ aa ≤ y ⊓ aa) : x ⊔ y = (x ⊓ bb) ⊔ y :=
  le_antisymm (sup_le ((d _ _ j x).le.trans (sup_le
    (h.trans (inf_le_left.trans le_sup_right)) le_sup_left)) le_sup_right)
    (sup_le_sup_right inf_le_left _)

theorem upper_distributes [OrderTop L] (d : oneDist L) (md : modularLaw L)
    (j : aa ⊔ bb = ⊤) (n : narrow aa) {x : L} (l : bb ≤ x) (y z : L) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  have put (u v : L) (h : u ⊓ aa ≤ v ⊓ aa) : x ⊓ (u ⊔ v) ≤ x ⊓ u ⊔ x ⊓ v := by
    rw [split_order d j h,md x _ _ (inf_le_right.trans l)]
    exact sup_le_sup_right (le_inf (inf_le_right.trans l) inf_le_left) _
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rcases n.1 (y ⊓ aa) (z ⊓ aa) inf_le_right inf_le_right with h|h
  · exact put y z h
  · rw [sup_comm y,sup_comm (x ⊓ y)]
    exact put z y h

theorem part_le [OrderBot L] (a b x : L) : part a b x ≤ a ∧ part a b x ≤ x := by
  unfold part
  split
  · exact ⟨bot_le,bot_le⟩
  · exact ⟨inf_le_left,inf_le_right⟩

theorem extra_above [OrderTop L] (d : oneDist L) (j : aa ⊔ bb = ⊤) (n : narrow aa)
    {x : L} (h : ¬x ≤ bb) : aa ⊓ bb ≤ x ⊓ aa := by
  rcases n.1 (aa ⊓ bb) (x ⊓ aa) inf_le_left inf_le_right with l|l
  · exact l
  exact False.elim (h ((d _ _ j x).le.trans (sup_le (l.trans inf_le_right) inf_le_right)))

theorem part_join [BoundedOrder L] (d : oneDist L) (md : modularLaw L)
    (j : aa ⊔ bb = ⊤) (n : narrow aa) (x y : L) :
    part aa bb (x ⊔ y) = part aa bb x ⊔ part aa bb y := by
  have aux (u v : L) (l : u ⊓ aa ≤ v ⊓ aa) :
      part aa bb (u ⊔ v) = part aa bb u ⊔ part aa bb v := by
    have le : u ≤ (u ⊓ bb) ⊔ v := le_sup_left.trans (split_order d j l).le
    by_cases h : v ≤ bb
    · have f := le.trans (sup_le inf_le_right h)
      simp [part,h,f,sup_le f h]
    have q := extra_above d j n h
    have ne : ¬ u ⊔ v ≤ bb := fun l => h (le_sup_right.trans l)
    have lim : part aa bb u ≤ aa ⊓ v := by
      unfold part
      split
      · exact bot_le
      · exact (inf_comm _ _).le.trans (l.trans (inf_comm _ _).le)
    rw [show part aa bb v = aa ⊓ v from ite_eq_right h,sup_eq_right.mpr lim,
      show part aa bb (u ⊔ v) = aa ⊓ (u ⊔ v) from ite_eq_right ne]
    have e : u ⊔ v = (v ⊓ aa) ⊔ ((u ⊓ bb) ⊔ (v ⊓ bb)) := by
      rw [split_order d j l]
      calc
        _ = (u ⊓ bb) ⊔ (v ⊓ aa ⊔ v ⊓ bb) := congrArg _ (d _ _ j v)
        _ = _ := by ac_rfl
    rw [e,md _ _ _ inf_le_right,sup_eq_left.mpr ((inf_le_inf_left aa
      (sup_le inf_le_right inf_le_right)).trans q),inf_comm]
  rcases n.1 (x ⊓ aa) (y ⊓ aa) inf_le_right inf_le_right with h|h
  · exact aux x y h
  · rw [sup_comm x,sup_comm (part aa bb x)]
    exact aux y x h

noncomputable def printedT [OrderBot L] (a b x y : L) : L :=
  if b ≤ x ∨ b ≤ y then x ⊓ y
  else if x ≤ b ∨ y ≤ b then ⊥ else a ⊓ x ⊓ y

theorem part_mixed [BoundedOrder L] (d : oneDist L) (j : aa ⊔ bb = ⊤)
    {x y : L} (e : bb ≤ y) :
    x ⊓ bb ⊔ (part aa bb x ⊓ part aa bb y) = x ⊓ y := by
  refine le_antisymm (sup_le (inf_le_inf_left _ e)
    (inf_le_inf (part_le _ _ _).2 (part_le _ _ _).2)) ?_
  by_cases u : x ≤ bb
  · exact (inf_le_inf_left _ (le_rfl : y ≤ y)).trans
      (inf_le_left.trans ((inf_eq_left.mpr u).ge.trans le_sup_left))
  by_cases v : y ≤ bb
  · exact (inf_le_inf_left _ v).trans le_sup_left
  rw [part,part,ite_eq_right u,ite_eq_right v]
  apply (d _ _ j (x ⊓ y)).le.trans
  refine sup_le (le_trans ?_ le_sup_right) ((inf_le_inf_right _ inf_le_left).trans le_sup_left)
  exact le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
    (le_inf inf_le_right (inf_le_left.trans inf_le_right))

theorem printed_eq [BoundedOrder L] (d : oneDist L) (j : aa ⊔ bb = ⊤) :
    cornerT aa bb = printedT aa bb := by
  funext x y
  by_cases u : bb ≤ x
  · simp [cornerT,printedT,u]
  by_cases v : bb ≤ y
  · simpa [cornerT,printedT,u,v,masking] using part_mixed d j (x:=x) v
  by_cases f : x ≤ bb <;> by_cases g : y ≤ bb <;>
    simp [cornerT,printedT,part,masking,u,v,f,g,inf_left_comm,inf_comm]

theorem printed_comm [OrderBot L] (a b x y : L) : printedT a b x y = printedT a b y x := by
  simp only [printedT,or_comm,inf_comm,inf_left_comm]

theorem mask_join [OrderBot L] (h : joinPrime bb) (x y z : L) :
    masking bb x (y ⊔ z) = masking bb x y ⊔ masking bb x z := by
  by_cases l : bb ≤ y
  · by_cases e : bb ≤ z <;> simp [masking,l,e,l.trans (le_sup_left (b:=z))]
  by_cases e : bb ≤ z
  · simp [masking,l,e,e.trans (le_sup_right (a:=y))]
  · have n : ¬bb ≤ y ⊔ z := fun k => (h y z k).elim l e
    simp [masking,n,l,e]

theorem printed_joins [BoundedOrder L] (d : oneDist L) (md : modularLaw L)
    (j : aa ⊔ bb = ⊤) (n : narrow aa) (q : joinPrime bb) : joins (printedT aa bb) := by
  rw [← printed_eq d j]
  intro x y z
  by_cases e : bb ≤ x
  · simpa [cornerT,e] using upper_distributes d md j n e y z
  simp only [cornerT,ite_eq_right e,mask_join q,part_join d md j n]
  have r : part aa bb x ⊓ (part aa bb y ⊔ part aa bb z) =
      part aa bb x ⊓ part aa bb y ⊔ part aa bb x ⊓ part aa bb z := by
    rcases n.1 _ _ (part_le aa bb y).1 (part_le aa bb z).1 with h|h
    · rw [sup_eq_right.mpr h,sup_eq_right.mpr (inf_le_inf_left _ h)]
    · rw [sup_eq_left.mpr h,sup_eq_left.mpr (inf_le_inf_left _ h)]
  rw [r]
  ac_rfl

theorem printed_pseudo [BoundedOrder L] (a b : L) (h : joins (printedT a b)) :
    pseudo (printedT a b) := by
  refine ⟨fun x => by simp [printedT],fun x => by simp [printedT],?_,printed_comm _ _⟩
  intro x y z e
  have r := h x y z
  rw [sup_eq_right.mpr e] at r
  exact le_sup_left.trans r.ge

def claim_33 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L],
    oneSide L → modularLaw L → (oneDist L ↔ hasJoinP L)

theorem prove_claim_33 : claim_33 := by
  rintro L _ _ _ _ ⟨p,side,s,a,g,k,c⟩ md
  refine ⟨fun d => ?_,prove_claim_14 _⟩
  have n := narrowAt g k a c
  obtain ⟨b,j,q,_⟩ := choosePartner a n d
  have h := printed_joins d md j n q
  exact ⟨_,printed_pseudo _ _ h,h⟩

def claim_34 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Finite X] [Nontrivial X],
    oneSide X → modularLaw X → (oneDist X ↔ hasP X)

theorem prove_claim_34 : claim_34 := by
  intro X _ _ _ h md
  refine ⟨fun d => ?_,fun p => prove_claim_15 _ (Or.inl p)⟩
  obtain ⟨T,t,l⟩ := (prove_claim_33 _ h md).mp d
  exact ⟨_,t,finiteLeft l⟩

theorem along_upper [BoundedOrder L] [Finite L] {S : Set L} (s : satChain S)
    (a : L) (n : narrow a) (h : a ∈ S) (x : L) (ax : a ≤ x) : x ∈ S := by
  obtain ⟨z,hz,k⟩ := (toFinite (S ∩ Ici x)).exists_minimal ⟨⊤,s.2.1,le_top⟩
  by_cases e : z = x
  · exact e ▸ hz.1
  have lt := lt_of_le_of_ne (show x ≤ z from hz.2) (Ne.symm e)
  obtain ⟨y,hy,g⟩ := stepDown s hz.1 (bot_lt_iff_ne_bot.mp (bot_le.trans_lt lt))
  have ay : a ≤ y := by
    rcases s.2.2.1 _ h _ hy with l|l
    · exact l
    exact ((g.eq_or_eq l (ax.trans lt.le)).resolve_right (ax.trans_lt lt).ne).le
  rcases n.2 x y ax ay with l|l
  · exact False.elim (g.1.not_ge (k ⟨hy,l⟩ g.le))
  · exact ((g.eq_or_eq l lt.le).resolve_right lt.ne) ▸ hy

theorem sharedSeam [Finite L] [BoundedOrder L] (d : straight p) {side : Bool}
    (l : endpointOutside p side u) (r : endpointOutside p (!side) u) : ∀ x, x ≤ u ∨ u ≤ x := by
  intro x
  obtain ⟨f,_,h⟩ := traceVia d (show ⊥ ≤ x from bot_le) le_top
  obtain ⟨a,b,_,_,g,t⟩ := h (p.ht u) ⟨d.1.monotone bot_le,d.1.monotone le_top⟩
  have z : f (p.ht u) = p.hor u := by
    have a' := l _ _ _ g
    have b' := r _ _ _ g
    cases side
    · exact le_antisymm b' a'
    · exact le_antisymm a' b'
  rw [z] at g
  have v : segment p u u (p.ht u) (p.hor u) := ⟨Or.inl rfl,0,by simp,by simp,by simp⟩
  have e : a = u ∨ b = u := by
    rcases d.2 _ _ _ _ _ _ g v with e|e|e|e
    · exact Or.inl e
    · exact Or.inl e
    · exact Or.inr e
    · exact Or.inr e
  rcases e with rfl|rfl
  · exact t.elim (fun k => Or.inr ((segment_le g).trans k)) Or.inl
  · exact t.elim Or.inr (fun k => Or.inl (k.trans (segment_le g)))

theorem partner_upper [OrderTop L] (d : oneDist L) (n : narrow aa) (j : aa ⊔ bb = ⊤)
    {x y : L} (bx : bb ≤ x) (by' : bb ≤ y) : x ≤ y ∨ y ≤ x := by
  have aux (u v : L) (e : u ⊓ aa ≤ v ⊓ aa) (bv : bb ≤ v) : u ≤ v :=
    (d _ _ j u).le.trans (sup_le (e.trans inf_le_left) (inf_le_right.trans bv))
  exact (n.1 (x ⊓ aa) (y ⊓ aa) inf_le_right inf_le_right).imp (fun h => aux _ _ h by')
    (fun h => aux _ _ h bx)

def lastCorner (S : Set L) (b : L) :=
  b ∈ S ∧ doubleIrr b ∧ ∀ z ∈ S, doubleIrr z → z ≤ b

theorem a_proper [BoundedOrder L] [Nontrivial L] {S : Set L} (s : satChain S)
    (n : narrow aa) (a : singleCorner S aa) : aa ≠ ⊥ ∧ aa ≠ ⊤ := by
  have bad (t : ∀ x y : L, x ≤ y ∨ y ≤ x) : False := by
    have both (x : L) : doubleIrr x := by
      constructor
      · intro y z e
        rcases t y z with g|g
        · exact Or.inr ((sup_eq_right.mpr g).symm.trans e)
        · exact Or.inl ((sup_eq_left.mpr g).symm.trans e)
      · intro y z e
        rcases t y z with g|g
        · exact Or.inl ((inf_eq_left.mpr g).symm.trans e)
        · exact Or.inr ((inf_eq_right.mpr g).symm.trans e)
    exact bot_ne_top ((a.2.2 _ s.1 (both _)).trans (a.2.2 _ s.2.1 (both _)).symm)
  exact ⟨fun e => bad fun x y => n.2 x y (e ▸ bot_le) (e ▸ bot_le),
    fun e => bad fun x y => n.1 x y (e ▸ le_top) (e ▸ le_top)⟩

theorem last_partner [Finite L] [BoundedOrder L] [Nontrivial L] (d : straight p)
    {side : Bool} {S R : Set L} (s : boundary p side S) (r : boundary p (!side) R)
    (a : singleCorner S aa) (h : oneDist L)
    (j : aa ⊔ bb = ⊤) (q : joinPrime bb) (partner : ∀ x, bb ≤ x ↔ aa ⊔ x = ⊤) :
    lastCorner R bb := by
  have n := narrowAt d s _ a
  have proper := (a_proper s.1 n a).2
  have bi : doubleIrr bb := by
    constructor
    · intro x y e
      rcases q _ _ e.ge with l|l
      · exact Or.inl (le_antisymm (le_sup_left.trans e.le) l)
      · exact Or.inr (le_antisymm (le_sup_right.trans e.le) l)
    · intro x y e
      rcases partner_upper h n j (e.ge.trans (inf_le_left (a:=x) (b:=y))) (e.ge.trans inf_le_right) with l|l
      · exact Or.inl ((inf_eq_left.mpr l).symm.trans e)
      · exact Or.inr ((inf_eq_right.mpr l).symm.trans e)
  have not_le : ¬bb ≤ aa := fun e => proper ((sup_eq_left.mpr e).symm.trans j)
  have reducible (y : L) (by' : bb < y) : ¬ J y := by
    intro ir
    rcases ir _ _ (h _ _ j y).symm with e|e
    · exact not_le (by'.le.trans (e.ge.trans inf_le_right))
    · exact by'.not_ge (e.ge.trans inf_le_right)
  obtain ⟨y,hy,t⟩ := (toFinite (R ∩ Ici bb)).exists_minimal ⟨⊤,r.1.2.1,le_top⟩
  have eq : bb = y := by
    rcases (show bb ≤ y from hy.2).eq_or_lt with e|lt
    · exact e
    obtain ⟨w,hw,e⟩ := stepDown r.1 hy.1 (bot_lt_iff_ne_bot.mp (bot_le.trans_lt lt))
    have no : ¬bb ≤ w := fun l => e.1.not_ge (t ⟨hw,l⟩ e.le)
    have mi := (edgeRule d (r.2 w hw) (r.2 y hy.1) e).resolve_right (reducible _ lt)
    have aw : aa ≤ w := by
      by_contra m
      have up : w < aa ⊔ w := lt_of_le_not_ge le_sup_right (fun g => m (le_sup_left.trans g))
      have g := lt.le.trans (aboveCover e mi up)
      exact no ((partner w).mpr (by
        apply top_unique
        rw [← j]
        exact sup_le le_sup_left g))
    have wl := along_upper s.1 _ n a.1 _ aw
    have wb := (sharedSeam d (s.2 _ wl) (r.2 _ hw) bb).resolve_left no
    exact (e.eq_or_eq wb lt.le).resolve_left (fun e => no e.le)
  have br : bb ∈ R := eq ▸ hy.1
  refine ⟨br,bi,fun z hz g => ?_⟩
  rcases r.1.2.2.1 z hz bb br with l|l
  · exact l
  by_contra u
  exact reducible z (lt_of_le_not_ge l u) g.1

theorem upper_product [BoundedOrder L] (md : modularLaw L) (d : oneDist L)
    (j : aa ⊔ bb = ⊤) :
    Nonempty (Ici (aa ⊓ bb) ≃o Icc (aa ⊓ bb) aa × Icc (aa ⊓ bb) bb) := by
  let m := aa ⊓ bb
  let f : Ici m → Icc m aa × Icc m bb := fun x =>
    (⟨x.val ⊓ aa,le_inf x.property inf_le_left,inf_le_right⟩,
     ⟨x.val ⊓ bb,le_inf x.property inf_le_right,inf_le_right⟩)
  have ref (x y : Ici m) : f x ≤ f y ↔ x ≤ y := by
    refine ⟨fun h => ?_,fun h => ⟨inf_le_inf_right _ h,inf_le_inf_right _ h⟩⟩
    exact (d _ _ j x.val).le.trans (sup_le
      ((show x.val ⊓ aa ≤ y.val ⊓ aa from h.1).trans inf_le_left)
      ((show x.val ⊓ bb ≤ y.val ⊓ bb from h.2).trans inf_le_left))
  have sur : Function.Surjective f := by
    rintro ⟨x,y⟩
    refine ⟨⟨x.val ⊔ y.val,x.property.1.trans le_sup_left⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (x.val ⊔ y.val) ⊓ aa = x.val
      rw [inf_comm,md aa _ _ x.property.2,
        sup_eq_left.mpr ((inf_le_inf_left aa y.property.2).trans x.property.1)]
    · change (x.val ⊔ y.val) ⊓ bb = y.val
      rw [inf_comm,sup_comm,md bb _ _ y.property.2,inf_comm bb,
        sup_eq_left.mpr ((inf_le_inf_right bb x.property.2).trans y.property.1)]
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f ref) sur⟩

theorem factors_chain [OrderTop L] (md : modularLaw L) (n : narrow aa)
    {x y : L} (u : aa ⊓ bb ≤ x) (v : aa ⊓ bb ≤ y) (l : x ≤ bb) (r : y ≤ bb) :
    x ≤ y ∨ y ≤ x := by
  have ref (s : L) (h : aa ⊓ bb ≤ s) (k : s ≤ bb) : bb ⊓ (s ⊔ aa) = s := by
    rw [md bb s aa k,inf_comm bb,sup_eq_left.mpr h]
  have lift := n.2 (x ⊔ aa) (y ⊔ aa) le_sup_right le_sup_right
  rw [← ref x u l,← ref y v r]
  exact lift.imp (inf_le_inf_left _) (inf_le_inf_left _)

def claim_35 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
    (p : Positions L) (side : Bool) (S R : Set L) (a b : L),
    straight p → boundary p side S → boundary p (!side) R → singleCorner S a →
    lastCorner R b → modularLaw L → oneDist L →
    a ⊔ b = ⊤ ∧ joinPrime b ∧
    Nonempty (Ici (a ⊓ b) ≃o Icc (a ⊓ b) a × Icc (a ⊓ b) b) ∧
    (∀ x y : Icc (a ⊓ b) a, x ≤ y ∨ y ≤ x) ∧
    (∀ x y : Icc (a ⊓ b) b, x ≤ y ∨ y ≤ x) ∧
    joins (printedT a b) ∧ pseudo (printedT a b)

theorem prove_claim_35 : claim_35 := by
  intro L _ _ _ _ p side S R a b h l r c k m d
  have n := narrowAt h l _ c
  obtain ⟨z,j,q,g⟩ := choosePartner a n d
  have t := last_partner h l r c d j q g
  have e : z = b := le_antisymm (k.2.2 _ t.1 t.2.1) (t.2.2 _ k.1 k.2.1)
  subst z
  have v := printed_joins d m j n q
  exact ⟨j,q,upper_product m d j,
    fun x y => n.1 _ _ x.property.2 y.property.2,
    fun x y => factors_chain m n x.property.1 y.property.1 x.property.2 y.property.2,
    v,printed_pseudo _ _ v⟩

def placed (C : Chart N) (H U : Fin N → ℤ) : Positions (Dot C) :=
  ⟨fun x => U x.id,fun x => H x.id⟩

structure Layered (C : Chart N) (H U : Fin N → ℤ) : Prop where
  strict : ∀ i j, C.le i j → i ≠ j → H i < H j
  uniq : ∀ i j, H i = H j → U i = U j → i = j
  step : ∀ i j, C.le i j → H i + 1 < H j → ∃ k, C.le i k ∧ C.le k j ∧ i ≠ k ∧ k ≠ j
  sorted : ∀ i j, C.le i j → H i + 1 = H j →
    ∀ k l, C.le k l → H k + 1 = H l → H i = H k → U i < U k → U j ≤ U l

variable {H U : Fin N → ℤ}

theorem Layered.rise (h : Layered C H U) {x y : Dot C} (e : x < y) : H x.id < H y.id :=
  h.strict _ _ e.le (fun q => e.ne (dot_inj q))

theorem Layered.unit (h : Layered C H U) {x y : Dot C} (e : x ⋖ y) :
    H x.id + 1 = H y.id := by
  have l := h.rise e.1
  by_contra n
  obtain ⟨k,xk,ky,i,j⟩ := h.step _ _ e.le (by omega)
  rcases e.eq_or_eq (c:=⟨k⟩) xk ky with r|r
  · exact i (congrArg Dot.id r.symm)
  · exact j (congrArg Dot.id r)

def interiorArc (H U : Fin N → ℤ) (x y : Dot C) (t z : ℝ) :=
  x ⋖ y ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ t = ↑(H x.id) + r ∧
    z = (1-r) * ↑(U x.id) + r * ↑(U y.id)

theorem Layered.classify (h : Layered C H U) {x y : Dot C} {t z : ℝ}
    (s : segment (placed C H U) x y t z) :
    (∃ a, (a = x ∨ a = y) ∧ t = ↑(H a.id) ∧ z = ↑(U a.id)) ∨ interiorArc H U x y t z := by
  obtain ⟨e,r,⟨l,u⟩,ht,hz⟩ := s
  simp only [placed] at ht hz
  rcases e with rfl|e
  · left
    exact ⟨x,Or.inl rfl,by simpa using ht,by simpa using hz⟩
  rcases l.eq_or_lt with e0|l
  · subst r
    exact Or.inl ⟨x,Or.inl rfl,by simpa using ht,by simpa using hz⟩
  rcases u.eq_or_lt with e1|u
  · subst r
    exact Or.inl ⟨y,Or.inr rfl,by linarith,by linarith⟩
  right
  refine ⟨e,r,l,u,?_,?_⟩
  · rw [← h.unit e,Int.cast_add,Int.cast_one] at ht
    linarith
  · linarith

theorem arcNoVertex {x y : Dot C} {t z : ℝ} (h : interiorArc H U x y t z)
    (i : ℤ) : t ≠ (i : ℝ) := by
  obtain ⟨_,r,l,u,e,_⟩ := h
  intro g
  have a : H x.id < i := by exact_mod_cast (show (H x.id:ℝ) < i by linarith)
  have b : i < H x.id + 1 := by exact_mod_cast (show (i:ℝ) < H x.id + (1:ℝ) by linarith)
  omega

theorem Layered.sameArc (h : Layered C H U) {a b c d : Dot C} {t z : ℝ}
    (f : interiorArc H U a b t z) (g : interiorArc H U c d t z) : a = c := by
  obtain ⟨e,r,r0,r1,v,x⟩ := f
  obtain ⟨k,s,s0,s1,w,y⟩ := g
  have i : H a.id < H c.id + 1 := by
    exact_mod_cast (show (H a.id:ℝ) < H c.id + (1:ℝ) by linarith)
  have j : H c.id < H a.id + 1 := by
    exact_mod_cast (show (H c.id:ℝ) < H a.id + (1:ℝ) by linarith)
  have l : H a.id = H c.id := by omega
  rw [l] at v
  have eq : s = r := by linarith
  subst s
  rcases lt_trichotomy (U a.id) (U c.id) with p|p|p
  · have q := h.sorted _ _ e.le (h.unit e) _ _ k.le (h.unit k) l p
    have one := mul_lt_mul_of_pos_left (show (U a.id:ℝ) < U c.id by exact_mod_cast p)
      (show 0 < 1 - r by linarith)
    have two := mul_le_mul_of_nonneg_left (show (U b.id:ℝ) ≤ U d.id by exact_mod_cast q) r0.le
    linarith
  · exact dot_inj (h.uniq _ _ l p)
  · have q := h.sorted _ _ k.le (h.unit k) _ _ e.le (h.unit e) l.symm p
    have one := mul_lt_mul_of_pos_left (show (U c.id:ℝ) < U a.id by exact_mod_cast p)
      (show 0 < 1 - r by linarith)
    have two := mul_le_mul_of_nonneg_left (show (U d.id:ℝ) ≤ U b.id by exact_mod_cast q) r0.le
    linarith

theorem Layered.draws (h : Layered C H U) : straight (placed C H U) := by
  constructor
  · intro a b e
    change (H a.id:ℝ) < H b.id
    exact_mod_cast h.rise e
  intro a b c d t u e f
  rcases h.classify e with ⟨x,i,l,r⟩|i <;> rcases h.classify f with ⟨y,j,s,t'⟩|j
  · have g : H x.id = H y.id := by exact_mod_cast l.symm.trans s
    have k : U x.id = U y.id := by exact_mod_cast r.symm.trans t'
    have eq := dot_inj (C:=C) (h.uniq _ _ g k)
    rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> tauto
  · exact False.elim (arcNoVertex j _ l)
  · exact False.elim (arcNoVertex i _ s)
  · exact Or.inl (h.sameArc i j)

def rail (C : Chart N) (V : Fin N → Bool) := {x : Dot C | V x.id}

theorem Layered.outer (h : Layered C H U) (side : Bool) (V : Fin N → Bool)
    (bound : V C.base ∧ V C.peak)
    (tot : ∀ i j, V i → V j → C.le i j ∨ C.le j i)
    (dense : ∀ i j, V i → V j → H i + 1 < H j →
      ∃ k, V k ∧ H i < H k ∧ H k < H j)
    (out : ∀ i j, V i → H i = H j → if side then U j ≤ U i else U i ≤ U j) :
    boundary (placed C H U) side (rail C V) := by
  have inRail (x y : Dot C) (i : x ∈ rail C V) (j : y ∈ rail C V)
      (l : H x.id < H y.id) : x < y := by
    rcases tot _ _ i j with e|e
    · exact lt_of_le_of_ne e (by rintro rfl;exact l.false)
    · have a := h.strict _ _ e (fun g => l.ne (congrArg H g.symm))
      exact False.elim (l.not_ge a.le)
  refine ⟨⟨bound.1,bound.2,fun _ i _ j => tot _ _ i j,?_⟩,?_⟩
  · intro x i y j l n
    refine ⟨l,fun z a b => ?_⟩
    have q := h.rise a
    have r := h.rise b
    obtain ⟨k,c,d,e⟩ := dense _ _ i j (by omega)
    exact n ⟨k⟩ c (inRail x ⟨k⟩ i c d) (inRail ⟨k⟩ y c j e)
  · intro x i a b z s
    rcases h.classify s with ⟨y,_,e,rfl⟩|g
    · change (H x.id:ℝ) = (H y.id:ℝ) at e
      have eq : H x.id = H y.id := by exact_mod_cast e
      have g := out _ _ i eq
      cases side <;> simp only [placed,Bool.false_eq_true,↓reduceIte] at g ⊢ <;> exact_mod_cast g
    · exact False.elim (arcNoVertex g (H x.id) rfl)

def fig4 : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,994,932,936,944,928,704,640,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,5,5,5,5,6,7,8,9],
    ![2,5,2,5,5,5,7,7,8,9],
    ![3,5,5,3,5,5,7,7,8,9],
    ![4,5,5,5,4,5,7,7,8,9],
    ![5,5,5,5,5,5,7,7,8,9],
    ![6,6,7,7,7,7,6,7,9,9],
    ![7,7,7,7,7,7,7,7,9,9],
    ![8,8,8,8,8,8,9,9,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,0,0,1,1,1,1,1],
    ![0,0,2,0,0,2,0,2,2,2],
    ![0,0,0,3,0,3,0,3,3,3],
    ![0,0,0,0,4,4,0,4,4,4],
    ![0,1,2,3,4,5,1,5,5,5],
    ![0,1,0,0,0,1,6,6,1,6],
    ![0,1,2,3,4,5,6,7,5,7],
    ![0,1,2,3,4,5,1,5,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig4H : Fin 10 → ℤ := ![0,1,1,1,1,2,2,3,3,4]
def fig4U : Fin 10 → ℤ := ![0,-3,-1,1,3,0,-6,-3,3,0]
theorem fig4Nice : Layered fig4 fig4H fig4U :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def fig4L : Fin 10 → Bool := ![true,true,false,false,false,false,true,true,false,true]
theorem fig4Lside : boundary (placed fig4 fig4H fig4U) false (rail fig4 fig4L) :=
  fig4Nice.outer _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def fig4R : Fin 10 → Bool := ![true,false,false,false,true,true,false,false,true,true]
theorem fig4Rside : boundary (placed fig4 fig4H fig4U) true (rail fig4 fig4R) :=
  fig4Nice.outer _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem biChart (C : Chart N) (a : Dot C) :
    doubleIrr a ↔ ((∀ x y, C.j x y = a.id → x = a.id ∨ y = a.id) ∧
      (∀ x y, C.m x y = a.id → x = a.id ∨ y = a.id)) := by
  constructor
  · rintro ⟨j,m⟩
    constructor
    · intro x y e
      exact (j ⟨x⟩ ⟨y⟩ (dot_inj e)).imp (congrArg Dot.id) (congrArg Dot.id)
    · intro x y e
      exact (m ⟨x⟩ ⟨y⟩ (dot_inj e)).imp (congrArg Dot.id) (congrArg Dot.id)
  · rintro ⟨j,m⟩
    exact ⟨fun _ _ e => (j _ _ (congrArg Dot.id e)).imp (fun h => dot_inj h) (fun h => dot_inj h),
      fun _ _ e => (m _ _ (congrArg Dot.id e)).imp (fun h => dot_inj h) (fun h => dot_inj h)⟩

theorem singleCheck (C : Chart N) (S : Fin N → Bool) (k : Fin N)
    (a : S k)
    (t : ∀ i, S i → (((∀ x y, C.j x y = i → x = i ∨ y = i) ∧
      (∀ x y, C.m x y = i → x = i ∨ y = i)) ↔ i = k)) :
    singleCorner (rail C S) ⟨k⟩ := by
  exact ⟨a,(biChart _ _).mpr ((t k a).mpr rfl),fun x hx r => dot_inj ((t x.id hx).mp
    ((biChart _ _).mp r))⟩

theorem lastCheck (C : Chart N) (S : Fin N → Bool) (k : Fin N)
    (a : S k)
    (l : (∀ x y, C.j x y = k → x = k ∨ y = k) ∧ (∀ x y, C.m x y = k → x = k ∨ y = k))
    (t : ∀ i, S i → ((∀ x y, C.j x y = i → x = i ∨ y = i) ∧
      (∀ x y, C.m x y = i → x = i ∨ y = i)) → C.le i k) :
    lastCorner (rail C S) ⟨k⟩ :=
  ⟨a,(biChart _ _).mpr l,fun _ hx r => t _ hx ((biChart _ _).mp r)⟩

instance fig4Many : Nontrivial (Dot fig4) := ⟨⟨0⟩,⟨9⟩,fun h =>
  (by decide : (0:Fin 10) ≠ 9) (congrArg Dot.id h)⟩

def claim_36 : Prop :=
  planar (Dot fig4) ∧ modularLaw (Dot fig4) ∧ oneDist (Dot fig4) ∧ oneSide (Dot fig4) ∧
    singleCorner (rail fig4 fig4L) ⟨6⟩ ∧ lastCorner (rail fig4 fig4R) ⟨8⟩

theorem prove_claim_36 : claim_36 := by
  have u := singleCheck fig4 fig4L 6 (by decide +kernel) (by decide +kernel)
  exact ⟨⟨_,fig4Nice.draws⟩,chartMod _ (by decide +kernel),chart_1dist _ (by decide +kernel),
    ⟨_,_,_,_,fig4Nice.draws,fig4Lside,u⟩,u,
    lastCheck _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def tabOne : Bin (Fin 10) :=
  ![![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,1,1],
    ![0,0,0,0,0,0,0,0,2,2],
    ![0,0,0,0,0,0,0,0,3,3],
    ![0,0,0,0,0,0,0,0,4,4],
    ![0,0,0,0,0,0,0,0,5,5],
    ![0,0,0,0,0,0,6,6,1,6],
    ![0,0,0,0,0,0,6,6,5,7],
    ![0,1,2,3,4,5,1,5,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]

def tableT (x y : Dot fig4) : Dot fig4 := ⟨tabOne x.id y.id⟩

def claim_37 : Prop :=
  printedT (L:=Dot fig4) ⟨6⟩ ⟨8⟩ = tableT ∧ pseudo tableT ∧ joins tableT

theorem prove_claim_37 : claim_37 := by
  have e : printedT (L:=Dot fig4) ⟨6⟩ ⟨8⟩ = tableT := by
    have check : ∀ x y : Fin 10, (if fig4.le 8 x ∨ fig4.le 8 y then fig4.m x y
        else if fig4.le x 8 ∨ fig4.le y 8 then 0 else fig4.m (fig4.m 6 x) y) = tabOne x y := by
      decide +kernel
    funext x y
    have r := check x.id y.id
    apply dot_inj
    unfold printedT
    by_cases h : fig4.le 8 x.id ∨ fig4.le 8 y.id
    · rw [ite_eq_left (show (⟨8⟩ : Dot fig4) ≤ x ∨ (⟨8⟩ : Dot fig4) ≤ y from h)]
      rw [ite_eq_left h] at r
      exact r
    · rw [ite_eq_right (show ¬((⟨8⟩ : Dot fig4) ≤ x ∨ (⟨8⟩ : Dot fig4) ≤ y) from h)]
      rw [ite_eq_right h] at r
      by_cases g : fig4.le x.id 8 ∨ fig4.le y.id 8
      · rw [ite_eq_left (show x ≤ (⟨8⟩ : Dot fig4) ∨ y ≤ (⟨8⟩ : Dot fig4) from g)]
        rw [ite_eq_left g] at r
        exact r
      · rw [ite_eq_right (show ¬(x ≤ (⟨8⟩ : Dot fig4) ∨ y ≤ (⟨8⟩ : Dot fig4)) from g)]
        rw [ite_eq_right g] at r
        exact r
  obtain ⟨_,m,d,_,l,r⟩ := prove_claim_36
  obtain ⟨_,_,_,_,_,j,p'⟩ := prove_claim_35 _ _ _ _ _ _ _ fig4Nice.draws fig4Lside fig4Rside l r m d
  rw [e] at j p'
  exact ⟨e,p',j⟩

def claim_38 : Prop :=
  tableT (tableT ⟨6⟩ ⟨7⟩) ⟨8⟩ = (⟨1⟩ : Dot fig4) ∧
  tableT ⟨6⟩ (tableT ⟨7⟩ ⟨8⟩) = ⊥ ∧ ¬tnorm tableT

theorem prove_claim_38 : claim_38 :=
  ⟨rfl,rfl,fun h => (by decide : (1:Fin 10) ≠ 0) (congrArg Dot.id (h.2.2.2 ⟨6⟩ ⟨7⟩ ⟨8⟩))⟩

def fig3 : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,1018,1012,936,1008,928,832,640,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,4,3,4,5,6,7,8,9],
    ![2,4,2,5,4,5,6,7,8,9],
    ![3,3,5,3,5,5,8,7,8,9],
    ![4,4,4,5,4,5,6,7,8,9],
    ![5,5,5,5,5,5,8,7,8,9],
    ![6,6,6,8,6,8,6,9,8,9],
    ![7,7,7,7,7,7,9,7,9,9],
    ![8,8,8,8,8,8,8,9,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,1,1,1,1,1,1],
    ![0,0,2,0,2,2,2,2,2,2],
    ![0,1,0,3,1,3,1,3,3,3],
    ![0,1,2,1,4,4,4,4,4,4],
    ![0,1,2,3,4,5,4,5,5,5],
    ![0,1,2,1,4,4,6,4,6,6],
    ![0,1,2,3,4,5,4,7,5,7],
    ![0,1,2,3,4,5,6,5,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig3H : Fin 10 → ℤ := ![0,1,1,2,2,3,3,4,4,5]
def fig3U : Fin 10 → ℤ := ![0,-3,3,-6,0,-3,3,-6,0,-3]
theorem fig3Nice : Layered fig3 fig3H fig3U :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def fig3plus : Chart 13 where
  base := 0
  peak := 12
  le x y := Nat.testBit (![8191,6650,6644,6568,6640,6560,4416,4224,4352,7152,7664,6144,4096] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10,11,12],
    ![1,1,4,3,4,5,6,7,8,4,4,11,12],
    ![2,4,2,5,4,5,6,7,8,4,4,11,12],
    ![3,3,5,3,5,5,8,7,8,5,5,11,12],
    ![4,4,4,5,4,5,6,7,8,4,4,11,12],
    ![5,5,5,5,5,5,8,7,8,5,5,11,12],
    ![6,6,6,8,6,8,6,12,8,6,6,12,12],
    ![7,7,7,7,7,7,12,7,12,7,7,12,12],
    ![8,8,8,8,8,8,8,12,8,8,8,12,12],
    ![9,4,4,5,4,5,6,7,8,9,4,11,12],
    ![10,4,4,5,4,5,6,7,8,4,10,11,12],
    ![11,11,11,11,11,11,12,12,12,11,11,11,12],
    ![12,12,12,12,12,12,12,12,12,12,12,12,12]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,1,1,1,1,1,0,0,1,1],
    ![0,0,2,0,2,2,2,2,2,0,0,2,2],
    ![0,1,0,3,1,3,1,3,3,0,0,3,3],
    ![0,1,2,1,4,4,4,4,4,9,10,4,4],
    ![0,1,2,3,4,5,4,5,5,9,10,5,5],
    ![0,1,2,1,4,4,6,4,6,9,10,4,6],
    ![0,1,2,3,4,5,4,7,5,9,10,5,7],
    ![0,1,2,3,4,5,6,5,8,9,10,5,8],
    ![0,0,0,0,9,9,9,9,9,9,0,9,9],
    ![0,0,0,0,10,10,10,10,10,0,10,10,10],
    ![0,1,2,3,4,5,4,5,5,9,10,11,11],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig3plusH : Fin 13 → ℤ := ![0,1,1,2,2,3,3,4,4,1,1,4,5]
def fig3plusU : Fin 13 → ℤ := ![0,-3,3,-6,0,-3,3,-6,0,-1,1,-3,-3]
theorem fig3plusNice : Layered fig3plus fig3plusH fig3plusU :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem nonrectangle (C : Chart N)
    (h : ¬ ∃ i,
      (∀ x y, C.le x i → C.le y i → C.le x y ∨ C.le y x) ∧
      (∀ x y, C.le i x → C.le i y → C.le x y ∨ C.le y x)) :
    ¬ rect (Dot C) := by
  rintro ⟨p,l,_,a,_,d,s,_,k,_⟩
  have n := narrowAt d s a k
  exact h ⟨a.id,fun x y => n.1 ⟨x⟩ ⟨y⟩,fun x y => n.2 ⟨x⟩ ⟨y⟩⟩

def claim_39 : Prop :=
  planar (Dot fig3) ∧ distributive (Dot fig3) ∧ ¬rect (Dot fig3) ∧
  planar (Dot fig3plus) ∧ modularLaw (Dot fig3plus) ∧ ¬rect (Dot fig3plus)

theorem prove_claim_39 : claim_39 := by
  have d : ∀ x y z, fig3.m x (fig3.j y z) = fig3.j (fig3.m x y) (fig3.m x z) := by decide +kernel
  exact ⟨⟨_,fig3Nice.draws⟩,fun _ _ _ => dot_inj (d _ _ _),nonrectangle _ (by decide +kernel),
    ⟨_,fig3plusNice.draws⟩,chartMod _ (by decide +kernel),nonrectangle _ (by decide +kernel)⟩

theorem subDrawing {K : Type} [Lattice K] (f : K → L) (i : Function.Injective f)
    (m : StrictMono f) (l : ∀ x y, x ⋖ y → f x ⋖ f y) (h : planar L) : planar K := by
  obtain ⟨p,d⟩ := h
  let q : Positions K := ⟨fun x => p.hor (f x),fun x => p.ht (f x)⟩
  have lift {a b : K} {t z : ℝ} (e : segment q a b t z) : segment p (f a) (f b) t z :=
    ⟨e.1.imp (congrArg f) (l _ _),e.2⟩
  refine ⟨q,d.1.comp m,fun a b c z _ _ s g => ?_⟩
  rcases d.2 _ _ _ _ _ _ (lift s) (lift g) with e|e|e|e
  · exact Or.inl (i e)
  · exact Or.inr (Or.inl (i e))
  · exact Or.inr (Or.inr (Or.inl (i e)))
  · exact Or.inr (Or.inr (Or.inr (i e)))

theorem upperPlanar (a : L) (h : planar L) : planar (Ici a) := by
  apply subDrawing Subtype.val Subtype.val_injective (fun _ _ e => e) _ h
  intro x y e
  exact ⟨e.1,fun z l u => e.2 (c:=⟨z,x.property.trans l.le⟩) l u⟩

theorem lowerPlanar (a : L) (h : planar L) : planar (Iic a) := by
  apply subDrawing Subtype.val Subtype.val_injective (fun _ _ e => e) _ h
  intro x y e
  exact ⟨e.1,fun z l u => e.2 (c:=⟨z,u.le.trans y.property⟩) l u⟩

def claim_40 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L], planar L →
    (doubleIrr (⊥ : L) → ∃ a : L, ⊥ ⋖ a ∧ planar (Ici a) ∧ (∀ x, x = ⊥ ∨ a ≤ x) ∧
      (∀ x ≤ a, x = ⊥ ∨ x = a)) ∧
    (doubleIrr (⊤ : L) → ∃ a : L, a ⋖ ⊤ ∧ planar (Iic a) ∧ (∀ x, x ≤ a ∨ x = ⊤) ∧
      (∀ x ≥ a, x = a ∨ x = ⊤))

theorem prove_claim_40 : claim_40 := by
  intro L _ _ _ _ h
  constructor
  · intro b
    obtain ⟨a,ha,u⟩ := (toFinite (Ioi (⊥:L))).exists_minimal ⟨⊤,bot_lt_top⟩
    have e : ⊥ ⋖ a := ⟨ha,fun _ l r => r.not_ge (u l r.le)⟩
    refine ⟨a,e,upperPlanar _ h,fun x => ?_,fun _ k => e.eq_or_eq bot_le k⟩
    by_cases n : x = ⊥
    · exact Or.inl n
    exact Or.inr (aboveCover e b.2 (bot_lt_iff_ne_bot.mpr n))
  · intro b
    obtain ⟨a,ha,u⟩ := (toFinite (Iio (⊤:L))).exists_maximal ⟨⊥,bot_lt_top⟩
    have e : a ⋖ ⊤ := ⟨ha,fun _ l r => l.not_ge (u r l.le)⟩
    refine ⟨a,e,lowerPlanar _ h,fun x => ?_,fun _ k => e.eq_or_eq k le_top⟩
    by_cases n : x = ⊤
    · exact Or.inr n
    exact Or.inl (belowCover e b.1 (lt_top_iff_ne_top.mpr n))

theorem diamond_below (md : modularLaw L) (nd : ¬ distributive L) :
    ∃ m x y c t : L, diamond m x y c t := by
  unfold distributive at nd
  push Not at nd
  obtain ⟨z,a,b,e⟩ := nd
  let v := a ⊔ b
  have mod' : modularLaw (Iic v) := fun x y w h => Subtype.ext (md x.val y.val w.val h)
  have fail : ¬oneDist (Iic v) := by
    intro h
    have r := h ⟨a,le_sup_left⟩ ⟨b,le_sup_right⟩ rfl ⟨z ⊓ v,inf_le_right⟩
    have k : z ⊓ v = z ⊓ v ⊓ a ⊔ z ⊓ v ⊓ b := congrArg Subtype.val r
    rw [inf_assoc,inf_eq_right.mpr (show a ≤ v from le_sup_left),inf_assoc,
      inf_eq_right.mpr (show b ≤ v from le_sup_right)] at k
    exact e k
  obtain ⟨m,x,y,c,t,h⟩ : ∃ m x y c t : Iic v, diamond m x y c t := by
    rcases get_patterns mod' fail with ⟨m,x,y,c,d⟩|⟨m,x,y,c,t,_,d,_⟩|⟨m,x,y,c,t,_,_,_,_,d,_⟩
    · exact ⟨m,x,y,c,⊤,d⟩
    · exact ⟨m,x,y,c,t,d⟩
    · exact ⟨m,x,y,c,t,d⟩
  obtain ⟨_,_,l,_,_,_,r,s,g,u,w,k⟩ := h
  exact ⟨m.val,x.val,y.val,c.val,t.val,make_diamond l (congrArg Subtype.val r) (congrArg Subtype.val s)
    (congrArg Subtype.val g) (congrArg Subtype.val u) (congrArg Subtype.val w) (congrArg Subtype.val k)⟩

theorem asMod (md : modularLaw L) : IsModularLattice L := by
  constructor
  intro a c b h
  rw [inf_comm,md _ _ _ h,inf_comm b c]

theorem atom_pair {m x y : L} (a : m ⋖ x) (b : m ⋖ y) (n : x ≠ y) :
    x ⊓ y = m := by
  refine (a.eq_or_eq (le_inf a.le b.le) inf_le_left).resolve_right ?_
  intro e
  exact n ((b.eq_or_eq a.le (e.ge.trans inf_le_right)).resolve_left a.1.ne')

theorem atom_sup [IsModularLattice L] {m x y : L} (a : m ⋖ x) (b : m ⋖ y) (n : x ≠ y) :
    x ⋖ x ⊔ y := by
  rw [sup_comm]
  apply IsUpperModularLattice.covBy_sup_of_inf_covBy
  rw [atom_pair b a (Ne.symm n)]
  exact b

theorem shrink_side [IsModularLattice L] {m x y c t a : L}
    (p : m ⋖ a) (ax : a ≤ x) (xy : x ⊓ y = m) (yc : y ⊓ c = m)
    (v : y ⊔ c = t) (xt : x ≤ t) (md : modularLaw L) :
    m ⋖ (a ⊔ y) ⊓ c := by
  have ay : a ⊓ y = m := le_antisymm ((inf_le_inf_right _ ax).trans xy.le)
    (le_inf p.le (xy.ge.trans inf_le_right))
  have edge : y ⋖ a ⊔ y := IsUpperModularLattice.covBy_sup_of_inf_covBy (by rw [ay];exact p)
  have j : y ⊔ ((a ⊔ y) ⊓ c) = a ⊔ y := by
    rw [← md _ y c le_sup_right,v,inf_eq_left.mpr (sup_le (ax.trans xt) (le_sup_left.trans v.le))]
  have i : y ⊓ ((a ⊔ y) ⊓ c) = m := by
    rw [← inf_assoc,inf_eq_left.mpr (show y ≤ a ⊔ y from le_sup_right),yc]
  rw [← i]
  apply IsLowerModularLattice.inf_covBy_of_covBy_sup
  rw [j]
  exact edge

def fiveCovers (m x y z t : L) :=
  m ⋖ x ∧ m ⋖ y ∧ m ⋖ z ∧ x ⋖ t ∧ y ⋖ t ∧ z ⋖ t ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem small_diamond [Finite L] (md : modularLaw L) (nd : ¬ distributive L) :
    ∃ m a b e u : L, fiveCovers m a b e u := by
  have mo := asMod md
  obtain ⟨m,x,y,c,t,d⟩ := diamond_below md nd
  obtain ⟨mx,_,_,xt,_,_,xy,xc,yc,_,_,v⟩ := d
  obtain ⟨a,ha,k⟩ := (toFinite (Ioc m x)).exists_minimal ⟨x,mx,le_rfl⟩
  have ma : m ⋖ a := ⟨ha.1,fun _ h l => l.not_ge (k ⟨h,l.le.trans ha.2⟩ l.le)⟩
  let b := (a ⊔ c) ⊓ y
  let e := (a ⊔ y) ⊓ c
  have mb : m ⋖ b := shrink_side ma ha.2 xc ((inf_comm _ _).trans yc)
    ((sup_comm _ _).trans v) xt.le md
  have me : m ⋖ e := shrink_side ma ha.2 xy yc v xt.le md
  have ab : a ≠ b := fun h => ma.1.not_ge ((le_inf ha.2 (h.le.trans inf_le_right)).trans xy.le)
  have ae : a ≠ e := fun h => ma.1.not_ge ((le_inf ha.2 (h.le.trans inf_le_right)).trans xc.le)
  have be : b ≠ e := fun h => mb.1.not_ge ((le_inf (inf_le_right (a:=a ⊔ c))
    (h.le.trans inf_le_right)).trans yc.le)
  have eq : a ⊔ b = a ⊔ e := by
    unfold b e
    rw [← md _ _ _ le_sup_left,← md (a ⊔ y) _ _ le_sup_left,inf_comm]
  refine ⟨m,a,b,e,a ⊔ b,ma,mb,me,atom_sup ma mb ab,?_,?_,ab,ae,be⟩
  · rw [sup_comm]
    exact atom_sup mb ma (Ne.symm ab)
  · rw [eq,sup_comm]
    exact atom_sup me ma (Ne.symm ae)

theorem pointSegment (p : Positions L) (a : L) : segment p a a (p.ht a) (p.hor a) :=
  ⟨Or.inl rfl,0,by simp,by simp,by simp⟩

theorem touches (d : straight p) {a b c : L}
    (s : segment p b c (p.ht a) (p.hor a)) : a = b ∨ a = c := by
  rcases d.2 _ _ _ _ _ _ (pointSegment _ _) s with e|e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inl e
  · exact Or.inr e

theorem collinearStep (d : straight p) {a b c : L}
    (e : a = c ∨ a ⋖ c) {r s : ℝ} (r0 : 0 < r) (s0 : 0 ≤ s) (sr : s ≤ r)
    (x : r * (p.ht b - p.ht a) = s * (p.ht c - p.ht a))
    (y : r * (p.hor b - p.hor a) = s * (p.hor c - p.hor a)) : b = a ∨ b = c := by
  apply touches d
  refine ⟨e,s/r,⟨div_nonneg s0 r0.le,(div_le_one r0).mpr sr⟩,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

theorem sameTail (d : straight p) {a b c : L} {t z : ℝ}
    (s : segment p a b t z) (g : segment p a c t z) (q : p.ht a < t) : b = c := by
  obtain ⟨e,r,hr,h,k⟩ := s
  obtain ⟨f,u,hu,v,w⟩ := g
  have r0 : 0 < r := lt_of_le_of_ne hr.1 (by intro eq;rw [← eq,zero_mul,add_zero] at h;exact q.ne h.symm)
  have u0 : 0 < u := lt_of_le_of_ne hu.1 (by intro eq;rw [← eq,zero_mul,add_zero] at v;exact q.ne v.symm)
  rcases le_total u r with l|l
  · refine (collinearStep d (a:=a) (b:=b) (c:=c) f r0 hu.1 l (by linarith) (by linarith)).resolve_left ?_
    rintro rfl
    simp at h
    exact q.ne h.symm
  · symm
    refine (collinearStep d (a:=a) (b:=c) (c:=b) e u0 hr.1 l (by linarith) (by linarith)).resolve_left ?_
    rintro rfl
    simp at v
    exact q.ne v.symm

theorem sameHead (d : straight p) {a b c : L} {t z : ℝ}
    (s : segment p b a t z) (g : segment p c a t z) (q : t < p.ht a) : b = c := by
  have aux (u w : L) (e : u = a ∨ u ⋖ a) (n : w ≠ a)
      {r s : ℝ} (r0 : 0 < r) (s0 : 0 ≤ s) (l : s ≤ r)
      (x : r * (p.ht w - p.ht a) = s * (p.ht u - p.ht a))
      (y : r * (p.hor w - p.hor a) = s * (p.hor u - p.hor a)) : w = u := by
    refine (touches d (a:=w) (b:=u) (c:=a) ?_).resolve_right n
    refine ⟨e,1-s/r,⟨sub_nonneg.mpr ((div_le_one r0).mpr l),sub_le_self _ (div_nonneg s0 r0.le)⟩,?_,?_⟩
    · field_simp
      linarith
    · field_simp
      linarith
  obtain ⟨e,r,hr,h,k⟩ := s
  obtain ⟨f,u,hu,v,w⟩ := g
  have r0 : 0 < 1-r := by
    have n : r ≠ 1 := fun e => by rw [e] at h;linarith
    exact sub_pos.mpr (lt_of_le_of_ne hr.2 n)
  have u0 : 0 < 1-u := by
    have n : u ≠ 1 := fun e => by rw [e] at v;linarith
    exact sub_pos.mpr (lt_of_le_of_ne hu.2 n)
  rcases le_total (1-u) (1-r) with l|l
  · exact aux c b f (by rintro rfl;simp at h;exact q.ne h) r0 u0.le l (by linarith) (by linarith)
  · exact (aux b c e (by rintro rfl;simp at v;exact q.ne v) u0 r0.le l (by linarith) (by linarith)).symm

theorem segLevel (d : straight p) {a b : L} {t z : ℝ} (s : segment p a b t z) :
    p.ht a ≤ t ∧ t ≤ p.ht b := by
  have e := sub_nonneg.mpr (d.1.monotone (segment_le s))
  obtain ⟨_,r,h,rfl,_⟩ := s
  exact ⟨le_add_of_nonneg_right (mul_nonneg h.1 e),by
    linarith [mul_le_of_le_one_left e h.2]⟩

structure Trail (p : Positions L) (S : Set L) (a b : L) where
  atH : ℝ → ℝ
  cont : Continuous atH
  low : atH (p.ht a) = p.hor a
  high : atH (p.ht b) = p.hor b
  passes : ∀ t ∈ Icc (p.ht a) (p.ht b), ∃ x ∈ S, ∃ y ∈ S, segment p x y t (atH t)

variable {P Q R : Set L} {a₀ a₁ a₂ a₃ : L}

theorem trailEdge (d : straight p) (e : a₀ ⋖ a₁) (h : a₀ ∈ P) (g : a₁ ∈ P) :
    Nonempty (Trail p P a₀ a₁) := by
  obtain ⟨f,c,u,v,t⟩ := traceEdge d e
  refine ⟨f,c,u,v,?_⟩
  intro r hr
  obtain ⟨a,b,ua,bv,s⟩ := t r hr
  have mem (x : L) (l : a₀ ≤ x) (k : x ≤ a₁) : x ∈ P :=
    (e.eq_or_eq l k).elim (fun q => q ▸ h) (fun q => q ▸ g)
  exact ⟨a,mem a ua ((segment_le s).trans bv),b,mem b (ua.trans (segment_le s)) bv,s⟩

noncomputable def appendTrail (d : straight p) (l : a₀ ≤ a₁) (r : a₁ ≤ a₂)
    (f : Trail p P a₀ a₁) (g : Trail p P a₁ a₂) : Trail p P a₀ a₂ where
  atH := splice p a₁ f.atH g.atH
  cont := continuous_if_le continuous_id continuous_const f.cont.continuousOn g.cont.continuousOn
    (fun t e => by change t = p.ht a₁ at e;rw [e,f.high,g.low])
  low := by simp [splice,d.1.monotone l,f.low]
  high := by
    unfold splice
    split
    · next h =>
      have e := le_antisymm h (d.1.monotone r)
      rw [e,f.high,← g.low,← e,g.high]
    · exact g.high
  passes := by
    intro t ht
    unfold splice
    split
    · next e => exact f.passes t ⟨ht.1,e⟩
    · next e => exact g.passes t ⟨le_of_not_ge e,ht.2⟩

theorem joinLevel (d : straight p) (l : a₀ ≤ a₁) (r : a₁ ≤ a₂)
    (f : Trail p P a₀ a₁) (g : Trail p P a₁ a₂) :
    (appendTrail d l r f g).atH (p.ht a₁) = p.hor a₁ := by
  simp [appendTrail,splice,f.high]

theorem disjointTrails (d : straight p) (f : Trail p P a₀ a₂) (g : Trail p Q a₀ a₂)
    (h : ∀ x ∈ P, x ∈ Q → x = a₀ ∨ x = a₂) (n : ¬ a₀ ⋖ a₂)
    {t : ℝ} (u : t ∈ Ioo (p.ht a₀) (p.ht a₂)) : f.atH t ≠ g.atH t := by
  intro eq
  have v : t ∈ Icc (p.ht a₀) (p.ht a₂) := ⟨u.1.le,u.2.le⟩
  obtain ⟨a,ha,b,hb,i⟩ := f.passes _ v
  obtain ⟨x,hx,y,hy,j⟩ := g.passes _ v
  rw [eq] at i
  have il := segLevel d i
  have jl := segLevel d j
  have lo (a : L) (aP : a ∈ P) (aQ : a ∈ Q) (al : p.ht a ≤ t) : a = a₀ :=
    (h a aP aQ).resolve_right (by rintro rfl;exact u.2.not_ge al)
  have hi (a : L) (aP : a ∈ P) (aQ : a ∈ Q) (al : t ≤ p.ht a) : a = a₂ :=
    (h a aP aQ).resolve_left (by rintro rfl;exact u.1.not_ge al)
  have both (r : a = x) (s : b = y) : False := by
    have m := lo a ha (r ▸ hx) il.1
    have k := hi b hb (s ▸ hy) il.2
    rw [m,k] at i
    exact n (i.1.resolve_left (fun e => (u.1.trans u.2).ne (congrArg _ e)))
  rcases d.2 _ _ _ _ _ _ i j with rfl|rfl|rfl|rfl
  · exact both rfl (sameTail d i j (by rw [lo _ ha hx il.1];exact u.1))
  · exact u.1.not_ge ((lo _ ha hy il.1) ▸ jl.2)
  · exact u.2.not_ge ((hi _ hb hx il.2) ▸ jl.1)
  · exact both (sameHead d i j (by rw [hi _ hb hy il.2];exact u.2)) rfl

theorem orderedTrails (d : straight p) (f : Trail p P a₀ a₂) (g : Trail p Q a₀ a₂)
    (h : ∀ x ∈ P, x ∈ Q → x = a₀ ∨ x = a₂) (n : ¬ a₀ ⋖ a₂)
    {s : ℝ} (v : s ∈ Ioo (p.ht a₀) (p.ht a₂)) (l : f.atH s ≤ g.atH s)
    {t : ℝ} (u : t ∈ Ioo (p.ht a₀) (p.ht a₂)) : f.atH t < g.atH t := by
  by_contra! k
  obtain ⟨_,q,e⟩ := isPreconnected_Ioo.intermediate_value₂ v u f.cont.continuousOn
    g.cont.continuousOn l k
  exact disjointTrails d f g h n q e

def twoStep (p : Positions L) (m x t : L) :=
  ∃ f : Trail p {m,x,t} m t, f.atH (p.ht x) = p.hor x

theorem twoStep_exists (d : straight p) {m x t : L} (e : m ⋖ x) (h : x ⋖ t) :
    twoStep p m x t := by
  obtain ⟨f⟩ := trailEdge (P:={m,x,t}) d e (by simp) (by simp)
  obtain ⟨g⟩ := trailEdge (P:={m,x,t}) d h (by simp) (by simp)
  exact ⟨_,joinLevel d e.le h.le f g⟩

theorem avoidLow [Finite L] [BoundedOrder L] (d : straight p) {m x y z t : L}
    (e : m ⋖ x) (k : x ⋖ t) (u : m ⋖ y) (v : m ⋖ z) (xy : x ≠ y) (xz : x ≠ z)
    (f : Trail p {m,y,t} m t) (g : Trail p {m,z,t} m t)
    (lf : f.atH (p.ht x) < p.hor x) (rg : p.hor x < g.atH (p.ht x)) : J x := by
  by_contra n
  obtain ⟨b,l,bm⟩ := avoidTop (L:=Lᵒᵈ) (u:=OrderDual.toDual x) (v:=OrderDual.toDual m)
    ⟨e.1,fun _ i j => e.2 j i⟩ n
  obtain ⟨h,c,a⟩ := traceVia d (show (⊥ : L) ≤ OrderDual.ofDual b from bot_le)
    (show OrderDual.ofDual b ≤ x from l)
  have no (w : L) (mw : m ⋖ w) (nw : x ≠ w) (q : Trail p {m,w,t} m t)
      (s : ℝ) (hs : s ∈ Icc (p.ht m) (p.ht x)) (ep : q.atH s = h s) : False := by
    obtain ⟨i,hi,j,hj,r⟩ := q.passes s ⟨hs.1,hs.2.trans (d.1.monotone k.le)⟩
    obtain ⟨i',j',_,jx,r',o⟩ := a s ⟨(d.1.monotone bot_le).trans hs.1,hs.2⟩
    have bad (z : L) (hz : z ∈ ({m,w,t} : Set L)) (il : i' ≤ z) (lj : z ≤ j') : False := by
      rcases hz with rfl|rfl|rfl
      · exact o.elim (fun l' => bm.1 (lj.trans l')) (fun l' => bm.2 (l'.trans il))
      · exact nw ((e.eq_or_eq mw.le (lj.trans jx)).resolve_left mw.1.ne').symm
      · exact k.1.not_ge (lj.trans jx)
    rw [ep] at r
    have u' := segment_le r'
    rcases d.2 _ _ _ _ _ _ r r' with rfl|rfl|rfl|rfl
    · exact bad _ hi le_rfl u'
    · exact bad _ hi u' le_rfl
    · exact bad _ hj le_rfl u'
    · exact bad _ hj u' le_rfl
  rcases le_total (p.hor m) (h (p.ht m)) with left|right
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone e.le) g.cont c.1 (by rwa [g.low]) (by rw [c.2.2.1];exact rg.le)
    exact no _ v xz g _ hs q
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone e.le) c.1 f.cont (by rwa [f.low]) (by rw [c.2.2.1];exact lf.le)
    exact no _ u xy f _ hs q.symm

theorem avoidHigh [Finite L] [BoundedOrder L] (d : straight p) {m x y z t : L}
    (e : m ⋖ x) (k : x ⋖ t) (u : y ⋖ t) (v : z ⋖ t) (xy : x ≠ y) (xz : x ≠ z)
    (f : Trail p {m,y,t} m t) (g : Trail p {m,z,t} m t)
    (lf : f.atH (p.ht x) < p.hor x) (rg : p.hor x < g.atH (p.ht x)) : M x := by
  by_contra n
  obtain ⟨b,l,bm⟩ := avoidTop k n
  obtain ⟨h,c,a⟩ := traceVia d l le_top
  have no (w : L) (mw : w ⋖ t) (nw : x ≠ w) (q : Trail p {m,w,t} m t)
      (s : ℝ) (hs : s ∈ Icc (p.ht x) (p.ht t)) (ep : q.atH s = h s) : False := by
    obtain ⟨i,hi,j,hj,r⟩ := q.passes s ⟨(d.1.monotone e.le).trans hs.1,hs.2⟩
    obtain ⟨i',j',xi,_,r',o⟩ := a s ⟨hs.1,hs.2.trans (d.1.monotone le_top)⟩
    have bad (z : L) (hz : z ∈ ({m,w,t} : Set L)) (il : i' ≤ z) (lj : z ≤ j') : False := by
      rcases hz with rfl|rfl|rfl
      · exact e.1.not_ge (xi.trans il)
      · exact nw ((k.eq_or_eq (xi.trans il) mw.le).resolve_right mw.1.ne).symm
      · exact o.elim (fun l' => bm.2 (lj.trans l')) (fun l' => bm.1 (l'.trans il))
    rw [ep] at r
    have u' := segment_le r'
    rcases d.2 _ _ _ _ _ _ r r' with rfl|rfl|rfl|rfl
    · exact bad _ hi le_rfl u'
    · exact bad _ hi u' le_rfl
    · exact bad _ hj le_rfl u'
    · exact bad _ hj u' le_rfl
  rcases le_total (p.hor t) (h (p.ht t)) with left|right
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone k.le) c.1 g.cont (by rw [c.2.1];exact rg.le) (by rwa [g.high])
    exact no _ v xz g _ hs q.symm
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone k.le) f.cont c.1 (by rw [c.2.1];exact lf.le) (by rwa [f.high])
    exact no _ u xy f _ hs q

def eye (p : Positions L) (x : L) :=
  doubleIrr x ∧ (∀ s, ¬endpointOutside p s x) ∧ ∃ m y z t, fiveCovers m x y z t

theorem eyeMiddle [Finite L] [BoundedOrder L] (d : straight p) {m x y z t : L}
    (e : fiveCovers m x y z t) (f : Trail p {m,y,t} m t) (g : Trail p {m,z,t} m t)
    (k : Trail p {m,x,t} m t) (kx : k.atH (p.ht x) = p.hor x)
    {s : ℝ} (u : s ∈ Ioo (p.ht m) (p.ht t)) (l : f.atH s ≤ k.atH s) (r : k.atH s ≤ g.atH s) :
    eye p x := by
  obtain ⟨a,b,c,i,j,h,xy,xz,yz⟩ := e
  have n : ¬m ⋖ t := fun e => e.2 a.1 i.1
  have hx : p.ht x ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 a.1,d.1 i.1⟩
  have left := orderedTrails d f k (by simp only [mem_insert_iff,mem_singleton_iff];grind) n u l hx
  have right := orderedTrails d k g (by simp only [mem_insert_iff,mem_singleton_iff];grind) n u r hx
  rw [kx] at left right
  refine ⟨⟨avoidLow d a i b c xy xz f g left right,avoidHigh d a i j h xy xz f g left right⟩,
    ?_,m,y,z,t,a,b,c,i,j,h,xy,xz,yz⟩
  intro s out
  cases s
  · obtain ⟨w,_,v,_,seg⟩ := f.passes _ ⟨hx.1.le,hx.2.le⟩
    exact left.not_ge (out w v _ seg)
  · obtain ⟨w,_,v,_,seg⟩ := g.passes _ ⟨hx.1.le,hx.2.le⟩
    exact right.not_ge (out w v _ seg)

theorem getEye [Finite L] [BoundedOrder L] (d : straight p)
    (m : modularLaw L) (n : ¬distributive L) : ∃ x, eye p x := by
  obtain ⟨o,x,y,z,t,a,b,c,i,j,k,xy,xz,yz⟩ := small_diamond m n
  obtain ⟨f,hf⟩ := twoStep_exists d a i
  obtain ⟨g,hg⟩ := twoStep_exists d b j
  obtain ⟨h,hh⟩ := twoStep_exists d c k
  let s := p.ht x
  have u : s ∈ Ioo (p.ht o) (p.ht t) := ⟨d.1 a.1,d.1 i.1⟩
  rcases le_total (f.atH s) (g.atH s) with q|q
  · rcases le_total (g.atH s) (h.atH s) with r|r
    · exact ⟨y,eyeMiddle d ⟨b,a,c,j,i,k,xy.symm,yz,xz⟩ f h g hg u q r⟩
    rcases le_total (h.atH s) (f.atH s) with l|l
    · exact ⟨x,eyeMiddle d ⟨a,c,b,i,k,j,xz,xy,yz.symm⟩ h g f hf u l q⟩
    · exact ⟨z,eyeMiddle d ⟨c,a,b,k,i,j,xz.symm,yz.symm,xy⟩ f g h hh u l r⟩
  · rcases le_total (f.atH s) (h.atH s) with r|r
    · exact ⟨x,eyeMiddle d ⟨a,b,c,i,j,k,xy,xz,yz⟩ g h f hf u q r⟩
    rcases le_total (h.atH s) (g.atH s) with l|l
    · exact ⟨y,eyeMiddle d ⟨b,c,a,j,k,i,yz,xy.symm,xz.symm⟩ h f g hg u l q⟩
    · exact ⟨z,eyeMiddle d ⟨c,b,a,k,j,i,yz.symm,xz.symm,xy.symm⟩ g f h hh u l r⟩

def Trim {x : L} (_ : eye p x) := {z : L // z ≠ x}

variable {pt : L} {eyeP : eye p pt}

theorem botRemain [BoundedOrder L] (e : eye p pt) : (⊥ : L) ≠ pt := by
  obtain ⟨_,_,m,_,_,_,h,_⟩ := e
  exact fun f => h.1.not_ge (f.ge.trans bot_le)

theorem topRemain [BoundedOrder L] (e : eye p pt) : (⊤ : L) ≠ pt := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := e
  exact fun f => h.1.not_ge (le_top.trans f.le)

instance trimOrder : PartialOrder (Trim eyeP) := inferInstanceAs (PartialOrder {z : L // z ≠ pt})

instance trimLat : Lattice (Trim eyeP) where
  sup a b := ⟨a.val ⊔ b.val,fun e => (eyeP.1.1 _ _ e).elim a.property b.property⟩
  inf a b := ⟨a.val ⊓ b.val,fun e => (eyeP.1.2 _ _ e).elim a.property b.property⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

instance trimBounds [BoundedOrder L] : BoundedOrder (Trim eyeP) where
  bot := ⟨⊥,botRemain eyeP⟩
  top := ⟨⊤,topRemain eyeP⟩
  bot_le _ := bot_le
  le_top _ := le_top
instance trimFinite [Finite L] : Finite (Trim eyeP) :=
  Finite.of_injective Subtype.val Subtype.val_injective
instance trimMany [BoundedOrder L] [Nontrivial L] : Nontrivial (Trim eyeP) :=
  ⟨⊥,⊤,fun e => bot_ne_top (α:=L) (congrArg Subtype.val e)⟩

def trimPosition (e : eye p pt) : Positions (Trim e) :=
  ⟨fun x => p.hor x.val,fun x => p.ht x.val⟩

theorem trimCover (x y : Trim eyeP) : x ⋖ y ↔ x.val ⋖ y.val := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun z i j => h.2 (c:=z.val) i j⟩⟩
  intro z i j
  by_cases e : z = pt
  · subst z
    obtain ⟨m,b,_,t,f,g,_,l,k,_,n,_⟩ := eyeP.2.2
    have u := (belowCover f eyeP.1.1 i).trans_lt g.1
    have v := k.1.trans_le (aboveCover l eyeP.1.2 j)
    exact h.2 (c:=⟨b,Ne.symm n⟩) u v
  exact h.2 (c:=⟨z,e⟩) i j

theorem trimSegment {x y : Trim eyeP} {t z : ℝ} (h : segment (trimPosition eyeP) x y t z) :
    segment p x.val y.val t z :=
  ⟨h.1.imp (congrArg Subtype.val) (trimCover x y).mp,h.2⟩

theorem trimStraight (e : eye p pt) (h : straight p) : straight (trimPosition e) := by
  refine ⟨fun _ _ l => h.1 l,?_⟩
  intro a b c f t z u v
  rcases h.2 _ _ _ _ _ _ (trimSegment u) (trimSegment v) with g|g|g|g
  · exact Or.inl (Subtype.ext g)
  · exact Or.inr (Or.inl (Subtype.ext g))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext g)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext g)))

theorem joinOthers {x y z : L} (a : x ⋖ z) (b : y ⋖ z) (n : x ≠ y) : x ⊔ y = z := by
  refine (a.eq_or_eq le_sup_left (sup_le a.le b.le)).resolve_left ?_
  intro e
  exact n ((b.eq_or_eq (le_sup_right.trans e.le) a.le).resolve_right a.1.ne)

theorem reflectJoin {x y z t u : L} (a : x ⋖ t) (b : y ⋖ t) (c : z ⋖ t)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (me : M x) (ux : u ≠ x)
    (g : ∀ i j : L, i ≠ x → j ≠ x → i ⊔ j = u → i = u ∨ j = u) : J u := by
  have n : t ≠ u := by
    intro e
    subst u
    exact (g _ _ xy.symm xz.symm (joinOthers b c yz)).elim b.1.ne c.1.ne
  have replace (w : L) (l : w < u) : ∃ v, v ≠ x ∧ w ≤ v ∧ v < u := by
    by_cases e : w = x
    · subst w
      exact ⟨t,a.1.ne',a.le,lt_of_le_of_ne (aboveCover a me l) n⟩
    exact ⟨w,e,le_rfl,l⟩
  intro i j e
  by_contra! q
  obtain ⟨i',pi,li,hi⟩ := replace i (lt_of_le_of_ne (le_sup_left.trans e.le) q.1)
  obtain ⟨j',pj,lj,hj⟩ := replace j (lt_of_le_of_ne (le_sup_right.trans e.le) q.2)
  have v := g _ _ pi pj (le_antisymm (sup_le hi.le hj.le) (e.ge.trans (sup_le_sup li lj)))
  exact v.elim hi.ne hj.ne

theorem liftBi (x : Trim eyeP) (h : doubleIrr x) : doubleIrr x.val := by
  obtain ⟨m,y,z,t,a,b,c,i,j,k,r,s,q⟩ := eyeP.2.2
  have flip {a b : L} (e : a ⋖ b) : OrderDual.toDual b ⋖ OrderDual.toDual a :=
    ⟨e.1,fun _ g u => e.2 u g⟩
  constructor
  · refine reflectJoin i j k r s q eyeP.1.2 x.property ?_
    intro u v nu nv e
    exact (h.1 ⟨u,nu⟩ ⟨v,nv⟩ (Subtype.ext e)).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · refine reflectJoin (L:=Lᵒᵈ) (flip a) (flip b) (flip c) r s q eyeP.1.1 x.property ?_
    intro u v nu nv e
    exact (h.2 ⟨u,nu⟩ ⟨v,nv⟩ (Subtype.ext e)).imp (congrArg Subtype.val) (congrArg Subtype.val)

theorem trimBi (x : Trim eyeP) (h : doubleIrr x.val) : doubleIrr x := by
  constructor
  · exact fun a b e => (h.1 a.val b.val (congrArg Subtype.val e)).imp (fun h => Subtype.ext h)
      (fun h => Subtype.ext h)
  · exact fun a b e => (h.2 a.val b.val (congrArg Subtype.val e)).imp (fun h => Subtype.ext h)
      (fun h => Subtype.ext h)

def cutSide (e : eye p pt) (S : Set L) : Set (Trim e) := {x | x.val ∈ S}

theorem trimBoundary [BoundedOrder L] (e : eye p pt) {side : Bool} (s : boundary p side P) :
    boundary (trimPosition e) side (cutSide e P) := by
  refine ⟨⟨s.1.1,s.1.2.1,fun _ i _ j => s.1.2.2.1 _ i _ j,?_⟩,?_⟩
  · intro x hx y hy l n
    apply (trimCover _ _).mpr
    refine s.1.2.2.2 _ hx _ hy l (fun z hz a b => ?_)
    have ne : z ≠ pt := fun r => e.2.1 side (r ▸ s.2 _ hz)
    exact n ⟨z,ne⟩ hz a b
  · intro x hx u v w k
    exact s.2 _ hx _ _ _ (trimSegment k)

theorem trimSingle [BoundedOrder L] (e : eye p pt) {side : Bool} (s : boundary p side P)
    (a : L) (k : singleCorner P a) :
    ∃ u : Trim e, u.val = a ∧ singleCorner (cutSide e P) u := by
  have ne : a ≠ pt := fun r => e.2.1 side (r ▸ s.2 _ k.1)
  exact ⟨⟨a,ne⟩,rfl,k.1,trimBi _ k.2.1,fun x hx z => Subtype.ext (k.2.2 _ hx (liftBi _ z))⟩

def rectangleAt [BoundedOrder L] (p : Positions L) :=
  ∃ (l r : Set L) (a b : L),
    boundary p false l ∧ boundary p true r ∧ singleCorner l a ∧ singleCorner r b ∧
    a ≠ ⊥ ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧ b ≠ ⊤ ∧ a ⊓ b = ⊥ ∧ a ⊔ b = ⊤

theorem trimRect [BoundedOrder L] (e : eye p pt) (r : rectangleAt p) :
    rectangleAt (trimPosition e) := by
  obtain ⟨l,r,a,b,u,v,h,k,a0,a1,b0,b1,i,j⟩ := r
  obtain ⟨x,rfl,c⟩ := trimSingle e u a h
  obtain ⟨y,rfl,g⟩ := trimSingle e v b k
  exact ⟨_,_,_,_,trimBoundary _ u,trimBoundary _ v,c,g,fun eq => a0 (congrArg Subtype.val eq),
    fun eq => a1 (congrArg Subtype.val eq),fun eq => b0 (congrArg Subtype.val eq),
    fun eq => b1 (congrArg Subtype.val eq),Subtype.ext i,Subtype.ext j⟩

theorem trimCard [Finite L] (e : eye p pt) : Nat.card (Trim e) < Nat.card L := by
  let v := Fintype.ofFinite L
  let w := Fintype.ofFinite (Trim e)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  refine @Fintype.card_lt_of_injective_of_notMem (Trim e) L w v (fun x => x.val) Subtype.val_injective pt ?_
  rintro ⟨x,r⟩
  exact x.property r

def insertEyes (keep : Bool) : ℕ → {K : Type} → [Lattice K] → [BoundedOrder K] → Positions K → Prop
  | 0, K, _, _, q => straight q ∧ distributive K ∧ (keep = true → rectangleAt q)
  | n+1, K, _, _, q => straight q ∧ ∃ (x : K) (e : eye q x), insertEyes keep n (trimPosition e)

theorem deriveEyes {L : Type} [Lattice L] [Finite L] [BoundedOrder L] [Nontrivial L]
    {p : Positions L} (d : straight p)
    (md : modularLaw L) (keep : Bool) (h : keep = true → rectangleAt p) :
    ∃ n, insertEyes keep n p := by
  by_cases v : distributive L
  · exact ⟨0,d,v,h⟩
  obtain ⟨x,e⟩ := getEye d md v
  have t : modularLaw (Trim e) := fun a b c r => Subtype.ext (md a.val b.val c.val r)
  obtain ⟨n,s⟩ := deriveEyes (trimStraight e d) t keep (fun l => trimRect e (h l))
  exact ⟨n+1,d,x,e,s⟩
termination_by Nat.card L
decreasing_by exact trimCard e

def claim_41 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L],
    planar L → modularLaw L → ∃ p : Positions L, ∃ n, insertEyes false n p

theorem prove_claim_41 : claim_41 := by
  rintro L _ _ _ _ ⟨p,h⟩ m
  exact ⟨p,deriveEyes h m false (by simp)⟩

def claim_42 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L],
    rect L → modularLaw L → ∃ p : Positions L, ∃ n, insertEyes true n p

theorem prove_claim_42 : claim_42 := by
  rintro L _ _ _ _ ⟨p,l,r,a,b,h,g⟩ m
  exact ⟨p,deriveEyes h m true (fun _ => ⟨l,r,a,b,g⟩)⟩

def tripleStep (p : Positions L) (m a b t : L) :=
  ∃ f : Trail p {m,a,b,t} m t, f.atH (p.ht a) = p.hor a ∧ f.atH (p.ht b) = p.hor b

theorem tripleStep_exists (d : straight p) {m a b t : L} (i : m ⋖ a) (j : a ⋖ b) (k : b ⋖ t) :
    tripleStep p m a b t := by
  obtain ⟨f⟩ := trailEdge (P:={m,a,b,t}) d i (by simp) (by simp)
  obtain ⟨g⟩ := trailEdge (P:={m,a,b,t}) d j (by simp) (by simp)
  obtain ⟨h⟩ := trailEdge (P:={m,a,b,t}) d k (by simp) (by simp)
  refine ⟨appendTrail d (i.le.trans j.le) k.le (appendTrail d i.le j.le f g) h,?_,
    joinLevel d _ _ _ _⟩
  change splice p b _ _ _ = _
  rw [splice,ite_eq_left (d.1.monotone j.le),joinLevel]

theorem routeBarrier (d : straight p) {m t x y : L} (g : Trail p P m t)
    (e : x ⋖ y) (nx : x ∉ P) (ny : y ∉ P) (l : m ≤ x) (r : y ≤ t)
    (f : (p.hor x ≤ g.atH (p.ht x) ∧ g.atH (p.ht y) ≤ p.hor y) ∨
      (g.atH (p.ht x) ≤ p.hor x ∧ p.hor y ≤ g.atH (p.ht y))) : False := by
  obtain ⟨q⟩ := trailEdge (P:={x,y}) d e (by simp) (by simp)
  obtain ⟨s,hs,h⟩ : ∃ s ∈ Icc (p.ht x) (p.ht y), q.atH s = g.atH s := by
    rw [← q.low,← q.high] at f
    rcases f with ⟨a,b⟩|⟨a,b⟩
    · exact crossAt (d.1.monotone e.le) q.cont g.cont a b
    · obtain ⟨s,u,v⟩ := crossAt (d.1.monotone e.le) g.cont q.cont a b
      exact ⟨s,u,v.symm⟩
  obtain ⟨a,ha,b,hb,j⟩ := q.passes s hs
  obtain ⟨u,hu,v,hv,k⟩ := g.passes s ⟨(d.1.monotone l).trans hs.1,hs.2.trans (d.1.monotone r)⟩
  rw [h] at j
  have bad (w : L) (r : w ∈ ({x,y} : Set L)) : w ∉ P := by
    rcases r with rfl|rfl
    · exact nx
    · exact ny
  rcases d.2 _ _ _ _ _ _ j k with rfl|rfl|rfl|rfl
  · exact bad _ ha hu
  · exact bad _ ha hv
  · exact bad _ hb hu
  · exact bad _ hb hv

theorem cutAcross (d : straight p) {m t x y : L} (g : Trail p P m t)
    (f : Trail p Q m t) (h : Trail p R m t)
    (ql : ∀ w ∈ Q, w ∈ P → w = m ∨ w = t)
    (rl : ∀ w ∈ R, w ∈ P → w = m ∨ w = t)
    (e : x ⋖ y) (l : m < x) (r : y < t) (xh : x ∈ Q) (yh : y ∈ R)
    (a : f.atH (p.ht x) = p.hor x) (b : h.atH (p.ht y) = p.hor y)
    {s : ℝ} (hs : s ∈ Ioo (p.ht m) (p.ht t))
    (mid : (f.atH s ≤ g.atH s ∧ g.atH s ≤ h.atH s) ∨
      (h.atH s ≤ g.atH s ∧ g.atH s ≤ f.atH s)) : False := by
  have xt := e.1.trans r
  have my := l.trans e.1
  have n : ¬m ⋖ t := fun v => v.2 l xt
  have vx : p.ht x ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 l,d.1 xt⟩
  have vy : p.ht y ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 my,d.1 r⟩
  refine routeBarrier d g e (fun i => (ql _ xh i).elim l.ne' xt.ne)
    (fun i => (rl _ yh i).elim my.ne' r.ne) l.le r.le ?_
  rw [← a,← b]
  rcases mid with ⟨u,v⟩|⟨u,v⟩
  · exact Or.inl ⟨(orderedTrails d f g ql n hs u vx).le,
      (orderedTrails d g h (fun _ i j => rl _ j i) n hs v vy).le⟩
  · exact Or.inr ⟨(orderedTrails d g f (fun _ i j => ql _ j i) n hs v vx).le,
      (orderedTrails d h g rl n hs u vy).le⟩

theorem disjointSteps {m a b x y t : L} (ma : m ⋖ a) (mb : m ⋖ b)
    (i : a ⋖ x) (j : b ⋖ y) (ab : a ≠ b) (xy : x ≠ y) :
    ∀ w ∈ ({m,a,x,t} : Set L), w ∈ ({m,b,y,t} : Set L) → w = m ∨ w = t := by
  have ay : a ≠ y := by rintro rfl;exact ma.2 mb.1 j.1
  have bx : b ≠ x := by rintro rfl;exact mb.2 ma.1 i.1
  simp only [mem_insert_iff,mem_singleton_iff]
  grind

theorem noCube (d : straight p) {m a b c x y z t : L}
    (ma : m ⋖ a) (mb : m ⋖ b) (mc : m ⋖ c) (ax : a ⋖ x) (by' : b ⋖ y) (cz : c ⋖ z)
    (xt : x ⋖ t) (yt : y ⋖ t) (zt : z ⋖ t) (az : a ⋖ z) (bx : b ⋖ x) (cy : c ⋖ y)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    False := by
  obtain ⟨f,fa,fx⟩ := tripleStep_exists d ma ax xt
  obtain ⟨g,gb,gy⟩ := tripleStep_exists d mb by' yt
  obtain ⟨h,hc,hz⟩ := tripleStep_exists d mc cz zt
  let s := p.ht a
  have u : s ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 ma.1,d.1 (ax.1.trans xt.1)⟩
  have fg := disjointSteps (t:=t) ma mb ax by' ab xy
  have gh := disjointSteps (t:=t) mb mc by' cz bc yz
  have hf := disjointSteps (t:=t) mc ma cz ax ca zx
  have cutg := cutAcross d g f h fg (fun _ i j => gh _ j i) az ma.1 zt.1 (by simp) (by simp) fa hz u
  have cuth := cutAcross d h g f gh (fun _ i j => hf _ j i) bx mb.1 xt.1 (by simp) (by simp) gb fx u
  have cutf := cutAcross d f h g hf (fun _ i j => fg _ j i) cy mc.1 yt.1 (by simp) (by simp) hc gy u
  rcases le_total (f.atH s) (g.atH s) with l|l
  · rcases le_total (g.atH s) (h.atH s) with v|v
    · exact cutg (Or.inl ⟨l,v⟩)
    rcases le_total (h.atH s) (f.atH s) with w|w
    · exact cutf (Or.inl ⟨w,l⟩)
    · exact cuth (Or.inr ⟨w,v⟩)
  · rcases le_total (f.atH s) (h.atH s) with v|v
    · exact cutf (Or.inr ⟨l,v⟩)
    rcases le_total (g.atH s) (h.atH s) with w|w
    · exact cuth (Or.inl ⟨w,v⟩)
    · exact cutg (Or.inr ⟨w,l⟩)

theorem Jprime (h : distributive L) (k : J u) : joinPrime u := by
  intro a b e
  have g := (h u a b).symm.trans (inf_eq_left.mpr e)
  exact (k _ _ g).imp (fun r => r.ge.trans inf_le_right) (fun r => r.ge.trans inf_le_right)

theorem finishCube [IsModularLattice L] {m a b c : L} (cm : m ⋖ c) (am : m ⋖ a)
    (n : ¬c ≤ a ⊔ b) : a ⊔ b ⋖ a ⊔ b ⊔ c := by
  rw [sup_comm (a ⊔ b)]
  apply IsUpperModularLattice.covBy_sup_of_inf_covBy
  have e := cm.eq_or_eq (le_inf cm.le (am.le.trans (le_sup_left (b:=b)))) inf_le_left
  rw [e.resolve_right (fun f => n (f.ge.trans inf_le_right))]
  exact cm

theorem Jwidth [Finite L] [OrderBot L] (g : planar L) (d : distributive L)
    {a b c : L} (ja : J a) (jb : J b) (jc : J c)
    (ab : incmp a b) (bc : incmp b c) (ca : incmp c a) : False := by
  obtain ⟨p,h⟩ := g
  have mo := asMod (distMod d)
  let P := ({a,b,c} : Set L)
  let Q := {u : L | ∀ v ∈ P, ¬v ≤ u}
  have start : ⊥ ∈ Q := by
    intro v i f
    rcases i with rfl|rfl|rfl
    · exact ab.1 (f.trans bot_le)
    · exact bc.1 (f.trans bot_le)
    · exact ca.1 (f.trans bot_le)
  obtain ⟨m,k,w⟩ := (toFinite Q).exists_maximal ⟨⊥,start⟩
  have primes (v : L) (i : v ∈ P) : joinPrime v := by
    rcases i with rfl|rfl|rfl
    · exact Jprime d ja
    · exact Jprime d jb
    · exact Jprime d jc
  have eqs (v x : L) (i : v ∈ P) (j : x ∈ P) (l : v ≤ x) : v = x := by
    unfold incmp at *
    simp only [P,mem_insert_iff,mem_singleton_iff] at i j
    grind
  have arms (v : L) (i : v ∈ P) : m ⋖ m ⊔ v := by
    refine ⟨lt_of_le_not_ge le_sup_left (fun f => k v i (le_sup_right.trans f)),?_⟩
    intro y l r
    apply l.not_ge
    refine w ?_ l.le
    intro x j e
    have h := ((primes _ j) _ _ (e.trans r.le)).resolve_left (k x j)
    rw [eqs _ _ j i h] at e
    exact r.not_ge (sup_le l.le e)
  have gap3 (v x y : L) (i : v ∈ P) (l : ¬v ≤ x) (r : ¬v ≤ y) :
      ¬m ⊔ v ≤ (m ⊔ x) ⊔ (m ⊔ y) := by
    intro e
    have q := primes _ i
    exact (q _ _ (le_sup_right.trans e)).elim
      (fun u => (q _ _ u).elim (k _ i) l) (fun u => (q _ _ u).elim (k _ i) r)
  have ma := arms a (by simp [P])
  have mb := arms b (by simp [P])
  have mc := arms c (by simp [P])
  have u := gap3 a b c (by simp [P]) ab.1 ca.2
  have v := gap3 b c a (by simp [P]) bc.1 ab.2
  have r := gap3 c a b (by simp [P]) ca.1 bc.2
  have i : m ⊔ a ≠ m ⊔ b := fun e => u (e.le.trans le_sup_left)
  have j : m ⊔ b ≠ m ⊔ c := fun e => v (e.le.trans le_sup_left)
  have o : m ⊔ c ≠ m ⊔ a := fun e => r (e.le.trans le_sup_left)
  have right {a b : L} (x : m ⋖ a) (y : m ⋖ b) (n : a ≠ b) : b ⋖ a ⊔ b := by
    rw [sup_comm]
    exact atom_sup y x n.symm
  refine noCube h ma mb mc (atom_sup ma mb i) (atom_sup mb mc j) (atom_sup mc ma o)
    (finishCube mc ma r) ?_ ?_ (right mc ma o) (right ma mb i) (right mb mc j) i j o ?_ ?_ ?_
  · convert finishCube ma mb u using 1
    ac_rfl
  · convert finishCube mb mc v using 1
    ac_rfl
  · exact fun e => u (le_sup_left.trans e.le)
  · exact fun e => v (le_sup_left.trans e.le)
  · exact fun e => r (le_sup_left.trans e.le)

def orderedSet (A : Set L) := ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x
def thinSet (A : Set L) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, incmp a b → incmp b c → incmp c a → False
def twoLines (S : Set L) :=
  ∃ A B : Set L, orderedSet A ∧ orderedSet B ∧ S = A ∪ B

theorem orientLines {S : Set L} (h : twoLines S) (a b : L) (i : a ∈ S) (j : b ∈ S)
    (n : incmp a b) :
    ∃ A B : Set L, orderedSet A ∧ orderedSet B ∧ S = A ∪ B ∧ a ∈ A ∧ b ∈ B := by
  obtain ⟨A,B,p',q,rfl⟩ := h
  rcases i with i|i <;> rcases j with j|j
  · exact False.elim ((p' _ i _ j).elim n.1 n.2)
  · exact ⟨A,B,p',q,rfl,i,j⟩
  · exact ⟨B,A,q,p',union_comm _ _,i,j⟩
  · exact False.elim ((q _ i _ j).elim n.1 n.2)

def downPair (a b : L) : Set L := {x | x ≤ a ∨ x ≤ b}
def upPair (a b : L) : Set L := {x | a ≤ x ∨ b ≤ x}

theorem linkLines {a b : L} {A B : Set L} (n : incmp a b) (p' : orderedSet A) (q : orderedSet B)
    (u : a ∈ A) (v : a ∈ B) (l : A ⊆ downPair a b) (r : B ⊆ upPair a b) :
    orderedSet (A ∪ B) := by
  have cross (x : L) (hx : x ∈ A) (y : L) (hy : y ∈ B) : x ≤ y := by
    have i := (l hx).elim id (fun xb => (p' x hx a u).resolve_right (fun z => n.1 (z.trans xb)))
    have j := (r hy).elim id (fun by' => (q a v y hy).resolve_right (fun z => n.2 (by'.trans z)))
    exact i.trans j
  intro x hx y hy
  rcases hx with h|h <;> rcases hy with k|k
  · exact p' _ h _ k
  · exact Or.inl (cross _ h _ k)
  · exact Or.inr (cross _ k _ h)
  · exact q _ h _ k

theorem thin_two [Finite L] (S : Set L) (w : thinSet S) : twoLines S := by
  rcases S.eq_empty_or_nonempty with e|hn
  · subst S
    exact ⟨∅,∅,by simp [orderedSet],by simp [orderedSet],by simp⟩
  by_cases c : ∀ a ∈ S, ∀ b ∈ S, incmp a b → S ⊆ downPair a b ∨ S ⊆ upPair a b
  · obtain ⟨u,hu,f⟩ := (toFinite S).exists_minimal hn
    obtain ⟨v,hv,g⟩ := (toFinite (S ∩ Ici u)).exists_maximal ⟨u,hu,le_rfl⟩
    have l : u ≤ v := hv.2
    refine ⟨{u,v},S \ {u,v},?_,?_,?_⟩
    · intro x h y i
      rcases h with rfl|rfl <;> rcases i with rfl|rfl <;> first | exact Or.inl le_rfl | exact Or.inl l | exact Or.inr l
    · rintro x ⟨i,n⟩ y ⟨j,m⟩
      by_contra! fail
      have lo (x : L) (p' : x ∈ S) (r : x ∉ ({u,v} : Set L)) (q : x ≤ u) : False :=
        r (Or.inl (le_antisymm q (f p' q)))
      have hi (x : L) (p' : x ∈ S) (r : x ∉ ({u,v} : Set L)) (q : v ≤ x) : False :=
        r (Or.inr (le_antisymm (g ⟨p',l.trans q⟩ q) q))
      exact (c _ i _ j fail).elim (fun z => (z hv.1).elim (hi _ i n) (hi _ j m))
        (fun z => (z hu).elim (lo _ i n) (lo _ j m))
    · exact (union_sdiff_cancel (show ({u,v} : Set L) ⊆ S from
        insert_subset hu (singleton_subset_iff.mpr hv.1))).symm
  push Not at c
  obtain ⟨a,ha,b,hb,n,lo,hi⟩ := c
  let D := S ∩ downPair a b
  let U := S ∩ upPair a b
  have sub (s : Set L) : thinSet (S ∩ s) :=
    fun _ x _ y _ z => w _ x.1 _ y.1 _ z.1
  have dl : D.ncard < S.ncard := ncard_lt_ncard ⟨inter_subset_left,fun l => lo (l.trans inter_subset_right)⟩
  have ul : U.ncard < S.ncard := ncard_lt_ncard ⟨inter_subset_left,fun l => hi (l.trans inter_subset_right)⟩
  obtain ⟨A,B,l,k,ed,i,j⟩ := orientLines (thin_two D (sub _)) a b
    ⟨ha,Or.inl le_rfl⟩ ⟨hb,Or.inr le_rfl⟩ n
  obtain ⟨E,F,r,t,eu,x,y⟩ := orientLines (thin_two U (sub _)) a b
    ⟨ha,Or.inl le_rfl⟩ ⟨hb,Or.inr le_rfl⟩ n
  have ld : A ∪ B ⊆ downPair a b := ed ▸ inter_subset_right
  have lu : E ∪ F ⊆ upPair a b := eu ▸ inter_subset_right
  have cov : S = D ∪ U := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset inter_subset_left inter_subset_left)
    by_contra h
    have f : incmp b z :=
      ⟨fun l => h (Or.inr ⟨hz,Or.inr l⟩),fun l => h (Or.inl ⟨hz,Or.inr l⟩)⟩
    exact w _ ha _ hb _ hz n f ⟨fun l => h (Or.inl ⟨hz,Or.inl l⟩),fun l => h (Or.inr ⟨hz,Or.inl l⟩)⟩
  refine ⟨A ∪ E,B ∪ F,linkLines n l r i x (subset_union_left.trans ld) (subset_union_left.trans lu),
    linkLines (a:=b) (b:=a) ⟨n.2,n.1⟩ k t j y (fun _ h => (ld (Or.inr h)).symm)
      (fun _ h => (lu (Or.inr h)).symm),?_⟩
  rw [cov,ed,eu]
  ac_rfl
termination_by S.ncard
decreasing_by all_goals assumption

theorem Jtest [Finite L] [OrderBot L] (x y : L)
    (h : ∀ a, J a → a ≠ ⊥ → a ≤ x → a ≤ y) : x ≤ y := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases k : x = ⊥
    · exact k.le.trans bot_le
    by_cases r : J x
    · exact h _ r k le_rfl
    unfold J at r
    push Not at r
    obtain ⟨a,b,e,m,n⟩ := r
    have l := le_sup_left.trans e.le
    have u := le_sup_right.trans e.le
    exact e.ge.trans (sup_le
      (ih a (lt_of_le_of_ne l m) (fun v j i q => h v j i (q.trans l)))
      (ih b (lt_of_le_of_ne u n) (fun v j i q => h v j i (q.trans u))))

theorem fullLines {S : Set L} (s : S.Nonempty) (t : twoLines S) :
    ∃ A B : Set L, A.Nonempty ∧ B.Nonempty ∧ orderedSet A ∧ orderedSet B ∧ S = A ∪ B := by
  obtain ⟨A,B,p',q,rfl⟩ := t
  rcases A.eq_empty_or_nonempty with a|a
  · subst A
    rw [empty_union] at s ⊢
    exact ⟨B,B,s,s,q,q,by simp⟩
  rcases B.eq_empty_or_nonempty with b|b
  · subst B
    rw [union_empty]
    exact ⟨A,A,a,a,p',p',by simp⟩
  exact ⟨A,B,a,b,p',q,rfl⟩

def shade (A : Set L) (x : L) := A ∩ Iic x

theorem shade_cmp (g : orderedSet P) (x y : L) : shade P x ⊆ shade P y ∨ shade P y ⊆ shade P x := by
  by_contra! h
  obtain ⟨i,hi,ki⟩ := not_subset.mp h.1
  obtain ⟨j,hj,kj⟩ := not_subset.mp h.2
  rcases g _ hi.1 _ hj.1 with e|e
  · exact ki ⟨hi.1,e.trans hj.2⟩
  · exact kj ⟨hj.1,e.trans hi.2⟩

theorem shade_le [Finite L] (g : orderedSet P) (x y : L) :
    (shade P x).ncard ≤ (shade P y).ncard ↔ shade P x ⊆ shade P y := by
  refine ⟨fun h => ?_,fun l => ncard_le_ncard l⟩
  by_contra n
  exact h.not_gt (ncard_lt_ncard ⟨(shade_cmp g x y).resolve_left n,n⟩)

theorem axisMap [Finite L] [BoundedOrder L] (A : Set L) (n : A.Nonempty)
    (ne : ∀ a ∈ A, a ≠ ⊥) (t : orderedSet A) :
    ∃ (k : ℕ) (f : L → Fin k), 2 ≤ k ∧ Function.Surjective f ∧
    ∀ x y, f x ≤ f y ↔ shade A x ⊆ shade A y := by
  let c : L → ℕ := fun x => (shade A x).ncard
  let R := range c
  have s : Finite R := (finite_range c).to_subtype
  let _ := Fintype.ofFinite R
  let e := (Fintype.orderIsoFinOfCardEq R rfl).symm
  let f : L → Fin (Fintype.card R) := fun x => e ⟨c x,mem_range_self _⟩
  have cmp (x y : L) : f x ≤ f y ↔ shade A x ⊆ shade A y :=
    e.le_iff_le.trans (shade_le t x y)
  refine ⟨_,f,?_,?_,cmp⟩
  · obtain ⟨a,ha⟩ := n
    have bad : ¬ f a ≤ f ⊥ := fun l =>
      ne a ha (le_bot_iff.mp (((cmp _ _).mp l) (show a ∈ shade A a from ⟨ha,le_rfl⟩)).2)
    have lt := lt_of_not_ge bad
    omega
  · intro y
    obtain ⟨⟨w,x,ex⟩,rfl⟩ := e.surjective y
    exact ⟨x,congrArg e (Subtype.ext ex)⟩

theorem axisMeet {k : ℕ} (f : L → Fin k)
    (cmp : ∀ x y, f x ≤ f y ↔ shade P x ⊆ shade P y)
    (x y : L) : f (x ⊓ y) = f x ⊓ f y := by
  refine le_antisymm (le_inf ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 inf_le_left⟩)
    ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 inf_le_right⟩)) ?_
  rcases le_total (f x) (f y) with e|e
  · apply le_trans inf_le_left
    exact (cmp _ _).mpr (fun a h => ⟨h.1,le_inf h.2 (((cmp x y).mp e) h).2⟩)
  · apply le_trans inf_le_right
    exact (cmp _ _).mpr (fun a h => ⟨h.1,le_inf (((cmp y x).mp e) h).2 h.2⟩)

def frame {k l : ℕ} (W : Set (Fin k × Fin l)) :=
  (∀ x, ∃ y, (x,y) ∈ W) ∧ (∀ y, ∃ x, (x,y) ∈ W) ∧
  ∀ x ∈ W, ∀ y ∈ W, x ⊓ y ∈ W ∧ x ⊔ y ∈ W

theorem axisJoin {k : ℕ} (f : L → Fin k)
    (cmp : ∀ x y, f x ≤ f y ↔ shade P x ⊆ shade P y)
    (pr : ∀ a ∈ P, joinPrime a) (x y : L) : f (x ⊔ y) = f x ⊔ f y := by
  refine le_antisymm ?_ (sup_le ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 le_sup_left⟩)
    ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 le_sup_right⟩))
  rcases le_total (f x) (f y) with e|e
  · apply le_trans _ le_sup_right
    exact (cmp _ _).mpr (fun a h => (pr a h.1 _ _ h.2).elim
      (fun l => (cmp x y).mp e ⟨h.1,l⟩) (fun l => ⟨h.1,l⟩))
  · apply le_trans _ le_sup_left
    exact (cmp _ _).mpr (fun a h => (pr a h.1 _ _ h.2).elim
      (fun l => ⟨h.1,l⟩) (fun l => (cmp y x).mp e ⟨h.1,l⟩))

theorem mesh_of_planar [Finite L] [BoundedOrder L] [Nontrivial L] (h : planar L) (d : distributive L) :
    ∃ (k l : ℕ) (V : Set (Fin k × Fin l)), 2 ≤ k ∧ 2 ≤ l ∧ frame V ∧ Nonempty (L ≃o V) := by
  let S := {a : L | J a ∧ a ≠ ⊥}
  have t : thinSet S := fun _ ha _ hb _ hc => Jwidth h d ha.1 hb.1 hc.1
  have ne : S.Nonempty := by
    by_contra n
    exact bot_lt_top.not_ge (Jtest (⊤:L) ⊥ fun a j i _ => (n ⟨a,j,i⟩).elim)
  obtain ⟨A,B,na,nb,ca,cb,r⟩ := fullLines ne (thin_two S t)
  have aS : A ⊆ S := by rw [r];exact subset_union_left
  have bS : B ⊆ S := by rw [r];exact subset_union_right
  obtain ⟨k,f,k2,sf,u⟩ := axisMap A na (fun _ a => (aS a).2) ca
  obtain ⟨l,g,l2,sg,v⟩ := axisMap B nb (fun _ b => (bS b).2) cb
  let F : L → Fin k × Fin l := fun x => (f x,g x)
  have em (x y : L) : F x ≤ F y ↔ x ≤ y := by
    refine ⟨fun e => Jtest _ _ ?_,fun e => ⟨(u _ _).mpr (fun _ q => ⟨q.1,le_trans q.2 e⟩),
      (v _ _).mpr (fun _ q => ⟨q.1,le_trans q.2 e⟩)⟩⟩
    intro a j i w
    have ab : a ∈ A ∪ B := r ▸ (show a ∈ S from ⟨j,i⟩)
    rcases ab with ac|bc
    · exact ((u x y).mp e.1 ⟨ac,w⟩).2
    · exact ((v x y).mp e.2 ⟨bc,w⟩).2
  refine ⟨k,l,range F,k2,l2,⟨?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,rfl⟩ := sf i
    exact ⟨g x,x,rfl⟩
  · intro i
    obtain ⟨x,rfl⟩ := sg i
    exact ⟨f x,x,rfl⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨⟨x ⊓ y,Prod.ext (axisMeet f u x y) (axisMeet g v x y)⟩,
      ⟨x ⊔ y,Prod.ext (axisJoin f u (fun _ a => Jprime d (aS a).1) x y)
        (axisJoin g v (fun _ a => Jprime d (bS a).1) x y)⟩⟩
  · refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
      (fun x => (⟨F x,mem_range_self x⟩ : range F)) em) ?_⟩
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩

abbrev Board (k l : ℕ) := Fin k × Fin l

variable {k l : ℕ}

def farther (x y : Board k l) := x.1 ≤ y.1 ∧ y.2 ≤ x.2

def missing (E : Set (Board k l)) := {x | ¬∃ y ∈ E, farther x y}

theorem missing_eq {E : Set (Board k l)} (h : frame E) :
    E = {x | x ∉ missing E ∧ x.swap ∉ missing (Prod.swap '' E)} := by
  ext x
  refine ⟨fun hx => ⟨fun m => m ⟨x,hx,le_rfl,le_rfl⟩,
    fun m => m ⟨x.swap,⟨x,hx,rfl⟩,le_rfl,le_rfl⟩⟩,fun ⟨a,b⟩ => ?_⟩
  obtain ⟨y,hy,i,j⟩ := not_not.mp a
  obtain ⟨_,⟨z,hz,rfl⟩,u,v⟩ := not_not.mp b
  change x.2 ≤ z.2 at u
  change z.1 ≤ x.1 at v
  obtain ⟨s,hs⟩ := h.1 x.1
  obtain ⟨t,ht⟩ := h.2.1 x.2
  have e : ((x.1,s) ⊓ y) ⊔ ((t,x.2) ⊓ z) = x := by
    apply Prod.ext
    · change x.1 ⊓ y.1 ⊔ t ⊓ z.1 = x.1
      rw [inf_eq_left.mpr i,sup_eq_left.mpr (inf_le_right.trans v)]
    · change s ⊓ y.2 ⊔ x.2 ⊓ z.2 = x.2
      rw [inf_eq_left.mpr u,sup_eq_right.mpr (inf_le_right.trans j)]
  exact e ▸ (h.2.2 _ (h.2.2 _ hs _ hy).1 _ (h.2.2 _ ht _ hz).1).2

variable [NeZero k] [NeZero l]

def isCut (A : Set (Board k l)) :=
  (⊥,⊤) ∉ A ∧ ∀ x ∈ A, ∀ y, farther x y → y ∈ A

theorem missing_cut {E : Set (Board k l)} (h : E.Nonempty) : isCut (missing E) := by
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := h
    exact fun m => m ⟨x,hx,bot_le,le_top⟩
  · rintro x a y b ⟨z,c,d⟩
    exact a ⟨z,c,b.1.trans d.1,d.2.trans b.2⟩

variable {A : Set (Board k l)} {hA : isCut A}

def Rem (_ : isCut A) := {x : Board k l // x ∉ A}

instance remOrder : PartialOrder (Rem hA) := inferInstanceAs (PartialOrder {x : Board k l // x ∉ A})

theorem remJoin (x y : Rem hA) : x.val ⊔ y.val ∉ A := by
  intro e
  rcases le_total x.val.1 y.val.1 with l'|l'
  · exact y.property (hA.2 _ e _ ⟨sup_le l' le_rfl,le_sup_right⟩)
  · exact x.property (hA.2 _ e _ ⟨sup_le le_rfl l',le_sup_left⟩)

theorem remMeet (x y : Rem hA) : x.val ⊓ y.val ∉ A := by
  intro e
  rcases le_total x.val.2 y.val.2 with l'|l'
  · exact x.property (hA.2 _ e _ ⟨inf_le_left,le_inf le_rfl l'⟩)
  · exact y.property (hA.2 _ e _ ⟨inf_le_right,le_inf l' le_rfl⟩)

noncomputable instance remLat : Lattice (Rem hA) where
  sup x y := ⟨x.val ⊔ y.val,remJoin x y⟩
  inf x y := ⟨x.val ⊓ y.val,remMeet x y⟩
  le_sup_left x y := @le_sup_left (Board k l) _ x.val y.val
  le_sup_right x y := @le_sup_right (Board k l) _ x.val y.val
  sup_le x y z := @sup_le (Board k l) _ x.val y.val z.val
  inf_le_left x y := @inf_le_left (Board k l) _ x.val y.val
  inf_le_right x y := @inf_le_right (Board k l) _ x.val y.val
  le_inf x y z := @le_inf (Board k l) _ x.val y.val z.val

instance remFinite : Finite (Rem hA) := Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance remBounds : BoundedOrder (Rem hA) := by
  let _ : Fintype (Rem hA) := Fintype.ofFinite _
  let _ : Nonempty (Rem hA) := ⟨⟨(⊥,⊤),hA.1⟩⟩
  exact Fintype.toBoundedOrder _

theorem remDist (h : isCut A) : distributive (Rem h) :=
  fun x a b => Subtype.ext (inf_sup_left x.val a.val b.val)

def row (x : Rem hA) := x.val.1
def col (x : Rem hA) := x.val.2

theorem remLE (x y : Rem hA) : x ≤ y ↔ row x ≤ row y ∧ col x ≤ col y := Iff.rfl

theorem remEq (x y : Rem hA) (i : row x = row y) (j : col x = col y) : x = y :=
  Subtype.ext (Prod.ext i j)

noncomputable def gridPos (h : isCut A) : Positions (Rem h) :=
  ⟨fun x => ((col x).val : ℝ) - (row x).val,fun x => ((row x).val : ℝ) + (col x).val⟩

theorem remMono (h : isCut A) : StrictMono (gridPos h).ht := by
  intro x y l'
  obtain ⟨a,b⟩ := (remLE _ _).mp l'.le
  have n := mt (remLE _ _).mpr l'.not_ge
  change ((row x).val : ℝ) + (col x).val < (row y).val + (col y).val
  exact_mod_cast (show (row x).val + (col x).val < (row y).val + (col y).val by omega)

theorem gridBox {a b : Rem hA} {t z : ℝ} (e : segment (gridPos hA) a b t z) :
    ((row a).val : ℝ) ≤ (t-z)/2 ∧ (t-z)/2 ≤ (row b).val ∧
    ((col a).val : ℝ) ≤ (t+z)/2 ∧ (t+z)/2 ≤ (col b).val := by
  obtain ⟨i,j⟩ := (remLE a b).mp (segment_le e)
  have hi : ((row a).val : ℝ) ≤ (row b).val := Nat.cast_le.mpr i
  have hj : ((col a).val : ℝ) ≤ (col b).val := Nat.cast_le.mpr j
  obtain ⟨_,r,hr,rfl,rfl⟩ := e
  simp only [gridPos]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hi)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hi)]
  · linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hj)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hj)]

theorem gridLe {a b c d : Rem hA} {t z : ℝ}
    (e : segment (gridPos hA) a b t z) (g : segment (gridPos hA) c d t z) : a ≤ d :=
  ⟨Fin.le_def.mpr (Nat.cast_le.mp ((gridBox e).1.trans (gridBox g).2.1)),
    Fin.le_def.mpr (Nat.cast_le.mp ((gridBox e).2.2.1.trans (gridBox g).2.2.2))⟩

theorem edgeOrEq {t z : ℝ} (e : segment p u v t z) (a : u ≤ w) (b : w ≤ v) : w = u ∨ w = v := by
  rcases e.1 with rfl|c
  · exact Or.inl (le_antisymm b a)
  · exact c.eq_or_eq a b

theorem gridStraight (h : isCut A) : straight (gridPos h) := by
  refine ⟨remMono h,?_⟩
  intro a b c d t z e g
  have l := edgeOrEq e (le_sup_left (b:=c)) (sup_le (segment_le e) (gridLe g e))
  have r := edgeOrEq g (le_sup_right (a:=a)) (sup_le (gridLe e g) (segment_le g))
  grind

def leftRim (h : isCut A) : Set (Rem h) :=
  {x | ∀ y : Rem h, row x < row y → ¬col y < col x}

theorem edgeAxis {a b : Rem hA} {z t : ℝ} (e : segment (gridPos hA) a b t z) :
    row a = row b ∨ col a = col b := by
  obtain ⟨i,j⟩ := (remLE a b).mp (segment_le e)
  have m : (row a,col b) ∉ A := fun h => a.property (hA.2 _ h _ ⟨le_rfl,j⟩)
  let w : Rem hA := ⟨(row a,col b),m⟩
  rcases edgeOrEq e (show a ≤ w from ⟨le_rfl,j⟩) (show w ≤ b from ⟨i,le_rfl⟩) with u|u
  · have f := congrArg col u.symm
    exact Or.inr f
  · have f := congrArg row u
    exact Or.inl f

theorem rimOutside {x : Rem hA} (h : x ∈ leftRim hA) : endpointOutside (gridPos hA) false x := by
  intro a b w hw
  change (gridPos hA).hor x ≤ w
  by_contra! l'
  obtain ⟨_,i,j,_⟩ := gridBox hw
  simp only [gridPos] at l' i j
  have r : row x < row b := Fin.lt_def.mpr (Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [l',i]))
  have s : col a < col x := Fin.lt_def.mpr (Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [l',j]))
  rcases edgeAxis hw with e|e
  · exact h a (r.trans_eq e.symm) s
  · exact h b r (e.symm.trans_lt s)

theorem rimTotal {x y : Rem hA} (a : x ∈ leftRim hA) (b : y ∈ leftRim hA) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy (row x) (row y) with h|h|h
  · exact Or.inl ⟨h.le,le_of_not_gt (a y h)⟩
  · exact (le_total (col x) (col y)).imp (fun i => ⟨h.le,i⟩) (fun j => ⟨h.ge,j⟩)
  · exact Or.inr ⟨h.le,le_of_not_gt (b x h)⟩

theorem rimInter {x y z : Rem hA} (a : x ∈ leftRim hA) (b : y ∈ leftRim hA)
    (i : x < z) (j : z < y) {w : Rem hA} (c : row z < row w) (d : col w < col z) : w ∈ Ioo x y := by
  have u := lt_of_le_of_lt ((remLE _ _).mp i.le).1 c
  have v := lt_of_lt_of_le d ((remLE _ _).mp j.le).2
  exact ⟨lt_of_le_of_ne ⟨u.le,le_of_not_gt (a w u)⟩ (fun e => u.ne (congrArg row e)),
    lt_of_le_of_ne ⟨le_of_not_gt (fun t => b w t v),v.le⟩ (fun e => v.ne (congrArg col e))⟩

def across (x : Board k l) : ℤ := (x.2.val : ℤ) - x.1.val

theorem rimBoundary (h : isCut A) : boundary (gridPos h) false (leftRim h) := by
  refine ⟨⟨?_,?_,fun _ a _ b => rimTotal a b,?_⟩,fun _ a => rimOutside a⟩
  · intro y _
    exact ((remLE _ y).mp bot_le).2.not_gt
  · intro y j
    exact (((remLE y _).mp le_top).1.not_gt j).elim
  intro x a y b i j
  refine ⟨i,?_⟩
  intro v u w
  obtain ⟨z,hz,m⟩ := (Ioo x y).exists_min_image (fun t => across t.val) (toFinite _) ⟨v,u,w⟩
  apply j z _ hz.1 hz.2
  intro t k' l'
  have e := m _ (rimInter a b hz.1 hz.2 k' l')
  change (↑(col z).val : ℤ) - (row z).val ≤ (↑(col t).val : ℤ) - (row t).val at e
  omega

def outermost (x : Rem hA) := ∀ y : Rem hA, farther x.val y.val → y = x

theorem outer_double {x : Rem hA} (h : outermost x) : doubleIrr x := by
  constructor
  · intro a b e
    have d := congrArg row e
    change row a ⊔ row b = row x at d
    rcases le_total (row a) (row b) with u|u
    · rw [sup_eq_right.mpr u] at d
      exact Or.inr (h b ⟨d.ge,((remLE _ _).mp (le_sup_right.trans e.le)).2⟩)
    · rw [sup_eq_left.mpr u] at d
      exact Or.inl (h a ⟨d.ge,((remLE _ _).mp (le_sup_left.trans e.le)).2⟩)
  · intro a b e
    have d := congrArg col e
    change col a ⊓ col b = col x at d
    rcases le_total (col a) (col b) with u|u
    · rw [inf_eq_left.mpr u] at d
      exact Or.inl (h a ⟨((remLE _ _).mp (e.ge.trans inf_le_left)).1,d.le⟩)
    · rw [inf_eq_right.mpr u] at d
      exact Or.inr (h b ⟨((remLE _ _).mp (e.ge.trans inf_le_right)).1,d.le⟩)

theorem outer_rim {x : Rem hA} (h : outermost x) : x ∈ leftRim hA := by
  intro y i j
  exact i.ne (congrArg row (h y ⟨i.le,j.le⟩).symm)

def cornerRun : ℕ → Set (Board k l) → Prop
  | 0, B => B = ∅
  | n+1, B => ∃ (C : Set (Board k l)) (h : isCut C) (x : Rem h), cornerRun n C ∧
      (n = 0 → x.val = (⊤,⊥)) ∧ distributive (Rem h) ∧ straight (gridPos h) ∧
      boundary (gridPos h) false (leftRim h) ∧ x ∈ leftRim h ∧ doubleIrr x ∧
      B = insert x.val C ∧ ∃ h' : isCut B, distributive (Rem h') ∧ straight (gridPos h') ∧
        boundary (gridPos h') false (leftRim h')

theorem peelCut {A : Set (Board k l)} (h : isCut A) : ∃ n, cornerRun n A := by
  rcases A.eq_empty_or_nonempty with q|q
  · exact ⟨0,q⟩
  obtain ⟨x,hx,b⟩ := A.exists_max_image across (toFinite _) q
  let C := A \ {x}
  have c : isCut C := by
    refine ⟨fun e => h.1 e.1,?_⟩
    rintro y ⟨a,m⟩ z i
    refine ⟨h.2 y a z i,?_⟩
    intro e
    change z = x at e
    subst z
    apply m
    have u := b y a
    unfold across at u
    obtain ⟨v,w⟩ := i
    exact Prod.ext (by omega) (by omega)
  have less : C.ncard < A.ncard := ncard_lt_ncard (sdiff_singleton_ssubset.mpr hx)
  obtain ⟨n,t⟩ := peelCut c
  let r : Rem c := ⟨x,fun e => e.2 rfl⟩
  have extreme : outermost r := by
    intro y e
    apply Subtype.ext
    by_contra u
    exact y.property ⟨h.2 x hx y.val e,u⟩
  refine ⟨n+1,C,c,r,t,?_,remDist c,gridStraight c,rimBoundary c,outer_rim extreme,
    outer_double extreme,?_,h,remDist h,gridStraight h,rimBoundary h⟩
  · rintro rfl
    change C = ∅ at t
    have m : (⊤,⊥) ∉ C := by rw [t];simp
    exact (congrArg Subtype.val (extreme ⟨(⊤,⊥),m⟩ ⟨le_top,bot_le⟩)).symm
  · change A = insert x (A \ {x})
    rw [insert_sdiff_singleton,insert_eq_of_mem hx]
termination_by A.ncard
decreasing_by exact less

def pad {k l : ℕ} (x : Board k l) : Board k (l+2) :=
  (x.1,⟨x.2.val + 1,by omega⟩)

theorem pad_le {k l : ℕ} (x y : Board k l) : pad x ≤ pad y ↔ x ≤ y := by
  simp only [pad,Prod.le_def,Fin.le_def,Nat.add_le_add_iff_right]

theorem pad_left {k l : ℕ} (x y : Board k l) : farther (pad x) (pad y) ↔ farther x y := by
  simp only [pad,farther,Fin.le_def,Nat.add_le_add_iff_right]

theorem pad_right {k l : ℕ} (x y : Board k l) : farther (pad x).swap (pad y).swap ↔ farther x.swap y.swap := by
  simp only [pad,farther,Prod.fst_swap,Prod.snd_swap,Fin.le_def,Nat.add_le_add_iff_right]

theorem pad_survive {k l : ℕ} {E : Set (Board k l)} (u : frame E) (x : Board k (l+2))
    (a : x ∉ missing (pad '' E)) (b : x.swap ∉ missing (Prod.swap '' (pad '' E))) :
    ∃ y ∈ E, pad y = x := by
  obtain ⟨_,⟨w,g,rfl⟩,p₁⟩ := not_not.mp a
  obtain ⟨_,⟨_,⟨z,h,rfl⟩,rfl⟩,p₂⟩ := not_not.mp b
  have l' : w.2.val + 1 ≤ x.2.val := p₁.2
  have r' : x.2.val ≤ z.2.val + 1 := p₂.1
  let y : Board k l := (x.1,⟨x.2.val - 1,by omega⟩)
  have e : pad y = x := Prod.ext rfl (Fin.ext (show x.2.val - 1 + 1 = x.2.val by omega))
  refine ⟨y,?_,e⟩
  rw [missing_eq u]
  exact ⟨fun m => m ⟨w,g,(pad_left _ _).mp (e.symm ▸ p₁)⟩,
    fun m => m ⟨z.swap,mem_image_of_mem _ h,(pad_right _ _).mp (e.symm ▸ p₂)⟩⟩

theorem run_pos (h : isCut A) (e : A.Nonempty) : ∃ n, cornerRun (n+1) A := by
  obtain ⟨n,r⟩ := peelCut h
  cases n with
  | zero => exact (e.ne_empty r).elim
  | succ m => exact ⟨m,r⟩

def positiveCorners (L : Type) [Lattice L] (k l : ℕ) [NeZero k] [NeZero l] :=
  ∃ (A : Set (Board k l)) (B : Set (Board l k)) (m n : ℕ),
    cornerRun (m+1) A ∧ cornerRun (n+1) B ∧ (∀ x ∈ A, x.swap ∉ B) ∧
    Nonempty (L ≃o {x : Board k l // x ∉ A ∧ x.swap ∉ B})

theorem bothCorners {l : ℕ} {E : Set (Board k l)} (u : frame E) (e : L ≃o E) : positiveCorners L k (l+2) := by
  let W := pad '' E
  obtain ⟨j,hj⟩ := u.1 ⊥
  have g : W.Nonempty := ⟨_,mem_image_of_mem pad hj⟩
  have p' : (missing W).Nonempty := by
    refine ⟨(⊤,⊥),?_⟩
    rintro ⟨_,⟨x,_,rfl⟩,_,a⟩
    exact Nat.not_succ_le_zero _ (show x.2.val + 1 ≤ 0 from a)
  have q' : (missing (Prod.swap '' W)).Nonempty := by
    refine ⟨(⊤,⊥),?_⟩
    rintro ⟨_,⟨_,⟨x,_,rfl⟩,rfl⟩,a,_⟩
    have t : (⊤ : Fin (l+2)).val ≤ x.2.val + 1 := a
    rw [Fin.val_top] at t
    omega
  obtain ⟨m,r⟩ := run_pos (missing_cut g) p'
  obtain ⟨n,s⟩ := run_pos (missing_cut (g.image Prod.swap)) q'
  let D := {x : Board k (l+2) // x ∉ missing W ∧ x.swap ∉ missing (Prod.swap '' W)}
  let F : E → D := fun x => ⟨pad x.val,
    fun b => b ⟨_,mem_image_of_mem pad x.property,le_rfl,le_rfl⟩,
    fun b => b ⟨_,mem_image_of_mem Prod.swap (mem_image_of_mem pad x.property),le_rfl,le_rfl⟩⟩
  refine ⟨missing W,missing (Prod.swap '' W),m,n,r,s,?_,?_⟩
  · intro x a b
    obtain ⟨v,hv⟩ := u.1 x.1
    rcases le_total (pad (x.1,v)).2 x.2 with j|j
    · exact a ⟨_,mem_image_of_mem pad hv,le_rfl,j⟩
    · exact b ⟨_,mem_image_of_mem Prod.swap (mem_image_of_mem pad hv),j,le_rfl⟩
  · have em (x y : E) : F x ≤ F y ↔ x ≤ y := pad_le _ _
    refine ⟨e.trans (OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff F em) ?_)⟩
    intro x
    obtain ⟨y,hy,t⟩ := pad_survive u x.val x.property.1 x.property.2
    exact ⟨⟨y,hy⟩,Subtype.ext t⟩

def claim_43 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L],
    planar L → distributive L → ∃ (k l : ℕ) (_ : NeZero k) (_ : NeZero l),
      2 ≤ k ∧ 2 ≤ l ∧ positiveCorners L k l

theorem prove_claim_43 : claim_43 := by
  intro L _ _ _ _ h d
  obtain ⟨k,l,E,i,j,u,⟨e⟩⟩ := mesh_of_planar h d
  let hk : NeZero k := ⟨by omega⟩
  exact ⟨k,l+2,hk,inferInstance,i,by omega,bothCorners u e⟩

def claim_44 : Prop :=
  ∀ (X : Type) [CompleteLattice X], sInf (∅ : Set X) = ⊤ ∧ sSup (univ : Set X) = ⊤ ∧
    sSup (∅ : Set X) = ⊥ ∧ sInf (univ : Set X) = ⊥

theorem prove_claim_44 : claim_44 := fun _ _ => ⟨sInf_empty,sSup_univ,sSup_empty,sInf_univ⟩

def claim_45 : Prop :=
  ∀ (L : Type) [Lattice L] [OrderBot L] [IsAtomistic L] (x : L),
    IsLUB {a : L | IsAtom a ∧ a ≤ x} x

theorem prove_claim_45 : claim_45 := by
  intro L _ _ _ x
  obtain ⟨S,u,c⟩ := IsAtomistic.isLUB_atoms x
  exact ⟨fun _ a => a.2,fun _ h => u.2 (fun a e => h (show a ∈ {b | IsAtom b ∧ b ≤ x} from
    ⟨c a e,u.1 e⟩))⟩

def claim_46 : Prop := ∀ (X : Type) [Order.Frame X], hasLC X ∧ hasP X

theorem prove_claim_46 : claim_46 := by
  intro X _
  have h : hasLC X := by
    refine ⟨_,meetTN _,?_⟩
    intro a S _
    rw [sSup_image]
    exact inf_sSup_eq
  exact ⟨h,lcP h⟩

def claim_47 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X] [IsAtomistic X],
    ¬boolean X → ∃ a b : X, a ⊔ b = ⊤ ∧ ∃ c : X, IsAtom c ∧ ¬c ≤ a ∧ ¬c ≤ b

theorem refute_claim_47 : ¬ claim_47 := by
  intro h
  obtain ⟨a,b,e,c,hc,i,j⟩ := h Twelve twelve_breaks.2.2
  have p : c ⊓ a = ⊥ := hc.2 _ (lt_of_le_of_ne inf_le_left (fun k => i (k.ge.trans inf_le_right)))
  have q : c ⊓ b = ⊥ := hc.2 _ (lt_of_le_of_ne inf_le_left (fun k => j (k.ge.trans inf_le_right)))
  have m := twelveOne a b e c
  rw [p,q,sup_bot_eq] at m
  exact hc.1 m

def claim_48 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
    oneDist L ∧ ¬distributive L

theorem prove_claim_48 : claim_48 := ⟨Twelve,inferInstance,inferInstance,inferInstance,twelveOne,twelveNonDist⟩

theorem emptyCut : isCut (∅ : Set (Board k l)) := ⟨notMem_empty _,by simp⟩

def claim_49 : Prop :=
  ∀ (k l : ℕ) [NeZero k] [NeZero l], 2 ≤ k → 2 ≤ l →
    let h := emptyCut (k:=k) (l:=l)
    let x : Rem h := ⟨(⊤,⊥),notMem_empty _⟩
    straight (gridPos h) ∧ boundary (gridPos h) false (leftRim h) ∧ x ∈ leftRim h ∧ doubleIrr x

theorem prove_claim_49 : claim_49 := by
  intro k l _ _ _ _ h x
  have q : outermost x := fun y e =>
    remEq y x (le_antisymm le_top e.1) (le_antisymm e.2 bot_le)
  exact ⟨gridStraight h,rimBoundary h,outer_rim q,outer_double q⟩

theorem layerCov (d : Layered C H U) (i j : Fin N) (a : C.le i j) (b : H i + 1 = H j) :
    (⟨i⟩ : Dot C) ⋖ ⟨j⟩ := by
  refine ⟨lt_of_le_of_ne a ?_,?_⟩
  · intro e
    have t : i = j := congrArg Dot.id e
    subst j
    omega
  · intro z u v
    have l' : H i < H z.id := d.rise u
    have r' : H z.id < H j := d.rise v
    omega

theorem betweenDots (i j v : Fin N) (a : H i = H j) (b : H i = H v)
    (l' : U j < U i) (r' : U i < U v) :
    ∀ s, ¬endpointOutside (placed C H U) s ⟨i⟩ := by
  have f (t : Fin N) (m : H i = H t) :
      segment (placed C H U) ⟨t⟩ ⟨t⟩ ((placed C H U).ht ⟨i⟩) ((placed C H U).hor ⟨t⟩) := by
    change segment _ _ _ (↑(H i)) _
    rw [m]
    exact pointSegment _ _
  rintro (_|_) h
  · have g := h _ _ _ (f j a)
    change (U i : ℝ) ≤ U j at g
    exact l'.not_ge (by exact_mod_cast g)
  · have g := h _ _ _ (f v b)
    change (U v : ℝ) ≤ U i at g
    exact r'.not_ge (by exact_mod_cast g)

def lift3 : Fin 10 → Fin 13 := ![0,1,2,3,4,5,6,7,8,12]

def insert3 (x : Dot fig3) : Dot fig3plus := ⟨lift3 x.id⟩

def claim_50 : Prop :=
  let p := placed fig3plus fig3plusH fig3plusU
  straight p ∧ eye p ⟨9⟩ ∧ eye p ⟨10⟩ ∧ eye p ⟨11⟩ ∧
  fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨9⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ ∧
  fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨10⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ ∧
  fiveCovers (L:=Dot fig3plus) ⟨5⟩ ⟨11⟩ ⟨7⟩ ⟨8⟩ ⟨12⟩ ∧
  (∀ x y, insert3 x ≤ insert3 y ↔ x ≤ y) ∧
  (∀ x : Dot fig3plus, x ∈ range insert3 ↔ x.id ≠ 9 ∧ x.id ≠ 10 ∧ x.id ≠ 11)

theorem prove_claim_50 : claim_50 := by
  have cov := layerCov fig3plusNice
  have u : fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨9⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ :=
    ⟨cov 0 9 rfl rfl,cov 0 1 rfl rfl,cov 0 2 rfl rfl,cov 9 4 rfl rfl,cov 1 4 rfl rfl,
      cov 2 4 rfl rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have v : fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨10⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ :=
    ⟨cov 0 10 rfl rfl,cov 0 1 rfl rfl,cov 0 2 rfl rfl,cov 10 4 rfl rfl,cov 1 4 rfl rfl,
      cov 2 4 rfl rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have w : fiveCovers (L:=Dot fig3plus) ⟨5⟩ ⟨11⟩ ⟨7⟩ ⟨8⟩ ⟨12⟩ :=
    ⟨cov 5 11 rfl rfl,cov 5 7 rfl rfl,cov 5 8 rfl rfl,cov 11 12 rfl rfl,cov 7 12 rfl rfl,
      cov 8 12 rfl rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have d := betweenDots (C:=fig3plus) (H:=fig3plusH) (U:=fig3plusU)
  have q : ∀ i j, fig3plus.le (lift3 i) (lift3 j) ↔ fig3.le i j := by decide +kernel
  have z : ∀ i, (∃ k, lift3 k = i) ↔ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by decide +kernel
  refine ⟨fig3plusNice.draws,
    ⟨(biChart _ _).mpr (by decide +kernel),d 9 1 2 rfl rfl (by decide +kernel) (by decide +kernel),_,_,_,_,u⟩,
    ⟨(biChart _ _).mpr (by decide +kernel),d 10 1 2 rfl rfl (by decide +kernel) (by decide +kernel),_,_,_,_,v⟩,
    ⟨(biChart _ _).mpr (by decide +kernel),d 11 7 8 rfl rfl (by decide +kernel) (by decide +kernel),_,_,_,_,w⟩,
    u,v,w,fun x y => q x.id y.id,?_⟩
  intro x
  rw [← z]
  exact ⟨fun ⟨a,h⟩ => ⟨a.id,congrArg Dot.id h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,dot_inj h⟩⟩

end Audit.A4693
