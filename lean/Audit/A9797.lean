import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9797

open Set
open scoped Classical

variable {L : Type} [Lattice L]

abbrev Bin (L : Type) := L → L → L

def pseudo {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, T ⊥ x = ⊥) ∧ (∀ x, Monotone (T x)) ∧ ∀ x y, T x y = T y x

def tnorm {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, Monotone (T x)) ∧ (∀ x y, T x y = T y x) ∧
    ∀ x y z, T (T x y) z = T x (T y z)

def joins (T : Bin L) := ∀ x y z, T x (y ⊔ z) = T x y ⊔ T x z

def leftC {X : Type} [CompleteLattice X] (T : Bin X) :=
  ∀ x (S : Set X), S.Nonempty → T x (sSup S) = sSup (T x '' S)

def hasLC (X : Type) [CompleteLattice X] := ∃ T : Bin X, tnorm T ∧ leftC T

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

def oneDist (L : Type) [Lattice L] [OrderTop L] :=
  ∀ a b : L, a ⊔ b = ⊤ → ∀ c : L, c = (c ⊓ a) ⊔ (c ⊓ b)
def distributive (L : Type) [Lattice L] :=
  ∀ x a b : L, x ⊓ (a ⊔ b) = (x ⊓ a) ⊔ (x ⊓ b)

-- The two disjoint input copies are identified only at the glued endpoint.
-- Each interval is nontrivial by the paper-wide convention in Section 2.
def claim_1 : Prop :=
  ∀ (X : Type) [CompleteLattice X] [Nontrivial X] (b : X), ⊥ < b → b < ⊤ → seam b →
    ∀ (D : Bin (Iic b)) (U : Bin (Ici b)), tnorm D → tnorm U →
    tnorm (combine D U) ∧
    (∀ (x y : Iic b), combine D U x.val y.val = (D x y).val) ∧
    (∀ (x y : Ici b), combine D U x.val y.val = (U x y).val) ∧
    (∀ (x : Iic b) (y : Ici b), combine D U x.val y.val = x.val ⊓ y.val) ∧
    (leftC (combine D U) ↔ leftC D ∧ leftC U)

theorem prove_claim_1 : claim_1 := fun _ _ _ _ _ _ h _ _ d u =>
  ⟨combined h d u,glue_lower d u,glue_upper _ _,glue_cross d u h,glueLC h d u⟩

def claim_2 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W] [Nontrivial X] [Nontrivial Y] [Nontrivial W]
    (i : X → W) (j : Y → W), sumModel false i j → hasLC X → hasLC Y → hasLC W

theorem prove_claim_2 : claim_2 := by
  intro X Y W _ _ _ _ _ _ i j h d u
  obtain ⟨s,⟨e⟩,_,t⟩ := model_parts h
  obtain ⟨p⟩ := t rfl
  exact internalGlued _ _ s (d.iso p) (u.iso e)

def claim_3 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W] [Nontrivial X] [Nontrivial Y] [Nontrivial W]
    (i : X → W) (j : Y → W), sumModel true i j → (hasLC W ↔ hasLC Y)

theorem prove_claim_3 : claim_3 := by
  intro X Y W _ _ _ _ _ _ i j h
  obtain ⟨_,⟨e⟩,t,_⟩ := model_parts h
  exact (internalOrdinal _ _ (t rfl)).trans ⟨hasLC.iso e.symm,hasLC.iso e⟩

def claim_4 : Prop :=
  ∀ (X Y : Type) [CompleteLattice X] [CompleteLattice Y] [Nontrivial X] [Nontrivial Y] (k : Bool),
    sumModel k (inL (Y:=Y) k) (inR (X:=X) k) ∧
    ∀ (Z : Type) [PartialOrder Z] (i : X → Z) (j : Y → Z), sumModel k i j → completeOrder Z

theorem prove_claim_4 : claim_4 :=
  fun X Y _ _ _ _ k => ⟨sum_model k X Y, fun _ _ _ _ => sum_complete⟩

theorem regroup {i : X → W} {j : Y → W} (h : sumModel true i j) :
    sumModel false (fun x : Iic (j ⊥) => x.val) j := by
  obtain ⟨_,c,d,_,v⟩ := h
  refine ⟨fun _ _ => Iff.rfl,c,fun x y => x.property.trans ((c _ _).mpr bot_le),?_,?_⟩
  · intro y x
    constructor
    · intro l
      have w : y = ⊥ := le_bot_iff.mp ((c _ _).mp (l.trans x.property))
      exact ⟨rfl,w,Subtype.ext (le_antisymm x.property (w ▸ l))⟩
    · rintro ⟨_,rfl,rfl⟩
      exact le_rfl
  · intro z
    rcases v z with ⟨x,rfl⟩ | t
    · exact Or.inl ⟨⟨i x,d x ⊥⟩,rfl⟩
    exact Or.inr t

def claim_5 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W]
    [Nontrivial X] [Nontrivial Y] [Nontrivial W] (i : X → W) (j : Y → W),
    sumModel true i j →
    let b := j ⊥
    sumModel false (fun x : Iic b => x.val) j ∧ (⊤ : Iic b).val = j ⊥ ∧
    completeJ (⊤ : Iic b) ∧ J (⊤ : Iic b) ∧ (∀ q : Iic b, J q → J q.val) ∧
    tnorm (weakT (L:=Iic b)) ∧ (∀ V : Bin (Iic b), tnorm V → ∀ x y, weakT x y ≤ V x y) ∧
    leftC (weakT (L:=Iic b))

theorem prove_claim_5 : claim_5 := by
  intro X Y W _ _ _ _ _ _ i j h
  have t := gap_completeJ (((model_parts h).2.2.1 rfl).2)
  refine ⟨regroup h,rfl,t,?_,inheritJ,weak_tnorm _,weakest,weak_lc t⟩
  intro x y e
  simpa [eq_comm (a:=(⊤ : Iic (j ⊥)))] using t {x,y} (by simpa)

theorem upperIso {i : X → W} {j : Y → W} (h : sumModel true i j) :
    ∃ f : Y ≃o Ici (j ⊥), ∀ y, (f y).val = j y := by
  obtain ⟨_,c,d,_,g⟩ := h
  let f : Y → Ici (j ⊥) := fun y => ⟨j y,(c _ _).mpr bot_le⟩
  have s : Function.Surjective f := by
    rintro ⟨z,hz⟩
    rcases g z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨⊥,Subtype.ext (le_antisymm hz (d _ _))⟩
    · exact ⟨y,rfl⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f c) s,fun _ => rfl⟩

def claim_6 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W]
    [Nontrivial X] [Nontrivial Y] [Nontrivial W] (i : X → W) (j : Y → W),
    sumModel true i j → ∀ T : Bin W, tnorm T → leftC T →
    ∃ V : Bin Y, tnorm V ∧ leftC V ∧ ∀ x y,
      ((∃ a, T (j x) (j y) = i a) → V x y = ⊥) ∧
      ((∃ b, T (j x) (j y) = j b) → j (V x y) = T (j x) (j y))

theorem prove_claim_6 : claim_6 := by
  intro X Y W _ _ _ _ _ _ i j h T t l
  obtain ⟨e,k⟩ := upperIso h
  have b := (model_parts h).1
  let F := cutT (j ⊥) T
  have a : tnorm F := cut_t b t
  have c : leftC F := quotientLC (fun x => ⟨_,up_val x⟩) (up_sup (j ⊥)) (cut_hom b t) l
  let V : Bin Y := fun x y => e.symm (F (e x) (e y))
  have hom (x y : Ici (j ⊥)) : e.symm (F x y) = V (e.symm x) (e.symm y) := by simp [V]
  refine ⟨V,⟨?_,?_,?_,?_⟩,quotientLC e.symm.surjective (isoSup e.symm) hom c,?_⟩
  · simp [V,a.1]
  · intro x y z hy
    exact e.symm.monotone (a.2.1 _ (e.monotone hy))
  · intro x y
    exact congrArg e.symm (a.2.2.1 _ _)
  · simp [V,a.2.2.2]
  · intro x y
    have w : e (V x y) = up (j ⊥) (T (j x) (j y)) := by
      simp [V,F,cutT,k]
    constructor
    · rintro ⟨z,r⟩
      apply e.injective
      rw [w,r,up_lo (h.2.2.1 z ⊥),map_bot]
    · rintro ⟨z,r⟩
      rw [← k (V x y),w,r,up_at ((h.2.1 ⊥ z).mpr bot_le)]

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

theorem model_one [Nontrivial Y] {k : Bool} {i : X → W} {j : Y → W} (h : sumModel k i j) :
    oneDist W ↔ oneDist Y := by
  obtain ⟨s,⟨e⟩,_⟩ := model_parts h
  have ne : j ⊥ ≠ ⊤ := by
    intro v
    exact (bot_lt_top (α:=Y)).not_ge ((h.2.1 ⊤ ⊥).mp (by rw [v];exact le_top))
  exact (distSeam s ne).trans ⟨oneDist.iso e.symm,oneDist.iso e⟩

def claim_7 : Prop :=
  ∀ (X Y W : Type) [CompleteLattice X] [CompleteLattice Y] [CompleteLattice W]
    [Nontrivial X] [Nontrivial Y] [Nontrivial W] (i : X → W) (j : Y → W),
    sumModel false i j → (oneDist W ↔ oneDist Y)

theorem prove_claim_7 : claim_7 := by
  intro X Y W _ _ _ _ _ _ i j s
  exact model_one s

end Audit.A9797
