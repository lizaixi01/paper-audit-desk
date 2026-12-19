import Mathlib
import Audit.A3422

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8482

open Audit.A3422 Finset
open scoped FirstOrder Classical

-- arXiv 1012.2381v4, Proposition 10. A finite proof using order
-- rigidity, homogeneity, and one application of the Ramsey property.
variable {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
  (hrel : ∀ r, IsEmpty (L.Functions r)) {n : ℕ} (c : Fin n → M)

noncomputable def moveSet (g : M ≃[L] M) (A : Finset M) : Finset M := A.image g

lemma moveBack (g : M ≃[L] M) (A : Finset M) :
    moveSet g.symm (moveSet g A) = A := by
  ext x
  simp [moveSet]

lemma moveComp (g h : M ≃[L] M) (A : Finset M) :
    moveSet (g.comp h) A = moveSet g (moveSet h A) := by
  rw [moveSet,moveSet,moveSet,image_image]
  rfl

lemma moveMono (g : M ≃[L] M) {A B : Finset M} (le : A ⊆ B) :
    moveSet g A ⊆ moveSet g B := image_subset_image le

noncomputable def restrictG {A B : Finset M} (g : M ≃[L] M) (eq : moveSet g A = B) :
    relSubstructure hrel A ≃[L] relSubstructure hrel B where
  toEquiv :=
    { toFun := fun x => ⟨g x.val,show g x.val ∈ B from eq ▸ mem_image_of_mem g x.prop⟩
      invFun := fun y => ⟨g.symm y.val,by
        have u := mem_image_of_mem g.symm (show y.val ∈ B from y.prop)
        change g.symm y.val ∈ A
        change g.symm y.val ∈ moveSet g.symm B at u
        have q : moveSet g.symm B = A := by rw [←eq,moveBack]
        rwa [q] at u⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply _) }
  map_fun' := fun {r} t => (hrel r).elim t
  map_rel' := fun {r} R x => g.map_rel R (fun i => (x i).val)

include hrel in
lemma sameOnCopy (ord : IsOrdered L M) {A : Finset M} (g h : M ≃[L] M)
    (e : moveSet g A = moveSet h A) {x : M} (hx : x ∈ A) : g x = h x := by
  have u := ordered_iso_unique hrel ord A _ (restrictG hrel g e) (restrictG hrel h rfl)
  exact congrArg (fun f : relSubstructure hrel A ≃[L] relSubstructure hrel (moveSet h A) =>
    (f ⟨x,hx⟩).val) u

lemma extendIso (hom : IsHomogeneousC L (fun r _ => hrel r) M) {A B : Finset M}
    (e : relSubstructure hrel A ≃[L] relSubstructure hrel B) :
    ∃ g : M ≃[L] M, moveSet g A = B ∧ ∀ x : A, g x.val = (e x).val := by
  obtain ⟨g,hg⟩ := hom A B (fun f => (hrel 0).elim f) (fun f => (hrel 0).elim f) e
  refine ⟨g,?_,hg⟩
  ext y
  rw [moveSet,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [hg ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).prop
  · intro hy
    let z := e.symm ⟨y,hy⟩
    refine ⟨z.val,z.prop,(hg z).trans ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply _)

abbrev Marked (A : Finset M) : Prop :=
  @IsFinSubstructure (addConsts L n) M (addConstsStruct (L := L) c) A

abbrev FixedCopy (A B S : Finset M) (ha : Marked (L := L) c A) : Prop :=
  @IsCopyInC (addConsts L n) M (addConstsStruct (L := L) c) (addConsts_hfn hrel n) A B S ha

include hrel in
lemma markedIff {A : Finset M} : Marked (L := L) c A ↔ ∀ i, c i ∈ A := by
  constructor
  · exact fun h i => h (Sum.inr i)
  · intro h f
    rcases f with u|i
    · exact (hrel 0).elim u
    · exact h i

lemma fixedBy {A B S : Finset M} (hA : Marked (L := L) c A)
    (g : M ≃[L] M) (fix : ∀ i, g (c i) = c i) (move : moveSet g A = B)
    (sub : B ⊆ S) : FixedCopy hrel c A B S hA := by
  let : (addConsts L n).Structure M := addConstsStruct c
  have hB : Marked (L := L) c B := by
    refine (markedIff hrel c).mpr ?_
    intro i
    rw [←move,←fix i]
    exact mem_image_of_mem g ((markedIff hrel c).mp hA i)
  refine ⟨sub,hB,⟨{
    toEquiv := (restrictG hrel g move).toEquiv
    map_fun' := ?_
    map_rel' := fun {k} R x => g.map_rel R (fun i => (x i).val) }⟩⟩
  intro k f x
  cases k with
  | zero =>
    rcases f with u|i
    · exact (hrel 0).elim u
    · exact Subtype.ext (fix i)
  | succ k => exact (hrel (k+1)).elim f

lemma fixedLift (hom : IsHomogeneousC L (fun r _ => hrel r) M)
    {A B S : Finset M} {hA : Marked (L := L) c A}
    (h : FixedCopy hrel c A B S hA) :
    ∃ g : M ≃[L] M, moveSet g A = B ∧ ∀ i, g (c i) = c i := by
  let : (addConsts L n).Structure M := addConstsStruct c
  obtain ⟨_,hB,⟨e⟩⟩ := h
  let e₀ : relSubstructure hrel A ≃[L] relSubstructure hrel B :=
    { toEquiv := e.toEquiv
      map_fun' := fun {r} t => (hrel r).elim t
      map_rel' := fun {r} R x => e.map_rel' R x }
  obtain ⟨g,hg,equal⟩ := extendIso hrel hom e₀
  refine ⟨g,hg,fun i => (equal ⟨c i,(markedIff hrel c).mp hA i⟩).trans ?_⟩
  exact congrArg Subtype.val (e.map_fun' (n := 0) (Sum.inr i)
      (Fin.elim0 : Fin 0 → constSubstructure (addConsts_hfn hrel n) A hA))

-- One correction for each possible placement of the marked tuple.
-- Its dependence on the tuple alone ensures consistency on overlaps.
noncomputable def backTo (v : Fin n → M) : M ≃[L] M :=
  if h : ∃ g : M ≃[L] M, ∀ i, g (v i) = c i then h.choose
  else FirstOrder.Language.Equiv.refl _ _

noncomputable def correction (g : M ≃[L] M) := backTo (L := L) c (fun i => g (c i))

lemma corrects (g : M ≃[L] M) (i : Fin n) : correction c g (g (c i)) = c i := by
  have h : ∃ q : M ≃[L] M, ∀ i, q (g (c i)) = c i :=
    ⟨g.symm,fun _ => g.symm_apply_apply _⟩
  unfold correction backTo
  rw [dite_eq_left h]
  exact h.choose_spec i

include hrel in
lemma correctionUnique {A : Finset M} (ord : IsOrdered L M) (hA : Marked (L := L) c A)
    (g q : M ≃[L] M) (h : moveSet g A = moveSet q A) :
    correction c g = correction c q := by
  apply congrArg (backTo (L := L) c)
  exact funext fun i => sameOnCopy hrel ord g q h ((markedIff hrel c).mp hA i)

-- Enlarge the original Ramsey witness by finitely many corrected images.
noncomputable def reservoir (S : Finset M) : Finset M :=
  univ.image c ∪ (univ : Finset (Fin n → S)).biUnion (fun v =>
    moveSet (backTo (L := L) c (fun i => (v i).val)) S)

lemma contained {A S : Finset M} (g : M ≃[L] M) (hA : Marked (L := L) c A)
    (sub : moveSet g A ⊆ S) :
    moveSet (correction c g) (moveSet g A) ⊆ reservoir (L := L) c S := by
  let v : Fin n → S := fun i => ⟨g (c i),sub (mem_image_of_mem g (hA (Sum.inr i)))⟩
  intro y hy
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨v,mem_univ _,moveMono (correction c g) sub hy⟩))

lemma correctedCopy {A X S : Finset M} (g : M ≃[L] M) (hA : Marked (L := L) c A)
    (move : moveSet g A = X) (sub : X ⊆ S) :
    FixedCopy hrel c A (moveSet (correction c g) X) (reservoir (L := L) c S) hA := by
  subst X
  exact fixedBy hrel c hA ((correction c g).comp g) (corrects c g)
    (moveComp _ _ _) (contained c g hA sub)

-- The color of an ordinary copy is the color after correction.
-- Order rigidity makes this independent of the extending automorphism.
lemma transferRamsey (ord : IsOrdered L M) (hom : IsHomogeneousC L (fun r _ => hrel r) M)
    (ram : IsRamsey L hrel M) :
    @IsRamseyC (addConsts L n) (addConsts_hfn hrel n) M (addConstsStruct (L := L) c) := by
  intro k hk H P hH hP
  obtain ⟨S,hS⟩ := ram k hk H P
  let U := reservoir (L := L) c S
  have mc : Marked (L := L) c U := (markedIff hrel c).mpr fun i =>
    mem_union.mpr (Or.inl (mem_image_of_mem c (mem_univ i)))
  refine ⟨U,mc,?_⟩
  intro χ
  let Orig := {X : Finset M // IsCopyIn hrel P X S}
  have moved (X : Orig) : ∃ g : M ≃[L] M, moveSet g P = X.val := by
    obtain ⟨g,e,_⟩ := extendIso hrel hom (Classical.choice X.property.2)
    exact ⟨g,e⟩
  choose g hg using moved
  let norm (X : Orig) : {Y : Finset M // FixedCopy hrel c P Y U hP} :=
    ⟨_,correctedCopy hrel c (g X) hP (hg X) X.property.1⟩
  obtain ⟨V,⟨sub,⟨e⟩⟩,t,ht⟩ := hS (fun X => χ (norm X))
  obtain ⟨q,hq,_⟩ := extendIso hrel hom e
  let R := correction c q
  refine ⟨moveSet R V,correctedCopy hrel c q hH hq sub,t,?_⟩
  intro Y hY
  obtain ⟨a,ha,fix⟩ := fixedLift hrel c hom Y.property
  let b := R.symm.comp a
  let Z := moveSet R.symm Y.val
  have mb : moveSet b P = Z := by rw [show b = R.symm.comp a from rfl,moveComp,ha]
  have le : Z ⊆ V := by
    have h := moveMono R.symm hY
    rwa [moveBack] at h
  let X : Orig := ⟨Z,le.trans sub,⟨restrictG hrel b mb⟩⟩
  have cor : correction c (g X) = R := by
    rw [correctionUnique hrel c ord hP (g X) b ((hg X).trans mb.symm)]
    apply congrArg (backTo (L := L) c)
    funext i
    change R.symm (a (c i)) = q (c i)
    rw [fix i]
    exact (congrArg R.symm (corrects c q i)).symm.trans (R.symm_apply_apply _)
  have idY : norm X = Y := by
    apply Subtype.ext
    change moveSet (correction c (g X)) Z = Y.val
    rw [cor]
    exact moveBack R.symm Y.val
  exact (congrArg χ idY.symm).trans (ht X le)

theorem prove_claim_6 : Audit.A3422.claim_6 := by
  intro K hr D _ ord hom ram m d
  refine ⟨?_,prove_claim_18 K hr D hom m d,transferRamsey hr d ord hom ram⟩
  obtain ⟨o,ho⟩ := ord
  exact ⟨o,ho⟩

open FirstOrder.Language
open Filter

-- Record equality and every relation on the same finite index set.
-- The signature is finite, so there are finitely many such records.
abbrev Diagram (K : FirstOrder.Language.{0,0}) (I : Type) :=
  (I → I → Prop) × ((R : Σ r, K.Relations r) → (Fin R.1 → I) → Prop)

def diagram (K : FirstOrder.Language.{0,0}) [K.Structure M] {I : Type} (a : I → M) :
    Diagram K I :=
  (fun i j => a i = a j,fun R u => Structure.RelMap R.2 (fun i => a (u i)))

lemma diagramFinite (fin : HasFiniteRelSignature L) (I : Type) [Finite I] :
    Finite (Diagram L I) := by
  have : Finite (Σ r, L.Relations r) := fin.2
  unfold Diagram
  infer_instance

lemma diagramOrbit (hom : IsHomogeneousC L (fun r _ => hrel r) M)
    {I : Type} [Fintype I] (a b : I → M) (eq : diagram L a = diagram L b) :
    ∃ g : M ≃[L] M, ∀ i, g (a i) = b i := by
  let A := univ.image a
  let B := univ.image b
  have e (i j : I) : a i = a j ↔ b i = b j :=
    Iff.of_eq (congrArg (fun t => t.1 i j) eq)
  have rel {r} (R : L.Relations r) (u : Fin r → I) :
      Structure.RelMap R (fun i => a (u i)) ↔ Structure.RelMap R (fun i => b (u i)) :=
    Iff.of_eq (congrArg (fun t => t.2 ⟨r,R⟩ u) eq)
  have src (x : relSubstructure hrel A) : ∃ i, a i = x.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp x.prop
    exact ⟨i,hi⟩
  choose p hp using src
  let u : relSubstructure hrel A → relSubstructure hrel B :=
    fun x => ⟨b (p x),mem_image_of_mem _ (mem_univ _)⟩
  have val (i : I) : (u ⟨a i,mem_image_of_mem a (mem_univ i)⟩).val = b i :=
    (e _ i).mp (hp _)
  have bij : Function.Bijective u := by
    constructor
    · intro x y h
      have ex : a (p x) = a (p y) := (e _ _).mpr (congrArg Subtype.val h)
      exact Subtype.ext ((hp x).symm.trans (ex.trans (hp y)))
    · intro y
      obtain ⟨i,_,hi⟩ := mem_image.mp y.prop
      exact ⟨⟨a i,mem_image_of_mem a (mem_univ i)⟩,Subtype.ext ((val i).trans hi)⟩
  let iso : relSubstructure hrel A ≃[L] relSubstructure hrel B :=
    { toEquiv := Equiv.ofBijective u bij
      map_fun' := fun {r} t => (hrel r).elim t
      map_rel' := fun {r} R x => by
        have z := rel R (fun i => p (x i))
        simp only [hp] at z
        exact z.symm }
  obtain ⟨g,_,hg⟩ := extendIso hrel hom iso
  exact ⟨g,fun i => (hg ⟨a i,mem_image_of_mem _ (mem_univ _)⟩).trans (val i)⟩

lemma orbitType {r : ℕ} {a b : Fin r → M} (g : M ≃[L] M) (eg : ∀ i, g (a i) = b i) :
    tupleType L M a = tupleType L M b := by
  have eq : (g : M → M) ∘ a = b := funext eg
  subst b
  ext φ
  exact (StrongHomClass.realize_formula g φ).symm

-- Interpret the variables and the named constants as a single tuple.
lemma tupleAuto (hom : IsHomogeneousC L (fun r _ => hrel r) M) {r : ℕ}
    {a b : Fin r → M}
    (ht : let : (addConsts L n).Structure M := addConstsStruct c
          tupleType (addConsts L n) M a = tupleType (addConsts L n) M b) :
    ∃ g : M ≃[L] M, (∀ i, g (c i) = c i) ∧ ∀ j, g (a j) = b j := by
  let : (addConsts L n).Structure M := addConstsStruct c
  let t : Fin r ⊕ Fin n → (addConsts L n).Term (Fin r) :=
    Sum.elim Term.var (fun i => Term.func (l := 0) (Sum.inr i) Fin.elim0)
  let eval (x : Fin r → M) (i : Fin r ⊕ Fin n) := Term.realize x (t i)
  have allF (φ : (addConsts L n).Formula (Fin r)) : φ.Realize a ↔ φ.Realize b := by
    change φ ∈ tupleType (addConsts L n) M a ↔ φ ∈ tupleType (addConsts L n) M b
    rw [ht]
  have eq : diagram L (eval a) = diagram L (eval b) := by
    apply Prod.ext
    · funext i j
      apply propext
      have z := allF ((t i).equal (t j))
      rw [Formula.realize_equal,Formula.realize_equal] at z
      exact z
    · funext R u
      apply propext
      let R' : (addConsts L n).Relations R.1 := R.2
      have z := allF (R'.formula (fun i => t (u i)))
      rw [Formula.realize_rel,Formula.realize_rel] at z
      exact z
  obtain ⟨g,hg⟩ := diagramOrbit hrel hom _ _ eq
  exact ⟨g,fun i => hg (.inr i),fun j => hg (.inl j)⟩

lemma finiteStable {I C : Type} (U : Ultrafilter I) (f : I → C) [Finite C] :
    ∃ t, ∀ᶠ i in (U : Filter I), f i = t := by
  by_contra! h
  obtain ⟨i,hi⟩ := (eventually_all.mpr h).exists
  exact hi (f i) rfl

variable {D I : Type} (U : Ultrafilter I) (F : I → D → M)

-- On each finite set, use a single output automorphism, allowed to
-- depend on the finite set and the index of the approximation.
def consistent (K : FirstOrder.Language.{0,0}) [K.Structure M]
    (S : Finset D) (v : D → M) : Prop :=
  ∀ᶠ i in (U : Filter I), ∃ g : M ≃[K] M, ∀ x ∈ S, g (F i x) = v x

lemma enlarge (fin : HasFiniteRelSignature L)
    (hom : IsHomogeneousC L (fun r _ => fin.1 r) M)
    {S : Finset D} (T : Finset D) {v : D → M} (h : consistent U F L S v) :
    ∃ w, consistent U F L T w ∧ ∀ x ∈ S, w x = v x := by
  have : Finite (Diagram L T) := diagramFinite fin T
  let col (i : I) := diagram L (fun x : T => F i x.val)
  obtain ⟨t,ht⟩ := finiteStable U col
  obtain ⟨j,hj,g,hg⟩ := (ht.and h).exists
  refine ⟨fun x => g (F j x),ht.mono ?_,hg⟩
  intro i hi
  obtain ⟨a,ha⟩ := diagramOrbit fin.1 hom (fun x : T => F i x.val) (fun x => F j x.val)
    (hi.trans hj.symm)
  exact ⟨g.comp a,fun x hx => congrArg g (ha ⟨x,hx⟩)⟩

lemma diagonal [Countable D] (fin : HasFiniteRelSignature L)
    (hom : IsHomogeneousC L (fun r _ => fin.1 r) M)
    (E : Finset D) (f : D → M) (fixed : ∀ i, ∀ x ∈ E, F i x = f x) :
    ∃ g : D → M, (∀ x ∈ E, g x = f x) ∧ ∀ S, consistent U F L S g := by
  have base : consistent U F L E f := Eventually.of_forall fun i =>
    ⟨FirstOrder.Language.Equiv.refl _ _,fixed i⟩
  rcases isEmpty_or_nonempty D with h|h
  · exact ⟨f,fun _ _ => rfl,fun S => by rwa [Subsingleton.elim S E]⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat D
  choose idx hidx using hp
  let A (m : ℕ) := E ∪ (range m).image p
  have mono : Monotone A := fun _ _ hl => union_subset_union Subset.rfl
    (image_subset_image (range_mono hl))
  let V (m : ℕ) := {v : D → M // consistent U F L (A m) v}
  have step (m : ℕ) (v : V m) : ∃ w : V (m+1), ∀ x ∈ A m, w.val x = v.val x := by
    obtain ⟨w,hw,e⟩ := enlarge U F fin hom (A (m+1)) v.property
    exact ⟨⟨w,hw⟩,e⟩
  let v : ∀ m, V m := Nat.rec (motive := V) ⟨f,by simpa [A] using base⟩
    (fun m z => (step m z).choose)
  have agree {m n : ℕ} (le : m ≤ n) {x} (hx : x ∈ A m) :
      (v n).val x = (v m).val x := by
    induction n,le using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ((step j (v j)).choose_spec x (mono hj hx)).trans ih
  let g (x : D) := (v (idx x + 1)).val x
  have all (x : D) : x ∈ A (idx x + 1) :=
    mem_union_right _ (mem_image.mpr ⟨idx x,mem_range.mpr (by omega),hidx x⟩)
  refine ⟨g,fun x hx => agree (Nat.zero_le (idx x + 1)) (mem_union_left _ hx),?_⟩
  intro S
  obtain ⟨m,hm⟩ := (S.image idx).exists_nat_subset_range
  apply (v m).property.mono
  rintro i ⟨a,ha⟩
  refine ⟨a,fun x hx => ?_⟩
  have le : idx x + 1 ≤ m := mem_range.mp (hm (mem_image_of_mem _ hx))
  exact (ha _ (mono le (all x))).trans (agree le (all x))

variable {m : ℕ} {ns : Fin m → ℕ} (cs : ∀ i, Fin (ns i) → M)

abbrev Changes (K : FirstOrder.Language.{0,0}) (D : Type) [K.Structure D] (k : ℕ) :=
  Fin k → (D ≃[K] D)

def combine (q b : Changes L M m) : Changes L M m := fun i => (q i).comp (b i)
def applyAll (q : Changes L M m) (x : Fin m → M) := fun i => q i (x i)
def preservesNames (q : Changes L M m) := ∀ i j, q i (cs i j) = cs i j
noncomputable def adjusted (q : Changes L M m) : Changes L M m :=
  fun i => (correction (cs i) (q i)).comp (q i)

lemma adjustFix (q : Changes L M m) : preservesNames cs (adjusted cs q) :=
  fun i => corrects (cs i) (q i)

lemma adjustComp (q b : Changes L M m) (h : preservesNames cs b) (x : Fin m → M) :
    applyAll (adjusted cs (combine q b)) x =
      applyAll (adjusted cs q) (applyAll b x) := by
  funext i
  have e : correction (cs i) (combine q b i) = correction (cs i) (q i) := by
    apply congrArg (backTo (L := L) (cs i))
    funext j
    change q i (b i (cs i j)) = q i (cs i j)
    rw [h i j]
  exact congrArg (fun g : M ≃[L] M => g (q i (b i (x i)))) e

-- A single product Ramsey witness suffices for any finite set of changes.
lemma productThinning (hom : IsHomogeneousC L (fun r _ => hrel r) M)
    (ram : IsRamsey L hrel M) (A : Fin m → Finset M)
    (K : Finset (Changes L M m)) {C : Type} [Finite C] [Nonempty C]
    (χ : Changes L M m → C)
    (dep : ∀ q b, (∀ i, moveSet (q i) (A i) = moveSet (b i) (A i)) → χ q = χ b) :
    ∃ q, ∀ b ∈ K, χ q = χ (combine q b) := by
  let B (i : Fin m) := A i ∪ K.biUnion (fun b => moveSet (b i) (A i))
  let : Fintype C := Fintype.ofFinite _
  let co := Fintype.equivFin C
  obtain ⟨S,hS⟩ := ramsey_product_copies m (fun _ => L) (fun _ => hrel) (fun _ => M)
    (fun _ => ram) (Fintype.card C) (Fintype.card_pos) B A
  let Copies := ∀ i, {X : Finset M // IsCopyIn hrel (A i) X (S i)}
  have rep (Q : Copies) (i : Fin m) : ∃ g : M ≃[L] M, moveSet g (A i) = (Q i).val := by
    obtain ⟨g,hg,_⟩ := extendIso hrel hom (Classical.choice (Q i).property.2)
    exact ⟨g,hg⟩
  choose r hr using rep
  obtain ⟨V,copy,t,ht⟩ := hS (fun Q => co (χ (r Q)))
  have e (i : Fin m) : ∃ g : M ≃[L] M, moveSet g (B i) = V i := by
    obtain ⟨g,hg,_⟩ := extendIso hrel hom (Classical.choice (copy i).2)
    exact ⟨g,hg⟩
  choose q hq using e
  have mono (g : Changes L M m) (sub : ∀ i, moveSet (g i) (A i) ⊆ V i) :
      co (χ g) = t := by
    let Q : Copies := fun i => ⟨_,(sub i).trans (copy i).1,⟨restrictG hrel (g i) rfl⟩⟩
    rw [dep g (r Q) (fun i => (hr Q i).symm)]
    exact ht Q sub
  refine ⟨q,fun b hb => co.injective ?_⟩
  apply Eq.trans (mono q ?_) (mono (combine q b) ?_).symm
  · intro i
    rw [←hq]
    exact moveMono _ subset_union_left
  · intro i
    unfold combine
    rw [moveComp,←hq]
    exact moveMono _ (fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hx⟩))

variable (fin : HasFiniteRelSignature L) (ord : IsOrdered L M)
  (hom : IsHomogeneousC L (fun r _ => fin.1 r) M) (ram : IsRamsey L fin.1 M)
  (f : (Fin m → M) → M)

include fin ord hom ram in
lemma finiteApprox (S : Finset (Fin m → M)) (K : Finset (Changes L M m)) :
    ∃ q : Changes L M m, preservesNames cs q ∧
      ∀ b ∈ K, preservesNames cs b →
        ∃ a : M ≃[L] M, ∀ x ∈ S, a (f (applyAll q x)) = f (applyAll q (applyAll b x)) := by
  let A (i : Fin m) := univ.image (cs i) ∪ S.image (fun x => x i)
  let χ (q : Changes L M m) := diagram L (fun x : S => f (applyAll (adjusted cs q) x.val))
  have dep (q b : Changes L M m)
      (h : ∀ i, moveSet (q i) (A i) = moveSet (b i) (A i)) : χ q = χ b := by
    apply congrArg (diagram L)
    funext x
    apply congrArg f
    funext i
    have mark : Marked (L := L) (cs i) (A i) := (markedIff fin.1 _).mpr fun j =>
      mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    have e := correctionUnique fin.1 (cs i) ord mark (q i) (b i) (h i)
    have eq : q i (x.val i) = b i (x.val i) :=
      sameOnCopy fin.1 ord (q i) (b i) (h i) (mem_union_right _ (mem_image_of_mem _ x.prop))
    change correction (cs i) (q i) (q i (x.val i)) = correction (cs i) (b i) (b i (x.val i))
    rw [eq,e]
  have : Finite (Diagram L S) := diagramFinite fin S
  have : Nonempty (Diagram L S) := ⟨χ (fun _ => FirstOrder.Language.Equiv.refl _ _)⟩
  obtain ⟨q,hq⟩ := productThinning fin.1 hom ram A K χ dep
  refine ⟨adjusted cs q,adjustFix cs q,?_⟩
  intro b hb fix
  obtain ⟨a,ha⟩ := diagramOrbit fin.1 hom _ _ (hq b hb)
  refine ⟨a,fun x hx => ?_⟩
  exact (ha ⟨x,hx⟩).trans (congrArg f (adjustComp cs q b fix x))

noncomputable def namedSet := univ.image (fun j : ∀ i, Fin (ns i) => fun i => cs i (j i))

def Approximable (K : FirstOrder.Language.{0,0}) [K.Structure M] (g : (Fin m → M) → M) :=
  ∀ S : Finset (Fin m → M), ∃ (q : Changes K M m) (a : M ≃[K] M),
    ∀ x ∈ S, a (f (applyAll q x)) = g x

def Invariant (K : FirstOrder.Language.{0,0}) [K.Structure M] (g : (Fin m → M) → M) :=
  ∀ b : Changes K M m, preservesNames cs b → ∀ S : Finset (Fin m → M),
    ∃ a : M ≃[K] M, ∀ x ∈ S, a (g x) = g (applyAll b x)

-- Take the limit of finite approximations up to output automorphisms.
include fin ord hom ram in
lemma limitApprox [Countable M] :
    ∃ g : (Fin m → M) → M,
      (∀ j : ∀ i, Fin (ns i), g (fun i => cs i (j i)) = f (fun i => cs i (j i))) ∧
      Approximable f L g ∧ Invariant cs L g := by
  let Ix := Finset (Fin m → M) × Finset (Changes L M m)
  let W := Ultrafilter.of (atTop : Filter Ix)
  choose q hq hpair using fun p : Ix => finiteApprox cs fin ord hom ram f p.1 p.2
  let u (p : Ix) (x : Fin m → M) := f (applyAll (q p) x)
  have fixed (p : Ix) : ∀ x ∈ namedSet cs, u p x = f x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact congrArg f (funext fun i => hq p i (j i))
  obtain ⟨g,fix,lim⟩ := diagonal W u fin hom (namedSet cs) f fixed
  refine ⟨g,fun j => fix _ (mem_image_of_mem _ (mem_univ j)),?_,?_⟩
  · intro S
    obtain ⟨p,a,h⟩ := (lim S).exists
    exact ⟨q p,a,h⟩
  intro b pres S
  have large : ∀ᶠ p in (W : Filter Ix), (S,{b}) ≤ p :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨p,⟨le,mem⟩,⟨a,ha⟩,d,hd⟩ :=
    (large.and ((lim S).and (lim (S.image (applyAll b))))).exists
  obtain ⟨j,hj⟩ := hpair p b (mem (mem_singleton_self _)) pres
  refine ⟨d.comp (j.comp a.symm),?_⟩
  intro x hx
  change d (j (a.symm (g x))) = g _
  rw [← ha x hx,a.symm_apply_apply]
  exact (congrArg d (hj x (le hx))).trans (hd _ (mem_image_of_mem _ hx))

lemma canonicalProd (g : (Fin m → M) → M) (inv : Invariant cs L g)
    (hom0 : IsHomogeneousC L (fun r _ => hrel r) M) :
    let : ∀ i : Fin m, (addConsts L (ns i)).Structure M := fun i => addConstsStruct (cs i)
    IsCanonicalProd (fun i => addConsts L (ns i)) (fun _ => M) L M g := by
  intro _ r _ x y e
  choose b pres sends using fun i => tupleAuto hrel (cs i) hom0 (e i)
  obtain ⟨a,ha⟩ := inv b pres (univ.image x)
  apply orbitType a
  intro j
  exact (ha _ (mem_image_of_mem _ (mem_univ j))).trans
    (congrArg g (funext fun i => sends i j))

lemma inClone (hm : 1 ≤ m) (g : (Fin m → M) → M) (app : Approximable f L g) :
    g ∈ closedCloneGen (withAut L hm f) m hm := by
  intro C hC sub
  apply hC.2 m hm g
  intro S
  obtain ⟨q,a,e⟩ := app S
  refine ⟨_,?_,e⟩
  have base : f ∈ C m hm := sub m hm (Or.inl ⟨rfl,rfl⟩)
  have aut (b : M ≃[L] M) : (fun x : Fin 1 → M => b (x 0)) ∈ C 1 le_rfl :=
    sub 1 le_rfl (Or.inr ⟨rfl,b,rfl⟩)
  have coord (i : Fin m) : (fun x : Fin m → M => q i (x i)) ∈ C m hm :=
    hC.1.2 1 le_rfl m hm _ (fun _ x => x i) (aut (q i)) (fun _ => hC.1.1 m hm i)
  have mid : (fun x => f (applyAll q x)) ∈ C m hm :=
    hC.1.2 m hm m hm _ (fun i x => q i (x i)) base coord
  exact hC.1.2 1 le_rfl m hm _ (fun _ x => f (applyAll q x)) (aut a) (fun _ => mid)

theorem prove_claim_10 : Audit.A3422.claim_10 := by
  intro K fin D _ _ ord hom ram m hm f ns cs
  obtain ⟨g,fix,app,inv⟩ := limitApprox cs fin ord hom ram f
  exact ⟨g,inClone f hm g app,canonicalProd fin.1 cs g inv hom,fix⟩

include fin ord hom ram in
lemma unaryCanon [Countable M] (φ : M → M) :
    ∃ g : M → M, g ∈ closedMonoidGen ({φ} ∪ AutSet L M) ∧
      (∀ i, g (c i) = φ (c i)) ∧
      (let : (addConsts L n).Structure M := addConstsStruct c
       IsCanonical (addConsts L n) L g) := by
  let wrap (x : M) : Fin 1 → M := fun _ => x
  let input (x : Fin 1 → M) := φ (x 0)
  obtain ⟨G,fix,app,inv⟩ :=
    limitApprox (m := 1) (ns := fun _ => n) (fun _ => c) fin ord hom ram input
  let g := G ∘ wrap
  refine ⟨g,?_,fun i => fix (fun _ => i),?_⟩
  · intro N hN sub
    apply hN.2.2 g
    intro S
    obtain ⟨q,a,e⟩ := app (S.image wrap)
    have aut (b : M ≃[L] M) : (b : M → M) ∈ N := sub (Or.inr ⟨b,rfl⟩)
    have base : φ ∈ N := sub (Or.inl rfl)
    exact ⟨_,hN.2.1 _ (aut a) _ (hN.2.1 _ base _ (aut (q 0))),
      fun x hx => e _ (mem_image_of_mem _ hx)⟩
  · intro _ r _ x y _ _ e
    obtain ⟨b,pres,sends⟩ := tupleAuto fin.1 c hom e
    obtain ⟨a,ha⟩ := inv (fun _ => b) (fun _ => pres) (univ.image (wrap ∘ x))
    apply orbitType a
    intro j
    have h : a (g (x j)) = g (b (x j)) := ha _ (mem_image_of_mem _ (mem_univ j))
    rw [h,sends]

theorem prove_claim_7 : Audit.A3422.claim_7 := by
  intro K fin D _ _ ord hom ram φ n c
  exact unaryCanon c fin ord hom ram φ

lemma boundedRel {K : FirstOrder.Language.{0,0}} (hf : HasFiniteRelSignature K)
    {r : ℕ} (R : K.Relations r) : r ≤ maxRelArity K := by
  have : Finite (Σ j, K.Relations j) := hf.2
  have f : {j | Nonempty (K.Relations j)}.Finite := by
    apply (Set.finite_range (fun x : Σ j, K.Relations j => x.1)).subset
    rintro j ⟨u⟩
    exact ⟨⟨j,u⟩,rfl⟩
  exact le_csSup f.bddAbove (show Nonempty (K.Relations r) from ⟨R⟩)

lemma endOfAuto {K : FirstOrder.Language.{0,0}} [K.Structure M] (red : IsReduct K L M)
    (a : M ≃[L] M) : (a : M → M) ∈ EndSet K M := by
  intro r R x hx
  obtain ⟨φ,hφ⟩ := red R
  exact (hφ _).mpr ((StrongHomClass.realize_formula a φ).mpr ((hφ _).mp hx))

theorem prove_claim_8 : Audit.A3422.claim_8 := by
  intro K L fK fL D _ _ _ red ord hom ram N minimal
  obtain ⟨q,hq,hno⟩ := Set.exists_of_ssubset minimal.2.2.1
  change ¬∀ {r : ℕ} (R : K.Relations r) (t : Fin r → D),
      Structure.RelMap R t → Structure.RelMap R (fun i => q (t i)) at hno
  push Not at hno
  obtain ⟨r,R,t,ok,bad⟩ := hno
  have pos : 0 < r := by
    by_contra! e
    have eq : (fun i => q (t i)) = t := by
      funext i
      exact (Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt e)).elim
    exact bad (eq.symm ▸ ok)
  let c (i : Fin (maxRelArity K)) := if h : i.val < r then t ⟨i.val,h⟩ else t ⟨0,pos⟩
  obtain ⟨g,hg,fix,can⟩ := unaryCanon c fL ord hom ram q
  have sub : EndSet K D ⊆ N := minimal.2.2.1.1
  have mem : g ∈ N := by
    apply hg N minimal.2.1
    rintro u (h|⟨a,rfl⟩)
    · exact (show u = q from h).symm ▸ hq
    · exact sub (endOfAuto red a)
  have outside : g ∉ EndSet K D := by
    intro e
    apply bad
    have eq : (fun i => q (t i)) = (fun i => g (t i)) := by
      funext i
      simpa [c,i.isLt] using (fix (i.castLE (boundedRel fK R))).symm
    rw [eq]
    exact e R _ ok
  refine ⟨c,g,can,?_⟩
  let T := closedMonoidGen (EndSet K D ∪ {g})
  have closed : IsClosedMonoid T := by
    refine ⟨fun B hB _ => hB.1,fun u hu v hv B hB s =>
      hB.2.1 _ (hu B hB s) _ (hv B hB s),?_⟩
    intro w hw B hB s
    apply hB.2.2 w
    intro F
    obtain ⟨u,hu,h⟩ := hw F
    exact ⟨u,hu B hB s,h⟩
  have inc : EndSet K D ⊂ T := ⟨fun u hu _ _ s => s (Or.inl hu),
    fun h => outside (h (show g ∈ T from fun _ _ s => s (Or.inr rfl)))⟩
  exact (minimal.2.2.2 T closed inc fun u hu =>
    hu N minimal.2.1 (Set.union_subset sub (Set.singleton_subset_iff.mpr mem))).symm

end Sub.S8482
