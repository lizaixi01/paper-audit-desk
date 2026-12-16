import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5571

open Set

class GQ (Q : Type) extends CompleteLattice Q, Monoid Q where
  lr : Q → Q → Q
  rr : Q → Q → Q
  lgc : ∀ a b c : Q, a * b ≤ c ↔ a ≤ lr c b
  rgc : ∀ a b c : Q, a * b ≤ c ↔ b ≤ rr a c

open GQ

variable {Q : Type} [GQ Q] {X Y Z W I J : Type}
variable {a b c : Q}

def IsCommG (Q : Type) [GQ Q] := ∀ a b : Q, a * b = b * a

theorem gcL (x : Q) : GaloisConnection (fun r : Q => r * x) (fun v => lr v x) :=
  fun _ _ => lgc .. 

theorem gcR (x : Q) : GaloisConnection (fun r : Q => x * r) (rr x) :=
  fun _ _ => rgc ..

theorem gmr (x : Q) (h : a ≤ b) : x * a ≤ x * b := (gcR x).monotone_l h

theorem gml (x : Q) (h : a ≤ b) : a * x ≤ b * x := (gcL x).monotone_l h

theorem gll (x y : Q) : lr x y * y ≤ x := (lgc ..).mpr le_rfl

theorem grr (x y : Q) : x * rr x y ≤ y := (rgc ..).mpr le_rfl

theorem gsi {ι : Sort*} (f : ι → Q) (x : Q) :
    (⨆ i, f i) * x = ⨆ i, f i * x := (gcL x).l_iSup

theorem gis {ι : Sort*} (x : Q) (f : ι → Q) :
    x * (⨆ i, f i) = ⨆ i, x * f i := (gcR x).l_iSup

theorem gbl (x : Q) : ⊥ * x = ⊥ := (gcL x).l_bot

theorem gbr (x : Q) : x * ⊥ = ⊥ := (gcR x).l_bot

theorem lrOne (x : Q) : lr x 1 = x := by
  apply eq_of_forall_le_iff
  intro r
  rw [← lgc,mul_one]

theorem rrOne (x : Q) : rr 1 x = x := by
  apply eq_of_forall_le_iff
  intro r
  rw [← rgc,one_mul]

theorem lrMul (x y z : Q) : lr (lr z y) x = lr z (x*y) := by
  apply eq_of_forall_le_iff
  intro r
  rw [← lgc,← lgc,← lgc,mul_assoc]

theorem rrMul (x y z : Q) : rr x (rr y z) = rr (y*x) z := by
  apply eq_of_forall_le_iff
  intro r
  rw [← rgc,← rgc,← rgc,mul_assoc]

theorem lrMix (x y z : Q) : lr (rr y z) x = rr y (lr z x) := by
  apply eq_of_forall_le_iff
  intro r
  rw [← lgc,← rgc,← rgc,← lgc,mul_assoc]

theorem gcomm (s : IsCommG Q) (x y : Q) : lr y x = rr x y := by
  apply eq_of_forall_le_iff
  intro r
  rw [← lgc,← rgc,s r x]

def claim_1 : Prop :=
  ∀ {Q : Type} [GQ Q] (x y z : Q),
    ((1 ≤ lr y x ↔ x ≤ y) ∧ (x ≤ y ↔ 1 ≤ rr x y)) ∧
    (lr x 1 = x ∧ rr 1 x = x) ∧ lr (rr y z) x = rr y (lr z x) ∧
    (lr y x * x ≤ y ∧ x * rr x y ≤ y) ∧
    (lr (lr z y) x = lr z (x*y) ∧ rr x (rr y z) = rr (y*x) z) ∧
    (lr z y * lr y x ≤ lr z x ∧ rr x y * rr y z ≤ rr x z)

theorem prove_claim_1 : claim_1 := by
  intro Q _ x y z
  refine ⟨⟨by rw [← lgc,one_mul],by rw [← rgc,mul_one]⟩,
    ⟨lrOne _,rrOne _⟩,lrMix ..,⟨gll ..,grr ..⟩,⟨lrMul ..,rrMul ..⟩,?_,?_⟩
  · rw [← lgc,mul_assoc]
    exact (gmr _ (gll ..)).trans (gll ..)
  rw [← rgc,← mul_assoc]
  exact (gml _ (grr ..)).trans (grr ..)

abbrev PS (Q X : Type) := X → Q

abbrev DS (Q X : Type) := PS Q X → Q

def Gog (α : PS Q X) (β : PS Q Y) (f : X → Y) := ∀ x, α x ≤ β (f x)

noncomputable def LF (γ α : PS Q X) : Q := ⨅ x, lr (γ x) (α x)

noncomputable def RF (α γ : PS Q X) : Q := ⨅ x, rr (α x) (γ x)

noncomputable def pushG (f : X → Y) (p : PS Q X) : PS Q Y :=
  fun y => ⨆ x, ⨆ (_ : f x = y), p x

def back (f : X → Y) (q : PS Q Y) : PS Q X := fun x => q (f x)

theorem lf {r : Q} {v w : PS Q X} : r ≤ LF v w ↔ ∀ x, r * w x ≤ v x := by
  simp only [LF,le_iInf_iff,lgc]

theorem rf {r : Q} {v w : PS Q X} : r ≤ RF w v ↔ ∀ x, w x * r ≤ v x := by
  simp only [RF,le_iInf_iff,rgc]

theorem lf1 {v w : PS Q X} : 1 ≤ LF v w ↔ w ≤ v := by
  rw [lf]
  simp only [one_mul]
  exact Iff.rfl

theorem rf1 {v w : PS Q X} : 1 ≤ RF w v ↔ w ≤ v := by
  rw [rf]
  simp only [mul_one]
  exact Iff.rfl

theorem pushLe {f : X → Y} {p : PS Q X} {q : PS Q Y} :
    pushG f p ≤ q ↔ p ≤ back f q := by
  constructor
  · intro h x
    exact (show p x ≤ pushG f p (f x) from le_iSup₂_of_le x rfl le_rfl).trans (h (f x))
  intro h y
  exact iSup₂_le fun x e => e ▸ h x

theorem lfPush (f : X → Y) (v : PS Q Y) (p : PS Q X) :
    LF v (pushG f p) = LF (back f v) p := by
  apply eq_of_forall_le_iff
  intro r
  rw [lf,lf]
  constructor
  · intro h x
    exact (gmr _ (show p x ≤ pushG f p (f x) from le_iSup₂_of_le x rfl le_rfl)).trans (h _)
  intro h y
  unfold pushG
  rw [gis]
  refine iSup_le fun x => ?_
  rw [gis]
  exact iSup_le fun e => e ▸ h x

theorem rfPush (f : X → Y) (p : PS Q X) (v : PS Q Y) :
    RF (pushG f p) v = RF p (back f v) := by
  apply eq_of_forall_le_iff
  intro r
  rw [rf,rf]
  constructor
  · intro h x
    exact (gml _ (show p x ≤ pushG f p (f x) from le_iSup₂_of_le x rfl le_rfl)).trans (h _)
  intro h y
  unfold pushG
  rw [gsi]
  refine iSup_le fun x => ?_
  rw [gsi]
  exact iSup_le fun e => e ▸ h x

theorem pushBack (f : X → Y) (p : PS Q X) : p ≤ back f (pushG f p) :=
  pushLe.mp le_rfl

def claim_2 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] (f : X → Y) (α γ : PS Q X) (β : PS Q Y),
    (RF α γ ≤ RF (pushG f α) (pushG f γ) ∧ LF γ α ≤ LF (pushG f γ) (pushG f α)) ∧
    (RF (pushG f α) β = RF α (back f β) ∧ LF β (pushG f α) = LF (back f β) α) ∧
    (pushG f α ≤ β ↔ α ≤ back f β)

theorem prove_claim_2 : claim_2 := by
  intro Q X Y _ f α γ β
  refine ⟨⟨?_,?_⟩,⟨rfPush ..,lfPush ..⟩,pushLe⟩
  · rw [rfPush]
    exact rf.mpr fun x => (rf.mp le_rfl x).trans (pushBack f γ x)
  rw [lfPush]
  exact lf.mpr fun x => (lf.mp le_rfl x).trans (pushBack f γ x)

structure SData (T : Type → Type) where
  mp : {A B : Type} → (A → B) → T A → T B
  un : {A : Type} → A → T A
  mu : {A : Type} → T (T A) → T A

structure SM {T : Type → Type} (M : SData T) : Prop where
  ident : ∀ {A : Type} (x : T A), M.mp id x = x
  comp : ∀ {A B C : Type} (f : A → B) (g : B → C) (x : T A),
    M.mp g (M.mp f x) = M.mp (g ∘ f) x
  unNat : ∀ {A B : Type} (f : A → B) (x : A), M.mp f (M.un x) = M.un (f x)
  muNat : ∀ {A B : Type} (f : A → B) (x : T (T A)),
    M.mp f (M.mu x) = M.mu (M.mp (M.mp f) x)
  left : ∀ {A : Type} (x : T A), M.mu (M.un x) = x
  right : ∀ {A : Type} (x : T A), M.mu (M.mp M.un x) = x
  assoc : ∀ {A : Type} (x : T (T (T A))), M.mu (M.mp M.mu x) = M.mu (M.mu x)

structure ConcreteG (A : Type*) where
  U : A → Type
  Hom : A → A → Type
  ide : ∀ x, Hom x x
  cmp : {x y z : A} → Hom x y → Hom y z → Hom x z
  ev : {x y : A} → Hom x y → U x → U y
  fth : ∀ {x y}, Function.Injective (@ev x y)
  gid : ∀ x, ev (ide x) = id
  gcomp : ∀ {x y z} (f : Hom x y) (g : Hom y z), ev (cmp f g) = ev g ∘ ev f

structure OverG {A : Type*} (C : ConcreteG A) {T : Type → Type} (M : SData T) where
  F : A → A
  arr : {x y : A} → C.Hom x y → C.Hom (F x) (F y)
  e : ∀ x, C.U (F x) ≃ T (C.U x)
  u : ∀ x, C.Hom x (F x)
  m : ∀ x, C.Hom (F (F x)) (F x)
  nat : ∀ {x y} (f : C.Hom x y) (z : C.U (F x)),
    e y (C.ev (arr f) z) = M.mp (C.ev f) (e x z)
  liftU : ∀ x z, e x (C.ev (u x) z) = M.un z
  liftM : ∀ x z, e x (C.ev (m x) z) = M.mu (M.mp (e x) (e (F x) z))

structure OverG.Monadic {A : Type*} {C : ConcreteG A} {T : Type → Type} {M : SData T}
    (L : OverG C M) : Prop where
  ident : ∀ x, L.arr (C.ide x) = C.ide (L.F x)
  comp : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z),
    L.arr (C.cmp f g) = C.cmp (L.arr f) (L.arr g)
  unNat : ∀ {x y} (f : C.Hom x y), C.cmp f (L.u y) = C.cmp (L.u x) (L.arr f)
  muNat : ∀ {x y} (f : C.Hom x y),
    C.cmp (L.m x) (L.arr f) = C.cmp (L.arr (L.arr f)) (L.m y)
  left : ∀ x, C.cmp (L.u (L.F x)) (L.m x) = C.ide (L.F x)
  right : ∀ x, C.cmp (L.arr (L.u x)) (L.m x) = C.ide (L.F x)
  assoc : ∀ x, C.cmp (L.arr (L.m x)) (L.m x) = C.cmp (L.m (L.F x)) (L.m x)

def claim_3 : Prop :=
  ∀ {A : Type*} {C : ConcreteG A} {T : Type → Type} {M : SData T},
    SM M → ∀ L : OverG C M, L.Monadic

theorem prove_claim_3 : claim_3 := by
  intro A C T M h L
  constructor
  · intro x
    apply C.fth
    funext z
    apply (L.e x).injective
    rw [L.nat,C.gid,h.ident,C.gid]
    rfl
  · intro x y z f g
    apply C.fth
    funext a
    apply (L.e z).injective
    rw [C.gcomp,Function.comp_apply,L.nat,L.nat,L.nat,C.gcomp,h.comp]
  · intro x y f
    apply C.fth
    funext a
    apply (L.e y).injective
    rw [C.gcomp,C.gcomp,Function.comp_apply,Function.comp_apply,L.liftU,L.nat,
      L.liftU,h.unNat]
  · intro x y f
    apply C.fth
    funext a
    apply (L.e y).injective
    rw [C.gcomp,C.gcomp,Function.comp_apply,Function.comp_apply,L.nat,L.liftM,
      L.liftM,L.nat,h.muNat,h.comp,h.comp]
    exact congrArg (fun k => M.mu (M.mp k (L.e (L.F x) a)))
      (funext fun z => (L.nat f z).symm)
  · intro x
    apply C.fth
    funext a
    apply (L.e x).injective
    rw [C.gcomp,Function.comp_apply,L.liftM,L.liftU,h.unNat,h.left,C.gid]
    rfl
  · intro x
    apply C.fth
    funext a
    apply (L.e x).injective
    rw [C.gcomp,Function.comp_apply,L.liftM,L.nat,h.comp,
      show L.e x ∘ C.ev (L.u x) = M.un from funext (L.liftU x),h.right,C.gid]
    rfl
  intro x
  apply C.fth
  funext a
  apply (L.e x).injective
  rw [C.gcomp,C.gcomp,Function.comp_apply,Function.comp_apply,L.liftM,L.nat,L.liftM,
    L.liftM,h.muNat,← h.assoc,h.comp,h.comp,h.comp]
  exact congrArg (fun k => M.mu (M.mp k (L.e (L.F (L.F x)) a)))
    (funext (L.liftM x))

noncomputable def pointG (x : X) (r : Q) : PS Q X := fun y => ⨆ _ : x = y, r

noncomputable def atomG (x : X) : PS Q X := pointG x 1

noncomputable def mix (p : PS Q X) (v : X → PS Q Y) : PS Q Y :=
  fun y => ⨆ x, p x * v x y

noncomputable def flattenG (p : DS Q X) : PS Q X := mix p id

noncomputable def downG (α : PS Q X) : DS Q X := LF α

theorem pointLe {x : X} {r : Q} {p : PS Q X} : pointG x r ≤ p ↔ r ≤ p x := by
  constructor
  · intro h
    exact (show r ≤ pointG x r x from le_iSup_of_le rfl le_rfl).trans (h x)
  intro h y
  exact iSup_le fun e => e ▸ h

theorem pointSelf (x : X) (r : Q) : pointG x r x = r :=
  le_antisymm (iSup_le fun _ => le_rfl) (le_iSup_of_le rfl le_rfl)

theorem lfPoint (v : PS Q X) (x : X) (r : Q) : LF v (pointG x r) = lr (v x) r := by
  apply eq_of_forall_le_iff
  intro a
  rw [lf,← lgc]
  constructor
  · intro h
    simpa only [pointSelf] using h x
  intro h y
  unfold pointG
  rw [gis]
  exact iSup_le fun e => e ▸ h

theorem lfAtom (v : PS Q X) (x : X) : LF v (atomG x) = v x :=
  (lfPoint v x 1).trans (lrOne _)

theorem gext {v w : PS Q X} (h : ∀ t, LF t v = LF t w) : v = w :=
  le_antisymm (lf1.mp ((h w).ge.trans' (lf1.mpr le_rfl)))
    (lf1.mp ((lf1.mpr le_rfl).trans (h v).le))

theorem pushId (p : PS Q X) : pushG id p = p :=
  gext fun _ => lfPush .. 

theorem pushComp (f : X → Y) (g : Y → Z) (p : PS Q X) :
    pushG g (pushG f p) = pushG (g ∘ f) p := by
  apply gext
  intro t
  rw [lfPush,lfPush,lfPush]
  rfl

theorem pushPoint (f : X → Y) (x : X) (r : Q) :
    pushG f (pointG x r) = pointG (f x) r := by
  apply gext
  intro t
  rw [lfPush,lfPoint,lfPoint]
  rfl

theorem pushAtom (f : X → Y) (x : X) : pushG f (atomG x : PS Q X) = atomG (f x) :=
  pushPoint .. 

theorem mixLe {p : PS Q X} {v : X → PS Q Y} {w : PS Q Y} :
    mix p v ≤ w ↔ ∀ x y, p x * v x y ≤ w y :=
  ⟨fun h x y => (le_iSup (fun i => p i * v i y) x).trans (h y),
    fun h y => iSup_le fun x => h x y⟩

theorem lfMix (w : PS Q Y) (p : PS Q X) (v : X → PS Q Y) :
    LF w (mix p v) = LF (fun x => LF w (v x)) p := by
  apply eq_of_forall_le_iff
  intro r
  rw [lf,lf]
  constructor
  · intro h x
    apply lf.mpr
    intro y
    rw [mul_assoc]
    exact (gmr r (le_iSup (fun i => p i * v i y) x)).trans (h y)
  intro h y
  unfold mix
  rw [gis]
  exact iSup_le fun x => (mul_assoc ..).ge.trans (lf.mp (h x) y)

theorem lfFlat (α : PS Q X) (p : DS Q X) :
    downG α (flattenG p) = downG (downG α) p := lfMix ..

theorem mixPush (f : X → Y) (p : PS Q X) (v : Y → PS Q Z) :
    mix (pushG f p) v = mix p (v ∘ f) := by
  apply gext
  intro w
  rw [lfMix,lfMix,lfPush]
  rfl

theorem pushMix (f : Y → Z) (p : PS Q X) (v : X → PS Q Y) :
    pushG f (mix p v) = mix p (pushG f ∘ v) := by
  apply gext
  intro w
  rw [lfPush,lfMix,lfMix]
  exact congrArg (fun r => LF r p) (funext fun x => (lfPush f w (v x)).symm)

theorem mixLaw (p : PS Q X) (v : X → PS Q Y) (w : Y → PS Q Z) :
    mix (mix p v) w = mix p (fun x => mix (v x) w) := by
  apply gext
  intro t
  rw [lfMix,lfMix,lfMix]
  exact congrArg (fun r => LF r p) (funext fun x => (lfMix t (v x) w).symm)

theorem mixAtom (p : PS Q X) : mix p atomG = p := by
  apply gext
  intro t
  rw [lfMix]
  exact congrArg (fun r => LF r p) (funext fun x => lfAtom t x)

theorem atomMix (x : X) (v : X → PS Q Y) : mix (atomG x) v = v x := by
  apply gext
  intro t
  rw [lfMix,lfAtom]

theorem flatPush (p : PS Q X) (v : X → PS Q Y) : flattenG (pushG v p) = mix p v :=
  mixPush v p id

noncomputable def covG (Q : Type) [GQ Q] : SData (PS Q) :=
  ⟨pushG,atomG,flattenG⟩

theorem covLaws : SM (covG Q) := by
  refine ⟨pushId,pushComp,pushAtom,?_,fun p => atomMix p id,fun p =>
    (flatPush p atomG).trans (mixAtom p),?_⟩
  · intro A B f p
    exact (pushMix f p id).trans (flatPush p (pushG f)).symm
  intro A p
  exact (flatPush p flattenG).trans (mixLaw p id id).symm

def claim_4 : Prop :=
  ∀ {Q X : Type} [GQ Q] (α : PS Q X),
    Gog α (downG α) atomG ∧ Gog (downG (downG α)) (downG α) flattenG ∧
    (∀ x, downG α (atomG x) = α x) ∧ (∀ p, downG α (flattenG p) = downG (downG α) p)

theorem prove_claim_4 : claim_4 :=
  fun α => ⟨fun x => (lfAtom α x).ge,fun p => (lfFlat α p).ge,lfAtom α,lfFlat α⟩

structure CAlg (h : PS Q X → X) : Prop where
  un : ∀ x, h (atomG x) = x
  mul : ∀ p, h (flattenG p) = h (pushG h p)

def UAlg (α : PS Q X) (h : PS Q X → X) := CAlg h ∧ Gog (downG α) α h

def CMap (h : PS Q X → X) (k : PS Q Y → Y) (f : X → Y) :=
  ∀ p, f (h p) = k (pushG f p)

def UMap (α : PS Q X) (β : PS Q Y) (h : PS Q X → X) (k : PS Q Y → Y)
    (f : X → Y) := Gog α β f ∧ CMap h k f

def OrdG (Q X : Type) := X → X → Q

structure LatticeG (o : OrdG Q X) (h : PS Q X → X) : Prop where
  refl : ∀ x, 1 ≤ o x x
  trans : ∀ x y z, o y z * o x y ≤ o x z
  sep : ∀ x y, 1 ≤ o x y → 1 ≤ o y x → x = y
  col : ∀ p y, o (h p) y = LF (fun x => o x y) p

def MonG (o : OrdG Q X) (u : OrdG Q Y) (f : X → Y) :=
  ∀ x y, o x y ≤ u (f x) (f y)

def LeftG (o : OrdG Q X) (u : OrdG Q Y) (f : X → Y) :=
  MonG o u f ∧ ∃ g : Y → X, MonG u o g ∧ ∀ x y, u (f x) y = o x (g y)

variable {h : PS Q X → X} {k : PS Q Y → Y} {o : OrdG Q X} {u : OrdG Q Y}

theorem CAlg.substMix (s : CAlg h) (p : PS Q I) (v : I → PS Q X) :
    h (mix p v) = h (pushG (h ∘ v) p) := by
  rw [← flatPush,s.mul,pushComp]

theorem CAlg.substEq (s : CAlg h) {v w : I → PS Q X} (e : ∀ i, h (v i) = h (w i))
    (p : PS Q I) : h (mix p v) = h (mix p w) := by
  rw [s.substMix,s.substMix]
  exact congrArg (fun f => h (pushG f p)) (funext e)

theorem mixOne (v : I → PS Q X) : mix (fun _ => 1) v = ⨆ i, v i := by
  funext x
  simp only [mix,one_mul,iSup_apply]

theorem CAlg.iSupEq (s : CAlg h) {v w : I → PS Q X} (e : ∀ i, h (v i) = h (w i)) :
    h (⨆ i, v i) = h (⨆ i, w i) := by
  rw [← mixOne,← mixOne]
  exact s.substEq e _

theorem CAlg.joinEq (s : CAlg h) (p q : PS Q X) :
    h (atomG (h p) ⊔ atomG (h q)) = h (p ⊔ q) := by
  have d := s.iSupEq (v := fun b : Bool => if b then atomG (h p) else atomG (h q))
    (w := fun b : Bool => if b then p else q) (fun i => by cases i <;> simp [s.un])
  simpa only [iSup_bool_eq,Bool.false_eq_true,ite_false,ite_true] using d

noncomputable def hullG (h : PS Q X → X) (y : X) : PS Q X :=
  ⨆ p : {p : PS Q X // h p = y}, p.val

noncomputable def algOrd (h : PS Q X → X) : OrdG Q X := fun x y => hullG h y x

theorem CAlg.hull (s : CAlg h) (y : X) : h (hullG h y) = y := by
  let _ : Nonempty {p : PS Q X // h p = y} := ⟨⟨atomG y,s.un y⟩⟩
  have m := s.iSupEq (v := fun p : {p : PS Q X // h p = y} => p.val)
    (w := fun _ => atomG y) (fun i => i.property.trans (s.un y).symm)
  rw [iSup_const,s.un] at m
  exact m

theorem hullUpper (p : PS Q X) (f : PS Q X → X) : p ≤ hullG f (f p) :=
  le_iSup (fun z : {q : PS Q X // f q = f p} => z.val) ⟨p,rfl⟩

theorem CAlg.hullLe (s : CAlg h) (v : PS Q X) (y : X) :
    v ≤ hullG h y ↔ h (atomG (h v) ⊔ atomG y) = y := by
  constructor
  · intro j
    have e := s.joinEq v (hullG h y)
    rw [s.hull,sup_eq_right.mpr j,s.hull] at e
    exact e
  intro j
  have m := s.joinEq v (atomG y)
  rw [s.un,j] at m
  have e := hullUpper (v ⊔ atomG y) h
  rw [← m] at e
  exact le_sup_left.trans e

theorem scalePoint (x : I) (r : Q) (v : I → PS Q X) :
    mix (pointG x r) v = fun y => r * v x y := by
  funext y
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · unfold pointG
    rw [gsi]
    exact iSup_le fun e => by rw [← e]
  exact le_iSup_of_le x (by rw [pointSelf])

theorem CAlg.toOrd (s : CAlg h) : LatticeG (algOrd h) h := by
  have refl (x : X) : 1 ≤ algOrd h x x := by
    have e := hullUpper (atomG x) h
    rw [s.un] at e
    exact (pointLe (p := hullG h x)).mp e
  have col (v : PS Q X) (y : X) : algOrd h (h v) y = LF (fun x => algOrd h x y) v := by
    apply eq_of_forall_le_iff
    intro r
    change r ≤ hullG h y (h v) ↔ r ≤ LF (hullG h y) v
    rw [← pointLe,s.hullLe,lf]
    have e := s.substMix (pointG v r) id
    rw [scalePoint,Function.comp_id,pushPoint] at e
    rw [← e,← s.hullLe]
    exact Iff.rfl
  refine ⟨refl,?_,?_,col⟩
  · intro x y z
    have e := col (hullG h y) z
    rw [s.hull] at e
    exact lf.mp e.le x
  intro x y a b
  have m := (s.hullLe (atomG x) y).mp (pointLe.mpr a)
  have n := (s.hullLe (atomG y) x).mp (pointLe.mpr b)
  rw [s.un] at m n
  exact n.symm.trans ((congrArg h (sup_comm ..)).trans m)

theorem LatticeG.ext (s : LatticeG o h) {x y : X} (e : ∀ z, o x z = o y z) : x = y :=
  s.sep x y ((s.refl y).trans (e y).ge) ((s.refl x).trans (e x).le)

theorem LatticeG.alg (s : LatticeG o h) : CAlg h := by
  constructor
  · intro x
    exact s.ext fun y => (s.col ..).trans (lfAtom _ _)
  intro p
  apply s.ext
  intro y
  rw [s.col,s.col,lfPush,flattenG,lfMix]
  exact congrArg (fun f => LF f p) (funext fun x => (s.col x y).symm)

theorem LatticeG.ub (s : LatticeG o h) (v : PS Q X) (x : X) : v x ≤ o x (h v) :=
  (lf1.mp ((s.refl (h v)).trans (s.col v _).le)) x

theorem LatticeG.rep (s : LatticeG o h) (x : X) : h (fun y => o y x) = x := by
  refine s.sep _ _ ?_ ((s.refl x).trans (s.ub (fun y => o y x) x))
  rw [s.col]
  exact lf1.mpr le_rfl

theorem LatticeG.canon (s : LatticeG o h) : o = algOrd h := by
  funext x y
  refine le_antisymm ?_ ?_
  · have e := hullUpper (fun z => o z y) h
    rw [s.rep] at e
    exact e x
  have e := s.ub (hullG h y) x
  rw [s.alg.hull y] at e
  exact e

theorem LatticeG.adj (s : LatticeG o h) (t : LatticeG u k) (f : X → Y) :
    CMap h k f ↔ LeftG o u f := by
  constructor
  · intro m
    have col (p : PS Q X) (y : Y) :
        u (f (h p)) y = LF (fun x => u (f x) y) p := by
      rw [m,t.col,lfPush]
      rfl
    have fm : MonG o u f := by
      intro x y
      have e := col (fun z => o z y) (f y)
      rw [s.rep] at e
      exact lf1.mp ((t.refl _).trans e.le) x
    let g := fun y => h (fun x => u (f x) y)
    have co (y : Y) : 1 ≤ u (f (g y)) y := by
      unfold g
      rw [col]
      exact lf1.mpr le_rfl
    have eq (x : X) (y : Y) : u (f x) y = o x (g y) := by
      refine le_antisymm (s.ub (fun z => u (f z) y) x) ?_
      exact (fm ..).trans (by
        simpa only [one_mul] using (gml _ (co y)).trans (t.trans (f x) (f (g y)) y))
    refine ⟨fm,g,?_,eq⟩
    intro x y
    rw [← eq]
    simpa only [mul_one] using (gmr _ (co x)).trans (t.trans (f (g x)) x y)
  rintro ⟨_,g,_,e⟩ p
  apply t.ext
  intro y
  rw [e,s.col,t.col,lfPush]
  exact congrArg (fun r => LF r p) (funext fun x => (e x y).symm)

def claim_5 : Prop :=
  (∀ {Q X : Type} [GQ Q] (α : PS Q X) (h : PS Q X → X),
    UAlg α h ↔ (∃! o, LatticeG o h) ∧ ∀ p, LF α p ≤ α (h p)) ∧
  ∀ {Q X Y : Type} [GQ Q] {o : OrdG Q X} {u : OrdG Q Y} {h : PS Q X → X}
    {k : PS Q Y → Y} {α : PS Q X} {β : PS Q Y}, LatticeG o h → LatticeG u k →
    UAlg α h → UAlg β k → ∀ f, UMap α β h k f ↔ Gog α β f ∧ LeftG o u f

theorem prove_claim_5 : claim_5 :=
  ⟨fun _ _ => ⟨fun p => ⟨⟨_,p.1.toOrd,fun _ v => v.canon⟩,p.2⟩,
    fun ⟨⟨_,v,_⟩,i⟩ => ⟨v.alg,i⟩⟩,fun s t _ _ f => and_congr_right' (s.adj t f)⟩

theorem lfJoin {ι : Sort*} (v : PS Q X) (p : ι → PS Q X) :
    LF v (⨆ i, p i) = ⨅ i, LF v (p i) := by
  apply eq_of_forall_le_iff
  intro r
  simp only [lf,le_iInf_iff,iSup_apply,gis,iSup_le_iff]
  exact forall_comm

noncomputable def crispG (f : I → X) : PS Q X := ⨆ i, atomG (f i)

theorem lfCrisp (v : PS Q X) (f : I → X) :
    LF v (crispG f) = ⨅ i, v (f i) := by
  rw [crispG,lfJoin]
  exact iInf_congr fun _ => lfAtom .. 

theorem LatticeG.crisp (s : LatticeG o h) (f : I → X) (z : X) :
    o (h (crispG f)) z = ⨅ i, o (f i) z := (s.col ..).trans (lfCrisp ..)

theorem LatticeG.compat (s : LatticeG o h) {x y z : X}
    (i : 1 ≤ o x y) (j : 1 ≤ o y z) : 1 ≤ o x z :=
  (one_mul (1:Q)).ge.trans ((gml _ j).trans ((gmr _ i).trans (s.trans x y z)))

noncomputable abbrev LatticeG.lat (s : LatticeG o h) : CompleteLattice X := by
  let _ : PartialOrder X := {
    le := fun x y => 1 ≤ o x y
    le_refl := s.refl
    le_trans := fun _ _ _ => s.compat
    le_antisymm := s.sep }
  let _ : SupSet X := ⟨fun A => h (crispG (fun x : A => x.val))⟩
  refine completeLatticeOfSup X (fun A => ⟨?_,?_⟩)
  · intro x m
    have e := s.crisp (fun z : A => z.val) (sSup A)
    exact (le_iInf_iff.mp ((s.refl (sSup A)).trans e.le)) ⟨x,m⟩
  intro y u
  exact (le_iInf fun z : A => show 1 ≤ o z.val y from u z.property).trans
    (s.crisp (fun z : A => z.val) y).ge

structure ActionG (Q X : Type) [GQ Q] [CompleteLattice X] where
  act : Q → X → X
  one : ∀ x, act 1 x = x
  assoc : ∀ p q x, act p (act q x) = act (p*q) x
  ls : ∀ {I : Type} (p : I → Q) x, act (⨆ i, p i) x = ⨆ i, act (p i) x
  rs : ∀ {I : Type} (p : Q) (v : I → X), act p (⨆ i, v i) = ⨆ i, act p (v i)

def InducesG [CompleteLattice X] (o : OrdG Q X) (A : ActionG Q X) :=
  ∀ r x y, A.act r x ≤ y ↔ r ≤ o x y

theorem LatticeG.repJoin [CompleteLattice X] (s : LatticeG o h)
    (ord : ∀ x y, x ≤ y ↔ 1 ≤ o x y) (f : I → X) :
    h (crispG f) = ⨆ i, f i := by
  apply eq_of_forall_ge_iff
  intro z
  rw [ord,s.crisp,le_iInf_iff,iSup_le_iff]
  exact forall_congr' fun i => (ord _ _).symm

theorem LatticeG.tensor [CompleteLattice X] (s : LatticeG o h)
    (ord : ∀ x y, x ≤ y ↔ 1 ≤ o x y) (r : Q) (x y : X) :
    h (pointG x r) ≤ y ↔ r ≤ o x y := by
  rw [ord,s.col,lf1,pointLe]

noncomputable def LatticeG.action [CompleteLattice X] (s : LatticeG o h)
    (ord : ∀ x y, x ≤ y ↔ 1 ≤ o x y) : ActionG Q X where
  act r x := h (pointG x r)
  one := s.alg.un
  assoc p q x := by
    apply s.ext
    intro z
    rw [s.col,s.col,lfPoint,lfPoint,s.col,lfPoint,lrMul]
  ls p x := by
    apply eq_of_forall_ge_iff
    intro z
    rw [s.tensor ord,iSup_le_iff,iSup_le_iff]
    exact forall_congr' fun i => (s.tensor ord (p i) x z).symm
  rs p f := by
    apply eq_of_forall_ge_iff
    intro z
    rw [s.tensor ord,← s.repJoin ord f,s.crisp,le_iInf_iff,iSup_le_iff]
    exact forall_congr' fun i => (s.tensor ord p (f i) z).symm

theorem LatticeG.modRep (s : LatticeG o h) :
    ∃ l : CompleteLattice X, ∃ A : @ActionG Q X _ l, @InducesG Q _ X l o A := by
  let _ := s.lat
  have ord : ∀ x y : X, x ≤ y ↔ 1 ≤ o x y := fun _ _ => Iff.rfl
  exact ⟨s.lat,s.action ord,s.tensor ord⟩

theorem joinMonoG {V W : Type} [CompleteLattice V] [CompleteLattice W]
    (g : V → W) (e : ∀ f : Bool → V, g (⨆ i, f i) = ⨆ i, g (f i)) :
    Monotone g := by
  intro x y h
  have j := e (fun i => if i then x else y)
  simp only [iSup_bool_eq,Bool.false_eq_true,ite_false,ite_true,sup_eq_right.mpr h] at j
  exact le_sup_left.trans j.ge

theorem ActionG.monoL [CompleteLattice X] (A : ActionG Q X) (x : X) : Monotone (fun r => A.act r x) :=
  joinMonoG _ fun p => A.ls p x

theorem ActionG.monoR [CompleteLattice X] (A : ActionG Q X) (r : Q) : Monotone (A.act r) :=
  joinMonoG _ fun p => A.rs r p

noncomputable def ActionG.ord [CompleteLattice X] (A : ActionG Q X) : OrdG Q X :=
  fun x y => ⨆ r : {r : Q // A.act r x ≤ y}, r.val

noncomputable def ActionG.col [CompleteLattice X] (A : ActionG Q X) (v : PS Q X) : X :=
  ⨆ x, A.act (v x) x

theorem ActionG.gc [CompleteLattice X] (A : ActionG Q X) (r : Q) (x y : X) :
    A.act r x ≤ y ↔ r ≤ A.ord x y := by
  constructor
  · intro h
    exact le_iSup (fun z : {t : Q // A.act t x ≤ y} => z.val) ⟨r,h⟩
  intro h
  refine (A.monoL x h).trans ?_
  change A.act (A.ord x y) x ≤ y
  unfold ActionG.ord
  rw [A.ls]
  exact iSup_le fun z => z.property

theorem ActionG.ord1 [CompleteLattice X] (A : ActionG Q X) (x y : X) : x ≤ y ↔ 1 ≤ A.ord x y := by
  rw [← A.gc,A.one]

theorem ActionG.ev [CompleteLattice X] (A : ActionG Q X) (x y : X) : A.act (A.ord x y) x ≤ y :=
  (A.gc ..).mpr le_rfl

theorem ActionG.lattice [CompleteLattice X] (A : ActionG Q X) : LatticeG A.ord A.col := by
  refine ⟨fun x => (A.ord1 x _).mp le_rfl,?_,fun x y i j => le_antisymm
      ((A.ord1 ..).mpr i) ((A.ord1 ..).mpr j),?_⟩
  · intro x y z
    rw [← A.gc,← A.assoc]
    exact (A.monoR _ (A.ev x y)).trans (A.ev y z)
  intro p y
  apply eq_of_forall_le_iff
  intro r
  rw [← A.gc,lf,ActionG.col,A.rs,iSup_le_iff]
  exact forall_congr' fun x => by rw [A.assoc,A.gc]

theorem ActionG.tensor [CompleteLattice X] (A : ActionG Q X) (r : Q) (x : X) :
    A.col (pointG x r) = A.act r x := by
  apply eq_of_forall_ge_iff
  intro y
  rw [A.lattice.tensor A.ord1,A.gc]

theorem ActionG.crisp [CompleteLattice X] (A : ActionG Q X) (v : I → X) :
    A.col (crispG v) = ⨆ i, v i := A.lattice.repJoin A.ord1 v

theorem InducesG.ident [CompleteLattice X] {A : ActionG Q X} (e : InducesG o A) : o = A.ord := by
  funext x y
  apply eq_of_forall_le_iff
  intro r
  rw [← e,← A.gc]

theorem LatticeG.same (s : LatticeG o h) {j : PS Q X → X} (t : LatticeG o j) :
    h = j := by
  funext p
  exact s.ext fun y => (s.col p y).trans (t.col p y).symm

theorem CAlg.action (s : CAlg h) :
    ∃ l : CompleteLattice X, ∃ A : @ActionG Q X _ l, h = @ActionG.col Q _ X l A := by
  obtain ⟨l,A,k⟩ := s.toOrd.modRep
  have t := s.toOrd
  rw [k.ident] at t
  exact ⟨l,A,t.same A.lattice⟩

theorem pushCrisp (f : X → Y) (v : I → X) :
    pushG f (crispG v : PS Q X) = crispG (f ∘ v) := by
  apply gext
  intro z
  rw [lfPush,lfCrisp,lfCrisp]
  rfl

theorem ActionG.colPush [CompleteLattice X] (A : ActionG Q X) (f : Y → X) (w : PS Q Y) :
    A.col (pushG f w) = ⨆ y, A.act (w y) (f y) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [A.ord1,A.lattice.col,lfPush,lf1,iSup_le_iff]
  exact forall_congr' fun y => (A.gc ..).symm

def ModMapG [CompleteLattice X] [CompleteLattice Y] (A : ActionG Q X) (B : ActionG Q Y) (f : X → Y) :=
  (∀ {I : Type} (v : I → X), f (⨆ i, v i) = ⨆ i, f (v i)) ∧
  ∀ r x, f (A.act r x) = B.act r (f x)

theorem ActionG.maps [CompleteLattice X] [CompleteLattice Y] (A : ActionG Q X) (B : ActionG Q Y) (f : X → Y) :
    CMap A.col B.col f ↔ ModMapG A B f := by
  constructor
  · intro m
    constructor
    · intro I v
      rw [← A.crisp,m,pushCrisp,B.crisp]
      rfl
    intro r x
    rw [← A.tensor,m,pushPoint,B.tensor]
  rintro ⟨i,j⟩ w
  rw [B.colPush,ActionG.col,i]
  exact iSup_congr fun x => j _ _

def ClosedG [CompleteLattice X] (A : ActionG Q X) (α : PS Q X) :=
  (∀ S : Set X, (⨅ x : S, α x.val) ≤ α (sSup S)) ∧
  (∀ r x, lr (α x) r ≤ α (A.act r x))

theorem ClosedG.family [CompleteLattice X] {A : ActionG Q X} {α : PS Q X} (s : ClosedG A α) (f : I → X) :
    (⨅ i, α (f i)) ≤ α (⨆ i, f i) := by
  rw [← sSup_range]
  refine le_trans ?_ (s.1 (range f))
  apply le_iInf
  rintro ⟨_,i,rfl⟩
  exact iInf_le _ i

theorem ActionG.closed [CompleteLattice X] (A : ActionG Q X) (α : PS Q X) :
    UAlg α A.col ↔ ClosedG A α := by
  constructor
  · intro s
    constructor
    · intro S
      have m := s.2 (crispG (fun x : S => x.val))
      rw [downG,lfCrisp,A.crisp,iSup_subtype,sSup_eq_iSup.symm] at m
      exact m
    intro r x
    have m := s.2 (pointG x r)
    rw [downG,lfPoint,A.tensor] at m
    exact m
  intro s
  refine ⟨A.lattice.alg,fun v => ?_⟩
  exact (le_iInf fun x => (iInf_le (fun z => lr (α z) (v z)) x).trans
    (s.2 (v x) x)).trans (s.family (fun x => A.act (v x) x))

def claim_6 : Prop :=
  (∀ {Q X : Type} [GQ Q] (α : PS Q X) (h : PS Q X → X),
    UAlg α h ↔ ∃ l : CompleteLattice X, ∃ A : @ActionG Q X _ l,
       h = @ActionG.col Q _ X l A ∧ @ClosedG Q _ X l A α) ∧
  (∀ {Q X : Type} [GQ Q] [CompleteLattice X] (A : ActionG Q X) (α : PS Q X),
    UAlg α A.col ↔ ClosedG A α) ∧
  ∀ {Q X Y : Type} [GQ Q] [CompleteLattice X] [CompleteLattice Y]
    (A : ActionG Q X) (B : ActionG Q Y) (α : PS Q X) (β : PS Q Y),
    ClosedG A α → ClosedG B β → ∀ f, UMap α β A.col B.col f ↔ Gog α β f ∧ ModMapG A B f

theorem prove_claim_6 : claim_6 := by
  refine ⟨?_,ActionG.closed,fun A B _ _ _ _ f => and_congr_right' (A.maps B f)⟩
  intro Q X _ α h
  constructor
  · intro u
    obtain ⟨l,A,rfl⟩ := u.1.action
    exact ⟨l,A,rfl,(A.closed α).mp u⟩
  rintro ⟨l,A,rfl,p⟩
  exact (A.closed α).mpr p

noncomputable def upG (α : PS Q X) : DS Q X := fun v => LF v α

noncomputable def dagG (α : PS Q X) : DS Q X := RF α

noncomputable def dblG (α : PS Q X) : PS Q (DS Q X) := upG (dagG α)

def flipG {R : Type} (v : X → Y → R) : Y → X → R := fun y x => v x y

def eG {R : Type} (x : X) : DS R X := fun v => v x

def ddG {R : Type} (f : X → Y) (v : DS R X) : DS R Y :=
  fun p => v (back f p)

def dmG {R : Type} (H : DS R (DS R X)) : DS R X := fun p => H (eG p)

def doubleG (R : Type) : SData (DS R) := ⟨ddG,eG,dmG⟩

theorem doubleLaws (R : Type) : SM (doubleG R) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl⟩

variable {α : PS Q X} {β : PS Q Y} {f : X → Y}

theorem Gog.comp {γ : PS Q Z} {g : Y → Z} (v : Gog α β f) (w : Gog β γ g) :
    Gog α γ (g ∘ f) := fun x => (v x).trans (w _)

theorem Gog.up (m : Gog α β f) : Gog (upG β) (upG α) (back f) :=
  fun _ => lf.mpr fun x => (gmr _ (m x)).trans (lf.mp le_rfl (f x))

theorem Gog.dag (m : Gog α β f) : Gog (dagG β) (dagG α) (back f) :=
  fun _ => rf.mpr fun x => (gml _ (m x)).trans (rf.mp le_rfl (f x))

theorem Gog.dbl (m : Gog α β f) : Gog (dblG α) (dblG β) (ddG f) :=
  m.dag.up

def claim_7 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {f : X → Y}, Gog α β f →
    Gog (upG β) (upG α) (back f) ∧ Gog (dagG β) (dagG α) (back f)

theorem prove_claim_7 : claim_7 := fun m => ⟨m.up,m.dag⟩

theorem transG (α : PS Q X) (β : PS Q Y) (p : X → PS Q Y) :
    Gog α (upG β) p ↔ Gog β (dagG α) (flipG p) :=
  ⟨fun m y => rf.mpr fun x => lf.mp (m x) y,
    fun m x => lf.mpr fun y => rf.mp (m y) x⟩

def adjG (Q : Type) [GQ Q] : Prop :=
  (∀ {X Y : Type} (α : PS Q X) (β : PS Q Y) (p : X → PS Q Y),
    (Gog α (upG β) p ↔ Gog β (dagG α) (flipG p)) ∧ flipG (flipG p) = p) ∧
  (∀ {X Y Z W : Type} (p : X → PS Q Y) (f : Z → X) (g : W → Y),
    flipG (back g ∘ p ∘ f) = back f ∘ flipG p ∘ g) ∧
  (∀ {X : Type} (α : PS Q X), Gog α (dblG α) eG ∧ Gog α (dagG (upG α)) eG) ∧
  (∀ {X : Type} (p : PS Q X), back eG (eG p) = p)

theorem unG (α : PS Q X) : Gog α (dblG α) eG :=
  fun x => lf.mpr fun _ => rf.mp le_rfl x

theorem coG (α : PS Q X) : Gog α (dagG (upG α)) eG :=
  fun x => rf.mpr fun _ => lf.mp le_rfl x

theorem mulG (α : PS Q X) : Gog (dblG (dblG α)) (dblG α) dmG :=
  (coG (dagG α)).up

def claim_8 : Prop := ∀ {Q : Type} [GQ Q], adjG Q

theorem prove_claim_8 : claim_8 :=
  ⟨fun a b p => ⟨transG a b p,rfl⟩,fun _ _ _ => rfl,fun a => ⟨unG a,coG a⟩,fun _ => rfl⟩

structure GMonad {T : Type → Type} (M : SData T)
    (weight : {X : Type} → PS Q X → PS Q (T X)) : Prop extends SM M where
  morph : ∀ {X Y : Type} {α : PS Q X} {β : PS Q Y} {f : X → Y},
    Gog α β f → Gog (weight α) (weight β) (M.mp f)
  unGog : ∀ {X : Type} (α : PS Q X), Gog α (weight α) M.un
  mulGog : ∀ {X : Type} (α : PS Q X), Gog (weight (weight α)) (weight α) M.mu

theorem isDoubleG (Q : Type) [GQ Q] : GMonad (doubleG Q) (@dblG Q _ ) :=
  ⟨doubleLaws _,Gog.dbl,unG,mulG⟩

theorem Gog.down (m : Gog α β f) : Gog (downG α) (downG β) (pushG f) := by
  intro p
  rw [downG,downG,lfPush]
  exact lf.mpr fun x => (lf.mp le_rfl x).trans (m x)

theorem isCovG (Q : Type) [GQ Q] : GMonad (covG Q) (@downG Q _) :=
  ⟨covLaws,Gog.down,fun α => (prove_claim_4 α).1,fun α => (prove_claim_4 α).2.1⟩

structure DAlg {R : Type} (a : DS R X → X) : Prop where
  un : ∀ x, a (eG x) = x
  mul : ∀ H, a (dmG H) = a (ddG a H)

def DMap {R : Type} (a : DS R X → X) (b : DS R Y → Y) (f : X → Y) :=
  ∀ L, f (a L) = b (ddG f L)

def DA (α : PS Q X) (a : DS Q X → X) := DAlg a ∧ Gog (dblG α) α a

def DH (α : PS Q X) (β : PS Q Y) (a : DS Q X → X) (b : DS Q Y → Y) (f : X → Y) :=
  Gog α β f ∧ DMap a b f

def peG {R : Type} (H : DS R (PS R X)) : PS R X := fun x => H (eG x)

theorem peAlg {R : Type} : DAlg (@peG X R) := ⟨fun _ => rfl,fun _ => rfl⟩

theorem peDA (α : PS Q X) : DA (upG α) peG :=
  ⟨peAlg,(coG α).up⟩

theorem Gog.pe (s : Gog α β f) : DH (upG β) (upG α) peG peG (back f) :=
  ⟨s.up,fun _ => rfl⟩

variable {R : Type} {d : DS R X → X}

def EPoint (d : DS R X → X) := {p : PS R X // back d p = eG p}

def viewG (d : DS R X → X) (x : X) : PS R (EPoint d) := fun p => p.val x

theorem DAlg.retract (s : DAlg d) (p : PS R X) : back eG (back d p) = p := by
  funext x
  exact congrArg p (s.un x)

theorem DAlg.glue (s : DAlg d) {v w : DS R X}
    (e : ∀ p : EPoint d, v p.val = w p.val) :
    ∃ H : DS R (DS R X), dmG H = v ∧ ddG d H = w := by
  classical
  let H := fun q : PS R (DS R X) =>
    if q = eG (back eG q) then v (back eG q) else w (back eG q)
  refine ⟨H,?_,?_⟩
  · funext p
    exact ite_eq_left (show eG p = eG (back eG (eG p)) from rfl)
  funext p
  change H (back d p) = w p
  unfold H
  rw [s.retract]
  split
  next h => exact e ⟨p,h⟩
  rfl

theorem DAlg.restrictEq (s : DAlg d) {v w : DS R X}
    (e : ∀ p : EPoint d, v p.val = w p.val) : d v = d w := by
  obtain ⟨H,rfl,rfl⟩ := s.glue (v := v) (w := w) e
  exact s.mul H

theorem DAlg.injective (s : DAlg d) : Function.Injective (viewG d) := by
  intro x y e
  exact (s.un x).symm.trans ((s.restrictEq (v := eG x) (w := eG y)
    (fun p => congrFun e p)).trans (s.un y))

theorem viewG_map (d : DS R X → X) : DMap d peG (viewG d) := by
  intro L
  funext p
  exact congrFun p.property L

noncomputable def extendG {a : DS Q X → X} (v : PS Q (EPoint a)) : DS Q X := by
  classical
  exact fun p => if e : back a p = eG p then v ⟨p,e⟩ else ⊤

theorem extendAt {a : DS Q X → X} (v : PS Q (EPoint a)) (p : EPoint a) :
    extendG v p.val = v p := by
  classical
  rw [extendG,dite_eq_left p.property]
  rfl

theorem view_extend (a : DS Q X → X) (v : PS Q (EPoint a)) :
    viewG a (a (extendG v)) = v := by
  funext p
  exact (congrFun p.property (extendG v)).trans (extendAt v p)

noncomputable def EWeight (α : PS Q X) (a : DS Q X → X) : PS Q (EPoint a) :=
  fun p => dagG α p.val

theorem view_bound (α : PS Q X) (a : DS Q X → X) :
    Gog α (upG (EWeight α a)) (viewG a) :=
  fun x => lf.mpr fun _ => rf.mp le_rfl x

theorem extend_bound (α : PS Q X) (a : DS Q X → X) :
    Gog (upG (EWeight α a)) (dblG α) extendG := by
  intro v
  apply lf.mpr
  intro p
  unfold extendG
  split
  next h => exact lf.mp (le_rfl : LF v (EWeight α a) ≤ _) ⟨p,h⟩
  exact le_top

theorem DMap.reverse {b : DS R Y → Y} {g : X ≃ Y}
    (p : DMap d b g) : DMap b d g.symm := by
  intro H
  apply g.injective
  rw [g.apply_symm_apply,p]
  exact congrArg b (funext fun v => congrArg H (funext fun y =>
    congrArg v (g.apply_symm_apply y).symm))

theorem representsG {a : DS Q X → X} (p : DA α a) :
    ∃ e : X ≃ PS Q (EPoint a), DH α (upG (EWeight α a)) a peG e ∧
      DH (upG (EWeight α a)) α peG a e.symm := by
  let iso : X ≃ PS Q (EPoint a) := {
    toFun := viewG a
    invFun := fun v => a (extendG v)
    left_inv := fun x => p.1.injective (view_extend a (viewG a x))
    right_inv := view_extend a }
  exact ⟨iso,⟨view_bound α a,viewG_map a⟩,
      (extend_bound α a).comp p.2,DMap.reverse (g := iso) (viewG_map a)⟩

theorem eGinj [Nontrivial R] : Function.Injective (@eG X R) := by
  classical
  obtain ⟨a,b,e⟩ := exists_pair_ne R
  intro x y h
  by_contra n
  have q := congrFun h (fun z => if x = z then a else b)
  simp only [eG,ite_true,ite_eq_right n] at q
  exact e q

theorem backInj [Nontrivial R] :
    Function.Injective (fun f : X → Y => (back f : PS R Y → PS R X)) := by
  intro f g h
  funext x
  exact eGinj (R := R) (funext fun v => congrFun (congrFun h v) x)

theorem allEval [Nontrivial R] (p : DS R X)
    (h : ∀ H : DS R (PS R X), p (peG H) = H p) : ∃ x, eG x = p := by
  classical
  by_contra n
  obtain ⟨a,b,ne⟩ := exists_pair_ne R
  let F : DS R (PS R X) := fun q => if q = p then a else b
  let E : DS R (PS R X) := fun _ => b
  have l : peG F = peG E := by
    funext x
    exact ite_eq_right (fun e => n ⟨x,e⟩)
  have u : F p = E p := (h F).symm.trans ((congrArg p l).trans (h E))
  exact ne ((show F p = a from ite_eq_left rfl).symm.trans u)

theorem inducedMap [Nontrivial R] {t : PS R Y → PS R X} (h : DMap peG peG t) :
    ∃! f : X → Y, back f = t := by
  have k (x : X) := allEval (fun p => t p x) (fun H => congrFun (h H) x)
  choose f m using k
  have e : back f = t := funext fun p => funext fun x => congrFun (m x) p
  exact ⟨f,e,fun g p => backInj (R := R) (p.trans e.symm)⟩

theorem Gog.recover {f : X → Y} (h : Gog (upG β) (upG α) (back f)) : Gog α β f :=
  lf1.mp ((show 1 ≤ upG β β from lf1.mpr le_rfl).trans (h β))

theorem fullG [Nontrivial Q] {t : PS Q Y → PS Q X} (h : DH (upG β) (upG α) peG peG t) :
    ∃! f : X → Y, Gog α β f ∧ back f = t := by
  obtain ⟨f,rfl,n⟩ := inducedMap h.2
  exact ⟨f,⟨Gog.recover h.1,rfl⟩,fun _ p => n _ p.2⟩

def comparisonG (Q : Type) [GQ Q] : Prop :=
  (∀ {X : Type} (α : PS Q X), DA (upG α) peG) ∧
  (∀ {X Y : Type} {α : PS Q X} {β : PS Q Y} {f : X → Y},
    Gog α β f → DH (upG β) (upG α) peG peG (back f)) ∧
  (∀ {X : Type} (v : PS Q X), back id v = v) ∧
  (∀ {X Y Z : Type} (f : X → Y) (g : Y → Z) (v : PS Q Z), back (g ∘ f) v = back f (back g v)) ∧
  (∀ {X Y : Type} {α : PS Q X} {β : PS Q Y} {t : PS Q Y → PS Q X},
    DH (upG β) (upG α) peG peG t → ∃! f, Gog α β f ∧ back f = t) ∧
  (∀ {X : Type} {α : PS Q X} {a : DS Q X → X}, DA α a →
    ∃ (Y : Type) (β : PS Q Y) (e : X ≃ PS Q Y), DH α (upG β) a peG e ∧
      DH (upG β) α peG a e.symm)

def claim_9 : Prop :=
  ∀ {Q : Type} [GQ Q] [Nontrivial Q], adjG Q ∧ GMonad (doubleG Q) (@dblG Q _) ∧ comparisonG Q

theorem prove_claim_9 : claim_9 := by
  intro Q _ _
  refine ⟨prove_claim_8,isDoubleG _,peDA,Gog.pe,fun _ => rfl,fun _ _ _ => rfl,fullG,?_⟩
  intro X α a h
  exact ⟨EPoint a,EWeight α a,representsG h⟩

structure SubSG {S T : Type → Type} (M : SData S) (N : SData T)
    (j : {X : Type} → S X → T X) : Prop where
  inj : ∀ {X : Type}, Function.Injective (@j X)
  nat : ∀ {X Y : Type} (f : X → Y) (p : S X), j (M.mp f p) = N.mp f (j p)
  unit : ∀ {X : Type} (x : X), j (M.un x) = N.un x
  mult : ∀ {X : Type} (H : S (S X)), j (M.mu H) = N.mu (N.mp j (j H))

def SubMG {S T : Type → Type} (M : SData S) (N : SData T)
    (w : {X : Type} → PS Q X → PS Q (S X)) (v : {X : Type} → PS Q X → PS Q (T X))
    (j : {X : Type} → S X → T X) :=
  GMonad M w ∧ GMonad N v ∧ SubSG M N j ∧ ∀ {X : Type} (α : PS Q X), Gog (w α) (v α) j

theorem upInj : Function.Injective (upG : PS Q X → DS Q X) :=
  fun _ _ h => gext fun p => congrFun h p

theorem upNat (f : X → Y) (p : PS Q X) : upG (pushG f p) = ddG f (upG p) :=
  funext fun v => lfPush f v p

theorem upUnit (x : X) : upG (atomG x : PS Q X) = eG x :=
  funext fun v => lfAtom v x

theorem upMult (H : DS Q X) :
    upG (flattenG H) = dmG (ddG upG (upG H)) :=
  funext fun v => lfFlat v H

theorem upSub (Q : Type) [GQ Q] : SubSG (covG Q) (doubleG Q) (@upG Q _) :=
  ⟨fun e => upInj e,upNat,upUnit,upMult⟩

def claim_10 : Prop :=
  ∀ {Q : Type} [GQ Q],
    (∀ {X : Type}, Function.Injective (upG : PS Q X → DS Q X)) ∧
    ∀ {X Y : Type} (f : X → Y) (p : PS Q X), upG (pushG f p) = ddG f (upG p)

theorem prove_claim_10 : claim_10 := ⟨fun e => upInj e,upNat⟩

theorem lfTrans (v w z : PS Q X) : LF z w * LF w v ≤ LF z v := by
  apply lf.mpr
  intro x
  rw [mul_assoc]
  exact (gmr _ (lf.mp le_rfl x)).trans (lf.mp le_rfl x)

theorem upDag (s : IsCommG Q) (α : PS Q X) : upG α = dagG α :=
  funext fun v => iInf_congr fun x => gcomm s (α x) (v x)

theorem dblLe (α : PS Q X) (F : DS Q X) : dblG α F ≤ F α := by
  have v : 1 ≤ dagG α α := rf1.mpr le_rfl
  simpa only [mul_one] using (gmr (dblG α F) v).trans (lf.mp le_rfl α)

theorem dblEq (s : IsCommG Q) (α : PS Q X) (F : DS Q X)
    (p : ∀ x y, LF y x ≤ lr (F y) (F x)) : dblG α F = F α := by
  refine le_antisymm (dblLe ..) (lf.mpr ?_)
  intro v
  rw [← upDag s,s (F α)]
  exact (lgc ..).mpr (p α v)

theorem upWeight (s : IsCommG Q) (α p : PS Q X) : dblG α (upG p) = downG α p :=
  dblEq s _ _ fun x y => (lgc ..).mp (lfTrans p x y)

def claim_11 : Prop :=
  ∀ {Q : Type} [GQ Q], IsCommG Q →
    SubMG (covG Q) (doubleG Q) (@downG Q _) (@dblG Q _) (@upG Q _) ∧
    (∀ {X : Type} (α p : PS Q X), downG α p = dblG α (upG p))

theorem prove_claim_11 : claim_11 :=
  fun s => ⟨⟨isCovG _,isDoubleG _,upSub _,fun α p => (upWeight s α p).ge⟩,
    fun α p => (upWeight s α p).symm⟩

structure FilterG (F : DS Q X) : Prop where
  f1 : 1 ≤ F (fun _ => 1)
  f2 : ∀ v w, F v ⊓ F w ≤ F (v ⊓ w)
  f3 : ∀ v w, LF w v ≤ lr (F w) (F v)
  f4 : ∀ r, F (fun _ => r) ≤ r

abbrev FilterSetG (Q : Type) [GQ Q] (X : Type) := {F : DS Q X // FilterG F}

theorem FilterG.mono {F : DS Q X} (s : FilterG F) : Monotone F := by
  intro v w e
  have k := (lgc ..).mpr ((lf1.mpr e).trans (s.f3 v w))
  rwa [one_mul] at k

theorem FilterG.meet {F : DS Q X} (s : FilterG F) (v w : PS Q X) :
    F (v ⊓ w) = F v ⊓ F w :=
  le_antisymm (le_inf (s.mono inf_le_left) (s.mono inf_le_right)) (s.f2 ..)

theorem FilterG.const {F : DS Q X} (s : FilterG F) (r : Q) : F (fun _ => r) = r := by
  refine le_antisymm (s.f4 _) ?_
  have e : r ≤ LF (fun _ : X => r) (fun _ => 1) := lf.mpr fun _ => (mul_one r).le
  exact (mul_one r).ge.trans ((gmr r s.f1).trans ((lgc ..).mpr ((e.trans (s.f3 ..)))))

theorem filterPush {F : DS Q X} (s : FilterG F) (f : X → Y) :
    FilterG (ddG f F) := by
  refine ⟨s.f1,fun v w => s.f2 (back f v) (back f w),?_,s.f4⟩
  intro v w
  exact (lf.mpr (fun x => lf.mp le_rfl (f x))).trans (s.f3 (back f v) (back f w))

theorem filterPt (x : X) : FilterG (eG x : DS Q X) :=
  ⟨le_rfl,fun _ _ => le_rfl,fun v w => iInf_le (fun y => lr (w y) (v y)) x,fun _ => le_rfl⟩

def hatG (p : PS Q X) (F : FilterSetG Q X) : Q := F.val p

def sigG (H : DS Q (FilterSetG Q X)) : DS Q X := fun v => H (hatG v)

theorem filterSig {H : DS Q (FilterSetG Q X)} (s : FilterG H) : FilterG (sigG H) := by
  have c (r : Q) : hatG (fun _ : X => r) = fun _ => r := funext fun F => F.property.const r
  refine ⟨?_,?_,?_,?_⟩
  · rw [sigG,c]
    exact s.f1
  · intro v w
    have e : hatG (v ⊓ w) = hatG v ⊓ hatG w := funext fun F => F.property.meet v w
    rw [sigG,sigG,sigG,e]
    exact s.f2 _ _
  · intro v w
    exact (le_iInf fun F : FilterSetG Q X => F.property.f3 v w).trans (s.f3 (hatG v) (hatG w))
  intro r
  rw [sigG,c]
  exact s.f4 _

def claim_12 : Prop :=
  ∀ {Q X : Type} [GQ Q] {H : DS Q (FilterSetG Q X)}, FilterG H → FilterG (sigG H)

theorem prove_claim_12 : claim_12 := filterSig

def fmG (f : X → Y) (F : FilterSetG Q X) : FilterSetG Q Y :=
  ⟨ddG f F.val,filterPush F.property f⟩

def fuG (x : X) : FilterSetG Q X := ⟨eG x,filterPt _⟩

def fsG (H : FilterSetG Q (FilterSetG Q X)) : FilterSetG Q X := ⟨sigG H.val,filterSig H.property⟩

def fiG (F : FilterSetG Q X) : DS Q X := F.val

def filtG (Q : Type) [GQ Q] : SData (FilterSetG Q) := ⟨fmG,fuG,fsG⟩

noncomputable def fwG (α : PS Q X) : PS Q (FilterSetG Q X) := fun F => dblG α F.val

theorem filtLaws (Q : Type) [GQ Q] : SM (filtG Q) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl⟩

theorem filtMul (α : PS Q X) : Gog (fwG (fwG α)) (fwG α) fsG := by
  have inj : Gog (fwG α) (dblG α) fiG := fun _ => le_rfl
  intro F
  exact (inj.dbl F.val).trans (mulG α _)

theorem filtMonadG (Q : Type) [GQ Q] : GMonad (filtG Q) (@fwG Q _) :=
  ⟨filtLaws _,fun m F => m.dbl F.val,unG,filtMul⟩

theorem filtSub (Q : Type) [GQ Q] : SubSG (filtG Q) (doubleG Q) (@fiG Q _) :=
  ⟨fun e => Subtype.ext e,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

def claim_13 : Prop :=
  ∀ {Q : Type} [GQ Q],
    SubMG (filtG Q) (doubleG Q) (@fwG Q _) (@dblG Q _) (@fiG Q _) ∧
    SM (filtG Q) ∧ (∀ {X : Type} (α : PS Q X) (F : FilterSetG Q X), fwG α F = dblG α F.val)

theorem prove_claim_13 : claim_13 :=
  ⟨⟨filtMonadG _,isDoubleG _,filtSub _,fun _ _ => le_rfl⟩,filtLaws _,fun _ _ => rfl⟩

noncomputable def rightG {V : Type} [CompleteLattice V] (f : V → V) (c : V) : V :=
  ⨆ v : {v | f v ≤ c}, v.val

theorem rightG_gc {V : Type} [CompleteLattice V] (f : V → V)
    (p : ∀ {I : Type} (v : I → V), f (⨆ i, v i) = ⨆ i, f (v i)) :
    GaloisConnection f (rightG f) := by
  intro a b
  constructor
  · intro h
    exact le_iSup (fun v : {v | f v ≤ b} => v.val) ⟨a,h⟩
  intro h
  refine (joinMonoG _ p h).trans ?_
  rw [rightG,p]
  exact iSup_le fun i => i.property


def claim_14 : Prop :=
  (∀ {Q I : Type} [GQ Q] (f : I → Q) (r : Q),
    r * (⨆ i, f i) = ⨆ i, r * f i ∧ (⨆ i, f i) * r = ⨆ i, f i * r) ∧
  ∀ {V : Type} [CompleteLattice V] [Monoid V],
    (∀ {I : Type} (p : I → V) (r : V), r * (⨆ i, p i) = ⨆ i, r * p i) →
    (∀ {I : Type} (p : I → V) (r : V), (⨆ i, p i) * r = ⨆ i, p i * r) →
    ∃ L R : V → V → V, ∀ a b c, (a * b ≤ c ↔ a ≤ L c b) ∧ (a * b ≤ c ↔ b ≤ R a c)

theorem prove_claim_14 : claim_14 := by
  refine ⟨fun f r => ⟨gis r f,gsi f r⟩,?_⟩
  intro V _ _ s t
  exact ⟨fun c b => rightG (fun a => a * b) c,fun a c => rightG (fun b => a * b) c,
    fun a b c => ⟨rightG_gc (fun r => r * b) (fun p => t p b) a c,rightG_gc (fun r => a * r) (fun p => s p a) b c⟩⟩

def claim_15 : Prop :=
  ∀ {Q : Type} [GQ Q] (p q r : Q),
    lr r q = sSup {v | v * q ≤ r} ∧ rr p r = sSup {v | p * v ≤ r} ∧
    (p ≤ lr r q ↔ p * q ≤ r) ∧ (p * q ≤ r ↔ q ≤ rr p r)

theorem prove_claim_15 : claim_15 := fun p q r => ⟨le_antisymm (le_sSup (s := {v | v * q ≤ r}) (gll r q))
    (sSup_le fun _ h => (lgc ..).mp h),
    le_antisymm (le_sSup (s := {v | p * v ≤ r}) (grr p r))
      (sSup_le fun _ h => (rgc ..).mp h),(lgc ..).symm,rgc ..⟩

def claim_16 : Prop :=
  ∀ {Q : Type} [GQ Q], IsCommG Q ↔ ∀ x y : Q, lr y x = rr x y

theorem prove_claim_16 : claim_16 := by
  intro Q _
  refine ⟨gcomm,?_⟩
  intro h x y
  apply eq_of_forall_ge_iff
  intro z
  rw [lgc,h,rgc y x]

def claim_17 : Prop :=
  ∀ {Q X I : Type} [GQ Q] (v : PS Q X) (p : I → PS Q X),
    LF (⨅ i, p i) v = (⨅ i, LF (p i) v) ∧
    LF v (⨆ i, p i) = (⨅ i, LF v (p i)) ∧
    RF v (⨅ i, p i) = (⨅ i, RF v (p i)) ∧
    RF (⨆ i, p i) v = (⨅ i, RF (p i) v)

theorem prove_claim_17 : claim_17 := by
  intro Q X I _ v p
  refine ⟨?_,lfJoin v p,?_,?_⟩
  · apply eq_of_forall_le_iff
    intro r
    simp only [lf,iInf_apply,le_iInf_iff]
    exact forall_comm
  · apply eq_of_forall_le_iff
    intro r
    simp only [rf,iInf_apply,le_iInf_iff]
    exact forall_comm
  apply eq_of_forall_le_iff
  intro r
  simp only [rf,iSup_apply,gsi,iSup_le_iff,le_iInf_iff]
  exact forall_comm

def IsoG (α : PS Q X) (β : PS Q Y) (f : X → Y) :=
  Gog α β f ∧ ∃ g : Y → X, Gog β α g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f

theorem isoFlag {g : Y → X} (i : Gog α β f) (j : Gog β α g)
    (e : Function.LeftInverse g f) (x : X) : β (f x) = α x :=
  le_antisymm ((j _).trans_eq (congrArg α (e x))) (i x)

theorem isoReflect [Nontrivial Q] (s : Gog α β f) (m : IsoG (upG β) (upG α) (back f)) :
    IsoG α β f := by
  obtain ⟨_,t,k,l,r⟩ := m
  let e : PS Q Y ≃ PS Q X := ⟨back f,t,l,r⟩
  have v : DH (upG α) (upG β) peG peG t := ⟨k,DMap.reverse (g := e) s.pe.2⟩
  obtain ⟨g,⟨u,rfl⟩,_⟩ := fullG v
  refine ⟨s,g,u,?_,?_⟩
  · have d : g ∘ f = id := backInj (R := Q) (funext r)
    exact fun x => congrFun d x
  have d : f ∘ g = id := backInj (R := Q) (funext l)
  exact fun y => congrFun d y

def EqG (α : PS Q X) (_β : PS Q Y) (γ : PS Q Z) (f g : X → Y) (e : Z → X) :=
  Gog γ α e ∧ f ∘ e = g ∘ e ∧ ∀ {W : Type} (δ : PS Q W) (d : W → X),
    Gog δ α d → f ∘ d = g ∘ d → ∃! t : W → Z, Gog δ γ t ∧ e ∘ t = d

def CoeqG (_α : PS Q X) (β : PS Q Y) (γ : PS Q Z) (f g : X → Y) (e : Y → Z) :=
  Gog β γ e ∧ e ∘ f = e ∘ g ∧ ∀ {W : Type} (δ : PS Q W) (d : Y → W),
    Gog β δ d → d ∘ f = d ∘ g → ∃! t : Z → W, Gog γ δ t ∧ t ∘ e = d

abbrev ZoneG (f g : X → Y) := {x : X // f x = g x}

theorem zoneEq (α : PS Q X) (β : PS Q Y) (f g : X → Y) :
    EqG α β (fun z : ZoneG f g => α z.val) f g Subtype.val := by
  refine ⟨fun _ => le_rfl,funext fun z => z.property,?_⟩
  intro W δ d m e
  exact ⟨fun w => ⟨d w,congrFun e w⟩,⟨m,rfl⟩,
    fun _ h => funext fun x => Subtype.ext (congrFun h.2 x)⟩

variable {γ : PS Q Z} {g : X → Y} {e : Z → X}

theorem EqG.inj (m : EqG α β γ f g e) : Function.Injective e := by
  intro z w eq
  obtain ⟨t,_,u⟩ := m.2.2 (fun _ : Unit => ⊥) (fun _ => e z) (fun _ => bot_le)
    (funext fun _ => congrFun m.2.1 z)
  have v := u (fun _ => z) ⟨fun _ => bot_le,rfl⟩
  have i := u (fun _ => w) ⟨fun _ => bot_le,funext fun _ => eq.symm⟩
  exact congrFun (v.trans i.symm) ()

theorem EqG.exists (m : EqG α β γ f g e) {x : X} (k : f x = g x) :
    ∃ z, e z = x ∧ α x ≤ γ z := by
  obtain ⟨t,⟨s,n⟩,_⟩ := m.2.2 (fun _ : Unit => α x) (fun _ => x) (fun _ => le_rfl)
    (funext fun _ => k)
  exact ⟨t (),congrFun n (),s ()⟩

theorem EqG.degree (m : EqG α β γ f g e) (z : Z) : α (e z) = γ z := by
  obtain ⟨t,i,j⟩ := m.exists (x := e z) (congrFun m.2.1 z)
  rw [m.inj i] at j
  exact le_antisymm j (m.1 z)

noncomputable def fillG (e : Z → X) (v : PS Q Z) : PS Q X :=
  fun x => ⨅ z, ⨅ (_ : e z = x), v z

theorem fillAt (m : Function.Injective e) (v : PS Q Z) : back e (fillG e v) = v := by
  funext z
  change (⨅ w, ⨅ (_ : e w = e z), v w) = v z
  refine le_antisymm ?_ (le_iInf₂ fun w i => (congrArg v (m i)).ge)
  exact iInf₂_le_of_le z rfl le_rfl

theorem EqG.fill (m : EqG α β γ f g e) (v : PS Q Z) :
    upG γ v = upG α (fillG e v) := by
  apply eq_of_forall_le_iff
  intro r
  rw [upG,upG,lf,lf]
  constructor
  · intro h x
    apply le_iInf₂
    intro z i
    rw [← i,m.degree]
    exact h z
  intro h z
  have b := h (e z)
  rw [m.degree] at b
  exact b.trans_eq (congrFun (fillAt m.inj v) z)

theorem bridgeG {r : Y → X} (i : Function.LeftInverse r f) (j : Function.LeftInverse r g)
    {p q : PS Q X} (h : ∀ x, f x = g x → p x = q x) :
    ∃ w : PS Q Y, back f w = p ∧ back g w = q ∧
      ∀ y, y ∉ range f → y ∉ range g → w y = ⊤ := by
  classical
  let w := fun y => if f (r y) = y then p (r y) else if g (r y) = y then q (r y) else ⊤
  refine ⟨w,?_,?_,?_⟩
  · funext x
    simp only [back,w,i x,ite_true]
  · funext x
    simp only [back,w,j x,ite_true]
    split
    next e => exact h x e
    rfl
  intro y hf hg
  exact (ite_eq_right (fun k => hf ⟨r y,k⟩)).trans (ite_eq_right (fun k => hg ⟨r y,k⟩))

theorem EqG.indep (m : EqG α β γ f g e) {r : Y → X} (i : Function.LeftInverse r f)
    (j : Function.LeftInverse r g) {d : PS Q X → W} (k : d ∘ back f = d ∘ back g)
    {v w : PS Q X} (eq : back e v = back e w) : d v = d w := by
  have u (x : X) (p : f x = g x) : v x = w x := by
    obtain ⟨z,rfl,_⟩ := m.exists p
    exact congrFun eq z
  obtain ⟨b,s,t,_⟩ := bridgeG i j u
  exact (congrArg d s).symm.trans ((congrFun k b).trans (congrArg d t))

theorem EqG.coeq (m : EqG α β γ f g e) {r : Y → X} (i : Function.LeftInverse r f)
    (j : Function.LeftInverse r g) : CoeqG (upG β) (upG α) (upG γ) (back f) (back g) (back e) := by
  refine ⟨m.1.up,funext fun v => funext fun z => congrArg v (congrFun m.2.1 z),?_⟩
  intro W δ d h k
  have t : Gog (upG γ) (upG α) (fillG e) := fun v => (m.fill v).le
  refine ⟨d ∘ fillG e,⟨t.comp h,?_⟩,?_⟩
  · exact funext fun v => m.indep i j k (fillAt m.inj (back e v))
  intro a w
  exact funext fun v => (congrArg a (fillAt m.inj v)).symm.trans (congrFun w.2 (fillG e v))

def LGog {L : Type} [CompleteLattice L] (α : X → L) (β : Y → L) (f : X → Y) :=
  ∀ x, α x ≤ β (f x)

def ClassifierG (L : Type) [CompleteLattice L] : Prop :=
  ∃ (Ω : Type) (ω : Ω → L) (tru : Ω), ω tru = ⊤ ∧
    ∀ {X Y : Type} (α : X → L) (β : Y → L) (i : X → Y), LGog α β i → Function.Injective i →
      ∃ χ : Y → Ω, LGog β ω χ ∧ (∀ x, χ (i x) = tru) ∧
        ∀ {Z : Type} (γ : Z → L) (p : Z → Y), LGog γ β p → (∀ z, χ (p z) = tru) →
          ∃! t : Z → X, LGog γ α t ∧ i ∘ t = p


def claim_18 : Prop :=
  ∀ {L X Y Z W : Type} [CompleteLattice L] (α : X → L) (β : Y → L) (γ : Z → L)
    (f : X → Y) (g : Y → Z) (h : Z → W),
    LGog α α id ∧ (LGog α β f → LGog β γ g → LGog α γ (g ∘ f)) ∧
    id ∘ f = f ∧ f ∘ id = f ∧ h ∘ (g ∘ f) = (h ∘ g) ∘ f ∧
    Function.Injective (fun t : {k : X → Y // LGog α β k} => t.val)

theorem prove_claim_18 : claim_18 := fun _ _ _ _ _ _ => ⟨fun _ => le_rfl,fun m n x => (m x).trans (n _),
    rfl,rfl,rfl,fun {_ _} e => Subtype.ext e⟩

def claim_19 : Prop :=
  ∀ {L : Type} [CompleteLattice L], ClassifierG L → Subsingleton L

theorem prove_claim_19 : claim_19 := by
  intro L _ h
  obtain ⟨Ω,ω,tru,_,c⟩ := h
  obtain ⟨χ,_,e,m⟩ := c (fun _ : Unit => ⊥) (fun _ : Unit => ⊤) id
    (fun _ => bot_le) Function.injective_id
  obtain ⟨_,k,_⟩ := m (fun _ : Unit => ⊤) id (fun _ => le_rfl) e
  have v : (⊤ : L) ≤ ⊥ := k.1 ()
  have eq (x : L) : x = ⊥ := bot_unique (le_top.trans v)
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

def claim_20 : Prop :=
  ∀ {L I : Type} [CompleteLattice L] (D : I → Type) (J : I → I → Type)
    (E : ∀ i j, J i j → D i → D j) (w : ∀ i, D i → L),
    (∀ i j a, LGog (w i) (w j) (E i j a)) →
    ∃ (V : Type) (b : V → L) (p : ∀ i, V → D i),
      (∀ i, LGog b (w i) (p i)) ∧ (∀ i j a, E i j a ∘ p i = p j) ∧
      ∀ {Y : Type} (β : Y → L) (f : ∀ i, Y → D i), (∀ i, LGog β (w i) (f i)) →
        (∀ i j a, E i j a ∘ f i = f j) → ∃! k, LGog β b k ∧ ∀ i, p i ∘ k = f i

theorem prove_claim_20 : claim_20 := by
  intro L I _ D J E w _
  let V := {x : ∀ i, D i // ∀ i j a, E i j a (x i) = x j}
  refine ⟨V,fun x => ⨅ i, w i (x.val i),fun i x => x.val i,
    fun i x => iInf_le _ i,fun i j a => funext fun x => x.property i j a,?_⟩
  intro Y β f u e
  refine ⟨fun y => ⟨fun i => f i y,fun i j a => congrFun (e i j a) y⟩,
    ⟨fun y => le_iInf fun i => u i y,fun _ => rfl⟩,?_⟩
  intro g k
  exact funext fun y => Subtype.ext (funext fun i => congrFun (k.2 i) y)

def claim_21 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] [Nontrivial Q] {α : PS Q X} {β : PS Q Y} {f : X → Y},
    Gog α β f → IsoG (upG β) (upG α) (back f) →
    IsoG α β f ∧ Function.Bijective f ∧ β ∘ f = α ∧ ∀ v, LF v β = LF (back f v) α

theorem prove_claim_21 : claim_21 := by
  intro Q X Y _ _ α β f i j
  have e := isoReflect i j
  obtain ⟨g,k,l,r⟩ := e.2
  obtain ⟨t,n,a,_⟩ := j.2
  exact ⟨e,⟨l.injective,r.surjective⟩,funext fun x => isoFlag i k l x,
    fun v => (isoFlag j.1 n a v).symm⟩

def claim_22 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {f g : X → Y} {r : Y → X},
    Gog α β f → Gog α β g → Gog β α r → Function.LeftInverse r f → Function.LeftInverse r g →
    Function.Injective f ∧ Function.Injective g ∧ β ∘ f = α ∧ β ∘ g = α ∧
    ∀ x y, f x = g y → x = y

theorem prove_claim_22 : claim_22 := fun i j k l m => ⟨l.injective,m.injective,funext fun x => isoFlag i k l x,
    funext fun x => isoFlag j k m x,fun x y h => (l x).symm.trans ((congrArg _ h).trans (m y))⟩

def claim_23 : Prop :=
  ∀ {Q X Y Z : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {γ : PS Q Z}
    {f g : X → Y} {e : Z → X}, Gog α β f → Gog α β g →
    EqG α β (fun z : ZoneG f g => α z.val) f g Subtype.val ∧
    (EqG α β γ f g e → Function.Injective e ∧ range e = {x | f x = g x} ∧ α ∘ e = γ)

theorem prove_claim_23 : claim_23 := by
  intro Q X Y Z _ α β γ f g e _ _
  refine ⟨zoneEq ..,fun m => ⟨m.inj,?_,funext m.degree⟩⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact congrFun m.2.1 z
  intro h
  obtain ⟨z,u,_⟩ := m.exists (x := x) h
  exact ⟨z,u⟩

def claim_24 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] {f g : X → Y} {r : Y → X},
    Function.LeftInverse r f → Function.LeftInverse r g → ∀ (p q : PS Q X),
      (∀ x, f x = g x → p x = q x) → ∃ w : PS Q Y, back f w = p ∧ back g w = q ∧
      ∀ y, y ∉ range f → y ∉ range g → w y = ⊤

theorem prove_claim_24 : claim_24 := fun l r _ _ h => bridgeG l r h

def claim_25 : Prop :=
  ∀ {Q X Y Z W : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {γ : PS Q Z}
    {f g : X → Y} {e : Z → X} {r : Y → X}, EqG α β γ f g e →
    Function.LeftInverse r f → Function.LeftInverse r g → ∀ d : PS Q X → W,
    d ∘ back f = d ∘ back g → Function.Surjective (back e : PS Q X → PS Q Z) ∧
    ∀ v w, back e v = back e w → d v = d w

theorem prove_claim_25 : claim_25 := fun m i j _ k => ⟨fun v => ⟨fillG _ v,fillAt m.inj v⟩,fun _ _ => m.indep i j k⟩

def claim_26 : Prop :=
  ∀ {Q X Y Z : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {γ : PS Q Z}
    {f g : X → Y} {e : Z → X}, EqG α β γ f g e → ∀ v,
    back e (fillG e v) = v ∧ upG γ v = upG α (fillG e v) ∧
    ∀ x, x ∉ range e → fillG e v x = ⊤

theorem prove_claim_26 : claim_26 := fun m v => ⟨fillAt m.inj v,m.fill v,fun _ n =>
    top_unique (le_iInf₂ fun z i => False.elim (n ⟨z,i⟩))⟩

def claim_27 : Prop :=
  ∀ {Q X Y Z : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {γ : PS Q Z}
    {f g : X → Y} {e : Z → X} {r : Y → X}, Gog α β f → Gog α β g → Gog β α r →
    Function.LeftInverse r f → Function.LeftInverse r g → EqG α β γ f g e →
    Gog (upG β) (upG α) (back f) ∧ Gog (upG β) (upG α) (back g) ∧
    CoeqG (upG β) (upG α) (upG γ) (back f) (back g) (back e)

theorem prove_claim_27 : claim_27 := fun a b _ i j m => ⟨a.up,b.up,m.coeq i j⟩

def claim_28 : Prop :=
  ∀ {Q X : Type} [GQ Q] {α : PS Q X} {a : DS Q X → X}, DA α a →
    DA (upG (EWeight α a)) peG ∧ ∃ e : X ≃ PS Q (EPoint a),
    DH α (upG (EWeight α a)) a peG e ∧ DH (upG (EWeight α a)) α peG a e.symm

theorem prove_claim_28 : claim_28 := fun m => ⟨peDA _,representsG m⟩

def claim_29 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] [Nontrivial Q] (α : PS Q X) (β : PS Q Y)
    (t : PS Q Y → PS Q X), DH (upG β) (upG α) peG peG t ↔
      ∃! f, Gog α β f ∧ back f = t

theorem prove_claim_29 : claim_29 := by
  intro Q X Y _ _ α β t
  refine ⟨fullG,?_⟩
  rintro ⟨f,⟨k,rfl⟩,_⟩
  exact k.pe

def claim_30 : Prop :=
  ∀ R : Type, Nontrivial R ↔ ∀ X : Type, Function.Injective (@eG X R)

theorem prove_claim_30 : claim_30 := by
  intro R
  constructor
  · intro m X
    exact eGinj
  intro m
  by_contra h
  have s := not_nontrivial_iff_subsingleton.mp h
  exact Bool.false_ne_true (m Bool (a₁ := false) (a₂ := true) (funext fun _ => s.elim _ _))

def setG : SData Set := ⟨Set.image,fun x => {x},sUnion⟩

theorem setLaws : SM setG := by
  refine ⟨fun p => Set.image_id p,fun f g s => Set.image_image g f s,fun _ _ =>
    Set.image_singleton,fun _ _ => Set.image_sUnion,?_,?_,?_⟩
  · intro X p
    exact Set.sUnion_singleton p
  · intro X p
    change ⋃₀ ((fun x => {x}) '' p) = p
    ext x
    simp
  intro X p
  change ⋃₀ (sUnion '' p) = ⋃₀ (⋃₀ p)
  ext x
  simp only [Set.mem_sUnion,Set.mem_image]
  constructor
  · rintro ⟨_,⟨a,m,rfl⟩,n⟩
    obtain ⟨b,i,j⟩ := Set.mem_sUnion.mp n
    exact ⟨b,⟨a,m,i⟩,j⟩
  rintro ⟨b,⟨a,m,i⟩,j⟩
  exact ⟨⋃₀ a,⟨a,m,rfl⟩,Set.mem_sUnion.mpr ⟨b,i,j⟩⟩

noncomputable abbrev boolQ : GQ Prop where
  toCompleteLattice := inferInstance
  toMonoid := {
    one := True
    mul := And
    mul_assoc := fun _ _ _ => propext and_assoc
    one_mul := fun _ => true_and _
    mul_one := fun _ => and_true _ }
  lr p q := q → p
  rr p q := p → q
  lgc x y z := ⟨fun h a b => h ⟨a,b⟩,fun h d => h d.1 d.2⟩
  rgc x y z := ⟨fun h b a => h ⟨a,b⟩,fun h d => h d.2 d.1⟩

noncomputable def kappaG (Q : Type) [GQ Q] {X : Type} (S : Set X) : PS Q X :=
  crispG (fun x : S => x.val)

theorem kappaIn {x : X} {S : Set X} (e : x ∈ S) : kappaG Q S x = 1 := by
  unfold kappaG crispG
  rw [iSup_apply]
  refine le_antisymm (iSup_le fun i => iSup_le fun _ => le_rfl) ?_
  exact le_iSup_of_le (⟨x,e⟩ : S) (pointSelf x 1).ge

theorem kappaOut {x : X} {S : Set X} (e : x ∉ S) : kappaG Q S x = ⊥ := by
  unfold kappaG crispG
  rw [iSup_apply]
  exact bot_unique (iSup_le fun i => iSup_le fun h => False.elim (e (h ▸ i.property)))

theorem oneNotBot (Q : Type) [GQ Q] [Nontrivial Q] : (1 : Q) ≠ ⊥ := by
  intro e
  have v := one_mul (⊤ : Q)
  rw [e,gbl] at v
  exact bot_ne_top v

theorem kappaInj [Nontrivial Q] : Function.Injective (kappaG Q : Set X → PS Q X) := by
  intro A B e
  ext x
  have h : ∀ S T : Set X, kappaG Q S = kappaG Q T → x ∈ S → x ∈ T := by
    intro S T k m
    by_contra t
    exact oneNotBot Q ((kappaIn m).symm.trans ((congrFun k x).trans (kappaOut t)))
  exact ⟨h A B e,h B A e.symm⟩

theorem kappaLF (v : PS Q X) (S : Set X) : LF v (kappaG Q S) = ⨅ x ∈ S, v x :=
  (lfCrisp v (fun x : S => x.val)).trans iInf_subtype

theorem kappaNat (f : X → Y) (s : Set X) : kappaG Q (f '' s) = pushG f (kappaG Q s) := by
  apply gext
  intro v
  rw [lfPush,kappaLF,kappaLF]
  apply eq_of_forall_le_iff
  intro r
  simp only [le_iInf_iff]
  exact ⟨fun u x m => u _ ⟨x,m,rfl⟩,fun u _ ⟨x,m,e⟩ => e ▸ u x m⟩

theorem kappaAtom (x : X) : kappaG Q {x} = atomG x := by
  apply gext
  intro v
  rw [kappaLF,lfAtom]
  simp

theorem kappaFlat (A : Set (Set X)) :
    kappaG Q (⋃₀ A) = flattenG (pushG (kappaG Q) (kappaG Q A)) := by
  apply gext
  intro v
  rw [flatPush,lfMix,kappaLF,kappaLF]
  simp only [kappaLF]
  apply eq_of_forall_le_iff
  intro r
  simp only [le_iInf_iff]
  exact ⟨fun h S i x m => h _ (Set.mem_sUnion.mpr ⟨S,i,m⟩),
    fun h x m => by obtain ⟨S,i,j⟩ := Set.mem_sUnion.mp m; exact h S i x j⟩

theorem kappaSub (Q : Type) [GQ Q] [Nontrivial Q] : SubSG setG (covG Q) (@kappaG Q _) :=
  ⟨fun e => kappaInj e,kappaNat,kappaAtom,kappaFlat⟩

def predSet (X : Type) : Set X ≃ PS Prop X :=
  ⟨fun s => s.Mem,Set.ofPred,fun _ => rfl,fun _ => rfl⟩

theorem kappaBool (s : Set X) : @kappaG Prop boolQ X s = (predSet X) s := by
  let _ := boolQ
  funext x
  by_cases h : x ∈ s
  · exact (kappaIn h).trans (eq_true h).symm
  exact (kappaOut h).trans (eq_false h).symm

theorem boolSurj (X : Type) : Function.Surjective (@kappaG Prop boolQ X) :=
  fun v => ⟨Set.ofPred v,kappaBool _⟩

theorem pushSurj (Q : Type) [GQ Q] {f : X → Y} (h : Function.Surjective f) :
    Function.Surjective (pushG f : PS Q X → PS Q Y) := by
  intro v
  let g := Function.surjInv h
  refine ⟨pushG g v,?_⟩
  rw [pushComp,show f ∘ g = id from funext (Function.surjInv_eq h),pushId]

structure PlainAlg (h : Set X → X) : Prop where
  un : ∀ x, h {x} = x
  mul : ∀ A, h (⋃₀ A) = h (h '' A)

theorem PlainAlg.restrict {h : PS Q X → X} (s : CAlg h) : PlainAlg (h ∘ kappaG Q) := by
  constructor
  · intro x
    exact (congrArg h (kappaAtom x)).trans (s.un x)
  intro A
  simp only [Function.comp_apply,kappaFlat,s.mul,pushComp,kappaNat]
  rfl

theorem PlainAlg.prop {t : Set X → X} (s : PlainAlg t) :
    @CAlg Prop boolQ X (t ∘ Set.ofPred) := by
  let _ := boolQ
  have e : (t ∘ Set.ofPred) ∘ kappaG Prop = t := by
    funext A
    simp only [Function.comp_apply,kappaBool]
    rfl
  constructor
  · intro x
    rw [← kappaAtom]
    exact (congrFun e _).trans (s.un x)
  intro p
  obtain ⟨q,rfl⟩ := pushSurj Prop (boolSurj X) p
  obtain ⟨A,rfl⟩ := boolSurj (Set X) q
  rw [← kappaFlat,pushComp,e,← kappaNat]
  exact (congrFun e _).trans ((s.mul A).trans (congrFun e _).symm)

theorem PlainAlg.complete {t : Set X → X} (s : PlainAlg t) :
    ∃ l : CompleteLattice X, t = @sSup X l.toSupSet := by
  let _ := boolQ
  obtain ⟨l,A,m⟩ := s.prop.action
  refine ⟨l,?_⟩
  funext S
  have e := congrFun m (kappaG Prop S)
  rw [Function.comp_apply,kappaBool] at e
  change t S = A.col (predSet X S) at e
  rw [e,← kappaBool,kappaG,A.crisp,iSup_subtype,sSup_eq_iSup]
  
theorem completePlain [CompleteLattice X] : PlainAlg (sSup : Set X → X) := by
  constructor
  · exact fun _ => csSup_singleton _
  intro A
  apply eq_of_forall_ge_iff
  intro y
  simp only [sSup_le_iff,mem_sUnion,mem_image,forall_exists_index,and_imp]
  constructor
  · intro h _ S i e
    rw [← e,sSup_le_iff]
    exact fun x j => h x S i j
  intro h x S i j
  exact (le_sSup j).trans (h _ S i rfl)

theorem PlainAlg.unique {l m : CompleteLattice X}
    (e : @sSup X l.toSupSet = @sSup X m.toSupSet) : l = m := by
  have eq (x y : X) : @LE.le X l.toLE x y ↔ @LE.le X m.toLE x y := by
    exact (show (@LE.le X l.toLE x y ↔ @sSup X l.toSupSet {x,y} = y) by
      let _ := l
      rw [sSup_pair,sup_eq_right]).trans (by rw [e]; let _ := m; rw [sSup_pair,sup_eq_right])
  rcases l with @⟨A,S,a,I,b,i⟩
  rcases m with @⟨B,T,c,J,d,j⟩
  have eL : A = B := Lattice.ext eq
  subst B
  have eS : S = T := by
    cases S
    cases T
    exact congrArg SupSet.mk e
  subst T
  have eI : I = J := by
    have t : @sInf X I = @sInf X J := funext fun s => (b s).unique (d s)
    cases I
    cases J
    exact congrArg InfSet.mk t
  subst J
  have eB : i = j := Subsingleton.elim _ _
  subst j
  rfl

theorem CAlg.restrict [CompleteLattice X] (A : ActionG Q X) (S : Set X) :
    A.col (kappaG Q S) = sSup S := by
  rw [kappaG,A.crisp,iSup_subtype,sSup_eq_iSup]

def PlainMap (t : Set X → X) (r : Set Y → Y) (f : X → Y) :=
  ∀ S, f (t S) = r (f '' S)

theorem plainHom [CompleteLattice X] [CompleteLattice Y] (f : X → Y) :
    PlainMap sSup sSup f ↔ ∀ {I : Type} (v : I → X), f (⨆ i, v i) = ⨆ i, f (v i) := by
  constructor
  · intro h I v
    have e := h (range v)
    rw [sSup_range,← Set.range_comp,sSup_range] at e
    exact e
  intro h S
  have q := h (fun x : S => x.val)
  rw [iSup_subtype,iSup_subtype,← sSup_eq_iSup,← sSup_image] at q
  exact q

theorem subTransG {S T U : Type → Type} {M : SData S} {N : SData T} {P : SData U}
    {i : {X : Type} → S X → T X} {j : {X : Type} → T X → U X}
    (a : SubSG M N i) (b : SubSG N P j) (s : SM P) :
    SubSG M P (fun x => j (i x)) := by
  refine ⟨fun h => a.inj (b.inj h),?_,?_,?_⟩
  · intro X Y f x
    rw [a.nat,b.nat]
  · intro X x
    rw [a.unit,b.unit]
  intro X H
  rw [a.mult,b.mult,b.nat]
  exact congrArg P.mu (s.comp _ _ _)


def claim_31 : Prop :=
  SM setG

theorem prove_claim_31 : claim_31 := setLaws

def claim_32 : Prop :=
  (∀ {X Y : Type} (f : X → Y) (s : Set Y), predSet X (f ⁻¹' s) =
      back f (predSet Y s)) ∧
  (∀ {X Y : Type} (p : X → PS Prop Y), flipG (flipG p) = p) ∧
  (∀ {X Y Z W : Type} (p : X → PS Prop Y) (f : Z → X) (g : W → Y),
    flipG (back g ∘ p ∘ f) = back f ∘ flipG p ∘ g) ∧ SM (doubleG Prop)

theorem prove_claim_32 : claim_32 := ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl,doubleLaws _⟩

def claim_33 : Prop :=
  (∀ {X : Type} (t : Set X → X), PlainAlg t ↔
    ∃! l : CompleteLattice X, t = @sSup X l.toSupSet) ∧
  (∀ {X Y : Type} [CompleteLattice X] [CompleteLattice Y] (f : X → Y),
    PlainMap sSup sSup f ↔ ∀ {I : Type} (v : I → X), f (⨆ i, v i) = ⨆ i, f (v i))

theorem prove_claim_33 : claim_33 := by
  refine ⟨?_,plainHom⟩
  intro X t
  constructor
  · intro s
    obtain ⟨l,e⟩ := s.complete
    exact ⟨l,e,fun _ k => PlainAlg.unique (k.symm.trans e)⟩
  rintro ⟨l,rfl,_⟩
  exact completePlain

def claim_34 : Prop :=
  ∀ {X : Type} {d : DS Prop X → X}, DAlg d →
    Nonempty (CompleteAtomicBooleanAlgebra X) ∧
    ∃ (Y : Type) (e : X ≃ PS Prop Y), DMap d peG e ∧ DMap peG d e.symm

theorem prove_claim_34 : claim_34 := by
  intro X d s
  let _ := boolQ
  have a : DA (fun _ : X => (⊤ : Prop)) d := ⟨s,fun _ => le_top⟩
  obtain ⟨e,i,j⟩ := representsG a
  exact ⟨⟨(e.trans (predSet _).symm).completeAtomicBooleanAlgebra⟩,_,e,i.2,j.2⟩

def claim_35 : Prop :=
  (∀ X : Type, DAlg (@peG X Prop)) ∧
  (∀ {X Y : Type} (f : X → Y), DMap peG peG (back f : PS Prop Y → PS Prop X)) ∧
  (∀ {X Y : Type} {t : PS Prop Y → PS Prop X},
    DMap peG peG t → ∃! f : X → Y, back f = t) ∧
  ∀ {X : Type} {d : DS Prop X → X}, DAlg d →
    ∃ (Y : Type) (e : X ≃ PS Prop Y), DMap d peG e ∧ DMap peG d e.symm

theorem prove_claim_35 : claim_35 := ⟨fun _ => peAlg,fun _ _ => rfl,fun h => inducedMap h,fun s => (prove_claim_34 s).2⟩

def claim_36 : Prop :=
  ∀ {Q : Type} [GQ Q] [Nontrivial Q], SubSG setG (covG Q) (@kappaG Q _) ∧
    ∀ {X : Type} (S : Set X) (x : X),
      (x ∈ S → kappaG Q S x = 1) ∧ (x ∉ S → kappaG Q S x = ⊥)

theorem prove_claim_36 : claim_36 := ⟨kappaSub _,fun _ _ => ⟨fun m => kappaIn m,fun m => kappaOut m⟩⟩

def claim_37 : Prop :=
  @SubSG Set (PS Prop) setG (@covG Prop boolQ) (@kappaG Prop boolQ) ∧
    ∀ X : Type, Function.Bijective (@kappaG Prop boolQ X)

theorem prove_claim_37 : claim_37 := by
  let _ := boolQ
  exact ⟨kappaSub _,fun X => ⟨fun {_ _} e => kappaInj e,boolSurj X⟩⟩

def claim_38 : Prop :=
  ∃ j : {X : Type} → Set X → DS Prop X, SubSG setG (doubleG Prop) j

theorem prove_claim_38 : claim_38 := by
  let _ := boolQ
  exact ⟨_,subTransG (kappaSub Prop) (upSub Prop) (doubleLaws Prop)⟩

noncomputable def circleG (α p : PS Q X) : Q := ⨆ x, p x * α x

theorem circleAtom (α : PS Q X) (x : X) : circleG α (atomG x) = α x :=
  congrFun (atomMix x (fun y _ => α y : X → Unit → Q)) ()

theorem circlePush (β : PS Q Y) (f : X → Y) (v : PS Q X) :
    circleG β (pushG f v) = circleG (back f β) v :=
  congrFun (mixPush f v (fun y _ => β y : Y → Unit → Q)) ()

theorem circleFlat (α : PS Q X) (F : DS Q X) :
    circleG α (flattenG F) = circleG (circleG α) F :=
  congrFun (mixLaw F id (fun x _ => α x : X → Unit → Q)) ()

theorem Gog.circle (h : Gog α β f) : Gog (circleG α) (circleG β) (pushG f) := by
  intro p
  rw [circlePush]
  exact iSup_mono fun x => gmr (p x) (h x)

theorem circleMonad (Q : Type) [GQ Q] : GMonad (covG Q) (@circleG Q _) :=
  ⟨covLaws,Gog.circle,fun α x => (circleAtom α x).ge,fun α F => (circleFlat α F).ge⟩

theorem downBot (α : PS Q X) : downG α ⊥ = ⊤ :=
  top_unique (lf.mpr fun _ => (gbr _).le.trans bot_le)

theorem circleBot (α : PS Q X) : circleG α ⊥ = ⊥ :=
  bot_unique (iSup_le fun _ => (gbl _).le)

noncomputable def stdAct (Q X : Type) [GQ Q] : ActionG Q (PS Q X) where
  act p v x := p * v x
  one _ := funext fun _ => one_mul _
  assoc _ _ _ := funext fun _ => (mul_assoc ..).symm
  ls f v := by
    funext x
    rw [iSup_apply,gsi]
  rs p f := by
    funext x
    rw [iSup_apply,iSup_apply,gis]

theorem stdOrd (v w : PS Q X) : (stdAct Q X).ord v w = LF w v := by
  apply eq_of_forall_le_iff
  intro r
  rw [← ActionG.gc,lf]
  exact Iff.rfl

theorem stdCol (F : DS Q X) : (stdAct Q X).col F = flattenG F := by
  funext x
  rw [ActionG.col,iSup_apply]
  rfl

theorem LatticeG.invert (s : LatticeG o h) :
    ∃ (l : CompleteLattice X) (A : @ActionG Q X _ l),
    (∀ x y, @LE.le X l.toLE x y ↔ 1 ≤ o x y) ∧
    (∀ r x, A.act r x = h (pointG x r)) ∧ A.ord = o ∧ A.col = h := by
  let _ := s.lat
  have k : ∀ x y : X, x ≤ y ↔ 1 ≤ o x y := fun _ _ => Iff.rfl
  let A := s.action k
  have e : InducesG o A := s.tensor k
  have v := A.lattice
  rw [← e.ident] at v
  exact ⟨s.lat,A,k,fun _ _ => rfl,e.ident.symm,v.same s⟩

theorem CAlg.recovers (s : CAlg h) :
    ∃ (l : CompleteLattice X) (A : @ActionG Q X _ l),
      (∀ r x, A.act r x = h (pointG x r)) ∧
      (∀ S : Set X, h (kappaG Q S) = @sSup X l.toSupSet S) ∧ h = A.col := by
  obtain ⟨l,A,_,k,_,e⟩ := s.toOrd.invert
  exact ⟨l,A,k,fun S => (congrFun e.symm _).trans (CAlg.restrict A S),e.symm⟩

def claim_39 : Prop :=
  ∀ {Q X Y Z : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {f : X → Y},
    Gog α β f → Gog (downG α) (downG β) (pushG f) ∧
      (∀ v : PS Q X, pushG id v = v) ∧
      (∀ (g : Y → Z) (v : PS Q X), pushG g (pushG f v) = pushG (g ∘ f) v) ∧
      ∀ v, LF α v ≤ LF (pushG f α) (pushG f v) ∧ LF (pushG f α) (pushG f v) ≤ LF β (pushG f v)

theorem prove_claim_39 : claim_39 := by
  intro Q X Y Z _ α β f m
  exact ⟨m.down,pushId,pushComp f,fun v => ⟨(prove_claim_2 f v α β).1.2,
    lf.mpr fun y => (lf.mp le_rfl y).trans (pushLe.mpr m y)⟩⟩

def claim_40 : Prop :=
  ∀ {Q : Type} [GQ Q], SM (covG Q)

theorem prove_claim_40 : claim_40 := covLaws

def claim_41 : Prop :=
  ∀ {Q : Type} [GQ Q], GMonad (covG Q) (@downG Q _)

theorem prove_claim_41 : claim_41 := isCovG _

def claim_42 : Prop :=
  ∀ {Q : Type} [GQ Q], GMonad (covG Q) (@circleG Q _) ∧
    ∀ {X : Type} (α : PS Q X), (∀ x, circleG α (atomG x) = α x) ∧
      ∀ F, circleG α (flattenG F) = circleG (circleG α) F

theorem prove_claim_42 : claim_42 := ⟨circleMonad _,fun α => ⟨circleAtom α,circleFlat α⟩⟩

def claim_43 : Prop :=
  ∀ {Q X : Type} [GQ Q] [Nontrivial Q] (α : PS Q X),
    downG α ⊥ = ⊤ ∧ circleG α ⊥ = ⊥ ∧ downG α ≠ circleG α

theorem prove_claim_43 : claim_43 := fun α => ⟨downBot α,circleBot α,fun h => top_ne_bot
    ((downBot α).symm.trans ((congrFun h ⊥).trans (circleBot α)))⟩

def claim_44 : Prop :=
  ∀ {Q X : Type} [GQ Q] (α : PS Q X) (h : PS Q X → X),
    UAlg α h ↔ (∀ x, h (atomG x) = x) ∧
    (∀ p, h (flattenG p) = h (pushG h p)) ∧ Gog (downG α) α h

theorem prove_claim_44 : claim_44 := fun _ _ => ⟨fun k => ⟨k.1.un,k.1.mul,k.2⟩,fun k => ⟨⟨k.1,k.2.1⟩,k.2.2⟩⟩

def claim_45 : Prop :=
  ∀ {Q X : Type} [GQ Q] {o : OrdG Q X},
    (∀ x, 1 ≤ o x x) → (∀ x y, 1 ≤ o x y → 1 ≤ o y x → x = y) →
    ∀ (p : PS Q X) (a b : X), (∀ y, o a y = LF (fun x => o x y) p) →
      (∀ y, o b y = LF (fun x => o x y) p) → a = b

theorem prove_claim_45 : claim_45 := by
  intro Q X _ o refl sep p a b ha hb
  exact sep a b (by rw [ha,← hb]; exact refl b) (by rw [hb,← ha]; exact refl a)

def claim_46 : Prop :=
  ∀ {Q X : Type} [GQ Q], (∀ r (v : PS Q X) x, (stdAct Q X).act r v x = r * v x) ∧
    (∀ v w : PS Q X, (stdAct Q X).ord v w = LF w v) ∧
    (∀ F : DS Q X, (stdAct Q X).col F = flattenG F)

theorem prove_claim_46 : claim_46 := ⟨fun _ _ _ => rfl,stdOrd,stdCol⟩

def claim_47 : Prop :=
  ∀ {Q X : Type} [GQ Q] [CompleteLattice X] (A : ActionG Q X),
    LatticeG A.ord A.col ∧ (∀ x y, x ≤ y ↔ 1 ≤ A.ord x y) ∧
    (∀ r x, A.col (pointG x r) = A.act r x) ∧
    (∀ p, A.col p = ⨆ x, A.act (p x) x) ∧ InducesG A.ord A

theorem prove_claim_47 : claim_47 := fun A => ⟨A.lattice,A.ord1,A.tensor,fun _ => rfl,A.gc⟩

def claim_48 : Prop :=
  ∀ {Q X : Type} [GQ Q] {o : OrdG Q X} {h : PS Q X → X}, LatticeG o h →
    ∃ (l : CompleteLattice X) (A : @ActionG Q X _ l),
    (∀ x y, @LE.le X l.toLE x y ↔ 1 ≤ o x y) ∧
    (∀ r x, A.act r x = h (pointG x r)) ∧ A.ord = o ∧ A.col = h

theorem prove_claim_48 : claim_48 := fun e => e.invert

def claim_49 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] [CompleteLattice X] [CompleteLattice Y]
    (A : ActionG Q X) (B : ActionG Q Y) (f : X → Y),
    ModMapG A B f ↔ LeftG A.ord B.ord f

theorem prove_claim_49 : claim_49 := fun A B f => (A.maps B f).symm.trans (A.lattice.adj B.lattice f)

def claim_50 : Prop :=
  ∀ {Q X : Type} [GQ Q] (h : PS Q X → X), CAlg h ↔ ∃! o, LatticeG o h

theorem prove_claim_50 : claim_50 := fun _ => ⟨fun s => ⟨_,s.toOrd,fun _ t => t.canon⟩,fun ⟨_,t,_⟩ => t.alg⟩

def claim_51 : Prop :=
  ∀ {Q X : Type} [GQ Q] {h : PS Q X → X}, CAlg h →
    PlainAlg (h ∘ kappaG Q) ∧ ∃ (l : CompleteLattice X) (A : @ActionG Q X _ l),
      (∀ r x, A.act r x = h (pointG x r)) ∧
      (∀ S : Set X, h (kappaG Q S) = @sSup X l.toSupSet S) ∧ h = A.col

theorem prove_claim_51 : claim_51 := fun m => ⟨PlainAlg.restrict m,m.recovers⟩

def claim_52 : Prop :=
  ∀ {Q X : Type} [GQ Q] (α : PS Q X) (h : PS Q X → X),
    Gog (downG α) α h ↔ ∀ r p, (∀ x, r * p x ≤ α x) → r ≤ α (h p)

theorem prove_claim_52 : claim_52 := fun _ _ => ⟨fun m _ p i => (lf.mpr i).trans (m p),fun m p => m _ p (lf.mp le_rfl)⟩

theorem upTest : (∀ {X : Type} (α : PS Q X), upG α = dagG α) ↔ IsCommG Q := by
  refine ⟨?_,fun s {_} α => upDag s α⟩
  intro e
  apply (prove_claim_16 (Q := Q)).mpr
  intro x y
  have v := congrFun (e (fun _ : Unit => x)) (fun _ => y)
  simpa only [upG,dagG,LF,RF,iInf_const] using v

theorem pullG {A B C D : Type} (f : A → C) (h : A → B) (j : C → D) (g : B → D)
    (co : j ∘ f = g ∘ h)
    (pb : ∀ b c, j c = g b → ∃ a, h a = b ∧ f a = c) (v : PS Q C) :
    pushG h (back f v) = back g (pushG j v) := by
  funext b
  refine le_antisymm (iSup₂_le fun a i => ?_) (iSup₂_le fun c k => ?_)
  · have m : j (f a) = g b := (congrFun co a).trans (congrArg g i)
    exact le_iSup₂_of_le (f a) m le_rfl
  obtain ⟨a,p,rfl⟩ := pb b c k
  exact le_iSup₂_of_le a p le_rfl

theorem upBottom (p : PS Q X) : upG (⊥ : PS Q X) p = ⊤ :=
  top_unique (lf.mpr fun _ => (gbr _).le.trans bot_le)

theorem downSingleton : downG (fun _ : Unit => (⊥ : Q)) (atomG ()) = ⊥ :=
  lfAtom _ _

theorem notInterchange (Q : Type) [GQ Q] [Nontrivial Q] :
    ¬ Gog (upG (fun _ : Unit => (⊥ : Q))) (downG (fun _ : Unit => ⊥)) id := by
  intro h
  have e := h (atomG ())
  rw [id,downSingleton,show (fun _ : Unit => (⊥ : Q)) = (⊥ : PS Q Unit) from rfl,
    upBottom] at e
  exact top_ne_bot (top_unique e).symm

theorem preSquare (F : DS Q X) :
    dmG (upG (pushG upG F)) = upG (flattenG F) :=
  (congrArg dmG (upNat upG F)).trans (upMult F).symm

theorem rightUnitG (F : DS Q X) (p : PS Q X) :
    LF (eG p) (pushG upG F) = LF (downG p) F := lfPush .. 

theorem gfilterMono (F : FilterSetG Q X) : Monotone F.val := F.property.mono

theorem allFilterLe (x : X) (p : PS Q X) (r : Q)
    (h : ∀ F : FilterSetG Q X, r ≤ F.val p) : r ≤ p x :=
  h (fuG x)

theorem filterEmpty [Nontrivial Q] [IsEmpty X] : IsEmpty (FilterSetG Q X) := by
  refine ⟨fun F => ?_⟩
  have e : (fun _ : X => (⊤ : Q)) = (fun _ => ⊥) := funext isEmptyElim
  exact top_ne_bot ((F.property.const ⊤).symm.trans
    ((congrArg F.val e).trans (F.property.const ⊥)))

theorem fuInj [Nontrivial Q] : Function.Injective (fuG : X → FilterSetG Q X) :=
  fun _ _ i => eGinj (R := Q) (congrArg Subtype.val i)

def claim_53 : Prop :=
  ∀ {Q X Y Z : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {f : X → Y},
    Gog α β f → (∀ p : PS Q X, back id p = p) ∧
    (∀ (g : Y → Z) (v : PS Q Z), back (g ∘ f) v = back f (back g v)) ∧
    ∀ v, LF v β ≤ LF v (pushG f α) ∧ LF v (pushG f α) = LF (back f v) α

theorem prove_claim_53 : claim_53 := by
  intro Q X Y Z _ α β f m
  exact ⟨fun _ => rfl,fun _ _ => rfl,fun v => ⟨lf.mpr fun y =>
    (gmr _ (pushLe.mpr m y)).trans (lf.mp le_rfl y),lfPush ..⟩⟩

def claim_54 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] (α : PS Q X) (β : PS Q Y) (v : X → PS Q Y),
    (Gog α (upG β) v ↔ ∀ x y, α x * β y ≤ v x y) ∧
    ((∀ x y, α x * β y ≤ v x y) ↔ Gog β (dagG α) (flipG v))

theorem prove_claim_54 : claim_54 := fun _ _ _ => ⟨⟨fun m x => lf.mp (m x),fun h x => lf.mpr (h x)⟩,
    ⟨fun h y => rf.mpr fun x => h x y,fun m x y => rf.mp (m y) x⟩⟩

def claim_55 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] (α : PS Q X) (f : X → Y), Gog α (dblG α) eG ∧
    Gog α (dagG (upG α)) eG ∧ (∀ x, ddG f (eG x : DS Q X) = eG (f x)) ∧
    ∀ v : PS Q X, back eG (eG v) = v

theorem prove_claim_55 : claim_55 := fun α _ => ⟨unG α,coG α,fun _ => rfl,fun _ => rfl⟩

def claim_56 : Prop :=
  ∀ {Q : Type} [GQ Q], GMonad (doubleG Q) (@dblG Q _) ∧
    ∀ {X : Type} (α : PS Q X) (F : DS Q X) (H : DS Q (DS Q X)),
      dblG α F = (⨅ p, lr (F p) (RF α p)) ∧ dmG H = back eG H

theorem prove_claim_56 : claim_56 := ⟨isDoubleG _,fun _ _ _ => ⟨rfl,rfl⟩⟩

def claim_57 : Prop :=
  ∀ {R X Y : Type} (p : X → PS R Y),
    flipG (flipG p) = p ∧ (∀ v : PS R X, back eG (eG v) = v) ∧
    ∀ {Z W : Type} (f : Z → X) (g : W → Y), flipG (back g ∘ p ∘ f) = back f ∘ flipG p ∘ g

theorem prove_claim_57 : claim_57 := fun _ => ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩

def claim_58 : Prop :=
  ∀ R : Type, SM (doubleG R) ∧ ∀ {X Y : Type} (f : X → Y)
      (F : DS R X) (H : DS R (DS R X)) (p : PS R Y) (v : PS R X),
      ddG f F p = F (p ∘ f) ∧ dmG H v = H (fun L => L v)

theorem prove_claim_58 : claim_58 := fun _ => ⟨doubleLaws _,fun _ _ _ _ _ => ⟨rfl,rfl⟩⟩

def claim_59 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {f : X → Y},
    Gog α β f → Gog (upG β) (upG α) (back f) ∧ Gog (dagG β) (dagG α) (back f) ∧
      Gog (dblG α) (dblG β) ((doubleG Q).mp f) ∧
      Gog α (dblG α) (doubleG Q).un ∧ Gog (dblG (dblG α)) (dblG α) (doubleG Q).mu

theorem prove_claim_59 : claim_59 := fun s => ⟨s.up,s.dag,s.dbl,unG _,mulG _⟩

def claim_60 : Prop :=
  ∀ {Q : Type} [GQ Q], (∀ {X : Type} (α : PS Q X), upG α = dagG α) ↔ IsCommG Q

theorem prove_claim_60 : claim_60 := upTest

def claim_61 : Prop :=
  ∀ R : Type, SM (doubleG R)

theorem prove_claim_61 : claim_61 := doubleLaws

def claim_62 : Prop :=
  ∀ {Q A B C D : Type} [GQ Q] (f : A → C) (h : A → B) (j : C → D) (g : B → D),
    j ∘ f = g ∘ h → (∀ b c, j c = g b → ∃! a, h a = b ∧ f a = c) →
    ∀ v : PS Q C, pushG h (back f v) = back g (pushG j v)

theorem prove_claim_62 : claim_62 := fun f h j g e s => pullG f h j g e fun b c p => (s b c p).exists

def claim_63 : Prop :=
  ∀ {Q : Type} [GQ Q] [Nontrivial Q],
    ¬ Gog (upG (fun _ : Unit => (⊥ : Q))) (downG (fun _ : Unit => ⊥)) id

theorem prove_claim_63 : claim_63 := notInterchange _

def claim_64 : Prop :=
  ∀ {Q X : Type} [GQ Q], IsCommG Q → ∀ p v : PS Q X,
    RF p v = LF v p ∧ LF v p = upG p v

theorem prove_claim_64 : claim_64 := fun s p v => ⟨(congrFun (upDag s p) v).symm,rfl⟩

def claim_65 : Prop :=
  ∀ {Q X : Type} [GQ Q], IsCommG Q → ∀ α p : PS Q X, downG α p = dblG α (upG p)

theorem prove_claim_65 : claim_65 := fun s α p => (upWeight s α p).symm

def claim_66 : Prop :=
  ∀ {Q X : Type} [GQ Q], IsCommG Q →
    (∀ (α : PS Q X) (F : DS Q X), (∀ p v, LF v p ≤ lr (F v) (F p)) → dblG α F = F α) ∧
    ∀ w p v : PS Q X, LF v p ≤ lr (upG w v) (upG w p)

theorem prove_claim_66 : claim_66 := fun s => ⟨dblEq s,fun w p v => (lgc ..).mp (lfTrans w p v)⟩

def claim_67 : Prop :=
  ∀ {Q X Y : Type} [GQ Q], IsCommG Q → ∀ α : PS Q X, Gog (downG α) (dblG α) upG ∧
    (∀ x : X, upG (atomG x : PS Q X) = eG x) ∧
    ∀ v w : Y → PS Q X, upG ∘ v = upG ∘ w → v = w

theorem prove_claim_67 : claim_67 := fun s α => ⟨fun p => (upWeight s α p).ge,upUnit,fun _ _ e =>
    funext fun x => upInj (congrFun e x)⟩

def claim_68 : Prop :=
  ∀ {Q X : Type} [GQ Q] (F : DS Q X),
    upG (pushG upG F) = ddG upG (upG F) ∧
    dmG (upG (pushG upG F)) = upG (flattenG F) ∧
    ∀ p : PS Q X, LF (eG p) (pushG upG F) = LF (downG p) F

theorem prove_claim_68 : claim_68 := fun F => ⟨upNat _ _,preSquare F,rightUnitG F⟩

noncomputable def swG (α : PS Q X) (S : Set X) := ⨅ x ∈ S, α x

theorem swKappa (α : PS Q X) (S : Set X) : swG α S = downG α (kappaG Q S) :=
  (kappaLF α S).symm

theorem setWeight (Q : Type) [GQ Q] : GMonad setG (@swG Q _) := by
  refine ⟨setLaws,?_,?_,?_⟩
  · intro X Y α β f m S
    change swG α S ≤ swG β (f '' S)
    rw [swKappa,swKappa,kappaNat]
    exact m.down _
  · intro X α x
    change α x ≤ swG α {x}
    rw [swKappa,kappaAtom]
    exact (prove_claim_4 α).1 x
  intro X α A
  change swG (swG α) A ≤ swG α (⋃₀ A)
  rw [swKappa,swKappa,kappaFlat,lfFlat,downG,downG,lfPush]
  have e : back (kappaG Q) (downG α) = swG α := funext fun S => (swKappa α S).symm
  rw [e]

def listG : SData List := ⟨List.map,fun x => [x],List.flatten⟩

theorem listLaws : SM listG := by
  refine ⟨fun _ => List.map_id _,fun _ _ _ => List.map_map,fun _ _ => rfl,
    fun _ _ => List.map_flatten,?_,?_,fun _ => List.flatten_flatten.symm⟩
  · intro X x
    change [x].flatten = x
    simp
  intro X x
  change (x.map fun a => [a]).flatten = x
  induction x with
  | nil => rfl
  | cons a x e => simp [e]

noncomputable def lwG (α : PS Q X) (L : List X) := ⨅ x ∈ L, α x

theorem listWeight (Q : Type) [GQ Q] : GMonad listG (@lwG Q _) := by
  refine ⟨listLaws,?_,?_,?_⟩
  · intro X Y α β f h L
    apply le_iInf₂
    intro y k
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp k
    exact (show lwG α L ≤ α x from iInf₂_le_of_le x a le_rfl).trans (h x)
  · intro X α x
    change α x ≤ lwG α [x]
    simp [lwG]
  intro X α L
  apply le_iInf₂
  intro x k
  obtain ⟨s,m,n⟩ := List.mem_flatten.mp k
  exact iInf₂_le_of_le s m (iInf₂_le_of_le x n le_rfl)

structure FibG (Q : Type) [GQ Q] where
  obj : {X : Type} → PS Q X → Type
  wt : {X : Type} → (α : PS Q X) → PS Q (obj α)
  mp : {X Y : Type} → {α : PS Q X} → {β : PS Q Y} → {f : X → Y} → Gog α β f → obj α → obj β
  un : {X : Type} → (α : PS Q X) → X → obj α
  mu : {X : Type} → (α : PS Q X) → obj (wt α) → obj α
  gmp : ∀ {X Y : Type} {α : PS Q X} {β : PS Q Y} {f : X → Y} (m : Gog α β f),
    Gog (wt α) (wt β) (mp m)
  gun : ∀ {X : Type} (α : PS Q X), Gog α (wt α) (un α)
  gmu : ∀ {X : Type} (α : PS Q X), Gog (wt (wt α)) (wt α) (mu α)

structure FibLaws (T : FibG Q) : Prop where
  ident : ∀ {X : Type} (α : PS Q X) (v : T.obj α),
    T.mp (show Gog α α id from fun _ => le_rfl) v = v
  comp : ∀ {X Y Z : Type} {α : PS Q X} {β : PS Q Y} {γ : PS Q Z} {f : X → Y}
    {g : Y → Z} (m : Gog α β f) (n : Gog β γ g) (v : T.obj α), T.mp n (T.mp m v) = T.mp (m.comp n) v
  unNat : ∀ {X Y : Type} {α : PS Q X} {β : PS Q Y} {f : X → Y} (m : Gog α β f) x,
    T.mp m (T.un α x) = T.un β (f x)
  muNat : ∀ {X Y : Type} {α : PS Q X} {β : PS Q Y} {f : X → Y}
    (m : Gog α β f) (v : T.obj (T.wt α)), T.mp m (T.mu α v) = T.mu β (T.mp (T.gmp m) v)
  left : ∀ {X : Type} (α : PS Q X) (v : T.obj α), T.mu α (T.un (T.wt α) v) = v
  right : ∀ {X : Type} (α : PS Q X) (v : T.obj α), T.mu α (T.mp (T.gun α) v) = v
  assoc : ∀ {X : Type} (α : PS Q X) (v : T.obj (T.wt (T.wt α))),
    T.mu α (T.mp (T.gmu α) v) = T.mu α (T.mu (T.wt α) v)

def LowG (α : PS Q X) : Prop := ∀ x, α x = ⊥

def LowObj (α : PS Q X) := LowG α → X

noncomputable def lowWeight (α : PS Q X) (v : LowObj α) : Q :=
  ⨅ p : LowG α, α (v p)

theorem Gog.low (m : Gog α β f) (h : LowG β) : LowG α :=
  fun x => bot_unique ((m x).trans_eq (h _))

theorem liftLow (h : LowG α) : LowG (lowWeight α) :=
  fun v => bot_unique (iInf_le_of_le h (h (v h)).le)

noncomputable def lowMonad (Q : Type) [GQ Q] : FibG Q where
  obj := LowObj
  wt := lowWeight
  mp := fun {_ _ _ β f} m v (s : LowG β) => f (v (m.low s))
  un := fun _ x _ => x
  mu := fun _ v p => v (liftLow p) p
  gmp := fun m _ => le_iInf fun p => iInf_le_of_le (m.low p) (m _)
  gun := fun _ _ => le_iInf fun _ => le_rfl
  gmu := fun _ _ => le_iInf fun p => iInf_le_of_le (liftLow p) (iInf_le _ p)

theorem lowLaws (Q : Type) [GQ Q] : FibLaws (lowMonad Q) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩

theorem noUniform [Nontrivial Q] :
    ¬ ∃ T : Type → Type, ∀ {X : Type} (α : PS Q X), Nonempty (LowObj α ≃ T X) := by
  rintro ⟨T,v⟩
  obtain ⟨l⟩ := v (fun _ : Bool => ⊥)
  obtain ⟨r⟩ := v (fun _ : Bool => ⊤)
  let e := l.trans r.symm
  have k : e (fun _ => false) = e (fun _ => true) :=
    funext fun h => False.elim (top_ne_bot (h false))
  exact Bool.false_ne_true (congrFun (e.injective k) (fun _ => rfl))

def claim_69 : Prop :=
  ∀ {Q X : Type} [GQ Q] {F : DS Q X}, FilterG F → Monotone F ∧
    (∀ v w, F (v ⊓ w) = F v ⊓ F w) ∧ ∀ r, F (fun _ => r) = r

theorem prove_claim_69 : claim_69 := fun m => ⟨m.mono,m.meet,m.const⟩

def claim_70 : Prop :=
  ∀ {Q X Y Z : Type} [GQ Q] (f : X → Y) (g : Y → Z) (F : FilterSetG Q X),
    FilterG (ddG f F.val) ∧ fmG id F = F ∧ fmG g (fmG f F) = fmG (g ∘ f) F

theorem prove_claim_70 : claim_70 := fun f _ F => ⟨filterPush F.property f,rfl,rfl⟩

def claim_71 : Prop :=
  ∀ {Q X : Type} [GQ Q] (H : FilterSetG Q (FilterSetG Q X)) (v w : PS Q X),
    LF w v ≤ LF (hatG w) (hatG v) ∧
    LF (hatG w) (hatG v) ≤ lr (sigG H.val w) (sigG H.val v)

theorem prove_claim_71 : claim_71 := fun H v w => ⟨le_iInf fun F => F.property.f3 v w,H.property.f3 _ _⟩

def claim_72 : Prop :=
  ∀ {Q X : Type} [GQ Q] (H : FilterSetG Q (FilterSetG Q X)),
    fiG (fsG H) = dmG (ddG fiG (fiG H)) ∧
    fiG (fsG H) = dmG (fiG (fmG fiG H)) ∧ fiG (fsG H) = sigG H.val

theorem prove_claim_72 : claim_72 := fun _ => ⟨rfl,rfl,rfl⟩

def claim_73 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] (f : X → Y) (x : X), FilterG (eG x : DS Q X) ∧
    fiG (fuG x : FilterSetG Q X) = eG x ∧ fmG f (fuG x : FilterSetG Q X) = fuG (f x)

theorem prove_claim_73 : claim_73 := fun _ x => ⟨filterPt x,rfl,rfl⟩

def claim_74 : Prop :=
  ∀ {Q : Type} [GQ Q], SM (filtG Q) ∧ SubSG (filtG Q) (doubleG Q) (@fiG Q _)

theorem prove_claim_74 : claim_74 := ⟨filtLaws _,filtSub _⟩

def claim_75 : Prop :=
  ∀ {Q X Y : Type} [GQ Q] {α : PS Q X} {β : PS Q Y} {f : X → Y}, Gog α β f →
    Gog (fwG α) (dblG α) fiG ∧ Gog (fwG α) (fwG β) (fmG f) ∧
    ∀ F : FilterSetG Q X, fwG α F = ⨅ p, lr (F.val p) (⨅ x, rr (α x) (p x))

theorem prove_claim_75 : claim_75 := fun m => ⟨fun _ => le_rfl,fun F => m.dbl F.val,fun _ => rfl⟩

def claim_76 : Prop :=
  ∀ {Q : Type} [GQ Q], GMonad setG (@swG Q _) ∧
    ∀ {X : Type} (α : PS Q X) (S : Set X), swG α S = downG α (kappaG Q S)

theorem prove_claim_76 : claim_76 := ⟨setWeight _,swKappa⟩

def claim_77 : Prop :=
  ∀ {Q : Type} [GQ Q], GMonad listG (@lwG Q _) ∧
    (∀ {X : Type} (α : PS Q X), lwG α [] = ⊤)

theorem prove_claim_77 : claim_77 := ⟨listWeight _,fun _ => by simp [lwG]⟩

def claim_78 : Prop :=
  ∀ {Q : Type} [GQ Q] [Nontrivial Q], ∃ F : FibG Q, FibLaws F ∧
    ¬ ∃ T : Type → Type, ∀ {X : Type} (α : PS Q X), Nonempty (F.obj α ≃ T X)

theorem prove_claim_78 : claim_78 := by
  intro Q _ _
  exact ⟨lowMonad Q,lowLaws Q,noUniform⟩

structure FilterLaw (F : DS Prop X) : Prop where
  unit : F (fun _ => True)
  meet : ∀ p q, F (fun x => p x ∧ q x) ↔ F p ∧ F q

theorem FilterLaw.mono {F : DS Prop X} (s : FilterLaw F)
    {v w : PS Prop X} (h : ∀ x, v x → w x) (p : F v) : F w := by
  have e : (fun x => v x ∧ w x) = v :=
    funext fun x => propext ⟨And.left,fun i => ⟨i,h x i⟩⟩
  exact ((s.meet v w).mp (e.symm ▸ p)).2

def ValidF (proper ultra : Prop) (F : DS Prop X) : Prop :=
  FilterLaw F ∧ (proper → ¬ F (fun _ => False)) ∧
  (ultra → ∀ v, F (fun x => ¬v x) ↔ ¬F v)

abbrev Choices (proper ultra : Prop) (X : Type) := {F : DS Prop X // ValidF proper ultra F}

variable {p0 u0 : Prop}

def probeF (v : PS Prop X) (F : Choices p0 u0 X) := F.val v

theorem validPush (f : X → Y) (F : Choices p0 u0 X) : ValidF p0 u0 (ddG f F.val) :=
  ⟨⟨F.property.1.unit,fun p q => F.property.1.meet (back f p) (back f q)⟩,
    F.property.2.1,fun u v => F.property.2.2 u (back f v)⟩

theorem validPt (p u : Prop) (x : X) : ValidF p u (eG x) :=
  ⟨⟨True.intro,fun _ _ => Iff.rfl⟩,fun _ => id,fun _ _ => Iff.rfl⟩

theorem validDiag (H : Choices p0 u0 (Choices p0 u0 X)) :
    ValidF p0 u0 (fun v => H.val (probeF v)) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · have e : probeF (fun _ : X => True) = (fun _ : Choices p0 u0 X => True) :=
      funext fun F => eq_true F.property.1.unit
    rw [e]
    exact H.property.1.unit
  · intro v w
    have e : probeF (fun x => v x ∧ w x) =
        (fun F : Choices p0 u0 X => probeF v F ∧ probeF w F) :=
      funext fun F => propext (F.property.1.meet v w)
    rw [e]
    exact H.property.1.meet _ _
  · intro f
    have e : probeF (fun _ : X => False) = (fun _ : Choices p0 u0 X => False) :=
      funext fun F => eq_false (F.property.2.1 f)
    change ¬ H.val (probeF (fun _ : X => False))
    rw [e]
    exact H.property.2.1 f
  intro u v
  have e : probeF (fun x => ¬ v x) = (fun F : Choices p0 u0 X => ¬ probeF v F) :=
    funext fun F => propext (F.property.2.2 u v)
  change H.val (probeF (fun x => ¬ v x)) ↔ ¬ H.val (probeF v)
  rw [e]
  exact H.property.2.2 u _

def choiceMonad (p u : Prop) : SData (Choices p u) where
  mp f F := ⟨ddG f F.val,validPush f F⟩
  un x := ⟨eG x,validPt p u x⟩
  mu H := ⟨fun v => H.val (probeF v),validDiag H⟩

theorem choiceLaws (p u : Prop) : SM (choiceMonad p u) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl⟩

theorem choiceSub (p u : Prop) :
    SubSG (choiceMonad p u) (doubleG Prop) (fun x => x.val) :=
  ⟨fun e => Subtype.ext e,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem ultraMax (F : Choices True True X) {G : DS Prop X} (h : ValidF True False G)
    (m : ∀ v, F.val v → G v) : F.val = G := by
  funext v
  apply propext
  refine ⟨m v,fun e => ?_⟩
  by_contra n
  have a := m _ ((F.property.2.2 True.intro v).mpr n)
  have b := (h.1.meet _ _).mpr ⟨e,a⟩
  exact h.2.1 True.intro (h.1.mono (fun _ ⟨i,j⟩ => j i) b)

theorem filterBool (F : DS Prop X) : @FilterG Prop boolQ X F ↔ ValidF True False F := by
  let _ := boolQ
  constructor
  · intro s
    refine ⟨⟨s.f1 trivial,fun p q => (s.meet p q).to_iff⟩,fun _ => s.f4 False,fun h => h.elim⟩
  rintro ⟨s,n,_⟩
  refine ⟨fun _ => s.unit,fun v w => (s.meet v w).mpr,?_,?_⟩
  · intro v w
    change LF w v → F v → F w
    intro e
    exact s.mono (lf1.mp (show 1 ≤ LF w v from fun _ => e))
  intro r
  by_cases h : r
  · exact fun _ => h
  rw [eq_false h]
  exact n True.intro

structure SCatG (A : Type*) where
  hom : A → A → Type
  ide : ∀ a, hom a a
  cmp : {a b c : A} → hom a b → hom b c → hom a c
  left : ∀ {a b} (f : hom a b), cmp (ide a) f = f
  right : ∀ {a b} (f : hom a b), cmp f (ide b) = f
  assoc : ∀ {a b c d} (f : hom a b) (g : hom b c) (h : hom c d),
    cmp (cmp f g) h = cmp f (cmp g h)

variable {A B : Type*} {C : SCatG A} {D : SCatG B}

structure SFunG {A B : Type*} (C : SCatG A) (D : SCatG B) where
  obj : A → B
  arr : {x y : A} → C.hom x y → D.hom (obj x) (obj y)
  ident : ∀ a, arr (C.ide a) = D.ide (obj a)
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z),
    arr (C.cmp f g) = D.cmp (arr f) (arr g)

structure SAdjG (F : SFunG C D) (G : SFunG D C) where
  un : ∀ x, C.hom x (G.obj (F.obj x))
  co : ∀ y, D.hom (F.obj (G.obj y)) y
  uNat : ∀ {x y} (f : C.hom x y),
    C.cmp f (un y) = C.cmp (un x) (G.arr (F.arr f))
  cNat : ∀ {x y} (g : D.hom x y),
    D.cmp (F.arr (G.arr g)) (co y) = D.cmp (co x) g
  triF : ∀ x, D.cmp (F.arr (un x)) (co (F.obj x)) = D.ide (F.obj x)
  triG : ∀ y, C.cmp (un (G.obj y)) (G.arr (co y)) = C.ide (G.obj y)

variable {F : SFunG C D} {G : SFunG D C}

def SAdjG.T (_s : SAdjG F G) : SFunG C C where
  obj x := G.obj (F.obj x)
  arr f := G.arr (F.arr f)
  ident x := by rw [F.ident,G.ident]
  comp f g := by rw [F.comp,G.comp]

def SAdjG.mult (s : SAdjG F G) (x : A) : C.hom (s.T.obj (s.T.obj x)) (s.T.obj x) :=
  G.arr (s.co (F.obj x))

def SCAlg (s : SAdjG F G) (x : A) (m : C.hom (s.T.obj x) x) : Prop :=
  C.cmp (s.un x) m = C.ide x ∧ C.cmp (s.mult x) m = C.cmp (s.T.arr m) m

def SCHom (s : SAdjG F G) {x y : A} (m : C.hom (s.T.obj x) x)
    (n : C.hom (s.T.obj y) y) (f : C.hom x y) :=
  C.cmp m f = C.cmp (s.T.arr f) n

theorem SAdjG.cmpMap (s : SAdjG F G) {x y : B} (f : D.hom x y) :
    SCHom s (G.arr (s.co x)) (G.arr (s.co y)) (G.arr f) := by
  change C.cmp (G.arr _) (G.arr f) = C.cmp (G.arr (F.arr (G.arr f))) (G.arr _)
  rw [← G.comp,← G.comp,s.cNat]

theorem SAdjG.cmpObj (s : SAdjG F G) (y : B) :
    SCAlg s (G.obj y) (G.arr (s.co y)) :=
  ⟨s.triG y,s.cmpMap (s.co y)⟩

structure SMonadG (T : SFunG C C)
    (u : ∀ x, C.hom x (T.obj x)) (m : ∀ x, C.hom (T.obj (T.obj x)) (T.obj x)) : Prop where
  uNat : ∀ {x y} (f : C.hom x y), C.cmp f (u y) = C.cmp (u x) (T.arr f)
  mNat : ∀ {x y} (f : C.hom x y), C.cmp (m x) (T.arr f) = C.cmp (T.arr (T.arr f)) (m y)
  left : ∀ x, C.cmp (u (T.obj x)) (m x) = C.ide (T.obj x)
  right : ∀ x, C.cmp (T.arr (u x)) (m x) = C.ide (T.obj x)
  assoc : ∀ x, C.cmp (m (T.obj x)) (m x) = C.cmp (T.arr (m x)) (m x)

theorem SAdjG.monad (s : SAdjG F G) : SMonadG s.T s.un s.mult := by
  refine ⟨s.uNat,fun f => s.cmpMap (F.arr f),fun x => s.triG (F.obj x),?_,
    fun x => (s.cmpObj (F.obj x)).2⟩
  intro x
  change C.cmp (G.arr (F.arr (s.un x))) (G.arr (s.co (F.obj x))) = C.ide (G.obj (F.obj x))
  rw [← G.comp,s.triF,G.ident]

def claim_79 : Prop :=
  ∀ p : Prop, SM (choiceMonad p False) ∧
    SubSG (choiceMonad p False) (doubleG Prop) (fun x => x.val)

theorem prove_claim_79 : claim_79 := fun _ => ⟨choiceLaws ..,choiceSub ..⟩

def claim_80 : Prop :=
  SM (choiceMonad True True) ∧
    SubSG (choiceMonad True True) (doubleG Prop) (fun x => x.val) ∧
    ∀ {X : Type} (F : Choices True True X) (G : DS Prop X),
      ValidF True False G → (∀ v, F.val v → G v) → F.val = G

theorem prove_claim_80 : claim_80 := ⟨choiceLaws ..,choiceSub ..,fun F _ s t => ultraMax F s t⟩

def claim_81 : Prop :=
  ∀ {X : Type} (F : DS Prop X), @FilterG Prop boolQ X F ↔ ValidF True False F

theorem prove_claim_81 : claim_81 := filterBool

def claim_82 : Prop :=
  ∀ {A B : Type*} {C : SCatG A} {D : SCatG B}
    {F : SFunG C D} {G : SFunG D C} (s : SAdjG F G), SMonadG s.T s.un s.mult

theorem prove_claim_82 : claim_82 := fun s => s.monad

def claim_83 : Prop :=
  ∀ {A B : Type*} {C : SCatG A} {D : SCatG B}
    {F : SFunG C D} {G : SFunG D C} (s : SAdjG F G),
    (∀ y, SCAlg s (G.obj y) (G.arr (s.co y))) ∧
    (∀ {x y} (f : D.hom x y), SCHom s (G.arr (s.co x)) (G.arr (s.co y)) (G.arr f)) ∧
    (∀ x, G.arr (D.ide x) = C.ide (G.obj x)) ∧ ∀ {x y z} (f : D.hom x y) (g : D.hom y z),
      G.arr (D.cmp f g) = C.cmp (G.arr f) (G.arr g)

theorem prove_claim_83 : claim_83 := fun s => ⟨s.cmpObj,s.cmpMap,fun _ => SFunG.ident ..,fun _ _ => SFunG.comp ..⟩

def claim_84 : Prop :=
  ∀ {Q X : Type} [GQ Q] (α : PS Q X) (x : X) (r : Q),
    downG α (pointG x r) = lr (α x) r ∧ downG α (atomG x) = α x

theorem prove_claim_84 : claim_84 := fun _ _ _ => ⟨lfPoint ..,lfAtom ..⟩

def claim_85 : Prop :=
  ∀ {Q X : Type} [GQ Q] (α : PS Q X) (F : DS Q X),
    downG (downG α) F = (⨅ x, ⨅ v, lr (lr (α x) (v x)) (F v)) ∧
    (⨅ x, ⨅ v, lr (lr (α x) (v x)) (F v)) = downG α (flattenG F)

theorem prove_claim_85 : claim_85 := by
  intro Q X _ α F
  have e : (⨅ x, ⨅ v, lr (lr (α x) (v x)) (F v)) = downG α (flattenG F) := by
    apply eq_of_forall_le_iff
    intro r
    rw [downG,lf]
    simp only [le_iInf_iff,← lgc,flattenG,mix,id,gis,iSup_le_iff,mul_assoc]
  exact ⟨(lfFlat α F).symm.trans e.symm,e⟩

def claim_86 : Prop :=
  ∀ {Q X : Type} [GQ Q], IsCommG Q → ∀ α : PS Q X, ∀ F : FilterSetG Q X,
    fwG α F = F.val α

theorem prove_claim_86 : claim_86 := fun s α F => dblEq s α F.val F.property.f3

end Audit.A5571
