import Audit.A4877
import Audit.A4877s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5596

open Audit.A4877
universe u v

def skew17u {A : Type u} (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam17u {A : Type u} (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

-- The second formulation, with its carriers allowed to vary in size.
def secondary17 : Prop :=
  ∀ (A : Type u) [D : Group A],
    (∀ (G : Type u) [Group G] (f : G →* MulAut A) (p : G ≃ A),
      (∀ g h, p (g*h) = p g * f g (p h)) →
      ∃ C : Group A, skew17u D C ∧ ∀ g h, C.mul (p g) (p h) = p (g*h)) ∧
    (∀ C : Group A, skew17u D C →
      letI := D
      ∃ f : A → MulAut A, (∀ a b, f a b = lam17u D C a b) ∧
        (∀ a b, f (C.mul a b) = f a * f b) ∧
        ∀ a b, id (C.mul a b) = id a * f a (id b))

def toCirc17 {A : Type u} (C : Group A) : CircGroup A := by
  letI := C
  exact {
    omul := (· * ·)
    oone := 1
    oinv := Inv.inv
    omul_assoc := mul_assoc
    oone_omul := one_mul
    omul_oone := mul_one
    oinv_omul := inv_mul_cancel
    omul_oinv := mul_inv_cancel
  }

abbrev fromCirc17 {A : Type u} (C : CircGroup A) : Group A where
  mul := C.omul
  one := C.oone
  inv := C.oinv
  mul_assoc := C.omul_assoc
  one_mul := C.oone_omul
  mul_one := C.omul_oone
  inv_mul_cancel := C.oinv_omul

def mkAction17 {G A : Type u} [Group G] [Group A] (f : G →* MulAut A) :
    AutAction G A where
  act g := f g
  act_inv g := (f g).symm
  act_one a := by rw [map_one]; rfl
  act_comp g h a := by rw [map_mul]; rfl
  act_map g := (f g).map_mul
  act_left g := (f g).apply_symm_apply
  act_right g := (f g).symm_apply_apply

def mkHom17 {G A : Type u} [Group G] [Group A] (f : AutAction G A) :
    G →* MulAut A where
  toFun g := {
    toFun := f.act g
    invFun := f.act_inv g
    left_inv := f.act_right g
    right_inv := f.act_left g
    map_mul' := f.act_map g
  }
  map_one' := by ext a; exact f.act_one a
  map_mul' := by intro g h; ext a; exact f.act_comp g h a

theorem translate17 : Audit.A4877.claim_4.{u} ↔ secondary17.{u} := by
  constructor
  · intro h A D
    constructor
    · intro G _ f p hc
      let K : OneCocycle G A := {
        act := mkAction17 f, pi := p, piInv := p.symm
        pi_left := p.apply_symm_apply, pi_right := p.symm_apply_apply, cocycle := hc
      }
      obtain ⟨C,hbr,hm⟩ := h.1 G A K
      refine ⟨fromCirc17 C, hbr, ?_⟩
      intro g k
      change C.omul (p g) (p k) = p (g*k)
      have H : C.omul (p g) (p k) = p (p.symm (p g) * p.symm (p k)) := hm _ _
      simpa only [Equiv.symm_apply_apply] using H
    · intro C hbr
      let _ : Group A := D
      let br : SkewLeftBrace A := ⟨toCirc17 C,hbr⟩
      let _ : Group (OpCarrier A) := opGroup br.toCircGroup
      obtain ⟨K,hp,_,hl⟩ := h.2 A br
      let F := mkHom17 K.act
      refine ⟨fun a => F ⟨a⟩, fun a b => hl ⟨a⟩ b, ?_, ?_⟩
      · intro a b
        exact F.map_mul ⟨a⟩ ⟨b⟩
      · intro a b
        have H := K.cocycle ⟨a⟩ ⟨b⟩
        rw [hp] at H
        exact H
  · intro h
    constructor
    · intro G _ A D K
      let p : G ≃ A := ⟨K.pi,K.piInv,K.pi_right,K.pi_left⟩
      obtain ⟨C,hbr,hm⟩ := (h A).1 G (mkHom17 K.act) p K.cocycle
      refine ⟨toCirc17 C, hbr, ?_⟩
      intro a b
      have H := hm (p.symm a) (p.symm b)
      rw [p.apply_symm_apply, p.apply_symm_apply] at H
      exact H
    · intro A D B
      let _ : Group (OpCarrier A) := opGroup B.toCircGroup
      obtain ⟨f,hf,hm,hc⟩ := (h A).2 (fromCirc17 B.toCircGroup) B.compat
      let F : OpCarrier A →* MulAut A :=
        MonoidHom.mk' (fun x => f x.val) (fun a b => hm a.val b.val)
      let K : OneCocycle (OpCarrier A) A := {
        act := mkAction17 F, pi := fun g => g.val, piInv := fun a => ⟨a⟩
        pi_left := fun _ => rfl, pi_right := fun _ => rfl
        cocycle := fun g k => hc g.val k.val
      }
      exact ⟨K,rfl,rfl,fun g x => hf g.val x⟩

-- Keep the actual circle and dot laws when passing to the two lambda identities.
def linear17 {A : Type u} (D C : Group A) : Prop :=
  (∀ a b c, lam17u D C a (D.mul b c) = D.mul (lam17u D C a b) (lam17u D C a c)) ∧
  (∀ a b c, lam17u D C (C.mul a b) c = lam17u D C a (lam17u D C b c))

def algebra17 : Prop := ∀ (A : Type u) (D C : Group A), skew17u D C ↔ linear17 D C

def aut17 {A : Type u} (C : Group A) [D : Group A] (h : linear17 D C) (a : A) :
    @MulAut A D.toMul where
  toFun := lam17u D C a
  invFun := lamInv (toCirc17 C) a
  left_inv := lam_lamInv (toCirc17 C) a
  right_inv := lamInv_lam (toCirc17 C) a
  map_mul' := h.1 a

theorem autMul17 {A : Type u} (C : Group A) [D : Group A] (h : linear17 D C) (a b : A) :
    aut17 C h (C.mul a b) = aut17 C h a * aut17 C h b := by
  ext y
  exact h.2 a b y

theorem alg17 : secondary17.{u} ↔ algebra17.{u} := by
  constructor
  · intro h X D C
    let _ : Group X := D
    constructor
    · intro hs
      obtain ⟨f,hf,hm,_⟩ := (h X).2 C hs
      constructor
      · intro a b c
        rw [← hf a (D.mul b c),← hf a b,← hf a c]
        exact (f a).map_mul b c
      · intro a b c
        rw [← hf (C.mul a b) c,← hf b c,← hf a,hm]
        rfl
    · intro hL
      let _ : Group (OpCarrier X) := opGroup (toCirc17 C)
      let p : OpCarrier X ≃ X := ⟨fun z => z.val,fun x => ⟨x⟩,fun _ => rfl,fun _ => rfl⟩
      let F : OpCarrier X →* MulAut X :=
        MonoidHom.mk' (fun z => @aut17 X C D hL z.val)
          (fun a b => @autMul17 X C D hL a.val b.val)
      have hc (a b : OpCarrier X) : p (a * b) = p a * F a (p b) := by
        change C.mul a.val b.val = a.val * (a.val⁻¹ * C.mul a.val b.val)
        rw [mul_inv_cancel_left]
      obtain ⟨E,hE,he⟩ := (h X).1 (OpCarrier X) F p hc
      have eq (a b : X) : E.mul a b = C.mul a b := he ⟨a⟩ ⟨b⟩
      intro a b c
      simpa only [eq] using hE a b c
  · intro h A D
    constructor
    · intro G _ f p hp
      let C : Group A := p.symm.group
      let _ : Group A := D
      have hm (a b : G) : C.mul (p a) (p b) = p (a*b) := by
        change p (p.symm (p a) * p.symm (p b)) = _
        rw [p.symm_apply_apply,p.symm_apply_apply]
      have hl (a : G) (b : A) : lam17u D C (p a) b = f a b := by
        obtain ⟨y,rfl⟩ := p.surjective b
        change (p a)⁻¹ * C.mul (p a) (p y) = _
        rw [hm,hp,inv_mul_cancel_left]
      refine ⟨C,(h A D C).mpr ?_,hm⟩
      constructor
      · intro a b c
        obtain ⟨x,rfl⟩ := p.surjective a
        simp only [hl]
        exact (f x).map_mul b c
      · intro a b c
        obtain ⟨x,rfl⟩ := p.surjective a
        obtain ⟨y,rfl⟩ := p.surjective b
        rw [hm,hl,hl,hl,map_mul]
        rfl
    · intro C hs
      let _ : Group A := D
      have hL := (h A D C).mp hs
      refine ⟨@aut17 A C D hL, fun _ _ => rfl, @autMul17 A C D hL, ?_⟩
      intro a b
      change C.mul a b = a * (a⁻¹ * C.mul a b)
      rw [mul_inv_cancel_left]

-- Finite terms on three generators under BOTH group laws.
-- Taking their quotient by evaluation keeps precisely the equalities
-- visible in the given pair of groups, without changing the test triple.
inductive Word17 : Type u where
  | genA | genB | genC | dotOne | circOne
  | dotMul : Word17 → Word17 → Word17
  | circMul : Word17 → Word17 → Word17
  | dotInv : Word17 → Word17
  | circInv : Word17 → Word17

def eval17 {A : Type v} (D C : Group A) (x y z : A) : Word17.{u} → A
  | .genA => x
  | .genB => y
  | .genC => z
  | .dotOne => D.one
  | .circOne => C.one
  | .dotMul a b => D.mul (eval17 D C x y z a) (eval17 D C x y z b)
  | .circMul a b => C.mul (eval17 D C x y z a) (eval17 D C x y z b)
  | .dotInv a => D.inv (eval17 D C x y z a)
  | .circInv a => C.inv (eval17 D C x y z a)

theorem pull17 {A : Type v} {S : Type u} (D : Group A) (i : S → A) (hi : Function.Injective i)
    (o : S) (m : S → S → S) (j : S → S) (ho : i o = D.one)
    (hm : ∀ a b, i (m a b) = D.mul (i a) (i b)) (hj : ∀ a, i (j a) = D.inv (i a)) :
    ∃ d : Group S, (∀ a b, i (d.mul a b) = D.mul (i a) (i b)) ∧ ∀ a, i (d.inv a) = D.inv (i a) := by
  have ha (a b c : S) : m (m a b) c = m a (m b c) := by
    apply hi
    simp only [hm]
    exact D.mul_assoc _ _ _
  have he (a : S) : m o a = a := by
    apply hi
    rw [hm,ho]
    exact D.one_mul _
  have hv (a : S) : m (j a) a = o := by
    apply hi
    rw [hm,hj,ho]
    exact D.inv_mul_cancel _
  exact ⟨@Group.ofLeftAxioms S ⟨m⟩ ⟨j⟩ ⟨o⟩ ha he hv, hm,hj⟩

theorem restrict17 {A : Type v} (D C : Group A) (x y z : A) :
    ∃ (S : Type u) (i : S → A) (d c : Group S) (p q r : S),
      Function.Injective i ∧ (∀ a b, i (d.mul a b) = D.mul (i a) (i b)) ∧
      (∀ a, i (d.inv a) = D.inv (i a)) ∧ (∀ a b, i (c.mul a b) = C.mul (i a) (i b)) ∧
      i p = x ∧ i q = y ∧ i r = z := by
  let e := eval17.{u,v} D C x y z
  let S := Quotient (Setoid.ker e)
  let i : S → A := Setoid.kerLift e
  let w : Word17.{u} → S := Quotient.mk (Setoid.ker e)
  have hi : Function.Injective i := Setoid.kerLift_injective e
  have he (s : S) : e s.out = i s := by
    change i ⟦s.out⟧ = i s
    rw [Quotient.out_eq]
  obtain ⟨d,dm,di⟩ := pull17 D i hi (w .dotOne)
    (fun a b => w (.dotMul a.out b.out)) (fun a => w (.dotInv a.out)) rfl
    (fun a b => congrArg₂ D.mul (he a) (he b)) (fun a => congrArg D.inv (he a))
  obtain ⟨c,cm,_⟩ := pull17 C i hi (w .circOne)
    (fun a b => w (.circMul a.out b.out)) (fun a => w (.circInv a.out)) rfl
    (fun a b => congrArg₂ C.mul (he a) (he b)) (fun a => congrArg C.inv (he a))
  exact ⟨S,i,d,c,w .genA,w .genB,w .genC,hi,dm,di,cm,rfl,rfl,rfl⟩

-- Each identity is local to a triple. Transport its hypotheses to the
-- term quotient, apply the given implication there, then map back.
theorem transfer17 (H : algebra17.{u}) : algebra17.{v} := by
  intro A D C
  have loc (x y z : A) :
      (skew17u D C →
        lam17u D C x (D.mul y z) = D.mul (lam17u D C x y) (lam17u D C x z) ∧
        lam17u D C (C.mul x y) z = lam17u D C x (lam17u D C y z)) ∧
      (linear17 D C →
        C.mul x (D.mul y z) = D.mul (D.mul (C.mul x y) (D.inv x)) (C.mul x z)) := by
    obtain ⟨S,i,d,c,p,q,r,hi,dm,di,cm,rfl,rfl,rfl⟩ := restrict17.{u,v} D C x y z
    have lm (a b : S) : i (lam17u d c a b) = lam17u D C (i a) (i b) := by
      simp only [lam17u,dm,di,cm]
    constructor
    · intro h
      have hs : skew17u d c := by
        intro a b t
        apply hi
        simp only [dm,di,cm]
        exact h _ _ _
      have hl := (H S d c).mp hs
      constructor
      · simpa only [dm,lm] using congrArg i (hl.1 p q r)
      · simpa only [cm,lm] using congrArg i (hl.2 p q r)
    · intro h
      have hl : linear17 d c := by
        constructor
        · intro a b t
          apply hi
          simp only [dm,lm]
          exact h.1 _ _ _
        · intro a b t
          apply hi
          simp only [cm,lm]
          exact h.2 _ _ _
      simpa only [dm,di,cm] using congrArg i ((H S d c).mpr hl p q r)
  exact ⟨fun hs => ⟨fun x y z => ((loc x y z).1 hs).1,fun x y z => ((loc x y z).1 hs).2⟩,
    fun hl x y z => (loc x y z).2 hl⟩

theorem solution : Audit.A4877.claim_4.{u} ↔ Audit.A4877s4.claim_1 := by
  have h0 : secondary17.{0} ↔ Audit.A4877s4.claim_1 := Iff.rfl
  exact translate17.trans (alg17.trans ((Iff.intro transfer17.{u,0} transfer17.{0,u}).trans
    (alg17.symm.trans h0)))

end Sub.S5596
