import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s13

/-!
Blind formalization of Corollary 3.1 (parts (i)-(viii)) from arXiv:2211.17105v1:
Uni-nullnorms, null-uninorms, nullnorms, and uninorms induced by Theorems 3.1 and 3.2.
-/

def isIncomp {L : Type} [LE L] (x y : L) : Prop :=
  ¬ (x ≤ y) ∧ ¬ (y ≤ x)

def isComp {L : Type} [LE L] (x y : L) : Prop :=
  x ≤ y ∨ y ≤ x

def isSummand (A : Set EReal) (x s : EReal) : Prop :=
  x ≠ 0 ∧ s ≠ 0 ∧ x ∈ A ∧ s ∈ A ∧ ∃ b ∈ A, x = s + b ∧ 0 < s * b

noncomputable def pinvInc {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (y : EReal) : L :=
  open Classical in
  if h : ∃ x : L, f x = y then Classical.choose h
  else if h' : ∃ z : L, IsGLB {x : L | y < f x} z then Classical.choose h'
  else ⊥

noncomputable def pinvDec {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (y : EReal) : L :=
  open Classical in
  if h : ∃ x : L, f x = y then Classical.choose h
  else if h' : ∃ z : L, IsLUB {x : L | y < f x} z then Classical.choose h'
  else ⊥

def faSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {r : EReal | ∃ x : L, 0 < f x ∧ f x < f a ∧ isIncomp x a ∧ r = f x}

def gaSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {r : EReal | ∃ x : L, f a < f x ∧ f x < 0 ∧ isIncomp x a ∧ r = f x}

def isUninorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : L, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x : L, U e x = x)

def isNullnorm {L : Type} [Lattice L] [BoundedOrder L] (a : L) (V : L → L → L) : Prop :=
  (∀ x y : L, V x y = V y x) ∧
  (∀ x y z : L, V (V x y) z = V x (V y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : L, x₁ ≤ x₂ → y₁ ≤ y₂ → V x₁ y₁ ≤ V x₂ y₂) ∧
  (∀ x : L, x ≤ a → V x ⊥ = x) ∧
  (∀ x : L, a ≤ x → V x ⊤ = x)

def isTwoUninorm {L : Type} [Lattice L] [BoundedOrder L] (e₁ a e₂ : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : L, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x : L, x ≤ a → U e₁ x = x) ∧
  (∀ x : L, a ≤ x → U e₂ x = x)

def thm1CondI {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L,
    ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
    min (f x + f y) (f a) ∈ Set.range f ∨ min (f x + f y) (f a) < f ⊥

def thm1CondII {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L,
    ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
    (∃ z : L, isSummand (Set.range f) (f x) (f z) ∧ isSummand (Set.range f) (f y) (f z)) →
    isComp x y

def thm1CondIII {L : Type} [Lattice L] [BoundedOrder L] (e₁ a : L) (f : L → EReal) : Prop :=
  ∀ x y : L, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → isComp x y

def thm1CondIV {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L, ((f a ≤ f x ∧ f x < f y) ∨ (f x < 0 ∧ 0 < f a ∧ f a ≤ f y)) → isComp x y

def thm1CondIV' {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L, f a ≤ f x → f x < f y → isComp x y

def thm1CondV {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L,
    0 < f x → f x < f a → 0 < f y → f y < f a →
    f x + f y ∈ Set.range f → 0 < f x + f y → f x + f y ≤ f a →
    isComp (pinvInc f (f x + f y)) a

def thm2CondI {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L,
    ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
    max (f x + f y) (f a) ∈ Set.range f ∨ f ⊥ < max (f x + f y) (f a)

def thm2CondII {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L,
    ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
    (∃ z : L, isSummand (Set.range f) (f x) (f z) ∧ isSummand (Set.range f) (f y) (f z)) →
    isComp x y

def thm2CondIII {L : Type} [Lattice L] [BoundedOrder L] (e₁ a : L) (f : L → EReal) : Prop :=
  ∀ x y : L, f a ≤ f x → f x < 0 → 0 < f y → e₁ < y → isComp x y

def thm2CondIV {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L, ((f y < f x ∧ f x ≤ f a) ∨ (f x ≤ f a ∧ f a < 0 ∧ 0 < f y)) → isComp x y

def thm2CondIV'' {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L, f x < f y → f y ≤ f a → isComp x y

def thm2CondV {L : Type} [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) : Prop :=
  ∀ x y : L,
    f a < f x → f x < 0 → f a < f y → f y < 0 →
    f x + f y ∈ Set.range f → f a ≤ f x + f y → f x + f y < 0 →
    isComp (pinvDec f (f x + f y)) a

noncomputable def cor1Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a : L) (x y : L) : L :=
  open Classical in
  if f x ≤ 0 ∧ f y ≤ 0 then
    pinvInc f (f x + f y)
  else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvInc f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ faSet f a) ∨
          (f x ∈ faSet f a ∧ 0 ≤ f y ∧ f y ≤ f a) then
    a
  else
    pinvInc f (min (f x) (f y))

noncomputable def cor2Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a : L) (x y : L) : L :=
  open Classical in
  if 0 < f x ∧ 0 < f y then
    pinvDec f (f x + f y)
  else if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvDec f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ gaSet f a) ∨
          (f x ∈ gaSet f a ∧ f a ≤ f y ∧ f y ≤ 0) then
    a
  else
    pinvDec f (max (f x) (f y))

noncomputable def cor3Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a e₂ : L) (x y : L) : L :=
  open Classical in
  if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvInc f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ faSet f a) ∨
          (f x ∈ faSet f a ∧ 0 ≤ f y ∧ f y ≤ f a) then
    a
  else if f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ then
    pinvInc f (min (f x) (f y))
  else
    pinvInc f (max (f x) (f y))

noncomputable def cor4Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a e₂ : L) (x y : L) : L :=
  open Classical in
  if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvDec f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ gaSet f a) ∨
          (f x ∈ gaSet f a ∧ f a ≤ f y ∧ f y ≤ 0) then
    a
  else if f e₂ ≤ f x ∧ f x ≤ f a ∧ f e₂ ≤ f y ∧ f y ≤ f a then
    pinvDec f (max (f x) (f y))
  else
    pinvDec f (min (f x) (f y))

noncomputable def cor5Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a : L) (x y : L) : L :=
  open Classical in
  if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvInc f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ faSet f a) ∨
          (f x ∈ faSet f a ∧ 0 ≤ f y ∧ f y ≤ f a) then
    a
  else
    pinvInc f (min (f x) (f y))

noncomputable def cor6Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a : L) (x y : L) : L :=
  open Classical in
  if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvDec f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ gaSet f a) ∨
          (f x ∈ gaSet f a ∧ f a ≤ f y ∧ f y ≤ 0) then
    a
  else
    pinvDec f (max (f x) (f y))

noncomputable def cor7Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (x y : L) : L :=
  open Classical in
  if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) then
    pinvInc f (f x + f y)
  else
    pinvInc f (min (f x) (f y))

noncomputable def cor8Op {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (x y : L) : L :=
  open Classical in
  if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) then
    pinvDec f (f x + f y)
  else
    pinvDec f (max (f x) (f y))

def claim_1 : Prop :=
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (e₁ a : L),
    e₁ ≤ a →
    ∀ (f : L → EReal),
    Function.Injective f → Monotone f → f e₁ = 0 →
    thm1CondI a f → thm1CondII a f → thm1CondIII e₁ a f → thm1CondIV a f → thm1CondV a f →
    isTwoUninorm e₁ a ⊤ (cor1Op f a)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (e₁ a : L),
    e₁ ≤ a →
    ∀ (f : L → EReal),
    Function.Injective f → Antitone f → f e₁ = 0 →
    thm2CondI a f → thm2CondII a f → thm2CondIII e₁ a f → thm2CondIV a f → thm2CondV a f →
    isTwoUninorm e₁ a ⊤ (cor2Op f a)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (a e₂ : L),
    a ≤ e₂ →
    ∀ (f : L → EReal),
    Function.Injective f → Monotone f → (∀ x : L, 0 ≤ f x) → f ⊥ = 0 →
    thm1CondI a f → thm1CondII a f → thm1CondIV' a f → thm1CondV a f →
    isTwoUninorm ⊥ a e₂ (cor3Op f a e₂)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (a e₂ : L),
    a ≤ e₂ →
    ∀ (f : L → EReal),
    Function.Injective f → Antitone f → (∀ x : L, f x ≤ 0) → f ⊥ = 0 →
    thm2CondI a f → thm2CondII a f → thm2CondIV'' a f → thm2CondV a f →
    isTwoUninorm ⊥ a e₂ (cor4Op f a e₂)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L),
    ∀ (f : L → EReal),
    Function.Injective f → Monotone f → (∀ x : L, 0 ≤ f x) → f ⊥ = 0 →
    thm1CondI a f → thm1CondII a f → thm1CondIV' a f → thm1CondV a f →
    isNullnorm a (cor5Op f a)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L),
    ∀ (f : L → EReal),
    Function.Injective f → Antitone f → (∀ x : L, f x ≤ 0) → f ⊥ = 0 →
    thm2CondI a f → thm2CondII a f → thm2CondIV'' a f → thm2CondV a f →
    isNullnorm a (cor6Op f a)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (e₁ : L),
    ∀ (f : L → EReal),
    Function.Injective f → Monotone f → f e₁ = 0 →
    thm1CondI ⊤ f → thm1CondII ⊤ f → thm1CondIII e₁ ⊤ f →
    isUninorm e₁ (cor7Op f)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (e₁ : L),
    ∀ (f : L → EReal),
    Function.Injective f → Antitone f → f e₁ = 0 →
    thm2CondI ⊤ f → thm2CondII ⊤ f → thm2CondIII e₁ ⊤ f →
    isUninorm e₁ (cor8Op f))

end Audit.A5169s13
