import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9820

open Set
open scoped Classical

variable {L : Type} [Lattice L]

def modularLaw (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)

abbrev Bin (L : Type) := L → L → L

def pseudo {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, T ⊥ x = ⊥) ∧ (∀ x, Monotone (T x)) ∧ ∀ x y, T x y = T y x

def tnorm {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, Monotone (T x)) ∧ (∀ x y, T x y = T y x) ∧
    ∀ x y z, T (T x y) z = T x (T y z)

def joins (T : Bin L) := ∀ x y z, T x (y ⊔ z) = T x y ⊔ T x z

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q

def M (q : L) := ∀ x y, x ⊓ y = q → x = q ∨ y = q

def oneDist (L : Type) [Lattice L] [OrderTop L] :=
  ∀ a b : L, a ⊔ b = ⊤ → ∀ c : L, c = (c ⊓ a) ⊔ (c ⊓ b)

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

theorem chartMod (C : Chart N)
    (h : ∀ a b c, C.le b a → C.m a (C.j b c) = C.j b (C.m a c)) :
    modularLaw (Dot C) := fun _ _ _ e => dot_inj (h _ _ _ e)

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

def endpointOutside (p : Positions L) (right : Bool) (x : L) :=
  ∀ a b h, segment p a b (p.ht x) h → if right then h ≤ p.hor x else p.hor x ≤ h

def satChain [BoundedOrder L] (S : Set L) :=
  ⊥ ∈ S ∧ ⊤ ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → ¬z < y) → x ⋖ y)

def boundary [BoundedOrder L] (p : Positions L) (right : Bool) (S : Set L) :=
  satChain S ∧ ∀ x ∈ S, endpointOutside p right x

def doubleIrr (a : L) := J a ∧ M a

def singleCorner (S : Set L) (a : L) :=
  a ∈ S ∧ doubleIrr a ∧ ∀ x ∈ S, doubleIrr x → x = a

def oneSide (L : Type) [Lattice L] [BoundedOrder L] :=
  ∃ (p : Positions L) (side : Bool) (s : Set L) (a : L),
    straight p ∧ boundary p side s ∧ singleCorner s a

noncomputable def printedT [OrderBot L] (a b x y : L) : L :=
  if b ≤ x ∨ b ≤ y then x ⊓ y
  else if x ≤ b ∨ y ≤ b then ⊥ else a ⊓ x ⊓ y

def lastCorner (S : Set L) (b : L) :=
  b ∈ S ∧ doubleIrr b ∧ ∀ z ∈ S, doubleIrr z → z ≤ b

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

-- Indices 0,...,9 follow the printed table: 0,a,b,c,d,e,f,g,h,1.
-- The outer chains are 0-a-f-g-1 and 0-d-e-h-1. Node labels f and h
-- play the roles of the abstract left and right parameters in equation (10).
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

lemma cover_by_level {c : Chart N} {h u : Fin N → ℤ} (d : Layered c h u) (x y : Dot c) :
    x ⋖ y ↔ c.le x.id y.id = true ∧ h x.id + 1 = h y.id := by
  constructor
  · intro e
    exact ⟨e.le,d.unit e⟩
  rintro ⟨a,b⟩
  refine ⟨lt_of_le_of_ne a ?_,?_⟩
  · intro e
    rw [e] at b
    omega
  · intro z e f
    have p := d.rise e
    have q := d.rise f
    omega

def arcs4 : List (Fin 10 × Fin 10) :=
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(3,5),(4,5),(5,7),(5,8),(6,7),(7,9),(8,9)]

lemma drawing4 : ∀ x y : Dot fig4, x ⋖ y ↔ (x.id,y.id) ∈ arcs4 := by
  have c : ∀ i j, (fig4.le i j = true ∧ fig4H i + 1 = fig4H j) ↔ (i,j) ∈ arcs4 := by
    decide +kernel
  exact fun x y => (cover_by_level fig4Nice x y).trans (c x.id y.id)

-- [REPAIR] L749 excludes the two endpoints being bi-irreducible together. Here we additionally prove each fails separately.
-- [REPAIR] The arcs and the two boundary chains are explicit verification data for Figure 4.
def claim_1 : Prop :=
  (∀ x y : Dot fig4, x ⋖ y ↔ (x.id,y.id) ∈ arcs4) ∧
  boundary (placed fig4 fig4H fig4U) false (rail fig4 fig4L) ∧
  boundary (placed fig4 fig4H fig4U) true (rail fig4 fig4R) ∧
  ¬ (doubleIrr (⊥ : Dot fig4) ∧ doubleIrr (⊤ : Dot fig4)) ∧
  ¬doubleIrr (⊥ : Dot fig4) ∧ ¬doubleIrr (⊤ : Dot fig4) ∧
  planar (Dot fig4) ∧ modularLaw (Dot fig4) ∧ oneDist (Dot fig4) ∧ oneSide (Dot fig4) ∧
    singleCorner (rail fig4 fig4L) ⟨6⟩ ∧ lastCorner (rail fig4 fig4R) ⟨8⟩

theorem prove_claim_1 : claim_1 := by
  have u := singleCheck fig4 fig4L 6 (by decide +kernel) (by decide +kernel)
  refine ⟨drawing4,fig4Lside,fig4Rside,?_,?_,?_,?_⟩
  · rw [biChart,biChart]
    decide +kernel
  · rw [biChart]
    decide +kernel
  · rw [biChart]
    decide +kernel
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

-- L763–770 in the printed order. The parameters are a=f and b=h.
noncomputable def eqTen [BoundedOrder L] (a b x y : L) : L :=
  let H₁ := {z | ¬ b ≤ z}
  let H₂ := H₁ \ Iio b
  if (x < b ∧ y ∈ H₁) ∨ (x ∈ H₁ ∧ y < b) then ⊥
  else if x ∈ H₂ ∧ y ∈ H₂ then a ⊓ x ⊓ y else x ⊓ y

lemma split_ten [BoundedOrder L] (a b : L) : eqTen a b = printedT a b := by
  funext x y
  simp only [eqTen,printedT,mem_ofPred_eq,mem_sdiff,mem_Iio,lt_iff_le_not_ge]
  split_ifs <;> grind

def claim_2 : Prop :=
  eqTen (L:=Dot fig4) ⟨6⟩ ⟨8⟩ = tableT ∧
  printedT (L:=Dot fig4) ⟨6⟩ ⟨8⟩ = tableT ∧ pseudo tableT ∧ joins tableT

theorem prove_claim_2 : claim_2 := by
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
  have r : ∀ i j k, tabOne i (fig4.j j k) =
      fig4.j (tabOne i j) (tabOne i k) := by decide +kernel
  have fj : joins tableT := fun _ _ _ => dot_inj (r _ _ _)
  have m (x : Dot fig4) : Monotone (tableT x) := by
    intro y z h
    exact sup_eq_right.mp ((fj x y z).symm.trans (congrArg (tableT x) (sup_eq_right.mpr h)))
  have u : ∀ i, tabOne 9 i = i := by decide +kernel
  have q : ∀ i, tabOne 0 i = 0 := by decide +kernel
  have s : ∀ i j, tabOne i j = tabOne j i := by decide +kernel
  exact ⟨(split_ten _ _).trans e,e,⟨fun _ => dot_inj (u _),fun _ => dot_inj (q _),m,
    fun _ _ => dot_inj (s _ _)⟩,fj⟩

def claim_3 : Prop :=
  tableT ⟨6⟩ ⟨7⟩ = ⟨6⟩ ∧ tableT ⟨6⟩ ⟨8⟩ = ⟨1⟩ ∧
  tableT ⟨7⟩ ⟨8⟩ = ⟨5⟩ ∧ tableT ⟨6⟩ ⟨5⟩ = ⊥ ∧
  (⟨1⟩ : Dot fig4) ≠ ⊥ ∧
  tableT (tableT ⟨6⟩ ⟨7⟩) ⟨8⟩ = (⟨1⟩ : Dot fig4) ∧
  tableT ⟨6⟩ (tableT ⟨7⟩ ⟨8⟩) = ⊥ ∧ ¬tnorm tableT

theorem prove_claim_3 : claim_3 :=
  ⟨rfl,rfl,rfl,rfl,fun e => (by decide : (1:Fin 10) ≠ 0) (congrArg Dot.id e),
   rfl,rfl,fun h => (by decide : (1:Fin 10) ≠ 0) (congrArg Dot.id (h.2.2.2 ⟨6⟩ ⟨7⟩ ⟨8⟩))⟩

end Audit.A9820
