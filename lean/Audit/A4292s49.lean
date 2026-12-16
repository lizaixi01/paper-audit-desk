import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s49

open Finset Filter
open scoped Classical Topology

structure Typ where
  nv : ℕ
  ne : ℕ
  src : Fin ne → Fin nv
  dst : Fin ne → Fin nv

def neighbors (T : Typ) (x y : Fin T.nv) : Prop :=
  ∃ e, (T.src e = x ∧ T.dst e = y) ∨ (T.src e = y ∧ T.dst e = x)

noncomputable def degree (T : Typ) (v : Fin T.nv) : ℕ :=
  (univ.filter fun e => T.src e = v).card + (univ.filter fun e => T.dst e = v).card

def isType (T : Typ) : Prop :=
  0 < T.nv ∧ (∀ x y, Relation.ReflTransGen (neighbors T) x y) ∧
    ∀ v : Fin T.nv, v.val ≠ 0 → 3 ≤ degree T v

abbrev Ltr (d : ℕ) := Fin (d/2) × Bool

structure DataB (T : Typ) (d : ℕ) where
  first : Fin T.ne → Ltr d
  last : Fin T.ne → Ltr d
  fixed : Fin T.ne → Option (List (Ltr d))

def newType (T : Typ) (d B : ℕ) (U : DataB T d) : Prop :=
  ∀ e w, U.fixed e = some w → 0 < w.length ∧ w.length < B ∧
    w.head? = some (U.first e) ∧ w.getLast? = some (U.last e)

structure Net (V D : Type) where
  tail : D → V
  rev : D → D
  back : Function.Involutive rev

variable {X Y D E : Type}

def head (G : Net X D) (a : D) := G.tail (G.rev a)

def nextArc (G : Net X D) (a b : D) := head G a = G.tail b ∧ G.rev a ≠ b

def linked (G : Net X D) (keep : D → Prop) (v w : X) : Prop :=
  Relation.ReflTransGen (fun i j => ∃ a, keep a ∧ G.tail a = i ∧ head G a = j) v w

def connectedN (G : Net X D) := Nonempty X ∧ ∀ i j, linked G (fun _ => True) i j

noncomputable def degreeN (G : Net X D) (x : X) := Nat.card {a : D // G.tail a = x}

structure Roads (V E : Type) where
  src : E → V
  dst : E → V
  len : E → ℕ
  positive : ∀ a, 0 < len a

variable {V E : Type}

def runs (G : Roads V E) : V → V → List E → Prop
  | u,v,[] => u = v
  | u,v,a::p => u = G.src a ∧ runs G (G.dst a) v p

def walkSize (G : Roads V E) (p : List E) := (p.map G.len).sum

noncomputable def walkCount (G : Roads V E) (u v : V) (k : ℕ) : ENNReal :=
  ∑' _ : {p : List E // runs G u v p ∧ walkSize G p = k}, (1 : ENNReal)

def strong (G : Roads V E) : Prop :=
  ∀ u v, ∃ p, runs G u v p

noncomputable def perron (G : Roads V E) : ENNReal :=
  ⨆ u : V, limsup (fun k : ℕ => walkCount G u u k ^ (1 / (k:ℝ))) atTop

def turns (G : Net X D) : Roads D {p : D × D // nextArc G p.1 p.2} where
  src p := p.val.1
  dst p := p.val.2
  len _ := 1
  positive _ := Nat.zero_lt_one

noncomputable def irr (G : Net X D) := perron (turns G)

def embeds (d : ℕ) (G : Net X D) : Prop :=
  ∃ (n : ℕ) (g : Fin (d/2) → Equiv.Perm (Fin n))
    (ι : X ↪ Fin n) (ρ : D ↪ Fin n × Fin (d/2) × Bool),
    ∀ a, let x := ρ a
         x.1 = ι (G.tail a) ∧
         ρ (G.rev a) = (ι (head G a),x.2.1,!x.2.2) ∧
         (if x.2.2 then g x.2.1 x.1 else (g x.2.1).symm x.1) = ι (head G a)

structure SmallNet where
  v : ℕ
  m : ℕ
  G : Net (Fin v) (Fin m)

def tangle (d : ℕ) (H : SmallNet) : Prop :=
  connectedN H.G ∧ embeds d H.G

abbrev Segment (T : Typ) := Fin T.ne × ℕ
abbrev Place (T : Typ) := Fin T.nv ⊕ Segment T
abbrev StepT (T : Typ) := Fin T.ne × Bool
abbrev SizeT (T : Typ) := Fin T.ne → ℕ
abbrev SubArc (T : Typ) (l : SizeT T) :=
  {s : Segment T // s.2 < l s.1} × Bool

def place (T : Typ) (l : SizeT T) (e : Fin T.ne) (j : ℕ) : Place T :=
  if j = 0 then .inl (T.src e) else if j = l e then .inl (T.dst e) else .inr (e,j)

def subdiv (T : Typ) (l : SizeT T) : Net (Place T) (SubArc T l) where
  tail a := place T l a.1.val.1 (a.1.val.2 + if a.2 then 0 else 1)
  rev a := (a.1,!a.2)
  back a := by simp

def contained (H : SmallNet) (T : Typ) (l : SizeT T) (P : Segment T → Prop) :=
  ∃ (u : Fin H.v ↪ Place T) (f : Fin H.m ↪ SubArc T l),
    ∀ i, P (f i).1.val ∧ (subdiv T l).tail (f i) = u (H.G.tail i) ∧
      (subdiv T l).rev (f i) = f (H.G.rev i)

def mustBlock (T : Typ) (d : ℕ) (F : Set SmallNet) : Prop :=
  (∀ H ∈ F, tangle d H) ∧ ∀ H, tangle d H →
    ENNReal.ofReal (Real.sqrt ((d:ℝ)-1)) ≤ irr H.G →
    (∃ l : SizeT T, (∀ e, 0 < l e) ∧ contained H T l (fun _ => True)) → H ∈ F

def followsLetter {T : Typ} {d : ℕ} (U : DataB T d) (B : ℕ)
    (w : Fin T.ne → List (Ltr d)) : Prop :=
  ∀ e, (w e).head? = some (U.first e) ∧ (w e).getLast? = some (U.last e) ∧
    match U.fixed e with
    | none => B ≤ (w e).length
    | some z => w e = z

def lengths {T : Typ} {d : ℕ} (w : Fin T.ne → List (Ltr d)) : SizeT T :=
  fun e => (w e).length

def letterAt {T : Typ} {d : ℕ} (w : Fin T.ne → List (Ltr d)) (a : SubArc T (lengths w)) : Ltr d :=
  let c := (w a.1.val.1).get ⟨a.1.val.2,a.1.property⟩
  if a.2 then c else (c.1,!c.2)

def consistent {T : Typ} {d : ℕ} (w : Fin T.ne → List (Ltr d)) : Prop :=
  ∀ a b : SubArc T (lengths w),
    (subdiv T (lengths w)).tail a = (subdiv T (lengths w)).tail b →
    letterAt w a = letterAt w b → a = b

def fromT (T : Typ) (a : StepT T) := if a.2 then T.src a.1 else T.dst a.1
def toT (T : Typ) (a : StepT T) := if a.2 then T.dst a.1 else T.src a.1

def legalRound (T : Typ) (p : List (StepT T)) : Prop :=
  (∃ v : Fin T.nv, v.val = 0 ∧ p.head?.map (fromT T) = some v ∧ p.getLast?.map (toT T) = some v) ∧
  p.IsChain (fun a b => toT T a = fromT T b ∧ b ≠ (a.1,!a.2)) ∧
  (p.map (fromT T)).eraseDups = List.finRange T.nv ∧
  (p.map Prod.fst).eraseDups = List.finRange T.ne ∧
  ∀ i : Fin p.length, (∀ j : Fin p.length, j < i → (p.get j).1 ≠ (p.get i).1) →
    (p.get i).2 = true

def stretch (T : Typ) (l : SizeT T) (a : StepT T) : List (Segment T) :=
  let r := (List.range (l a.1)).map fun i => (a.1,i)
  if a.2 then r else r.reverse

def selective (T : Typ) (l : SizeT T) (F : Set SmallNet) (S : ℕ) (p : List (StepT T)) : Prop :=
  ∀ x y z : List (Segment T), p.flatMap (stretch T l) = x ++ y ++ z →
    0 < y.length → y.length ≤ S → ∀ H ∈ F, ¬ contained H T l (· ∈ y)

noncomputable def countW (T : Typ) (l : SizeT T) (L : Fin T.ne → Prop)
    (F : Set SmallNet) (S M N : ℕ) : ℕ :=
  (univ.filter fun a : Fin (M+N) → StepT T =>
    let p := List.ofFn a
    legalRound T p ∧ selective T l F S p ∧ (p.filter fun e => decide (L e.1)).length = M).card

def claim_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ T : Typ, isType T →
    ∀ (L : Fin T.ne → Prop) (first last : Fin T.ne → Ltr d),
    ∃ (c ε : ℝ) (S₀ : ℕ), 0 < ε ∧ 0 < S₀ ∧
      ∀ S : ℕ, S₀ ≤ S → ∀ F : Set SmallNet, mustBlock T d F →
      ∀ B : ℕ, S < B → ∀ U : DataB T d, newType T d B U →
      U.first = first → U.last = last → (∀ e, U.fixed e = none ↔ L e) →
      ∀ w : Fin T.ne → List (Ltr d), followsLetter U B w → consistent w →
      ∀ M N : ℕ, let t := Real.sqrt ((d:ℝ)-1) - ε
      (countW T (lengths w) L F S M N : ℝ) ≤ c * t ^ ((S₀+1)*M+N) ∧
        c * t ^ ((S₀+1)*M+N) ≤ c * t ^ (B*M+N)

end Audit.A4292s49
