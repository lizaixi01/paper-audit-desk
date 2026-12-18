import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7215

abbrev commRelators {V : Type} (Γ : SimpleGraph V) : Set (FreeGroup V) :=
  {r | ∃ v w : V, Γ.Adj v w ∧ r = FreeGroup.of v * FreeGroup.of w * (FreeGroup.of v)⁻¹ * (FreeGroup.of w)⁻¹}

abbrev RAAG {V : Type} (Γ : SimpleGraph V) : Type := PresentedGroup (commRelators Γ)

def generator {V : Type} {Γ : SimpleGraph V} (v : V) : RAAG Γ := PresentedGroup.of v

def vertexSpan {V : Type} (Γ : SimpleGraph V) (J : Set V) : Subgroup (RAAG Γ) :=
  Subgroup.closure (generator '' J)

def linkSubgroup {V : Type} (Γ : SimpleGraph V) (v : V) : Subgroup (RAAG Γ) :=
  vertexSpan Γ {w | Γ.Adj v w}

def starSet {V : Type} (Γ : SimpleGraph V) (v : V) : Set V :=
  {u | u = v ∨ Γ.Adj v u}

def setProduct {G : Type} [Mul G] (A B : Set G) : Set G :=
  {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}

def IsCompleteSubgraph {V : Type} (Γ : SimpleGraph V) (J : Set V) : Prop :=
  ∀ v ∈ J, ∀ w ∈ J, v ≠ w → Γ.Adj v w

def IsNontrivialJoin {V : Type} (Γ : SimpleGraph V) (J : Set V) : Prop :=
  ∃ J1 J2 : Set V, J1.Nonempty ∧ J2.Nonempty ∧ Disjoint J1 J2 ∧ J = J1 ∪ J2 ∧
    ∀ v ∈ J1, ∀ w ∈ J2, Γ.Adj v w

def IsJoinSubgroup {V : Type} (Γ : SimpleGraph V) (H : Subgroup (RAAG Γ)) : Prop :=
  ∃ J : Set V, IsCompleteSubgraph Γ J ∧ IsNontrivialJoin Γ J ∧ H = vertexSpan Γ J

def InSomeJoinSubgroup {V : Type} {Γ : SimpleGraph V} (g : RAAG Γ) : Prop :=
  ∃ H : Subgroup (RAAG Γ), IsJoinSubgroup Γ H ∧ g ∈ H

noncomputable def minimalWordLength {V : Type} {Γ : SimpleGraph V} (g : RAAG Γ) : ℕ := by
  classical
  exact sInf {n : ℕ | ∃ w : FreeGroup V, w.toWord.length = n ∧ PresentedGroup.mk (commRelators Γ) w = g}

def IsCyclicallyReduced {V : Type} {Γ : SimpleGraph V} (g : RAAG Γ) : Prop :=
  ∀ h : RAAG Γ, minimalWordLength g ≤ minimalWordLength (h⁻¹ * g * h)

def HasNoncyclicCentralizer {V : Type} {Γ : SimpleGraph V} (g : RAAG Γ) : Prop :=
  ¬ ∃ x : RAAG Γ, Subgroup.centralizer ({g} : Set (RAAG Γ)) = Subgroup.zpowers x

def CentralizerInSomeJoinSubgroup {V : Type} {Γ : SimpleGraph V} (g : RAAG Γ) : Prop :=
  ∃ H : Subgroup (RAAG Γ), IsJoinSubgroup Γ H ∧ Subgroup.centralizer ({g} : Set (RAAG Γ)) ≤ H

structure Wall {V : Type} (Γ : SimpleGraph V) where
  base : RAAG Γ
  dir : V

def Wall.coset {V : Type} {Γ : SimpleGraph V} (W : Wall Γ) : Set (RAAG Γ) :=
  {x | ∃ l ∈ linkSubgroup Γ W.dir, x = W.base * l}

def Wall.commutes {V : Type} {Γ : SimpleGraph V} (W₁ W₂ : Wall Γ) : Prop :=
  W₁.dir = W₂.dir ∨ Γ.Adj W₁.dir W₂.dir

def Wall.intersects {V : Type} {Γ : SimpleGraph V} (W₁ W₂ : Wall Γ) : Prop :=
  ∃ x : RAAG Γ, x ∈ W₁.coset ∧ x ∈ W₂.coset ∧ W₁.commutes W₂

def Wall.meetsTwo {V : Type} {Γ : SimpleGraph V} (W₁ W₂ : Wall Γ) : Prop :=
  ∃ W₃ : Wall Γ, W₁.intersects W₃ ∧ W₂.intersects W₃

def StronglySeparated {V : Type} {Γ : SimpleGraph V} (W₁ W₂ : Wall Γ) : Prop :=
  ¬ W₁.intersects W₂ ∧ ∀ W₃ : Wall Γ, ¬ (W₁.intersects W₃ ∧ W₂.intersects W₃)

def letterToGroup {V : Type} (Γ : SimpleGraph V) (l : V × Bool) : RAAG Γ :=
  if l.2 then generator l.1 else (generator l.1)⁻¹

def prefixProduct {V : Type} (Γ : SimpleGraph V) (w : List (V × Bool)) (i : ℕ) : RAAG Γ :=
  ((w.take i).map (letterToGroup Γ)).prod

def wallAt {V : Type} (Γ : SimpleGraph V) (w : List (V × Bool)) (i : Fin w.length) : Wall Γ where
  base := if (w.get i).2 then prefixProduct Γ w i else prefixProduct Γ w (i + 1)
  dir := (w.get i).1

def IsMinimalWordRepresentative {V : Type} (Γ : SimpleGraph V) (w : FreeGroup V) (g : RAAG Γ) : Prop := by
  classical
  exact PresentedGroup.mk (commRelators Γ) w = g ∧ w.toWord.length = minimalWordLength g

def SeparationLengthAtLeast {V : Type} (Γ : SimpleGraph V) (g : RAAG Γ) (k : ℕ) : Prop := by
  classical
  exact ∃ w : FreeGroup V, IsMinimalWordRepresentative Γ w g ∧
    ∃ S : Finset (Fin w.toWord.length), S.card = k ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        StronglySeparated (wallAt Γ w.toWord i) (wallAt Γ w.toWord j)

noncomputable def separationLength {V : Type} (Γ : SimpleGraph V) (g : RAAG Γ) : ℕ∞ :=
  sSup {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ SeparationLengthAtLeast Γ g k}

def JoinLengthAtMost {V : Type} (Γ : SimpleGraph V) (g : RAAG Γ) (k : ℕ) : Prop :=
  ∃ l : List (RAAG Γ), l.length ≤ k ∧ (∀ a ∈ l, InSomeJoinSubgroup a) ∧ l.prod = g

noncomputable def joinLength {V : Type} (Γ : SimpleGraph V) (g : RAAG Γ) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ JoinLengthAtMost Γ g k}

def claim_1 : Prop :=
  ∀ (V : Type) (Γ : SimpleGraph V) (W₁ W₂ : Wall Γ),
    (W₁.intersects W₂ ↔
      W₁.commutes W₂ ∧ W₁.base⁻¹ * W₂.base ∈
        setProduct (linkSubgroup Γ W₁.dir : Set (RAAG Γ)) (linkSubgroup Γ W₂.dir : Set (RAAG Γ))) ∧
    (W₁.meetsTwo W₂ ↔
      ∃ u ∈ starSet Γ W₁.dir ∩ starSet Γ W₂.dir,
        W₁.base⁻¹ * W₂.base ∈
          setProduct (setProduct (linkSubgroup Γ W₁.dir : Set (RAAG Γ))
              (linkSubgroup Γ u : Set (RAAG Γ))) (linkSubgroup Γ W₂.dir : Set (RAAG Γ)))

def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] (Γ : SimpleGraph V) (g : RAAG Γ),
    separationLength Γ g ≤ joinLength Γ g ∧
      joinLength Γ g ≤ 2 * separationLength Γ g + 1

def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] (Γ : SimpleGraph V) (g : RAAG Γ), IsCyclicallyReduced g →
    (InSomeJoinSubgroup g ↔ HasNoncyclicCentralizer g) ∧
    (InSomeJoinSubgroup g ↔ CentralizerInSomeJoinSubgroup g)

end Audit.A7215
