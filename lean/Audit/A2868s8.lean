import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2868s8

def InitialSeg (n : ℕ) : Type := {i : ℕ // 1 ≤ i ∧ i ≤ n}

def ExpAdj {V : Type} (E : V → V → Prop) (c : ℕ)
    (φ ψ : V → InitialSeg c) : Prop :=
  φ ≠ ψ ∧ ∀ x y : V, E x y → φ x ≠ ψ y

def ProperColoring {V : Type} (E : V → V → Prop) (c : ℕ)
    (F : (V → InitialSeg c) → InitialSeg c) : Prop :=
  ∀ φ ψ : V → InitialSeg c, ExpAdj E c φ ψ → F φ ≠ F ψ

def SuitedColoring {V : Type} (E : V → V → Prop) (c : ℕ)
    (F : (V → InitialSeg c) → InitialSeg c) : Prop :=
  ProperColoring E c F ∧ ∀ i : InitialSeg c, F (fun _ => i) = i

def GammaAdj {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∨ x = y

def StrongAdj {V : Type} (G : SimpleGraph V) (q : ℕ)
    (x y : V × InitialSeg q) : Prop :=
  G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)

def LiftConst {V : Type} (q c : ℕ) (f : V → InitialSeg c) :
    V × InitialSeg q → InitialSeg c :=
  fun p => f p.1

def HasCycleOfLength {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ f : ZMod k → V, Function.Injective f ∧
    ∀ i : ZMod k, G.Adj (f i) (f (i + 1))

def FiniteGirthAtLeastSix {V : Type} (G : SimpleGraph V) : Prop :=
  (∃ k : ℕ, 6 ≤ k ∧ HasCycleOfLength G k) ∧
  ∀ k : ℕ, 3 ≤ k → k < 6 → ¬ HasCycleOfLength G k

def cOfQ (q : ℕ) : ℕ := (31 * q + 9) / 10

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    FiniteGirthAtLeastSix G →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ (q c : ℕ), Q ≤ q → c = cOfQ q →
        ∀ Λ : (V × InitialSeg q → InitialSeg c) → InitialSeg c,
          SuitedColoring (StrongAdj G q) c Λ →
            ∃ Ψ : (V → InitialSeg c) → InitialSeg c,
              (∀ f : V → InitialSeg c, Ψ f = Λ (LiftConst q c f)) ∧
                ProperColoring (GammaAdj G) c Ψ

end Audit.A2868s8
