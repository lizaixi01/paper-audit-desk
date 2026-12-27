import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2868s3

structure LooplessRel (V : Type) where
  Adj : V → V → Prop
  symm : ∀ x y : V, Adj x y → Adj y x
  loopless : ∀ x : V, ¬ Adj x x

structure LoopedRel (V : Type) where
  Adj : V → V → Prop
  symm : ∀ x y : V, Adj x y → Adj y x

def toLoopedRel {V : Type} (G : LooplessRel V) : LoopedRel V where
  Adj := G.Adj
  symm := G.symm

def paperCycle {V : Type} (G : LooplessRel V) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ f : ZMod m → V,
    Function.Injective f ∧
      ∀ i : ZMod m, G.Adj (f i) (f (i + 1))

def paperFiniteGirthAtLeast {V : Type} (G : LooplessRel V) (k : ℕ) : Prop :=
  (∃ m : ℕ, paperCycle G m) ∧ ∀ m : ℕ, paperCycle G m → k ≤ m

def paperStrongProduct {V : Type} [Fintype V] (G : LooplessRel V) (q : ℕ) :
    LooplessRel (V × Fin q) where
  Adj p r := G.Adj p.1 r.1 ∨ (p.1 = r.1 ∧ p.2 ≠ r.2)
  symm := fun p r h =>
    match h with
    | Or.inl hG => Or.inl (G.symm p.1 r.1 hG)
    | Or.inr hEq => Or.inr ⟨hEq.1.symm, fun hji => hEq.2 hji.symm⟩
  loopless := fun p h =>
    match h with
    | Or.inl hG => G.loopless p.1 hG
    | Or.inr hEq => hEq.2 rfl

def paperExponentialGraph {V : Type} [Fintype V] (gamma : LoopedRel V) (c : ℕ) :
    LooplessRel (V → Fin c) where
  Adj phi psi := phi ≠ psi ∧ ∀ x y : V, gamma.Adj x y → phi x ≠ psi y
  symm := fun phi psi h =>
    ⟨fun hEq => h.1 hEq.symm,
     fun x y hxy hEq => h.2 y x (gamma.symm x y hxy) hEq.symm⟩
  loopless := fun phi h => h.1 rfl

def paperProperColoring {V : Type} (G : LooplessRel V) (k : ℕ)
    (f : V → Fin k) : Prop :=
  ∀ x y : V, G.Adj x y → f x ≠ f y

noncomputable def paperChromaticNumber {V : Type} (G : LooplessRel V) : ℕ :=
  sInf { k : ℕ | ∃ f : V → Fin k, paperProperColoring G k f }

def paperCeil31_10 (q : ℕ) : ℕ := (31 * q + 9) / 10

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : LooplessRel V),
    paperFiniteGirthAtLeast G 6 →
      ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
        paperChromaticNumber
          (paperExponentialGraph
            (toLoopedRel (paperStrongProduct G q))
            (paperCeil31_10 q)) >
          paperCeil31_10 q

end Audit.A2868s3
