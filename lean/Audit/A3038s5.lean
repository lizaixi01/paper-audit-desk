import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s5

open Classical

abbrev XPoint {d : ℕ} {α : Type} (X : Fin d → Finset α) : Type :=
  (i : Fin d) → X i

abbrev XBar {d : ℕ} {α : Type} (X : Fin d → Finset α) (S : Finset (Fin d)) : Type :=
  { f : (i : Fin d) → X i × X i // ∀ i, i ∉ S → (f i).1 = (f i).2 }

noncomputable def xHat {d : ℕ} {α : Type} (X : Fin d → Finset α)
    {S T : Finset (Fin d)} (_hTS : T ⊆ S) (xbar : XBar X S) : Finset (XBar X T) :=
  Finset.univ.filter fun ybar =>
    (∀ i ∈ S \ T, (ybar.1 i).1 = (xbar.1 i).1 ∨ (ybar.1 i).1 = (xbar.1 i).2) ∧
    (∀ i ∉ S \ T, ybar.1 i = xbar.1 i)

noncomputable def xHat0 {d : ℕ} {α : Type} (X : Fin d → Finset α)
    (S : Finset (Fin d)) (xbar : XBar X S) : Finset (XPoint X) :=
  Finset.univ.filter fun x =>
    (∀ i ∈ S, x i = (xbar.1 i).1 ∨ x i = (xbar.1 i).2) ∧
    (∀ i ∉ S, x i = (xbar.1 i).1)

noncomputable def dMap {d : ℕ} {α : Type} (X : Fin d → Finset α)
    (S : Finset (Fin d)) (F : XPoint X → ZMod 2) (xbar : XBar X S) : ZMod 2 :=
  if (xHat0 X S xbar).card = 2 ^ S.card then
    ∑ x ∈ xHat0 X S xbar, F x
  else
    0

noncomputable def dMapS {d : ℕ} {α : Type} (X : Fin d → Finset α)
    (S : Finset (Fin d)) (F0 : ((i : S) → X i) → ZMod 2)
    (ybar : (i : S) → X i × X i) : ZMod 2 :=
  if ∀ i : S, (ybar i).1 ≠ (ybar i).2 then
    ∑ x ∈ Finset.univ.filter (fun x : (i : S) → X i =>
      ∀ i : S, x i = (ybar i).1 ∨ x i = (ybar i).2), F0 x
  else
    0

def IsAdditiveRestrictiveSystem {d : ℕ} {α : Type} (X : Fin d → Finset α)
    (Y Ycirc : ∀ T : Finset (Fin d), Finset (XBar X T))
    (A : Finset (Fin d) → Type) [∀ T, AddCommGroup (A T)]
    (Fsys : ∀ T : Finset (Fin d), XBar X T → A T) : Prop :=
  (∀ T, Ycirc T ⊆ Y T) ∧
  (∀ T, ∀ xbar ∈ Y T, xbar ∈ Ycirc T ↔ Fsys T xbar = 0) ∧
  (∀ T, T.Nonempty →
    Y T = Finset.univ.filter (fun xbar : XBar X T =>
      ∀ (U : Finset (Fin d)) (hU : U ⊂ T), xHat X hU.subset xbar ⊆ Ycirc U)) ∧
  (∀ T, ∀ s ∈ T, ∀ x1 ∈ Y T, ∀ x2 ∈ Y T, ∀ x3 ∈ Y T,
    (∀ i, i ≠ s → x1.1 i = x2.1 i ∧ x2.1 i = x3.1 i) →
    (x1.1 s).2 = (x2.1 s).1 →
    (x3.1 s).1 = (x1.1 s).1 →
    (x3.1 s).2 = (x2.1 s).2 →
    Fsys T x1 + Fsys T x2 = Fsys T x3)

def claim_1 : Prop :=
  ∃ Aconst : ℝ, 0 < Aconst ∧
    ∀ (d : ℕ) (α : Type) [DecidableEq α] (X : Fin d → Finset α)
      (_hdisj : ∀ i j, i ≠ j → Disjoint (X i) (X j))
      (_hnonempty : ∀ i, (X i).Nonempty)
      (S : Finset (Fin d)) (_hS : 2 ≤ S.card)
      (a ε : ℝ), 2 ≤ a → 0 < ε →
      ∀ (n : ℕ), (∀ i ∈ S, n ≤ (X i).card) → (∃ i ∈ S, (X i).card = n) →
      ε < a⁻¹ →
      Real.log (n : ℝ) ≥ Aconst * (6 : ℝ) ^ S.card * Real.log (ε⁻¹) →
      let Gfull : Finset (((i : S) → X i × X i) → ZMod 2) :=
        Finset.univ.image (dMapS X S)
      let Geps : Finset (((i : S) → X i × X i) → ZMod 2) :=
        Gfull.filter fun g =>
          ∃ (Z : Finset (XPoint X)) (F : XPoint X → ZMod 2)
            (Y Ycirc : ∀ T : Finset (Fin d), Finset (XBar X T))
            (A : Finset (Fin d) → Type)
            (instGrp : ∀ T, AddCommGroup (A T))
            (instFin : ∀ T, Fintype (A T))
            (Fsys : ∀ T : Finset (Fin d), XBar X T → A T)
            (ZbarS : Finset (XBar X S)),
            IsAdditiveRestrictiveSystem X Y Ycirc A Fsys ∧
            (Z.Nonempty ∧ ∀ x ∈ Z, ∀ y ∈ Z, ∀ i ∉ S, x i = y i) ∧
            (∀ T ⊆ S, ((@Fintype.card (A T) (instFin T)) : ℝ) ≤ a) ∧
            (∀ xbar ∈ ZbarS, xHat0 X S xbar ⊆ Z ∧
              dMap X S F xbar = g (fun i : S => xbar.1 i.1)) ∧
            (ZbarS = Finset.univ.filter (fun xbar : XBar X S =>
              ∀ (T : Finset (Fin d)) (hT : T ⊂ S),
                (xHat X hT.subset xbar ∩ Ycirc T).Nonempty)) ∧
            (Z = (Ycirc ∅).image (fun xbar : XBar X ∅ => fun i : Fin d => (xbar.1 i).1)) ∧
            (((Z.filter fun x => F x = 1).card : ℝ) >
                (0.5 : ℝ) * (Z.card : ℝ) + ε * (∏ i ∈ S, ((X i).card : ℝ)) ∨
              ((Z.filter fun x => F x = 1).card : ℝ) <
                (0.5 : ℝ) * (Z.card : ℝ) - ε * (∏ i ∈ S, ((X i).card : ℝ)))
      (Geps.card : ℝ) / (Gfull.card : ℝ) ≤
        Real.exp (-(∏ i ∈ S, ((X i).card : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))

end Audit.A3038s5
