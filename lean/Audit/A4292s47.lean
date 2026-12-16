import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s47

open Finset Filter
open scoped Classical Topology

abbrev SymDraw (d n : ℕ) := Fin (d/2) → Equiv.Perm (Fin n)
abbrev WordD (d k : ℕ) := Fin k → Fin (d/2) × Bool
abbrev Visits (k n : ℕ) := Fin (k+1) → Fin n
abbrev Shape (k : ℕ) := Fin (k+1) → Fin (k+1) → Prop

variable {d k n : ℕ}

def shape (t : Visits k n) : Shape k := fun i j => t i = t j

def entry (w : WordD d k) (i : Fin k) := if (w i).2 then i.castSucc else i.succ
def exitPos (w : WordD d k) (i : Fin k) := if (w i).2 then i.succ else i.castSucc

def follows (w : WordD d k) (t : Visits k n) (g : SymDraw d n) : Prop :=
  ∀ i, g (w i).1 (t (entry w i)) = t (exitPos w i)

noncomputable def chance (w : WordD d k) (t : Visits k n) : ℝ :=
  ((univ.filter (follows w t)).card : ℝ) / Fintype.card (SymDraw d n)

noncomputable def inputs (w : WordD d k) (R : Shape k) (j : Fin (d/2)) : ℕ :=
  Nat.card ((fun i => R (entry w i)) '' {i | (w i).1 = j})

def possible (w : WordD d k) (R : Shape k) :=
  ∃ n : ℕ, ∃ (t : Visits k n) (g : SymDraw d n), shape t = R ∧ follows w t g

noncomputable def vertices (R : Shape k) := Nat.card (Set.range R)

noncomputable def edges (w : WordD d k) (R : Shape k) := ∑ j, inputs w R j

noncomputable def orderW (w : WordD d k) (R : Shape k) : ℤ :=
  (edges w R : ℤ) - vertices R

noncomputable def symChance (w : WordD d k) (R : Shape k) (m : ℕ) : ℝ :=
  ∑ t : Visits k m with shape t = R, chance w t

abbrev PolySeq (d : ℕ) := ℕ → MvPolynomial (Option (Fin (d/2))) ℝ

noncomputable def atInputs (p : PolySeq d) (i : ℕ) (w : WordD d k) (R : Shape k) : ℝ :=
  MvPolynomial.eval (fun v => match v with
    | none => (vertices R : ℝ)
    | some j => inputs w R j) (p i)

def expands (p : PolySeq d) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (w : WordD d m) (R : Shape m), possible w R →
    ∀ᶠ n : ℕ in atTop, HasSum (fun i => atInputs p i w R / (n:ℝ)^i)
      (symChance w R n * (n:ℝ)^(orderW w R))

def reduced (w : WordD d k) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → w j ≠ ((w i).1, !(w i).2)

abbrev Family (d : ℕ) := ∀ k : ℕ, WordD d k → Shape k → Prop

def ssiic (W : Family d) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w R, W k w R →
    possible w R ∧ reduced w ∧ R 0 (Fin.last k)

noncomputable def walkSum (W : Family d) (k n : ℕ) : ℝ :=
  ∑ w : WordD d k, ∑ t : Visits k n with W k w (shape t), chance w t

abbrev Ltr (d : ℕ) := Fin (d/2) × Bool
abbrev Triple (d : ℕ) := Ltr d × ℕ × ℕ
abbrev Form (d : ℕ) := ℕ × List (Triple d)

noncomputable def rankV (R : Shape k) (i : Fin (k+1)) : ℕ :=
  (univ.filter fun j => (∀ l, l < j → ¬ R l j) ∧ ∀ l, R l i → j < l).card

def opposite (e : Triple d) : Triple d :=
  ((e.1.1,!e.1.2), e.2.2, e.2.1)

noncomputable def stepF (w : WordD d k) (R : Shape k) (i : Fin k) : Triple d :=
  (w i, rankV R i.castSucc, rankV R i.succ)

noncomputable def getForm (w : WordD d k) (R : Shape k) : Form d :=
  let x := stepF w R
  (vertices R, ((List.finRange k).filter fun i =>
    decide (∀ j, j < i → x j ≠ x i ∧ x j ≠ opposite (x i))).map x)

def validFamily (W : Family d) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w R, W k w R → possible w R

noncomputable def Wcount (W : Family d) (k : ℕ) (G : Form d) : ℕ :=
  (univ.filter fun x : WordD d k × Shape k => W k x.1 x.2 ∧ getForm x.1 x.2 = G).card

abbrev Walk (G : Form d) (k : ℕ) :=
  (Fin (k+1) → Fin G.1) × (Fin k → Fin G.2.length × Bool)

def legal (G : Form d) (w : Walk G k) : Prop :=
  (w.1 0).val = 0 ∧
  (List.ofFn w.1).eraseDups = List.finRange G.1 ∧
  (List.ofFn (fun i => (w.2 i).1)).eraseDups = List.finRange G.2.length ∧
  ∀ i, let e := G.2.get (w.2 i).1
       let t := if (w.2 i).2 then e else opposite e
       (w.1 i.castSucc).val = t.2.1 ∧ (w.1 i.succ).val = t.2.2 ∧
       ((∀ j, j < i → (w.2 j).1 ≠ (w.2 i).1) → (w.2 i).2 = true)

def claim_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ W : Family d, validFamily W →
    ∀ k : ℕ, 0 < k → ∀ G : Form d, (∀ e ∈ G.2, e.2.1 < G.1 ∧ e.2.2 < G.1) →
    Wcount W k G = (univ.filter fun w : Walk G k => legal G w).card

end Audit.A4292s47
