import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9234

def listsOfLen (q : ℕ) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | m + 1 => Finset.univ.biUnion (fun a => (listsOfLen q m).image (fun l => a :: l))

def delS {q : ℕ} (s : ℕ) (y : List (Fin q)) : Finset (List (Fin q)) :=
  (listsOfLen q y.length).filter (fun z => List.Sublist z y ∧ z.length + s = y.length)

def insS {q : ℕ} (s : ℕ) (x : List (Fin q)) : Finset (List (Fin q)) :=
  (listsOfLen q (x.length + s)).filter (fun z => List.Sublist x z)

noncomputable def commonSubseqLengths {α : Type*} [DecidableEq α] (x y : List α) : Finset ℕ := by
  classical
  exact (Finset.range (min x.length y.length + 1)).filter fun k =>
    ∃ z : List α, z.length = k ∧ List.Sublist z x ∧ List.Sublist z y

noncomputable def commonSubseqMax {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  (commonSubseqLengths x y).sup id

noncomputable def editDistance {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  x.length + y.length - 2 * commonSubseqMax x y

def claim_1 : Prop :=
  ∀ (q n s : ℕ) (x y : List (Fin q)), x.length = n → y.length = n →
    (editDistance x y ≤ 2 * s ↔
      (∃ z, z ∈ delS s x ∧ z ∈ delS s y)) ∧
    ((∃ z, z ∈ delS s x ∧ z ∈ delS s y) ↔
      (∃ z, z ∈ insS s x ∧ z ∈ insS s y))

end Audit.A9234
