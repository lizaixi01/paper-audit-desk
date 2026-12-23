import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9260

def listsOfLen (q : ℕ) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | m + 1 => Finset.univ.biUnion (fun a => (listsOfLen q m).image (fun l => a :: l))

noncomputable def delS {q : ℕ} (s : ℕ) (y : List (Fin q)) : Finset (List (Fin q)) :=
  (listsOfLen q (y.length - s)).filter (fun x => List.Sublist x y)

noncomputable def insS {q : ℕ} (s : ℕ) (x : List (Fin q)) : Finset (List (Fin q)) :=
  (listsOfLen q (x.length + s)).filter (fun y => List.Sublist x y)

def editStep {α : Type*} [DecidableEq α] (x y : List α) : Prop :=
  (∃ i, i < x.length ∧ y = x.eraseIdx i) ∨ (∃ i, i < y.length ∧ x = y.eraseIdx i)

noncomputable def editDistance {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  sInf {k : ℕ | ∃ p : Fin (k + 1) → List α, p 0 = x ∧ p ⟨k, by omega⟩ = y ∧
    ∀ i : Fin k, editStep (p i.castSucc) (p i.succ)}

noncomputable def maxIndependent {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) : ℕ := by
  classical
  exact ((V.powerset.filter fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ adj x y).image Finset.card).sup id

noncomputable def matchingNumber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (edge : α → Finset β) : ℕ := by
  classical
  exact ((E.powerset.filter fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (edge x) (edge y)).image Finset.card).sup id

def claim_1 : Prop :=
  ∀ q s n : ℕ,
    let V := listsOfLen q n
    let D := fun x : List (Fin q) => delS s x
    let I := fun x : List (Fin q) => insS s x
    let adj := fun x y : List (Fin q) => x ≠ y ∧ editDistance x y ≤ 2 * s
    (∀ x ∈ V, ∀ y ∈ V, adj x y ↔ (D x ∩ D y).Nonempty) ∧
    (∀ x ∈ V, ∀ y ∈ V, adj x y ↔ (I x ∩ I y).Nonempty) ∧
    matchingNumber V D = maxIndependent V adj ∧
    matchingNumber V I = maxIndependent V adj

end Audit.A9260
