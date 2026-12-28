import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s1

universe u

abbrev Buyer {α : Type u} (s : α) : Type u :=
  {i : α // i ≠ s}

abbrev AgentAction (α : Type u) :=
  Option (ℝ × Finset α)

abbrev Profile {α : Type u} (s : α) : Type u :=
  Buyer s → AgentAction α

def Active {α : Type u} (a : AgentAction α) : Prop :=
  a ≠ none

def ValidAction {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (i : Buyer s) (a : AgentAction α) : Prop :=
  match a with
  | none => True
  | some (v, R) => 0 ≤ v ∧ R ⊆ r i.1

def ValidProfile {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) : Prop :=
  ∀ i : Buyer s, ValidAction s r i (prof i)

def Spread {α : Type u} (a : AgentAction α) : Finset α :=
  match a with
  | none => ∅
  | some (_, R) => R

def Edge {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) (u v : α) : Prop :=
  (u = s ∧ v ∈ r s) ∨
    ∃ h : u ≠ s, v ∈ Spread (prof ⟨u, h⟩)

def Reaches {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) (u v : α) : Prop :=
  Relation.ReflTransGen (Edge s r prof) u v

def EdgeAvoiding {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) (i u v : α) : Prop :=
  u ≠ i ∧ v ≠ i ∧ Edge s r prof u v

def ReachesAvoiding {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) (i u v : α) : Prop :=
  Relation.ReflTransGen (EdgeAvoiding s r prof i) u v

def Receives {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) (i : Buyer s) : Prop :=
  Relation.ReflTransGen
    (fun (u v : α) => Edge s r prof u v ∧ u ≠ i.1) s i.1

def Critical {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) (i j : Buyer s) : Prop :=
  i ≠ j ∧ Active (prof i) ∧ Active (prof j) ∧
    Reaches s r prof s j.1 ∧
    ¬ ReachesAvoiding s r prof i.1 s j.1

def Feasible {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) : Prop :=
  ValidProfile s r prof ∧
    ∀ i : Buyer s, Active (prof i) → Receives s r prof i

noncomputable def Normalize {α : Type u} [DecidableEq α] (s : α)
    (r : α → Finset α) (prof : Profile s) : Profile s :=
  letI : DecidablePred (fun i : Buyer s => Receives s r prof i) :=
    fun i => Classical.propDecidable (Receives s r prof i)
  fun i => if Receives s r prof i then prof i else none

def WithSpread {α : Type u} [DecidableEq α] (s : α)
    (prof : Profile s) (i : Buyer s) (R : Finset α) : Profile s :=
  match prof i with
  | none => Function.update prof i (some (0, R))
  | some (v, _) => Function.update prof i (some (v, R))

def dSet {α : Type u} [DecidableEq α] (s : α) (r : α → Finset α)
    (prof : Profile s) (i : Buyer s) : Set (Buyer s) :=
  {j : Buyer s | Active (prof i) ∧ (j = i ∨ Critical s r prof i j)}

def claim_1 : Prop :=
  ∀ {α : Type u} [DecidableEq α] [Fintype α],
  ∀ (s : α) (r : α → Finset α),
    (∀ i : α, i ∉ r i) →
    (∀ i : α, r i ≠ ∅) →
    ∀ (prof : Profile s) (i : Buyer s) (r' r'' : Finset α),
      Feasible s r prof →
      Active (prof i) →
      r' ⊆ r i.1 →
      r'' ⊆ r i.1 →
      r' ⊆ r'' →
      dSet s r (Normalize s r (WithSpread s prof i r')) i ⊆
        dSet s r (Normalize s r (WithSpread s prof i r'')) i

end Audit.A2888s1
