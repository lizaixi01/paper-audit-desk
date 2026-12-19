import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5301s10

abbrev UnitR := ↥unitInterval
abbrev Curve := UnitR → UnitR
noncomputable def leftVal (f : Curve) (t : UnitR) := ⨅ x : UnitR, ⨅ _ : x < t, f x
noncomputable def rightVal (f : Curve) (t : UnitR) := ⨆ x : UnitR, ⨆ _ : t < x, f x
def fuzzy (f : Curve) := Antitone f ∧ ∀ t, f t=rightVal f t

abbrev Rule (α : Type) := α → α → α
def iter {α : Type} (T : Rule α) (x : α) : ℕ → α
  | 0 => x
  | n+1 => T (iter T x n) x

def ordinary (T : Rule UnitR) :=
  (∀ x y, T x y=T y x) ∧ (∀ x y z, T (T x y) z=T x (T y z)) ∧
  (∀ x, Monotone (T x)) ∧ (∀ x, T x 1=x)

def arch (T : Rule UnitR) := ∀ x y : UnitR, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 →
  ∃ n : ℕ, iter T x n < y
noncomputable def combine (S T : Rule UnitR) : Rule Curve := fun f g x =>
  ⨆ a : UnitR, ⨆ b : UnitR, ⨆ _ : x < S a b, T (leftVal f a) (leftVal g b)
noncomputable def greatest : Curve := fun x => if x < 1 then 1 else 0
def assocC (F : Rule Curve) :=
  ∀ f g h, fuzzy f → fuzzy g → fuzzy h → F (F f g) h=F f (F g h)
def archRule (F : Rule Curve) :=
  (∀ f g, fuzzy f → fuzzy g → fuzzy (F f g) ∧ F f g=F g f) ∧
  (∀ f, fuzzy f → F f greatest=f) ∧
  (∀ f g h, fuzzy f → fuzzy g → fuzzy h → g ≤ h → F f g ≤ F f h) ∧
  assocC F ∧
  ∀ f g, fuzzy f → fuzzy g → (∀ n, g ≤ iter F f n) → f=greatest ∨ g=0

-- Index zero denotes the first positive power. The GLB is in the
-- lattice of right-continuous curves rather than the ambient function space.
def claim_1 : Prop := ∀ S T : Rule UnitR, ordinary S → ordinary T → arch S → arch T →
  let F := combine S T
  (∀ f, fuzzy f → f < greatest → ∀ g, fuzzy g → (∀ n, g ≤ iter F f n) → g=0) ∧
  (assocC F → archRule F)

end Audit.A5301s10
