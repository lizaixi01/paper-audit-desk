import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s28

abbrev Truth := Set.Icc (0:ℝ) 1
abbrev Op := Truth → Truth → Truth

def orderPreserving (F : Op) : Prop :=
  (∀ x, Monotone (F x)) ∧ (∀ y, Monotone (fun x => F x y))

def relaxed (F : Op) (k : Truth) : Prop :=
  orderPreserving F ∧
  (∀ x, x ≤ k → F ⊥ x = x) ∧ (∀ x, k ≤ x → F ⊤ x = x) ∧
  (∀ x, F k x = k ∧ F x k = k)

def unitOp (U : Op) (e : Truth) : Prop :=
  orderPreserving U ∧ (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧ ∀ x, U x e = x

def weakCont (U : Op) (e : Truth) : Prop :=
  ContinuousOn (Function.uncurry U) ((Set.Iic e) ×ˢ (Set.Iic e)) ∧
  ContinuousOn (Function.uncurry U) ((Set.Ici e) ×ˢ (Set.Ici e))

def normC (T : Op) : Prop := unitOp T ⊤ ∧ Continuous (Function.uncurry T)
def conormC (S : Op) : Prop := unitOp S ⊥ ∧ Continuous (Function.uncurry S)

def paired (S T : Op) : Prop :=
  conormC S ∧ normC T ∧ ∃ s : Truth → ℝ,
    Continuous s ∧ StrictMono s ∧ s ⊥ = 0 ∧ s ⊤ = 1 ∧
    (∀ x y, s (S x y) = min 1 (s x + s y)) ∧
    ∀ x y, s (T x y) = s x * s y

noncomputable def localArg (a b x : Truth) : Truth :=
  ⟨max 0 (min 1 ((x.val - a.val)/(b.val - a.val))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

noncomputable def stretch (a b : Truth) (G : Op) (x y : Truth) : ℝ :=
  a.val + (b.val - a.val) * (G (localArg a b x) (localArg a b y)).val

def convTruth (f : Truth → Truth) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

def comparison (f g h : Truth → Truth) (p q s t y : Truth) : Prop :=
  min (min (min (f p) (g q)) (f s)) (h t) ≤ min (min (f y) (g q)) (h t)

-- The enclosing subcase is (3.7) and (3.8).
def caseA (F U : Op) (k e a : Truth) : Prop :=
  e < k ∧ k ≤ a ∧ a < ⊤ ∧ ∃ S₁ S₂ T₁ S T : Op,
    conormC S₁ ∧ conormC S₂ ∧ normC T₁ ∧ paired S T ∧
    (∀ x y, (U x y).val =
      if max x y ≤ e then (min x y).val
      else if a ≤ min x y then stretch a ⊤ S x y
      else (max x y).val) ∧
    ∀ x y, (F x y).val =
      if max x y ≤ e then stretch ⊥ e S₁ x y
      else if e ≤ min x y ∧ max x y ≤ k then stretch e k S₂ x y
      else if k ≤ min x y ∧ max x y ≤ a then stretch k a T₁ x y
      else if a ≤ min x y then stretch a ⊤ T x y
      else if min x y ≤ e ∧ e ≤ max x y ∧ max x y ≤ k then (max x y).val
      else if k ≤ min x y ∧ min x y ≤ a ∧ a ≤ max x y then (min x y).val
      else k.val

def claim_1 : Prop :=
  ∀ (F U : Op) (k e a : Truth), ⊥ < k → k < ⊤ → ⊥ < e → e < ⊤ →
    relaxed F k → (∀ x y, F x y = F y x) → (∀ x y z, F (F x y) z = F x (F y z)) →
    Continuous (Function.uncurry F) → unitOp U e → weakCont U e → U ⊤ ⊥ = ⊤ →
    (∀ x y z, U y z < ⊤ → F x (U y z) = U (F x y) (F x z)) → caseA F U k e a →
    ∀ f g h, convTruth f → ∀ p q s t y z,
      a ≤ p → a ≤ q → a ≤ s → a ≤ t → a ≤ y → a ≤ z → z < ⊤ → U q t < ⊤ →
      U (F p q) (F s t) = z → U (F y q) (F y t) = z →
      comparison f g h p q s t y

end Audit.A5075s28
