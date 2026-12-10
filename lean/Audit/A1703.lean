import Mathlib.Data.Fin.Basic

set_option autoImplicit false

namespace Audit.A1703

def aimSimple {n : Nat} (g : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun u =>
    !(g u u) && (List.finRange n).all (fun v => g u v == g v u)

def aimDegree {n : Nat} (g : Fin n → Fin n → Bool) (vs : List (Fin n)) (v : Fin n) : Nat :=
  (vs.filter (g v)).length

def aimTriangle {n : Nat} (g : Fin n → Fin n → Bool) (v u₁ u₂ : Fin n) : Bool :=
  v != u₁ && v != u₂ && u₁ != u₂ && g v u₁ && g v u₂ && g u₁ u₂ &&
    (aimDegree g (List.finRange n) v == 2)

def aimSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | v :: vs =>
    let rest := aimSubsets vs
    rest ++ rest.map (fun w => v :: w)

def aimBest {n : Nat} (g : Fin n → Fin n → Bool)
    (test : List (Fin n) → Bool) : Nat :=
  (aimSubsets (List.finRange n)).foldl
    (fun best vs =>
      if test vs && vs.all (fun v => aimDegree g vs v == 1) then
        max best vs.length
      else best) 0

def aimUsesSide {n : Nat} (v u₁ u₂ : Fin n) (vs : List (Fin n)) : Bool :=
  vs.contains v && (vs.contains u₁ || vs.contains u₂)

def aimAvoidsTriangle {n : Nat} (v u₁ u₂ : Fin n) (vs : List (Fin n)) : Bool :=
  !(vs.contains v) && !(vs.contains u₁) && !(vs.contains u₂)

def claim_1 : Prop :=
  ∀ (n : Nat) (g : Fin n → Fin n → Bool) (v u₁ u₂ : Fin n),
    aimSimple g = true →
    aimTriangle g v u₁ u₂ = true →
    aimBest g (fun vs => aimUsesSide v u₁ u₂ vs || aimAvoidsTriangle v u₁ u₂ vs) =
      aimBest g (fun _ => true) ∧
    ((3 ≤ aimDegree g (List.finRange n) u₁ ∨ 3 ≤ aimDegree g (List.finRange n) u₂) →
      aimBest g (aimUsesSide v u₁ u₂) = aimBest g (fun _ => true))

end Audit.A1703
