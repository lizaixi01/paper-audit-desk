import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1703s1

def simple {n : ℕ} (g : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all (fun u => !(g u u) && (List.finRange n).all (fun v => g u v == g v u))
def degree {n : ℕ} (g : Fin n → Fin n → Bool) (vs : List (Fin n)) (v : Fin n) : ℕ :=
  (vs.filter (g v)).length
def triangle {n : ℕ} (g : Fin n → Fin n → Bool) (v a b : Fin n) : Bool :=
  v != a && v != b && a != b && g v a && g v b && g a b && (degree g (List.finRange n) v==2)
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let rest := subsets xs; rest ++ rest.map (fun ys => x::ys)
def maximum {n : ℕ} (g : Fin n → Fin n → Bool) (test : List (Fin n) → Bool) : ℕ :=
  (subsets (List.finRange n)).foldl
    (fun best vs => if test vs && vs.all (fun v => degree g vs v==1) then max best vs.length else best) 0
def uses {n : ℕ} (v a b : Fin n) (vs : List (Fin n)) : Bool :=
  vs.contains v && (vs.contains a || vs.contains b)
def avoids {n : ℕ} (v a b : Fin n) (vs : List (Fin n)) : Bool :=
  !(vs.contains v) && !(vs.contains a) && !(vs.contains b)
def claim_1 : Prop :=
  ∀ (n : ℕ) (g : Fin n → Fin n → Bool) (v a b : Fin n),
    simple g=true → triangle g v a b=true →
      maximum g (fun vs => uses v a b vs || avoids v a b vs)=maximum g (fun _ => true) ∧
      ((3≤degree g (List.finRange n) a ∨ 3≤degree g (List.finRange n) b) →
        maximum g (uses v a b)=maximum g (fun _ => true))

end Audit.A1703s1
