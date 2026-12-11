import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2221

def gOne : List (ℕ × ℕ) := [(0,1),(1,2),(0,2)]
def gTwo : List (ℕ × ℕ) :=
  gOne ++ [(3,4),(4,5),(3,5),(0,3),(0,6),(3,6)]
def degree (es : List (ℕ × ℕ)) (v : ℕ) :=
  es.countP (fun (a,b) => a==v || b==v)
def classes (es : List (ℕ × ℕ)) (u v : ℕ) :=
  es.countP (fun (a,b) =>
    let x:=degree es a
    let y:=degree es b
    (x==u && y==v) || (x==v && y==u))

def claim_1 : Prop := classes gOne 2 2 = 2^(1-1)

def claim_2 : Prop := classes gTwo 2 2 = 2 ∧ classes gTwo 2 4 = 6 ∧ classes gTwo 4 4 = 1

theorem refute_claim_1 : ¬ claim_1 := by unfold claim_1; decide +kernel
theorem prove_claim_2 : claim_2 := by unfold claim_2; decide +kernel

end Audit.A2221
