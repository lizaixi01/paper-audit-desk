import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2235

def cFiveEdges : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(0,4)]

def adjacent (a b : ℕ) := cFiveEdges.contains (a,b) || cFiveEdges.contains (b,a)

def separatedEdges (e f : ℕ × ℕ) :=
  ([e.1,e.2] : List ℕ).all (fun a => ([f.1,f.2] : List ℕ).all (fun b => (a != b) && !adjacent a b))

def claim_1 : Prop := ∃ reg : ℕ, reg=1+2 ∧ reg≤5/3+1
def claim_2 : Prop := cFiveEdges.length=5 ∧
  cFiveEdges.all (fun e => cFiveEdges.all (fun f => !separatedEdges e f)) = true

theorem refute_claim_1 : ¬ claim_1 := by
  rintro ⟨r,hr,hb⟩
  omega

theorem prove_claim_2 : claim_2 := by unfold claim_2; decide +kernel

end Audit.A2235
