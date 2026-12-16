import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2350s2

def Vertex := {s : Fin 5 → Bool // (Finset.univ.filter (fun i => s i)).card % 2 = 0}

def AdjL (a b : Vertex) : Prop :=
  (Finset.univ.filter (fun i => ¬ (a.1 i = b.1 i))).card = 4

def v00000 : Vertex := ⟨![false, false, false, false, false], by decide⟩
def v00011 : Vertex := ⟨![false, false, false, true, true], by decide⟩
def v01100 : Vertex := ⟨![false, true, true, false, false], by decide⟩
def v10001 : Vertex := ⟨![true, false, false, false, true], by decide⟩
def v00110 : Vertex := ⟨![false, false, true, true, false], by decide⟩
def v11000 : Vertex := ⟨![true, true, false, false, false], by decide⟩
def v10100 : Vertex := ⟨![true, false, true, false, false], by decide⟩

def Xset : Set Vertex := {v00000, v00011, v01100, v10001, v00110, v11000}

def Neigh (a : Vertex) : Set Vertex := {w : Vertex | AdjL a w}

def ZEquiv (Z : Set Vertex) (a b : Vertex) : Prop :=
  Neigh a ∩ Z = Neigh b ∩ Z

def ZClass (Z : Set Vertex) (a : Vertex) : Set Vertex :=
  {w : Vertex | ZEquiv Z w a}

def claim_1 : Prop :=
  v00011 ≠ v01100 ∧
  v00110 ∈ Xset ∧
  v00110 ≠ v00000 ∧
  ¬ ZEquiv (Xset \ {v00110}) v00011 v01100 ∧
  ZClass (Xset \ {v00110}) v00011 = {v00011} ∧
  ZClass (Xset \ {v00110}) v01100 = {v10100}

end Audit.A2350s2
