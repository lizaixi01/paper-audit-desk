import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s27

def spin := Fin 14 → Int

def validSpin (s : spin) : Prop := ∀ i, s i = 1 ∨ s i = -1

def corr (s : spin) (k : ℕ) : Int :=
  ∑ i : Fin (14 - k), s ⟨i.val, by omega⟩ * s ⟨i.val + k, by omega⟩

def energy (s : spin) : Int :=
  ∑ k ∈ Finset.range 13, (corr s (k + 1)) ^ 2

def act (s : spin) (r c a : Bool) : spin :=
  fun i =>
    let j : Fin 14 := if r then i.rev else i
    let x := s j
    let y := if c then -x else x
    if a && i.val % 2 = 0 then -y else y

def decodeRuns : List ℕ → List Int
  | [] => []
  | n :: ns => List.replicate n 1 ++ (decodeRuns ns).map Neg.neg

def listedSpin (runs : List ℕ) : spin :=
  fun i => (decodeRuns runs).getD i.val 0

def runsOfAux : ℕ → List Int → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
      let same := xs.takeWhile (· = x)
      let rest := xs.drop same.length
      (same.length + 1) :: runsOfAux n rest

def runLengths (s : spin) : List ℕ :=
  runsOfAux (List.ofFn s).length (List.ofFn s)

def encodings : List (List ℕ) :=
  [[4, 1, 1, 1, 2, 2, 2, 1],
   [6, 2, 2, 1, 1, 1, 1],
   [5, 2, 2, 2, 1, 1, 1],
   [3, 3, 1, 1, 1, 2, 1, 2],
   [4, 1, 1, 1, 1, 2, 2, 2],
   [4, 2, 2, 1, 1, 1, 1, 2],
   [5, 2, 2, 1, 1, 1, 2],
   [5, 3, 1, 1, 1, 2, 1]]

def claim_1 : Prop :=
  (∀ s : spin, validSpin s → 19 ≤ energy s) ∧
  (∀ runs ∈ encodings, validSpin (listedSpin runs) ∧ energy (listedSpin runs) = 19) ∧
  (∀ s : spin, validSpin s → energy s = 19 →
    ∃ r c a : Bool, runLengths (act s r c a) ∈ encodings)

end Audit.A3489s27
