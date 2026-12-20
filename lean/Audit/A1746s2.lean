import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1746s2

def looplessSymmetric {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i, A i i = false) ∧ (∀ i j, A i j = A j i)
def twoColor {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  ∃ color : Fin n → Bool, ∀ i j, A i j = true → color i ≠ color j
def edgePairs {n : ℕ} (A : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => ((List.finRange n).filter (fun j => (i < j : Prop) && A i j)).map (i, ·))
def disjoint {n : ℕ} (e f : Fin n × Fin n) : Bool :=
  (e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 : Prop)
def chooseMatching {n : ℕ} : List (Fin n × Fin n) → ℕ → List (List (Fin n × Fin n))
  | _,0 => [[]]
  | [],_+1 => []
  | e::es,k+1 => (((chooseMatching es k).filter (fun M => M.all (disjoint e))).map (e :: ·)) ++ chooseMatching es (k+1)
def coeffWeight {n : ℕ} (A : Fin n → Fin n → Bool) (w : Fin n × Fin n → ℕ) (k : ℕ) : ℕ :=
  ((chooseMatching (edgePairs A) k).map (fun M => (M.map w).prod)).sum
noncomputable def rightHand {n : ℕ} (A : Fin n → Fin n → Bool) (w : Fin n × Fin n → ℕ) (x : ℝ) : ℝ :=
  ((List.range (n/2+1)).map (fun k => (-1:ℝ)^k * (coeffWeight A w k:ℝ) * x^(n-2*k))).sum
def degree {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  ((List.finRange n).filter (A i)).length
def edgeWeight {n : ℕ} (A : Fin n → Fin n → Bool) (e : Fin n × Fin n) : ℕ :=
  (degree A e.1)^2 + (degree A e.2)^2
noncomputable def sombor {n : ℕ} (A : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if A i j then Real.sqrt (edgeWeight A (i,j)) else 0
def claim_1 : Prop := ∀ n : ℕ, ∀ A : Fin n → Fin n → Bool,
  looplessSymmetric A → twoColor A → ∀ x : ℝ,
  (x • 1 - sombor A).det = rightHand A (edgeWeight A) x

end Audit.A1746s2
