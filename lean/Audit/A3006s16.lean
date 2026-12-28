import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s16

def boolAdjEdgeCount {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val < p.2.val ∧ A p.1 p.2 = true)).card

def IsSimpleBoolAdj {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i : Fin n, A i i = false) ∧
  (∀ i j : Fin n, A i j = A j i)

def cyclicNext (m : ℕ) (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt (i.val + 1) hm⟩

def HasCycleOfLength {n : ℕ} (A : Fin n → Fin n → Bool) (m : ℕ) : Prop :=
  ∃ hm : 0 < m, ∃ f : Fin m → Fin n,
    Function.Injective f ∧
    ∀ i : Fin m, A (f i) (f (cyclicNext m hm i)) = true

def IsCycleFree {n : ℕ} (A : Fin n → Fin n → Bool) (m : ℕ) : Prop :=
  ¬ HasCycleOfLength A m

noncomputable def extremalNumber (n m : ℕ) : ℕ :=
  let P : ℕ → Prop := fun e =>
    ∃ A : Fin n → Fin n → Bool,
      IsSimpleBoolAdj A ∧ IsCycleFree A m ∧ boolAdjEdgeCount A = e
  letI : DecidablePred P := fun e => Classical.propDecidable (P e)
  (Finset.range (n * n + 1)).sup (fun e => if P e then e else 0)

def inFirstPart (n : ℕ) (i : Fin n) : Bool :=
  decide (i.val < (n + 1) / 2)

def turanBipartiteGraph (n : ℕ) : Fin n → Fin n → Bool :=
  fun i j => inFirstPart n i != inFirstPart n j

def claim_1 : Prop :=
  (∀ n : ℕ,
    boolAdjEdgeCount (turanBipartiteGraph n) = n ^ 2 / 4) ∧
  (∀ n k : ℕ, 1 ≤ k →
    IsCycleFree (turanBipartiteGraph n) (2 * k + 1) ∧
    extremalNumber n (2 * k + 1) ≥ n ^ 2 / 4)

end Audit.A3006s16
