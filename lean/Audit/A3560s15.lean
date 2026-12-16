import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s15

def GraphDeg {V : Type*} [Fintype V] (adj : V → V → ℕ) (v : V) : ℕ :=
  ∑ w : V, adj v w

def GraphConn {V : Type*} [Fintype V] (adj : V → V → ℕ) : Prop :=
  ∀ u v : V, ∃ l : List V, l.head? = some u ∧ l.getLast? = some v ∧
    ∀ i : ℕ, ∀ hi : i + 1 < l.length,
      0 < adj (l.get ⟨i, by omega⟩) (l.get ⟨i + 1, hi⟩)

def LapInt {V : Type*} [Fintype V] (adj : V → V → ℕ) (f : V → ℤ) (v : V) : ℤ :=
  ∑ w : V, (adj v w : ℤ) * (f v - f w)

def DivDeg {V : Type*} [Fintype V] (D : V → ℤ) : ℤ := ∑ v : V, D v

def Outdeg {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → ℕ)
    (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w : V => w ∉ A), adj v w

def LapMat {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → ℕ) :
    Matrix V V ℚ :=
  fun i j => if i = j then (GraphDeg adj i : ℚ) else -(adj i j : ℚ)

noncomputable def jFun {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → ℕ)
    (q p v : V) : ℚ :=
  if hp : p = q then 0
  else if hv : v = q then 0
  else
    ((LapMat adj).submatrix (fun x : {x : V // x ≠ q} => x.val)
      (fun x : {x : V // x ≠ q} => x.val))⁻¹ ⟨p, hp⟩ ⟨v, hv⟩

noncomputable def step1 {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → ℕ)
    (q : V) (D : V → ℤ) : V → ℤ :=
  fun v => D v - LapInt adj (fun w => ⌊∑ p : V, jFun adj q w p * (D p : ℚ)⌋) v

def EffOut {V : Type*} [DecidableEq V] (q : V) (D : V → ℤ) : Prop :=
  ∀ v : V, v ≠ q → 0 ≤ D v

def chiFun {V : Type*} [DecidableEq V] (A : Finset V) : V → ℤ :=
  fun v => if v ∈ A then 1 else 0

inductive Step2Run {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → ℕ)
    (q : V) : (V → ℤ) → (V → ℤ) → ℕ → Prop
  | done (D : V → ℤ) : EffOut q D → Step2Run adj q D D 0
  | borrow (D D' : V → ℤ) (k : ℕ) (v : V) : v ≠ q → D v < 0 →
      Step2Run adj q (fun w => D w + LapInt adj (chiFun {v}) w) D' k →
      Step2Run adj q D D' (k + 1)

inductive Step3Run {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → ℕ)
    (q : V) : (V → ℤ) → Finset V → (V → ℤ) → ℕ → Prop
  | done (D : V → ℤ) : Step3Run adj q D ∅ D 0
  | peel (D D' : V → ℤ) (A : Finset V) (k : ℕ) (v : V) :
      A.Nonempty → v ∈ A → D v < Outdeg adj A v →
      Step3Run adj q D (A.erase v) D' k →
      Step3Run adj q D A D' k
  | fire (D D' : V → ℤ) (A : Finset V) (k : ℕ) :
      A.Nonempty → (∀ v ∈ A, Outdeg adj A v ≤ D v) →
      Step3Run adj q (fun w => D w - LapInt adj (chiFun A) w)
        (Finset.univ.erase q) D' k →
      Step3Run adj q D A D' (k + 1)

def QReduced {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → ℕ)
    (q : V) (D : V → ℤ) : Prop :=
  EffOut q D ∧
  ∀ A : Finset V, A.Nonempty → A ⊆ Finset.univ.erase q →
    ∃ v ∈ A, D v < (Outdeg adj A v : ℤ)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → ℕ),
    (∀ u v : V, adj u v = adj v u) →
    (∀ v : V, adj v v = 0) →
    GraphConn adj →
    ∀ (q : V) (D : V → ℤ),
    ∃ (D2 Dred : V → ℤ) (k2 k3 : ℕ),
      Step2Run adj q (step1 adj q D) D2 k2 ∧
      Step3Run adj q D2 (Finset.univ.erase q) Dred k3 ∧
      QReduced adj q Dred ∧
      ((k2 + k3 : ℚ) <
        3 * ∑ v : V, ∑ p : V, jFun adj q p v * (GraphDeg adj v : ℚ))

end Audit.A3560s15
