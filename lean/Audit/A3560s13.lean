import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s13

def degOfVertex {V : Type*} [Fintype V] (adj : V → V → ℕ) (v : V) : ℕ :=
  ∑ w : V, adj v w

noncomputable def laplacianMat {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → ℕ) : Matrix V V ℚ :=
  fun v w => if v = w then (degOfVertex adj v : ℚ) else (-(adj v w : ℚ))

noncomputable def reducedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → ℕ) (q : V) :
    Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℚ :=
  fun v w => laplacianMat adj v w

noncomputable def genInvLq {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → ℕ) (q : V) : Matrix V V ℚ :=
  let QredInv := (reducedLaplacian adj q)⁻¹
  fun v w => if hv : v ≠ q then
    if hw : w ≠ q then QredInv ⟨v, hv⟩ ⟨w, hw⟩ else 0
  else 0

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (adj : V → V → ℕ)
    (adj_symm : ∀ u v : V, adj u v = adj v u)
    (adj_noloop : ∀ v : V, adj v v = 0)
    (connected : ∀ u v : V, u ≠ v → ∃ (p : ℕ → V) (N : ℕ),
      p 0 = u ∧ p N = v ∧ ∀ i, i < N → adj (p i) (p (i + 1)) > 0)
    (q : V) (D : V → ℤ),
    let Q := laplacianMat adj
    let Lq := genInvLq adj q
    let LvD : V → ℚ := Lq.mulVec (fun v => (D v : ℚ))
    let floorLvD : V → ℤ := fun v => ⌊LvD v⌋
    let Qfloor : V → ℚ := Q.mulVec (fun v => (floorLvD v : ℚ))
    let D' : V → ℤ := fun v => D v - ⌊Qfloor v⌋
    ∀ v : V, v ≠ q → |(D' v : ℤ)| < (degOfVertex adj v : ℤ)

end Audit.A3560s13
