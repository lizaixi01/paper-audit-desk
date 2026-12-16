import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s41

universe u

variable {F : Type u} [Field F]

open Classical

noncomputable def Suppv {n : ℕ} (x : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

def kcore {n : ℕ} (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ (Suppv v ⊆ S)

/-- The linear functional $y \mapsto \sum_i v_i y_i$. -/
def dotLin {n : ℕ} (v : Fin n → F) : (Fin n → F) →ₗ[F] F :=
  ∑ i, (v i) • (LinearMap.proj i : (Fin n → F) →ₗ[F] F)

/-- The orthogonal complement $L^{\perp}$ with respect to the standard dot product. -/
def dualSpace {n : ℕ} (L : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  ⨅ v ∈ L, LinearMap.ker (dotLin v)

/-- A generator matrix for $W$: its rows lie in $W$, are linearly independent,
and span $W$. -/
def isGenMatrix {n r : ℕ} (W : Submodule F (Fin n → F)) (M : Fin r → Fin n → F) : Prop :=
  (∀ i, M i ∈ W) ∧ LinearIndependent F M ∧ Submodule.span F (Set.range M) = W

/-- The columns of $M$ indexed by $S$ are linearly independent. -/
def colsIndep {n r : ℕ} (M : Fin r → Fin n → F) (S : Finset (Fin n)) : Prop :=
  LinearIndependent F (fun j : S => (fun i => M i (j : Fin n)))

/-- $T$ is a set of information coordinates for $W$: for some generator matrix of $W$,
the columns indexed by $T$ are linearly independent. -/
def infoCoord {n : ℕ} (W : Submodule F (Fin n → F)) (T : Finset (Fin n)) : Prop :=
  ∃ (r : ℕ) (M : Fin r → Fin n → F), isGenMatrix W M ∧ colsIndep M T

def claim_1 : Prop :=
  ∀ (n k : ℕ) (S : Finset (Fin n)), S.card = k →
    ∀ (L : Submodule F (Fin n → F)),
      (kcore L S ↔
        ∃ T : Finset (Fin n), S ⊆ T ∧ infoCoord (dualSpace L) T) ∧
      (kcore L S ↔
        ∀ (r : ℕ) (M : Fin r → Fin n → F), isGenMatrix (dualSpace L) M → colsIndep M S)

end Audit.A3755s41
