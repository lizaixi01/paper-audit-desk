import Mathlib

set_option autoImplicit false

namespace Audit.A1682s3

noncomputable def charVec {v : ℕ} (S : Set (Fin v)) : Fin v → ℝ :=
  fun i => @ite ℝ (i ∈ S) (Classical.propDecidable (i ∈ S)) 1 0

noncomputable def adjMat {v : ℕ} (G : SimpleGraph (Fin v)) : Matrix (Fin v) (Fin v) ℝ :=
  fun i j => @ite ℝ (G.Adj i j) (Classical.propDecidable (G.Adj i j)) 1 0

def outerMat {v : ℕ} (z : Fin v → ℝ) : Matrix (Fin v) (Fin v) ℝ :=
  fun i j => z i * z j

def walkMat {v : ℕ} (A : Matrix (Fin v) (Fin v) ℝ) (z : Fin v → ℝ) :
    Matrix (Fin v) (Fin v) ℝ :=
  fun i j => Matrix.mulVec (A ^ Fin.val j) z i

def famMat {v : ℕ} (A : Matrix (Fin v) (Fin v) ℝ) (z : Fin v → ℝ) :
    Fin v × Fin v → Matrix (Fin v) (Fin v) ℝ :=
  fun p => (A ^ Fin.val p.fst) * outerMat z * (A ^ Fin.val p.snd)

def claim_1 : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (S : Set (Fin v)),
    (IsUnit (walkMat (adjMat G) (charVec S)) ↔
      Algebra.adjoin ℝ ({adjMat G, outerMat (charVec S)} :
        Set (Matrix (Fin v) (Fin v) ℝ)) = ⊤) ∧
    (Algebra.adjoin ℝ ({adjMat G, outerMat (charVec S)} :
        Set (Matrix (Fin v) (Fin v) ℝ)) = ⊤ ↔
      LinearIndependent ℝ (famMat (adjMat G) (charVec S)) ∧
        Submodule.span ℝ (Set.range (famMat (adjMat G) (charVec S))) = ⊤)

end Audit.A1682s3
