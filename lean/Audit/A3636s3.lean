import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s3

structure PaperGraph (V : Type*) where
  Adj : V → V → Prop
  adj_symm : ∀ {u v : V}, Adj u v → Adj v u
  adj_irrefl : ∀ v : V, ¬ Adj v v

structure PaperSigning {V : Type*} (G : PaperGraph V) where
  sign : V → V → ℤ
  sign_symm : ∀ {u v : V}, G.Adj u v → sign u v = sign v u
  sign_pm : ∀ {u v : V}, G.Adj u v → sign u v = 1 ∨ sign u v = -1

structure PaperSignedGraph (V : Type*) where
  underlying : PaperGraph V
  signing : PaperSigning underlying

def Balanced {V : Type*} (S : PaperSignedGraph V) : Prop :=
  ∀ (k : ℕ) [NeZero k], 3 ≤ k → ∀ (c : ZMod k → V),
    Function.Injective c →
    (∀ i : ZMod k, S.underlying.Adj (c i) (c (i + 1))) →
    (Finset.prod (Finset.univ : Finset (ZMod k))
      (fun i : ZMod k => S.signing.sign (c i) (c (i + 1)))) = 1

noncomputable def underlyingMatrix {V : Type*} (G : PaperGraph V) : Matrix V V ℝ :=
  Matrix.of (fun u v =>
    @ite ℝ (G.Adj u v) (Classical.propDecidable (G.Adj u v)) (1 : ℝ) 0)

noncomputable def signedMatrix {V : Type*} (S : PaperSignedGraph V) : Matrix V V ℝ :=
  Matrix.of (fun u v =>
    @ite ℝ (S.underlying.Adj u v)
      (Classical.propDecidable (S.underlying.Adj u v))
      ((S.signing.sign u v : ℤ) : ℝ) 0)

noncomputable def matrixSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : Multiset ℝ :=
  Polynomial.roots (Matrix.charpoly A)

noncomputable def sameSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℝ) : Prop :=
  matrixSpectrum A = matrixSpectrum B

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (S : PaperSignedGraph V),
    Balanced S ↔ sameSpectrum (underlyingMatrix S.underlying) (signedMatrix S)

end Audit.A3636s3
