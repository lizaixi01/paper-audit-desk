import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s40

def signToInt : Bool → Int
  | true => 1
  | false => -1

noncomputable def signedAdjacencyMatrix {V : Type} (G : SimpleGraph V)
    (σ : (u v : V) → G.Adj u v → Bool) : Matrix V V Int :=
  letI : DecidableRel G.Adj := fun u v => Classical.propDecidable (G.Adj u v)
  fun i j => if h : G.Adj i j then signToInt (σ i j h) else 0

noncomputable def ordinaryAdjacency {V : Type} (G : SimpleGraph V) : Matrix V V Int :=
  letI : DecidableRel G.Adj := fun u v => Classical.propDecidable (G.Adj u v)
  fun i j => if G.Adj i j then (1 : Int) else 0

noncomputable def degreeMatrix {V : Type} [Fintype V] (G : SimpleGraph V) : Matrix V V Int :=
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableRel G.Adj := fun u v => Classical.propDecidable (G.Adj u v)
  fun i j => if i = j then (G.degree i : Int) else 0

noncomputable def signedLaplacianMatrix {V : Type} [Fintype V] (G : SimpleGraph V)
    (σ : (u v : V) → G.Adj u v → Bool) : Matrix V V Int :=
  degreeMatrix G - signedAdjacencyMatrix G σ

noncomputable def allPositiveAdjacency {V : Type} (G : SimpleGraph V) : Matrix V V Int :=
  signedAdjacencyMatrix G (fun _ _ _ => true)

noncomputable def allNegativeAdjacency {V : Type} (G : SimpleGraph V) : Matrix V V Int :=
  signedAdjacencyMatrix G (fun _ _ _ => false)

noncomputable def allPositiveLaplacian {V : Type} [Fintype V] (G : SimpleGraph V) : Matrix V V Int :=
  signedLaplacianMatrix G (fun _ _ _ => true)

noncomputable def allNegativeLaplacian {V : Type} [Fintype V] (G : SimpleGraph V) : Matrix V V Int :=
  signedLaplacianMatrix G (fun _ _ _ => false)

noncomputable def ordinaryLaplacian {V : Type} [Fintype V] (G : SimpleGraph V) : Matrix V V Int :=
  degreeMatrix G - ordinaryAdjacency G

noncomputable def signlessLaplacian {V : Type} [Fintype V] (G : SimpleGraph V) : Matrix V V Int :=
  degreeMatrix G + ordinaryAdjacency G

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    allPositiveAdjacency G = ordinaryAdjacency G ∧
    allPositiveLaplacian G = ordinaryLaplacian G ∧
    allNegativeLaplacian G = signlessLaplacian G

end Audit.A3636s40
