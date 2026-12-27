import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s5

def Vertex (n : ℕ) := Fin n → Fin 2

noncomputable def hammingDistance {n : ℕ} (u v : Vertex n) : ℕ :=
  letI : DecidablePred (fun i : Fin n => u i ≠ v i) :=
    fun i => Classical.propDecidable (u i ≠ v i);
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

def coordinateSet {n : ℕ} (U : Set (Vertex n)) : Set (Fin n) :=
  {i | ∃ v ∈ U, ∃ w ∈ U, v i ≠ w i}

def cubeHull {n : ℕ} (U : Set (Vertex n)) : Set (Vertex n) :=
  {v | ∀ u ∈ U, ∀ i : Fin n, i ∉ coordinateSet U → v i = u i}

noncomputable def PreservesHammingOn {m n : ℕ} (A : Set (Vertex m))
    (B : Set (Vertex n)) (g : Vertex m → Vertex n) : Prop :=
  (∀ x ∈ A, g x ∈ B) ∧
    ∀ x ∈ A, ∀ y ∈ A,
      hammingDistance x y = hammingDistance (g x) (g y)

noncomputable def FeasibleMap {m n : ℕ} (V : Set (Vertex m))
    (U : Set (Vertex n)) (f : Vertex m → Vertex n) : Prop :=
  (∀ v ∈ V, f v ∈ U) ∧
    ∃ g : Vertex m → Vertex n,
      PreservesHammingOn (cubeHull V) (cubeHull U) g ∧
        ∀ v ∈ V, g v = f v

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (V : Set (Vertex m)) (U : Set (Vertex n))
    (f : Vertex m → Vertex n),
    FeasibleMap V U f →
      ∃ φ : ({e : Fin m // e ∈ coordinateSet V} →
        {j : Fin n // j ∈ coordinateSet U}),
        Function.Injective φ ∧
          (∀ (V' : Set (Vertex m)), V' ⊆ V →
            coordinateSet (f '' V') =
              {j : Fin n |
                ∃ e : {e : Fin m // e ∈ coordinateSet V},
                  (e : Fin m) ∈ coordinateSet V' ∧ (φ e : Fin n) = j}) ∧
          (∀ v0 ∈ V, ∀ g : Vertex m → Vertex n,
            (∀ v ∈ V, g v ∈ U) →
              (∀ (V' : Set (Vertex m)), V' ⊆ V →
                coordinateSet (g '' V') =
                  {j : Fin n |
                    ∃ e : {e : Fin m // e ∈ coordinateSet V},
                      (e : Fin m) ∈ coordinateSet V' ∧ (φ e : Fin n) = j}) →
              g v0 = f v0 → ∀ v ∈ V, g v = f v)

end Audit.A3500s5
