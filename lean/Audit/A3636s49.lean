import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s49

noncomputable def kron {α β γ δ : Type}
    (A : Matrix α β ℝ)
    (B : Matrix γ δ ℝ) :
    Matrix (α × γ) (β × δ) ℝ :=
  fun i j => A i.1 j.1 * B i.2 j.2

noncomputable def multiKron :
    (ν : ℕ) → (m n : Fin ν → ℕ) →
    ((i : Fin ν) → Matrix (Fin (m i)) (Fin (n i)) ℝ) →
    Matrix ((i : Fin ν) → Fin (m i)) ((i : Fin ν) → Fin (n i)) ℝ
  | 0, m, n, A =>
      fun _ _ => (1 : ℝ)
  | ν + 1, m, n, A =>
      fun j k =>
        multiKron ν
          (fun i : Fin ν => m (Fin.castSucc i))
          (fun i : Fin ν => n (Fin.castSucc i))
          (fun i : Fin ν => A (Fin.castSucc i))
          (fun i : Fin ν => j (Fin.castSucc i))
          (fun i : Fin ν => k (Fin.castSucc i)) *
        A (Fin.last ν) (j (Fin.last ν)) (k (Fin.last ν))

def claim_1 : Prop :=
  (∀ {α β γ δ ε ζ : Type}
      (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) (C : Matrix ε ζ ℝ)
      (i : α) (j : γ) (l : ε) (i' : β) (j' : δ) (l' : ζ),
      kron (kron A B) C ((i, j), l) ((i', j'), l') =
        kron A (kron B C) (i, (j, l)) (i', (j', l'))) ∧
  (∀ (ν : ℕ), 0 < ν →
    ∀ (m n : Fin ν → ℕ),
      (∀ i : Fin ν, 0 < m i) →
      (∀ i : Fin ν, 0 < n i) →
      ∀ (A : (i : Fin ν) → Matrix (Fin (m i)) (Fin (n i)) ℝ)
        (j : (i : Fin ν) → Fin (m i))
        (k : (i : Fin ν) → Fin (n i)),
        multiKron ν m n A j k =
          (Finset.univ : Finset (Fin ν)).prod (fun i : Fin ν => A i (j i) (k i)))

end Audit.A3636s49
