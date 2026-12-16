import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s16

noncomputable def paper_T (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if a.val = (b.val + (d - 1)) % d then 1 else 0

noncomputable def paper_R (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b =>
    if a = b then
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (d : ℂ))
    else 0

noncomputable def paper_U (d : ℕ) (j k : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  paper_T d ^ j * paper_R d ^ k

noncomputable def paper_kron {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin m × Fin p) (Fin n × Fin q) ℂ :=
  fun x y => A x.1 y.1 * B x.2 y.2

noncomputable def paper_ptrSecond {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => ∑ c : Fin n, M (a, c) (b, c)

noncomputable def paper_ptrFirst {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun a b => ∑ c : Fin m, M (c, a) (c, b)

noncomputable def paper_conj {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  paper_kron A (1 : Matrix (Fin n) (Fin n) ℂ) * M *
    paper_kron A.conjTranspose (1 : Matrix (Fin n) (Fin n) ℂ)

noncomputable def paper_mapTensor {m n p : ℕ}
    (N : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin p) (Fin p) ℂ)
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin p × Fin n) (Fin p × Fin n) ℂ :=
  fun x y => N (fun a b => M (a, x.2) (b, y.2)) x.1 y.1

noncomputable def paper_maxEnt (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y =>
    (1 / (d : ℂ)) * (if x.1 = x.2 then 1 else 0) * (if y.1 = y.2 then 1 else 0)

noncomputable def paperPositive {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ c : ℕ, ∃ K : Fin c → Matrix (Fin d) (Fin d) ℂ,
    A = ∑ i : Fin c, K i * (K i).conjTranspose

def claim_1 : Prop :=
  ∀ (d dOut : ℕ) (hd : 0 < d)
    (N : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin dOut) (Fin dOut) ℂ),
    (∀ (c : ℂ) (A B : Matrix (Fin d) (Fin d) ℂ),
      N (c • A + B) = c • N A + N B) →
    (∀ A : Matrix (Fin d) (Fin d) ℂ, (N A).trace = A.trace) →
    (∀ A : Matrix (Fin d) (Fin d) ℂ, paperPositive A → paperPositive (N A)) →
    let ρ : Matrix (Fin d) (Fin d) ℂ := (1 / (d : ℂ)) • 1
    let φ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := paper_maxEnt d
    (∑ j ∈ Finset.Icc 1 d, ∑ k ∈ Finset.Icc 1 d,
        paper_mapTensor N (paper_conj (paper_U d j k) φ))
      = paper_kron (N (paper_ptrSecond φ)) (paper_ptrFirst φ)
    ∧ paper_kron (N (paper_ptrSecond φ)) (paper_ptrFirst φ) = paper_kron (N ρ) ρ

end Audit.A3828s16
