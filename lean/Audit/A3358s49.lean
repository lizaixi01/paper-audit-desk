import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s49

open Matrix

noncomputable def Sfun (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - ∑ j, X i j * b j) ^ 2

noncomputable def Tfun (m : ℕ) (b : Fin m → ℝ) : ℝ :=
  ∑ j, |b j|

noncomputable def cvec (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ)
    (j : Fin m) : ℝ :=
  ∑ i, X i j * (y i - mu i)

noncomputable def Chat (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) : ℝ :=
  sSup (Set.range (cvec n m X y mu))

noncomputable def Aset (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) :
    Finset (Fin m) :=
  Finset.univ.filter (fun j => cvec n m X y mu j = Chat n m X y mu)

noncomputable def XA (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) :
    Matrix (Fin n) {j // j ∈ Aset n m X y mu} ℝ :=
  fun i j => X i j.val

noncomputable def GA (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) :
    Matrix {j // j ∈ Aset n m X y mu} {j // j ∈ Aset n m X y mu} ℝ :=
  (XA n m X y mu)ᵀ * XA n m X y mu

noncomputable def AA (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, (GA n m X y mu)⁻¹ i j) ^ (-(1 / 2 : ℝ))

noncomputable def wA (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) :
    {j // j ∈ Aset n m X y mu} → ℝ :=
  AA n m X y mu • (GA n m X y mu)⁻¹.mulVec (fun _ => 1)

noncomputable def uA (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) :
    Fin n → ℝ :=
  (XA n m X y mu).mulVec (wA n m X y mu)

noncomputable def avec (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ)
    (j : Fin m) : ℝ :=
  ∑ i, X i j * uA n m X y mu i

noncomputable def gammaPos (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ j ∈ (Aset n m X y mu)ᶜ,
    r = (Chat n m X y mu - cvec n m X y mu j) / (AA n m X y mu - avec n m X y mu j) ∧ 0 < r}

noncomputable def gammaJoin (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ) : ℝ :=
  sInf {g : ℝ | 0 < g ∧ ∃ j ∈ (Aset n m X y mu)ᶜ,
    cvec n m X y mu j - g * avec n m X y mu j = Chat n m X y mu - g * AA n m X y mu}

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ),
    (∑ i, y i = 0) →
    (∀ j, ∑ i, X i j = 0) →
    (∀ j, ∑ i, (X i j) ^ 2 = 1) →
    LinearIndependent ℝ (fun j => fun i => X i j) →
    (∀ t : ℝ, 0 ≤ t →
      ∃ b : Fin m → ℝ, Tfun m b ≤ t ∧ (∀ j, 0 ≤ b j) ∧
        ∀ b' : Fin m → ℝ, Tfun m b' ≤ t → (∀ j, 0 ≤ b' j) →
          Sfun n m X y b ≤ Sfun n m X y b') ∧
    (∀ mu : Fin n → ℝ,
      gammaJoin n m X y mu = gammaPos n m X y mu)

end Audit.A3358s49
