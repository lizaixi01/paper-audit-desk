import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s52

noncomputable def dotv {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

noncomputable def sqnv {n : ℕ} (u : Fin n → ℝ) : ℝ := dotv u u

noncomputable def currC {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : Fin m → ℝ :=
  fun j => dotv (X j) (fun i => y i - mu i)

noncomputable def Chat {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun j => |currC X y mu j|)

noncomputable def Aset {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j => |currC X y mu j| = Chat X y mu

noncomputable def sgnc {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) (j : Fin m) : ℝ :=
  if currC X y mu j = 0 then 0 else if 0 < currC X y mu j then 1 else -1

noncomputable def Gmat {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : Matrix ↥(Aset X y mu) ↥(Aset X y mu) ℝ :=
  fun i j =>
    dotv (sgnc X y mu (i : Fin m) • X (i : Fin m))
      (sgnc X y mu (j : Fin m) • X (j : Fin m))

noncomputable def qA {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : ℝ :=
  ∑ i : ↥(Aset X y mu), ∑ j : ↥(Aset X y mu), (Gmat X y mu)⁻¹ i j

noncomputable def Acal {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : ℝ := (Real.sqrt (qA X y mu))⁻¹

noncomputable def wvec {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) (i : ↥(Aset X y mu)) : ℝ :=
  Acal X y mu * ∑ l : ↥(Aset X y mu), (Gmat X y mu)⁻¹ i l

noncomputable def uA {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : Fin n → ℝ :=
  ∑ i : ↥(Aset X y mu),
    wvec X y mu i • (sgnc X y mu (i : Fin m) • X (i : Fin m))

noncomputable def avec {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) (j : Fin m) : ℝ := dotv (X j) (uA X y mu)

noncomputable def gamset {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : Set ℝ :=
  {t | ∃ j : Fin m, j ∉ Aset X y mu ∧
    (((t = (Chat X y mu - currC X y mu j) / (Acal X y mu - avec X y mu j)) ∧ 0 < t) ∨
      ((t = (Chat X y mu + currC X y mu j) / (Acal X y mu + avec X y mu j)) ∧ 0 < t))}

noncomputable def ghat {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : ℝ :=
  if Aset X y mu = Finset.univ then Chat X y mu / Acal X y mu else sInf (gamset X y mu)

noncomputable def gbar {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : ℝ := Chat X y mu / Acal X y mu

noncomputable def nextMu {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) : Fin n → ℝ := mu + ghat X y mu • uA X y mu

noncomputable def nextBeta {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (mu : Fin n → ℝ) (b : Fin m → ℝ) : Fin m → ℝ :=
  fun j => b j +
    if h : j ∈ Aset X y mu then
      ghat X y mu * sgnc X y mu j * (Acal X y mu * ∑ l : ↥(Aset X y mu), (Gmat X y mu)⁻¹ ⟨j, h⟩ l)
    else 0

noncomputable def st {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => (0, 0)
  | k + 1 => (nextMu X y (st X y k).1, nextBeta X y (st X y k).1 (st X y k).2)

noncomputable def muhat {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (k : ℕ) : Fin n → ℝ := (st X y k).1

noncomputable def betahat {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (k : ℕ) : Fin m → ℝ := (st X y k).2

noncomputable def betabar {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (k : ℕ) : Fin m → ℝ :=
  fun j =>
    if h : j ∈ Aset X y (muhat X y (k - 1)) then
      ∑ l : ↥(Aset X y (muhat X y (k - 1))),
        (Gmat X y (muhat X y (k - 1)))⁻¹ ⟨j, h⟩ l * dotv (X (l : Fin m)) y
    else 0

noncomputable def ghatk {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (k : ℕ) : ℝ := ghat X y (muhat X y (k - 1))

noncomputable def gbark {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (k : ℕ) : ℝ := gbar X y (muhat X y (k - 1))

noncomputable def rhok {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (k : ℕ) : ℝ := ghatk X y k / gbark X y k

noncomputable def Xbeta {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) :
    Fin n → ℝ := fun i => ∑ j, b j * X j i

noncomputable def Rsq {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (b : Fin m → ℝ) : ℝ := 1 - sqnv (y - Xbeta X b) / sqnv y

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ),
    (∑ i, y i = 0) →
    (∀ j, (∑ i, X j i = 0) ∧ (∑ i, (X j i) ^ 2 = 1)) →
    LinearIndependent ℝ X →
    ∀ k : ℕ, 0 < k → k ≤ m →
      Rsq X y (betabar X y k) - Rsq X y (betahat X y k) =
        ((1 - (rhok X y k) ^ 2) / (rhok X y k * (2 - rhok X y k))) *
          (Rsq X y (betahat X y k) - Rsq X y (betahat X y (k - 1)))

end Audit.A3271s52
