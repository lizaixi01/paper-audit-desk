import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s3

def IsHermitianMat {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  ∀ i j : ι, M i j = star (M j i)

def IsPosSemidefMat {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  IsHermitianMat M ∧
    ∀ x : ι → ℂ, 0 ≤ (Finset.sum (Finset.univ : Finset ι) fun i =>
      Finset.sum (Finset.univ : Finset ι) fun j => star (x i) * M i j * x j).re

def IsDensityMat {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  IsPosSemidefMat ρ ∧ Finset.sum (Finset.univ : Finset ι) (fun i => ρ i i) = 1

def IsTracePreserving {d d' : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) : Prop :=
  ∀ σ : Matrix (Fin d) (Fin d) ℂ,
    Finset.sum (Finset.univ : Finset (Fin d')) (fun j => Φ σ j j) =
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i => σ i i)

def cpLift {d d' : ℕ} (k : ℕ)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (M : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    Matrix (Fin d' × Fin k) (Fin d' × Fin k) ℂ :=
  fun (a, r) (b, s) => Φ (fun i j => M (i, r) (j, s)) a b

def IsCompletelyPositive {d d' : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) : Prop :=
  ∀ k : ℕ, ∀ M : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ,
    IsPosSemidefMat M → IsPosSemidefMat (cpLift k Φ M)

def IsEigenDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι ℂ) (v : ι → (ι → ℂ)) (ev : ι → ℝ) : Prop :=
  (∀ i j : ι, Finset.sum (Finset.univ : Finset ι) (fun k => star (v i k) * v j k) =
    if i = j then 1 else 0) ∧
  (∀ a b : ι, σ a b = Finset.sum (Finset.univ : Finset ι)
    (fun i => (ev i : ℂ) * v i a * star (v i b))) ∧
  (∀ i : ι, 0 ≤ ev i)

open Classical in
noncomputable def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι ℂ) : ℝ :=
  sInf { H : ℝ | ∃ (v : ι → (ι → ℂ)) (ev : ι → ℝ),
    IsEigenDecomp σ v ev ∧
    H = - Finset.sum (Finset.univ : Finset ι)
      (fun i => if ev i = 0 then 0 else ev i * (Real.log (ev i) / Real.log 2)) }

def tensorPowMap {d d' : ℕ} (n : ℕ)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    Matrix (Fin n → Fin d') (Fin n → Fin d') ℂ :=
  fun a b =>
    Finset.sum (Finset.univ : Finset (Fin n → Fin d)) fun c =>
      Finset.sum (Finset.univ : Finset (Fin n → Fin d)) fun e =>
        M c e * Finset.prod (Finset.univ : Finset (Fin n)) fun i =>
          Φ (fun u v => if u = c i ∧ v = e i then 1 else 0) (a i) (b i)

def ketProd {d n : ℕ} (v : Fin d → (Fin d → ℂ))
    (α : Fin n → Fin d) : (Fin n → Fin d) → ℂ :=
  fun s => Finset.prod (Finset.univ : Finset (Fin n)) (fun i => v (α i) (s i))

open Classical in
noncomputable def typicalSeqs (d n : ℕ) (ev : Fin d → ℝ) (δ : ℝ) :
    Finset (Fin n → Fin d) :=
  Finset.univ.filter fun α : Fin n → Fin d =>
    (∀ k : Fin n, 0 < ev (α k)) ∧
    (∀ j : Fin d, 0 < ev j →
      abs (((Finset.univ.filter fun k : Fin n => α k = j).card : ℝ) - ev j * (n : ℝ)) <
        δ * (n : ℝ))

open Classical in
noncomputable def typicalSubspace (d n : ℕ) (v : Fin d → (Fin d → ℂ))
    (ev : Fin d → ℝ) (δ : ℝ) : Submodule ℂ ((Fin n → Fin d) → ℂ) :=
  Submodule.span ℂ (Set.image (ketProd v) (typicalSeqs d n ev δ : Set (Fin n → Fin d)))

open Classical in
noncomputable def projMatrix (d n : ℕ) (v : Fin d → (Fin d → ℂ))
    (ev : Fin d → ℝ) (δ : ℝ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Finset.sum (typicalSeqs d n ev δ) fun α =>
    fun s t => ketProd v α s * star (ketProd v α t)

open Classical in
noncomputable def piMatrix (d n : ℕ) (v : Fin d → (Fin d → ℂ))
    (ev : Fin d → ℝ) (δ : ℝ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun s t =>
    ((1 : ℂ) / ((Module.finrank ℂ (typicalSubspace d n v ev δ) : ℂ))) *
      projMatrix d n v ev δ s t

def claim_1 : Prop :=
  ∀ (d d_out d_env : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d_out) (Fin d_out) ℂ)
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d_env) (Fin d_env) ℂ),
    IsDensityMat ρ →
    IsTracePreserving N →
    IsCompletelyPositive N →
    IsTracePreserving E →
    IsCompletelyPositive E →
    ∃ (v : Fin d → (Fin d → ℂ)) (ev : Fin d → ℝ) (δ : ℕ → ℝ),
      let T := fun n => typicalSubspace d n v ev (δ n)
      let piT := fun n => piMatrix d n v ev (δ n)
      IsEigenDecomp ρ v ev ∧
      (∀ n : ℕ, 1 ≤ n → 0 < δ n ∧ (typicalSeqs d n ev (δ n)).Nonempty) ∧
      Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * (Module.finrank ℂ (T n) : ℝ))
        Filter.atTop (nhds (vnEntropy ρ)) ∧
      Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * vnEntropy (tensorPowMap n N (piT n)))
        Filter.atTop (nhds (vnEntropy (N ρ))) ∧
      Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * vnEntropy (tensorPowMap n E (piT n)))
        Filter.atTop (nhds (vnEntropy (E ρ)))

end Audit.A3828s3
