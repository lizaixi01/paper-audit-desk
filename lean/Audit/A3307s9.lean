import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s9

open Classical

def IsFolner (Φ : PNat → Finset PNat) : Prop :=
  (∀ N : PNat, (Φ N).Nonempty) ∧
    ∀ m : PNat,
      Filter.Tendsto
        (fun N : PNat =>
          let S := (Φ N).image (fun n => n + m)
          (((S \ Φ N) ∪ (Φ N \ S)).card : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds (0 : ℝ))

def IsSubseq (Ψ Φ : PNat → Finset PNat) : Prop :=
  ∃ σ : PNat → PNat, StrictMono σ ∧ ∀ N : PNat, Ψ N = Φ (σ N)

noncomputable def seqRatio (Φ : PNat → Finset PNat) (A : Set PNat) (N : PNat) : ℝ :=
  (((Φ N).filter (fun n => n ∈ A)).card : ℝ) / ((Φ N).card : ℝ)

def densExists (Φ : PNat → Finset PNat) (A : Set PNat) : Prop :=
  ∃ d : ℝ, Filter.Tendsto (seqRatio Φ A) Filter.atTop (nhds d)

noncomputable def dens (Φ : PNat → Finset PNat) (A : Set PNat) : ℝ :=
  if h : densExists Φ A then Classical.choose h else 0

def IsPrincipal (p : Ultrafilter PNat) : Prop :=
  ∃ n : PNat, ∀ A : Set PNat, A ∈ p ↔ n ∈ A

def shiftSet (A : Set PNat) (m : PNat) : Set PNat :=
  { n : PNat | n + m ∈ A }

def ultraShiftSet (A : Set PNat) (p : Ultrafilter PNat) : Set PNat :=
  { n : PNat | shiftSet A n ∈ p }

noncomputable def ultraLim {K : Type _} [TopologicalSpace K]
    (p : Ultrafilter PNat) (f : PNat → K) : K :=
  if h : ∃ x : K, Filter.Tendsto f p.toFilter (nhds x) then Classical.choose h else f 1

def claim_1 : Prop :=
  ∀ (A : Set PNat) (Φ : PNat → Finset PNat),
    IsFolner Φ →
    densExists Φ A →
    ∀ ε : ℝ, 0 < ε →
      ∃ (Ψ : PNat → Finset PNat) (p : Ultrafilter PNat),
        IsFolner Ψ ∧
        IsSubseq Ψ Φ ∧
        ¬ IsPrincipal p ∧
        (∀ m : PNat, densExists Ψ (shiftSet A m ∩ ultraShiftSet A p)) ∧
        ultraLim p (fun m : PNat => dens Ψ (shiftSet A m ∩ ultraShiftSet A p)) ≥
          (dens Ψ A) ^ 2 - ε

end Audit.A3307s9
