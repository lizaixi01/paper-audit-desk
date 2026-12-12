import Mathlib

set_option autoImplicit false

namespace Audit.A2540s16

noncomputable def WprodNat (x : ℝ) : ℕ :=
  Finset.prod (Finset.filter Nat.Prime (Finset.Icc 2 ⌊x⌋₊)) (fun p => p)

noncomputable def muReal (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ)

noncomputable def LambdaRFn (R : ℝ) (n : ℤ) : ℝ :=
  Finset.sum (Finset.Icc 1 ⌊R⌋₊) (fun d => if (d : ℤ) ∣ n then muReal d * Real.log (R / (d : ℝ)) else 0)

noncomputable def boxPtsFn (t : ℕ) (a c : Fin t → ℝ) : Finset (Fin t → ℤ) :=
  Fintype.piFinset (fun j => Finset.Icc ⌈a j⌉ ⌊c j⌋)

noncomputable def avgFn (m t : ℕ) (R : ℝ) (Wn : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (a c : Fin t → ℝ) : ℝ :=
  ((boxPtsFn t a c).card : ℝ)⁻¹ * Finset.sum (boxPtsFn t a c) (fun x => Finset.prod Finset.univ (fun i => (LambdaRFn R ((Wn : ℤ) * (Finset.sum Finset.univ (fun j => L i j * x j) + b i) + 1)) ^ 2))

noncomputable def rhsFn (m : ℕ) (R : ℝ) (Wn : ℕ) : ℝ :=
  (((Wn : ℝ) * Real.log R / (Nat.totient Wn : ℝ)) ^ m)

def claim_1 : Prop :=
  ∀ (m t : ℕ), 0 < m → 0 < t →
  ∀ (wfun Rfun : ℕ → ℝ),
    Filter.Tendsto wfun Filter.atTop Filter.atTop →
    Filter.Tendsto Rfun Filter.atTop Filter.atTop →
    (∀ᶠ N in Filter.atTop, wfun N ≤ Real.log (Real.log (N : ℝ))) →
    (∀ᶠ N in Filter.atTop, wfun N ≤ Real.log (Real.log (Rfun N))) →
    (∀ᶠ N in Filter.atTop, 0 ≤ wfun N) →
    (∀ᶠ N in Filter.atTop, 1 < Rfun N) →
    (∀ᶠ N in Filter.atTop, Rfun N ≤ (N : ℝ)) →
    ∀ (Nseq : ℕ → ℕ),
      (∀ n, Nat.Prime (Nseq n)) →
      Filter.Tendsto Nseq Filter.atTop Filter.atTop →
      ∀ (Lseq : ℕ → Fin m → Fin t → ℤ) (bseq : ℕ → Fin m → ℤ) (aseq cseq : ℕ → Fin t → ℝ),
        (∀ n i j, |(Lseq n i j : ℝ)| ≤ Real.sqrt (wfun (Nseq n)) / 2) →
        (∀ n i, ∃ j, Lseq n i j ≠ 0) →
        (∀ n i i', i ≠ i' → ∀ q : ℚ, ∃ j, (Lseq n i' j : ℚ) ≠ q * (Lseq n i j : ℚ)) →
        (∀ n j, (Rfun (Nseq n)) ^ (10 * m) ≤ cseq n j - aseq n j) →
        Filter.Tendsto
          (fun n => avgFn m t (Rfun (Nseq n)) (WprodNat (wfun (Nseq n))) (Lseq n) (bseq n) (aseq n) (cseq n) / rhsFn m (Rfun (Nseq n)) (WprodNat (wfun (Nseq n))))
          Filter.atTop (nhds 1)

end Audit.A2540s16
