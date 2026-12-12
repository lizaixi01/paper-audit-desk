import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Finset.Density
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Computability.Ackermann
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SetFamily.LYM

set_option autoImplicit false

namespace Audit.A2540

open scoped BigOperators
open Filter

-- A progression is its set of terms, so different steps for a singleton
-- do not count as different progressions.
def gtProgressions (A : Set ℕ) (k : ℕ) : Set (Set ℕ) :=
  {S | ∃ a d : ℕ, 0 < d ∧ S = Set.range (fun i : Fin k => a + i.val * d) ∧ S ⊆ A}

noncomputable def gtRelativeDensity (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n ∈ A)).card / (N.primeCounting : ℝ)

def gtPositiveRelativeUpperDensity (A : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, 2 ≤ N ∧ δ ≤ gtRelativeDensity A N

def claim_1 : Prop :=
  ∀ k : ℕ, 0 < k → (gtProgressions {p | Nat.Prime p} k).Infinite

def claim_2 : Prop :=
  ∀ A : Set ℕ, (∀ p ∈ A, Nat.Prime p) → gtPositiveRelativeUpperDensity A →
    ∀ k : ℕ, 0 < k → (gtProgressions A k).Infinite

abbrev gtPrimeMod := {N : ℕ // Nat.Prime N}

instance gtNeZero (N : gtPrimeMod) : NeZero N.val := ⟨N.property.ne_zero⟩

instance gtPrimeFact (N : gtPrimeMod) : Fact (Nat.Prime N.val) := ⟨N.property⟩

abbrev gtMod (N : gtPrimeMod) := ZMod N.val

def gtPrimeLimit : Filter gtPrimeMod := Filter.comap Subtype.val atTop

def claim_3 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ k : ℕ, 3 ≤ k →
    ∃ N₀ : ℕ, ∀ N : gtPrimeMod, N₀ ≤ N.val → ∀ A : Finset (gtMod N),
      δ * (N.val : ℝ) ≤ A.card →
      ∃ a d : gtMod N, d ≠ 0 ∧ (Function.Injective fun i : Fin k => a + (i.val : gtMod N) * d) ∧
        ∀ i : Fin k, a + (i.val : gtMod N) * d ∈ A

noncomputable def gtAvg (α : Type) [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

noncomputable def gtAPAvg (N : gtPrimeMod) (k : ℕ)
    (f : Fin k → gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × gtMod N) fun xr => ∏ i, f i (xr.1 + (i.val : gtMod N) * xr.2)

def gtDenseBound (k : ℕ) (δ c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ f : gtMod N → ℝ,
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → δ ≤ gtAvg (gtMod N) f →
    c - ε ≤ gtAPAvg N k (fun _ => f)

def claim_4 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ gtDenseBound k δ c

abbrev gtWeights := (N : gtPrimeMod) → gtMod N → ℝ

def gtMeasure (ν : gtWeights) : Prop :=
  (∀ N x, 0 ≤ ν N x) ∧ Tendsto (fun N => gtAvg (gtMod N) (ν N)) gtPrimeLimit (nhds 1)

def gtLF (ν : gtWeights) (M T L : ℕ) : Prop :=
  ∀ m t : ℕ, m ≤ M → t ≤ T → ∀ a : Fin m → Fin t → ℚ,
    (∀ i j, (a i j).num.natAbs ≤ L ∧ (a i j).den ≤ L) →
    (∀ i, ∃ j, a i j ≠ 0) →
    (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, a i j ≠ q * a i' j) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, N.val > L ∧
      ∀ b : Fin m → gtMod N,
        |(gtAvg (Fin t → gtMod N) fun x => ∏ i,
          ν N ((∑ j, (((a i j).num : gtMod N) / ((a i j).den : gtMod N)) * x j) + b i)) - 1| < ε

def gtCorr (ν : gtWeights) (M : ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ M → ∃ τ : gtWeights,
    (∀ N x, 0 ≤ τ N x) ∧
    (∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N in gtPrimeLimit, (gtAvg (gtMod N) fun x => (τ N x) ^ q) ≤ C) ∧
    (∀ᶠ N in gtPrimeLimit, ∀ h : Fin m → gtMod N,
      (gtAvg (gtMod N) fun x => ∏ i, ν N (x + h i)) ≤
        ∑ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 < ij.2),
          τ N (h ij.1 - h ij.2))

def gtPseudorandom (ν : gtWeights) (k : ℕ) : Prop :=
  gtMeasure ν ∧ gtLF ν (k * 2 ^ (k - 1)) (3 * k - 4) k ∧ gtCorr ν (2 ^ (k - 1))

def claim_5 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k →
    gtPseudorandom (fun N x => (ν N x + 1) / 2) k

def claim_6 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ gtDenseBound k δ c ∧
      ∀ ν : gtWeights, gtPseudorandom ν k → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N in gtPrimeLimit, ∀ f : gtMod N → ℝ,
          (∀ x, 0 ≤ f x ∧ f x ≤ ν N x) → δ ≤ gtAvg (gtMod N) f →
          c - ε ≤ gtAPAvg N k (fun _ => f)

noncomputable def gtCubePoint (N : gtPrimeMod) {d : ℕ} (x : gtMod N)
    (h : Fin d → gtMod N) (ω : Fin d → Bool) : gtMod N :=
  x + ∑ j, if ω j then h j else 0

noncomputable def gtGowers (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) : ℝ :=
  (gtAvg (gtMod N × (Fin d → gtMod N)) fun xh =>
    ∏ ω : Fin d → Bool, f (gtCubePoint N xh.1 xh.2 ω)) ^ (1 / (2 : ℝ) ^ d)

def claim_7 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k →
    ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      Tendsto (fun N => gtGowers N d (fun x => ν N x - 1)) gtPrimeLimit (nhds 0)

def gtCoefficients (k : ℕ) (c : Fin k → ℤ) : Prop :=
  ∃ a : ℤ, -(k : ℤ) + 1 ≤ a ∧ a + k - 1 ≤ (k : ℤ) - 1 ∧
    ∃ σ : Equiv.Perm (Fin k), ∀ i, c i = a + (σ i).val

def claim_8 : Prop :=
  ∀ (k : ℕ) (_hk : 3 ≤ k) (ν : gtWeights), gtPseudorandom ν k →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit,
      ∀ c : Fin k → ℤ, gtCoefficients k c → ∀ f : Fin k → gtMod N → ℝ,
        (∀ i x, |f i x| ≤ ν N x + 1) →
          |(gtAvg (gtMod N × gtMod N) fun xr => ∏ i, f i (xr.1 + (c i : gtMod N) * xr.2))| ≤
            C * (Finset.univ : Finset (Fin k)).inf' (by
              classical
              exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun i => gtGowers N (k - 1) (f i)) + ε

noncomputable def gtDual (N : gtPrimeMod) (d : ℕ) (F : gtMod N → ℝ) (x : gtMod N) : ℝ := by
  classical
  exact gtAvg (Fin d → gtMod N) fun h =>
    ∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).erase (fun _ => false), F (gtCubePoint N x h ω)

noncomputable def gtInner (N : gtPrimeMod) (F G : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N) fun x => F x * G x

noncomputable def gtDualNorm (N : gtPrimeMod) (d : ℕ) (G : gtMod N → ℝ) : ℝ :=
  sSup {r | ∃ f : gtMod N → ℝ, gtGowers N d f ≤ 1 ∧ r = |gtInner N f G|}

def claim_9 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k →
    (∀ N F, gtInner N F (gtDual N (k - 1) F) = gtGowers N (k - 1) F ^ (2 ^ (k - 1) : ℕ) ∧
      gtDualNorm N (k - 1) (gtDual N (k - 1) F) = gtGowers N (k - 1) F ^ (2 ^ (k - 1) - 1 : ℕ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ (F : gtMod N → ℝ),
      (∀ x, |F x| ≤ ν N x + 1) → ∀ x, |gtDual N (k - 1) F x| ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ) + ε)

noncomputable def gtW (w : ℕ) : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p

noncomputable def gtEpsilon (k : ℕ) : ℝ := 1 / ((2 : ℝ) ^ k * ((k + 4).factorial : ℝ))

def gtInBox (k N : ℕ) (n : ℤ) : Prop :=
  gtEpsilon k * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * gtEpsilon k * N

noncomputable def gtPrimeWeight (w n : ℕ) : ℝ :=
  if (gtW w * n + 1).Prime then (gtW w).totient / (gtW w : ℝ) * Real.log (gtW w * n + 1 : ℕ) else 0

noncomputable def gtScale (k : ℕ) : ℝ := 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 5))

def claim_10 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∃ w₀ : gtPrimeMod → ℕ, Tendsto w₀ gtPrimeLimit atTop ∧
    ∀ w : gtPrimeMod → ℕ, Tendsto w gtPrimeLimit atTop → (∀ᶠ N in gtPrimeLimit, w N ≤ w₀ N) →
      ∃ ν : gtWeights, gtPseudorandom ν k ∧ ∀ᶠ N in gtPrimeLimit, ∀ n : gtMod N,
        gtInBox k N.val n.val → gtScale k * gtPrimeWeight (w N) n.val ≤ ν N n

def gtPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def gtDelta {m : ℕ} (h : Fin m → ℤ) : ℕ :=
  ∏ ij ∈ gtPairs m, (h ij.1 - h ij.2).natAbs

noncomputable def gtIntegerAvg (N : ℕ) (F : ℤ → ℝ) : ℝ :=
  ((∑ n ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, F n) : ℝ) / (2 * N)

-- The factor 1 + O_m(p^(-1/2)) uses a prime-indexed bounded error.
-- The displayed h-list ends in j; its length is m in the definition of Δ
-- and in the upper limit of the sum, so h is indexed by Fin m.
def claim_11 : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → 1 ≤ m → ∀ e : ℕ → ℝ,
    (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, p.Prime → |e p| ≤ B * (p : ℝ) ^ (-(1 / 2 : ℝ))) →
    ∃ τ : ℤ → ℝ, (∀ n, 0 ≤ τ n) ∧ (∀ n, n ≠ 0 → 1 ≤ τ n) ∧
      (∀ᶠ N in gtPrimeLimit, ∀ h : Fin m → ℤ, Function.Injective h → (∀ i, gtInBox k N.val (h i)) →
        (∏ p ∈ (gtDelta h).primeFactors, (1 + e p)) ≤ ∑ ij ∈ gtPairs m, τ (h ij.1 - h ij.2)) ∧
      (∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        gtIntegerAvg N (fun n => (τ n) ^ q) ≤ C)

theorem gtPairs_one : gtPairs 1 = ∅ := by
  ext ij
  have h : ij.1 = ij.2 := Subsingleton.elim _ _
  simp [gtPairs, h]

theorem gtDelta_one (h : Fin 1 → ℤ) : gtDelta h = 1 := by
  simp [gtDelta, gtPairs_one]

theorem gtEventuallyPrime (P : gtPrimeMod → Prop) :
    (∀ᶠ N in gtPrimeLimit, P N) ↔ ∃ B : ℕ, ∀ N : gtPrimeMod, B ≤ N.val → P N := by
  constructor
  · intro h
    change {N | P N} ∈ Filter.comap Subtype.val atTop at h
    rcases Filter.mem_comap.mp h with ⟨s, hs, hp⟩
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 hs
    exact ⟨B, fun N hN => hp (hB N.val hN)⟩
  · rintro ⟨B, hB⟩
    exact Filter.mem_comap.mpr ⟨Set.Ici B, Filter.Ici_mem_atTop _, fun _ hN => hB _ hN⟩

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have he : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, p.Prime →
      |(0 : ℝ)| ≤ B * (p : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨0, le_rfl, by simp⟩
  obtain ⟨τ, _, _, hbound, _⟩ := h 3 1 (by decide) (by decide) (fun _ => 0) he
  obtain ⟨M, hM⟩ := (gtEventuallyPrime _).mp hbound
  obtain ⟨N, hN, hprime⟩ := Nat.exists_infinite_primes (max M 40320)
  let P : gtPrimeMod := ⟨N, hprime⟩
  have hM' : M ≤ P.val := (le_max_left M 40320).trans hN
  have hN' : 40320 ≤ (P.val : ℝ) := by
    exact_mod_cast (le_max_right M 40320).trans hN
  let s : ℝ := gtEpsilon 3 * (P.val : ℝ)
  have hs : 1 ≤ s := by
    have hE : gtEpsilon 3 = 1 / 40320 := by norm_num [gtEpsilon, Nat.factorial]
    dsimp [s]
    rw [hE]
    linarith
  let a : Fin 1 → ℤ := fun _ => ⌈s⌉
  have hBox (i : Fin 1) : gtInBox 3 P.val (a i) := by
    have h1 := Int.le_ceil s
    have h2 := Int.ceil_lt_add_one s
    refine ⟨h1, ?_⟩
    have H : ((⌈s⌉ : ℤ) : ℝ) ≤ 2 * s := by linarith
    convert H using 1
    dsimp [s, a]
    ring
  have hne := hM P hM' a (fun _ _ _ => Subsingleton.elim _ _) hBox
  norm_num [gtPairs_one, gtDelta_one, Nat.primeFactors_one] at hne

def gtSlow (P : (gtPrimeMod → ℕ) → Prop) : Prop :=
  ∃ w₀ : gtPrimeMod → ℕ, Tendsto w₀ gtPrimeLimit atTop ∧
    ∀ w : gtPrimeMod → ℕ, Tendsto w gtPrimeLimit atTop →
      (∀ᶠ N in gtPrimeLimit, w N ≤ w₀ N) → P w

noncomputable def gtRExponent (k : ℕ) : ℝ := 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 4))

noncomputable def gtR (k N : ℕ) : ℝ := (N : ℝ) ^ gtRExponent k

noncomputable def gtTruncated (R : ℝ) (n : ℤ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ n),
    (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ))

noncomputable def gtMajorant (k : ℕ) (w : gtPrimeMod → ℕ) : gtWeights := by
  classical
  exact fun N x => if gtInBox k N.val x.val then
    ((gtW (w N)).totient : ℝ) / gtW (w N) *
      gtTruncated (gtR k N.val) ((gtW (w N) * x.val + 1 : ℕ) : ℤ) ^ 2 / Real.log (gtR k N.val)
    else 1

def claim_12 : Prop :=
  ∀ k : ℕ, 3 ≤ k → gtSlow fun w => ∀ᶠ N in gtPrimeLimit, ∀ n : gtMod N,
    0 ≤ gtMajorant k w N n ∧
      (gtInBox k N.val n.val → gtScale k * gtPrimeWeight (w N) n.val ≤ gtMajorant k w N n)

def claim_13 : Prop :=
  ∀ k : ℕ, 3 ≤ k → gtSlow fun w =>
    Tendsto (fun N => gtAvg (gtMod N) (gtMajorant k w N)) gtPrimeLimit (nhds 1)

def claim_14 : Prop :=
  ∀ k : ℕ, 3 ≤ k → gtSlow fun w =>
    gtLF (gtMajorant k w) (k * 2 ^ (k - 1)) (3 * k - 4) k

def claim_15 : Prop :=
  ∀ k : ℕ, 3 ≤ k → gtSlow fun w => gtCorr (gtMajorant k w) (2 ^ (k - 1))

noncomputable def gtIntegerPoints (I : Set ℝ) : Finset ℤ := by
  classical
  exact (Finset.Icc ⌊sInf I⌋ ⌈sSup I⌉).filter fun x => (x : ℝ) ∈ I

noncomputable def gtAvgFinset {α : Type} (S : Finset α) (F : α → ℝ) : ℝ :=
  (∑ x ∈ S, F x) / (S.card : ℝ)

def gtInterval (I : Set ℝ) (minLength : ℝ) : Prop :=
  Set.OrdConnected I ∧ I.Nonempty ∧ BddAbove I ∧ BddBelow I ∧ minLength ≤ sSup I - sInf I

noncomputable def gtMainTerm (k N w : ℕ) : ℝ :=
  (gtW w : ℝ) * Real.log (gtR k N) / ((gtW w).totient : ℝ)

def claim_16 : Prop :=
  ∀ (k m t : ℕ), 3 ≤ k → 0 < m → 0 < t → gtSlow fun w =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit,
      ∀ (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (B : Fin t → Set ℝ),
        (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt (w N) / 2) →
        (∀ i, ∃ j, L i j ≠ 0) →
        (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ)) →
        (∀ j, gtInterval (B j) (gtR k N.val ^ (10 * m))) →
        |gtAvgFinset (Fintype.piFinset fun j => gtIntegerPoints (B j)) (fun x =>
          ∏ i, gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * ((∑ j, L i j * x j) + b i) + 1) ^ 2) /
          gtMainTerm k N.val (w N) ^ m - 1| < ε

def claim_17 : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ gtSlow fun w =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ (I : Set ℝ) (h : Fin m → ℤ),
      gtInterval I (gtR k N.val ^ (10 * m)) → Function.Injective h →
        (∀ i, (h i).natAbs ≤ N.val ^ 2) →
        gtAvgFinset (gtIntegerPoints I) (fun x => ∏ i,
          gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * (x + h i) + 1) ^ 2) ≤
          (1 + ε) * gtMainTerm k N.val (w N) ^ m *
            ∏ p ∈ (gtDelta h).primeFactors, (1 + C * (p : ℝ) ^ (-(1 / 2 : ℝ)))

theorem gtW_pos (w : ℕ) : 0 < gtW w := by
  unfold gtW
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

theorem gtW_mono : Monotone gtW := by
  intro a b hab
  unfold gtW
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
  intro p hp _
  exact (Finset.mem_filter.mp hp).2.pos

noncomputable def gtWCap (N : gtPrimeMod) : ℕ :=
  ((Finset.range (N.val + 1)).filter (fun j => gtW j ≤ N.val)).max' (by
    have hN : 0 < N.val := N.property.pos
    have h0 : gtW 0 = 1 := by simp [gtW, Finset.range_one, Nat.not_prime_zero]
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by rw [h0]; omega⟩⟩)

theorem gtWCap_tendsto : Tendsto gtWCap gtPrimeLimit atTop := by
  refine tendsto_atTop.2 fun B => (gtEventuallyPrime _).2 ⟨max B (gtW B), ?_⟩
  intro N h
  have h1 : B ≤ N.val := (le_max_left _ _).trans h
  have h2 : gtW B ≤ N.val := (le_max_right _ _).trans h
  have hB : B ∈ (Finset.range (N.val + 1)).filter (fun j => gtW j ≤ N.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), h2⟩
  unfold gtWCap
  exact Finset.le_max' _ _ hB

theorem gtW_le_of_le_cap (N : gtPrimeMod) (w : ℕ) (h : w ≤ gtWCap N) : gtW w ≤ N.val := by
  apply (gtW_mono h).trans
  have hM : gtWCap N ∈ (Finset.range (N.val + 1)).filter (fun j => gtW j ≤ N.val) := by
    unfold gtWCap
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hM).2

theorem gtTruncated_prime (R : ℝ) (p : ℕ) (hprime : p.Prime)
    (hR : 1 ≤ R) (hp : R < p) : gtTruncated R p = Real.log R := by
  unfold gtTruncated
  have hset : ((Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ (p : ℤ))) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨⟨_, hd⟩, hp'⟩
      rcases (Nat.dvd_prime hprime).mp hp' with rfl | rfl
      · rfl
      · have H := (Nat.le_floor_iff (by linarith : 0 ≤ R)).mp hd
        linarith
    · rintro rfl
      exact ⟨⟨le_rfl, (Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr hR⟩, one_dvd _⟩
  rw [hset]
  simp

theorem prove_claim_12 : claim_12 := by
  intro k hk
  refine ⟨gtWCap, gtWCap_tendsto, ?_⟩
  intro w _ hw
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hKpow : (1 : ℝ) ≤ 2 ^ (k + 4) := one_le_pow₀ (by norm_num)
  have ha : 0 < gtRExponent k := by unfold gtRExponent; positivity
  have ha' : gtRExponent k < 1 := by
    unfold gtRExponent
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hh : (k : ℝ) * 1 ≤ (k : ℝ) * 2 ^ (k + 4) := mul_le_mul_of_nonneg_left hKpow hk'.le
    apply (div_lt_iff₀ (mul_pos hk' (by positivity))).2
    linarith
  have hε : 0 < gtEpsilon k := by unfold gtEpsilon; positivity
  have hNcast : Tendsto (fun N : gtPrimeMod => (N.val : ℝ)) gtPrimeLimit atTop :=
    tendsto_natCast_atTop_atTop.comp Filter.tendsto_comap
  have hgrow : ∀ᶠ N in gtPrimeLimit,
      1 / gtEpsilon k + 1 ≤ (N.val : ℝ) ^ (1 - gtRExponent k) :=
    (tendsto_atTop.1 ((tendsto_rpow_atTop (sub_pos.mpr ha')).comp hNcast)) _
  filter_upwards [hw, hgrow] with N hwN hgrowN
  intro n
  have hWpos := gtW_pos (w N)
  have hWle := gtW_le_of_le_cap N (w N) hwN
  have hNpos : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  have hNgt : (1 : ℝ) < (N.val : ℝ) := by exact_mod_cast N.property.one_lt
  have hRgt : 1 < gtR k N.val := by
    unfold gtR
    simpa using Real.rpow_lt_rpow_of_exponent_lt hNgt ha
  have hLogR : 0 < Real.log (gtR k N.val) := Real.log_pos hRgt
  let F : ℝ := ((gtW (w N)).totient : ℝ) / gtW (w N)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  constructor
  · unfold gtMajorant
    split
    · exact div_nonneg (mul_nonneg hF (sq_nonneg _)) hLogR.le
    · norm_num
  · intro hn
    have hVal := n.val_lt
    let p := gtW (w N) * n.val + 1
    by_cases hpprime : p.Prime
    · have hlower : gtR k N.val < (p : ℝ) := by
        have hRatio : 1 / gtEpsilon k < (N.val : ℝ) / gtR k N.val := by
          have H : (N.val : ℝ) ^ (1 - gtRExponent k) = (N.val : ℝ) / gtR k N.val := by
            rw [Real.rpow_sub hNpos, Real.rpow_one, gtR]
          rw [← H]
          linarith
        have hRlt : gtR k N.val < gtEpsilon k * N.val := by
          have a := (lt_div_iff₀ (zero_lt_one.trans hRgt)).mp hRatio
          have b := (div_lt_iff₀ hε).mp (show gtR k N.val / gtEpsilon k < (N.val : ℝ) by
            simpa [div_eq_mul_inv, mul_comm] using a)
          linarith
        have hnp : (n.val : ℝ) ≤ p := by
          have H : n.val ≤ p := by
            have hh := Nat.mul_le_mul_right n.val hWpos
            dsimp [p]
            omega
          exact_mod_cast H
        exact hRlt.trans_le (hn.1.trans hnp)
      have hupper : (p : ℝ) ≤ (N.val : ℝ) ^ 2 := by
        have hnp : p ≤ N.val ^ 2 := by
          have hm : gtW (w N) * n.val ≤ N.val * n.val := Nat.mul_le_mul_right _ hWle
          have hlt : N.val * n.val < N.val * N.val := Nat.mul_lt_mul_of_pos_left hVal N.property.pos
          dsimp [p]
          rw [pow_two]
          omega
        exact_mod_cast hnp
      have hlogp : Real.log (p : ℝ) ≤ 2 * Real.log (N.val : ℝ) := by
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
        simpa [Real.log_pow] using Real.log_le_log hp0 hupper
      have hRel : gtRExponent k = 2 * gtScale k := by
        unfold gtRExponent gtScale
        rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]
        field_simp
        ring
      have hcomparison : gtScale k * Real.log (p : ℝ) ≤ Real.log (gtR k N.val) := by
        have hsc : 0 ≤ gtScale k := by unfold gtScale; positivity
        rw [gtR, Real.log_rpow hNpos, hRel]
        nlinarith [mul_le_mul_of_nonneg_left hlogp hsc]
      have htr := gtTruncated_prime (gtR k N.val) p hpprime hRgt.le hlower
      unfold gtMajorant gtPrimeWeight
      rw [ite_eq_left hn, ite_eq_left hpprime, htr]
      change gtScale k * (F * Real.log (p : ℝ)) ≤ F * Real.log (gtR k N.val) ^ 2 / Real.log (gtR k N.val)
      rw [pow_two, ← mul_assoc F, mul_div_cancel_right₀ _ hLogR.ne']
      calc
        gtScale k * (F * Real.log (p : ℝ)) = F * (gtScale k * Real.log (p : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcomparison hF
    · unfold gtPrimeWeight
      rw [ite_eq_right hpprime, mul_zero]
      unfold gtMajorant
      rw [ite_eq_left hn]
      exact div_nonneg (mul_nonneg hF (sq_nonneg _)) hLogR.le

def gtCorner (N : gtPrimeMod) {q d : ℕ} (ω : Fin d → Bool)
    (v : (Fin q → gtMod N) × (Fin d → gtMod N)) : Fin q → gtMod N :=
  fun j => if h : j.val - (q - d) < d ∧ q - d ≤ j.val then
    if ω ⟨j.val - (q - d), h.1⟩ then v.2 ⟨j.val - (q - d), h.1⟩ else v.1 j
    else v.1 j

noncomputable def gtJ (N : gtPrimeMod) (k d : ℕ) (ν : gtMod N → ℝ)
    (φ : Fin k → (Fin (k - 1) → gtMod N) → gtMod N) (f : Fin k → gtMod N → ℝ) : ℝ :=
  gtAvg ((Fin (k - 1) → gtMod N) × (Fin d → gtMod N)) fun v =>
    ∏ ω : Fin d → Bool, ∏ i : Fin k,
      let x := φ i (gtCorner N ω v)
      if i.val < k - d then f i x else Real.sqrt (ν x)

noncomputable def gtP (N : gtPrimeMod) (k d : ℕ) (ν : gtMod N → ℝ)
    (φ : (Fin (k - 1) → gtMod N) → gtMod N) : ℝ :=
  gtAvg ((Fin (k - 1) → gtMod N) × (Fin d → gtMod N)) fun v =>
    ∏ ω : Fin d → Bool, ν (φ (gtCorner N ω v))

def claim_18 : Prop :=
  ∀ (k : ℕ) (_hk : 3 ≤ k) (ν : gtWeights), gtMeasure ν →
    ∀ (N : gtPrimeMod) (φ : Fin k → (Fin (k - 1) → gtMod N) → gtMod N),
      (∀ i : Fin k, i.val ≠ 0 → ∀ y z,
        (∀ j : Fin (k - 1), j.val + 1 ≠ i.val → y j = z j) → φ i y = φ i z) →
      ∀ f : Fin k → gtMod N → ℝ, (∀ i x, |f i x| ≤ ν N x) →
      ∀ (d : ℕ) (_hd : d ≤ k - 2),
        |gtJ N k d (ν N) φ f| ^ 2 ≤
          gtP N k d (ν N) (φ ⟨k - d - 1, by omega⟩) * gtJ N k (d + 1) (ν N) φ f

noncomputable def gtDualRange (k : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ (k - 1) : ℕ)

noncomputable def gtDualInterval (k : ℕ) : Set ℝ := Set.Icc (-gtDualRange k) (gtDualRange k)

noncomputable def gtClip (k : ℕ) (t : ℝ) : gtDualInterval k := by
  have h0 : 0 ≤ gtDualRange k := by unfold gtDualRange; positivity
  have h : -gtDualRange k ≤ gtDualRange k := by linarith
  exact ⟨max (-gtDualRange k) (min t (gtDualRange k)), le_max_left _ _, max_le h (min_le_right _ _)⟩

def gtUniformDualTests (k K : ℕ) (ν : gtWeights)
    (E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ F : Fin K → gtMod N → ℝ,
    (∀ j x, |F j x| ≤ ν N x + 1) →
    (∀ j x, gtDual N (k - 1) (F j) x ∈ gtDualInterval k) ∧
    ∀ Φ ∈ E, |gtInner N (fun x => ν N x - 1) (fun x =>
      Φ (fun j => gtClip k (gtDual N (k - 1) (F j) x)))| < ε

def claim_19 : Prop :=
  ∀ (k K : ℕ), 3 ≤ k → 1 ≤ K → ∀ ν : gtWeights, gtPseudorandom ν k →
    (∀ Φ : ContinuousMap (Fin K → gtDualInterval k) ℝ, gtUniformDualTests k K ν {Φ}) ∧
    ∀ E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ), IsCompact E → gtUniformDualTests k K ν E

def claim_20 : Prop :=
  ∀ (k K d : ℕ), 3 ≤ k → 1 ≤ K → 1 ≤ d → ∀ (P : MvPolynomial (Fin K) ℝ), P.totalDegree = d →
    ∀ ν : gtWeights, gtPseudorandom ν k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x) →
        gtDualNorm N (k - 1) (fun x => MvPolynomial.eval (fun j => gtDual N (k - 1) (F j) x) P) ≤ C

noncomputable def gtCondAvg (N : gtPrimeMod) (B : Setoid (gtMod N))
    (F : gtMod N → ℝ) (x : gtMod N) : ℝ := by
  classical
  exact gtAvgFinset (Finset.univ.filter fun y => B.r x y) F

def gtMeasurable (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) : Prop :=
  ∀ x y, B.r x y → (x ∈ S ↔ y ∈ S)

noncomputable def gtIndic (N : gtPrimeMod) (S : Set (gtMod N)) (x : gtMod N) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

def claim_21 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ η : ℝ, 0 < η → ∀ᶠ N in gtPrimeLimit,
      ∀ f : gtMod N → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν N x) →
        ∃ (B : Setoid (gtMod N)) (Ω : Set (gtMod N)), gtMeasurable N B Ω ∧
          (gtAvg (gtMod N) fun x => ν N x * gtIndic N Ω x) < η ∧
          (∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N B (fun y => ν N y - 1) x| < η) ∧
          gtGowers N (k - 1) (fun x => (1 - gtIndic N Ω x) * (f x - gtCondAvg N B f x)) ≤
            ε ^ (1 / (2 : ℝ) ^ k)

noncomputable def gtCommonZeros (p : gtPrimeMod) {m : ℕ} {α : Type} [Fintype α]
    (θ : Fin m → α → gtMod p) (X : Finset (Fin m)) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => ∀ i ∈ X, θ i x = 0)

noncomputable def gtOmega (p : gtPrimeMod) {m : ℕ} {α : Type} [Fintype α]
    (θ : Fin m → α → gtMod p) (X : Finset (Fin m)) : ℝ :=
  (gtCommonZeros p θ X).card / (Fintype.card α : ℝ)

noncomputable def gtEulerFactor (p : gtPrimeMod) {m : ℕ}
    (ω : Finset (Fin m) → ℝ) (z z' : Fin m → ℂ) : ℂ :=
  ∑ X ∈ (Finset.univ : Finset (Fin m)).powerset, ∑ Y ∈ (Finset.univ : Finset (Fin m)).powerset,
    (-1 : ℂ) ^ (X.card + Y.card) * (ω (X ∪ Y) : ℂ) /
      (p.val : ℂ) ^ ((∑ j ∈ X, z j) + ∑ j ∈ Y, z' j)

noncomputable def gtLocalForms (p : gtPrimeMod) {m t : ℕ} (w : ℕ)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (i : Fin m) (x : Fin t → gtMod p) : gtMod p :=
  (gtW w : gtMod p) * ((∑ j, (L i j : gtMod p) * x j) + (b i : gtMod p)) + 1

def claim_22 : Prop :=
  ∀ (m t w : ℕ), 0 < m → 0 < t → ∀ (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ),
    (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt w / 2) →
    (∀ i, ∃ j, L i j ≠ 0) →
    (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ)) →
    ∀ p : gtPrimeMod, let ω := gtOmega p (gtLocalForms p w L b)
      (p.val ≤ w → (∀ X : Finset (Fin m), X.Nonempty → ω X = 0) ∧
        ∀ z z', gtEulerFactor p ω z z' = 1) ∧
      (w < p.val → ∀ X : Finset (Fin m),
        (X.card = 1 → ω X = (p.val : ℝ)⁻¹) ∧ (2 ≤ X.card → ω X ≤ (p.val : ℝ)⁻¹ ^ 2))

noncomputable def gtLocalShifts (p : gtPrimeMod) {m : ℕ} (w : ℕ)
    (h : Fin m → ℤ) (i : Fin m) (x : gtMod p) : gtMod p :=
  (gtW w : gtMod p) * (x + (h i : gtMod p)) + 1

def claim_23 : Prop :=
  ∀ (m w : ℕ) (N : gtPrimeMod), 1 ≤ m → ∀ h : Fin m → ℤ, Function.Injective h →
    (∀ i, (h i).natAbs ≤ N.val ^ 2) →
    ∀ p : gtPrimeMod, let ω := gtOmega p (gtLocalShifts p w h)
      (p.val ≤ w → (∀ X : Finset (Fin m), X.Nonempty → ω X = 0) ∧
        ∀ z z', gtEulerFactor p ω z z' = 1) ∧
      (w < p.val → ∀ X : Finset (Fin m),
        (X.card = 1 → ω X = (p.val : ℝ)⁻¹) ∧
        (2 ≤ X.card → ω X ≤ (p.val : ℝ)⁻¹ ∧ (¬ p.val ∣ gtDelta h → ω X = 0)))

theorem gtW_cast_large (p : gtPrimeMod) (w : ℕ) (hp : w < p.val) :
    (gtW w : gtMod p) ≠ 0 := by
  have h : ∀ (S : Finset ℕ), (∀ t ∈ S, t.Prime ∧ t ≤ w) →
      ¬p.val ∣ ∏ t ∈ S, t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [p.property.not_dvd_one]
    | insert a S ha ih =>
      intro hsa hdiv
      rw [Finset.prod_insert ha] at hdiv
      rcases p.property.dvd_mul.mp hdiv with hA | hS
      · have hAp := hsa a (Finset.mem_insert_self _ _)
        have hEq := (Nat.prime_dvd_prime_iff_eq p.property hAp.1).mp hA
        omega
      · exact ih (fun t ht => hsa t (Finset.mem_insert_of_mem ht)) hS
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff (gtW w) p.val).mp hz
  apply h _ _ hd
  intro t ht
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  exact ⟨h2, Nat.le_of_lt_succ (Finset.mem_range.mp h1)⟩

theorem gtW_cast_small (p : gtPrimeMod) (w : ℕ) (hp : p.val ≤ w) : (gtW w : gtMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  apply Finset.dvd_prod_of_mem (fun t : ℕ => t)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p.property⟩

theorem gtEuler_of_zero (p : gtPrimeMod) {m : ℕ} (ω : Finset (Fin m) → ℝ)
    (h0 : ω ∅ = 1) (hX : ∀ X : Finset (Fin m), X.Nonempty → ω X = 0)
    (z z' : Fin m → ℂ) : gtEulerFactor p ω z z' = 1 := by
  classical
  unfold gtEulerFactor
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
    · simp [h0]
    · intro Y _ hY
      simp [hX Y (Finset.nonempty_iff_ne_empty.mpr hY)]
    · simp
  · intro X _ hne
    apply Finset.sum_eq_zero
    intro Y _
    have h : (X ∪ Y).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hne).mono Finset.subset_union_left
    simp [hX _ h]
  · simp

theorem prove_claim_23 : claim_23 := by
  classical
  intro m w N _ h _ _ p
  dsimp only
  constructor
  · intro hp
    have hW := gtW_cast_small p w hp
    have hX (X : Finset (Fin m)) (hX : X.Nonempty) : gtOmega p (gtLocalShifts p w h) X = 0 := by
      obtain ⟨i, hi⟩ := hX
      have hn : gtCommonZeros p (gtLocalShifts p w h) X = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have H := (Finset.mem_filter.mp hx).2 i hi
        simp [gtLocalShifts, hW] at H
      simp [gtOmega, hn]
    refine ⟨hX, fun z z' => gtEuler_of_zero p _ ?_ hX z z'⟩
    have hn : gtCommonZeros p (gtLocalShifts p w h) ∅ = Finset.univ := by
      simp [gtCommonZeros]
    have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    simp [gtOmega, hn, gtMod, ZMod.card, hp0]
  · intro hp X
    have hW := gtW_cast_large p w hp
    let s := gtCommonZeros p (gtLocalShifts p w h) X
    let a : Fin m → gtMod p := fun i => -(gtW w : gtMod p)⁻¹ - (h i : gtMod p)
    have hroot (i : Fin m) (x : gtMod p) : gtLocalShifts p w h i x = 0 ↔ x = a i := by
      unfold gtLocalShifts
      have h1 : (gtW w : gtMod p) * (gtW w : gtMod p)⁻¹ = 1 := mul_inv_cancel₀ hW
      constructor
      · intro hz
        have he : (gtW w : gtMod p) * (x + (h i : gtMod p)) = -1 := by linear_combination hz
        apply (mul_left_cancel₀ hW)
        dsimp [a]
        calc
          (gtW w : gtMod p) * x = -1 - (gtW w : gtMod p) * (h i : gtMod p) := by linear_combination he
          _ = (gtW w : gtMod p) * (-(gtW w : gtMod p)⁻¹ - (h i : gtMod p)) := by linear_combination h1
      · intro hz
        rw [hz]
        dsimp [a]
        linear_combination -h1
    have hsub (i : Fin m) (hi : i ∈ X) : s ⊆ {a i} := by
      intro x hx
      exact Finset.mem_singleton.mpr ((hroot i x).1 ((Finset.mem_filter.mp hx).2 i hi))
    have hVal : gtOmega p (gtLocalShifts p w h) X = (s.card : ℝ) / (p.val : ℝ) := by
      simp [gtOmega, s, gtMod, ZMod.card]
    rw [hVal]
    constructor
    · intro hCard
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hCard
      have hS : s = {a i} := by
        ext x
        simp [s, gtCommonZeros, hroot i x]
      simp [hS, one_div]
    · intro hCard
      have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
      have hcard : s.card ≤ 1 := by simpa using Finset.card_le_card (hsub i hi)
      refine ⟨?_, ?_⟩
      · rw [← one_div]
        apply div_le_div_of_nonneg_right _ hpos.le
        exact_mod_cast hcard
      · intro hpΔ
        have hS : s = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hi' := Finset.mem_singleton.mp (hsub i hi hx)
          have hj' := Finset.mem_singleton.mp (hsub j hj hx)
          have he : (h i : gtMod p) = (h j : gtMod p) := by
            have H : a i = a j := hi'.symm.trans hj'
            dsimp [a] at H
            linear_combination -H
          apply hpΔ
          have hfactor (i j : Fin m) (hij : i < j) (he : (h i : gtMod p) = (h j : gtMod p)) :
              p.val ∣ gtDelta h := by
            have H : ((h i - h j : ℤ) : gtMod p) = 0 := by push_cast; simp [he]
            have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
            have hnat : p.val ∣ (h i - h j).natAbs := by
              simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
            exact hnat.trans (Finset.dvd_prod_of_mem (fun z : Fin m × Fin m => (h z.1 - h z.2).natAbs)
              (show (i, j) ∈ gtPairs m by simp [gtPairs, hij]))
          rcases lt_or_gt_of_ne hne with hij | hji
          · exact hfactor i j hij he
          · exact hfactor j i hji he.symm
        simp [hS]

noncomputable def gtCubeFibre (N : gtPrimeMod) {d : ℕ} (x : gtMod N)
    (y : Fin (d - 1) → gtMod N) (j : Fin d) : gtMod N :=
  if h : j.val < d - 1 then y ⟨j.val, h⟩ else x - ∑ i, y i

noncomputable def gtCubeWeight (N : gtPrimeMod) {d : ℕ} (c : Fin d → ℤ) (ν : gtMod N → ℝ)
    (x : gtMod N) (h : Fin d → gtMod N) : ℝ :=
  gtAvg (Fin (d - 1) → gtMod N) fun y =>
    ∏ i : Fin d, ∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).filter (fun ω => ω i = false),
      ν (∑ j, (1 - (c i : gtMod N) / (c j : gtMod N)) *
        (gtCubeFibre N x y j + if ω j then h j else 0))

def claim_24 : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights), gtPseudorandom ν k →
    ∀ c : Fin k → ℤ, gtCoefficients k c → c ⟨0, by omega⟩ = 0 →
      ∀ n : ℕ, n = 0 ∨ n = 2 →
        Tendsto (fun N => gtAvg (gtMod N × (Fin (k - 1) → gtMod N)) (fun xh =>
          |gtCubeWeight N (fun i => c ⟨i.val + 1, by omega⟩) (ν N) xh.1 xh.2 - 1| ^ n *
          ∏ ω : Fin (k - 1) → Bool, ν N (gtCubePoint N xh.1 xh.2 ω))) gtPrimeLimit (nhds ((0 : ℝ) ^ n))

noncomputable def gtZeroFreeRegion (β : ℝ) : Set ℂ :=
  {s | s.re ≤ 10 ∧ 1 - β / Real.log (|s.im| + 2) ≤ s.re}

def gtZetaEstimate (β : ℝ) : Prop :=
  MeromorphicOn riemannZeta (gtZeroFreeRegion β) ∧ meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) ∧
    (∀ s ∈ gtZeroFreeRegion β, s ≠ 1 → AnalyticAt ℂ riemannZeta s ∧ riemannZeta s ≠ 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ gtZeroFreeRegion β, s ≠ 1 →
      ‖riemannZeta s - 1 / (s - 1)‖ ≤ C * Real.log (|s.im| + 2) ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C * Real.log (|s.im| + 2)

def claim_25 : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ < 1 ∧ ∀ β : ℝ, 0 < β → β < β₀ → gtZetaEstimate β

noncomputable def gtGamma0 (β t : ℝ) : ℂ :=
  ((-(β / Real.log (|t| + 2)) : ℝ) : ℂ) + (t : ℂ) * Complex.I

noncomputable def gtGamma1 (R t : ℝ) : ℂ :=
  ((1 / Real.log R : ℝ) : ℂ) + (t : ℂ) * Complex.I

noncomputable def gtGamma0Speed (β t : ℝ) : ℝ :=
  Real.sqrt (1 + (β / ((|t| + 2) * Real.log (|t| + 2) ^ 2)) ^ 2)

noncomputable def gtContourIntegrandAbs (γ : ℝ → ℂ) (speed : ℝ → ℝ) (R a b t : ℝ) : ℝ :=
  Real.log (‖γ t‖ + 2) ^ b * ‖(R : ℂ) ^ γ t / (γ t) ^ (a : ℂ)‖ * speed t

def claim_26 : Prop :=
  ∀ (β A B : ℝ), 0 < β → β < 1 → gtZetaEstimate β → 1 < A →
    ∃ δ C₀ C₁ : ℝ, 0 < δ ∧ 0 < C₀ ∧ 0 < C₁ ∧ ∀ᶠ R : ℝ in atTop, 1 < R ∧
      let f₀ := gtContourIntegrandAbs (gtGamma0 β) (gtGamma0Speed β) R A B
      let f₁ := gtContourIntegrandAbs (gtGamma1 R) (fun _ => 1) R 2 B
      MeasureTheory.Integrable f₀ ∧ MeasureTheory.Integrable f₁ ∧
        (∫ t : ℝ, f₀ t) ≤ C₀ * Real.exp (-δ * Real.sqrt (Real.log R)) ∧
        (∫ t : ℝ, f₁ t) ≤ C₁ * Real.log R

theorem gtAvg_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : gtAvg α (fun x => f (e x)) = gtAvg β f := by
  unfold gtAvg
  rw [Fintype.card_congr e, e.sum_comp f]

theorem gtCubeSubset_limit (k d : ℕ) (hk : 3 ≤ k) (hd : d ≤ k - 1)
    (ν : gtWeights) (hLF : gtLF ν (k * 2 ^ (k - 1)) (3 * k - 4) k)
    (S : Finset (Fin d → Bool)) :
    Tendsto (fun N => gtAvg (gtMod N × (Fin d → gtMod N)) fun xh =>
      ∏ ω ∈ S, ν N (gtCubePoint N xh.1 xh.2 ω)) gtPrimeLimit (nhds 1) := by
  classical
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let a : Fin S.card → Fin (d + 1) → ℚ := fun i =>
    Fin.cons 1 fun j => if (e i).val j then 1 else 0
  have hcard : S.card ≤ k * 2 ^ (k - 1) := by
    have hs : S.card ≤ 2 ^ d := by
      simpa using S.card_le_univ
    exact hs.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (by
      have h1 : 1 ≤ k := by omega
      simpa using Nat.mul_le_mul_right (2 ^ (k - 1)) h1))
  have ha (i : Fin S.card) (j : Fin (d + 1)) :
      (a i j).num.natAbs ≤ k ∧ (a i j).den ≤ k := by
    have h1 : 1 ≤ k := by omega
    cases j using Fin.cases with
    | zero => simpa [a] using And.intro h1 h1
    | succ j =>
      simp only [a, Fin.cons_succ]
      split_ifs
      · exact ⟨h1, h1⟩
      · exact ⟨Nat.zero_le k, h1⟩
  have hrow (i : Fin S.card) : ∃ j, a i j ≠ 0 := ⟨0, by simp [a]⟩
  have hsep (i i' : Fin S.card) (hi : i ≠ i') (q : ℚ) : ∃ j, a i j ≠ q * a i' j := by
    by_contra! he
    have hq : q = 1 := by
      have h := he 0
      simp only [a, Fin.cons_zero, mul_one] at h
      exact h.symm
    apply hi
    apply e.injective
    apply Subtype.ext
    funext j
    have H := he j.succ
    rw [hq, one_mul] at H
    change (if (e i).val j then (1 : ℚ) else 0) = (if (e i').val j then 1 else 0) at H
    cases h₁ : (e i).val j <;> cases h₂ : (e i').val j <;> simp [h₁, h₂] at H ⊢
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hLF S.card (d + 1) hcard (by omega) a ha hrow hsep ε hε] with N hN
  have hF (x : Fin (d + 1) → gtMod N) :
      (∏ i, ν N ((∑ j, (((a i j).num : gtMod N) / ((a i j).den : gtMod N)) * x j) + 0)) =
        ∏ ω ∈ S, ν N (gtCubePoint N (x 0) (Fin.tail x) ω) := by
    calc
      _ = ∏ i, ν N (gtCubePoint N (x 0) (Fin.tail x) (e i).val) := by
        apply Finset.prod_congr rfl
        intro i hi
        congr 1
        rw [Fin.sum_univ_succ]
        simp only [gtCubePoint, a, add_zero, Fin.cons_zero, Fin.cons_succ, Rat.num_one, Rat.den_one,
          Int.cast_one, Nat.cast_one, div_one, one_mul, Fin.tail]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        cases (e i).val j <;> simp
      _ = ∏ s : ↥S, ν N (gtCubePoint N (x 0) (Fin.tail x) s.val) :=
        e.prod_comp (fun s : ↥S => ν N (gtCubePoint N (x 0) (Fin.tail x) s.val))
      _ = _ := Finset.prod_coe_sort S (fun ω : Fin d → Bool => ν N (gtCubePoint N (x 0) (Fin.tail x) ω))
  let e' : (gtMod N × (Fin d → gtMod N)) ≃ (Fin (d + 1) → gtMod N) :=
    { toFun := fun z => Fin.cons z.1 z.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun z => by simp
      right_inv := fun x => Fin.cons_self_tail x }
  have hAvg : (gtAvg (Fin (d + 1) → gtMod N) fun x =>
      ∏ ω ∈ S, ν N (gtCubePoint N (x 0) (Fin.tail x) ω)) =
      gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh => ∏ ω ∈ S, ν N (gtCubePoint N xh.1 xh.2 ω)) := by
    simpa [e'] using (gtAvg_equiv e' (fun x =>
      ∏ ω ∈ S, ν N (gtCubePoint N (x 0) (Fin.tail x) ω))).symm
  have hL := hN.2 (fun _ => 0)
  simp only [hF] at hL
  rw [hAvg] at hL
  simpa only [Real.dist_eq] using hL

theorem prove_claim_7 : claim_7 := by
  classical
  intro k hk ν hν d _ hd
  let U : Finset (Fin d → Bool) := Finset.univ
  let c : Finset (Fin d → Bool) → ℝ := fun S => (-1 : ℝ) ^ S.card
  let f : Finset (Fin d → Bool) → gtPrimeMod → ℝ := fun S N =>
    gtAvg (gtMod N × (Fin d → gtMod N)) fun xh =>
      ∏ ω ∈ U \ S, ν N (gtCubePoint N xh.1 xh.2 ω)
  have hc : ∑ S ∈ U.powerset, c S = 0 := by
    have he := Finset.prod_sub (fun _ : Fin d → Bool => (1 : ℝ)) (fun _ => 1) U
    have hU : U.Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
    simpa [c, hU.ne_empty] using he.symm
  have hf : Tendsto (fun N => ∑ S ∈ U.powerset, c S * f S N) gtPrimeLimit (nhds 0) := by
    rw [← hc]
    generalize U.powerset = V
    induction V using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : gtPrimeMod => (0 : ℝ)) gtPrimeLimit (nhds 0))
    | insert S V hS ih =>
      have hOne : Tendsto (fun N => c S * f S N) gtPrimeLimit (nhds (c S)) := by
        simpa [f, Function.comp_def] using (gtCubeSubset_limit k d hk hd ν hν.2.1 (U \ S)).const_mul (c S)
      simpa only [Finset.sum_insert hS] using hOne.add ih
  have hExpand (N : gtPrimeMod) :
      gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh =>
        ∏ ω : Fin d → Bool, (ν N (gtCubePoint N xh.1 xh.2 ω) - 1)) =
      ∑ S ∈ U.powerset, c S * f S N := by
    have hp (xh : gtMod N × (Fin d → gtMod N)) :
        (∏ ω : Fin d → Bool, (ν N (gtCubePoint N xh.1 xh.2 ω) - 1)) =
        ∑ S ∈ U.powerset, c S * ∏ ω ∈ U \ S, ν N (gtCubePoint N xh.1 xh.2 ω) := by
      simpa [U, c] using Finset.prod_sub (fun ω => ν N (gtCubePoint N xh.1 xh.2 ω)) (fun _ => 1) U
    simp only [f, gtAvg, hp]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.mul_sum, mul_div_assoc]
  have hr : 0 < 1 / (2 : ℝ) ^ d := by positivity
  have hh := (Real.continuousAt_rpow_const 0 (1 / (2 : ℝ) ^ d) (Or.inr hr.le)).tendsto.comp hf
  simpa [Function.comp_def, Real.zero_rpow hr.ne', gtGowers, hExpand] using hh


theorem gtAvg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    gtAvg α f ≤ gtAvg α g := by
  unfold gtAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem gtAvg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    gtAvg α (fun _ => c) = c := by
  unfold gtAvg
  simp [Fintype.card_ne_zero, mul_comm]

theorem gtAvg_add {α : Type} [Fintype α] (f g : α → ℝ) :
    gtAvg α (fun x => f x + g x) = gtAvg α f + gtAvg α g := by
  simp [gtAvg, Finset.sum_add_distrib, add_div]

theorem gtAvg_div {α : Type} [Fintype α] (f : α → ℝ) (c : ℝ) :
    gtAvg α (fun x => f x / c) = gtAvg α f / c := by
  simp [gtAvg, ← Finset.sum_div, div_div, mul_comm]

theorem gtAvg_mul {α : Type} [Fintype α] (f : α → ℝ) (c : ℝ) :
    gtAvg α (fun x => c * f x) = c * gtAvg α f := by
  simp [gtAvg, ← Finset.mul_sum, mul_div_assoc]

theorem gtAvg_sum {α β : Type} [Fintype α] (S : Finset β) (f : β → α → ℝ) :
    gtAvg α (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, gtAvg α (f i) := by
  simp only [gtAvg, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem gtAvg_half_prod {α : Type} [Fintype α] {m : ℕ} (f : α → Fin m → ℝ) :
    (gtAvg α fun x => ∏ i, (f x i + 1) / 2) =
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, gtAvg α (fun x => ∏ i ∈ S, f x i)) / (2 : ℝ) ^ m := by
  classical
  have hl (x : α) : (∏ i, (f x i + 1) / 2) =
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, ∏ i ∈ S, f x i) / (2 : ℝ) ^ m := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_add_one]
  simp only [hl]
  rw [gtAvg_div, gtAvg_sum]

theorem gtMeasure_half {ν : gtWeights} (hν : gtMeasure ν) :
    gtMeasure (fun N x => (ν N x + 1) / 2) := by
  refine ⟨fun N x => by linarith [hν.1 N x], ?_⟩
  have h := (hν.2.add_const 1).div_const 2
  norm_num only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
  simpa only [gtAvg_div, gtAvg_add, gtAvg_const] using h

noncomputable def gtAffine (N : gtPrimeMod) {t : ℕ} (a : Fin t → ℚ)
    (b : gtMod N) (x : Fin t → gtMod N) : gtMod N :=
  (∑ j, ((a j).num : gtMod N) / ((a j).den : gtMod N) * x j) + b

theorem gtLF_all_subsets {ν : gtWeights} {M T L m t : ℕ} (hν : gtLF ν M T L)
    (hm : m ≤ M) (ht : t ≤ T) (a : Fin m → Fin t → ℚ)
    (hB : ∀ i j, (a i j).num.natAbs ≤ L ∧ (a i j).den ≤ L)
    (hN : ∀ i, ∃ j, a i j ≠ 0)
    (hI : ∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, a i j ≠ q * a i' j)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ S : Finset (Fin m), N.val > L ∧
      ∀ b : Fin m → gtMod N, |(gtAvg (Fin t → gtMod N) fun x =>
        ∏ i ∈ S, ν N (gtAffine N (a i) (b i) x)) - 1| < ε := by
  classical
  refine Filter.eventually_all.mpr ?_
  intro S
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  have hm' := S.card_le_univ.trans (show Fintype.card (Fin m) ≤ M by simpa using hm)
  have h := hν S.card t hm' ht (fun i => a (e i).val) (fun i j => hB _ j)
    (fun i => hN _) (fun i i' hij q => hI _ _ (fun h => hij (e.injective (Subtype.ext h))) q) ε hε
  filter_upwards [h] with N hN'
  refine ⟨hN'.1, fun b => ?_⟩
  have hp (x : Fin t → gtMod N) :
      (∏ i : Fin S.card, ν N (gtAffine N (a (e i).val) (b (e i).val) x)) =
        ∏ i ∈ S, ν N (gtAffine N (a i) (b i) x) := by
    rw [e.prod_comp (fun s : ↥S => ν N (gtAffine N (a s.val) (b s.val) x))]
    exact Finset.prod_coe_sort S (fun i => ν N (gtAffine N (a i) (b i) x))
  have hA := hN'.2 (fun i => b (e i).val)
  change |(gtAvg (Fin t → gtMod N) (fun x => ∏ i : Fin S.card,
    ν N (gtAffine N (a (e i).val) (b (e i).val) x))) - 1| < ε at hA
  simpa only [hp] using hA

theorem gtLF_half {ν : gtWeights} {M T L : ℕ} (hν : gtLF ν M T L) :
    gtLF (fun N x => (ν N x + 1) / 2) M T L := by
  classical
  intro m t hm ht a hB hN hI ε hε
  have he := gtLF_all_subsets hν hm ht a hB hN hI (ε / 2) (by positivity)
  filter_upwards [he] with N h
  refine ⟨(h ∅).1, fun b => ?_⟩
  let g : (Fin t → gtMod N) → Fin m → ℝ := fun x i => ν N (gtAffine N (a i) (b i) x)
  change |(gtAvg (Fin t → gtMod N) fun x => ∏ i, (g x i + 1) / 2) - 1| < ε
  rw [gtAvg_half_prod]
  let U := (Finset.univ : Finset (Fin m)).powerset
  let A : Finset (Fin m) → ℝ := fun s => gtAvg (Fin t → gtMod N) fun x => ∏ i ∈ s, g x i
  change |(∑ S ∈ U, A S) / (2 : ℝ) ^ m - 1| < ε
  have hcard : (U.card : ℝ) = (2 : ℝ) ^ m := by simp [U]
  have hp : 0 < (2 : ℝ) ^ m := by positivity
  have hb (S : Finset (Fin m)) : |A S - 1| < ε / 2 := (h S).2 b
  have hupper : (∑ S ∈ U, A S) ≤ (2 : ℝ)^m * (1 + ε / 2) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun S _ => by linarith [(abs_lt.mp (hb S)).2]
  have hlower : (2 : ℝ)^m * (1 - ε / 2) ≤ (∑ S ∈ U, A S) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun S _ => by linarith [(abs_lt.mp (hb S)).1]
  have hu := (div_le_iff₀ hp).2 (by simpa [mul_comm] using hupper)
  have hl : 1 - ε / 2 ≤ (∑ S ∈ U, A S) / (2 : ℝ)^m :=
    (le_div_iff₀ hp).2 (by simpa [mul_comm] using hlower)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem gtRpow_add_sum_le {ι : Type} [Fintype ι] (a : ℝ) (ha : 0 ≤ a)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (q : ℝ) (hq : 0 ≤ q) :
    (a + ∑ i, f i) ^ q ≤ (1 + (Fintype.card ι : ℝ)) ^ q * (a ^ q + ∑ i, f i ^ q) := by
  classical
  let S : Finset ℝ := insert a (Finset.univ.image f)
  have he : S.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
  let C := S.max' he
  have haC : a ≤ C := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hfC (i : ι) : f i ≤ C := Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hC : 0 ≤ C := ha.trans haC
  have hsum : a + ∑ i, f i ≤ (1 + (Fintype.card ι : ℝ)) * C := by
    have h0 : ∑ i, f i ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => hfC i
    have H : ∑ i, f i ≤ (Fintype.card ι : ℝ) * C := by simpa [nsmul_eq_mul] using h0
    rw [add_mul, one_mul]
    exact add_le_add haC H
  have hdom : C ^ q ≤ a ^ q + ∑ i, f i ^ q := by
    have H : C ∈ S := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp H with H | H
    · have hs : 0 ≤ ∑ i, f i ^ q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
      rw [H]
      linarith
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp H
      rw [← hi]
      have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Real.rpow_nonneg (hf j) q)
        (Finset.mem_univ i)
      linarith [Real.rpow_nonneg ha q]
  have hbase : 0 ≤ (1 + (Fintype.card ι : ℝ)) := by positivity
  calc
    _ ≤ ((1 + (Fintype.card ι : ℝ)) * C) ^ q := by
      apply Real.rpow_le_rpow _ hsum hq
      exact add_nonneg ha (Finset.sum_nonneg fun i _ => hf i)
    _ = (1 + (Fintype.card ι : ℝ)) ^ q * C ^ q := Real.mul_rpow hbase hC
    _ ≤ _ := mul_le_mul_of_nonneg_left hdom (Real.rpow_nonneg hbase _)

theorem gtAvg_add_family_rpow {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]
    (a q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (f : ι → α → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    (gtAvg α fun x => (a + ∑ i, f i x) ^ q) ≤
      (1 + (Fintype.card ι : ℝ)) ^ q * (a ^ q + ∑ i, gtAvg α (fun x => f i x ^ q)) := by
  calc
    _ ≤ gtAvg α (fun x => (1 + (Fintype.card ι : ℝ)) ^ q * (a ^ q + ∑ i, f i x ^ q)) :=
      gtAvg_mono fun x => gtRpow_add_sum_le a ha (fun i => f i x) (fun i => hf i x) q hq
    _ = _ := by rw [gtAvg_mul, gtAvg_add, gtAvg_const, gtAvg_sum]

set_option maxHeartbeats 900000 in
theorem gtCorr_half {ν : gtWeights} {M : ℕ} (hν : gtMeasure ν) (hC : gtCorr ν M) :
    gtCorr (fun N x => (ν N x + 1) / 2) M := by
  classical
  intro m hm hmM
  let J := {j : Fin (m + 1) // 1 < j.val}
  have hJ (j : J) : j.val.val ≤ m := by have H := j.val.isLt; omega
  have hExist (j : J) := hC j.val.val j.property ((hJ j).trans hmM)
  choose τ hτ using hExist
  let τ' : gtWeights := fun N x => 2 + ∑ j : J, τ j N x
  have hτ' (N : gtPrimeMod) (x : gtMod N) : 2 ≤ τ' N x := by
    have H : 0 ≤ ∑ j : J, τ j N x := Finset.sum_nonneg fun j _ => (hτ j).1 N x
    dsimp [τ']
    linarith
  refine ⟨τ', fun N x => by linarith [hτ' N x], ?_, ?_⟩
  · intro q hq
    have hMoment (j : J) := (hτ j).2.1 q hq
    choose C hC' using hMoment
    have hS : 0 ≤ ∑ j : J, C j := Finset.sum_nonneg fun j _ => (hC' j).1.le
    have hpos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨(1 + (Fintype.card J : ℝ)) ^ q * ((2 : ℝ) ^ q + ∑ j : J, C j), by positivity, ?_⟩
    have hAll : ∀ᶠ N in gtPrimeLimit, ∀ j : J,
        (gtAvg (gtMod N) fun x => τ j N x ^ q) ≤ C j :=
      Filter.eventually_all.mpr fun j => (hC' j).2
    filter_upwards [hAll] with N hAll'
    apply (gtAvg_add_family_rpow 2 q (by norm_num) (by linarith) (fun j : J => τ j N)
      (fun j x => (hτ j).1 N x)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hAll' j))
      (by positivity)
  · have hAll : ∀ᶠ N in gtPrimeLimit, ∀ j : J, ∀ h : Fin j.val.val → gtMod N,
        (gtAvg (gtMod N) fun x => ∏ i, ν N (x + h i)) ≤
          ∑ ij ∈ gtPairs j.val.val, τ j N (h ij.1 - h ij.2) :=
      Filter.eventually_all.mpr fun j => (hτ j).2.2
    have hOne : ∀ᶠ N in gtPrimeLimit, gtAvg (gtMod N) (ν N) ≤ 2 := by
      filter_upwards [Metric.tendsto_nhds.mp hν.2 1 (by norm_num)] with N hN
      have H := (abs_lt.mp (show |gtAvg (gtMod N) (ν N) - 1| < 1 by
        simpa only [Real.dist_eq] using hN)).2
      linarith
    filter_upwards [hAll, hOne] with N hAll' hOne'
    intro h
    let D := ∑ ij ∈ gtPairs m, τ' N (h ij.1 - h ij.2)
    change (gtAvg (gtMod N) fun x => ∏ i, (ν N (x + h i) + 1) / 2) ≤ D
    have hD2 : (2 : ℝ) ≤ D := by
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨1, by omega⟩
      have hh : (i, j) ∈ gtPairs m := by simp [gtPairs, i, j]
      have H : τ' N (h i - h j) ≤ D := Finset.single_le_sum
        (f := fun ij => τ' N (h ij.1 - h ij.2))
        (fun ij (_ : ij ∈ gtPairs m) => by linarith only [hτ' N (h ij.1 - h ij.2)]) hh
      exact (hτ' N _).trans H
    have hSub (S : Finset (Fin m)) : (gtAvg (gtMod N) fun x => ∏ i ∈ S, ν N (x + h i)) ≤ D := by
      by_cases hS : 1 < S.card
      · have hm' : S.card ≤ m := by simpa using S.card_le_univ
        let j : J := ⟨⟨S.card, by omega⟩, hS⟩
        let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
        let emb : (Fin S.card × Fin S.card) ↪ (Fin m × Fin m) :=
          (S.orderEmbOfFin rfl).toEmbedding.prodMap (S.orderEmbOfFin rfl).toEmbedding
        let v : Fin S.card → gtMod N := fun i => h (e i).val
        have hs (x : gtMod N) : (∏ i ∈ S, ν N (x + h i)) = ∏ i, ν N (x + v i) := by
          rw [← Finset.prod_coe_sort S (fun i => ν N (x + h i))]
          exact (e.toEquiv.prod_comp (fun i : ↥S => ν N (x + h i.val))).symm
        simp only [hs]
        apply (hAll' j v).trans
        have hmap : (gtPairs S.card).map emb ⊆ gtPairs m := by
          intro ij hij
          obtain ⟨ab, hab, rfl⟩ := Finset.mem_map.mp hij
          have H : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.orderEmbOfFin rfl).strictMono H⟩
        calc
          _ ≤ ∑ ij ∈ gtPairs S.card, τ' N (v ij.1 - v ij.2) := by
            apply Finset.sum_le_sum
            intro ij _
            have H := Finset.single_le_sum
              (fun l (_ : l ∈ Finset.univ) => (hτ l).1 N (v ij.1 - v ij.2)) (Finset.mem_univ j)
            dsimp [τ']
            linarith
          _ = ∑ ij ∈ (gtPairs S.card).map emb, τ' N (h ij.1 - h ij.2) := by
            rw [Finset.sum_map]
            rfl
          _ ≤ D := Finset.sum_le_sum_of_subset_of_nonneg hmap (fun ij _ _ => by
            linarith [hτ' N (h ij.1 - h ij.2)])
      · have hm' : S.card = 0 ∨ S.card = 1 := by omega
        rcases hm' with hm' | hm'
        · rw [Finset.card_eq_zero.mp hm']
          simpa [gtAvg_const] using (by linarith : (1 : ℝ) ≤ D)
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hm'
          simp only [Finset.prod_singleton]
          change (gtAvg (gtMod N) fun x => ν N ((Equiv.addRight (h i)) x)) ≤ D
          rw [gtAvg_equiv (Equiv.addRight (h i)) (ν N)]
          exact hOne'.trans hD2
    rw [gtAvg_half_prod, div_le_iff₀ (by positivity : 0 < (2 : ℝ)^m)]
    calc
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powerset, D := Finset.sum_le_sum fun S _ => hSub S
      _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem prove_claim_5 : claim_5 := by
  intro k hk ν hν
  exact ⟨gtMeasure_half hν.1, gtLF_half hν.2.1, gtCorr_half hν.1 hν.2.2⟩


noncomputable def gtLin {t : ℕ} {F : Type} [CommSemiring F]
    (a x : Fin t → F) : F := ∑ j, a j * x j

theorem gtLin_sub {F : Type} [CommRing F] {t : ℕ} (a x y : Fin t → F) :
    (∑ j, a j * (x j - y j)) = gtLin a x - gtLin a y := by
  simp [gtLin, mul_sub, Finset.sum_sub_distrib]

theorem gtSum_one_support {F : Type} [AddCommMonoid F] {t : ℕ}
    (f : Fin t → F) (j : Fin t) (h : ∀ i ≠ j, f i = 0) : (∑ i, f i) = f j := by
  exact Finset.sum_eq_single j (fun i _ hi => h i hi) (by simp)

theorem gtSum_two_support {F : Type} [AddCommMonoid F] {t : ℕ}
    (f : Fin t → F) (j l : Fin t) (hl : j ≠ l) (h : ∀ i ≠ j, i ≠ l → f i = 0) :
    (∑ i, f i) = f j + f l := by
  calc
    _ = ∑ i ∈ ({j, l} : Finset (Fin t)), f i := (Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      exact h i (fun H => hi (by simp [H])) (fun H => hi (by simp [H])))).symm
    _ = _ := by simp [Finset.sum_pair hl]

theorem gtLin_update {F : Type} [CommRing F] {t : ℕ} (a x : Fin t → F) (j : Fin t) (z : F) :
    gtLin a (Function.update x j z) = gtLin a x + a j * (z - x j) := by
  have h := gtLin_sub a (Function.update x j z) x
  rw [gtSum_one_support _ j (fun i hi => by simp [Function.update_of_ne hi])] at h
  simp only [Function.update_self] at h
  linear_combination -h

noncomputable def gtAffineFiber (p : gtPrimeMod) {t : ℕ} (a : Fin t → gtMod p) (b : gtMod p) :
    Finset (Fin t → gtMod p) := Finset.univ.filter (fun x => gtLin a x = b)

theorem gtAffineFiber_card_mul (p : gtPrimeMod) {t : ℕ} (a : Fin t → gtMod p) (b : gtMod p)
    (j : Fin t) (hj : a j ≠ 0) : (gtAffineFiber p a b).card * p.val = p.val ^ t := by
  classical
  let S := gtAffineFiber p a b
  let f : (↥S × gtMod p) → (Fin t → gtMod p) := fun x => Function.update x.1.val j x.2
  have hf : Function.Injective f := by
    intro x y hxy
    have hz : x.2 = y.2 := by simpa [f] using congrFun hxy j
    have hx : gtLin a x.1.val = b := (Finset.mem_filter.mp x.1.property).2
    have hy : gtLin a y.1.val = b := (Finset.mem_filter.mp y.1.property).2
    have ht (i : Fin t) (hi : i ≠ j) : x.1.val i = y.1.val i := by
      simpa [f, Function.update_of_ne hi] using congrFun hxy i
    have H := gtLin_sub a x.1.val y.1.val
    rw [gtSum_one_support _ j (fun i hi => by rw [ht i hi, sub_self, mul_zero]), hx, hy, sub_self] at H
    have H' := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hj)
    exact Prod.ext (Subtype.ext (funext fun i => if hi : i = j then by rwa [hi] else ht i hi)) hz
  have hs : Function.Surjective f := by
    intro x
    let y := Function.update x j (x j + (b - gtLin a x) / a j)
    have hy : gtLin a y = b := by
      dsimp only [y]
      rw [gtLin_update]
      field_simp
      ring
    refine ⟨(⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩, x j), ?_⟩
    funext i
    by_cases hi : i = j
    · subst i
      simp [f]
    · simp [f, y, Function.update_of_ne hi]
  simpa [S, Fintype.card_prod, Fintype.card_fun, gtMod, ZMod.card] using
    Fintype.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)

theorem gtTwo_fibres_card_mul (p : gtPrimeMod) {t : ℕ}
    (S : Finset (Fin t → gtMod p)) (a a' : Fin t → gtMod p) (b b' : gtMod p)
    (j l : Fin t) (hjl : j ≠ l) (hdet : a j * a' l - a l * a' j ≠ 0)
    (hS : ∀ x ∈ S, gtLin a x = b ∧ gtLin a' x = b') : S.card * p.val ^ 2 ≤ p.val ^ t := by
  classical
  let f : (↥S × (gtMod p × gtMod p)) → (Fin t → gtMod p) :=
    fun x => Function.update (Function.update x.1.val j x.2.1) l x.2.2
  have hf : Function.Injective f := by
    intro x y hxy
    have hj : x.2.1 = y.2.1 := by simpa [f, Function.update_of_ne hjl] using congrFun hxy j
    have hl : x.2.2 = y.2.2 := by simpa [f] using congrFun hxy l
    have ht (i : Fin t) (hi : i ≠ j) (hi' : i ≠ l) : x.1.val i = y.1.val i := by
      simpa [f, Function.update_of_ne hi, Function.update_of_ne hi'] using congrFun hxy i
    have hx := hS _ x.1.property
    have hy := hS _ y.1.property
    have H := gtLin_sub a x.1.val y.1.val
    have H' := gtLin_sub a' x.1.val y.1.val
    rw [gtSum_two_support _ j l hjl (fun i hi hi' => by rw [ht i hi hi', sub_self, mul_zero]),
      hx.1, hy.1, sub_self] at H
    rw [gtSum_two_support _ j l hjl (fun i hi hi' => by rw [ht i hi hi', sub_self, mul_zero]),
      hx.2, hy.2, sub_self] at H'
    have H1 : (a j * a' l - a l * a' j) * (x.1.val j - y.1.val j) = 0 := by
      linear_combination a' l * H - a l * H'
    have H2 : (a j * a' l - a l * a' j) * (x.1.val l - y.1.val l) = 0 := by
      linear_combination a j * H' - a' j * H
    have E1 := sub_eq_zero.mp ((mul_eq_zero.mp H1).resolve_left hdet)
    have E2 := sub_eq_zero.mp ((mul_eq_zero.mp H2).resolve_left hdet)
    have E : x.1 = y.1 := by
      apply Subtype.ext
      funext i
      by_cases hi : i = j
      · simpa [hi] using E1
      by_cases hi' : i = l
      · simpa [hi'] using E2
      exact ht i hi hi'
    exact Prod.ext E (Prod.ext hj hl)
  simpa [Fintype.card_prod, Fintype.card_fun, gtMod, ZMod.card, pow_two] using Fintype.card_le_of_injective f hf

theorem gtSmall_int_cast_ne_zero (p : gtPrimeMod) (n : ℤ) (hn : n ≠ 0)
    (hsmall : |(n : ℝ)| < p.val) : (n : gtMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd n p.val).mp h
  have H : p.val ∣ n.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have H' : p.val ≤ n.natAbs := Nat.le_of_dvd (by omega) H
  have H'' : (p.val : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast H'
  rw [Nat.cast_natAbs] at H''
  exact (not_lt_of_ge (by exact_mod_cast H'')) hsmall

theorem gtSqrt_coeff_small (w p : ℕ) (hp : w < p) (a : ℝ) (ha : |a| ≤ Real.sqrt w / 2) :
    |a| < (p : ℝ) := by
  have hwp : (w : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ w by positivity)
  have hs0 : 0 ≤ Real.sqrt w := Real.sqrt_nonneg _
  nlinarith [sq_nonneg ((p : ℝ) - Real.sqrt w), mul_nonneg (sub_nonneg.mpr hp1) (show (0 : ℝ) ≤ p by positivity)]

theorem gtMinor_small (w p : ℕ) (hp : w < p) (a b c d : ℝ)
    (ha : |a| ≤ Real.sqrt w / 2) (hb : |b| ≤ Real.sqrt w / 2)
    (hc : |c| ≤ Real.sqrt w / 2) (hd : |d| ≤ Real.sqrt w / 2) :
    |a * d - b * c| < (p : ℝ) := by
  have hh : 0 ≤ Real.sqrt w / 2 := by positivity
  have hm1 : |a * d| ≤ (Real.sqrt w / 2)^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul ha hd (abs_nonneg _) hh
  have hm2 : |b * c| ≤ (Real.sqrt w / 2)^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hb hc (abs_nonneg _) hh
  have H := (abs_sub _ _).trans (add_le_add hm1 hm2)
  have H' := Real.sq_sqrt (show (0 : ℝ) ≤ w by positivity)
  have H'' : (w : ℝ) < p := by exact_mod_cast hp
  nlinarith

theorem gtFind_minor {m t : ℕ} (L : Fin m → Fin t → ℤ)
    (i i' : Fin m) (j : Fin t) (hj : L i j ≠ 0)
    (hI : ∀ q : ℚ, ∃ l, (L i' l : ℚ) ≠ q * (L i l : ℚ)) :
    ∃ l : Fin t, j ≠ l ∧ L i j * L i' l - L i l * L i' j ≠ 0 := by
  let q : ℚ := (L i' j : ℚ) / (L i j : ℚ)
  obtain ⟨l, hl⟩ := hI q
  have hq : (L i j : ℚ) ≠ 0 := by exact_mod_cast hj
  have H : L i j * L i' l - L i l * L i' j ≠ 0 := by
    intro hz
    have hz' : (L i j : ℚ) * (L i' l : ℚ) - (L i l : ℚ) * (L i' j : ℚ) = 0 := by exact_mod_cast hz
    apply hl
    dsimp [q]
    field_simp
    nlinarith only [hz']
  exact ⟨l, fun h => by subst l; apply H; ring, H⟩

theorem gtLocalForms_iff (p : gtPrimeMod) {m t : ℕ} (w : ℕ) (hp : w < p.val)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (i : Fin m) (x : Fin t → gtMod p) :
    gtLocalForms p w L b i x = 0 ↔
      gtLin (fun j => (L i j : gtMod p)) x = -(gtW w : gtMod p)⁻¹ - (b i : gtMod p) := by
  have hW := gtW_cast_large p w hp
  have h1 : (gtW w : gtMod p) * (gtW w : gtMod p)⁻¹ = 1 := mul_inv_cancel₀ hW
  change (gtW w : gtMod p) * (gtLin (fun j => (L i j : gtMod p)) x + (b i : gtMod p)) + 1 = 0 ↔ _
  constructor
  · intro H
    apply mul_left_cancel₀ hW
    linear_combination H + h1
  · intro H
    rw [H]
    linear_combination -h1

theorem prove_claim_22 : claim_22 := by
  classical
  intro m t w hm ht L b hcoef hnonzero hdistinct p
  dsimp only
  constructor
  · intro hp
    have hW := gtW_cast_small p w hp
    have hX (X : Finset (Fin m)) (hx : X.Nonempty) : gtOmega p (gtLocalForms p w L b) X = 0 := by
      obtain ⟨i, hi⟩ := hx
      have hn : gtCommonZeros p (gtLocalForms p w L b) X = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx'
        have H := (Finset.mem_filter.mp hx').2 i hi
        simp [gtLocalForms, hW] at H
      simp [gtOmega, hn]
    refine ⟨hX, fun z z' => gtEuler_of_zero p _ ?_ hX z z'⟩
    have hn : gtCommonZeros p (gtLocalForms p w L b) ∅ = Finset.univ := by simp [gtCommonZeros]
    have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    simp [gtOmega, hn, gtMod, ZMod.card, hp0]
  · intro hp X
    let S := gtCommonZeros p (gtLocalForms p w L b) X
    have hω : gtOmega p (gtLocalForms p w L b) X = (S.card : ℝ) / (p.val : ℝ)^t := by
      simp [gtOmega, S, gtMod, ZMod.card]
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    rw [hω]
    constructor
    · intro hX
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hX
      obtain ⟨j, hj⟩ := hnonzero i
      have hk := gtSmall_int_cast_ne_zero p (L i j) hj
        (gtSqrt_coeff_small w p.val hp _ (hcoef i j))
      let a : Fin t → gtMod p := fun j => L i j
      let c : gtMod p := -(gtW w : gtMod p)⁻¹ - (b i : gtMod p)
      have H : S = gtAffineFiber p a c := by
        ext x
        simp [S, gtCommonZeros, gtAffineFiber, gtLocalForms_iff p w hp, a, c]
      have Hn : S.card * p.val = p.val ^ t := H ▸ gtAffineFiber_card_mul p a c j hk
      have Hr : (S.card : ℝ) * (p.val : ℝ) = (p.val : ℝ)^t := by exact_mod_cast Hn
      field_simp
      exact Hr
    · intro hX
      obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
      obtain ⟨j, hj⟩ := hnonzero i
      obtain ⟨l, hjl, hdet⟩ := gtFind_minor L i i' j hj (hdistinct i' i hne.symm)
      have hsmall : |((L i j * L i' l - L i l * L i' j : ℤ) : ℝ)| < p.val := by
        push_cast
        exact gtMinor_small w p.val hp _ _ _ _ (hcoef i j) (hcoef i l) (hcoef i' j) (hcoef i' l)
      have Hdet := gtSmall_int_cast_ne_zero p _ hdet hsmall
      push_cast at Hdet
      let a : Fin t → gtMod p := fun r => L i r
      let a' : Fin t → gtMod p := fun r => L i' r
      let c : gtMod p := -(gtW w : gtMod p)⁻¹ - (b i : gtMod p)
      let c' : gtMod p := -(gtW w : gtMod p)⁻¹ - (b i' : gtMod p)
      have hS (x : Fin t → gtMod p) (hx : x ∈ S) : gtLin a x = c ∧ gtLin a' x = c' := by
        have H := (Finset.mem_filter.mp hx).2
        exact ⟨(gtLocalForms_iff p w hp L b i x).1 (H i hi),
          (gtLocalForms_iff p w hp L b i' x).1 (H i' hi')⟩
      have H := gtTwo_fibres_card_mul p S a a' c c' j l hjl Hdet hS
      have Hr : (S.card : ℝ) * (p.val : ℝ)^2 ≤ (p.val : ℝ)^t := by exact_mod_cast H
      rw [← one_div, div_pow, one_pow]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using Hr)

theorem gtAvg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    gtAvg (α × β) f = gtAvg α (fun a => gtAvg β (fun b => f (a,b))) := by
  have h : (∑ a, (∑ b, f (a,b)) / (Fintype.card β : ℝ)) =
      (∑ a, ∑ b, f (a,b)) / (Fintype.card β : ℝ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [gtAvg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, h, div_div]
  rw [mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ)]

theorem gtAvg_nonneg {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ gtAvg α f :=
  div_nonneg (Finset.sum_nonneg fun a _ => hf a) (by positivity)

theorem gtAvg_CS {α : Type} [Fintype α] (f g : α → ℝ) :
    (gtAvg α fun a => f a * g a)^2 ≤ (gtAvg α fun a => f a ^ 2) * (gtAvg α fun a => g a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  unfold gtAvg
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem gtAvg_weighted_CS {α : Type} [Fintype α] (A W Q : α → ℝ)
    (hW : ∀ a, 0 ≤ W a) (hA : ∀ a, |A a| ≤ W a) :
    |(gtAvg α fun a => A a * Q a)|^2 ≤ (gtAvg α W) * (gtAvg α fun a => W a * Q a ^ 2) := by
  let f : α → ℝ := fun a => A a / Real.sqrt (W a)
  let g : α → ℝ := fun a => Real.sqrt (W a) * Q a
  have hf (a : α) : f a ^ 2 ≤ W a := by
    by_cases h : W a = 0
    · simp [f, h]
    have hwp : 0 < W a := lt_of_le_of_ne (hW a) (Ne.symm h)
    rw [show f a ^ 2 = (A a)^2 / (Real.sqrt (W a))^2 by dsimp [f]; rw [div_pow],
      Real.sq_sqrt (hW a)]
    exact (div_le_iff₀ hwp).2 (by
      nlinarith [sq_abs (A a), abs_nonneg (A a), mul_nonneg (sub_nonneg.mpr (hA a))
        (add_nonneg (hW a) (abs_nonneg (A a)))])
  have hg (a : α) : g a ^ 2 = W a * Q a ^ 2 := by
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hW a)]
  have hfg (a : α) : f a * g a = A a * Q a := by
    by_cases h : W a = 0
    · have ha : A a = 0 := abs_eq_zero.mp (le_antisymm (h ▸ hA a) (abs_nonneg _))
      simp [f, g, h, ha]
    · have hs : Real.sqrt (W a) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hW a) (Ne.symm h))).ne'
      dsimp [f, g]
      field_simp
  have H := gtAvg_CS f g
  simp only [hfg, hg] at H
  rw [sq_abs]
  exact H.trans (mul_le_mul_of_nonneg_right (gtAvg_mono hf)
    (gtAvg_nonneg _ fun a => mul_nonneg (hW a) (sq_nonneg _)))

abbrev gtJArgs (N : gtPrimeMod) (k d : ℕ) := (Fin (k - 1) → gtMod N) × (Fin d → gtMod N)

def gtJEdit (N : gtPrimeMod) {k d : ℕ} (p : Fin (k - 1))
    (v : gtJArgs N k d) (u : gtMod N) : gtJArgs N k d :=
  (Function.update v.1 p u, v.2)

theorem gtJEdit_overwrite (N : gtPrimeMod) {k d : ℕ} (p : Fin (k - 1))
    (v : gtJArgs N k d) (u u' : gtMod N) :
    gtJEdit N p (gtJEdit N p v u) u' = gtJEdit N p v u' := by
  apply Prod.ext
  · funext i
    by_cases hi : i = p
    · simp [gtJEdit, hi]
    · simp [gtJEdit, Function.update_of_ne hi]
  · rfl

theorem gtJEdit_self (N : gtPrimeMod) {k d : ℕ} (p : Fin (k - 1)) (v : gtJArgs N k d) :
    gtJEdit N p v (v.1 p) = v := by
  apply Prod.ext
  · funext i
    by_cases hi : i = p
    · simp [gtJEdit, hi]
    · simp [gtJEdit]
  · rfl

def gtSwapEdit (N : gtPrimeMod) {k d : ℕ} (p : Fin (k - 1)) :
    (gtJArgs N k d × gtMod N) ≃ (gtJArgs N k d × gtMod N) where
  toFun z := (gtJEdit N p z.1 z.2, z.1.1 p)
  invFun z := (gtJEdit N p z.1 z.2, z.1.1 p)
  left_inv z := by
    apply Prod.ext
    · exact (gtJEdit_overwrite N p z.1 z.2 _).trans (gtJEdit_self N p z.1)
    · simp [gtJEdit]
  right_inv z := by
    apply Prod.ext
    · exact (gtJEdit_overwrite N p z.1 z.2 _).trans (gtJEdit_self N p z.1)
    · simp [gtJEdit]

noncomputable def gtSmoothed (N : gtPrimeMod) {k d : ℕ} (p : Fin (k - 1))
    (H : gtJArgs N k d → ℝ) (v : gtJArgs N k d) : ℝ :=
  gtAvg (gtMod N) fun u => H (gtJEdit N p v u)

theorem gtSmoothed_invariant (N : gtPrimeMod) {k d : ℕ} (p : Fin (k - 1))
    (H : gtJArgs N k d → ℝ) (v : gtJArgs N k d) (u : gtMod N) :
    gtSmoothed N p H (gtJEdit N p v u) = gtSmoothed N p H v := by
  simp only [gtSmoothed, gtJEdit_overwrite]

theorem gtAvg_smooth (N : gtPrimeMod) {k d : ℕ} (p : Fin (k - 1))
    (G H : gtJArgs N k d → ℝ) (hG : ∀ v u, G (gtJEdit N p v u) = G v) :
    (gtAvg (gtJArgs N k d) fun v => G v * gtSmoothed N p H v) =
      gtAvg (gtJArgs N k d) (fun v => G v * H v) := by
  calc
    _ = gtAvg (gtJArgs N k d × gtMod N) (fun z => G z.1 * H (gtJEdit N p z.1 z.2)) := by
      rw [gtAvg_prod (fun z : gtJArgs N k d × gtMod N => G z.1 * H (gtJEdit N p z.1 z.2))]
      simp only [gtAvg_mul, gtSmoothed]
    _ = gtAvg (gtJArgs N k d × gtMod N) (fun z => G z.1 * H z.1) := by
      have h := gtAvg_equiv (gtSwapEdit N p) (fun z => G z.1 * H (gtJEdit N p z.1 z.2))
      simpa only [gtSwapEdit, Equiv.coe_fn_mk, hG, gtJEdit_overwrite, gtJEdit_self] using h.symm
    _ = _ := by
      rw [gtAvg_prod (fun z : gtJArgs N k d × gtMod N => G z.1 * H z.1)]
      simp only [gtAvg_const]

def gtConsEquiv (α : Type) (d : ℕ) : (α × (Fin d → α)) ≃ (Fin (d + 1) → α) where
  toFun z := Fin.cons z.1 z.2
  invFun b := (b 0, Fin.tail b)
  left_inv _ := by simp
  right_inv := Fin.cons_self_tail

def gtJArgsCons (N : gtPrimeMod) (k d : ℕ) :
    (gtJArgs N k d × gtMod N) ≃ gtJArgs N k (d+1) where
  toFun z := (z.1.1, Fin.cons z.2 z.1.2)
  invFun z := ((z.1, Fin.tail z.2), z.2 0)
  left_inv _ := by simp
  right_inv _ := by simp

theorem gtCorner_cons (N : gtPrimeMod) {k d : ℕ} (hk : 3 ≤ k) (hd : d ≤ k-2)
    (p : Fin (k-1)) (hp : p.val = k-1-(d+1)) (v : gtJArgs N k d) (u : gtMod N)
    (ω : Fin d → Bool) (b : Bool) :
    gtCorner N (Fin.cons b ω) (gtJArgsCons N k d (v,u)) =
      gtCorner N ω (if b then gtJEdit N p v u else v) := by
  funext i
  dsimp only [gtCorner, gtJArgsCons, Equiv.coe_fn_mk]
  by_cases hi : i = p
  · subst i
    have hNew : p.val - (k-1-(d+1)) < d+1 ∧ k-1-(d+1) ≤ p.val := by omega
    have hOld : ¬ (p.val - (k-1-d) < d ∧ k-1-d ≤ p.val) := by omega
    rw [dite_eq_left hNew, dite_eq_right hOld]
    have hj : (⟨p.val - (k-1-(d+1)), hNew.1⟩ : Fin (d+1)) = 0 := by ext; simp [hp]
    rw [hj]
    cases b <;> simp [gtJEdit]
  · by_cases H : k-1-d ≤ i.val
    · have hNew : i.val - (k-1-(d+1)) < d+1 ∧ k-1-(d+1) ≤ i.val := by have := i.isLt; omega
      have hOld : i.val - (k-1-d) < d ∧ k-1-d ≤ i.val := by have := i.isLt; omega
      have hj : (⟨i.val - (k-1-(d+1)), hNew.1⟩ : Fin (d+1)) = (⟨i.val - (k-1-d), hOld.1⟩ : Fin d).succ := by
        ext
        simp only [Fin.val_succ]
        omega
      rw [dite_eq_left hNew, dite_eq_left hOld, hj]
      simp only [Fin.cons_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, gtJEdit, Function.update_of_ne hi]
    · have hi' : i.val ≠ p.val := by intro h; exact hi (Fin.ext h)
      have hNew : ¬ (i.val - (k-1-(d+1)) < d+1 ∧ k-1-(d+1) ≤ i.val) := by omega
      have hOld : ¬ (i.val - (k-1-d) < d ∧ k-1-d ≤ i.val) := by omega
      rw [dite_eq_right hNew, dite_eq_right hOld]
      cases b <;> simp [gtJEdit, Function.update_of_ne hi]

theorem gtCorner_edit_other (N : gtPrimeMod) {k d : ℕ} (p : Fin (k-1)) (v : gtJArgs N k d)
    (u : gtMod N) (ω : Fin d → Bool) (i : Fin (k-1)) (hi : i ≠ p) :
    gtCorner N ω (gtJEdit N p v u) i = gtCorner N ω v i := by
  simp only [gtCorner, gtJEdit]
  split
  · split <;> simp [Function.update_of_ne hi]
  · simp [Function.update_of_ne hi]

set_option maxHeartbeats 1200000 in
theorem prove_claim_18 : claim_18 := by
  classical
  intro k hk ν hν N φ hφ f hf d hd
  let j : Fin k := ⟨k - d - 1, by omega⟩
  let p : Fin (k - 1) := ⟨k - 1 - (d + 1), by omega⟩
  have hj0 : j.val ≠ 0 := by dsimp [j]; omega
  have hjp : j.val = p.val + 1 := by dsimp [j, p]; omega
  have hjd : j.val < k - d := by dsimp [j]; omega
  have hjd' : ¬ j.val < k - (d + 1) := by dsimp [j]; omega
  let x := fun (v : gtJArgs N k d) (ω : Fin d → Bool) (i : Fin k) => φ i (gtCorner N ω v)
  let F := fun (v : gtJArgs N k d) (ω : Fin d → Bool) (i : Fin k) =>
    if i.val < k - d then f i (x v ω i) else Real.sqrt (ν N (x v ω i))
  let A := fun v : gtJArgs N k d => ∏ ω : Fin d → Bool, f j (x v ω j)
  let W := fun v : gtJArgs N k d => ∏ ω : Fin d → Bool, ν N (x v ω j)
  let C := fun v : gtJArgs N k d => ∏ ω : Fin d → Bool, Real.sqrt (ν N (x v ω j))
  let H := fun v : gtJArgs N k d => ∏ ω : Fin d → Bool,
    ∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, F v ω i
  have hAt (v : gtJArgs N k d) (ω : Fin d → Bool) (u : gtMod N) :
      x (gtJEdit N p v u) ω j = x v ω j := by
    apply hφ j hj0
    intro i hi
    exact gtCorner_edit_other N p v u ω i (fun e => hi (e ▸ hjp.symm))
  have hWInv v u : W (gtJEdit N p v u) = W v := by simp only [W, hAt]
  have hCInv v u : C (gtJEdit N p v u) = C v := by simp only [C, hAt]
  have hAInv v u : A (gtJEdit N p v u) = A v := by simp only [A, hAt]
  have hW (v : gtJArgs N k d) : 0 ≤ W v := by
    exact Finset.prod_nonneg fun ω _ => hν.1 _ _
  have hA (v : gtJArgs N k d) : |A v| ≤ W v := by
    dsimp [A, W]
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _ _)
  have hC (v : gtJArgs N k d) : C v * C v = W v := by
    dsimp only [C,W]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun _ _ => Real.mul_self_sqrt (hν.1 _ _))
  have hJ : gtJ N k d (ν N) φ f = gtAvg (gtJArgs N k d) (fun v => A v * H v) := by
    unfold gtJ
    apply congrArg (gtAvg (gtJArgs N k d))
    funext v
    change (∏ ω, ∏ i, F v ω i) = A v * H v
    dsimp only [A,H]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro ω _
    have he := Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) (F v ω) (Finset.mem_univ j)
    simpa only [F, ite_eq_left hjd] using he.symm
  have hP : gtP N k d (ν N) (φ j) = gtAvg (gtJArgs N k d) W := rfl
  let V := fun (z : gtJArgs N k (d+1)) (ω : Fin (d+1) → Bool) (i : Fin k) =>
    let y := φ i (gtCorner N ω z)
    if i.val < k - (d+1) then f i y else Real.sqrt (ν N y)
  have hBlock (v : gtJArgs N k d) (u : gtMod N) (b : Bool) :
      (∏ ω : Fin d → Bool, ∏ i : Fin k, V (gtJArgsCons N k d (v,u)) (Fin.cons b ω) i) =
        C (if b then gtJEdit N p v u else v) * H (if b then gtJEdit N p v u else v) := by
    let v' := if b then gtJEdit N p v u else v
    change _ = C v' * H v'
    dsimp only [C,H]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro ω _
    have he := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (V (gtJArgsCons N k d (v,u)) (Fin.cons b ω)) (Finset.mem_univ j)
    rw [← he]
    congr 1
    · simp only [V, gtCorner_cons N hk hd p rfl v u ω b, ite_eq_right hjd', x, v']
    · apply Finset.prod_congr rfl
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hj' : i.val ≠ k - d - 1 := by intro H; exact hij (Fin.ext H)
      have hcut : (i.val < k - (d+1)) = (i.val < k - d) := propext (by omega)
      simp only [V, gtCorner_cons N hk hd p rfl v u ω b, F, v', x, hcut]
  have hJnewInt (v : gtJArgs N k d) (u : gtMod N) :
      (∏ ω : Fin (d+1) → Bool, ∏ i : Fin k, V (gtJArgsCons N k d (v,u)) ω i) =
        W v * H v * H (gtJEdit N p v u) := by
    let E := gtConsEquiv Bool d
    rw [← E.prod_comp (fun ω => ∏ i : Fin k, V (gtJArgsCons N k d (v,u)) ω i), Fintype.prod_prod_type]
    have hsplit (b : Bool) : (∏ ω : Fin d → Bool, ∏ i : Fin k,
      V (gtJArgsCons N k d (v,u)) (E (b,ω)) i) =
      C (if b then gtJEdit N p v u else v) * H (if b then gtJEdit N p v u else v) := hBlock v u b
    simp only [hsplit, Fintype.prod_bool, Bool.false_eq_true, ite_false, ite_true, hCInv]
    rw [← hC]
    ring
  have hJnext : gtJ N k (d+1) (ν N) φ f =
      gtAvg (gtJArgs N k d) (fun v => W v * (gtSmoothed N p H v)^2) := by
    have he := gtAvg_equiv (gtJArgsCons N k d) (fun v => ∏ ω, ∏ i, V v ω i)
    change _ = gtJ N k (d+1) (ν N) φ f at he
    rw [← he]
    simp only [hJnewInt]
    rw [gtAvg_prod (fun z : gtJArgs N k d × gtMod N => W z.1 * H z.1 * H (gtJEdit N p z.1 z.2))]
    have hInner (v : gtJArgs N k d) :
        (gtAvg (gtMod N) fun u => W v * H v * H (gtJEdit N p v u)) =
        W v * H v * gtSmoothed N p H v := gtAvg_mul _ _
    simp only [hInner]
    let G := fun v => W v * gtSmoothed N p H v
    have hG v u : G (gtJEdit N p v u) = G v := by simp only [G, hWInv, gtSmoothed_invariant]
    have hswap (v : gtJArgs N k d) : W v * H v * gtSmoothed N p H v = G v * H v := by dsimp [G]; ring
    simp only [hswap, ← gtAvg_smooth N p G H hG]
    apply congrArg (gtAvg (gtJArgs N k d))
    funext v
    dsimp [G]
    ring
  change |gtJ N k d (ν N) φ f| ^ 2 ≤ gtP N k d (ν N) (φ j) * gtJ N k (d+1) (ν N) φ f
  rw [hJ, hP, ← gtAvg_smooth N p A H hAInv, hJnext]
  exact gtAvg_weighted_CS A W (gtSmoothed N p H) hW hA

open MeasureTheory

-- The scalar integrand after taking the modulus has no branch cut.
theorem gtAContour_real (γ : ℝ → ℂ) (v : ℝ → ℝ) (R a b t : ℝ)
    (hR : 0 < R) (_hz : γ t ≠ 0) :
    gtContourIntegrandAbs γ v R a b t =
      Real.log (‖γ t‖ + 2) ^ b * (Real.exp (Real.log R * (γ t).re) * ‖γ t‖ ^ (-a)) * v t := by
  rw [gtContourIntegrandAbs, norm_div, Complex.norm_cpow_real,
    Complex.norm_cpow_eq_rpow_re_of_pos hR, Real.rpow_def_of_pos hR,
    Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]

theorem gtAContour_continuous (γ : ℝ → ℂ) (v : ℝ → ℝ) (R a b : ℝ)
    (hR : 0 < R) (hγ : Continuous γ) (hv : Continuous v) (hz : ∀ t, γ t ≠ 0) :
    Continuous (gtContourIntegrandAbs γ v R a b) := by
  have hf : gtContourIntegrandAbs γ v R a b = fun t =>
      Real.log (‖γ t‖ + 2) ^ b * (Real.exp (Real.log R * (γ t).re) * ‖γ t‖ ^ (-a)) * v t :=
    funext fun t => gtAContour_real γ v R a b t hR (hz t)
  rw [hf]
  have H : Continuous (fun t => Real.log (‖γ t‖ + 2)) :=
    (hγ.norm.add_const 2).log (fun t => by positivity)
  have hL (t : ℝ) : 0 < Real.log (‖γ t‖ + 2) := Real.log_pos (by linarith [norm_nonneg (γ t)])
  exact ((H.rpow_const (fun t => Or.inl (hL t).ne')).mul
    ((Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hγ))).mul
      (hγ.norm.rpow_const fun t => Or.inl (norm_ne_zero_iff.mpr (hz t))))).mul hv

theorem gtALog_envelope (M B e : ℝ) (hM : 1 ≤ M) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ u y : ℝ, 2 ≤ u → 2 ≤ y → y ≤ M * u →
      Real.log y ^ B ≤ C * u ^ e := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hB : 0 ≤ B
  · let r := e / (B + 1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hB₁ : 0 < B + 1 := by linarith
    have hM₀ : 0 < M := by linarith
    let C := M ^ (r * B) / r ^ B
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC, fun u y hu hy hy' => ?_⟩
    have hu₀ : 0 ≤ u := by linarith
    have hy₀ : 0 ≤ y := by linarith
    have hlu : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hle : Real.log y ≤ (M * u) ^ r / r :=
      (Real.log_le_rpow_div hy₀ hr).trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow hy₀ hy' hr.le) hr.le)
    have hexp : r * B ≤ e := by
      dsimp [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hB₁]
      nlinarith
    calc
      _ ≤ ((M * u) ^ r / r) ^ B := Real.rpow_le_rpow hlu hle hB
      _ = C * u ^ (r * B) := by
        rw [Real.div_rpow (Real.rpow_nonneg (mul_nonneg hM₀.le hu₀) _) hr.le,
          ← Real.rpow_mul (mul_nonneg hM₀.le hu₀), Real.mul_rpow hM₀.le hu₀]
        dsimp [C]
        ring
      _ ≤ C * u ^ e := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) hC.le
  · refine ⟨Real.log 2 ^ B, Real.rpow_pos_of_pos hlog2 _, fun u y hu hy _ => ?_⟩
    calc
      _ ≤ Real.log 2 ^ B := Real.rpow_le_rpow_of_nonpos hlog2
        (Real.log_le_log (by norm_num) hy) (le_of_not_ge hB)
      _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg hlog2.le _) (Real.one_le_rpow (by linarith) he.le)

theorem gtAIntegrable_tail (p : ℝ) (hp : 1 < p) :
    Integrable (fun t : ℝ => (|t| + 2) ^ (-p)) := by
  have H : Integrable (fun t : ℝ => (1 + ‖t‖ ^ 2) ^ (-p / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hp)
  have hc : Continuous (fun t : ℝ => (|t| + 2) ^ (-p)) :=
    (continuous_abs.add_const 2).rpow_const (fun t => Or.inl (ne_of_gt (by positivity)))
  apply H.mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
  have hx : 0 < 1 + |t| ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + |t| ^ 2) := Real.sqrt_pos.2 hx
  have hle : Real.sqrt (1 + |t| ^ 2) ≤ |t| + 2 := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ |t| + 2)).2
    nlinarith only [abs_nonneg t]
  calc
    _ ≤ (Real.sqrt (1 + |t| ^ 2)) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hs hle (by linarith)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring

theorem gtAGamma0_params (β : ℝ) (_hβ : 0 < β) :
    Continuous (gtGamma0 β) ∧ Continuous (gtGamma0Speed β) ∧
      (∀ t : ℝ, (gtGamma0 β t).re = -(β / Real.log (|t| + 2)) ∧ (gtGamma0 β t).im = t) := by
  have hlog : Continuous (fun t : ℝ => Real.log (|t| + 2)) :=
    (continuous_abs.add_const 2).log (fun t => ne_of_gt (by positivity))
  have hlog₀ (t : ℝ) : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
  have hc : Continuous (fun t : ℝ => -(β / Real.log (|t| + 2))) :=
    (continuous_const.div hlog (fun t => (hlog₀ t).ne')).neg
  refine ⟨(Complex.continuous_ofReal.comp hc).add (Complex.continuous_ofReal.mul_const _), ?_, ?_⟩
  · unfold gtGamma0Speed
    exact Real.continuous_sqrt.comp (continuous_const.add
      ((continuous_const.div ((continuous_abs.add_const 2).mul (hlog.pow 2))
        (fun t => ne_of_gt (mul_pos (by positivity) (pow_pos (hlog₀ t) 2)))).pow 2))
  · intro t
    simp [gtGamma0, Complex.mul_re, Complex.mul_im]

theorem gtAGamma0_envelope (β : ℝ) (hβ : 0 < β) :
    ∃ c M S : ℝ, 0 < c ∧ 1 ≤ M ∧ 0 < S ∧ ∀ t : ℝ,
      c * (|t| + 2) ≤ ‖gtGamma0 β t‖ ∧
      ‖gtGamma0 β t‖ + 2 ≤ M * (|t| + 2) ∧
      0 ≤ gtGamma0Speed β t ∧ gtGamma0Speed β t ≤ S := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let c := min (1 / 3 : ℝ) (β / (3 * Real.log 3))
  let M := 1 + β / Real.log 2
  let K := β / (2 * Real.log 2 ^ 2)
  let S := Real.sqrt (1 + K ^ 2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, M, S, hc, by dsimp [M]; linarith [div_pos hβ hlog₂], by dsimp [S]; positivity, ?_⟩
  intro t
  let u := |t| + 2
  have hu : 2 ≤ u := by dsimp [u]; linarith [abs_nonneg t]
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have hlu : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  have hre : (gtGamma0 β t).re = -(β / Real.log u) := (gtAGamma0_params β hβ).2.2 t |>.1
  have him : (gtGamma0 β t).im = t := (gtAGamma0_params β hβ).2.2 t |>.2
  have hN : |t| ≤ ‖gtGamma0 β t‖ := by simpa only [him] using Complex.abs_im_le_norm (gtGamma0 β t)
  have hNr : β / Real.log u ≤ ‖gtGamma0 β t‖ := by
    simpa only [hre, abs_neg, abs_of_nonneg (div_nonneg hβ.le hlog.le)]
      using Complex.abs_re_le_norm (gtGamma0 β t)
  refine ⟨?_, ?_, Real.sqrt_nonneg _, ?_⟩
  · by_cases ht : |t| ≤ 1
    · have hu' : u ≤ 3 := by dsimp [u]; linarith
      have hl : Real.log u ≤ Real.log 3 := Real.log_le_log (by linarith) hu'
      calc
        c * u ≤ (β / (3 * Real.log 3)) * 3 :=
          mul_le_mul (min_le_right _ _) hu' (by linarith) (by positivity)
        _ = β / Real.log 3 := by field_simp
        _ ≤ β / Real.log u := div_le_div_of_nonneg_left hβ.le hlog hl
        _ ≤ _ := hNr
    · have H : c ≤ 1 / 3 := min_le_left _ _
      have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ u by linarith)
      exact (show c * u ≤ |t| from by dsimp [u] at H' ⊢; linarith [lt_of_not_ge ht]).trans hN
  · have H : ‖gtGamma0 β t‖ ≤ β / Real.log u + |t| := by
      unfold gtGamma0
      exact (norm_add_le _ _).trans_eq (by
        have hlog' : 0 < Real.log (|t| + 2) := hlog
        simp [abs_of_pos hβ, abs_of_pos hlog', u])
    have H' := div_le_div_of_nonneg_left hβ.le hlog₂ hlu
    change ‖gtGamma0 β t‖ + 2 ≤ M * u
    dsimp only [M]
    have H'' := mul_le_mul_of_nonneg_left (show 1 ≤ u by linarith) (div_nonneg hβ.le hlog₂.le)
    nlinarith only [H, H', H'', show u = |t| + 2 from rfl]
  · change Real.sqrt (1 + (β / (u * Real.log u ^ 2)) ^ 2) ≤ S
    have hd : 2 * Real.log 2 ^ 2 ≤ u * Real.log u ^ 2 :=
      mul_le_mul hu (by nlinarith [sq_nonneg (Real.log u - Real.log 2)]) (by positivity) (by linarith)
    have H := div_le_div_of_nonneg_left hβ.le (show 0 < 2 * Real.log 2 ^ 2 by positivity) hd
    have h₁ : 0 ≤ β / (u * Real.log u ^ 2) := by positivity
    have h₂ : 0 ≤ K := by dsimp [K]; positivity
    apply Real.sqrt_le_sqrt
    nlinarith only [show β / (u * Real.log u ^ 2) ≤ K from H, h₁, h₂,
      sq_nonneg (K - β / (u * Real.log u ^ 2))]

-- This pointwise AM–GM estimate combines the two portions of the split at
-- exp(sqrt(log R)) in the same integrable majorant.
theorem gtAExp_interpolate {β e R u : ℝ} (hβ : 0 < β) (he : 0 < e)
    (hR : 1 ≤ R) (hu : 2 ≤ u) :
    Real.exp (Real.log R * (-(β / Real.log u))) * u ^ (-e) ≤
      Real.exp (-(2 * min β e) * Real.sqrt (Real.log R)) := by
  let s := Real.sqrt (Real.log R)
  let l := Real.log u
  let d := min β e
  have hs : s ^ 2 = Real.log R := Real.sq_sqrt (Real.log_nonneg hR)
  have hl : 0 < l := Real.log_pos (by linarith)
  have hd : 0 ≤ d := le_min hβ.le he.le
  have hA : 2 * s ≤ Real.log R / l + l := by
    have H : 2 * s - l ≤ Real.log R / l := (le_div_iff₀ hl).2 (by
      nlinarith only [sq_nonneg (s - l), hs])
    linarith
  have H₁ := mul_le_mul_of_nonneg_left hA hd
  have H₂ := mul_le_mul_of_nonneg_right (min_le_left β e) (div_nonneg (Real.log_nonneg hR) hl.le)
  have H₃ := mul_le_mul_of_nonneg_right (min_le_right β e) hl.le
  rw [Real.rpow_def_of_pos (by linarith : 0 < u), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change Real.log R * (-(β / l)) + l * (-e) ≤ -(2 * d) * s
  rw [show Real.log R * (-(β / l)) = - (β * (Real.log R / l)) by ring]
  nlinarith only [H₁, H₂, H₃]

theorem gtAGamma0_bound (β A B : ℝ) (hβ : 0 < β) (hA : 1 < A) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ R : ℝ, 1 < R →
      Integrable (gtContourIntegrandAbs (gtGamma0 β) (gtGamma0Speed β) R A B) ∧
      (∫ t : ℝ, gtContourIntegrandAbs (gtGamma0 β) (gtGamma0Speed β) R A B t)
        ≤ C * Real.exp (-δ * Real.sqrt (Real.log R)) := by
  let e := (A - 1) / 4
  let p := A - 2 * e
  let δ := 2 * min β e
  have he : 0 < e := by dsimp [e]; linarith
  have hp : 1 < p := by dsimp [p, e]; linarith
  have hδ : 0 < δ := by dsimp [δ]; exact mul_pos (by norm_num) (lt_min hβ he)
  obtain ⟨c, M, S, hc, hM, hS, hgeom⟩ := gtAGamma0_envelope β hβ
  obtain ⟨D, hD, hlog⟩ := gtALog_envelope M B e hM he
  let F : ℝ → ℝ := fun t => (|t| + 2) ^ (-p)
  let K := D * c ^ (-A) * S
  have hK : 0 < K := by dsimp [K]; positivity
  have hF (t : ℝ) : 0 ≤ F t := by dsimp [F]; positivity
  have hiF : Integrable F := gtAIntegrable_tail p hp
  have hIF : 0 ≤ ∫ t : ℝ, F t := integral_nonneg hF
  refine ⟨δ, K * (1 + ∫ t : ℝ, F t), hδ, by positivity, ?_⟩
  intro R hR
  let f := gtContourIntegrandAbs (gtGamma0 β) (gtGamma0Speed β) R A B
  let E := Real.exp (-δ * Real.sqrt (Real.log R))
  have hE : 0 < E := Real.exp_pos _
  have hzero (t : ℝ) : gtGamma0 β t ≠ 0 := by
    have H : 0 < c * (|t| + 2) := by positivity
    exact norm_ne_zero_iff.mp ((H.trans_le (hgeom t).1).ne')
  have hcf : Continuous f :=
    gtAContour_continuous _ _ R A B (by linarith) (gtAGamma0_params β hβ).1
      (gtAGamma0_params β hβ).2.1 hzero
  have hf0 (t : ℝ) : 0 ≤ f t := by
    change 0 ≤ (Real.log (‖gtGamma0 β t‖ + 2) ^ B * ‖(R : ℂ) ^ gtGamma0 β t / (gtGamma0 β t) ^ (A : ℂ)‖) * _
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith [norm_nonneg (gtGamma0 β t)])) _) (norm_nonneg _)) (hgeom t).2.2.1
  have hpoint (t : ℝ) : f t ≤ (K * E) * F t := by
    let u := |t| + 2
    have hu : 2 ≤ u := by dsimp [u]; linarith [abs_nonneg t]
    have hu₀ : 0 < u := by linarith
    obtain ⟨hlo, hhi, hv0, hv⟩ := hgeom t
    have hL := hlog u (‖gtGamma0 β t‖ + 2) hu (by linarith [norm_nonneg (gtGamma0 β t)]) hhi
    have hN : ‖gtGamma0 β t‖ ^ (-A) ≤ c ^ (-A) * u ^ (-A) :=
      (Real.rpow_le_rpow_of_nonpos (mul_pos hc hu₀) hlo (by linarith)).trans_eq (Real.mul_rpow hc.le hu₀.le)
    have hRe : (gtGamma0 β t).re = -(β / Real.log u) := (gtAGamma0_params β hβ).2.2 t |>.1
    have hW := gtAExp_interpolate hβ he hR.le hu
    let U := Real.exp (Real.log R * (-(β / Real.log u)))
    have hU : 0 < U := Real.exp_pos _
    have hpow : u ^ e * u ^ (-A) = u ^ (-e) * u ^ (-p) := by
      rw [← Real.rpow_add hu₀, ← Real.rpow_add hu₀]
      congr 1
      dsimp [p]
      ring
    change gtContourIntegrandAbs (gtGamma0 β) (gtGamma0Speed β) R A B t ≤ _
    rw [gtAContour_real _ _ _ _ _ _ (by linarith) (hzero t), hRe]
    change Real.log (‖gtGamma0 β t‖ + 2) ^ B * (U * ‖gtGamma0 β t‖ ^ (-A)) * gtGamma0Speed β t ≤ _
    calc
      _ ≤ (D * u ^ e) * (U * (c ^ (-A) * u ^ (-A))) * S := by
        gcongr
      _ = K * ((U * u ^ (-e)) * F t) := by
        change _ = (D * c ^ (-A) * S) * ((U * u ^ (-e)) * u ^ (-p))
        linear_combination D * U * c ^ (-A) * S * hpow
      _ ≤ K * (E * F t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (hF t)) hK.le
      _ = _ := (mul_assoc K E (F t)).symm
  have hiH : Integrable (fun t => (K * E) * F t) := hiF.const_mul _
  have hif : Integrable f := hiH.mono' hcf.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (hf0 t)]; exact hpoint t)
  refine ⟨hif, ?_⟩
  have H := integral_mono hif hiH hpoint
  rw [integral_const_mul] at H
  change (∫ t, f t) ≤ (K * (1 + ∫ t, F t)) * E
  exact H.trans (by nlinarith only [mul_nonneg hK.le hE.le])

theorem gtAGamma1_params (R : ℝ) :
    Continuous (gtGamma1 R) ∧ (∀ t : ℝ,
      (gtGamma1 R t).re = 1 / Real.log R ∧ (gtGamma1 R t).im = t ∧
      ‖gtGamma1 R t‖ ^ 2 = (1 / Real.log R) ^ 2 + t ^ 2) := by
  refine ⟨continuous_const.add (Complex.continuous_ofReal.mul_const _), ?_⟩
  intro t
  have hre : (gtGamma1 R t).re = 1 / Real.log R := by simp [gtGamma1, Complex.mul_re]
  have him : (gtGamma1 R t).im = t := by simp [gtGamma1, Complex.mul_im]
  exact ⟨hre, him, by rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring⟩

theorem gtAGamma1_bound (B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ,
    1 < R → 1 ≤ Real.log R → Integrable (gtContourIntegrandAbs (gtGamma1 R) (fun _ => 1) R 2 B) ∧
      (∫ t : ℝ, gtContourIntegrandAbs (gtGamma1 R) (fun _ => 1) R 2 B t) ≤ C * Real.log R := by
  obtain ⟨D, hD, hlog⟩ := gtALog_envelope 2 B (1 / 2) (by norm_num) (by norm_num)
  let F : ℝ → ℝ := fun t => (|t| + 2) ^ (-(3 / 2 : ℝ))
  have hF (t : ℝ) : 0 ≤ F t := by dsimp [F]; positivity
  have hiF : Integrable F := gtAIntegrable_tail (3 / 2) (by norm_num)
  have hIF : 0 ≤ ∫ t : ℝ, F t := integral_nonneg hF
  let c₀ := D * 2 * Real.exp 1
  let c₁ := D * 9 * Real.exp 1
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₀ * Real.pi + c₁ * (1 + ∫ t : ℝ, F t), by positivity, ?_⟩
  intro R hR hR₁
  let l := Real.log R
  have hl : 0 < l := by change 0 < Real.log R; linarith
  let f := gtContourIntegrandAbs (gtGamma1 R) (fun _ => 1) R 2 B
  let G : ℝ → ℝ := fun t => l ^ 2 * (1 + (l * t)^2)⁻¹
  have hG (t : ℝ) : 0 ≤ G t := by dsimp [G]; positivity
  have hiG : Integrable G := (integrable_inv_one_add_mul_sq hl.ne').const_mul _
  have hIG : (∫ t : ℝ, G t) = Real.pi * l := by
    dsimp only [G]
    rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos hl]
    field_simp
  have hzero (t : ℝ) : gtGamma1 R t ≠ 0 := by
    intro ht
    have hre := (gtAGamma1_params R).2 t |>.1
    rw [ht] at hre
    exact (one_div_ne_zero hl.ne') hre.symm
  have hcf : Continuous f := gtAContour_continuous _ _ R 2 B (by linarith) (gtAGamma1_params R).1 continuous_const hzero
  have hf0 (t : ℝ) : 0 ≤ f t := by
    change 0 ≤ (Real.log (‖gtGamma1 R t‖ + 2) ^ B * ‖(R : ℂ) ^ gtGamma1 R t / (gtGamma1 R t) ^ ((2 : ℝ) : ℂ)‖) * 1
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith [norm_nonneg (gtGamma1 R t)])) _) (norm_nonneg _)) zero_le_one
  have hpoint (t : ℝ) : f t ≤ c₀ * G t + c₁ * F t := by
    let u := |t| + 2
    have hu : 2 ≤ u := by dsimp [u]; linarith [abs_nonneg t]
    have hu₀ : 0 < u := by linarith
    obtain ⟨hre, him, hsq⟩ := (gtAGamma1_params R).2 t
    have hN : |t| ≤ ‖gtGamma1 R t‖ := by simpa only [him] using Complex.abs_im_le_norm (gtGamma1 R t)
    have ha : 1 / l ≤ 1 := (div_le_iff₀ hl).2 (by simpa using hR₁)
    have hhi : ‖gtGamma1 R t‖ + 2 ≤ 2 * u := by
      have H : ‖gtGamma1 R t‖ ≤ 1 / l + |t| := by
        unfold gtGamma1
        have Hlog : 0 ≤ Real.log R := hl.le
        exact (norm_add_le _ _).trans_eq (by simp [Hlog, l])
      dsimp [u]
      linarith [abs_nonneg t]
    have hL := hlog u (‖gtGamma1 R t‖ + 2) hu (by linarith [norm_nonneg (gtGamma1 R t)]) hhi
    have hr : Real.log R * (gtGamma1 R t).re = 1 := by rw [hre]; change l * (1 / l) = 1; field_simp
    have hK : ‖gtGamma1 R t‖ ^ (-(2 : ℝ)) = G t := by
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, hsq]
      change ((1 / l) ^ 2 + t ^ 2)⁻¹ = l ^ 2 * (1 + (l * t)^2)⁻¹
      have h₁ : 0 < (1/l)^2 + t^2 := by positivity
      have h₂ : 0 < 1 + (l*t)^2 := by positivity
      field_simp
    change gtContourIntegrandAbs (gtGamma1 R) (fun _ => 1) R 2 B t ≤ _
    rw [gtAContour_real _ _ _ _ _ _ (by linarith) (hzero t), hr, mul_one]
    by_cases ht : |t| ≤ 1
    · have H : u ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        apply (Real.sqrt_le_left (by norm_num)).2
        dsimp [u]
        linarith
      rw [hK]
      calc
        _ ≤ (D * 2) * (Real.exp 1 * G t) :=
          mul_le_mul_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_left H hD.le)) (mul_nonneg (Real.exp_nonneg _) (hG t))
        _ = c₀ * G t := by dsimp [c₀]; ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hc₁.le (hF t))
    · have H : u / 3 ≤ ‖gtGamma1 R t‖ := by dsimp [u]; linarith [lt_of_not_ge ht]
      have htail : ‖gtGamma1 R t‖ ^ (-(2 : ℝ)) ≤ 9 * u ^ (-(2 : ℝ)) := by
        apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < u/3) H (by norm_num)).trans_eq
        rw [Real.div_rpow hu₀.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), Real.rpow_two]
        ring
      calc
        _ ≤ (D * u ^ (1 / 2 : ℝ)) * (Real.exp 1 * (9 * u ^ (-(2 : ℝ)))) := by gcongr
        _ = c₁ * F t := by
          have H' : u ^ (1/2 : ℝ) * u ^ (-(2 : ℝ)) = F t := by
            change _ = u ^ (-(3/2 : ℝ))
            rw [← Real.rpow_add hu₀]
            norm_num
          dsimp [c₁]
          linear_combination D * (9 * Real.exp 1) * H'
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hc₀.le (hG t))
  have hiH : Integrable (fun t => c₀ * G t + c₁ * F t) := (hiG.const_mul c₀).add (hiF.const_mul c₁)
  have hif : Integrable f := hiH.mono' hcf.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (hf0 t)]; exact hpoint t)
  refine ⟨hif, ?_⟩
  have H := integral_mono hif hiH hpoint
  have hGc : (∫ t : ℝ, c₀ * G t) = c₀ * (Real.pi * l) := by
    rw [integral_const_mul, hIG]
  have hFc : (∫ t : ℝ, c₁ * F t) = c₁ * ∫ t : ℝ, F t := integral_const_mul _ _
  rw [integral_add (hiG.const_mul _) (hiF.const_mul _), hGc, hFc] at H
  change (∫ t, f t) ≤ (c₀ * Real.pi + c₁ * (1 + ∫ t, F t)) * l
  exact H.trans (by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ l from hR₁) (mul_nonneg hc₁.le hIF)
    nlinarith only [this, mul_nonneg hc₁.le hl.le])

theorem prove_claim_26 : claim_26 := by
  intro β A B hβ _ _ hA
  obtain ⟨δ, C₀, hδ, hC₀, h₀⟩ := gtAGamma0_bound β A B hβ hA
  obtain ⟨C₁, hC₁, h₁⟩ := gtAGamma1_bound B
  refine ⟨δ, C₀, C₁, hδ, hC₀, hC₁, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with R hR
  have hE : 1 < Real.exp 1 := by
    simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1))
  have hR' : 1 < R := hE.trans_le hR
  have hl : 1 ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR
  exact ⟨hR', (h₀ R hR').1, (h₁ R hR' hl).1, (h₀ R hR').2, (h₁ R hR' hl).2⟩

noncomputable def gt72Grid (M : ℕ) (s : Fin M) : ℝ := (s.val : ℝ) / M

def gt72Bad (M : ℕ) (η u : ℝ) (s : Fin M) : Prop :=
  ∃ n : ℤ, |u - ((n : ℝ) + gt72Grid M s)| ≤ η

noncomputable def gt72BadMask (M : ℕ) (η u : ℝ) (s : Fin M) : ℝ := by
  classical exact if gt72Bad M η u s then 1 else 0

theorem gt72RangeCard (a b : ℝ) (h : a ≤ b) :
    ((Finset.Icc (⌊a⌋ : ℤ) ⌈b⌉).card : ℝ) ≤ b - a + 3 := by
  have H : ((⌊a⌋ : ℤ) : ℝ) ≤ ((⌈b⌉ : ℤ) : ℝ) :=
    (Int.floor_le a).trans (h.trans (Int.le_ceil b))
  have H₁ : (⌊a⌋ : ℤ) ≤ ⌈b⌉ := by exact_mod_cast H
  have H' : (⌊a⌋ : ℤ) ≤ ⌈b⌉ + 1 := by omega
  have hc := Int.card_Icc_of_le ⌊a⌋ ⌈b⌉ H'
  have hc' : ((Finset.Icc (⌊a⌋ : ℤ) ⌈b⌉).card : ℝ) = ((⌈b⌉ : ℤ) : ℝ) + 1 - ((⌊a⌋ : ℤ) : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  linarith [Int.lt_floor_add_one a, Int.ceil_lt_add_one b]

theorem gt72BadCount (M : ℕ) (hM : M ≠ 0) (η u : ℝ) (hη : 0 < η)
    (hgrid : 1 ≤ η * M) (S : Finset (Fin M))
    (hS : ∀ s, s ∈ S ↔ gt72Bad M η u s) :
    (S.card : ℝ) ≤ 5 * η * M := by
  classical
  let m : ℝ := M
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Nat.pos_of_ne_zero hM
  let a := m * (u - η)
  let b := m * (u + η)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (by linarith) hm.le
  have ex (s : Fin M) (hs : s ∈ S) := (hS s).1 hs
  let z (s : Fin M) : ℤ := if hs : s ∈ S then (M : ℤ) * Classical.choose (ex s hs) + s.val else 0
  have hz (s : Fin M) (hs : s ∈ S) :
      z s = (M : ℤ) * Classical.choose (ex s hs) + (s.val : ℤ) := dite_eq_left hs
  have hzI : Set.MapsTo z (S : Set (Fin M)) (Finset.Icc (⌊a⌋ : ℤ) ⌈b⌉ : Finset ℤ) := by
    intro s hs
    have hs' : s ∈ S := hs
    have H := Classical.choose_spec (ex s hs')
    unfold gt72Grid at H
    change |u - (((Classical.choose (ex s hs') : ℤ) : ℝ) + (s.val : ℝ) / m)| ≤ η at H
    have H' := abs_le.mp H
    have hid : ((z s : ℤ) : ℝ) = m * ((((Classical.choose (ex s hs')) : ℤ) : ℝ) + (s.val : ℝ) / m) := by
      rw [hz s hs']
      push_cast
      field_simp [m, hm.ne']
      dsimp [m]
      ring
    have hLo : a ≤ (z s : ℝ) := by
      rw [hid]
      exact mul_le_mul_of_nonneg_left (by linarith [H'.2]) hm.le
    have hHi : (z s : ℝ) ≤ b := by
      rw [hid]
      exact mul_le_mul_of_nonneg_left (by linarith [H'.1]) hm.le
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (Int.floor_le a).trans hLo,
      by exact_mod_cast hHi.trans (Int.le_ceil b)⟩
  have hrem (s : Fin M) (hs : s ∈ S) : z s % (M : ℤ) = (s.val : ℤ) := by
    rw [hz s hs]
    have H : (s.val : ℤ) < (M : ℤ) := by exact_mod_cast s.isLt
    simp [Int.add_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) H]
  have hzinj : (S : Set (Fin M)).InjOn z := by
    intro s hs t ht e
    have H : (s.val : ℤ) = (t.val : ℤ) := by rw [← hrem s hs, e, hrem t ht]
    apply Fin.ext
    exact_mod_cast H
  have H := Finset.card_le_card_of_injOn z hzI hzinj
  have H' : (S.card : ℝ) ≤ ((Finset.Icc (⌊a⌋ : ℤ) ⌈b⌉).card : ℝ) := by exact_mod_cast H
  apply H'.trans ((gt72RangeCard a b hab).trans ?_)
  dsimp [a,b,m]
  nlinarith only [hgrid]

theorem gt72ChooseShift {α : Type} [Fintype α] (u w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (M : ℕ) (hM : M ≠ 0) (η : ℝ) (hη : 0 < η)
    (hgrid : 1 ≤ η * M) :
    ∃ s : Fin M, (∑ x, gt72BadMask M η (u x) s * w x) ≤ (5 * η) * ∑ x, w x := by
  classical
  let W (s : Fin M) (x : α) := gt72BadMask M η (u x) s * w x
  let C := (5 * η) * ∑ x, w x
  have hS (x : α) : ∑ s, W s x ≤ (5 * η * M) * w x := by
    let S : Finset (Fin M) := Finset.univ.filter (gt72Bad M η (u x))
    have hh (s : Fin M) : s ∈ S ↔ gt72Bad M η (u x) s := by simp [S]
    have H := gt72BadCount M hM η (u x) hη hgrid S hh
    simp only [W, gt72BadMask, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right H (hw x)
  have hAll : ∑ s : Fin M, ∑ x, W s x ≤ (M : ℝ) * C := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ x, (5 * η * M) * w x := Finset.sum_le_sum (fun x _ => hS x)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [C]; ring
  change ∃ s : Fin M, ∑ x, W s x ≤ C
  by_contra! hbad
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩
  have H := Finset.sum_lt_sum_of_nonempty hne (fun s _ => hbad s)
  have H' : (M : ℝ) * C < ∑ s : Fin M, ∑ x, W s x := by simpa [nsmul_eq_mul] using H
  exact (not_lt_of_ge hAll) H'

noncomputable def gt72Cut (η t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t + η) / η) ((1 + η - t) / η)))

theorem gt72Cut_bounds (η t : ℝ) : 0 ≤ gt72Cut η t ∧ gt72Cut η t ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem gt72Cut_one (η t : ℝ) (hη : 0 < η) (h0 : 0 ≤ t) (h1 : t ≤ 1) : gt72Cut η t = 1 := by
  apply le_antisymm (gt72Cut_bounds η t).2
  apply le_max_of_le_right
  apply le_min le_rfl
  exact le_min ((le_div_iff₀ hη).2 (by linarith)) ((le_div_iff₀ hη).2 (by linarith))

theorem gt72Cut_zero (η t : ℝ) (hη : 0 < η) (h : t ≤ -η ∨ 1 + η ≤ t) : gt72Cut η t = 0 := by
  apply max_eq_left
  apply (min_le_right _ _).trans
  rcases h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

noncomputable def gt72CMap (k : ℕ) (ε η a : ℝ) (n : ℤ) : ContinuousMap (gtDualInterval k) ℝ :=
  ⟨fun t => gt72Cut η ((t : ℝ) / ε - (n + a)), by unfold gt72Cut; fun_prop⟩

noncomputable def gt72Cell (a ε g : ℝ) : ℤ := ⌊g / ε - a⌋

theorem gt72ApproxPoint (M : ℕ) (s : Fin M) (η u : ℝ) (n : ℤ) (hη : 0 < η) :
    |(if (⌊u - gt72Grid M s⌋ : ℤ) = n then (1 : ℝ) else 0) -
        gt72Cut η (u - ((n : ℝ) + gt72Grid M s))| ≤
      gt72BadMask M η u s := by
  classical
  let a := gt72Grid M s
  let v := u - a
  let t := u - ((n : ℝ) + a)
  have ht : t = v - (n : ℝ) := by dsimp [t,v]; ring
  change |(if (⌊v⌋ : ℤ) = n then (1 : ℝ) else 0) - gt72Cut η t| ≤ gt72BadMask M η u s
  unfold gt72BadMask
  have h01 := gt72Cut_bounds η t
  have hv0 := Int.floor_le v
  have hv1 := Int.lt_floor_add_one v
  by_cases hcell : (⌊v⌋ : ℤ) = n
  · have ht01 : 0 ≤ t ∧ t ≤ 1 := by rw [hcell] at hv0 hv1; rw [ht]; constructor <;> linarith
    simp only [hcell, ite_true, gt72Cut_one η t hη ht01.1 ht01.2, sub_self, abs_zero]
    split_ifs <;> norm_num
  simp only [ite_eq_right hcell]
  by_cases hbad : gt72Bad M η u s
  · rw [ite_eq_left hbad, zero_sub, abs_neg, abs_of_nonneg h01.1]
    exact h01.2
  · rw [ite_eq_right hbad, gt72Cut_zero η t hη ?_]
    · simp
    · have hdist (j : ℤ) : η < |u - ((j : ℝ) + a)| := lt_of_not_ge (fun H => hbad ⟨j,H⟩)
      rcases lt_or_gt_of_ne hcell with hl | hl
      · left
        have hL : (((⌊v⌋ : ℤ) + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (⌊v⌋ : ℤ) + 1 ≤ n by omega)
        push_cast at hL
        have ht0 : t < 0 := by rw [ht]; linarith
        have hd : η < |t| := hdist n
        rw [abs_of_neg ht0] at hd
        linarith
      · right
        have hL : ((n : ℝ) + 1) ≤ ((⌊v⌋ : ℤ) : ℝ) := by exact_mod_cast (show n + 1 ≤ (⌊v⌋ : ℤ) by omega)
        have ht1 : 1 ≤ t := by rw [ht]; linarith
        have hd := hdist (n + 1)
        push_cast at hd
        have H : u - ((n : ℝ) + 1 + a) = t - 1 := by dsimp [t]; ring
        rw [H, abs_of_nonneg (by linarith)] at hd
        linarith

def gt72Join {α : Type} (B D : Setoid α) : Setoid α :=
  ⟨fun x y => B.r x y ∧ D.r x y,
    ⟨fun x => ⟨B.iseqv.refl x, D.iseqv.refl x⟩,
      fun h => ⟨B.iseqv.symm h.1, D.iseqv.symm h.2⟩,
      fun h h' => ⟨B.iseqv.trans h.1 h'.1, D.iseqv.trans h.2 h'.2⟩⟩⟩

def gt72Atom {α : Type} (B : Setoid α) (x : α) : Set α := {y | B.r x y}

noncomputable def gt72AtomCount {α : Type} [Fintype α] (B : Setoid α) : ℕ := by
  classical
  exact (Finset.univ.image (gt72Atom B)).card

def gt72ColorSetoid {α β : Type} (label : α → β) : Setoid α :=
  ⟨fun x y => label y = label x, ⟨fun _ => rfl, fun h => h.symm, fun h h' => h'.trans h⟩⟩

theorem gt72Cell_near (a ε x y : ℝ) (hε : 0 < ε)
    (h : gt72Cell a ε y = gt72Cell a ε x) : |x-y| ≤ ε := by
  have hX0 := Int.floor_le (x/ε-a)
  have hX1 := Int.lt_floor_add_one (x/ε-a)
  have hY0 := Int.floor_le (y/ε-a)
  have hY1 := Int.lt_floor_add_one (y/ε-a)
  unfold gt72Cell at h
  rw [h] at hY0 hY1
  have H : |x/ε-y/ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hε] at H
  simpa using (div_le_iff₀ hε).mp H

theorem gt72CondAvgNear (N : gtPrimeMod) (f : gtMod N → ℝ) (B : Setoid (gtMod N))
    (ε : ℝ) (h : ∀ x y, B.r x y → |f x-f y| ≤ ε) (x : gtMod N) :
    |f x - gtCondAvg N B f x| ≤ ε := by
  classical
  let F : Finset (gtMod N) := Finset.univ.filter (fun y => B.r x y)
  have hF : 0 < (F.card : ℝ) := by
    have hm : x ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, B.iseqv.refl _⟩
    exact_mod_cast Finset.card_pos.mpr ⟨x, hm⟩
  have hb (y : gtMod N) (hy : y ∈ F) : f x - ε ≤ f y ∧ f y ≤ f x + ε := by
    have H := abs_le.mp (h x y (Finset.mem_filter.mp hy).2)
    constructor <;> linarith
  have hf0 : f x - ε ≤ gtAvgFinset F f := by
    apply (le_div_iff₀ hF).2
    have H : (∑ y ∈ F, (f x - ε)) ≤ ∑ y ∈ F, f y := Finset.sum_le_sum (fun y hy => (hb y hy).1)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using H
  have hf1 : gtAvgFinset F f ≤ f x + ε := by
    apply (div_le_iff₀ hF).2
    have H : (∑ y ∈ F, f y) ≤ ∑ y ∈ F, (f x + ε) := Finset.sum_le_sum (fun y hy => (hb y hy).2)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using H
  change |f x - gtAvgFinset F f| ≤ ε
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def gt72Spec (N : gtPrimeMod) (k : ℕ) (ν : gtWeights) (C ε η : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ))
    (G : gtMod N → gtDualInterval k) (B : Setoid (gtMod N)) : Prop :=
  (∀ (D : Setoid (gtMod N)) x,
    |(G x : ℝ) - gtCondAvg N (gt72Join D B) (fun y => G y) x| ≤ ε) ∧
  (gt72AtomCount B : ℝ) ≤ C / ε ∧
  ∀ x : gtMod N, ∃ Ψ : ContinuousMap (gtDualInterval k) ℝ,
    Ψ ∈ E ∧ (∀ z, 0 ≤ Ψ z ∧ Ψ z ≤ 1) ∧
    (gtAvg (gtMod N) fun y => |gtIndic N (gt72Atom B x) y - Ψ (G y)| * (ν N y + 1)) ≤ C * η

def claim_27 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∃ E : Set (ContinuousMap (gtDualInterval k) ℝ), IsCompact E ∧
        ∀ ν : gtWeights, gtPseudorandom ν k → ∀ᶠ N in gtPrimeLimit,
          ∀ G : gtMod N → gtDualInterval k, ∃ B : Setoid (gtMod N), gt72Spec N k ν C ε η E G B

set_option maxHeartbeats 1000000 in
theorem prove_claim_27 : claim_27 := by
  classical
  intro k hk
  let R := gtDualRange k
  have hR : 0 ≤ R := by dsimp [R, gtDualRange]; positivity
  let C := 2 * R + 20
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro ε hε hε1 η hη hη1
  let M : ℕ := ⌈1 / η⌉₊
  have hceil : 1 / η ≤ (M : ℝ) := Nat.le_ceil _
  have hM0 : 0 < (M : ℝ) := (by positivity : 0 < 1 / η).trans_le hceil
  have hM : M ≠ 0 := by exact_mod_cast (ne_of_gt hM0)
  have hgrid : 1 ≤ η * M := by simpa [mul_comm] using (div_le_iff₀ hη).1 hceil
  let a₀ := -R / ε - 1
  let b₀ := R / ε
  have hbox0 : a₀ ≤ b₀ := by
    dsimp [a₀,b₀]
    have H : 0 ≤ R / ε := div_nonneg hR hε.le
    rw [neg_div]
    linarith
  let L : Finset ℤ := Finset.Icc ⌊a₀⌋ ⌈b₀⌉
  let EE : Finset (ContinuousMap (gtDualInterval k) ℝ) :=
    ((Finset.univ : Finset (Fin M)) ×ˢ L).image (fun p => gt72CMap k ε η (gt72Grid M p.1) p.2)
  refine ⟨(EE : Set (ContinuousMap (gtDualInterval k) ℝ)), EE.finite_toSet.isCompact, ?_⟩
  intro ν hν
  have hv2 : ∀ᶠ N in gtPrimeLimit, gtAvg (gtMod N) (ν N) ≤ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hν.1.2 1 (by norm_num)] with N hN
    have HH : |gtAvg (gtMod N) (ν N) - 1| < 1 := by simpa only [Real.dist_eq] using hN
    linarith [(abs_lt.mp HH).2]
  filter_upwards [hv2] with N hN
  intro G
  let u (y : gtMod N) := (G y : ℝ) / ε
  let w (y : gtMod N) := ν N y + 1
  have hw (y : gtMod N) : 0 ≤ w y := by dsimp [w]; linarith [hν.1.1 N y]
  obtain ⟨s,hs⟩ := gt72ChooseShift u w hw M hM η hη hgrid
  let a := gt72Grid M s
  have ha0 : 0 ≤ a := by dsimp [a,gt72Grid]; positivity
  have ha1 : a ≤ 1 := by
    have hlt : (s.val : ℝ) < M := by exact_mod_cast s.isLt
    dsimp [a,gt72Grid]
    exact (div_le_iff₀ hM0).2 (by linarith)
  let label (x : gtMod N) : ℤ := gt72Cell a ε (G x : ℝ)
  have hLabel (x : gtMod N) : label x ∈ L := by
    have hG : (-R : ℝ) ≤ (G x : ℝ) ∧ (G x : ℝ) ≤ R := (G x).property
    have hlow : a₀ ≤ (G x : ℝ)/ε - a := by
      dsimp [a₀]
      have HH := div_le_div_of_nonneg_right hG.1 hε.le
      linarith
    have hhigh : (G x : ℝ)/ε-a ≤ b₀ := by
      dsimp [b₀]
      have HH := div_le_div_of_nonneg_right hG.2 hε.le
      linarith
    exact Finset.mem_Icc.2 ⟨Int.floor_mono hlow, (Int.floor_mono hhigh).trans (Int.floor_le_ceil b₀)⟩
  let B : Setoid (gtMod N) := gt72ColorSetoid label
  refine ⟨B, ?_, ?_, ?_⟩
  · intro D x
    refine gt72CondAvgNear N (fun y => (G y : ℝ)) _ ε ?_ x
    intro y z h
    exact gt72Cell_near a ε (G y : ℝ) (G z : ℝ) hε h.2
  · have heq : Finset.univ.image (gt72Atom B) = (Finset.univ.image label).image
          (fun j => {y : gtMod N | label y = j}) := by
      rw [Finset.image_image]
      rfl
    have hcount : gt72AtomCount B ≤ L.card := by
      unfold gt72AtomCount
      rw [heq]
      apply Finset.card_image_le.trans
      apply Finset.card_le_card
      intro j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hj
      exact hLabel x
    have hc : (gt72AtomCount B : ℝ) ≤ L.card := by exact_mod_cast hcount
    have hC : b₀ - a₀ + 3 ≤ C / ε := by
      apply (le_div_iff₀ hε).2
      dsimp [b₀,a₀,C]
      rw [neg_div]
      field_simp
      nlinarith
    exact hc.trans ((gt72RangeCard a₀ b₀ hbox0).trans hC)
  · intro x
    let Ψ := gt72CMap k ε η a (label x)
    refine ⟨Ψ, ?_, fun z => gt72Cut_bounds _ _, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨(s,label x), Finset.mem_product.mpr ⟨Finset.mem_univ _,hLabel x⟩, rfl⟩
    · have hmask (y : gtMod N) :
          |gtIndic N (gt72Atom B x) y - Ψ (G y)| ≤ gt72BadMask M η (u y) s := by
        have H : gtIndic N (gt72Atom B x) y = if label y = label x then 1 else 0 := by
          unfold gtIndic
          by_cases hh : label y = label x
          · have hh' : y ∈ gt72Atom B x := hh
            rw [ite_eq_left hh', ite_eq_left hh]
          · have hh' : y ∉ gt72Atom B x := hh
            rw [ite_eq_right hh', ite_eq_right hh]
        rw [H]
        exact gt72ApproxPoint M s η (u y) (label x) hη
      have hAvg : (gtAvg (gtMod N) fun y => gt72BadMask M η (u y) s * w y) ≤
          (5 * η) * gtAvg (gtMod N) w := by
        unfold gtAvg
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hs (by positivity)
      have hwavg : gtAvg (gtMod N) w ≤ 3 := by
        dsimp [w]
        rw [gtAvg_add, gtAvg_const]
        linarith
      apply (gtAvg_mono (fun y => mul_le_mul_of_nonneg_right (hmask y) (hw y))).trans
      exact hAvg.trans ((mul_le_mul_of_nonneg_left hwavg (by positivity)).trans (by dsimp [C]; nlinarith))

def gt73Join {α ι : Type} (B : ι → Setoid α) : Setoid α :=
  ⟨fun x y => ∀ j, (B j).r x y,
    ⟨fun x j => (B j).iseqv.refl x,
      fun h j => (B j).iseqv.symm (h j),
      fun h h' j => (B j).iseqv.trans (h j) (h' j)⟩⟩

theorem gt73AtomCountJoin {α ι : Type} [Fintype α] [Fintype ι] (B : ι → Setoid α) :
    gt72AtomCount (gt73Join B) ≤ ∏ j, gt72AtomCount (B j) := by
  classical
  let S (j : ι) : Finset (Set α) := Finset.univ.image (gt72Atom (B j))
  let decode (A : ι → Set α) : Set α := {y | ∀ j, y ∈ A j}
  have hsub : (Finset.univ.image (gt72Atom (gt73Join B))) ⊆ (Fintype.piFinset S).image decode := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨fun j => gt72Atom (B j) y, Fintype.mem_piFinset.2 ?_, rfl⟩
    exact fun j => Finset.mem_image.2 ⟨y,hy,rfl⟩
  unfold gt72AtomCount
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [S, Fintype.card_piFinset]))

theorem gt73Atom_eq {α : Type} {B : Setoid α} {x y : α} (h : B.r x y) :
    gt72Atom B x = gt72Atom B y := by
  ext z
  exact ⟨fun H => B.iseqv.trans (B.iseqv.symm h) H, fun H => B.iseqv.trans h H⟩

theorem gt73AbsAvg {α : Type} [Fintype α] (f : α → ℝ) :
    |gtAvg α f| ≤ gtAvg α (fun x => |f x|) := by
  unfold gtAvg
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card α)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem gt73ProdApprox {ι : Type} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ j ∈ S, f j) - (∏ j ∈ S, g j)| ≤ ∑ j ∈ S, |f j-g j| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    let F := ∏ j ∈ S, f j
    let G := ∏ j ∈ S, g j
    have hF0 : 0 ≤ F := Finset.prod_nonneg (fun j _ => (hf j).1)
    have hF1 : F ≤ 1 := Finset.prod_le_one₀ (fun j _ => (hf j).1) (fun j _ => (hf j).2)
    have hT : f i * F - g i * G = (f i - g i)*F + g i*(F-G) := by ring
    change |f i * F - g i * G| ≤ _
    rw [hT]
    calc
      _ ≤ |(f i - g i)*F| + |g i*(F-G)| := abs_add_le _ _
      _ = |f i - g i| * F + g i * |F-G| := by rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_nonneg (hg i).1]
      _ ≤ |f i - g i| + ∑ j ∈ S, |f j-g j| := by
        apply add_le_add
        · exact mul_le_of_le_one_right (abs_nonneg _) hF1
        · exact (mul_le_of_le_one_left (abs_nonneg _) (hg i).2).trans ih

theorem gt73IndicJoin (N : gtPrimeMod) {ι : Type} [Fintype ι] (B : ι → Setoid (gtMod N)) (x y : gtMod N) :
    gtIndic N (gt72Atom (gt73Join B) x) y = ∏ j, gtIndic N (gt72Atom (B j) x) y := by
  classical
  by_cases h : ∀ j, (B j).r x y
  · have hyes : y ∈ gt72Atom (gt73Join B) x := h
    unfold gtIndic
    rw [ite_eq_left hyes]
    symm
    apply Finset.prod_eq_one
    intro i hi
    exact ite_eq_left (show y ∈ gt72Atom (B i) x from h i)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hno : y ∉ gt72Atom (gt73Join B) x := fun H => hi (H i)
    unfold gtIndic
    rw [ite_eq_right hno]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (show y ∉ gt72Atom (B i) x from hi))

theorem gt73IndicBounds (N : gtPrimeMod) (S : Set (gtMod N)) (y : gtMod N) :
    0 ≤ gtIndic N S y ∧ gtIndic N S y ≤ 1 := by
  classical unfold gtIndic; split_ifs <;> norm_num

theorem gt73CondAvgRatio (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ) (x : gtMod N) :
    gtCondAvg N B f x = (gtAvg (gtMod N) fun y => f y * gtIndic N (gt72Atom B x) y) /
      (gtAvg (gtMod N) fun y => gtIndic N (gt72Atom B x) y) := by
  classical
  let S : Finset (gtMod N) := Finset.univ.filter (B.r x)
  have hsum (g : gtMod N → ℝ) : (∑ y, g y * gtIndic N (gt72Atom B x) y) = ∑ y ∈ S, g y := by
    rw [show S = Finset.univ.filter (B.r x) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : B.r x y
    · have hh : y ∈ gt72Atom B x := h
      have H : gtIndic N (gt72Atom B x) y = 1 := ite_eq_left hh
      rw [H, ite_eq_left h, mul_one]
    · have hh : y ∉ gt72Atom B x := h
      have H : gtIndic N (gt72Atom B x) y = 0 := ite_eq_right hh
      rw [H, ite_eq_right h, mul_zero]
  have hf := hsum f
  have hc : (∑ y, gtIndic N (gt72Atom B x) y) = S.card := by
    simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using hsum (fun _ => 1)
  have hp : (Fintype.card (gtMod N) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (gtMod N) ≠ 0)
  unfold gtAvg
  rw [hf,hc]
  change (∑ y ∈ S, f y) / (S.card : ℝ) = _
  exact (div_div_div_cancel_right₀ hp _ _).symm

noncomputable def gt73CompEval (k K : ℕ) (j : Fin K) : ContinuousMap (Fin K → gtDualInterval k) (gtDualInterval k) :=
  ⟨fun x => x j, continuous_apply j⟩

noncomputable def gt73ProdCMap (k K : ℕ) (f : Fin K → ContinuousMap (gtDualInterval k) ℝ) :
    ContinuousMap (Fin K → gtDualInterval k) ℝ :=
  ∏ j, (f j).comp (gt73CompEval k K j)

theorem gt73ProdCMap_apply (k K : ℕ) (f : Fin K → ContinuousMap (gtDualInterval k) ℝ)
    (x : Fin K → gtDualInterval k) : gt73ProdCMap k K f x = ∏ j, f j (x j) := by
  simp [gt73ProdCMap, gt73CompEval, ContinuousMap.prod_apply]

theorem gt73ProdCompact (k K : ℕ) (E : Set (ContinuousMap (gtDualInterval k) ℝ)) (hE : IsCompact E) :
    IsCompact (gt73ProdCMap k K '' Set.pi Set.univ (fun _ => E)) := by
  let _ : CompactSpace (gtDualInterval k) := isCompact_iff_compactSpace.mp (by unfold gtDualInterval; exact isCompact_Icc)
  apply (isCompact_univ_pi fun _ => hE).image
  unfold gt73ProdCMap
  apply continuous_finsetProd _
  intro j hj
  exact (ContinuousMap.continuous_precomp (gt73CompEval k K j)).comp (continuous_apply j)

theorem gt73Clip (k : ℕ) (u : ℝ) (h : u ∈ gtDualInterval k) : (gtClip k u : ℝ) = u := by
  change -gtDualRange k ≤ u ∧ u ≤ gtDualRange k at h
  change max (-gtDualRange k) (min u (gtDualRange k)) = u
  rw [min_eq_left h.2,max_eq_right h.1]

theorem gt73SmallAtomUnion (N : gtPrimeMod) (B : Setoid (gtMod N)) (w : gtMod N → ℝ)
    (hw : ∀ y, 0 ≤ w y) (β : ℝ) (hβ : 0 ≤ β) :
    let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y => w y * gtIndic N (gt72Atom B x) y) ≤ β}
    gtMeasurable N B Ω ∧ (gtAvg (gtMod N) fun y => w y * gtIndic N Ω y) ≤ gt72AtomCount B * β := by
  classical
  let U : Finset (Set (gtMod N)) := Finset.univ.image (gt72Atom B)
  let A : Finset (Set (gtMod N)) := U.filter (fun S => (gtAvg (gtMod N) fun y => w y * gtIndic N S y) ≤ β)
  let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y => w y * gtIndic N (gt72Atom B x) y) ≤ β}
  change gtMeasurable N B Ω ∧ _
  refine ⟨?_, ?_⟩
  · intro x y h
    change (gtAvg (gtMod N) fun z => w z * gtIndic N (gt72Atom B x) z) ≤ β ↔
      (gtAvg (gtMod N) fun z => w z * gtIndic N (gt72Atom B y) z) ≤ β
    rw [gt73Atom_eq h]
  · have hpoint (y : gtMod N) : w y * gtIndic N Ω y ≤ ∑ S ∈ A, w y * gtIndic N S y := by
      have hnn (S : Set (gtMod N)) : 0 ≤ w y * gtIndic N S y := mul_nonneg (hw y) (gt73IndicBounds N S y).1
      classical
      by_cases hy : y ∈ Ω
      · have hy' : gt72Atom B y ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, hy⟩
        have H := Finset.single_le_sum (fun S hS => hnn S) hy'
        have hb : y ∈ gt72Atom B y := B.iseqv.refl _
        change w y * (if y ∈ Ω then 1 else 0) ≤ _
        rw [ite_eq_left hy]
        have hc : gtIndic N (gt72Atom B y) y = 1 := ite_eq_left hb
        simpa only [hc] using H
      · change w y * (if y ∈ Ω then 1 else 0) ≤ _
        rw [ite_eq_right hy, mul_zero]
        exact Finset.sum_nonneg fun S _ => hnn S
    apply (gtAvg_mono hpoint).trans
    rw [gtAvg_sum]
    calc
      _ ≤ ∑ S ∈ A, β := Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2
      _ = (A.card : ℝ) * β := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)) hβ

def claim_28 : Prop :=
  ∀ (k K : ℕ), 3 ≤ k → 1 ≤ K → ∀ (C ε : ℝ), 0 < C → 0 < ε → ε < 1 →
    ∃ η₀ C' : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < C' ∧
      ∀ η : ℝ, 0 < η → η < η₀ →
        ∀ E : Set (ContinuousMap (gtDualInterval k) ℝ), IsCompact E →
        ∀ ν : gtWeights, gtPseudorandom ν k → ∀ᶠ N in gtPrimeLimit,
          ∀ (F : Fin K → gtMod N → ℝ), (∀ j x, |F j x| ≤ ν N x + 1) →
            ∀ (B : Fin K → Setoid (gtMod N)),
              (∀ j, gt72Spec N k ν C ε η E (fun x => gtClip k (gtDual N (k - 1) (F j) x)) (B j)) →
                let D := gt73Join B
                (∀ j x, |gtDual N (k - 1) (F j) x -
                  gtCondAvg N D (gtDual N (k - 1) (F j)) x| ≤ ε) ∧
                ∃ Ω : Set (gtMod N), gtMeasurable N D Ω ∧
                  (gtAvg (gtMod N) fun x => (ν N x + 1) * gtIndic N Ω x) ≤ C' * Real.sqrt η ∧
                  (∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N D (fun y => ν N y - 1) x| ≤ C' * Real.sqrt η)

theorem gt73MaybeEmptyCondBound (N : gtPrimeMod) (D : Setoid (gtMod N))
    (ν : gtMod N → ℝ) (η A C' : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A) (hC' : 2 ≤ C')
    (hcorr : ∀ x, |(gtAvg (gtMod N) fun y => (ν y - 1) * gtIndic N (gt72Atom D x) y)| ≤ A * η) :
    let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y =>
      (ν y + 1) * gtIndic N (gt72Atom D x) y) ≤ 2 * A * Real.sqrt η}
    ∀ x : gtMod N, |(1 - gtIndic N Ω x) * gtCondAvg N D (fun y => ν y - 1) x| ≤ C' * Real.sqrt η := by
  classical
  let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y =>
      (ν y + 1) * gtIndic N (gt72Atom D x) y) ≤ 2 * A * Real.sqrt η}
  change ∀ x : gtMod N, |(1 - gtIndic N Ω x) * gtCondAvg N D (fun y => ν y - 1) x| ≤ C' * Real.sqrt η
  intro x
  have hs0 : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hs1 : Real.sqrt η ≤ 1 := (Real.sqrt_le_one).2 hη1
  have hsq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
  have hηs : η ≤ Real.sqrt η := by
    calc
      η = Real.sqrt η * Real.sqrt η := hsq.symm
      _ ≤ Real.sqrt η := mul_le_of_le_one_right hs0.le hs1
  by_cases hx : x ∈ Ω
  · have H : gtIndic N Ω x = 1 := ite_eq_left hx
    rw [H, sub_self, zero_mul, abs_zero]
    positivity
  · have H : gtIndic N Ω x = 0 := ite_eq_right hx
    rw [H, sub_zero, one_mul, gt73CondAvgRatio]
    let r := gtAvg (gtMod N) (fun y => (ν y - 1) * gtIndic N (gt72Atom D x) y)
    let p := gtAvg (gtMod N) (fun y => gtIndic N (gt72Atom D x) y)
    change |r / p| ≤ C' * Real.sqrt η
    have hm : 2 * A * Real.sqrt η < (gtAvg (gtMod N) fun y => (ν y + 1) * gtIndic N (gt72Atom D x) y) := lt_of_not_ge hx
    have hmass : (gtAvg (gtMod N) fun y => (ν y + 1) * gtIndic N (gt72Atom D x) y) = r + 2*p := by
      have hpw (y : gtMod N) : (ν y + 1)*gtIndic N (gt72Atom D x) y =
          (ν y - 1)*gtIndic N (gt72Atom D x) y + 2*gtIndic N (gt72Atom D x) y := by ring
      simp only [hpw]
      rw [gtAvg_add, gtAvg_mul]
    rw [hmass] at hm
    have hbound : |r| ≤ A * η := hcorr x
    have hrs : r ≤ A * Real.sqrt η :=
      (le_abs_self r).trans (hbound.trans (mul_le_mul_of_nonneg_left hηs hA.le))
    have hp : A * Real.sqrt η / 2 ≤ p := by linarith
    have hp0 : 0 < p := (by positivity : 0 < A * Real.sqrt η / 2).trans_le hp
    rw [abs_div, abs_of_pos hp0]
    apply (div_le_iff₀ hp0).2
    calc
      _ ≤ A * η := hbound
      _ = A * (Real.sqrt η * Real.sqrt η) := congrArg (fun t => A*t) hsq.symm
      _ = (2 * Real.sqrt η) * (A * Real.sqrt η / 2) := by ring
      _ ≤ (2 * Real.sqrt η) * p := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hs0.le) hp0.le

set_option maxHeartbeats 1300000 in
theorem gt73_of_uniform_dual_tests (h62 : claim_19) : claim_28 := by
  classical
  intro k K hk hK C ε hC hε hε1
  let A := 1 + (K : ℝ) * C
  let U := (C / ε)^K
  let C' := 2 + U*(2*A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC' : 2 ≤ C' := by dsimp [C']; have H := mul_nonneg hU (by positivity : 0 ≤ 2*A); linarith
  refine ⟨1 / 2, C', by norm_num, le_rfl, by linarith, ?_⟩
  intro η hη hη0 E hE ν hν
  let E' := gt73ProdCMap k K '' Set.pi Set.univ (fun _ => E)
  have hE' : IsCompact E' := gt73ProdCompact k K E hE
  have hev := (h62 k K hk hK ν hν).2 E' hE' η hη
  filter_upwards [hev] with N hN
  intro F hF B hB
  obtain ⟨hRange, hTest⟩ := hN F hF
  let D := gt73Join B
  let H (j : Fin K) (x : gtMod N) := gtDual N (k - 1) (F j) x
  let G (j : Fin K) (x : gtMod N) := gtClip k (H j x)
  let w (x : gtMod N) := ν N x + 1
  have hw (x : gtMod N) : 0 ≤ w x := by dsimp [w]; linarith [hν.1.1 N x]
  have hG (j : Fin K) (x : gtMod N) : (G j x : ℝ) = H j x := gt73Clip k _ (hRange j x)
  have hnear (j : Fin K) (x : gtMod N) : |H j x - gtCondAvg N D (H j) x| ≤ ε := by
    have hDj : gt72Join D (B j) = D := by
      apply Setoid.ext
      intro y z
      change (D.r y z ∧ (B j).r y z) ↔ D.r y z
      exact ⟨And.left, fun h => ⟨h,h j⟩⟩
    have HH := (hB j).1 D x
    change |(G j x : ℝ) - gtCondAvg N (gt72Join D (B j)) (fun y => (G j y : ℝ)) x| ≤ ε at HH
    simpa only [hDj,hG] using HH
  have hcount : (gt72AtomCount D : ℝ) ≤ U := by
    have HH := gt73AtomCountJoin B
    have HH' : (gt72AtomCount D : ℝ) ≤ ∏ j, (gt72AtomCount (B j) : ℝ) := by exact_mod_cast HH
    apply HH'.trans
    calc
      _ ≤ ∏ _j : Fin K, C / ε := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => (hB j).2.1)
      _ = U := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, U]
  have hCorr (x : gtMod N) :
      |(gtAvg (gtMod N) fun y => (ν N y - 1)*gtIndic N (gt72Atom D x) y)| ≤ A * η := by
    have hspec (j : Fin K) := (hB j).2.2 x
    choose ψ hψ using hspec
    let Ψ := gt73ProdCMap k K ψ
    have hmem : Ψ ∈ E' := ⟨ψ, fun j _ => (hψ j).1, rfl⟩
    let p (y : gtMod N) := Ψ (fun j => G j y)
    let a (y : gtMod N) := gtIndic N (gt72Atom D x) y
    have htest : |(gtAvg (gtMod N) fun y => (ν N y - 1)*p y)| < η := hTest Ψ hmem
    have hpoint (y : gtMod N) : |a y-p y| * w y ≤
        ∑ j, |gtIndic N (gt72Atom (B j) x) y - ψ j (G j y)| * w y := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hw y)
      dsimp [a,p]
      rw [gt73IndicJoin, gt73ProdCMap_apply]
      exact gt73ProdApprox _ _ _ (fun j => gt73IndicBounds N _ y) (fun j => (hψ j).2.1 (G j y))
    have herr : (gtAvg (gtMod N) fun y => |a y-p y| * w y) ≤ (K : ℝ) * (C*η) := by
      apply (gtAvg_mono hpoint).trans
      rw [gtAvg_sum]
      calc
        _ ≤ ∑ _j : Fin K, C*η := Finset.sum_le_sum fun j _ => (hψ j).2.2
        _ = _ := by simp [nsmul_eq_mul]
    have hres : |(gtAvg (gtMod N) fun y => (ν N y - 1)*(a y-p y))| ≤ (K : ℝ) * (C*η) := by
      apply (gt73AbsAvg _).trans
      apply (gtAvg_mono ?_).trans herr
      intro y
      rw [abs_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      dsimp [w]
      exact abs_le.2 ⟨by linarith [hν.1.1 N y], by linarith⟩
    have Hsum (y : gtMod N) : (ν N y - 1)*a y = (ν N y-1)*(a y - p y)+(ν N y-1)*p y := by ring
    change |(gtAvg (gtMod N) fun y => (ν N y - 1)*a y)| ≤ _
    simp only [Hsum]
    rw [gtAvg_add]
    apply (abs_add_le _ _).trans ((add_le_add hres htest.le).trans ?_)
    dsimp [A]
    ring_nf
    exact le_rfl
  let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y => w y * gtIndic N (gt72Atom D x) y) ≤ 2*A*Real.sqrt η}
  obtain ⟨hMeas,hMass⟩ := gt73SmallAtomUnion N D w hw (2*A*Real.sqrt η) (by positivity)
  have hη1 : η ≤ 1 := by linarith
  refine ⟨hnear, Ω, hMeas, ?_, gt73MaybeEmptyCondBound N D (ν N) η A C' hη hη1 hA hC' hCorr⟩
  refine hMass.trans ((mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_)
  dsimp [C']
  nlinarith [Real.sqrt_nonneg η]

theorem gtLF_int_matrix {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {ν : gtWeights} {M T L : ℕ} (hν : gtLF ν M T L)
    (hm : Fintype.card I ≤ M) (ht : Fintype.card J ≤ T) (a : I → J → ℤ)
    (hB : ∀ i j, (a i j).natAbs ≤ L) (hL : 1 ≤ L) (hN : ∀ i, ∃ j, a i j ≠ 0)
    (hI : ∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (a i j : ℚ) ≠ q * (a i' j : ℚ)) :
    Tendsto (fun N => gtAvg (J → gtMod N) (fun x => ∏ i, ν N (∑ j, (a i j : gtMod N) * x j)))
      gtPrimeLimit (nhds 1) := by
  classical
  let ei : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let ej : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let b : Fin (Fintype.card I) → Fin (Fintype.card J) → ℚ := fun i j => a (ei i) (ej j)
  have hb (i) (j) : (b i j).num.natAbs ≤ L ∧ (b i j).den ≤ L := by
    simpa [b] using And.intro (hB (ei i) (ej j)) hL
  have hn (i) : ∃ j, b i j ≠ 0 := by
    obtain ⟨j, hj⟩ := hN (ei i)
    refine ⟨ej.symm j, ?_⟩
    simpa [b] using hj
  have hi (i i') (h : i ≠ i') (q : ℚ) : ∃ j, b i j ≠ q * b i' j := by
    obtain ⟨j, hj⟩ := hI (ei i) (ei i') (fun e => h (ei.injective e)) q
    exact ⟨ej.symm j, by simpa [b] using hj⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hν _ _ hm ht b hb hn hi ε hε] with N h
  have H := h.2 (fun _ => 0)
  let E : (J → gtMod N) ≃ (Fin (Fintype.card J) → gtMod N) :=
    { toFun := fun x j => x (ej j)
      invFun := fun x j => x (ej.symm j)
      left_inv := by intro x; funext j; simp
      right_inv := by intro x; funext j; simp }
  have hReindex : (gtAvg (Fin (Fintype.card J) → gtMod N) fun x =>
      ∏ i, ν N ((∑ j, (((b i j).num : gtMod N) / ((b i j).den : gtMod N))*x j))) =
      gtAvg (J → gtMod N) (fun x => ∏ i, ν N (∑ j, (a i j : gtMod N) * x j)) := by
    rw [← gtAvg_equiv E]
    apply congrArg (gtAvg (J → gtMod N))
    funext x
    simp only [b, Rat.num_intCast, Rat.den_intCast, Nat.cast_one, div_one, E, Equiv.coe_fn_mk]
    rw [← ei.prod_comp (fun i : I => ν N (∑ j, (a i j : gtMod N) * x j))]
    apply Finset.prod_congr rfl
    intro i _
    rw [ej.sum_comp (fun j : J => (a (ei i) j : gtMod N) * x j)]
  simpa only [add_zero, hReindex, Real.dist_eq] using H

abbrev gt55Row (d q : ℕ) :=
  (Fin d → Bool) ⊕ (Fin q × ((i : Fin d) × {ω : Fin d → Bool // ω i = false}))

abbrev gt55Var (d q : ℕ) := Option (Fin d ⊕ Fin q)

def gt55Matrix {d q : ℕ} (c : Fin d → ℤ) : gt55Row d q → gt55Var d q → ℤ
  | _, none => 1
  | Sum.inl ω, some (Sum.inl j) => if ω j then c j else 0
  | Sum.inl _, some (Sum.inr _) => 0
  | Sum.inr (_, ⟨i, ω⟩), some (Sum.inl j) => if ω.val j then c j - c i else 0
  | Sum.inr (r, ⟨i, _⟩), some (Sum.inr r') => if r = r' then c i else 0

theorem gt55Bool_eq {a b : Bool} {z : ℤ} (hz : z ≠ 0)
    (h : (if a then z else 0) = (if b then z else 0)) : a = b := by
  cases a <;> cases b <;> simp [hz, Ne.symm hz] at h ⊢

theorem gt55Matrix_injective {d q : ℕ} (c : Fin d → ℤ) (hc : Function.Injective c)
    (hc0 : ∀ i, c i ≠ 0) : Function.Injective (gt55Matrix (q:=q) c) := by
  intro i j h
  rcases i with ω | ⟨r, l, ω⟩
  · rcases j with ω' | ⟨r', l', ω'⟩
    · congr 1
      funext z
      exact gt55Bool_eq (hc0 z) (congrFun h (some (Sum.inl z)))
    · have H := congrFun h (some (Sum.inr r'))
      simp [gt55Matrix, Ne.symm (hc0 l')] at H
  · rcases j with ω' | ⟨r', l', ω'⟩
    · have H := congrFun h (some (Sum.inr r))
      simp [gt55Matrix, hc0 l] at H
    · have H := congrFun h (some (Sum.inr r))
      by_cases hr : r' = r
      · subst r'
        have hl : c l = c l' := by simpa [gt55Matrix] using H
        have el := hc hl
        subst l'
        have E : ω = ω' := by
          apply Subtype.ext
          funext j
          by_cases hj : j = l
          · subst j
            rw [ω.property, ω'.property]
          · exact gt55Bool_eq (sub_ne_zero.mpr fun e => hj (hc e)) (congrFun h (some (Sum.inl j)))
        subst ω'
        rfl
      · simp [gt55Matrix, hr, hc0 l] at H

theorem gt55Matrix_norm {d q : ℕ} (c : Fin d → ℤ) (B : ℕ) (hB : 1 ≤ B)
    (hc : ∀ i, (c i).natAbs ≤ B) (hD : ∀ i j, (c i - c j).natAbs ≤ B) :
    ∀ i j, (gt55Matrix (q:=q) c i j).natAbs ≤ B := by
  intro i j
  cases j with
  | none => exact hB
  | some j =>
    rcases i with ω | ⟨r, l, ω⟩ <;> cases j <;> simp only [gt55Matrix]
    · split
      · exact hc _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
    · split
      · exact hD _ _
      · exact Nat.zero_le _
    · split
      · exact hc _
      · exact Nat.zero_le _

theorem gt55Matrix_primitive {d q : ℕ} (c : Fin d → ℤ) (hc : Function.Injective c)
    (hc0 : ∀ i, c i ≠ 0) :
    ∀ i i' : gt55Row d q, i ≠ i' → ∀ r : ℚ, ∃ j : gt55Var d q,
      (gt55Matrix c i j : ℚ) ≠ r * (gt55Matrix c i' j : ℚ) := by
  intro i i' h r
  by_contra! hh
  have h₁ : r = 1 := by
    have H := hh none
    change ((1 : ℤ) : ℚ) = r * ((1 : ℤ) : ℚ) at H
    simpa only [Int.cast_one, mul_one] using H.symm
  apply h
  apply gt55Matrix_injective c hc hc0
  funext j
  have H := hh j
  rw [h₁, one_mul] at H
  exact_mod_cast H

theorem gt55Card_slice {d : ℕ} (i : Fin d) : Fintype.card {ω : Fin d → Bool // ω i = false} = 2^(d-1) := by
  classical
  let E : {ω : Fin d → Bool // ω i = false} ≃ ({j : Fin d // j ≠ i} → Bool) := {
    toFun ω j := ω.val j.val
    invFun w := ⟨(Equiv.funSplitAt i Bool).symm (false,w), by
      have H := congrArg Prod.fst ((Equiv.funSplitAt i Bool).apply_symm_apply (false,w))
      exact H⟩
    left_inv ω := by
      apply Subtype.ext
      apply (Equiv.funSplitAt i Bool).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext ω.property.symm rfl
    right_inv w := by
      have H := congrArg Prod.snd ((Equiv.funSplitAt i Bool).apply_symm_apply (false,w))
      exact H }
  let E' : {j : Fin d // j = i} ≃ Unit := {
    toFun _ := ()
    invFun _ := ⟨i, rfl⟩
    left_inv x := Subtype.ext x.property.symm
    right_inv _ := rfl }
  have h := Fintype.card_congr E'
  rw [Fintype.card_unit] at h
  have h' : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    rw [Fintype.card_subtype_compl (fun j : Fin d => j = i), Fintype.card_fin, h]
  rw [Fintype.card_congr E, Fintype.card_fun, Fintype.card_bool, h']

theorem gt55Card_rows (d q : ℕ) : Fintype.card (gt55Row d q) = 2^d + q * (d * 2^(d-1)) := by
  simp [gt55Row, Fintype.card_sigma, gt55Card_slice]

theorem gt55Card_variables (d q : ℕ) : Fintype.card (gt55Var d q) = 1 + d + q := by
  simp [gt55Var]
  omega

theorem gt55_reindexed_moment_limit (d q : ℕ) (hd : 2 ≤ d) (hq : q ≤ 2)
    (c : Fin d → ℤ) (hc : Function.Injective c) (hc0 : ∀ i, c i ≠ 0)
    (hB : ∀ i, (c i).natAbs ≤ d+1) (hD : ∀ i j, (c i-c j).natAbs ≤ d+1)
    (ν : gtWeights) (hν : gtPseudorandom ν (d+1)) :
    Tendsto (fun N => gtAvg (gt55Var d q → gtMod N) (fun x =>
      ∏ i : gt55Row d q, ν N (∑ j, (gt55Matrix c i j : gtMod N) * x j))) gtPrimeLimit (nhds 1) := by
  classical
  have hVar : Fintype.card (gt55Var d q) ≤ 3*(d+1)-4 := by rw [gt55Card_variables]; omega
  have hRow : Fintype.card (gt55Row d q) ≤ (d+1) * 2 ^ (d+1-1) := by
    rw [gt55Card_rows, Nat.add_sub_cancel]
    have E : 2^d = 2^(d-1) * 2 := by rw [← pow_succ]; congr 1; omega
    have H := Nat.mul_le_mul_right (d * 2^(d-1)) hq
    calc
      _ ≤ 2^d + 2 * (d * 2^(d-1)) := Nat.add_le_add_left H _
      _ = _ := by rw [E]; ring
  exact gtLF_int_matrix hν.2.1 hRow hVar (gt55Matrix c) (gt55Matrix_norm c _ (by omega) hB hD)
    (by omega) (fun i => ⟨none, by simp [gt55Matrix]⟩) (gt55Matrix_primitive c hc hc0)

theorem gtAvg_affine_uniform (N : gtPrimeMod) {t : ℕ} (a : Fin t → gtMod N) (c : gtMod N)
    (j : Fin t) (hj : a j ≠ 0) (f : gtMod N → ℝ) :
    (gtAvg (Fin t → gtMod N) fun x => f (gtLin a x + c)) = gtAvg (gtMod N) f := by
  classical
  let θ := fun x : Fin t → gtMod N => gtLin a x + c
  let fix := fun y : Fin t → gtMod N => Function.update y j (y j + (y j - θ y) / a j)
  have hfix (y : Fin t → gtMod N) : θ (fix y) = y j := by
    dsimp only [θ, fix]
    rw [gtLin_update]
    field_simp
    ring
  let E : (Fin t → gtMod N) ≃ (Fin t → gtMod N) := {
    toFun x := Function.update x j (θ x)
    invFun := fix
    left_inv x := by
      have H : θ (Function.update x j (θ x)) = θ x + a j * (θ x - x j) := by
        dsimp only [θ]
        rw [gtLin_update]
        ring
      funext i
      by_cases hi : i = j
      · subst i
        dsimp [fix]
        rw [Function.update_self, Function.update_self, H]
        field_simp
        ring
      · simp [fix, Function.update_of_ne hi]
    right_inv y := by
      funext i
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self] using hfix y
      · simp [fix, Function.update_of_ne hi] }
  have hEq := gtAvg_equiv E (fun y => f (y j))
  simp only [E, Equiv.coe_fn_mk, Function.update_self] at hEq
  rw [hEq, ← gtAvg_equiv (Equiv.funSplitAt j (gtMod N)).symm]
  have hf (z : gtMod N × ({i : Fin t // i ≠ j} → gtMod N)) :
      f ((Equiv.funSplitAt j (gtMod N)).symm z j) = f z.1 := by
    exact congrArg f (congrArg Prod.fst ((Equiv.funSplitAt j (gtMod N)).apply_symm_apply z))
  simp only [hf]
  rw [gtAvg_prod (fun z : gtMod N × ({i : Fin t // i ≠ j} → gtMod N) => f z.1)]
  simp only [gtAvg_const]

theorem gtAvg_pow_family {α : Type} [Fintype α] (f : α → ℝ) (d : ℕ) :
    (gtAvg (Fin d → α) fun x => ∏ i, f (x i)) = (gtAvg α f)^d := by
  classical
  induction d with
  | zero => simp [gtAvg_const]
  | succ d ih =>
    rw [← gtAvg_equiv (gtConsEquiv α d)]
    have hf (z : α × (Fin d → α)) : (∏ i, f (gtConsEquiv α d z i)) = f z.1 * ∏ j, f (z.2 j) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [hf]
    rw [gtAvg_prod (fun z : α × (Fin d → α) => f z.1 * ∏ j, f (z.2 j))]
    simp_rw [gtAvg_mul, ih, mul_comm (f _) ((gtAvg α f)^d)]
    rw [gtAvg_mul, pow_succ]

theorem gt55Fibre_eq {d : ℕ} (N : gtPrimeMod) (c : Fin (d+1) → ℤ)
    (x : gtMod N) (y : Fin d → gtMod N) (ω : Fin (d+1) → Bool) (h : Fin (d+1) → gtMod N)
    (i : Fin (d+1)) (hc : ∀ j, (c j : gtMod N) ≠ 0) :
    (∑ j, (1 - (c i : gtMod N) / (c j : gtMod N)) *
        (gtCubeFibre N (d:=d+1) x y j + if ω j then (c j : gtMod N) * h j else 0)) =
      x + (c i : gtMod N) * (-(∑ j, gtCubeFibre N (d:=d+1) x y j / (c j : gtMod N))) +
        ∑ j, if ω j then ((c j : gtMod N) - (c i : gtMod N)) * h j else 0 := by
  have hSplit (j : Fin (d+1)) :
      (1 - (c i : gtMod N) / (c j : gtMod N)) *
        (gtCubeFibre N (d:=d+1) x y j + if ω j then (c j : gtMod N) * h j else 0) =
        gtCubeFibre N (d:=d+1) x y j - (c i : gtMod N) * (gtCubeFibre N (d:=d+1) x y j / (c j : gtMod N)) +
          if ω j then ((c j : gtMod N) - (c i : gtMod N)) * h j else 0 := by
    split <;> (field_simp [hc j] <;> ring)
  simp_rw [hSplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hy : ∑ j : Fin (d+1), gtCubeFibre N (d:=d+1) x y j = x := by
    rw [Fin.sum_univ_castSucc]
    have hp (j : Fin d) : gtCubeFibre N (d:=d+1) x y j.castSucc = y j := by
      simp [gtCubeFibre, show j.val < d from j.isLt]
    have hq : gtCubeFibre N (d:=d+1) x y (Fin.last d) = x - ∑ j, y j := by simp [gtCubeFibre]
    simp only [hp, hq]
    ring
  rw [hy]
  ring

theorem gt55Fibre_uniform {d : ℕ} (N : gtPrimeMod) (hd : 0 < d) (c : Fin (d+1) → ℤ)
    (hc : Function.Injective fun j => (c j : gtMod N)) (x : gtMod N) (f : gtMod N → ℝ) :
    (gtAvg (Fin d → gtMod N) (fun y => f (-(∑ j, gtCubeFibre N (d:=d+1) x y j / (c j : gtMod N))))) =
      gtAvg (gtMod N) f := by
  let l : Fin (d+1) := Fin.last d
  let a : Fin d → gtMod N := fun j => (c l : gtMod N)⁻¹ - (c j.castSucc : gtMod N)⁻¹
  let C := -(x / (c l : gtMod N))
  let i : Fin d := ⟨0, hd⟩
  have hi : i.castSucc ≠ l := Fin.castSucc_ne_last i
  have ha : a i ≠ 0 := sub_ne_zero.mpr fun h => hi ((hc (inv_injective h)).symm)
  have h (y : Fin d → gtMod N) : -(∑ j, gtCubeFibre N (d:=d+1) x y j / (c j : gtMod N)) = gtLin a y + C := by
    rw [Fin.sum_univ_castSucc]
    have hp (j : Fin d) : gtCubeFibre N (d:=d+1) x y j.castSucc = y j := by
      simp [gtCubeFibre, show j.val < d from j.isLt]
    have hq : gtCubeFibre N (d:=d+1) x y (Fin.last d) = x - ∑ j, y j := by simp [gtCubeFibre]
    simp only [hp, hq, gtLin, a, C, l, sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv]
    simp_rw [mul_comm ((c (Fin.last d) : gtMod N)⁻¹) (y _),
      mul_comm ((c (Fin.castSucc _) : gtMod N)⁻¹) (y _)]
    rw [← Finset.sum_mul]
    ring
  simp only [h]
  exact gtAvg_affine_uniform N a C i ha f

theorem gt55Weight_shear {d : ℕ} (N : gtPrimeMod) (hd : 0 < d) (c : Fin (d+1) → ℤ)
    (hc : Function.Injective fun j => (c j : gtMod N)) (hc0 : ∀ j, (c j : gtMod N) ≠ 0)
    (ν : gtMod N → ℝ) (x : gtMod N) (h : Fin (d+1) → gtMod N) :
    gtCubeWeight N c ν x (fun j => (c j : gtMod N) * h j) =
      gtAvg (gtMod N) (fun r => ∏ i : Fin (d+1),
        ∏ ω ∈ (Finset.univ : Finset (Fin (d+1) → Bool)).filter (fun ω => ω i = false),
          ν (x + (c i : gtMod N) * r + ∑ j, if ω j then ((c j : gtMod N) - (c i : gtMod N)) * h j else 0)) := by
  unfold gtCubeWeight
  simp only [gt55Fibre_eq N c x _ _ h _ hc0]
  exact gt55Fibre_uniform N hd c hc x (fun r => ∏ i : Fin (d+1),
    ∏ ω ∈ (Finset.univ : Finset (Fin (d+1) → Bool)).filter (fun ω => ω i = false),
      ν (x + (c i : gtMod N) * r + ∑ j, if ω j then ((c j : gtMod N) - (c i : gtMod N)) * h j else 0))

noncomputable def gt55Moment (N : gtPrimeMod) {d : ℕ} (c : Fin d → ℤ) (ν : gtMod N → ℝ) (q : ℕ) : ℝ :=
  gtAvg (gtMod N × (Fin d → gtMod N)) fun xh =>
    gtCubeWeight N c ν xh.1 xh.2 ^ q * ∏ ω : Fin d → Bool, ν (gtCubePoint N xh.1 xh.2 ω)

def gt55Inputs (F : Type) (d q : ℕ) : ((F × (Fin d → F)) × (Fin q → F)) ≃ (gt55Var d q → F) where
  toFun z j := match j with
    | none => z.1.1
    | some (Sum.inl i) => z.1.2 i
    | some (Sum.inr r) => z.2 r
  invFun z := ((z none, fun i => z (some (Sum.inl i))), fun r => z (some (Sum.inr r)))
  left_inv _ := rfl
  right_inv z := by funext j; rcases j with _ | (_ | _) <;> rfl

noncomputable def gt55Cube (N : gtPrimeMod) {d : ℕ} (c : Fin d → ℤ) (ν : gtMod N → ℝ)
    (xh : gtMod N × (Fin d → gtMod N)) : ℝ :=
  ∏ ω : Fin d → Bool, ν (gtCubePoint N xh.1 (fun j => (c j : gtMod N) * xh.2 j) ω)

noncomputable def gt55Block (N : gtPrimeMod) {d : ℕ} (c : Fin d → ℤ) (ν : gtMod N → ℝ)
    (xh : gtMod N × (Fin d → gtMod N)) (r : gtMod N) : ℝ :=
  ∏ i : Fin d, ∏ ω : {ω : Fin d → Bool // ω i = false},
    ν (xh.1 + (c i : gtMod N) * r + ∑ j, if ω.val j then ((c j : gtMod N) - (c i : gtMod N)) * xh.2 j else 0)

theorem gt55Filter_prod {d : ℕ} (i : Fin d) (f : (Fin d → Bool) → ℝ) :
    (∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).filter (fun ω => ω i = false), f ω) =
      ∏ ω : {ω : Fin d → Bool // ω i = false}, f ω.val := by
  classical
  let T := (Finset.univ : Finset (Fin d → Bool)).filter (fun ω => ω i = false)
  let E : ↥T ≃ {ω : Fin d → Bool // ω i = false} := {
    toFun ω := ⟨ω.val, (Finset.mem_filter.mp ω.property).2⟩
    invFun ω := ⟨ω.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← Finset.prod_coe_sort T f]
  exact E.prod_comp (fun ω => f ω.val)

theorem gt55Linear_terms (N : gtPrimeMod) {d q : ℕ} (c : Fin d → ℤ)
    (z : (gtMod N × (Fin d → gtMod N)) × (Fin q → gtMod N)) (i : gt55Row d q) :
    (∑ j, (gt55Matrix c i j : gtMod N) * gt55Inputs (gtMod N) d q z j) =
      match i with
      | Sum.inl ω => gtCubePoint N z.1.1 (fun j => (c j : gtMod N) * z.1.2 j) ω
      | Sum.inr (r, ⟨l, ω⟩) => z.1.1 + (c l : gtMod N) * z.2 r +
        ∑ j, if ω.val j then ((c j : gtMod N) - (c l : gtMod N)) * z.1.2 j else 0 := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  rcases i with ω | ⟨r,l,ω⟩
  · simp only [gt55Matrix, gt55Inputs, Equiv.coe_fn_mk, Int.cast_zero, zero_mul, Finset.sum_const_zero,
      Int.cast_one, one_mul, add_zero, gtCubePoint]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  · simp only [gt55Matrix, gt55Inputs, Equiv.coe_fn_mk, Int.cast_one, one_mul]
    have hh (j : Fin d) : ((if ω.val j then c j - c l else 0 : ℤ) : gtMod N) * z.1.2 j =
        (if ω.val j then ((c j : gtMod N) - (c l : gtMod N)) * z.1.2 j else 0) := by
      split <;> simp_all
    simp only [hh]
    rw [gtSum_one_support _ r (fun i hi => by simp [Ne.symm hi])]
    simp only [ite_true]
    ring

theorem gt55Rows_prod (N : gtPrimeMod) {d q : ℕ} (c : Fin d → ℤ) (ν : gtMod N → ℝ)
    (z : (gtMod N × (Fin d → gtMod N)) × (Fin q → gtMod N)) :
    (∏ i : gt55Row d q, ν (∑ j, (gt55Matrix c i j : gtMod N) * gt55Inputs (gtMod N) d q z j)) =
      gt55Cube N c ν z.1 * ∏ r, gt55Block N c ν z.1 (z.2 r) := by
  classical
  simp only [gt55Linear_terms, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sigma, gt55Cube, gt55Block]

theorem gt55Moment_identity {d q : ℕ} (N : gtPrimeMod) (hd : 0 < d) (c : Fin (d+1) → ℤ)
    (hc : Function.Injective fun j => (c j : gtMod N)) (hc0 : ∀ j, (c j : gtMod N) ≠ 0)
    (ν : gtMod N → ℝ) : gt55Moment N c ν q =
      gtAvg (gt55Var (d+1) q → gtMod N) (fun z =>
        ∏ i : gt55Row (d+1) q, ν (∑ j, (gt55Matrix c i j : gtMod N) * z j)) := by
  classical
  let X := gtMod N × (Fin (d+1) → gtMod N)
  let S : X ≃ X := {
    toFun x := (x.1, fun j => (c j : gtMod N) * x.2 j)
    invFun x := (x.1, fun j => x.2 j / (c j : gtMod N))
    left_inv x := by
      apply Prod.ext
      · rfl
      · funext j
        change ((c j : gtMod N) * x.2 j) / (c j : gtMod N) = x.2 j
        field_simp [hc0 j]
    right_inv x := by
      apply Prod.ext
      · rfl
      · funext j
        change (c j : gtMod N) * (x.2 j / (c j : gtMod N)) = x.2 j
        field_simp [hc0 j] }
  have hW (xh : X) : gtCubeWeight N c ν (S xh).1 (S xh).2 =
      gtAvg (gtMod N) (gt55Block N c ν xh) := by
    dsimp [S]
    rw [gt55Weight_shear N hd c hc hc0]
    simp only [gt55Filter_prod]
    rfl
  have hM := gtAvg_equiv S (fun xh => gtCubeWeight N c ν xh.1 xh.2 ^ q *
    ∏ ω : Fin (d+1) → Bool, ν (gtCubePoint N xh.1 xh.2 ω))
  rw [gt55Moment, ← hM]
  simp only [hW]
  let E := gt55Inputs (gtMod N) (d+1) q
  have hE := gtAvg_equiv E (fun z => ∏ i : gt55Row (d+1) q, ν (∑ j, (gt55Matrix c i j : gtMod N) * z j))
  rw [← hE]
  simp only [E, gt55Rows_prod]
  rw [gtAvg_prod (fun z : X × (Fin q → gtMod N) => gt55Cube N c ν z.1 * ∏ r, gt55Block N c ν z.1 (z.2 r))]
  simp only [gtAvg_mul, gtAvg_pow_family]
  apply congrArg (gtAvg X)
  funext xh
  simp [S, gt55Cube, mul_comm]

theorem gt55Moment_limit (d q : ℕ) (hd : 2 ≤ d) (hq : q ≤ 2)
    (c : Fin d → ℤ) (hc : Function.Injective c) (hc0 : ∀ i, c i ≠ 0)
    (hB : ∀ i, (c i).natAbs ≤ d+1) (hD : ∀ i j, (c i-c j).natAbs ≤ d+1)
    (ν : gtWeights) (hν : gtPseudorandom ν (d+1)) :
    Tendsto (fun N => gt55Moment N c (ν N) q) gtPrimeLimit (nhds 1) := by
  have hT := gt55_reindexed_moment_limit d q hd hq c hc hc0 hB hD ν hν
  refine hT.congr' ?_
  have hLarge : ∀ᶠ N in gtPrimeLimit, d+1 < N.val := (gtEventuallyPrime _).2 ⟨d+2, fun N hN => by omega⟩
  filter_upwards [hLarge] with N hN
  have hs (n : ℤ) (hn : n.natAbs ≤ d+1) : |(n : ℝ)| < N.val := by
    have H : n.natAbs < N.val := hn.trans_lt hN
    have H' : (n.natAbs : ℝ) < N.val := by exact_mod_cast H
    rw [Nat.cast_natAbs] at H'
    exact_mod_cast H'
  have h0 (i : Fin d) : (c i : gtMod N) ≠ 0 := gtSmall_int_cast_ne_zero N _ (hc0 i) (hs _ (hB i))
  have hi : Function.Injective fun i => (c i : gtMod N) := by
    intro i j h
    by_contra hne
    apply gtSmall_int_cast_ne_zero N _ (sub_ne_zero.mpr (fun e => hne (hc e))) (hs _ (hD i j))
    push_cast
    exact sub_eq_zero.mpr h
  cases d with
  | zero => omega
  | succ e => exact (gt55Moment_identity N (by omega) c hi h0 (ν N)).symm

theorem gt55CoeffBounds (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ)
    (h : gtCoefficients k c) (h0 : c ⟨0, by omega⟩ = 0) :
    let a := fun i : Fin (k-1) => c ⟨i.val+1, by omega⟩
    Function.Injective a ∧ (∀ i, a i ≠ 0) ∧
      (∀ i, (a i).natAbs ≤ k) ∧ (∀ i j, (a i - a j).natAbs ≤ k) := by
  obtain ⟨s, hs, hs', σ, hσ⟩ := h
  let a := fun i : Fin (k-1) => c ⟨i.val+1, by omega⟩
  have hinj : Function.Injective c := by
    intro i j H
    rw [hσ i, hσ j] at H
    apply σ.injective
    apply Fin.ext
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j H
    have hh := congrArg Fin.val (hinj H)
    exact Fin.ext (by simpa only [Fin.val_mk, Nat.add_right_cancel_iff] using hh)
  · intro i H
    rw [← h0] at H
    have hh := congrArg Fin.val (hinj H)
    simp at hh
  · intro i
    let j : Fin k := ⟨i.val+1, by omega⟩
    have H := (σ j).isLt
    change (c j).natAbs ≤ k
    rw [hσ j]
    omega
  · intro i j
    let i' : Fin k := ⟨i.val+1, by omega⟩
    let j' : Fin k := ⟨j.val+1, by omega⟩
    have H := (σ i').isLt
    have H' := (σ j').isLt
    change (c i' - c j').natAbs ≤ k
    rw [hσ i', hσ j']
    omega

theorem prove_claim_24 : claim_24 := by
  intro k hk ν hν c hC h0 n hn
  let d := k-1
  let a := fun i : Fin d => c ⟨i.val+1, by dsimp [d] at *; omega⟩
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdk : d+1=k := by dsimp [d]; omega
  have hν' : gtPseudorandom ν (d+1) := by simpa only [hdk] using hν
  obtain ⟨ha, ha0, haB, haD⟩ := gt55CoeffBounds k hk c hC h0
  have hB (i : Fin d) : (a i).natAbs ≤ d+1 := by rw [hdk]; exact haB i
  have hD (i j : Fin d) : (a i-a j).natAbs ≤ d+1 := by rw [hdk]; exact haD i j
  have hQ (q : ℕ) (hq : q ≤ 2) := gt55Moment_limit d q hd hq a ha ha0 hB hD ν hν'
  rcases hn with rfl | rfl
  · simpa [gt55Moment] using hQ 0 (by decide)
  · have hh := ((hQ 2 (by decide)).sub ((hQ 1 (by decide)).const_mul 2)).add (hQ 0 (by decide))
    have lim : (1 : ℝ) - 2 * 1 + 1 = (0 : ℝ)^2 := by norm_num
    rw [lim] at hh
    refine hh.congr' (Filter.Eventually.of_forall fun N => ?_)
    simp only [sq_abs]
    let U := fun xh : (gtMod N × (Fin d → gtMod N)) => ∏ ω : Fin d → Bool, ν N (gtCubePoint N xh.1 xh.2 ω)
    let f := fun xh : (gtMod N × (Fin d → gtMod N)) => gtCubeWeight N a (ν N) xh.1 xh.2
    have H (xh : gtMod N × (Fin d → gtMod N)) :
      (f xh - 1)^2 * U xh = f xh ^ 2 * U xh + (-2) * (f xh ^ 1 * U xh) + f xh ^ 0 * U xh := by ring
    change _ = gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh => (f xh - 1)^2 * U xh)
    simp only [H, gtAvg_add, gtAvg_mul, gt55Moment, f, U]
    ring

noncomputable def gt73CubeMass (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × (Fin d → gtMod N)) fun xh => ∏ ω : Fin d → Bool,
    f (gtCubePoint N xh.1 xh.2 ω)

theorem gt73AvgProd {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    gtAvg (α × β) f = gtAvg α (fun x => gtAvg β (fun y => f (x,y))) := by
  simp only [gtAvg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]
  rw [mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ)]

theorem gt73AvgSq {α : Type} [Fintype α] (f : α → ℝ) :
    (gtAvg (α × α) fun xy => f xy.1 * f xy.2) = gtAvg α f ^ 2 := by
  rw [gt73AvgProd]
  have h (x : α) : (gtAvg α fun y => f x * f y) = f x * gtAvg α f := gtAvg_mul f _
  simp only [h, pow_two]
  simpa only [mul_comm (gtAvg α f)] using gtAvg_mul f (gtAvg α f)

theorem gt73CubeSplit (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) (x : gtMod N)
    (h : Fin (d+1) → gtMod N) :
    (∏ ω : Fin (d+1) → Bool, f (gtCubePoint N x h ω)) =
      (∏ ω : Fin d → Bool, f (gtCubePoint N x (Fin.tail h) ω)) *
      (∏ ω : Fin d → Bool, f (gtCubePoint N (x+h 0) (Fin.tail h) ω)) := by
  classical
  let e : Bool × (Fin d → Bool) ≃ (Fin (d+1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun ω => (ω 0,Fin.tail ω)
      left_inv := by rintro ⟨b,ω⟩; simp
      right_inv := by intro ω; exact Fin.cons_self_tail ω }
  have hl (b : Bool) (ω : Fin d → Bool) :
      gtCubePoint N x h (Fin.cons b ω) = gtCubePoint N (x + if b then h 0 else 0) (Fin.tail h) ω := by
    unfold gtCubePoint
    rw [Fin.sum_univ_succ]
    simp only [Fin.tail, Fin.cons_zero, Fin.cons_succ]
    rw [add_assoc]
  rw [← e.prod_comp (fun ω => f (gtCubePoint N x h ω)), Fintype.prod_prod_type]
  simp [e, hl, mul_comm]

theorem gt73CubeMass_succ (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) :
    gt73CubeMass N (d+1) f = (gtAvg (Fin d → gtMod N) fun h =>
      (gtAvg (gtMod N) fun x => ∏ ω : Fin d → Bool, f (gtCubePoint N x h ω)) ^ 2) := by
  classical
  let F := gtMod N
  let H := Fin d → F
  let g (h : H) (x : F) := ∏ ω : Fin d → Bool, f (gtCubePoint N x h ω)
  let e : F × (Fin (d+1) → F) ≃ H × (F × F) :=
    { toFun := fun p => (Fin.tail p.2, p.1, p.1 + p.2 0)
      invFun := fun hxy => (hxy.2.1,Fin.cons (hxy.2.2 - hxy.2.1) hxy.1)
      left_inv := by rintro ⟨x,h⟩; simp [add_sub_cancel_left, Fin.cons_self_tail]
      right_inv := by rintro ⟨h,x,y⟩; simp }
  have hcomp (p : F × (Fin (d+1) → F)) :
      (∏ ω : Fin (d+1) → Bool, f (gtCubePoint N p.1 p.2 ω)) = g (e p).1 (e p).2.1 * g (e p).1 (e p).2.2 :=
    gt73CubeSplit N d f p.1 p.2
  unfold gt73CubeMass
  simp only [hcomp]
  rw [gtAvg_equiv e (fun hxy : H × (F × F) => g hxy.1 hxy.2.1 * g hxy.1 hxy.2.2), gt73AvgProd]
  have hh (h : H) : (gtAvg (F × F) fun xy => g h xy.1 * g h xy.2) = gtAvg F (g h)^2 := gt73AvgSq (g h)
  simp only [hh]
  rfl

theorem gt73GowersNonneg (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    0 ≤ gt73CubeMass N d f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [gt73CubeMass_succ]
  unfold gtAvg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem gt73CubeMass_scale (N : gtPrimeMod) (d : ℕ) (c : ℝ) (f : gtMod N → ℝ) :
    gt73CubeMass N d (fun x => c*f x) = c^(2^d : ℕ) * gt73CubeMass N d f := by
  classical
  unfold gt73CubeMass
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [gtAvg_mul]

theorem gt73Gowers_scale (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : 0 ≤ c) (f : gtMod N → ℝ) :
    gtGowers N d (fun x => c*f x) = c*gtGowers N d f := by
  change gt73CubeMass N d (fun x => c*f x) ^ (1/(2:ℝ)^d) = c * (gt73CubeMass N d f ^ (1/(2:ℝ)^d))
  rw [gt73CubeMass_scale, Real.mul_rpow (by positivity) (gt73GowersNonneg N d hd f)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  simp [div_eq_mul_inv]

theorem gt73AvgOneTerm {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : α) : f x / Fintype.card α ≤ gtAvg α f := by
  unfold gtAvg
  exact div_le_div_of_nonneg_right (Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)) (by positivity)

theorem gt73CubeMass_pointwise (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) (x : gtMod N) :
    ((|f x|^(2^d : ℕ) / (N.val : ℝ))^2) / (N.val : ℝ)^d ≤ gt73CubeMass N (d+1) f := by
  rw [gt73CubeMass_succ]
  let F := gtMod N
  let H := Fin d → F
  have hpow (y : F) : f y^(2^d : ℕ) = |f y|^(2^d : ℕ) := by
    have h0 : Even (2^d : ℕ) := even_two.pow_of_ne_zero (by omega)
    exact (h0.pow_abs _).symm
  have hcard : (Fintype.card F : ℝ) = N.val := by simp [F,gtMod,ZMod.card]
  have hn : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  have hX : |f x|^(2^d : ℕ) / (N.val : ℝ) ≤ gtAvg F (fun y => f y^(2^d : ℕ)) := by
    rw [← hcard, ← hpow]
    exact gt73AvgOneTerm (fun y => by rw [hpow]; positivity) x
  let P (h : H) := (gtAvg F fun y => ∏ ω : Fin d → Bool, f (gtCubePoint N y h ω)) ^ 2
  have hp0 : P (fun _ => 0) = (gtAvg F fun y => f y^(2^d : ℕ))^2 := by
    dsimp [P]
    simp [gtCubePoint, Finset.prod_const]
  have hcardH : (Fintype.card H : ℝ) = (N.val : ℝ)^d := by simp [H,F,gtMod,ZMod.card]
  change ((|f x|^(2^d : ℕ) / (N.val : ℝ))^2) / (N.val : ℝ)^d ≤ gtAvg H P
  apply (div_le_div_of_nonneg_right (c := (N.val : ℝ)^d) ?_ (by positivity)).trans
    (by rw [← hcardH]; exact gt73AvgOneTerm (fun z => sq_nonneg _) (fun _ => 0))
  change (|f x|^(2^d : ℕ) / (N.val : ℝ))^2 ≤ P (fun _ => 0)
  rw [hp0]
  exact pow_le_pow_left₀ (by positivity) hX 2

theorem gt73Gowers_eq_zero_iff (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f : gtMod N → ℝ) :
    gtGowers N d f = 0 ↔ f = 0 := by
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  constructor
  · intro h
    have hnonneg := gt73GowersNonneg N d (by omega) f
    have hn : gt73CubeMass N d f = 0 := by
      by_contra hm
      have hp := Real.rpow_pos_of_pos (lt_of_le_of_ne hnonneg (Ne.symm hm)) (1/(2:ℝ)^d)
      change gt73CubeMass N d f ^ (1/(2:ℝ)^d) = 0 at h
      linarith
    funext x
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have H := gt73CubeMass_pointwise N e (by omega) f x
    rw [hn] at H
    by_contra hf
    change f x ≠ 0 at hf
    have HH : 0 < ( (|f x|^(2^e:ℕ)/(N.val:ℝ))^2 ) / (N.val:ℝ)^e := by positivity
    linarith
  · rintro rfl
    have hh : (∏ ω : Fin d → Bool, (0 : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) rfl
    simp [gtGowers,gtAvg,hh]

theorem gt73Gowers_unit_bound (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f : gtMod N → ℝ)
    (hf : gtGowers N d f ≤ 1) (x : gtMod N) :
    |f x| ≤ 1 + (N.val : ℝ)*((N.val : ℝ)^(d-1)+1) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let n : ℝ := N.val
  have hn : 0 < n := by dsimp [n]; exact_mod_cast N.property.pos
  have hy : gt73CubeMass N (e+1) f ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge hf) (Real.one_lt_rpow h (by positivity))
  let a := |f x|^(2^e : ℕ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hs : (a/n)^2 ≤ n^e := by
    have h := (gt73CubeMass_pointwise N e (by omega) f x).trans hy
    have H := (div_le_iff₀ (show 0 < n^e by positivity)).1 h
    simpa only [one_mul] using H
  have hs' : a / n ≤ n^e + 1 := by
    nlinarith only [hs,sq_nonneg (a/n-1),show 0 ≤ n^e by positivity]
  have ha : a ≤ n*(n^e+1) := by simpa only [mul_comm] using (div_le_iff₀ hn).1 hs'
  change |f x| ≤ 1 + n*(n^e+1)
  by_cases h : |f x| ≤ 1
  · have hn' : 0 ≤ n*(n^e+1) := by positivity
    exact h.trans (by linarith)
  · have H : |f x| ≤ a := le_self_pow₀ (by linarith) (by positivity)
    linarith [H,ha]

theorem gt73DualSetBdd (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (G : gtMod N → ℝ) :
    BddAbove {r | ∃ f : gtMod N → ℝ, gtGowers N d f ≤ 1 ∧ r = |gtInner N f G|} := by
  let C := 1 + (N.val : ℝ)*((N.val : ℝ)^(d-1)+1)
  refine ⟨C * gtAvg (gtMod N) (fun y => |G y|), ?_⟩
  rintro y ⟨f,hf,rfl⟩
  unfold gtInner
  apply (gt73AbsAvg _).trans
  have hh : (gtAvg (gtMod N) fun y => C * |G y|) = C * gtAvg (gtMod N) (fun y => |G y|) := gtAvg_mul _ C
  rw [← hh]
  apply gtAvg_mono
  intro x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (gt73Gowers_unit_bound N d hd f hf x) (abs_nonneg _)

theorem gt73GowersPairing (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f G : gtMod N → ℝ) :
    |gtInner N f G| ≤ gtGowers N d f * gtDualNorm N d G := by
  let u := gtGowers N d f
  have hu : 0 ≤ u := Real.rpow_nonneg (gt73GowersNonneg N d (by omega) f) _
  by_cases h : u = 0
  · have hf : f = 0 := (gt73Gowers_eq_zero_iff N d hd f).1 h
    change |gtInner N f G| ≤ u * _
    rw [hf,h]
    simp [gtInner,gtAvg]
  · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    let fs (x : gtMod N) := u⁻¹ * f x
    have hn : gtGowers N d fs ≤ 1 := by
      rw [show fs = (fun x => u⁻¹ * f x) from rfl, gt73Gowers_scale N d (by omega) _ (by positivity)]
      change u⁻¹ * u ≤ 1
      rw [inv_mul_cancel₀ h]
    have H : |gtInner N fs G| ≤ gtDualNorm N d G :=
      le_csSup (gt73DualSetBdd N d hd G) ⟨fs,hn,rfl⟩
    have HH : gtInner N fs G = u⁻¹ * gtInner N f G := by
      unfold gtInner
      simpa only [fs,mul_assoc] using gtAvg_mul (fun x => f x * G x) u⁻¹
    rw [HH, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u⁻¹), ← div_eq_inv_mul] at H
    exact (by simpa only [mul_comm] using (div_le_iff₀ hu').1 H)

noncomputable def gt61Point (N : gtPrimeMod) {ι : Type} [Fintype ι]
    (x : gtMod N) (h : ι → gtMod N) (ω : ι → Bool) : gtMod N :=
  x + ∑ i, if ω i then h i else 0

noncomputable def gt61Cube (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × (ι → gtMod N)) fun xh => ∏ ω, F ω (gt61Point N xh.1 xh.2 ω)

def gt61Mirror (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) (i : ι) (b : Bool) : (ι → Bool) → gtMod N → ℝ :=
  fun ω => F (Function.update ω i b)

theorem gt61SumSplit {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (i : ι) (f : ι → M) : (∑ j, f j) = f i + ∑ j : {j // j ≠ i}, f j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.erase i : Finset ι) (fun _ => by simp) f]
  rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

noncomputable def gt61Slice (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → gtMod N → ℝ) (b : Bool) (h : {j // j ≠ i} → gtMod N)
    (x : gtMod N) : ℝ :=
  ∏ ω : {j // j ≠ i} → Bool, F ((Equiv.funSplitAt i Bool).symm (b,ω)) (gt61Point N x h ω)

def gt61SplitArgs (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (i : ι) :
    gtMod N × (ι → gtMod N) ≃ ({j // j ≠ i} → gtMod N) × (gtMod N × gtMod N) where
  toFun z := (fun j => z.2 j, z.1, z.1 + z.2 i)
  invFun v := (v.2.1, (Equiv.funSplitAt i (gtMod N)).symm (v.2.2 - v.2.1,v.1))
  left_inv z := by
    apply Prod.ext
    · rfl
    · change (Equiv.funSplitAt i (gtMod N)).symm (z.1 + z.2 i - z.1,fun j => z.2 j) = z.2
      rw [add_sub_cancel_left]
      exact (Equiv.funSplitAt i (gtMod N)).symm_apply_apply _
  right_inv v := by
    let h := (Equiv.funSplitAt i (gtMod N)).symm (v.2.2-v.2.1,v.1)
    have H : (h i, fun j : {j : ι // j ≠ i} => h j) = (v.2.2-v.2.1,v.1) :=
      (Equiv.funSplitAt i (gtMod N)).apply_symm_apply _
    apply Prod.ext (congrArg Prod.snd H)
    apply Prod.ext
    · rfl
    · change v.2.1 + h i = v.2.2
      have H' : h i = v.2.2-v.2.1 := congrArg Prod.fst H
      rw [H']
      abel

theorem gt61PointSplit (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (x t : gtMod N) (h : {j // j ≠ i} → gtMod N) (b : Bool) (ω : {j // j ≠ i} → Bool) :
    gt61Point N x ((Equiv.funSplitAt i (gtMod N)).symm (t,h)) ((Equiv.funSplitAt i Bool).symm (b,ω)) =
      gt61Point N (x + if b then t else 0) h ω := by
  let h' := (Equiv.funSplitAt i (gtMod N)).symm (t,h)
  let ω' := (Equiv.funSplitAt i Bool).symm (b,ω)
  have H : (h' i,fun j : {j : ι // j ≠ i} => h' j) = (t,h) :=
    (Equiv.funSplitAt i (gtMod N)).apply_symm_apply _
  have O : (ω' i,fun j : {j : ι // j ≠ i} => ω' j) = (b,ω) := (Equiv.funSplitAt i Bool).apply_symm_apply _
  have HH (j : {j : ι // j ≠ i}) : h' j = h j := congrFun (congrArg Prod.snd H) j
  have OO (j : {j : ι // j ≠ i}) : ω' j = ω j := congrFun (congrArg Prod.snd O) j
  have H0 : h' i = t := congrArg Prod.fst H
  have O0 : ω' i = b := congrArg Prod.fst O
  change x + (∑ j, if ω' j then h' j else 0) = (x+ (if b then t else 0)) + ∑ j, if ω j then h j else 0
  rw [gt61SumSplit i, H0, O0]
  simp only [HH,OO,add_assoc]

theorem gt61SliceAvg (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → gtMod N → ℝ) :
    gt61Cube N F = gtAvg ({j // j ≠ i} → gtMod N) (fun h =>
      (gtAvg (gtMod N) (gt61Slice N i F false h)) * (gtAvg (gtMod N) (gt61Slice N i F true h))) := by
  classical
  let X := gtMod N
  let H := {j // j ≠ i} → X
  let e := gt61SplitArgs N i
  have Harg (z : H × (X × X)) :
      (∏ σ, F σ (gt61Point N (e.symm z).1 (e.symm z).2 σ)) =
        (gt61Slice N i F false z.1 z.2.1) * (gt61Slice N i F true z.1 z.2.2) := by
    rw [← (Equiv.funSplitAt i Bool).symm.prod_comp (fun σ => F σ (gt61Point N (e.symm z).1 (e.symm z).2 σ)),
      Fintype.prod_prod_type]
    have hp (b : Bool) (ω : {j // j ≠ i} → Bool) :
        gt61Point N (e.symm z).1 (e.symm z).2 ((Equiv.funSplitAt i Bool).symm (b,ω)) =
          gt61Point N (if b then z.2.2 else z.2.1) z.1 ω := by
      dsimp only [e,gt61SplitArgs,Equiv.coe_fn_symm_mk]
      rw [gt61PointSplit]
      cases b <;> simp
    simp [hp, gt61Slice, mul_comm]
  unfold gt61Cube
  rw [← gtAvg_equiv e.symm]
  simp only [Harg]
  rw [gtAvg_prod (fun z : H × (X × X) => gt61Slice N i F false z.1 z.2.1 * gt61Slice N i F true z.1 z.2.2)]
  have hs (h : H) : (gtAvg (X × X) fun xy => gt61Slice N i F false h xy.1 * gt61Slice N i F true h xy.2) =
      gtAvg X (gt61Slice N i F false h) * gtAvg X (gt61Slice N i F true h) := by
    rw [gtAvg_prod]
    simp_rw [gtAvg_mul, mul_comm (gt61Slice N i F false h _), gtAvg_mul]
    rw [mul_comm]
  simp only [hs]
  rfl

theorem gt61MirrorSlice (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) (i : ι) (b c : Bool) (h : {j // j ≠ i} → gtMod N) :
    gt61Slice N i (gt61Mirror N F i b) c h = gt61Slice N i F b h := by
  funext x
  unfold gt61Slice gt61Mirror
  apply Finset.prod_congr rfl
  intro ω hω
  congr 2
  let e := Equiv.funSplitAt i Bool
  change Function.update (e.symm (c,ω)) i b = e.symm (b,ω)
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · change Function.update (e.symm (c,ω)) i b i = b
    exact Function.update_self _ _ _
  · funext j
    change Function.update (e.symm (c,ω)) i b j = ω j
    rw [Function.update_of_ne j.property]
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply (c,ω))) _

theorem gt61Cube_mirror_CS (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → gtMod N → ℝ) :
    |gt61Cube N F| ^ 2 ≤ gt61Cube N (gt61Mirror N F i false) * gt61Cube N (gt61Mirror N F i true) := by
  rw [sq_abs, gt61SliceAvg N i F, gt61SliceAvg N i (gt61Mirror N F i false), gt61SliceAvg N i (gt61Mirror N F i true)]
  simp only [gt61MirrorSlice, ← pow_two]
  exact gtAvg_CS _ _

noncomputable def gt61Family (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (S : Finset ι)
    (g f : gtMod N → ℝ) : (ι → Bool) → gtMod N → ℝ := by
  classical
  exact fun ω => if ∀ j, j ∉ S → ω j = false then g else f

theorem gt61Family_at_zero (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (g f : gtMod N → ℝ) :
    gt61Family N (∅ : Finset ι) g f (fun _ => false) = g := by
  simp [gt61Family]

theorem gt61Family_ne_zero (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (g f : gtMod N → ℝ) (ω : ι → Bool) (hω : ω ≠ fun _ => false) : gt61Family N ∅ g f ω = f := by
  classical
  have H : ¬ ∀ j, j ∉ (∅ : Finset ι) → ω j = false := by
    intro h
    apply hω
    funext j
    exact h j (by simp)
  simp only [gt61Family,H,ite_false]

theorem gt61Family_all (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι] (g f : gtMod N → ℝ) :
    gt61Family N (Finset.univ : Finset ι) g f = fun _ => g := by
  funext ω
  have H : ∀ j : ι, j ∉ (Finset.univ : Finset ι) → ω j = false := by simp
  unfold gt61Family
  exact ite_eq_left H

theorem gt61MirrorFamily_false (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (S : Finset ι) (i : ι)
    (g f : gtMod N → ℝ) : gt61Mirror N (gt61Family N S g f) i false = gt61Family N (insert i S) g f := by
  classical
  funext ω
  unfold gt61Mirror gt61Family
  have H : (∀ j, j ∉ S → Function.update ω i false j = false) ↔ (∀ j, j ∉ insert i S → ω j = false) := by
    constructor
    · intro h j hj
      have ⟨hne,hS⟩ : j ≠ i ∧ j ∉ S := by simpa only [Finset.mem_insert, not_or] using hj
      simpa only [Function.update_of_ne hne] using h j hS
    · intro h j hj
      by_cases he : j = i
      · subst j; exact Function.update_self _ _ _
      · rw [Function.update_of_ne he]
        exact h j (by simpa only [Finset.mem_insert, not_or] using And.intro he hj)
  simp only [H]

theorem gt61MirrorFamily_true (N : gtPrimeMod) {ι : Type} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S)
    (g f : gtMod N → ℝ) : gt61Mirror N (gt61Family N S g f) i true = fun _ => f := by
  classical
  funext ω
  have H : ¬ (∀ j, j ∉ S → Function.update ω i true j = false) := by
    intro h
    simpa only [Function.update_self, Bool.true_eq_false] using h i hi
  simp only [gt61Mirror,gt61Family,H,ite_false]

theorem gt61IterateCS (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g f : gtMod N → ℝ) (hB : 0 ≤ gt61Cube N (fun _ : ι → Bool => f)) (S : Finset ι) :
    |gt61Cube N (gt61Family N (∅ : Finset ι) g f)| ^ (2^S.card : ℕ) ≤
      |gt61Cube N (gt61Family N S g f)| * (gt61Cube N (fun _ : ι → Bool => f)) ^ (2^S.card - 1 : ℕ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    let A := |gt61Cube N (gt61Family N (∅ : Finset ι) g f)|
    let B := gt61Cube N (fun _ : ι → Bool => f)
    let C := |gt61Cube N (gt61Family N S g f)|
    let D := |gt61Cube N (gt61Family N (insert i S) g f)|
    let p := 2^S.card
    have hp : 1 ≤ p := one_le_pow₀ (by norm_num)
    have H : C^2 ≤ D*B := by
      have hh := gt61Cube_mirror_CS N i (gt61Family N S g f)
      rw [gt61MirrorFamily_false,gt61MirrorFamily_true N hi] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB)
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    change A ^ (p*2) ≤ D * B ^ (p*2-1)
    calc
      _ = (A^p)^2 := pow_mul _ _ _
      _ ≤ (C*B^(p-1))^2 := pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) ih _
      _ = C^2 * B^((p-1)*2) := by rw [mul_pow,pow_mul]
      _ ≤ D*B * B^((p-1)*2) := mul_le_mul_of_nonneg_right H (pow_nonneg hB _)
      _ = _ := by
        have heq : (p-1)*2 + 1 = p*2-1 := by omega
        rw [mul_assoc, ← pow_succ', heq]

theorem gt61InnerCube (N : gtPrimeMod) (d : ℕ) (g f : gtMod N → ℝ) :
    gtInner N g (gtDual N d f) = gt61Cube N (gt61Family N (∅ : Finset (Fin d)) g f) := by
  classical
  let z : Fin d → Bool := fun _ => false
  have hp (x : gtMod N) (h : Fin d → gtMod N) :
      (∏ ω, gt61Family N (∅ : Finset (Fin d)) g f ω (gt61Point N x h ω)) =
        g x * ∏ ω ∈ Finset.univ.erase z, f (gtCubePoint N x h ω) := by
    let ψ (ω : Fin d → Bool) := gt61Family N (∅ : Finset (Fin d)) g f ω (gt61Point N x h ω)
    change (∏ ω, ψ ω) = _
    rw [← Finset.mul_prod_erase Finset.univ ψ (Finset.mem_univ z)]
    congr 1
    · simp [ψ,gt61Family_at_zero, z, gt61Point]
    · apply Finset.prod_congr rfl
      intro ω hω
      have H := (Finset.mem_erase.mp hω).1
      dsimp [ψ]
      rw [gt61Family_ne_zero N g f ω H]
      rfl
  unfold gtInner gt61Cube
  simp only [hp]
  rw [gtAvg_prod (fun xh : gtMod N × (Fin d → gtMod N) => g xh.1 * ∏ ω ∈ Finset.univ.erase z,
    f (gtCubePoint N xh.1 xh.2 ω))]
  simp only [gtAvg_mul, gtDual, z]

theorem gt61Mass_eq_power (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    gt73CubeMass N d f = gtGowers N d f ^ (2^d : ℕ) := by
  symm
  change (gt73CubeMass N d f ^ (1/(2:ℝ)^d))^(2^d : ℕ) = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (gt73GowersNonneg N d hd f)]
  have H : (1/(2:ℝ)^d) * ((2^d : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [H,Real.rpow_one]

theorem gt61InnerSelf (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    gtInner N f (gtDual N d f) = gtGowers N d f ^ (2^d : ℕ) := by
  rw [gt61InnerCube]
  have h : gt61Family N (∅ : Finset (Fin d)) f f = fun _ => f := by
    funext ω; simp only [gt61Family, ite_self]
  rw [h]
  exact gt61Mass_eq_power N d hd f

theorem gt61SpecialCS (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (g f : gtMod N → ℝ) :
    |gtInner N g (gtDual N d f)| ≤ gtGowers N d g * gtGowers N d f^(2^d-1 : ℕ) := by
  have hB := gt73GowersNonneg N d hd f
  have H := gt61IterateCS N g f hB (Finset.univ : Finset (Fin d))
  rw [gt61Family_all] at H
  simp only [← gt61InnerCube, Finset.card_univ,Fintype.card_fin] at H
  change |gtInner N g (gtDual N d f)|^(2^d : ℕ) ≤ |gt73CubeMass N d g| * (gt73CubeMass N d f)^(2^d-1 : ℕ) at H
  rw [abs_of_nonneg (gt73GowersNonneg N d hd g), gt61Mass_eq_power N d hd g, gt61Mass_eq_power N d hd f] at H
  rw [← pow_mul, Nat.mul_comm (2^d) (2^d-1), pow_mul, ← mul_pow] at H
  have hh (F : gtMod N → ℝ) : 0 ≤ gtGowers N d F := Real.rpow_nonneg (gt73GowersNonneg N d hd F) _
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (hh g) (pow_nonneg (hh f) _)) (by positivity)).mp H

theorem gt61DualSelf (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f : gtMod N → ℝ) :
    gtDualNorm N d (gtDual N d f) = gtGowers N d f ^ (2^d-1 : ℕ) := by
  let u := gtGowers N d f
  let n : ℕ := 2^d
  let G := gtDual N d f
  let V : Set ℝ := {r | ∃ g : gtMod N → ℝ, gtGowers N d g ≤ 1 ∧ r = |gtInner N g G|}
  have hu : 0 ≤ u := Real.rpow_nonneg (gt73GowersNonneg N d (by omega) f) _
  have hn : 2 ≤ n := by
    dsimp [n]
    exact (show (2:ℕ) ≤ 2^1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn' : 0 < n-1 := by omega
  have hz : (0 : ℝ) ∈ V := by
    refine ⟨0, ?_, ?_⟩
    · rw [(gt73Gowers_eq_zero_iff N d hd 0).mpr rfl]; norm_num
    · simp [gtInner,gtAvg]
  change sSup V = u^(n-1)
  apply le_antisymm
  · apply csSup_le ⟨0,hz⟩
    intro r hr
    obtain ⟨g,hg,rfl⟩ := hr
    exact (gt61SpecialCS N d (by omega) g f).trans (mul_le_of_le_one_left (pow_nonneg hu _) hg)
  · have hV : BddAbove V := gt73DualSetBdd N d hd G
    by_cases h : u = 0
    · rw [h,zero_pow hn'.ne']
      exact le_csSup hV hz
    · let g (x : gtMod N) := u⁻¹ * f x
      have hgp : gtGowers N d g = 1 := by
        rw [show g = (fun x => u⁻¹*f x) from rfl, gt73Gowers_scale N d (by omega) _ (inv_nonneg.mpr hu)]
        exact inv_mul_cancel₀ h
      have hscale : gtInner N g G = u⁻¹ * gtInner N f G := by
        unfold gtInner
        simpa only [g,mul_assoc] using gtAvg_mul (fun x => f x * G x) u⁻¹
      have hpow : u^n = u * u^(n-1) := by
        have H : n-1+1=n := by omega
        rw [← pow_succ',H]
      have hr : u^(n-1) = |gtInner N g G| := by
        rw [hscale,show gtInner N f G = u^n from gt61InnerSelf N d (by omega) f, hpow,
          ← mul_assoc,inv_mul_cancel₀ h,one_mul,abs_of_nonneg (pow_nonneg hu _)]
      exact le_csSup hV ⟨g,hgp.le,hr⟩

abbrev gt61ZeroFree (d : ℕ) : Type := {ω : Fin d → Bool // ω ≠ fun _ => false}

noncomputable def gt61Coeff (d : ℕ) (ω : gt61ZeroFree d) (j : Fin d) : ℚ := if ω.val j then 1 else 0

theorem gt61Coeff_ne (d : ℕ) (ω : gt61ZeroFree d) : ∃ j, gt61Coeff d ω j = 1 := by
  have H : ∃ j, ω.val j = true := by
    by_contra! h
    apply ω.property
    funext j
    exact Bool.eq_false_iff.mpr (h j)
  obtain ⟨j,hj⟩ := H
  exact ⟨j,by simp [gt61Coeff,hj]⟩

theorem gt61Coeff_nonparallel (d : ℕ) (ω ω' : gt61ZeroFree d) (hn : ω ≠ ω') (q : ℚ) :
    ∃ j, gt61Coeff d ω j ≠ q*gt61Coeff d ω' j := by
  by_contra! H
  obtain ⟨j,hj⟩ := gt61Coeff_ne d ω
  have H' := H j
  rw [hj] at H'
  have hp : ω'.val j = true := by
    cases he : ω'.val j
    · simp [gt61Coeff,he] at H'
    · rfl
  have hq : q = 1 := by simpa only [gt61Coeff,hp,ite_true,mul_one,eq_comm] using H'
  apply hn
  apply Subtype.ext
  funext t
  have ht := H t
  rw [hq,one_mul] at ht
  change (if ω.val t then (1 : ℚ) else 0) = (if ω'.val t then (1 : ℚ) else 0) at ht
  cases h : ω.val t <;> cases h' : ω'.val t <;> simp [h,h'] at ht ⊢

set_option maxHeartbeats 1000000 in
theorem gt61DualLFAvg (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in gtPrimeLimit, ∀ x,
      |gtDual N (k-1) (ν N) x - 1| < ε := by
  classical
  let d := k-1
  let I := gt61ZeroFree d
  let _ : Fintype I := by dsimp [I,gt61ZeroFree]; infer_instance
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let A : Fin m → Fin d → ℚ := fun i => gt61Coeff d (e i)
  have hm0 : m ≤ 2^d := by
    change Fintype.card {ω : Fin d → Bool // ω ≠ fun _ => false} ≤ 2^d
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
      (Fintype.card_le_of_injective (Subtype.val : {ω : Fin d → Bool // ω ≠ fun _ => false} → Fin d → Bool)
        Subtype.val_injective)
  have hm : m ≤ k*2^(k-1) := hm0.trans (by dsimp [d]; exact Nat.le_mul_of_pos_left _ (by omega))
  have ht : d ≤ 3*k-4 := by dsimp [d]; omega
  have hA (i : Fin m) (j : Fin d) : (A i j).num.natAbs ≤ k ∧ (A i j).den ≤ k := by
    cases h : (e i).val j <;> simp [A,gt61Coeff,h] <;> omega
  have hrow (i : Fin m) : ∃ j, A i j ≠ 0 := by
    obtain ⟨j,hj⟩ := gt61Coeff_ne d (e i)
    exact ⟨j,by simp [A,hj]⟩
  have hpar (i i' : Fin m) (hi : i ≠ i') (q : ℚ) : ∃ j, A i j ≠ q*A i' j :=
    gt61Coeff_nonparallel d (e i) (e i') (fun h => hi (e.injective h)) q
  filter_upwards [hν.2.1 m d hm ht A hA hrow hpar ε hε] with N hN
  intro x
  have H := hN.2 (fun _ => x)
  have hs (h : Fin d → gtMod N) :
      (∏ i, ν N ((∑ j, (((A i j).num : gtMod N) / ((A i j).den : gtMod N)) * h j) + x)) =
        ∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).erase (fun _ => false), ν N (gtCubePoint N x h ω) := by
    rw [Finset.prod_subtype (p := fun ω : Fin d → Bool => ω ≠ fun _ => false) _ (fun _ => by simp),
      ← e.prod_comp (fun ω : I => ν N (gtCubePoint N x h ω.val))]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    unfold gtCubePoint
    rw [add_comm x]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    cases he : (e i).val j <;> simp [A,gt61Coeff,he]
  simpa only [hs,gtDual,d] using H

theorem gt61DualAbsBound (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ (F : gtMod N → ℝ), (∀ x, |F x| ≤ ν N x + 1) → ∀ x,
      |gtDual N (k-1) F x| ≤ (2 : ℝ)^(2^(k-1)-1 : ℕ) + ε := by
  classical
  let d := k-1
  let c := (2:ℝ)^(2^d-1 : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  let ν' : gtWeights := fun N x => (ν N x + 1)/2
  have hp : gtPseudorandom ν' k := prove_claim_5 k hk ν hν
  filter_upwards [gt61DualLFAvg k hk ν' hp (ε/c) (by positivity)] with N hN
  intro F hF x
  let S : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => false)
  have hSc : S.card = 2^d-1 := by
    rw [show S = Finset.univ.erase (fun _ : Fin d => false) from rfl, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hpnt (h : Fin d → gtMod N) : |∏ ω ∈ S, F (gtCubePoint N x h ω)| ≤
      c * ∏ ω ∈ S, ν' N (gtCubePoint N x h ω) := by
    have H (ω : Fin d → Bool) : |F (gtCubePoint N x h ω)| ≤ 2 * ν' N (gtCubePoint N x h ω) := by
      dsimp [ν']
      linarith [hF (gtCubePoint N x h ω)]
    calc
      _ = ∏ ω ∈ S, |F (gtCubePoint N x h ω)| := Finset.abs_prod _ _
      _ ≤ ∏ ω ∈ S, 2 * ν' N (gtCubePoint N x h ω) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => H j)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,hSc]
  have H := (abs_lt.mp (hN x)).2
  have hh : gtDual N d (ν' N) x ≤ 1+ε/c := by
    change gtDual N d (ν' N) x - 1 < ε/c at H
    linarith
  change |gtAvg (Fin d → gtMod N) (fun h => ∏ ω ∈ S, F (gtCubePoint N x h ω))| ≤ c + ε
  apply (gt73AbsAvg _).trans ((gtAvg_mono hpnt).trans ?_)
  rw [gtAvg_mul]
  calc
    _ = c*gtDual N d (ν' N) x := rfl
    _ ≤ c*(1+ε/c) := mul_le_mul_of_nonneg_left hh hc.le
    _ = _ := by field_simp

theorem prove_claim_9 : claim_9 := by
  intro k hk ν hν
  exact ⟨fun N f => ⟨gt61InnerSelf N _ (by omega) f, gt61DualSelf N _ (by omega) f⟩,
    fun ε hε => gt61DualAbsBound k hk ν hν ε hε⟩

noncomputable def gt61Freeze (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) (S T : Finset ι) : (ι → Bool) → gtMod N → ℝ :=
  fun ω => F (fun j => if j ∈ S then decide (j ∈ T) else ω j)

theorem gt61Freeze_mirror (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) {S T : Finset ι} {i : ι} (hi : i ∉ S) (hT : T ⊆ S) (b : Bool) :
    gt61Freeze N (gt61Mirror N F i b) S T = gt61Freeze N F (insert i S) (if b then insert i T else T) := by
  funext ω
  unfold gt61Freeze gt61Mirror
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    have hTi : i ∉ T := fun h => hi (hT h)
    cases b <;> simp [hTi]
  · cases b <;> simp [Finset.mem_insert,hji]

theorem gt61GeneralIterate (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (F : (ι → Bool) → gtMod N → ℝ) :
    |gt61Cube N F| ^ (2^S.card : ℕ) ≤ ∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F S T)| := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have h : gt61Freeze N F (∅ : Finset ι) ∅ = F := by
      funext ω
      unfold gt61Freeze
      congr 1
    simp [h]
  | insert i S hi ih =>
    let F0 := gt61Mirror N F i false
    let F1 := gt61Mirror N F i true
    let V := |gt61Cube N F|
    let V0 := |gt61Cube N F0|
    let V1 := |gt61Cube N F1|
    let P := 2 ^ S.card
    have hCS : V^2 ≤ V0*V1 := by
      have H := gt61Cube_mirror_CS N i F
      apply H.trans
      change gt61Cube N F0 * gt61Cube N F1 ≤ |gt61Cube N F0| * |gt61Cube N F1|
      rw [← abs_mul]
      exact le_abs_self _
    have hp0 : V0^P ≤ ∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) T)| := by
      apply (ih F0).trans
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro T hT
      have h := gt61Freeze_mirror N F hi (Finset.mem_powerset.mp hT) false
      change |gt61Cube N (gt61Freeze N F0 S T)| = _
      rw [h]
      rfl
    have hp1 : V1^P ≤ ∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) (insert i T))| := by
      apply (ih F1).trans
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro T hT
      have h := gt61Freeze_mirror N F hi (Finset.mem_powerset.mp hT) true
      change |gt61Cube N (gt61Freeze N F1 S T)| = _
      rw [h]
      rfl
    rw [Finset.card_insert_of_notMem hi, pow_succ, Nat.mul_comm _ 2, pow_mul]
    change (V^2)^P ≤ _
    calc
      _ ≤ (V0*V1)^P := pow_le_pow_left₀ (sq_nonneg _) hCS _
      _ = V0^P * V1^P := mul_pow _ _ _
      _ ≤ (∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) T)|) *
          (∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) (insert i T))|) :=
        mul_le_mul hp0 hp1 (pow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ = _ := (Finset.prod_powerset_insert hi (fun T => |gt61Cube N (gt61Freeze N F (insert i S) T)|)).symm

def gt61BitsFinset (ι : Type) [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun ω := Finset.univ.filter fun j => ω j
  invFun T j := decide (j ∈ T)
  left_inv ω := by funext j; cases h : ω j <;> simp [h]
  right_inv T := by ext j; simp

theorem gt61GeneralCS (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (F : (Fin d → Bool) → gtMod N → ℝ) :
    |gt61Cube N F| ≤ ∏ ω, gtGowers N d (F ω) := by
  classical
  let U : Finset (Fin d) := Finset.univ
  let e := gt61BitsFinset (Fin d)
  have h := gt61GeneralIterate N U F
  have hh : U.powerset = (Finset.univ : Finset (Finset (Fin d))) := by
    ext T
    simp [U]
  have Hfreeze (T : Finset (Fin d)) : gt61Freeze N F U T = fun _ => F (e.symm T) := by
    funext ω
    unfold gt61Freeze
    dsimp [e,gt61BitsFinset,U]
    simp only [Finset.mem_univ,ite_true]
  have H (ω : Fin d → Bool) :
      |gt61Cube N (gt61Freeze N F U (e ω))| = gtGowers N d (F ω) ^ (2^d : ℕ) := by
    rw [Hfreeze, e.symm_apply_apply]
    change |gt73CubeMass N d (F ω)| = _
    rw [abs_of_nonneg (gt73GowersNonneg N d hd _), gt61Mass_eq_power N d hd]
  rw [hh,← e.prod_comp (fun T : Finset (Fin d) => |gt61Cube N (gt61Freeze N F U T)|)] at h
  simp only [H,U,Finset.card_univ,Fintype.card_fin,Finset.prod_pow] at h
  have hnn (ω : Fin d → Bool) : 0 ≤ gtGowers N d (F ω) := Real.rpow_nonneg (gt73GowersNonneg N d hd _) _
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (Finset.prod_nonneg fun ω _ => hnn ω) (by positivity)).mp h

def gt53Zero {k : ℕ} (hk : 3 ≤ k) : Fin k := ⟨0, by omega⟩

def gt53Tail {k : ℕ} (hk : 3 ≤ k) (j : Fin (k - 1)) : Fin k := ⟨j.val + 1, by omega⟩

noncomputable def gt53Phi (N : gtPrimeMod) {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℤ)
    (i : Fin k) (y : Fin (k - 1) → gtMod N) : gtMod N :=
  ∑ j, (1 - (c i : gtMod N) / (c (gt53Tail hk j) : gtMod N)) * y j

noncomputable def gt53AP (N : gtPrimeMod) {k : ℕ} (c : Fin k → ℤ) (f : Fin k → gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × gtMod N) (fun xr => ∏ i, f i (xr.1 + (c i : gtMod N) * xr.2))

noncomputable def gt53Weighted (N : gtPrimeMod) {d : ℕ} (a : Fin d → ℤ)
    (ν f : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh =>
    gtCubeWeight N a ν xh.1 xh.2 * ∏ ω : Fin d → Bool, f (gtCubePoint N xh.1 xh.2 ω))

def gt53PBack {r d : ℕ} (hd : d ≤ r) (l : Fin d) : Fin r :=
  ⟨(r-d) + l.val, by omega⟩

theorem gt53PBack_injective {r d : ℕ} (hd : d ≤ r) : Function.Injective (gt53PBack hd) := by
  intro l l' H
  have H' := congrArg Fin.val H
  apply Fin.ext
  dsimp [gt53PBack] at H'
  omega

theorem gt53PBack_ofActive {r d : ℕ} (hd : d ≤ r) (j : Fin r)
    (h : j.val - (r-d) < d ∧ r-d ≤ j.val) :
    gt53PBack hd (⟨j.val-(r-d), h.1⟩ : Fin d) = j := by
  apply Fin.ext
  change (r-d) + (j.val - (r-d)) = j.val
  omega

def gt53PMatrix {r d : ℕ} (hd : d ≤ r) (a : Fin r → ℤ) (p : Fin r)
    (ω : Fin d → Bool) : Fin r ⊕ Fin d → ℤ
  | Sum.inl j => if h : j.val-(r-d) < d ∧ r-d ≤ j.val then
      if ω ⟨j.val-(r-d), h.1⟩ then 0 else a j-a p
    else a j-a p
  | Sum.inr l => if ω l then a (gt53PBack hd l) - a p else 0

theorem gt53PMatrix_back {r d : ℕ} (hd : d ≤ r) (a : Fin r → ℤ) (p : Fin r)
    (ω : Fin d → Bool) (l : Fin d) :
    gt53PMatrix hd a p ω (Sum.inl (gt53PBack hd l)) =
      if ω l then 0 else a (gt53PBack hd l) - a p := by
  have H : (r-d) + l.val - (r-d) < d ∧ r-d ≤ (r-d) + l.val := by omega
  have J : (⟨(r-d) + l.val - (r-d), H.1⟩ : Fin d) = l := by
    apply Fin.ext
    change (r-d) + l.val - (r-d) = l.val
    omega
  simp only [gt53PMatrix, gt53PBack, dite_eq_left H, J]

theorem gt53PMatrix_norm {r d B : ℕ} (hd : d ≤ r) (a : Fin r → ℤ) (p : Fin r)
    (hB : ∀ i j, (a i - a j).natAbs ≤ B) (ω : Fin d → Bool) (j : Fin r ⊕ Fin d) :
    (gt53PMatrix hd a p ω j).natAbs ≤ B := by
  cases j with
  | inl j =>
    simp only [gt53PMatrix]
    split <;> first | (split <;> first | apply Nat.zero_le | exact hB _ _) | exact hB _ _
  | inr l =>
    simp only [gt53PMatrix]
    split <;> first | apply Nat.zero_le | exact hB _ _

theorem gt53PMatrix_row {r d : ℕ} (hd : d ≤ r) (a : Fin r → ℤ) (p : Fin r)
    (ha : Function.Injective a) (hr : 2 ≤ r) (ω : Fin d → Bool) :
    ∃ j, gt53PMatrix hd a p ω j ≠ 0 := by
  have H : ∃ j : Fin r, j ≠ p := by
    let j : Fin r := ⟨0, by omega⟩
    by_cases e : j = p
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [← e]
      intro hh
      have hh' := congrArg Fin.val hh
      dsimp [j] at hh'
      omega
    · exact ⟨j, e⟩
  obtain ⟨j, hj⟩ := H
  have hA : a j-a p ≠ 0 := sub_ne_zero.mpr (fun h => hj (ha h))
  by_cases h : j.val - (r-d) < d ∧ r-d ≤ j.val
  · let l : Fin d := ⟨j.val - (r-d), h.1⟩
    cases Hω : ω l with
    | false =>
      refine ⟨Sum.inl j, ?_⟩
      simp only [gt53PMatrix, dite_eq_left h]
      change (if ω l then 0 else a j - a p) ≠ 0
      simpa [Hω] using hA
    | true =>
      have HJ : gt53PBack hd l = j := gt53PBack_ofActive hd j h
      exact ⟨Sum.inr l, by simpa [gt53PMatrix, Hω, HJ] using hA⟩
  · exact ⟨Sum.inl j, by simpa only [gt53PMatrix, dite_eq_right h] using hA⟩

theorem gt53PMatrix_rows {r d : ℕ} (hd : d ≤ r) (a : Fin r → ℤ) (p : Fin r)
    (ha : Function.Injective a) (hp : p.val < r-d)
    (ω ω' : Fin d → Bool) (he : ω ≠ ω') (q : ℚ) :
    ∃ j, (gt53PMatrix hd a p ω j : ℚ) ≠ q * (gt53PMatrix hd a p ω' j : ℚ) := by
  have H : ∃ l, ω l ≠ ω' l := by
    by_contra! h
    exact he (funext h)
  obtain ⟨l, hl⟩ := H
  have hP : gt53PBack hd l ≠ p := by
    intro h
    have H := congrArg Fin.val h
    dsimp [gt53PBack] at H
    omega
  have hz : a (gt53PBack hd l) - a p ≠ 0 := sub_ne_zero.mpr (fun h => hP (ha h))
  have hz' : ((a (gt53PBack hd l) - a p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hz
  cases h₁ : ω l <;> cases h₂ : ω' l
  · exact False.elim (hl (h₁.trans h₂.symm))
  · exact ⟨Sum.inl (gt53PBack hd l), by simpa [gt53PMatrix_back, h₁, h₂] using hz'⟩
  · exact ⟨Sum.inr l, by simpa [gt53PMatrix, h₁, h₂] using hz'⟩
  · exact False.elim (hl (h₁.trans h₂.symm))

noncomputable def gt53PScale (N : gtPrimeMod) {r d : ℕ} (hd : d ≤ r) (a : Fin r → ℤ)
    (h0 : ∀ j, (a j : gtMod N) ≠ 0) :
    (Fin r ⊕ Fin d → gtMod N) ≃ ((Fin r → gtMod N) × (Fin d → gtMod N)) :=
  (Equiv.sumArrowEquivProdArrow (Fin r) (Fin d) (gtMod N)).trans
    ((Equiv.piCongrRight (fun j => Equiv.mulLeft₀ (a j : gtMod N) (h0 j))).prodCongr
      (Equiv.piCongrRight (fun l => Equiv.mulLeft₀ (a (gt53PBack hd l) : gtMod N) (h0 _))))

theorem gt53PIdentity (N : gtPrimeMod) (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ)
    (d : ℕ) (hd : d ≤ k-2) (p : Fin (k-1)) (hpi : p.val = k-d-2)
    (a : Fin (k-1) → ℤ) (ha : ∀ j, a j = c (gt53Tail hk j))
    (h0 : ∀ j, (a j : gtMod N) ≠ 0) (v : Fin (k-1) ⊕ Fin d → gtMod N)
    (ω : Fin d → Bool) :
    gt53Phi N hk c ⟨k-d-1, by omega⟩ (gtCorner N ω (gt53PScale N (by omega) a h0 v)) =
      ∑ j, (gt53PMatrix (by omega) a p ω j : gtMod N) * v j := by
  classical
  let r := k-1
  have hdr : d ≤ r := by dsimp [r]; omega
  have hi : gt53Tail hk p = ⟨k-d-1, by omega⟩ := by
    apply Fin.ext
    dsimp [gt53Tail]
    omega
  have hscale₁ (j : Fin r) : (gt53PScale N hdr a h0 v).1 j = (a j : gtMod N) * v (Sum.inl j) := rfl
  have hscale₂ (l : Fin d) : (gt53PScale N hdr a h0 v).2 l =
      (a (gt53PBack hdr l) : gtMod N) * v (Sum.inr l) := rfl
  let B : Fin r → gtMod N := fun j => if H : j.val-(r-d)<d ∧ r-d ≤ j.val then
    (gt53PMatrix hdr a p ω (Sum.inr ⟨j.val-(r-d), H.1⟩) : gtMod N) * v (Sum.inr ⟨j.val-(r-d), H.1⟩)
    else 0
  have hsumB : (∑ j, B j) = ∑ l : Fin d, (gt53PMatrix hdr a p ω (Sum.inr l) : gtMod N) * v (Sum.inr l) := by
    let e : Fin d ↪ Fin r := ⟨gt53PBack hdr, gt53PBack_injective hdr⟩
    let S := (Finset.univ : Finset (Fin d)).map e
    have hzero (j : Fin r) (hj : j ∉ S) : B j = 0 := by
      have H : ¬(j.val-(r-d)<d ∧ r-d ≤ j.val) := by
        intro H
        apply hj
        exact Finset.mem_map.mpr ⟨⟨j.val-(r-d), H.1⟩, Finset.mem_univ _, gt53PBack_ofActive hdr j H⟩
      simp only [B, dite_eq_right H]
    calc
      _ = ∑ j ∈ S, B j := (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hzero j hj)).symm
      _ = _ := by
        rw [show S = (Finset.univ : Finset (Fin d)).map e from rfl, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro l _
        have H : (r-d) + l.val - (r-d) < d ∧ r-d ≤ (r-d) + l.val := by omega
        have J : (⟨(r-d) + l.val - (r-d), H.1⟩ : Fin d) = l := by
          apply Fin.ext
          change (r-d) + l.val - (r-d) = l.val
          omega
        simp only [B, e, Function.Embedding.coeFn_mk, gt53PBack, dite_eq_left H, J]
  have hterm (j : Fin r) :
      (1 - (c (⟨k-d-1, by omega⟩ : Fin k) : gtMod N) / (c (gt53Tail hk j) : gtMod N)) *
          gtCorner N ω (gt53PScale N hdr a h0 v) j =
      (gt53PMatrix hdr a p ω (Sum.inl j) : gtMod N) * v (Sum.inl j) + B j := by
    rw [← hi, ← ha p, ← ha j]
    have hx (z : gtMod N) : (1 - (a p : gtMod N)/(a j : gtMod N))*((a j : gtMod N)*z) =
        ((a j : gtMod N) - (a p : gtMod N))*z := by
      field_simp [h0 j]
    simp only [gtCorner, gt53PMatrix, B]
    by_cases H : j.val-(r-d)<d ∧ r-d ≤ j.val
    · have hBack : gt53PBack hdr (⟨j.val-(r-d), H.1⟩ : Fin d) = j := gt53PBack_ofActive hdr j H
      simp only [dite_eq_left H]
      cases Hw : ω (⟨j.val-(r-d), H.1⟩ : Fin d) <;>
        simp [Hw, hscale₁, hscale₂, hBack, hx, Int.cast_sub, gt53PMatrix]
    · simp only [dite_eq_right H, hscale₁, hx, Int.cast_sub, add_zero]
  unfold gt53Phi
  rw [Fintype.sum_sum_type]
  calc
    _ = ∑ j : Fin r, ((gt53PMatrix hdr a p ω (Sum.inl j) : gtMod N) * v (Sum.inl j) + B j) :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    _ = _ := by rw [Finset.sum_add_distrib, hsumB]

theorem gt53_P_limit (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ) (hc : gtCoefficients k c)
    (hc0 : c (gt53Zero hk)=0) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (d : ℕ) (hd : d ≤ k-2) : Tendsto (fun N => gtP N k d (ν N)
      (gt53Phi N hk c ⟨k-d-1, by omega⟩)) gtPrimeLimit (nhds 1) := by
  classical
  let r := k-1
  have hrr : 2 ≤ r := by dsimp [r]; omega
  have hdr : d ≤ r := by omega
  let p : Fin r := ⟨k-d-2, by dsimp [r]; omega⟩
  let a : Fin r → ℤ := fun j => c (gt53Tail hk j)
  obtain ⟨ha, ha0, haB, haD⟩ := gt55CoeffBounds k hk c hc (by simpa [gt53Zero] using hc0)
  have hp : p.val < r-d := by dsimp [r, p]; omega
  have hm : Fintype.card (Fin d → Bool) ≤ k * 2 ^ (k-1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hdr).trans (by
      simpa [r] using Nat.mul_le_mul_right (2^(k-1)) (show 1 ≤ k by omega))
  have ht : Fintype.card (Fin r ⊕ Fin d) ≤ 3*k-4 := by
    simp only [Fintype.card_sum, Fintype.card_fin, r]
    omega
  have htend := gtLF_int_matrix hν.2.1 hm ht (gt53PMatrix hdr a p)
    (gt53PMatrix_norm hdr a p haD) (by omega) (gt53PMatrix_row hdr a p ha hrr)
    (gt53PMatrix_rows hdr a p ha hp)
  refine htend.congr' ?_
  have hLarge : ∀ᶠ N in gtPrimeLimit, k < N.val := (gtEventuallyPrime _).2 ⟨k+1, fun N hN => by omega⟩
  filter_upwards [hLarge] with N hN
  have h0 (j : Fin r) : (a j : gtMod N) ≠ 0 := by
    apply gtSmall_int_cast_ne_zero N _ (ha0 j)
    have H : (a j).natAbs < N.val := (haB j).trans_lt hN
    have H' : ((a j).natAbs : ℝ) < N.val := by exact_mod_cast H
    rw [Nat.cast_natAbs] at H'
    exact_mod_cast H'
  unfold gtP
  rw [← gtAvg_equiv (gt53PScale N hdr a h0)]
  simp only [gt53PIdentity N k hk c d hd p rfl a (fun _ => rfl) h0]
  rfl

theorem gt53Last_fibre_sum (N : gtPrimeMod) (d : ℕ) (x : gtMod N) (y : Fin d → gtMod N) :
    ∑ j : Fin (d+1), gtCubeFibre N x y j = x := by
  rw [Fin.sum_univ_castSucc]
  have h (j : Fin d) : gtCubeFibre N x y j.castSucc = y j := by
    simp [gtCubeFibre, show j.val < d from j.isLt]
  simp only [h]
  rw [show gtCubeFibre N x y (Fin.last d) = x - ∑ i, y i by simp [gtCubeFibre]]
  ring

noncomputable def gt53Last_args (N : gtPrimeMod) (d : ℕ) :
    ((gtMod N × (Fin (d+1) → gtMod N)) × (Fin d → gtMod N)) ≃
      ((Fin (d+1) → gtMod N) × (Fin (d+1) → gtMod N)) where
  toFun z := (gtCubeFibre N z.1.1 z.2, fun j => gtCubeFibre N z.1.1 z.2 j + z.1.2 j)
  invFun yy := ((∑ j, yy.1 j, fun j => yy.2 j - yy.1 j), fun j => yy.1 j.castSucc)
  left_inv z := by
    have h (j : Fin d) : gtCubeFibre N z.1.1 z.2 j.castSucc = z.2 j := by
      simp [gtCubeFibre, show j.val < d from j.isLt]
    change ((∑ j : Fin (d+1), gtCubeFibre N z.1.1 z.2 j,
      fun j => (gtCubeFibre N z.1.1 z.2 j + z.1.2 j) - gtCubeFibre N z.1.1 z.2 j),
        fun j : Fin d => gtCubeFibre N z.1.1 z.2 j.castSucc) = z
    simp [gt53Last_fibre_sum, h]
  right_inv yy := by
    have h (j : Fin (d+1)) : gtCubeFibre N (∑ l, yy.1 l) (fun l : Fin d => yy.1 l.castSucc) j = yy.1 j := by
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [gtCubeFibre, Fin.val_last, show d + 1 - 1 = d by omega, lt_irrefl, dite_false]
        rw [Fin.sum_univ_castSucc]
        let S := ∑ l : Fin d, yy.1 l.castSucc
        change S + yy.1 (Fin.last d) - S = yy.1 (Fin.last d)
        abel
      · simp [gtCubeFibre, show l.val < d from l.isLt]
    change (gtCubeFibre N (∑ l, yy.1 l) (fun l : Fin d => yy.1 l.castSucc),
      fun j : Fin (d+1) => gtCubeFibre N (∑ l, yy.1 l) (fun l : Fin d => yy.1 l.castSucc) j + (yy.2 j - yy.1 j)) = yy
    refine Prod.ext (funext h) (funext fun j => ?_)
    change gtCubeFibre N (∑ l, yy.1 l) (fun l : Fin d => yy.1 l.castSucc) j + (yy.2 j - yy.1 j) = yy.2 j
    rw [h]
    abel

theorem gt53Last_corner (N : gtPrimeMod) {d : ℕ} (ω : Fin d → Bool)
    (y h : Fin d → gtMod N) :
    gtCorner N (q:=d) ω (y, fun j => y j + h j) = fun j => y j + if ω j then h j else 0 := by
  funext j
  simp only [gtCorner, Nat.sub_self, Nat.sub_zero, Nat.zero_le, and_true, j.isLt, dite_true]
  cases ω j <;> simp

theorem gt53Last_sqrt_prod {d : ℕ} (i : Fin d) (g : (Fin d → Bool) → ℝ)
    (h₀ : ∀ w, 0 ≤ g w)
    (hi : ∀ w z : Fin d → Bool, (∀ j ≠ i, w j = z j) → g w = g z) :
    (∏ w : Fin d → Bool, Real.sqrt (g w)) =
      ∏ w ∈ (Finset.univ : Finset (Fin d → Bool)).filter (fun w => w i = false), g w := by
  classical
  let E := Equiv.funSplitAt i Bool
  let S := {j : Fin d // j ≠ i} → Bool
  let R : {w : Fin d → Bool // w i = false} ≃ S := {
    toFun w j := w.val j.val
    invFun u := ⟨E.symm (false,u), by exact congrArg Prod.fst (E.apply_symm_apply (false,u))⟩
    left_inv w := by
      apply Subtype.ext
      apply E.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext w.property.symm rfl
    right_inv u := by exact congrArg Prod.snd (E.apply_symm_apply (false,u)) }
  have hh (b : Bool) (u : S) : g (E.symm (b,u)) = g (E.symm (false,u)) := by
    apply hi
    intro j hj
    exact (congrFun (congrArg Prod.snd (E.apply_symm_apply (b,u))) ⟨j,hj⟩).trans
      (congrFun (congrArg Prod.snd (E.apply_symm_apply (false,u))) ⟨j,hj⟩).symm
  rw [← E.symm.prod_comp (fun w => Real.sqrt (g w)), Fintype.prod_prod_type]
  have hq (u : S) : Real.sqrt (g (E.symm (false,u))) * Real.sqrt (g (E.symm (false,u))) =
      g (E.symm (false,u)) := Real.mul_self_sqrt (h₀ _)
  simp only [hh, Fintype.prod_bool, ← Finset.prod_mul_distrib, hq, gt55Filter_prod]
  exact R.symm.prod_comp (fun w => g w.val)

noncomputable def gt53Last_arg (N : gtPrimeMod) {d : ℕ} (a : Fin (d+1) → ℤ)
    (x : gtMod N) (y : Fin d → gtMod N) (h : Fin (d+1) → gtMod N)
    (i : Fin (d+1)) (ω : Fin (d+1) → Bool) : gtMod N :=
  ∑ j, (1 - (a i : gtMod N) / (a j : gtMod N)) * (gtCubeFibre N x y j + if ω j then h j else 0)

theorem gt53Last_arg_indep (N : gtPrimeMod) {d : ℕ} (a : Fin (d+1) → ℤ)
    (x : gtMod N) (y : Fin d → gtMod N) (h : Fin (d+1) → gtMod N)
    (i : Fin (d+1)) (ha : (a i : gtMod N) ≠ 0)
    (w z : Fin (d+1) → Bool) (h₁ : ∀ j ≠ i, w j = z j) :
    gt53Last_arg N a x y h i w = gt53Last_arg N a x y h i z := by
  unfold gt53Last_arg
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst j
    simp [ha]
  · rw [h₁ _ hji]

theorem gt53_J_last (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (c : Fin k → ℤ)
    (hc0 : c (gt53Zero hk) = 0) (hc : ∀ j, (c (gt53Tail hk j) : gtMod N) ≠ 0)
    (ν : gtMod N → ℝ) (hν : ∀ x, 0 ≤ ν x) (f : Fin k → gtMod N → ℝ) :
    gtJ N k (k-1) ν (gt53Phi N hk c) f =
      gt53Weighted N (fun j => c (gt53Tail hk j)) ν (f (gt53Zero hk)) := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k-2, by omega⟩
  let a : Fin (d+1) → ℤ := fun j => c (gt53Tail hk j)
  let F : gtMod N → ℝ := f (gt53Zero hk)
  let U := (Finset.univ : Finset (Fin (d+1) → Bool))
  let W := fun (x : gtMod N) (h : Fin (d+1) → gtMod N) (y : Fin d → gtMod N) =>
    ∏ i : Fin (d+1), ∏ ω ∈ U.filter (fun ω => ω i = false), ν (gt53Last_arg N a x y h i ω)
  let B := fun (x : gtMod N) (h : Fin (d+1) → gtMod N) => ∏ ω : Fin (d+1) → Bool, F (gtCubePoint N x h ω)
  let E := gt53Last_args N d
  have hE (z : (gtMod N × (Fin (d+1) → gtMod N)) × (Fin d → gtMod N)) (ω : Fin (d+1) → Bool) :
      gtCorner N ω (E z) = fun j => gtCubeFibre N z.1.1 z.2 j + if ω j then z.1.2 j else 0 :=
    gt53Last_corner N ω (gtCubeFibre N z.1.1 z.2) z.1.2
  have hzero (z : (gtMod N × (Fin (d+1) → gtMod N)) × (Fin d → gtMod N)) (ω : Fin (d+1) → Bool) :
      gt53Phi N hk c (gt53Zero hk) (gtCorner N ω (E z)) = gtCubePoint N z.1.1 z.1.2 ω := by
    rw [hE, gt53Phi, hc0]
    simp only [Int.cast_zero, zero_div, sub_zero, one_mul, Finset.sum_add_distrib, gtCubePoint]
    change (∑ j : Fin (d+1), gtCubeFibre N z.1.1 z.2 j) + (∑ j : Fin (d+1), if ω j then z.1.2 j else 0) = _
    rw [gt53Last_fibre_sum N d z.1.1 z.2]
  have htail (z : (gtMod N × (Fin (d+1) → gtMod N)) × (Fin d → gtMod N)) (ω : Fin (d+1) → Bool)
      (i : Fin (d+1)) : gt53Phi N hk c (gt53Tail hk i) (gtCorner N ω (E z)) = gt53Last_arg N a z.1.1 z.2 z.1.2 i ω := by
    rw [hE]
    rfl
  have hsplit (z : (gtMod N × (Fin (d+1) → gtMod N)) × (Fin d → gtMod N)) (ω : Fin (d+1) → Bool) :
      (∏ i : Fin (d+2), if i.val < d+2-(d+1) then f i (gt53Phi N hk c i (gtCorner N ω (E z)))
        else Real.sqrt (ν (gt53Phi N hk c i (gtCorner N ω (E z))))) =
      F (gtCubePoint N z.1.1 z.1.2 ω) * ∏ i : Fin (d+1), Real.sqrt (ν (gt53Last_arg N a z.1.1 z.2 z.1.2 i ω)) := by
    rw [Fin.prod_univ_succ, show d+2-(d+1)=1 by omega]
    simp only [Fin.val_zero, Nat.zero_lt_one, ite_true, Fin.val_succ, Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)), ite_false]
    have hz : (0 : Fin (d+2)) = gt53Zero hk := rfl
    rw [hz,hzero]
    have hh (i : Fin (d+1)) : gt53Phi N hk c i.succ (gtCorner N ω (E z)) =
        gt53Last_arg N a z.1.1 z.2 z.1.2 i ω := htail z ω i
    simp only [hh, F]
  have hsq (z : (gtMod N × (Fin (d+1) → gtMod N)) × (Fin d → gtMod N)) (i : Fin (d+1)) :
      (∏ ω : Fin (d+1) → Bool, Real.sqrt (ν (gt53Last_arg N a z.1.1 z.2 z.1.2 i ω))) =
        ∏ ω ∈ U.filter (fun ω => ω i = false), ν (gt53Last_arg N a z.1.1 z.2 z.1.2 i ω) := by
    apply gt53Last_sqrt_prod i (fun ω => ν (gt53Last_arg N a z.1.1 z.2 z.1.2 i ω)) (fun _ => hν _)
    intro ω ω' h₁
    rw [gt53Last_arg_indep N a z.1.1 z.2 z.1.2 i (hc i) ω ω' h₁]
  let g : ((Fin (d+1) → gtMod N) × (Fin (d+1) → gtMod N)) → ℝ :=
    fun v => ∏ ω : Fin (d+1) → Bool, ∏ i : Fin (d+2),
      let x := gt53Phi N hk c i (gtCorner N ω v)
      if i.val < d+2-(d+1) then f i x else Real.sqrt (ν x)
  change gtAvg _ g = _
  rw [← gtAvg_equiv E g]
  have hmain (z : (gtMod N × (Fin (d+1) → gtMod N)) × (Fin d → gtMod N)) :
      (∏ ω : Fin (d+1) → Bool, ∏ i : Fin (d+2),
        let x := gt53Phi N hk c i (gtCorner N ω (E z))
        if i.val < d+2-(d+1) then f i x else Real.sqrt (ν x)) = W z.1.1 z.1.2 z.2 * B z.1.1 z.1.2 := by
    simp only [hsplit, Finset.prod_mul_distrib]
    rw [Finset.prod_comm (f := fun ω i => Real.sqrt (ν (gt53Last_arg N a z.1.1 z.2 z.1.2 i ω))), mul_comm]
    simp only [hsq, W, B]
  change (gtAvg _ fun z => ∏ ω : Fin (d+1) → Bool, ∏ i : Fin (d+2),
        let x := gt53Phi N hk c i (gtCorner N ω (E z))
        if i.val < d+2-(d+1) then f i x else Real.sqrt (ν x)) = _
  simp only [hmain]
  rw [gtAvg_prod]
  unfold gt53Weighted
  apply congrArg (gtAvg _)
  funext xh
  change (gtAvg (Fin d → gtMod N) fun y => W xh.1 xh.2 y * B xh.1 xh.2) =
    (gtAvg (Fin d → gtMod N) fun y => W xh.1 xh.2 y) * B xh.1 xh.2
  simp_rw [mul_comm (W _ _ _) (B _ _)]
  rw [gtAvg_mul, mul_comm]

theorem gt53_fibre_castSucc (N : gtPrimeMod) {d : ℕ} (x : gtMod N) (y : Fin d → gtMod N)
    (j : Fin d) : gtCubeFibre N (d := d+1) x y j.castSucc = y j := by
  simp [gtCubeFibre, show j.val < d from j.isLt]

theorem gt53_fibre_last (N : gtPrimeMod) {d : ℕ} (x : gtMod N) (y : Fin d → gtMod N) :
    gtCubeFibre N (d := d+1) x y (Fin.last d) = x - ∑ j, y j := by
  simp [gtCubeFibre]

theorem gt53_sum_fibre (N : gtPrimeMod) {d : ℕ} (x : gtMod N) (y : Fin d → gtMod N) :
    ∑ j : Fin (d+1), gtCubeFibre N (d := d+1) x y j = x := by
  rw [Fin.sum_univ_castSucc]
  simp only [gt53_fibre_castSucc, gt53_fibre_last]
  ring

noncomputable def gt53FibreEquiv (N : gtPrimeMod) (d : ℕ) :
    (gtMod N × (Fin d → gtMod N)) ≃ (Fin (d+1) → gtMod N) where
  toFun z := gtCubeFibre N (d := d+1) z.1 z.2
  invFun y := (∑ i, y i, fun j => y j.castSucc)
  left_inv z := Prod.ext (gt53_sum_fibre N z.1 z.2) (funext (gt53_fibre_castSucc N z.1 z.2))
  right_inv y := by
    funext j
    cases j using Fin.lastCases with
    | last =>
      change gtCubeFibre N (d := d+1) (∑ i, y i) (fun j => y j.castSucc) (Fin.last d) = _
      calc
        _ = (∑ i, y i) - ∑ j : Fin d, y j.castSucc := gt53_fibre_last N _ _
        _ = _ := by rw [Fin.sum_univ_castSucc]; ring
    | cast j => exact gt53_fibre_castSucc N _ _ j

theorem gt53_tail_value {k : ℕ} (hk : 3 ≤ k) (j : Fin (k-1)) :
    (gt53Tail hk j).val = j.val + 1 := rfl

theorem gt53_tail_nonzero {k : ℕ} (hk : 3 ≤ k) (j : Fin (k-1)) :
    gt53Tail hk j ≠ gt53Zero hk := by
  intro h
  have H := congrArg Fin.val h
  simp [gt53Tail, gt53Zero] at H

theorem gt53Phi_identity (N : gtPrimeMod) {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℤ)
    (i : Fin k) (y : Fin (k-1) → gtMod N) :
    gt53Phi N hk c i y = (∑ j, y j) + (c i : gtMod N) * (-(∑ j, y j / (c (gt53Tail hk j) : gtMod N))) := by
  have h (j : Fin (k-1)) :
      (1 - (c i : gtMod N) / (c (gt53Tail hk j) : gtMod N))* y j =
        y j - (c i : gtMod N) * (y j / (c (gt53Tail hk j) : gtMod N)) := by
    simp only [div_eq_mul_inv]
    ring
  unfold gt53Phi
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_neg, sub_eq_add_neg]

theorem gt53Phi_invariant (N : gtPrimeMod) {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℤ)
    (hc : ∀ j, (c (gt53Tail hk j) : gtMod N) ≠ 0) :
      ∀ i : Fin k, i.val ≠ 0 → ∀ y z : Fin (k-1) → gtMod N,
      (∀ j : Fin (k-1), j.val + 1 ≠ i.val → y j = z j) → gt53Phi N hk c i y = gt53Phi N hk c i z := by
  intro i hi y z h
  unfold gt53Phi
  apply Finset.sum_congr rfl
  intro j _
  by_cases H : j.val + 1 = i.val
  · have he : gt53Tail hk j = i := Fin.ext H
    have hh := hc j
    rw [he] at hh ⊢
    rw [div_self hh, sub_self, zero_mul, zero_mul]
  · rw [h j H]

theorem gt53_J_zero (N : gtPrimeMod) (k : ℕ) (ν : gtMod N → ℝ)
    (φ : Fin k → (Fin (k-1) → gtMod N) → gtMod N) (f : Fin k → gtMod N → ℝ) :
    gtJ N k 0 ν φ f = gtAvg (Fin (k-1) → gtMod N) (fun y => ∏ i, f i (φ i y)) := by
  classical
  unfold gtJ
  rw [gtAvg_prod]
  have hC (z : (Fin (k-1) → gtMod N) × (Fin 0 → gtMod N)) (ω : Fin 0 → Bool) :
      gtCorner N ω z = z.1 := by
    funext j
    simp [gtCorner]
  have hu (y : Fin (k-1) → gtMod N) (r : Fin 0 → gtMod N) :
      (∏ ω : Fin 0 → Bool, ∏ i : Fin k,
        if i.val < k - 0 then f i (φ i (gtCorner N ω (y,r))) else Real.sqrt (ν (φ i (gtCorner N ω (y,r))))) =
          ∏ i, f i (φ i y) := by
    simp only [hC, Nat.sub_zero, Fin.isLt, ite_true, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, pow_zero, pow_one]
  simp only [hu, gtAvg_const]

theorem gt53_J_init (N : gtPrimeMod) (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ)
    (hc : Function.Injective fun j => (c (gt53Tail hk j) : gtMod N))
    (ν : gtMod N → ℝ) (f : Fin k → gtMod N → ℝ) :
    gtJ N k 0 ν (gt53Phi N hk c) f = gt53AP N c f := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, k = e+2 := ⟨k-2, by omega⟩
  subst k
  let a : Fin (e+1) → ℤ := fun j => c (gt53Tail hk j)
  let H : gtMod N × gtMod N → ℝ := fun xr => ∏ i, f i (xr.1 + (c i : gtMod N) * xr.2)
  rw [gt53_J_zero, gt53AP]
  change (gtAvg (Fin (e+1) → gtMod N) fun y => ∏ i, f i (gt53Phi N hk c i y)) = gtAvg _ H
  rw [← gtAvg_equiv (gt53FibreEquiv N e)]
  have hs (z : gtMod N × (Fin e → gtMod N)) :
      (∏ i, f i (gt53Phi N hk c i (gt53FibreEquiv N e z))) =
        H (z.1, -(∑ j, gtCubeFibre N (d := e+1) z.1 z.2 j / (a j : gtMod N))) := by
    simp only [H, gt53Phi_identity, gt53FibreEquiv, Equiv.coe_fn_mk, a]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun s => f i (s + (c i : gtMod N) * (-(∑ j : Fin (e+1),
      gtCubeFibre N (d:=e+1) z.1 z.2 j / (a j : gtMod N))))) (gt53_sum_fibre N z.1 z.2)
  simp only [hs]
  rw [gtAvg_prod (fun z : gtMod N × (Fin e → gtMod N) =>
    H (z.1, -(∑ j, gtCubeFibre N (d := e+1) z.1 z.2 j / (a j : gtMod N)))), gtAvg_prod H]
  have hu (x : gtMod N) := gt55Fibre_uniform N (by omega : 0 < e) a hc x (fun r => H (x,r))
  simp only [hu]

theorem gt53_coeff_shift (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ) (h : gtCoefficients k c)
    (i : Fin k) : gtCoefficients k (fun j => c (Equiv.swap (gt53Zero hk) i j) - c i) := by
  obtain ⟨a, ha, ha', σ, hσ⟩ := h
  have h₁ := hσ i
  have h₂ := (σ i).isLt
  refine ⟨a - c i, by omega, by omega, (Equiv.swap (gt53Zero hk) i).trans σ, ?_⟩
  intro j
  change c (Equiv.swap (gt53Zero hk) i j) - c i = a - c i + (σ ((Equiv.swap (gt53Zero hk) i) j)).val
  rw [hσ (Equiv.swap (gt53Zero hk) i j), hσ i]
  ring

def gt53Translate (N : gtPrimeMod) (a : gtMod N) : (gtMod N × gtMod N) ≃ (gtMod N × gtMod N) where
  toFun z := (z.1 + a*z.2, z.2)
  invFun z := (z.1 - a*z.2, z.2)
  left_inv z := Prod.ext (by simp) rfl
  right_inv z := Prod.ext (by simp) rfl

theorem gt53_ap_swap (N : gtPrimeMod) {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℤ)
    (f : Fin k → gtMod N → ℝ) (i : Fin k) :
    gt53AP N (fun j => c (Equiv.swap (gt53Zero hk) i j) - c i)
      (fun j => f (Equiv.swap (gt53Zero hk) i j)) = gt53AP N c f := by
  classical
  unfold gt53AP
  rw [← gtAvg_equiv (gt53Translate N (c i : gtMod N))]
  apply congrArg (gtAvg (gtMod N × gtMod N))
  funext z
  rw [← Equiv.prod_comp (Equiv.swap (gt53Zero hk) i)
    (fun j => f j (z.1 + (c j : gtMod N) * z.2))]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  simp only [gt53Translate, Equiv.coe_fn_mk, Int.cast_sub]
  ring

theorem gt53_eventually_coeff {k : ℕ} (hk : 3 ≤ k) (P : (Fin k → ℤ) → gtPrimeMod → Prop)
    (h : ∀ c : Fin k → ℤ, gtCoefficients k c → ∀ᶠ N in gtPrimeLimit, P c N) :
    ∀ᶠ N in gtPrimeLimit, ∀ c : Fin k → ℤ, gtCoefficients k c → P c N := by
  classical
  let S := Finset.Icc (-(k : ℤ)+1) ((k : ℤ)-1)
  let A := ↥S
  letI _ : Fintype A := inferInstanceAs (Fintype ↥S)
  let C : A × Equiv.Perm (Fin k) → Fin k → ℤ := fun z j => z.1.val + (z.2 j).val
  have hv (z : A × Equiv.Perm (Fin k)) :
      ∀ᶠ N in gtPrimeLimit, gtCoefficients k (C z) → P (C z) N := by
    by_cases H : gtCoefficients k (C z)
    · exact (h _ H).mono fun N hn _ => hn
    · exact Filter.Eventually.of_forall fun _ e => False.elim (H e)
  have hAll := Filter.eventually_all.mpr hv
  filter_upwards [hAll] with N hN
  intro c hc
  obtain ⟨a, ha, ha', σ, hσ⟩ := hc
  have haU : a ∈ Finset.Icc (-(k : ℤ)+1) ((k : ℤ)-1) := Finset.mem_Icc.mpr ⟨ha, by omega⟩
  let z : A × Equiv.Perm (Fin k) := (⟨a,haU⟩,σ)
  have e : c = C z := funext hσ
  rw [e]
  exact hN z ⟨a,ha,ha',σ,fun _ => rfl⟩

theorem gt53_eventually_coeff_cast (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ)
    (h : gtCoefficients k c) (h0 : c (gt53Zero hk) = 0) :
    ∀ᶠ N in gtPrimeLimit, (∀ j, (c (gt53Tail hk j) : gtMod N) ≠ 0) ∧
      Function.Injective (fun j => (c (gt53Tail hk j) : gtMod N)) := by
  obtain ⟨ha, ha0, haB, haD⟩ := gt55CoeffBounds k hk c h h0
  refine (gtEventuallyPrime _).2 ⟨k+1, ?_⟩
  intro N hN
  let a := fun j => c (gt53Tail hk j)
  have hs (n : ℤ) (hn : n.natAbs ≤ k) : |(n : ℝ)| < N.val := by
    have H : n.natAbs < N.val := by omega
    have H' : (n.natAbs : ℝ) < N.val := by exact_mod_cast H
    rw [Nat.cast_natAbs] at H'
    exact_mod_cast H'
  refine ⟨fun j => gtSmall_int_cast_ne_zero N _ (ha0 j) (hs _ (haB j)), ?_⟩
  intro i j H
  by_contra hij
  have hh := gtSmall_int_cast_ne_zero N (a i-a j) (sub_ne_zero.mpr (fun h => hij (ha h))) (hs _ (haD i j))
  apply hh
  push_cast
  exact sub_eq_zero.mpr H

theorem gt53_iterate (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtMeasure ν)
    (N : gtPrimeMod) (φ : Fin k → (Fin (k-1) → gtMod N) → gtMod N)
    (hφ : ∀ i : Fin k, i.val ≠ 0 → ∀ y z, (∀ j : Fin (k-1), j.val + 1 ≠ i.val → y j = z j) → φ i y = φ i z)
    (f : Fin k → gtMod N → ℝ) (hf : ∀ i x, |f i x| ≤ ν N x)
    (hP : ∀ (d : ℕ) (_hd : d ≤ k-2), gtP N k d (ν N) (φ ⟨k-d-1, by omega⟩) ≤ 2) :
    |gtJ N k 0 (ν N) φ f| ^ (2^(k-1) : ℕ) ≤
      (2 : ℝ)^(2^(k-1)-1 : ℕ) * |gtJ N k (k-1) (ν N) φ f| := by
  let J := fun d => gtJ N k d (ν N) φ f
  have h (d : ℕ) (hd : d ≤ k-1) : |J 0| ^ (2^d : ℕ) ≤ (2 : ℝ) ^ (2^d-1 : ℕ) * |J d| := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hd' : d ≤ k-2 := by omega
      let P := gtP N k d (ν N) (φ ⟨k-d-1, by omega⟩)
      have hP0 : 0 ≤ P := gtAvg_nonneg _ (fun v => Finset.prod_nonneg (fun _ _ => hν.1 _ _))
      have hn : 0 < (2 : ℕ)^d := by positivity
      have HH : |J d|^2 ≤ 2 * |J (d+1)| := by
        calc
          _ ≤ P * J (d+1) := prove_claim_18 k hk ν hν N φ hφ f hf d hd'
          _ ≤ P * |J (d+1)| := mul_le_mul_of_nonneg_left (le_abs_self _) hP0
          _ ≤ _ := mul_le_mul_of_nonneg_right (hP d hd') (abs_nonneg _)
      calc
        _ = (|J 0|^(2^d : ℕ))^2 := by rw [pow_succ (2 : ℕ) d, pow_mul]
        _ ≤ ((2 : ℝ)^(2^d-1 : ℕ) * |J d|)^2 := pow_le_pow_left₀ (by positivity) (ih (by omega)) _
        _ = (2 : ℝ)^((2^d-1)*2 : ℕ) * |J d|^2 := by rw [mul_pow, pow_mul]
        _ ≤ (2 : ℝ)^((2^d-1)*2 : ℕ) * (2 * |J (d+1)|) := mul_le_mul_of_nonneg_left HH (by positivity)
        _ = _ := by
          rw [← mul_assoc, ← pow_succ]
          congr 2
          rw [pow_succ (2 : ℕ) d]
          omega
  exact h (k-1) le_rfl

theorem gt53CubeMass_pow (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    gt73CubeMass N d f = gtGowers N d f ^ (2^d : ℕ) := by
  have h0 := gt73GowersNonneg N d hd f
  change _ = (gt73CubeMass N d f ^ (1/(2:ℝ)^d)) ^ (2^d : ℕ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  simp only [Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0), Real.rpow_one]

theorem gt53_scalar (D : ℕ) (hD : 0 < D) (J u ε : ℝ) (hu : 0 ≤ u) (hε : 0 < ε)
    (h : |J|^D ≤ (2:ℝ)^(D-1) * (u^D + (ε/2)^D)) : |J| ≤ 2*u+ε := by
  let v := max u (ε/2)
  have hv : 0 ≤ v := hu.trans (le_max_left _ _)
  have ha : |J|^D ≤ (2*v)^D := by
    calc
      _ ≤ (2:ℝ)^(D-1) * (u^D + (ε/2)^D) := h
      _ ≤ (2:ℝ)^(D-1) * (v^D + v^D) := mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ hu (le_max_left _ _) _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)) (by positivity)
      _ = (2*v)^D := by
        rw [mul_pow, ← two_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ D)]
  exact le_trans ((pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by omega : D ≠ 0)).mp ha)
    (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith) : v ≤ u + ε/2) (by norm_num) |>.trans_eq (by ring))

theorem gt53_avg_sub {α : Type} [Fintype α] (f g : α → ℝ) :
    gtAvg α (fun x => f x - g x) = gtAvg α f - gtAvg α g := by
  simp [gtAvg, Finset.sum_sub_distrib, sub_div]

theorem gt53_deweight (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ)
    (hc : gtCoefficients k c) (hc0 : c (gt53Zero hk)=0) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N in gtPrimeLimit, ∀ f : gtMod N → ℝ, (∀ x, |f x| ≤ ν N x) →
      |gt53Weighted N (fun j => c (gt53Tail hk j)) (ν N) f| ≤ gt73CubeMass N (k-1) f + η := by
  classical
  let d := k-1
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdk : d+1=k := by dsimp [d]; omega
  let a : Fin d → ℤ := fun j => c (gt53Tail hk j)
  obtain ⟨ha, ha0, haB, haD⟩ := gt55CoeffBounds k hk c hc hc0
  have hB (i : Fin d) : (a i).natAbs ≤ d+1 := by rw [hdk]; exact haB i
  have hD (i j : Fin d) : (a i - a j).natAbs ≤ d+1 := by rw [hdk]; exact haD i j
  have hν' : gtPseudorandom ν (d+1) := by simpa only [hdk] using hν
  have hV := gt55Moment_limit d 0 hd (by decide) a ha ha0 hB hD ν hν'
  have hm := prove_claim_24 k hk ν hν c hc hc0 2 (Or.inr rfl)
  have hw' := (Metric.tendsto_nhds.mp hV) 1 (by norm_num)
  have hm' := (Metric.tendsto_nhds.mp hm) (η^2/2) (by positivity)
  filter_upwards [hw',hm'] with N hw hm
  intro f hf
  let X := gtMod N × (Fin d → gtMod N)
  let B : X → ℝ := fun xh => ∏ ω : Fin d → Bool, ν N (gtCubePoint N xh.1 xh.2 ω)
  let A : X → ℝ := fun xh => ∏ ω : Fin d → Bool, f (gtCubePoint N xh.1 xh.2 ω)
  let Q : X → ℝ := fun xh => gtCubeWeight N a (ν N) xh.1 xh.2 - 1
  have hb (z : X) : 0 ≤ B z := Finset.prod_nonneg fun _ _ => hν.1.1 _ _
  have haB (z : X) : |A z| ≤ B z := by
    dsimp [A,B]
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
  have h₁ : gtAvg X B ≤ 2 := by
    have H : |gtAvg X B - 1| < 1 := by simpa only [gt55Moment, B, pow_zero, one_mul, Real.dist_eq] using hw
    linarith [(abs_lt.mp H).2]
  have h₂ : (gtAvg X fun z => B z * Q z ^ 2) ≤ η^2/2 := by
    have H : |(gtAvg X fun z => Q z ^ 2 * B z)| < η^2/2 := by
      simpa only [A, B, Q, a, gt53Tail, Real.dist_eq, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, sq_abs] using hm
    rw [show (fun z => B z * Q z ^ 2) = (fun z => Q z ^ 2 * B z) from funext fun z => mul_comm _ _]
    exact (abs_lt.mp H).2.le
  have hprod : (gtAvg X B) * (gtAvg X fun z => B z * Q z ^ 2) ≤ η^2 := by
    have H := mul_le_mul h₁ h₂ (gtAvg_nonneg _ (fun z => mul_nonneg (hb z) (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have hAbs : |(gtAvg X fun z => A z * Q z)| ≤ η :=
    (pow_le_pow_iff_left₀ (abs_nonneg _) hη.le (by decide : (2:ℕ) ≠ 0)).mp
      ((gtAvg_weighted_CS A B Q hb haB).trans hprod)
  have he : (gtAvg X fun z => A z * Q z) = gt53Weighted N a (ν N) f - gt73CubeMass N d f := by
    have E (z : X) : A z * Q z = (gtCubeWeight N a (ν N) z.1 z.2 * A z) - A z := by dsimp [Q]; ring
    simp only [E, gt53_avg_sub, gt53Weighted, gt73CubeMass, A]
    rfl
  rw [he] at hAbs
  let M := gt73CubeMass N d f
  let W := gt53Weighted N a (ν N) f
  have hm0 : 0 ≤ M := gt73GowersNonneg N d (by omega) f
  calc
    |W| = |(W-M)+M| := by rw [sub_add_cancel]
    _ ≤ |W-M| + |M| := abs_add_le _ _
    _ ≤ M+η := by rw [abs_of_nonneg hm0, add_comm M η]; exact add_le_add_left hAbs M

theorem gt53_AP_scale (N : gtPrimeMod) {k : ℕ} (c : Fin k → ℤ) (f : Fin k → gtMod N → ℝ) (C : ℝ) :
    gt53AP N c (fun i x => C * f i x) = C^k * gt53AP N c f := by
  simp only [gt53AP, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, gtAvg_mul]

theorem gt53_normalized (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ) (hc : gtCoefficients k c)
    (hc0 : c (gt53Zero hk) = 0) (ν : gtWeights) (hν : gtPseudorandom ν k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ f : Fin k → gtMod N → ℝ, (∀ i x, |f i x| ≤ ν N x) →
      |gt53AP N c f| ≤ 2 * gtGowers N (k-1) (f (gt53Zero hk)) + ε := by
  let D := 2^(k-1)
  let η := (ε/2)^D
  have hD : 0 < D := by dsimp [D]; positivity
  have hη : (0 : ℝ) < η := by dsimp [η]; positivity
  have ht (d : Fin (k-1)) : d.val ≤ k-2 := by have H := d.isLt; omega
  have hPe (d : Fin (k-1)) : ∀ᶠ N in gtPrimeLimit,
      gtP N k d.val (ν N) (gt53Phi N hk c ⟨k-d.val-1, by have H := d.isLt; omega⟩) ≤ 2 := by
    have H := gt53_P_limit k hk c hc hc0 ν hν d.val (ht d)
    filter_upwards [(Metric.tendsto_nhds.mp H) 1 (by norm_num)] with N hN
    rw [Real.dist_eq] at hN
    linarith [(abs_lt.mp hN).2]
  have hP := Filter.eventually_all.mpr hPe
  filter_upwards [gt53_eventually_coeff_cast k hk c hc hc0, gt53_deweight k hk c hc hc0 ν hν η hη, hP] with N hN hDe hP'
  intro f hf
  let φ := gt53Phi N hk c
  have h : ∀ (d : ℕ) (_hd : d ≤ k-2), gtP N k d (ν N) (φ ⟨k-d-1, by omega⟩) ≤ 2 := by
    intro d hd
    exact hP' ⟨d, by omega⟩
  have hJ := gt53_iterate k hk ν hν.1 N φ (gt53Phi_invariant N hk c hN.1) f hf h
  have h0 := gt53_J_init N k hk c hN.2 (ν N) f
  have hLast := gt53_J_last k hk N c hc0 hN.1 (ν N) (hν.1.1 N) f
  have hW := hDe (f (gt53Zero hk)) (hf _)
  change |gtJ N k 0 (ν N) φ f|^D ≤ (2:ℝ)^(D-1:ℕ)*|gtJ N k (k-1) (ν N) φ f| at hJ
  dsimp only [φ] at hJ
  rw [h0, hLast] at hJ
  rw [gt53CubeMass_pow N (k-1) (by omega)] at hW
  exact gt53_scalar D hD (gt53AP N c f) _ ε (Real.rpow_nonneg (gt73GowersNonneg N (k-1) (by omega) _) _) hε
    (hJ.trans (mul_le_mul_of_nonneg_left hW (by positivity)))

theorem gt53_each (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ c : Fin k → ℤ, gtCoefficients k c → ∀ f : Fin k → gtMod N → ℝ,
      (∀ i x, |f i x| ≤ ν N x) → ∀ i, |gt53AP N c f| ≤ 2 * gtGowers N (k-1) (f i) + ε := by
  refine gt53_eventually_coeff hk _ ?_
  intro c hc
  have hEach (i : Fin k) := gt53_normalized k hk (fun j => c (Equiv.swap (gt53Zero hk) i j) - c i)
    (gt53_coeff_shift k hk c hc i) (by simp) ν hν ε hε
  have hev := Filter.eventually_all.mpr hEach
  filter_upwards [hev] with N hN
  intro f hf i
  have H := hN i (fun j => f (Equiv.swap (gt53Zero hk) i j)) (fun j x => hf _ x)
  simpa only [gt53_ap_swap, Equiv.swap_apply_left] using H

theorem prove_claim_8 : claim_8 := by
  classical
  intro k hk ν hν
  let C := (2 : ℝ)^k
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε
  let μ : gtWeights := fun N x => (ν N x+1)/2
  have hμ : gtPseudorandom μ k := prove_claim_5 k hk ν hν
  have h := gt53_each k hk μ hμ (ε/C) (div_pos hε hC)
  filter_upwards [h] with N hN
  intro c hc f hf
  let F : Fin k → gtMod N → ℝ := fun i x => (1/2 : ℝ) * f i x
  have hF (i x) : |F i x| ≤ μ N x := by
    simp only [F, μ, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hf i x]
  have hscale (i : Fin k) : gtGowers N (k-1) (F i) = (1/2 : ℝ) * gtGowers N (k-1) (f i) :=
    gt73Gowers_scale N (k-1) (by omega) (1/2) (by norm_num) (f i)
  have hA : |gt53AP N c F| = |gt53AP N c f| / C := by
    rw [gt53_AP_scale, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^k), div_pow, one_pow]
    dsimp [C]
    ring
  have hEach (i : Fin k) : (|gt53AP N c f| - ε) / C ≤ gtGowers N (k-1) (f i) := by
    have H := hN c hc F hF i
    rw [hA,hscale] at H
    rw [sub_div]
    linarith only [H]
  have hInf : (|gt53AP N c f| - ε) / C ≤
      (Finset.univ : Finset (Fin k)).inf' (by exact ⟨gt53Zero hk, Finset.mem_univ _⟩)
        (fun i => gtGowers N (k-1) (f i)) := by
    exact Finset.le_inf' _ _ (fun i _ => hEach i)
  have H := (div_le_iff₀ hC).mp hInf
  dsimp only [gt53AP] at H
  linarith only [H]

theorem gt63_shift_uniform (N : gtPrimeMod) {d : ℕ} (ω ω' : Fin d → Bool)
    (hne : ω ≠ ω') (F : gtMod N → ℝ) :
    (gtAvg (Fin d → gtMod N) fun h => F (gtCubePoint N 0 h ω - gtCubePoint N 0 h ω')) =
      gtAvg (gtMod N) F := by
  let a : Fin d → gtMod N := fun j => (if ω j then 1 else 0) - (if ω' j then 1 else 0)
  obtain ⟨j, hj⟩ : ∃ j, ω j ≠ ω' j := by
    by_contra! nh
    exact hne (funext nh)
  have ha : a j ≠ 0 := by
    dsimp [a]
    cases h : ω j <;> cases h' : ω' j <;> simp_all
  have hEq (h : Fin d → gtMod N) : gtCubePoint N 0 h ω - gtCubePoint N 0 h ω' = gtLin a h + 0 := by
    simp only [gtCubePoint, zero_add, add_zero, ← Finset.sum_sub_distrib, gtLin]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    cases ω i <;> cases ω' i <;> simp
  simp only [hEq]
  exact gtAvg_affine_uniform N a 0 j ha F

theorem gt63_corr_moment (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (r : ℕ) (hr : 1 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      (gtAvg (Fin (k-1) → gtMod N) fun h => (gtAvg (gtMod N) fun y =>
        ∏ ω : Fin (k-1) → Bool, ν N (gtCubePoint N y h ω))^r) ≤ C := by
  classical
  let d := k - 1
  let m := 2 ^ d
  let W := Fin d → Bool
  let P := ↥(gtPairs m)
  have hm : 1 < m := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (show 2 ≤ d by dsimp [d]; omega)
    change (2 : ℕ)^2 ≤ m at h
    omega
  have hcard : Fintype.card W = m := by simp [W, m]
  let e : Fin m ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨τ, hτ₀, hτM, hτC⟩ := hν.2.2 m hm (by rfl)
  have hrℝ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : r ≠ 0 := by omega
  obtain ⟨C₀, hC₀, hCM⟩ := hτM (r : ℝ) hrℝ
  let D := (1 + (Fintype.card P : ℝ)) ^ r
  refine ⟨D * ((Fintype.card P : ℝ) * C₀) + 1, by dsimp [D]; positivity, ?_⟩
  filter_upwards [hCM, hτC] with N hM hC
  let A : (Fin d → gtMod N) → ℝ := fun h => gtAvg (gtMod N) fun y => ∏ ω : W, ν N (gtCubePoint N y h ω)
  let F : P → (Fin d → gtMod N) → ℝ := fun ij h =>
    τ N (gtCubePoint N 0 h (e ij.val.1) - gtCubePoint N 0 h (e ij.val.2))
  have hF (ij : P) (h : Fin d → gtMod N) : 0 ≤ F ij h := hτ₀ N _
  have hA (h : Fin d → gtMod N) : 0 ≤ A h := by
    exact gtAvg_nonneg _ fun y => Finset.prod_nonneg (fun w _ => hν.1.1 N _)
  have hB (h : Fin d → gtMod N) : A h ≤ ∑ ij : P, F ij h := by
    have hc := hC (fun i : Fin m => gtCubePoint N 0 h (e i))
    change (gtAvg (gtMod N) fun y => ∏ i : Fin m, ν N (y + gtCubePoint N 0 h (e i))) ≤
      ∑ ij ∈ gtPairs m, τ N (gtCubePoint N 0 h (e ij.1) - gtCubePoint N 0 h (e ij.2)) at hc
    have hprod (y : gtMod N) : (∏ i : Fin m, ν N (y + gtCubePoint N 0 h (e i))) =
        ∏ ω : W, ν N (gtCubePoint N y h ω) := by
      simpa only [gtCubePoint, zero_add] using e.prod_comp (fun w => ν N (gtCubePoint N y h w))
    simp only [hprod] at hc
    rw [← Finset.sum_coe_sort (gtPairs m) (fun ij => τ N (gtCubePoint N 0 h (e ij.1) - gtCubePoint N 0 h (e ij.2)))] at hc
    exact hc
  have hFM (ij : P) : (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) ≤ C₀ := by
    have hij : ij.val.1 ≠ ij.val.2 := ne_of_lt (Finset.mem_filter.mp ij.property).2
    have hu := gt63_shift_uniform N (e ij.val.1) (e ij.val.2) (fun h => hij (e.injective h))
      (fun x => (τ N x)^r)
    change (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) = gtAvg (gtMod N) (fun x => (τ N x)^r) at hu
    rw [hu]
    simpa only [Real.rpow_natCast] using hM
  have H := gtAvg_add_family_rpow 0 (r : ℝ) (by norm_num) (by positivity) F hF
  simp only [zero_add, Real.rpow_natCast, zero_pow hr₀] at H
  change (gtAvg (Fin d → gtMod N) fun h => (∑ ij : P, F ij h)^r) ≤
    D * ∑ ij : P, (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) at H
  have hsum : (∑ ij : P, (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r)) ≤
      (Fintype.card P : ℝ) * C₀ := by
    calc
      _ ≤ ∑ _ : P, C₀ := Finset.sum_le_sum (fun ij _ => hFM ij)
      _ = _ := by simp [nsmul_eq_mul]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change (gtAvg (Fin d → gtMod N) fun h => (A h)^r) ≤ _
  calc
    _ ≤ gtAvg (Fin d → gtMod N) (fun h => (∑ ij : P, F ij h)^r) := gtAvg_mono (fun h => pow_le_pow_left₀ (hA h) (hB h) _)
    _ ≤ D * ∑ ij : P, (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) := H
    _ ≤ D * ((Fintype.card P : ℝ) * C₀) := mul_le_mul_of_nonneg_left hsum hD
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

def gt63ProductBounds : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k → ∀ m : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit, ∀ F : Fin m → gtMod N → ℝ,
      (∀ j x, |F j x| ≤ ν N x) → ∀ g : gtMod N → ℝ, gtGowers N (k-1) g ≤ 1 →
      |gtInner N g (fun x => ∏ j, gtDual N (k-1) (F j) x)| ≤ C

theorem gt63_prod_le_moment_sum {I : Type} [Fintype I] (q : ℕ) (hq : Fintype.card I ≤ q)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) : ∏ i, f i ≤ 1 + ∑ i, (f i)^q := by
  classical
  let S := insert (1 : ℝ) (Finset.univ.image f)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let M := S.max' hS
  have hM : 1 ≤ M := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hMf (i : I) : f i ≤ M := Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  calc
    _ ≤ ∏ _i : I, M := Finset.prod_le_prod₀ (fun i _ => hf i) (fun i _ => hMf i)
    _ = M ^ Fintype.card I := by simp
    _ ≤ M ^ q := pow_le_pow_right₀ hM hq
    _ ≤ 1 + ∑ i, (f i)^q := by
      have hMmem : M ∈ S := Finset.max'_mem _ _
      rcases Finset.mem_insert.mp hMmem with h1 | him
      · rw [h1, one_pow]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => pow_nonneg (hf i) q)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp him
        rw [← hi]
        have hle : (f i)^q ≤ ∑ j, (f j)^q := Finset.single_le_sum
          (fun j (_ : j ∈ Finset.univ) => pow_nonneg (hf j) q) (Finset.mem_univ i)
        linarith

theorem gt63_monomial_of_product_bounds (h : gt63ProductBounds)
    (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    {K : ℕ} (s : Fin K → ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x) →
      ∀ g : gtMod N → ℝ, gtGowers N (k-1) g ≤ 1 →
        |gtInner N g (fun x => ∏ j, (gtDual N (k-1) (F j) x) ^ s j)| ≤ C := by
  classical
  let I := (Σ j : Fin K, Fin (s j))
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  obtain ⟨C, hC, hE⟩ := h k hk ν hν m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hE] with N hN
  intro F hF g hg
  let FF : Fin m → gtMod N → ℝ := fun i => F (e i).1
  have hFF (x : gtMod N) : (∏ i, gtDual N (k-1) (FF i) x) =
      ∏ j, (gtDual N (k-1) (F j) x) ^ s j := by
    change (∏ i : Fin m, gtDual N (k-1) (F (e i).1) x) = _
    rw [e.prod_comp (fun j : I => gtDual N (k-1) (F j.1) x)]
    simp only [I, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb := hN FF (fun i x => hF (e i).1 x) g hg
  simpa only [hFF] using hb

theorem gt63_zero_Gowers (N : gtPrimeMod) (d : ℕ) :
    gtGowers N d (fun _ => 0) = 0 := by
  classical
  have hprod : (∏ _ω : Fin d → Bool, (0 : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) rfl
  simp only [gtGowers, hprod, gtAvg_const, Real.zero_rpow (by positivity : 1 / (2 : ℝ)^d ≠ 0)]

theorem gt63_eval_inner (N : gtPrimeMod) (j : ℕ) {K : ℕ}
    (P : MvPolynomial (Fin K) ℝ) (F : Fin K → gtMod N → ℝ) (g : gtMod N → ℝ) :
    gtInner N g (fun x => MvPolynomial.eval (fun i => gtDual N j (F i) x) P) =
      ∑ s ∈ P.support, P.coeff s * gtInner N g (fun x => ∏ i, (gtDual N j (F i) x) ^ s i) := by
  classical
  simp only [gtInner, MvPolynomial.eval_eq', Finset.mul_sum, gtAvg_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← gtAvg_mul]
  apply congrArg (gtAvg (gtMod N))
  funext x
  ring

theorem gt63_of_product_bounds (hl : gt63ProductBounds) : claim_20 := by
  classical
  intro k K d hk hK hd P hPd ν hν
  have hM (s : Fin K →₀ ℕ) := gt63_monomial_of_product_bounds hl k hk ν hν s
  choose C hC hCE using hM
  let B := ∑ s ∈ P.support, |P.coeff s| * C s
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (hC s).le
  refine ⟨B+1, by linarith, ?_⟩
  have hAll : ∀ᶠ N in gtPrimeLimit, ∀ s ∈ P.support, ∀ F : Fin K → gtMod N → ℝ,
      (∀ j x, |F j x| ≤ ν N x) → ∀ g : gtMod N → ℝ, gtGowers N (k-1) g ≤ 1 →
        |gtInner N g (fun x => ∏ j, (gtDual N (k-1) (F j) x) ^ s j)| ≤ C s :=
    (Filter.eventually_all_finset P.support).2 (fun s _ => hCE s)
  filter_upwards [hAll] with N hN
  intro F hF
  unfold gtDualNorm
  apply csSup_le
  · exact ⟨_, fun _ => 0, by rw [gt63_zero_Gowers]; norm_num, rfl⟩
  · intro r hr
    obtain ⟨g, hg, rfl⟩ := hr
    rw [gt63_eval_inner]
    calc
      _ ≤ ∑ s ∈ P.support, |P.coeff s * gtInner N g (fun x => ∏ j,
          (gtDual N (k-1) (F j) x) ^ s j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ B := by
        unfold B
        apply Finset.sum_le_sum
        intro s hs
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hN s hs F hF g hg) (abs_nonneg _)
      _ ≤ B+1 := by linarith

theorem gt63_Avg_exchange {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (gtAvg α fun x => gtAvg β fun y => f x y) = gtAvg β (fun y => gtAvg α (fun x => f x y)) := by
  rw [← gtAvg_prod (fun z : α × β => f z.1 z.2), ← gtAvg_prod (fun z : β × α => f z.2 z.1)]
  exact gtAvg_equiv (Equiv.prodComm α β) (fun z => f z.2 z.1)

theorem gt63_Avg_PiProduct {α : Type} [Fintype α] {m : ℕ} (g : Fin m → α → ℝ) :
    (gtAvg (Fin m → α) fun x => ∏ i, g i (x i)) = ∏ i, gtAvg α (g i) := by
  classical
  induction m with
  | zero => simp [gtAvg_const]
  | succ m ih =>
    rw [← gtAvg_equiv (gtConsEquiv α m), Fin.prod_univ_succ]
    have hh (z : α × (Fin m → α)) : (∏ i, g i (gtConsEquiv α m z i)) =
        g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [hh]
    rw [gtAvg_prod (fun z : α × (Fin m → α) => g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j))]
    simp only [gtAvg_mul, ih]
    have e (x : α) : g 0 x * (∏ j : Fin m, gtAvg α (g j.succ)) =
        (∏ j : Fin m, gtAvg α (g j.succ)) * g 0 x := mul_comm _ _
    simp only [e, gtAvg_mul]
    exact mul_comm _ _

def gt63Zero (d : ℕ) : Fin d → Bool := fun _ => false

noncomputable def gt63Dot (N : gtPrimeMod) {d : ℕ} (ω : Fin d → Bool) (h : Fin d → gtMod N) :
    gtMod N := ∑ i, if ω i then h i else 0

theorem gt63Dot_zero (N : gtPrimeMod) {d : ℕ} (h : Fin d → gtMod N) : gt63Dot N (gt63Zero d) h = 0 := by
  simp [gt63Dot, gt63Zero]

theorem gt63Dot_add (N : gtPrimeMod) {d : ℕ} (ω : Fin d → Bool) (b h : Fin d → gtMod N) :
    gt63Dot N ω (b+h) = gt63Dot N ω b + gt63Dot N ω h := by
  unfold gt63Dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases ω j <;> simp

noncomputable def gt63CubeAvg (N : gtPrimeMod) {d : ℕ} (g : (Fin d → Bool) → gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh => ∏ ω, g ω (gtCubePoint N xh.1 xh.2 ω))

noncomputable def gt63ShiftProd (N : gtPrimeMod) {d m : ℕ} (F : Fin m → gtMod N → ℝ)
    (H : Fin m → Fin d → gtMod N) (ω : Fin d → Bool) (x : gtMod N) : ℝ :=
  ∏ j, F j (x + gt63Dot N ω (H j))

noncomputable def gt63TestCube (N : gtPrimeMod) {d m : ℕ} (F : Fin m → gtMod N → ℝ)
    (H : Fin m → Fin d → gtMod N) (g : gtMod N → ℝ) (ω : Fin d → Bool) (x : gtMod N) : ℝ :=
  if ω = gt63Zero d then g x else gt63ShiftProd N F H ω x

theorem gt63_shifted_dual (N : gtPrimeMod) (d : ℕ) (F : gtMod N → ℝ) (x : gtMod N)
    (h : Fin d → gtMod N) : gtDual N d F x = (gtAvg (Fin d → gtMod N) fun b =>
      ∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).erase (gt63Zero d),
        F (gtCubePoint N x h ω + gt63Dot N ω b)) := by
  unfold gtDual
  rw [← gtAvg_equiv (Equiv.addRight h)]
  apply congrArg (gtAvg (Fin d → gtMod N))
  funext b
  apply Finset.prod_congr rfl
  intro ω _
  congr 1
  change x + gt63Dot N ω (b+h) = (x+gt63Dot N ω h)+gt63Dot N ω b
  rw [gt63Dot_add]
  abel

theorem gt63_cube_pairing_eq (N : gtPrimeMod) (d m : ℕ) (F : Fin m → gtMod N → ℝ) (g : gtMod N → ℝ) :
    gtInner N g (fun x => ∏ j, gtDual N d (F j) x) =
      gtAvg (Fin m → Fin d → gtMod N) (fun H => gt63CubeAvg N (gt63TestCube N F H g)) := by
  classical
  let U := (Finset.univ : Finset (Fin d → Bool)).erase (gt63Zero d)
  let T := gtMod N × (Fin d → gtMod N)
  let B := Fin m → Fin d → gtMod N
  let G := fun (z : T) (j : Fin m) (b : Fin d → gtMod N) =>
    ∏ ω ∈ U, F j (gtCubePoint N z.1 z.2 ω + gt63Dot N ω b)
  have hEq (z : T) (H : B) : g z.1 * (∏ j, G z j (H j)) =
      ∏ ω : Fin d → Bool, gt63TestCube N F H g ω (gtCubePoint N z.1 z.2 ω) := by
    have hP := Finset.mul_prod_erase (Finset.univ : Finset (Fin d → Bool))
      (fun ω => gt63TestCube N F H g ω (gtCubePoint N z.1 z.2 ω)) (Finset.mem_univ (gt63Zero d))
    rw [← hP]
    have hz : gtCubePoint N z.1 z.2 (gt63Zero d) = z.1 := by simp [gtCubePoint, gt63Zero]
    simp only [gt63TestCube, ite_true, hz, G, gt63ShiftProd]
    rw [Finset.prod_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro ω hω
    rw [ite_eq_right (Finset.mem_erase.mp hω).1]
  calc
    _ = gtAvg T (fun z => g z.1 * ∏ j, gtDual N d (F j) z.1) := by
      rw [gtAvg_prod (fun z : T => g z.1 * ∏ j, gtDual N d (F j) z.1)]
      simp only [gtInner, gtAvg_const]
    _ = gtAvg T (fun z => g z.1 * ∏ j, gtAvg (Fin d → gtMod N) (G z j)) := by
      have hd (z : T) (j : Fin m) : gtDual N d (F j) z.1 = gtAvg (Fin d → gtMod N) (G z j) :=
        gt63_shifted_dual N d (F j) z.1 z.2
      simp only [hd]
    _ = gtAvg T (fun z => gtAvg B (fun H => g z.1 * ∏ j, G z j (H j))) := by
      simp only [gtAvg_mul]
      apply congrArg (gtAvg T)
      funext z
      exact congrArg (fun v => g z.1 * v) (gt63_Avg_PiProduct (G z)).symm
    _ = _ := by
      rw [gt63_Avg_exchange]
      simp only [hEq, gt63CubeAvg]
      rfl

theorem gt63_prod_le_moments {ι : Type} [DecidableEq ι] (S : Finset ι) (D : ℕ)
    (hD : S.card ≤ D) (g : ι → ℝ) (hg : ∀ j ∈ S, 0 ≤ g j) :
    (∏ j ∈ S, g j) ≤ 1 + ∑ j ∈ S, g j ^ D := by
  classical
  have hCD : Fintype.card ↥S ≤ D := by simpa using hD
  have H := gt63_prod_le_moment_sum D hCD (fun i : ↥S => g i.val) (fun i => hg _ i.property)
  rw [← Finset.prod_coe_sort (s := S) g, ← Finset.sum_coe_sort (s := S) (fun i => g i ^ D)]
  exact H

noncomputable def gt63CubeCorrelation (N : gtPrimeMod) {d : ℕ} (ν : gtMod N → ℝ)
    (h : Fin d → gtMod N) : ℝ := gtAvg (gtMod N) fun y => ∏ w : Fin d → Bool, ν (gtCubePoint N y h w)

theorem gt63_moment_at_vertex (N : gtPrimeMod) (d m : ℕ) (ν : gtMod N → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (F : Fin m → gtMod N → ℝ) (hF : ∀ j x, |F j x| ≤ ν x)
    (ω : Fin d → Bool) (hω : ω ≠ gt63Zero d) :
    (gtAvg (Fin m → Fin d → gtMod N) (fun H => gt73CubeMass N d (gt63ShiftProd N F H ω))) ≤
      gtAvg (Fin d → gtMod N) (fun h => (gt63CubeCorrelation N ν h)^m) := by
  classical
  let T := gtMod N × (Fin d → gtMod N)
  let B := Fin m → Fin d → gtMod N
  let L := fun (z : T) (b : Fin d → gtMod N) =>
    ∏ w : Fin d → Bool, ν (gtCubePoint N z.1 z.2 w + gt63Dot N ω b)
  have hp (z : T) (H : B) :
      (∏ w : Fin d → Bool, gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w)) ≤ ∏ j, L z (H j) := by
    calc
      _ ≤ |∏ w : Fin d → Bool, gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w)| := le_abs_self _
      _ = ∏ w : Fin d → Bool, ∏ j, |F j (gtCubePoint N z.1 z.2 w + gt63Dot N ω (H j))| := by
        simp only [gt63ShiftProd, Finset.abs_prod]
      _ ≤ ∏ w : Fin d → Bool, ∏ j, ν (gtCubePoint N z.1 z.2 w + gt63Dot N ω (H j)) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        intro w _
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hF _ _)
      _ = _ := by unfold L; rw [Finset.prod_comm]
  have hl (z : T) : gtAvg (Fin d → gtMod N) (L z) = gt63CubeCorrelation N ν z.2 := by
    let R := fun u : gtMod N => ∏ w : Fin d → Bool, ν (gtCubePoint N (z.1+u) z.2 w)
    have he (b : Fin d → gtMod N) : L z b = R (gt63Dot N ω b) := by
      unfold L R
      apply Finset.prod_congr rfl
      intro w _
      congr 1
      simp only [gtCubePoint]
      abel
    rw [show L z = (fun b => R (gt63Dot N ω b)) from funext he]
    have huv := gt63_shift_uniform N ω (gt63Zero d) hω R
    have hz (b : Fin d → gtMod N) : gtCubePoint N 0 b ω - gtCubePoint N 0 b (gt63Zero d) = gt63Dot N ω b := by
      simp [gt63Dot, gtCubePoint, gt63Zero]
    simp only [hz] at huv
    rw [huv]
    exact gtAvg_equiv (Equiv.addLeft z.1) (fun x => ∏ w : Fin d → Bool, ν (gtCubePoint N x z.2 w))
  calc
    _ = gtAvg T (fun z => gtAvg B (fun H => ∏ w : Fin d → Bool,
      gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w))) := by
        unfold gt73CubeMass
        exact gt63_Avg_exchange (fun (H : B) (z : T) => ∏ w : Fin d → Bool,
          gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w))
    _ ≤ gtAvg T (fun z => gtAvg B (fun H => ∏ j, L z (H j))) :=
        gtAvg_mono fun z => gtAvg_mono fun H => hp z H
    _ = gtAvg T (fun z => (gt63CubeCorrelation N ν z.2)^m) := by
        simp only [B, gtAvg_pow_family, hl]
    _ = _ := by
        rw [gtAvg_prod (fun z : T => (gt63CubeCorrelation N ν z.2)^m)]
        simp only [gtAvg_const]

theorem gt63_corr_moment_all (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      (gtAvg (Fin (k-1) → gtMod N) fun h => (gt63CubeCorrelation N (ν N) h)^m) ≤ C := by
  cases m with
  | zero => exact ⟨1,by norm_num,Filter.Eventually.of_forall fun N => by simp [gtAvg_const]⟩
  | succ r => exact gt63_corr_moment k hk ν hν (r+1) (by omega)

theorem gt63_product_bounds : gt63ProductBounds := by
  classical
  intro k hk ν hν m
  let d := k-1
  have hd : 1 ≤ d := by dsimp [d]; omega
  let D := 2^d
  let Ω := Fin d → Bool
  let U : Finset Ω := Finset.univ.erase (gt63Zero d)
  have hcard : U.card ≤ D := by simpa [Ω,D] using U.card_le_univ
  obtain ⟨C,hC,h⟩ := gt63_corr_moment_all k hk ν hν m
  refine ⟨1 + (U.card : ℝ)*C,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro F hF g hg
  let B := Fin m → Fin d → gtMod N
  let Q : B → Ω → ℝ := fun H ω => gtGowers N d (gt63ShiftProd N F H ω)
  have hQ (H : B) (ω : Ω) : 0 ≤ Q H ω := Real.rpow_nonneg (gt73GowersNonneg N d hd _) _
  have hm (ω : Ω) (hω : ω ∈ U) : (gtAvg B fun H => Q H ω ^ D) ≤ C := by
    have he (H : B) : Q H ω ^ D = gt73CubeMass N d (gt63ShiftProd N F H ω) :=
      (gt53CubeMass_pow N d hd _).symm
    rw [show (fun H => Q H ω ^ D) = (fun H => gt73CubeMass N d (gt63ShiftProd N F H ω)) from funext he]
    exact (gt63_moment_at_vertex N d m (ν N) (hν.1.1 N) F hF ω (Finset.mem_erase.mp hω).1).trans hN
  have hp (H : B) : |gt63CubeAvg N (gt63TestCube N F H g)| ≤ 1 + ∑ ω ∈ U, (Q H ω)^D := by
    have HCS : |gt63CubeAvg N (gt63TestCube N F H g)| ≤ ∏ ω : Ω, gtGowers N d (gt63TestCube N F H g ω) :=
      gt61GeneralCS N d hd _
    have he := Finset.mul_prod_erase (Finset.univ : Finset Ω)
      (fun ω => gtGowers N d (gt63TestCube N F H g ω)) (Finset.mem_univ (gt63Zero d))
    rw [← he] at HCS
    have h0 : gt63TestCube N F H g (gt63Zero d) = g := by
      funext x
      simp [gt63TestCube]
    have hq (ω : Ω) (hω : ω ∈ U) : gtGowers N d (gt63TestCube N F H g ω) = Q H ω := by
      have H := (Finset.mem_erase.mp hω).1
      apply congrArg (gtGowers N d)
      funext x
      simp [gt63TestCube, H]
    rw [h0, Finset.prod_congr rfl hq] at HCS
    refine HCS.trans ?_
    refine (mul_le_mul_of_nonneg_right hg (Finset.prod_nonneg fun i _ => hQ H i)).trans ?_
    rw [one_mul]
    exact gt63_prod_le_moments U D hcard (Q H) (fun i _ => hQ H i)
  rw [gt63_cube_pairing_eq]
  calc
    _ ≤ gtAvg B (fun H => |gt63CubeAvg N (gt63TestCube N F H g)|) := gt73AbsAvg _
    _ ≤ gtAvg B (fun H => 1 + ∑ ω ∈ U, Q H ω ^ D) := gtAvg_mono hp
    _ = 1 + ∑ ω ∈ U, gtAvg B (fun H => Q H ω ^ D) := by rw [gtAvg_add, gtAvg_const, gtAvg_sum]
    _ ≤ 1 + (U.card : ℝ)*C := by
      apply add_le_add le_rfl
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hm

theorem prove_claim_20 : claim_20 := gt63_of_product_bounds gt63_product_bounds

noncomputable def gt62Projection (k K : ℕ) (j : Fin K) : ContinuousMap (Fin K → gtDualInterval k) ℝ :=
  ⟨fun x => (x j : ℝ), continuous_subtype_val.comp (continuous_apply j)⟩

noncomputable def gt62PolyMap (k K : ℕ) :
    MvPolynomial (Fin K) ℝ →ₐ[ℝ] ContinuousMap (Fin K → gtDualInterval k) ℝ :=
  MvPolynomial.aeval (gt62Projection k K)

theorem gt62PolyMap_apply (k K : ℕ) (P : MvPolynomial (Fin K) ℝ) (x : Fin K → gtDualInterval k) :
    gt62PolyMap k K P x = MvPolynomial.eval (fun j => (x j : ℝ)) P := by
  let ev := ContinuousMap.evalAlgHom ℝ ℝ x
  have h := MvPolynomial.comp_aeval_apply (f := gt62Projection k K) ev P
  exact h

theorem gt62PolyApprox (k K : ℕ) (Φ : ContinuousMap (Fin K → gtDualInterval k) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin K) ℝ, ∀ x, |Φ x - MvPolynomial.eval (fun j => (x j : ℝ)) P| < ε := by
  classical
  let _ : CompactSpace (gtDualInterval k) := isCompact_iff_compactSpace.mp (by unfold gtDualInterval; exact isCompact_Icc)
  let E := (gt62PolyMap k K).range
  have Hsep : E.SeparatesPoints := by
    intro x y hxy
    have H : ∃ j : Fin K, x j ≠ y j := by
      by_contra! H
      exact hxy (funext H)
    obtain ⟨j,hj⟩ := H
    refine ⟨gt62Projection k K j, ?_, ?_⟩
    · exact ⟨gt62Projection k K j, ⟨MvPolynomial.X j, by simp [gt62PolyMap]⟩, rfl⟩
    · exact fun h => hj (Subtype.ext h)
  have hDense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints E Hsep
  have hMem : Φ ∈ closure (E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ)) := by
    change Φ ∈ E.topologicalClosure
    rw [hDense]
    trivial
  obtain ⟨Ψ,hΨ,hd⟩ := Metric.mem_closure_iff.mp hMem ε hε
  obtain ⟨P,rfl⟩ := hΨ
  refine ⟨P,fun x => ?_⟩
  rw [← gt62PolyMap_apply]
  rw [dist_eq_norm] at hd
  have hh := (Φ-gt62PolyMap k K P).norm_coe_le_norm x
  exact (by simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using hh.trans_lt hd)

theorem gt62TestNear (N : gtPrimeMod) (ν : gtMod N → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hMean : gtAvg (gtMod N) ν ≤ 2) (a b : gtMod N → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ x, |a x - b x| ≤ η) :
    |gtInner N (fun x => ν x - 1) a| ≤ |gtInner N (fun x => ν x - 1) b| + 3*η := by
  let u := gtInner N (fun x => ν x-1) a
  let v := gtInner N (fun x => ν x-1) b
  change |u| ≤ |v| + 3*η
  have hDiff : u-v = gtAvg (gtMod N) (fun x => (ν x-1)*(a x-b x)) := by
    simp [u,v,gtInner,gtAvg,mul_sub,Finset.sum_sub_distrib,sub_div]
  have hPoint (x : gtMod N) : |(ν x-1)*(a x-b x)| ≤ η*(ν x+1) := by
    rw [abs_mul, mul_comm |ν x-1|]
    have HH : |ν x-1| ≤ ν x+1 := abs_le.mpr ⟨by linarith [hν x], by linarith⟩
    exact mul_le_mul (hclose x) HH (abs_nonneg _) hη
  have hb : |u-v| ≤ 3*η := by
    rw [hDiff]
    apply (gt73AbsAvg _).trans ((gtAvg_mono hPoint).trans ?_)
    rw [gtAvg_mul,gtAvg_add,gtAvg_const]
    have H := mul_le_mul_of_nonneg_left (add_le_add_right hMean 1) hη
    linarith
  calc
    |u| = |v+(u-v)| := by rw [show v+(u-v)=u by ring]
    _ ≤ |v| + |u-v| := abs_add_le _ _
    _ ≤ _ := add_le_add le_rfl hb

theorem gt62Dual_scale (N : gtPrimeMod) (d : ℕ) (c : ℝ) (f : gtMod N → ℝ) (x : gtMod N) :
    gtDual N d (fun y => c*f y) x = c ^ (2^d-1 : ℕ) * gtDual N d f x := by
  classical
  let S := (Finset.univ : Finset (Fin d → Bool)).erase (fun _ => false)
  have hSc : S.card = 2^d - 1 := by
    rw [show S = Finset.univ.erase (fun _ : Fin d => false) from rfl, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hp (h : Fin d → gtMod N) :
      (∏ ω ∈ S, c*f (gtCubePoint N x h ω)) = c ^ (2^d-1 : ℕ) * ∏ ω ∈ S, f (gtCubePoint N x h ω) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,hSc]
  change (gtAvg (Fin d → gtMod N) fun h => ∏ ω ∈ S, c*f (gtCubePoint N x h ω)) = _
  simp only [hp,gtAvg_mul]
  rfl

theorem gt62PolyRescale {K : ℕ} (c : ℝ) (P : MvPolynomial (Fin K) ℝ) (x : Fin K → ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) P) =
      MvPolynomial.eval (fun j => c*x j) P := by
  simp only [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁, map_mul,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,Algebra.algebraMap_self_apply]

theorem gt62PolyNorm_of_product_bounds (hProd : gt63ProductBounds)
    (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k) {K : ℕ} (P : MvPolynomial (Fin K) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x) →
        gtDualNorm N (k-1) (fun x => MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P) ≤ C := by
  classical
  have hM (s : Fin K →₀ ℕ) := gt63_monomial_of_product_bounds hProd k hk ν hν s
  choose C hC hCE using hM
  let B := ∑ s ∈ P.support, |P.coeff s| * C s
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (hC s).le
  refine ⟨B+1, by linarith, ?_⟩
  have hAll : ∀ᶠ N in gtPrimeLimit, ∀ s ∈ P.support, ∀ F : Fin K → gtMod N → ℝ,
      (∀ j x, |F j x| ≤ ν N x) → ∀ g : gtMod N → ℝ, gtGowers N (k-1) g ≤ 1 →
        |gtInner N g (fun x => ∏ j, (gtDual N (k-1) (F j) x) ^ s j)| ≤ C s :=
    (Filter.eventually_all_finset P.support).2 (fun s _ => hCE s)
  filter_upwards [hAll] with N hN
  intro F hF
  unfold gtDualNorm
  apply csSup_le
  · exact ⟨_, fun _ => 0, by rw [gt63_zero_Gowers]; norm_num, rfl⟩
  · intro r hr
    obtain ⟨g, hg, rfl⟩ := hr
    rw [gt63_eval_inner]
    calc
      _ ≤ ∑ s ∈ P.support, |P.coeff s * gtInner N g (fun x => ∏ j,
          (gtDual N (k-1) (F j) x) ^ s j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ B := by
        unfold B
        apply Finset.sum_le_sum
        intro s hs
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hN s hs F hF g hg) (abs_nonneg _)
      _ ≤ B+1 := by linarith

theorem gt62PolyTest_of_product_bounds (hProd : gt63ProductBounds)
    (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k) {K : ℕ}
    (P : MvPolynomial (Fin K) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x + 1) →
      |gtInner N (fun x => ν N x - 1) (fun x => MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P)| < ε := by
  classical
  let ν' : gtWeights := fun N x => (ν N x + 1)/2
  have hν' : gtPseudorandom ν' k := prove_claim_5 k hk ν hν
  let c : ℝ := (2:ℝ) ^ (2^(k-1)-1 : ℕ)
  let Q := MvPolynomial.bind₁ (fun j : Fin K => MvPolynomial.C c * MvPolynomial.X j) P
  obtain ⟨B,hB,hev⟩ := gt62PolyNorm_of_product_bounds hProd k hk ν' hν' Q
  have hvanish := Metric.tendsto_nhds.mp (prove_claim_7 k hk ν hν (k-1) (by omega) le_rfl) (ε/B) (by positivity)
  filter_upwards [hev,hvanish] with N hN hU
  intro F hF
  let F' (j : Fin K) (x : gtMod N) := F j x / 2
  have hF' (j : Fin K) (x : gtMod N) : |F' j x| ≤ ν' N x := by
    dsimp [F',ν']
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (hF j x) (by norm_num)
  have hRescale (j : Fin K) (x : gtMod N) : gtDual N (k-1) (F j) x = c * gtDual N (k-1) (F' j) x := by
    have h2 : F j = fun y => 2 * F' j y := by funext y; dsimp [F']; ring
    exact (congrArg (fun f => gtDual N (k-1) f x) h2).trans (gt62Dual_scale N (k-1) 2 _ _)
  let g := fun x => ν N x-1
  let H := fun x => MvPolynomial.eval (fun j => gtDual N (k-1) (F' j) x) Q
  have heq (x : gtMod N) : MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P = H x := by
    simp only [hRescale,H,Q,gt62PolyRescale]
  have hG : 0 ≤ gtGowers N (k-1) g := Real.rpow_nonneg (gt73GowersNonneg N (k-1) (by omega) _) _
  have hG' : gtGowers N (k-1) g < ε/B := by simpa [Real.dist_eq,abs_of_nonneg hG,g] using hU
  simp only [heq]
  apply (gt73GowersPairing N (k-1) (by omega) g H).trans_lt
  exact (mul_le_mul_of_nonneg_left (hN F' hF') hG).trans_lt ((lt_div_iff₀ hB).mp hG')

theorem gt62RangeEventually (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k) :
    ∀ᶠ N in gtPrimeLimit, ∀ (f : gtMod N → ℝ), (∀ x, |f x| ≤ ν N x+1) →
      ∀ x, gtDual N (k-1) f x ∈ gtDualInterval k := by
  filter_upwards [gt61DualAbsBound k hk ν hν 1 (by norm_num)] with N hN
  intro f hf x
  have H := hN f hf x
  let e : ℕ := 2^(k-1)
  have he : e ≠ 0 := by dsimp [e]; positivity
  have hExp : e-1+1=e := Nat.sub_add_cancel (Nat.pos_of_ne_zero he)
  have hC : 1 ≤ (2:ℝ)^(e-1) := one_le_pow₀ (by norm_num)
  have hPow : (2:ℝ)^e = (2:ℝ)^(e-1)*2 :=
    (congrArg (fun t : ℕ => (2:ℝ)^t) hExp.symm).trans (pow_succ _ _)
  have hBound : (2:ℝ)^(e-1) + 1 ≤ (2:ℝ)^e := by
    rw [hPow]
    linarith
  exact abs_le.mp (H.trans hBound)

theorem gt62MeanEventually (ν : gtWeights) (hν : gtMeasure ν) :
    ∀ᶠ N in gtPrimeLimit, gtAvg (gtMod N) (ν N) ≤ 2 := by
  filter_upwards [Metric.tendsto_nhds.mp hν.2 1 (by norm_num)] with N hN
  have H : |gtAvg (gtMod N) (ν N) - 1| < 1 := by simpa only [Real.dist_eq] using hN
  linarith [(abs_lt.mp H).2]

set_option maxHeartbeats 1000000 in
theorem gt62OneTest_of_product_bounds (hProd : gt63ProductBounds) (k K : ℕ) (hk : 3 ≤ k)
    (ν : gtWeights) (hν : gtPseudorandom ν k) (Φ : ContinuousMap (Fin K → gtDualInterval k) ℝ)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in gtPrimeLimit,
      ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x + 1) →
      |gtInner N (fun x => ν N x-1) (fun x => Φ fun j => gtClip k (gtDual N (k-1) (F j) x))| < ε := by
  obtain ⟨P,hP⟩ := gt62PolyApprox k K Φ (ε/6) (by positivity)
  filter_upwards [gt62RangeEventually k hk ν hν, gt62MeanEventually ν hν.1,
    gt62PolyTest_of_product_bounds hProd k hk ν hν P (ε/2) (by positivity)] with N hN hMean hPoly
  intro F hF
  let A (x : gtMod N) := Φ (fun j => gtClip k (gtDual N (k-1) (F j) x))
  let B (x : gtMod N) := MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P
  have hEval (x : gtMod N) (j : Fin K) : (gtClip k (gtDual N (k-1) (F j) x) : ℝ) = gtDual N (k-1) (F j) x :=
    gt73Clip k _ (hN (F j) (hF j) x)
  have hNear (x : gtMod N) : |A x - B x| ≤ ε/6 := by
    have H := hP (fun j => gtClip k (gtDual N (k-1) (F j) x))
    simpa only [A,B,hEval] using H.le
  have H := gt62TestNear N (ν N) (hν.1.1 N) hMean A B (ε/6) (by positivity) hNear
  have HH : |gtInner N (fun x => ν N x-1) B| < ε/2 := hPoly F hF
  change |gtInner N (fun x => ν N x-1) A| < ε
  linarith

set_option maxHeartbeats 1500000 in
theorem gt62CompactUniform_of_product_bounds (hProd : gt63ProductBounds) (k K : ℕ) (hk : 3 ≤ k)
    (ν : gtWeights) (hν : gtPseudorandom ν k) (E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ))
    (hE : IsCompact E) : gtUniformDualTests k K ν E := by
  classical
  let _ : CompactSpace (gtDualInterval k) := isCompact_iff_compactSpace.mp (by unfold gtDualInterval; exact isCompact_Icc)
  intro ε hε
  obtain ⟨T,hTs,hTf,hCover⟩ := hE.finite_cover_balls (by positivity : 0 < ε/6)
  have hCenters := (hTf.eventually_all).2 (fun Ψ _ => gt62OneTest_of_product_bounds hProd k K hk ν hν Ψ (ε/2) (by positivity))
  filter_upwards [gt62RangeEventually k hk ν hν, gt62MeanEventually ν hν.1, hCenters] with N hN hMean hTest
  intro F hF
  refine ⟨fun j => hN (F j) (hF j), ?_⟩
  intro Φ hΦ
  obtain ⟨Ψ,hΨ⟩ := Set.mem_iUnion.mp (hCover hΦ)
  obtain ⟨hΨT,hNorm⟩ := Set.mem_iUnion.mp hΨ
  have hNorm' : ‖Φ-Ψ‖ < ε/6 := by simpa only [Metric.mem_ball,dist_eq_norm] using hNorm
  let z (x : gtMod N) (j : Fin K) := gtClip k (gtDual N (k-1) (F j) x)
  have hNear (x : gtMod N) : |Φ (z x) - Ψ (z x)| ≤ ε/6 := by
    simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using ((Φ-Ψ).norm_coe_le_norm (z x)).trans hNorm'.le
  have C := gt62TestNear N (ν N) (hν.1.1 N) hMean (fun x => Φ (z x)) (fun x => Ψ (z x)) (ε/6) (by positivity) hNear
  have H : |gtInner N (fun x => ν N x-1) (fun x => Ψ (z x))| < ε/2 := hTest Ψ hΨT F hF
  change |gtInner N (fun x => ν N x-1) (fun x => Φ (z x))| < ε
  linarith

theorem gt62_of_product_bounds (hProd : gt63ProductBounds) : claim_19 := by
  intro k K hk hK ν hν
  refine ⟨fun Φ => gt62CompactUniform_of_product_bounds hProd k K hk ν hν {Φ} isCompact_singleton, ?_⟩
  exact gt62CompactUniform_of_product_bounds hProd k K hk ν hν

theorem prove_claim_19 : claim_19 := gt62_of_product_bounds gt63_product_bounds

theorem prove_claim_28 : claim_28 := gt73_of_uniform_dual_tests prove_claim_19

theorem gt35Avg_sub {α : Type} [Fintype α] (f g : α → ℝ) :
    gtAvg α (fun x => f x - g x) = gtAvg α f - gtAvg α g := by
  simp [gtAvg, Finset.sum_sub_distrib, sub_div]

theorem gt35AP_mono (N : gtPrimeMod) (k : ℕ) {f g : gtMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    gtAPAvg N k (fun _ => f) ≤ gtAPAvg N k (fun _ => g) := by
  apply gtAvg_mono
  intro z
  exact Finset.prod_le_prod₀ (fun i _ => hf _) (fun i _ => hfg _)

theorem gt35AP_singleAvg (N : gtPrimeMod) (j : gtMod N) (f : gtMod N → ℝ) :
    (gtAvg (gtMod N × gtMod N) fun z => f (z.1 + j*z.2)) = gtAvg (gtMod N) f := by
  classical
  let e : (gtMod N × gtMod N) ≃ (gtMod N × gtMod N) :=
    { toFun := fun z => (z.1 + j*z.2, z.2)
      invFun := fun z => (z.1 - j*z.2, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  have h := gtAvg_equiv e (fun z => f z.1)
  rw [gtAvg_prod (fun z : gtMod N × gtMod N => f z.1)] at h
  simpa only [e, Equiv.coe_fn_mk, gtAvg_const] using h

theorem gt35AP_bounded_L1 (N : gtPrimeMod) (k : ℕ) (f g : gtMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |gtAPAvg N k (fun _ => f) - gtAPAvg N k (fun _ => g)| ≤
      (k : ℝ) * gtAvg (gtMod N) (fun x => |f x-g x|) := by
  classical
  let X := gtMod N × gtMod N
  let L (z : X) (i : Fin k) := z.1 + (i.val : gtMod N)*z.2
  let u (z : X) (i : Fin k) := f (L z i)
  let v (z : X) (i : Fin k) := g (L z i)
  change |gtAvg X (fun z => ∏ i, u z i) - gtAvg X (fun z => ∏ i, v z i)| ≤ _
  rw [← gt35Avg_sub]
  calc
    _ ≤ gtAvg X (fun z => |(∏ i, u z i) - (∏ i, v z i)|) := gt73AbsAvg _
    _ ≤ gtAvg X (fun z => ∑ i, |u z i-v z i|) := by
      exact gtAvg_mono (fun z => gt73ProdApprox Finset.univ (u z) (v z) (fun i => hf _) (fun i => hg _))
    _ = _ := by
      rw [gtAvg_sum]
      have h (i : Fin k) : (gtAvg X fun z => |u z i - v z i|) =
          gtAvg (gtMod N) (fun x => |f x-g x|) := gt35AP_singleAvg N (i.val : gtMod N) (fun x => |f x-g x|)
      simp [h, nsmul_eq_mul]

theorem gt35DenseLift {α : Type} [Fintype α] [Nonempty α] (u : α → ℝ) (δ η : ℝ)
    (hη : 0 ≤ η) (hδ : δ ≤ 1) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1+η)
    (hm : δ-η ≤ gtAvg α u) : ∃ g : α → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ δ ≤ gtAvg α g ∧
      (∀ x, min (u x) 1 ≤ g x) ∧ (gtAvg α (fun x => g x - min (u x) 1)) ≤ 2*η := by
  let p : α → ℝ := fun x => min (u x) 1
  have hp (x : α) : 0 ≤ p x ∧ p x ≤ 1 := ⟨le_min (hu x).1 (by norm_num), min_le_right _ _⟩
  have hdist (x : α) : u x ≤ p x + η := by
    dsimp [p]
    rcases le_total (u x) 1 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; exact (hu x).2
  have hmean' : gtAvg α u ≤ gtAvg α p + η := by
    simpa only [gtAvg_add, gtAvg_const] using gtAvg_mono hdist
  have hmean : δ - 2*η ≤ gtAvg α p := by linarith
  by_cases hdense : δ ≤ gtAvg α p
  · refine ⟨p, hp, hdense, fun _ => le_rfl, ?_⟩
    change gtAvg α (fun x => p x - p x) ≤ 2*η
    simp only [sub_self, gtAvg_const]
    positivity
  · have hlt : gtAvg α p < δ := lt_of_not_ge hdense
    let a := (δ-gtAvg α p)/(1-gtAvg α p)
    have hpos : 0 < 1-gtAvg α p := by linarith
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hpos.le
    have ha1 : a ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
    let g : α → ℝ := fun x => p x + a*(1-p x)
    have hpg (x : α) : p x ≤ g x := by
      dsimp [g]
      linarith [mul_nonneg ha0 (sub_nonneg.mpr (hp x).2)]
    have hgb (x : α) : 0 ≤ g x ∧ g x ≤ 1 := by
      refine ⟨(hp x).1.trans (hpg x), ?_⟩
      dsimp [g]
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hp x).2) ha1]
    have hE : gtAvg α g = δ := by
      dsimp [g]
      rw [gtAvg_add, gtAvg_mul, gt35Avg_sub, gtAvg_const]
      have ha := div_mul_cancel₀ (δ-gtAvg α p) hpos.ne'
      change a * (1 - gtAvg α p) = δ - gtAvg α p at ha
      linarith
    refine ⟨g, hgb, hE.ge, hpg, ?_⟩
    change gtAvg α (fun x => g x - p x) ≤ 2*η
    rw [gt35Avg_sub, hE]
    linarith

theorem gt35Densify (N : gtPrimeMod) (k : ℕ) (u : gtMod N → ℝ) (δ η : ℝ)
    (hη : 0 ≤ η) (hδ : δ ≤ 1) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1+η)
    (hm : δ-η ≤ gtAvg (gtMod N) u) :
    ∃ g : gtMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ δ ≤ gtAvg (gtMod N) g ∧
      gtAPAvg N k (fun _ => g) - (k : ℝ)*(2*η) ≤ gtAPAvg N k (fun _ => u) := by
  obtain ⟨g, hg, hδg, hpg, hmass⟩ := gt35DenseLift u δ η hη hδ hu hm
  let p : gtMod N → ℝ := fun x => min (u x) 1
  have hp (x : gtMod N) : 0 ≤ p x ∧ p x ≤ 1 := ⟨le_min (hu x).1 (by norm_num), min_le_right _ _⟩
  have hpu : gtAPAvg N k (fun _ => p) ≤ gtAPAvg N k (fun _ => u) :=
    gt35AP_mono N k (fun x => (hp x).1) (fun _ => min_le_left _ _)
  have hAP := gt35AP_bounded_L1 N k g p hg hp
  have Hab (x : gtMod N) : |g x - p x| = g x - p x := abs_of_nonneg (sub_nonneg.mpr (hpg x))
  simp only [Hab] at hAP
  refine ⟨g, hg, hδg, ?_⟩
  have hE := (le_abs_self _).trans (hAP.trans (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (k : ℝ))))
  linarith

noncomputable def gt35Atom (N : gtPrimeMod) (B : Setoid (gtMod N)) (x : gtMod N) : Finset (gtMod N) := by
  classical
  exact Finset.univ.filter (B.r x)

theorem gt35Atom_mem (N : gtPrimeMod) (B : Setoid (gtMod N)) (x y : gtMod N) :
    y ∈ gt35Atom N B x ↔ B.r x y := by
  classical
  simp [gt35Atom]

theorem gt35Atom_card_pos (N : gtPrimeMod) (B : Setoid (gtMod N)) (x : gtMod N) :
    0 < (gt35Atom N B x).card :=
  Finset.card_pos.mpr ⟨x, (gt35Atom_mem N B x x).2 (B.refl x)⟩

theorem gt35Atom_eq (N : gtPrimeMod) (B : Setoid (gtMod N)) {x y : gtMod N} (h : B.r x y) :
    gt35Atom N B x = gt35Atom N B y := by
  ext z
  simp only [gt35Atom_mem]
  exact ⟨fun H => B.trans (B.symm h) H, fun H => B.trans h H⟩

theorem gt35Cond_mono (N : gtPrimeMod) (B : Setoid (gtMod N)) (f g : gtMod N → ℝ)
    (h : ∀ x, f x ≤ g x) (x : gtMod N) : gtCondAvg N B f x ≤ gtCondAvg N B g x := by
  change (∑ y ∈ gt35Atom N B x, f y) / ((gt35Atom N B x).card : ℝ) ≤
    (∑ y ∈ gt35Atom N B x, g y) / ((gt35Atom N B x).card : ℝ)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => h y)) (by positivity)

theorem gt35Cond_zero (N : gtPrimeMod) (B : Setoid (gtMod N)) (x : gtMod N) :
    gtCondAvg N B (fun _ => 0) x = 0 := by
  change (∑ _y ∈ gt35Atom N B x, (0 : ℝ)) / ((gt35Atom N B x).card : ℝ) = 0
  simp

theorem gt35Cond_sub_one (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ) (x : gtMod N) :
    gtCondAvg N B (fun y => f y - 1) x = gtCondAvg N B f x - 1 := by
  let A := gt35Atom N B x
  change (∑ y ∈ A, (f y-1)) / (A.card : ℝ) = (∑ y ∈ A, f y) / (A.card : ℝ) - 1
  have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast (gt35Atom_card_pos N B x).ne'
  simp [Finset.sum_sub_distrib, sub_div, h]

theorem gt35WeightedCond_mean (N : gtPrimeMod) (B : Setoid (gtMod N))
    (f w : gtMod N → ℝ) (hw : ∀ x y, B.r x y → w x = w y) :
    (gtAvg (gtMod N) fun x => w x * gtCondAvg N B f x) =
      gtAvg (gtMod N) (fun x => w x * f x) := by
  classical
  let A := gt35Atom N B
  let G : gtMod N → gtMod N → ℝ := fun x y =>
    if B.r x y then w x * f y / ((A x).card : ℝ) else 0
  have hExpand (x : gtMod N) : w x * gtCondAvg N B f x = ∑ y, G x y := by
    change w x * ((∑ y ∈ A x, f y) / ((A x).card : ℝ)) = _
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    simp only [A, gt35Atom, Finset.sum_filter, G]
  have hCollapse (y : gtMod N) : (∑ x, G x y) = w y * f y := by
    have hsym (x : gtMod N) : G x y = if B.r y x then w y * f y / ((A y).card : ℝ) else 0 := by
      by_cases h : B.r x y
      · have h' := B.symm h
        have hatom : A x = A y := gt35Atom_eq N B h
        simp [G, h, h', hw x y h, hatom]
      · have h' : ¬ B.r y x := fun H => h (B.symm H)
        simp [G, h, h']
    simp only [hsym, ← Finset.sum_filter]
    change (∑ _x ∈ A y, w y * f y / ((A y).card : ℝ)) = _
    have h : ((A y).card : ℝ) ≠ 0 := by exact_mod_cast (gt35Atom_card_pos N B y).ne'
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  simp only [gtAvg, hExpand]
  rw [Finset.sum_comm]
  simp only [hCollapse]

theorem gt35Structured_facts (N : gtPrimeMod) (B : Setoid (gtMod N))
    (Ω : Set (gtMod N)) (hΩ : gtMeasurable N B Ω) (f ν : gtMod N → ℝ) (δ η : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ ν x) (hm : δ ≤ gtAvg (gtMod N) f)
    (hsmall : (gtAvg (gtMod N) fun x => ν x * gtIndic N Ω x) ≤ η)
    (hbounded : ∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N B (fun y => ν y - 1) x| ≤ η) :
    let t := fun x => (1 - gtIndic N Ω x) * f x
    let u := fun x => (1 - gtIndic N Ω x) * gtCondAvg N B f x
    (∀ x, 0 ≤ t x ∧ t x ≤ f x) ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1+η) ∧
      δ-η ≤ gtAvg (gtMod N) u := by
  classical
  let w : gtMod N → ℝ := fun x => 1 - gtIndic N Ω x
  let t := fun x => w x * f x
  let u := fun x => w x * gtCondAvg N B f x
  have hw (x : gtMod N) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    exact ⟨sub_nonneg.mpr (gt73IndicBounds N Ω x).2, sub_le_self _ (gt73IndicBounds N Ω x).1⟩
  have hwmeas (x y : gtMod N) (h : B.r x y) : w x = w y := by
    simp only [w, gtIndic]
    rw [hΩ x y h]
  change (∀ x, 0 ≤ t x ∧ t x ≤ f x) ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1+η) ∧ _
  refine ⟨fun x => ⟨mul_nonneg (hw x).1 (hf x).1, mul_le_of_le_one_left (hf x).1 (hw x).2⟩, ?_, ?_⟩
  · intro x
    have hnon := gt35Cond_mono N B (fun _ => 0) f (fun y => (hf y).1) x
    rw [gt35Cond_zero] at hnon
    refine ⟨mul_nonneg (hw x).1 hnon, ?_⟩
    have hle := gt35Cond_mono N B f ν (fun y => (hf y).2) x
    have hb := (le_abs_self _).trans (hbounded x)
    rw [gt35Cond_sub_one] at hb
    change w x * (gtCondAvg N B ν x - 1) ≤ η at hb
    have hmul := mul_le_mul_of_nonneg_left hle (hw x).1
    dsimp [u]
    nlinarith only [hb, hmul, (hw x).2]
  · have hcut : (gtAvg (gtMod N) fun x => f x * gtIndic N Ω x) ≤ η :=
      (gtAvg_mono (fun x => mul_le_mul_of_nonneg_right (hf x).2 (gt73IndicBounds N Ω x).1)).trans hsmall
    have ht : gtAvg (gtMod N) t = gtAvg (gtMod N) f -
        (gtAvg (gtMod N) fun x => f x * gtIndic N Ω x) := by
      rw [← gt35Avg_sub]
      apply congrArg (gtAvg (gtMod N))
      funext x
      dsimp [t, w]
      ring
    have hE : gtAvg (gtMod N) u = gtAvg (gtMod N) t := gt35WeightedCond_mean N B f w hwmeas
    rw [hE, ht]
    linarith

theorem gt35AP_scale (N : gtPrimeMod) (k : ℕ) (a : ℝ) (F : Fin k → gtMod N → ℝ) :
    gtAPAvg N k (fun i x => a * F i x) = a^k * gtAPAvg N k F := by
  unfold gtAPAvg
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, gtAvg_mul]

theorem gt35AP_sub_split (N : gtPrimeMod) (k : ℕ) (t u : gtMod N → ℝ) :
    gtAPAvg N k (fun _ => t) - gtAPAvg N k (fun _ => u) =
      ∑ S ∈ ((Finset.univ : Finset (Fin k)).powerset.erase ∅),
        gtAPAvg N k (fun i x => if i ∈ S then t x-u x else u x) := by
  classical
  let P := (Finset.univ : Finset (Fin k)).powerset
  let F (S : Finset (Fin k)) (i : Fin k) (x : gtMod N) : ℝ :=
    if i ∈ S then t x-u x else u x
  have H (z : gtMod N × gtMod N) :
      (∏ i : Fin k, t (z.1+(i.val : gtMod N)*z.2)) =
      ∑ S ∈ P, ∏ i : Fin k, F S i (z.1+(i.val : gtMod N)*z.2) := by
    have hP := Finset.prod_add (fun i : Fin k => t (z.1+(i.val : gtMod N)*z.2)-u (z.1+(i.val : gtMod N)*z.2))
      (fun i => u (z.1+(i.val : gtMod N)*z.2)) Finset.univ
    simp only [sub_add_cancel] at hP
    rw [hP]
    apply Finset.sum_congr rfl
    intro S hS
    have hs : (Finset.univ : Finset (Fin k)).filter (fun i => i ∈ S) = S := by ext i; simp
    have ht : (Finset.univ : Finset (Fin k)).filter (fun i => i ∉ S) = Finset.univ \ S := by ext i; simp
    simp only [F, Finset.prod_ite, hs, ht]
  have hAll : gtAPAvg N k (fun _ => t) = ∑ S ∈ P, gtAPAvg N k (F S) := by
    simp only [gtAPAvg, H, gtAvg_sum]
  have hP : (∅ : Finset (Fin k)) ∈ P := by simp [P]
  have hempty : gtAPAvg N k (F ∅) = gtAPAvg N k (fun _ => u) := by simp [F]
  rw [hAll, ← hempty, ← Finset.sum_erase_add _ _ hP]
  rw [add_sub_cancel_right]

theorem gt35Sparse_compare (N : gtPrimeMod) (k : ℕ) (hk : 3 ≤ k)
    (ν t u : gtMod N → ℝ) (C θ : ℝ) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ht : ∀ x, 0 ≤ t x ∧ t x ≤ ν x) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1+θ)
    (hU : gtGowers N (k-1) (fun x => t x-u x) ≤ θ)
    (hVN : ∀ F : Fin k → gtMod N → ℝ, (∀ i x, |F i x| ≤ ν x+1) → ∀ j : Fin k,
      |gtAPAvg N k F| ≤ C * gtGowers N (k-1) (F j) + θ) :
    gtAPAvg N k (fun _ => u) - (2 : ℝ)^k*((2 : ℝ)^k*((C+1)*θ)) ≤ gtAPAvg N k (fun _ => t) := by
  classical
  let P := ((Finset.univ : Finset (Fin k)).powerset.erase ∅)
  let F (S : Finset (Fin k)) (i : Fin k) (x : gtMod N) : ℝ := if i ∈ S then t x-u x else u x
  let A := (2 : ℝ)^k * ((C+1)*θ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hEach (S : Finset (Fin k)) (hS : S ∈ P) : |gtAPAvg N k (F S)| ≤ A := by
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    let G (i : Fin k) (x : gtMod N) := (1/2 : ℝ)*F S i x
    have hG (i : Fin k) (x : gtMod N) : |G i x| ≤ ν x+1 := by
      have hν : 0 ≤ ν x := (ht x).1.trans (ht x).2
      dsimp [G, F]
      by_cases h : i ∈ S
      · rw [ite_eq_left h]
        exact abs_le.mpr ⟨by linarith [(ht x).1, (hu x).2], by linarith [(ht x).2, (hu x).1]⟩
      · rw [ite_eq_right h, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (hu x).1)]
        linarith [(hu x).2]
    have hgu : gtGowers N (k-1) (G j) ≤ θ := by
      have HE : G j = fun x => (1/2 : ℝ)*(t x-u x) := by funext x; simp [G, F, hj]
      rw [HE, gt73Gowers_scale N (k-1) (by omega) (1/2) (by norm_num)]
      linarith only [hU, hθ]
    have hbound : |gtAPAvg N k G| ≤ (C+1)*θ := by
      have HB := (hVN G hG j).trans (add_le_add (mul_le_mul_of_nonneg_left hgu hC) (le_refl θ))
      linarith only [HB]
    have H : gtAPAvg N k (F S) = (2 : ℝ)^k*gtAPAvg N k G := by
      rw [← gt35AP_scale N k 2 G]
      congr 1
      funext i x
      dsimp [G]
      ring
    rw [H, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hCard : (P.card : ℝ) ≤ (2 : ℝ)^k := by
    have H : P.card ≤ ((Finset.univ : Finset (Fin k)).powerset).card := Finset.card_le_card (Finset.erase_subset _ _)
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at H
    exact_mod_cast H
  have hAll : |gtAPAvg N k (fun _ => t) - gtAPAvg N k (fun _ => u)| ≤ (2 : ℝ)^k*A := by
    rw [gt35AP_sub_split]
    change |∑ S ∈ P, gtAPAvg N k (F S)| ≤ _
    calc
      _ ≤ ∑ S ∈ P, |gtAPAvg N k (F S)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ P, A := Finset.sum_le_sum hEach
      _ = (P.card : ℝ)*A := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hA
  dsimp [A] at hAll
  linarith only [neg_le_of_abs_le hAll]

theorem gt35_of_dense_structure (hDense : claim_4) (hStruct : claim_21) (hVn : claim_8) : claim_6 := by
  classical
  intro k hk δ hδ hδ1
  obtain ⟨c, hc, hD⟩ := hDense k (by omega) δ hδ hδ1
  refine ⟨c, hc, hD, ?_⟩
  intro ν hν ε hε
  obtain ⟨C, hC, hVN⟩ := hVn k hk ν hν
  let M : ℝ := (2 : ℝ)^k*((2 : ℝ)^k*(C+1)) + (k : ℝ)*2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let θ := min (1/2 : ℝ) (ε/(2*(M+1)))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1/2 := min_le_left _ _
  have hθM : M*θ ≤ ε/2 := by
    have hb := (le_div_iff₀ (by positivity : (0:ℝ)<2*(M+1))).mp (min_le_right (1/2) (ε/(2*(M+1))))
    nlinarith only [hb,hθ]
  let ρ := θ^(2^k : ℕ)
  have hρ : 0 < ρ := pow_pos hθ _
  have hρ1 : ρ < 1 := pow_lt_one₀ hθ.le (by linarith) (by positivity)
  have hρeq : ρ ^ (1 / (2 : ℝ)^k) = θ := by
    dsimp [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
    norm_num [Nat.cast_pow]
  filter_upwards [hStruct k hk ν hν ρ hρ hρ1 θ hθ, hVN θ hθ, hD (ε/2) (by positivity)] with N hS hV hD'
  intro f hf hfδ
  obtain ⟨B, Ω, hΩ, hsmall, hbound, hU⟩ := hS f hf
  let t := fun x => (1-gtIndic N Ω x)*f x
  let u := fun x => (1-gtIndic N Ω x)*gtCondAvg N B f x
  obtain ⟨ht, hu, hm⟩ := gt35Structured_facts N B Ω hΩ f (ν N) δ θ hf hfδ hsmall.le (fun x => (hbound x).le)
  change (∀ x, 0 ≤ t x ∧ t x ≤ f x) at ht
  change (∀ x, 0 ≤ u x ∧ u x ≤ 1+θ) at hu
  change δ-θ ≤ gtAvg (gtMod N) u at hm
  have hTU : (fun x => t x-u x) = fun x => (1-gtIndic N Ω x)*(f x-gtCondAvg N B f x) := by
    funext x
    dsimp [t,u]
    ring
  have hsm : gtGowers N (k-1) (fun x => t x-u x) ≤ θ := by rw [hTU, ← hρeq]; exact hU
  let a : Fin k → ℤ := fun i => i.val
  have ha : gtCoefficients k a := ⟨0, by omega, by omega, Equiv.refl _, by simp [a]⟩
  have haZ (i : Fin k) : (a i : gtMod N) = (i.val : gtMod N) := by simp [a]
  have hvn (F : Fin k → gtMod N → ℝ) (hF : ∀ i x, |F i x| ≤ ν N x+1) (j : Fin k) :
      |gtAPAvg N k F| ≤ C*gtGowers N (k-1) (F j)+θ := by
    have H := hV a ha F hF
    simp only [haZ] at H
    change |gtAPAvg N k F| ≤ _ at H
    have hInf : (Finset.univ : Finset (Fin k)).inf' (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
        (fun i => gtGowers N (k-1) (F i)) ≤ gtGowers N (k-1) (F j) :=
      Finset.inf'_le _ (Finset.mem_univ j)
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_left hInf hC.le) (le_refl θ))
  obtain ⟨g, hg, hgδ, hdensify⟩ := gt35Densify N k u δ θ hθ.le hδ1 hu hm
  have hsparse := gt35Sparse_compare N k hk (ν N) t u C θ hC.le hθ.le (by linarith)
    (fun x => ⟨(ht x).1, (ht x).2.trans (hf x).2⟩) hu hsm hvn
  have hT : gtAPAvg N k (fun _ => t) ≤ gtAPAvg N k (fun _ => f) :=
    gt35AP_mono N k (fun x => (ht x).1) (fun x => (ht x).2)
  have hFin := hD' g hg hgδ
  dsimp [M] at hθM
  nlinarith only [hθM, hdensify, hsparse, hT, hFin]

structure gt81State (N : gtPrimeMod) (k K : ℕ) (ν : gtWeights) (A ε η C : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ)) where
  F : Fin K → gtMod N → ℝ
  B : Fin K → Setoid (gtMod N)
  Ω : Set (gtMod N)
  major : ∀ j x, |F j x| ≤ (1+C*Real.sqrt η)*(ν N x+1)
  parts : ∀ j, gt72Spec N k ν A ε η E (fun x => gtClip k (gtDual N (k-1) (F j) x)) (B j)
  measurable : gtMeasurable N (gt73Join B) Ω
  mass : (gtAvg (gtMod N) fun x => (ν N x+1)*gtIndic N Ω x) ≤ C*Real.sqrt η
  uniform : ∀ x, |(1-gtIndic N Ω x)*gtCondAvg N (gt73Join B) (fun y => ν N y-1) x| ≤ C*Real.sqrt η

noncomputable def gt81Residual {N : gtPrimeMod} {k K : ℕ} {ν : gtWeights} {A ε η C : ℝ}
    {E : Set (ContinuousMap (gtDualInterval k) ℝ)}
    (S : gt81State N k K ν A ε η C E) (f : gtMod N → ℝ) (x : gtMod N) : ℝ :=
  (1-gtIndic N S.Ω x)*(f x-gtCondAvg N (gt73Join S.B) f x)

noncomputable def gt81Energy {N : gtPrimeMod} {k K : ℕ} {ν : gtWeights} {A ε η C : ℝ}
    {E : Set (ContinuousMap (gtDualInterval k) ℝ)}
    (S : gt81State N k K ν A ε η C E) (f : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N) (fun x => ((1-gtIndic N S.Ω x)*gtCondAvg N (gt73Join S.B) f x)^2)

noncomputable def gt81Delta (k : ℕ) (ε : ℝ) : ℝ :=
  ε / (2*((2 : ℝ)^(2^(k-1)-1 : ℕ))^2)

def gt81StepHyp : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ k K : ℕ, 3 ≤ k → ∀ A ε C : ℝ, 0 < A → 0 < ε → ε < ε₀ → 0 < C →
      ∃ η₀ C' : ℝ, 0 < η₀ ∧ 0 < C' ∧ C ≤ C' ∧
        ∀ η : ℝ, 0 < η → η < η₀ → ∀ E : Set (ContinuousMap (gtDualInterval k) ℝ), IsCompact E →
          ∀ ν : gtWeights, gtPseudorandom ν k → ∀ᶠ N in gtPrimeLimit,
            (∀ G : gtMod N → gtDualInterval k, ∃ B, gt72Spec N k ν A ε η E G B) →
              ∀ f : gtMod N → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν N x) →
              ∀ S : gt81State N k K ν A ε η C E,
                ε^(1/(2 : ℝ)^k) < gtGowers N (k-1) (gt81Residual S f) →
                ∃ T : gt81State N k (K+1) ν A ε η C' E,
                  S.Ω ⊆ T.Ω ∧
                  (∀ j : Fin K, T.F j.castSucc = S.F j ∧ T.B j.castSucc = S.B j) ∧
                  T.F (Fin.last K) = gt81Residual S f ∧
                  gt81Energy S f + gt81Delta k ε ≤ gt81Energy T f

theorem gt81_finite_stop {S : ℕ → Type} (bad : ∀ j, S j → Prop) (En : ∀ j, S j → ℝ)
    (s₀ : S 0) (h₀ : 0 ≤ En 0 s₀) (J : ℕ) (M Δ : ℝ) (hJ : M < (J : ℝ)*Δ)
    (hCap : ∀ j, j ≤ J → ∀ s : S j, En j s ≤ M)
    (hStep : ∀ j, j < J → ∀ s : S j, bad j s → ∃ t : S (j+1), En j s+Δ ≤ En (j+1) t) :
    ∃ j ≤ J, ∃ s : S j, ¬bad j s := by
  classical
  by_contra! H
  have reach (j : ℕ) (hj : j ≤ J) : ∃ s : S j, (j : ℝ)*Δ ≤ En j s := by
    induction j with
    | zero => exact ⟨s₀, by simpa using h₀⟩
    | succ j ih =>
      obtain ⟨s, hs⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨t, ht⟩ := hStep j (Nat.lt_of_succ_le hj) s (H j (Nat.le_of_succ_le hj) s)
      refine ⟨t, ?_⟩
      push_cast
      nlinarith only [hs, ht]
  obtain ⟨s, hs⟩ := reach J le_rfl
  exact (not_lt_of_ge (hs.trans (hCap J le_rfl s))) hJ

theorem gt81Energy_nonneg {N : gtPrimeMod} {k K : ℕ} {ν : gtWeights} {A ε η C : ℝ}
    {E : Set (ContinuousMap (gtDualInterval k) ℝ)} (S : gt81State N k K ν A ε η C E)
    (f : gtMod N → ℝ) : 0 ≤ gt81Energy S f := by
  unfold gt81Energy gtAvg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem gt81Energy_cap {N : gtPrimeMod} {k K : ℕ} {ν : gtWeights} {A ε η C : ℝ}
    {E : Set (ContinuousMap (gtDualInterval k) ℝ)} (S : gt81State N k K ν A ε η C E)
    (f : gtMod N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ ν N x) (hη : C*Real.sqrt η ≤ 1) :
    gt81Energy S f ≤ 4 := by
  classical
  let w : gtMod N → ℝ := fun x => 1-gtIndic N S.Ω x
  let B := gt73Join S.B
  have hw (x : gtMod N) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    exact ⟨sub_nonneg.mpr (gt73IndicBounds N S.Ω x).2, sub_le_self _ (gt73IndicBounds N S.Ω x).1⟩
  have hpoint (x : gtMod N) : (w x * gtCondAvg N B f x)^2 ≤ 4 := by
    have h0 := gt35Cond_mono N B (fun _ => (0:ℝ)) f (fun y => (hf y).1) x
    rw [gt35Cond_zero] at h0
    have h1 := mul_le_mul_of_nonneg_left (gt35Cond_mono N B f (ν N) (fun y => (hf y).2) x) (hw x).1
    have hb := (le_abs_self _).trans (S.uniform x)
    change w x * gtCondAvg N B (fun y => ν N y-1) x ≤ C*Real.sqrt η at hb
    rw [gt35Cond_sub_one] at hb
    have hc : w x * gtCondAvg N B f x ≤ 2 := by nlinarith only [hb, h1, (hw x).2, hη]
    have h0' : 0 ≤ w x * gtCondAvg N B f x := mul_nonneg (hw x).1 h0
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2 + w x * gtCondAvg N B f x by linarith)]
  calc
    gt81Energy S f ≤ gtAvg (gtMod N) (fun _ => (4 : ℝ)) := gtAvg_mono hpoint
    _ = 4 := gtAvg_const _

noncomputable def gt81Start (N : gtPrimeMod) (k : ℕ) (ν : gtWeights) (A ε η : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ))
    (hN : |gtAvg (gtMod N) (ν N) - 1| ≤ Real.sqrt η) : gt81State N k 0 ν A ε η 1 E := by
  classical
  let B : Fin 0 → Setoid (gtMod N) := fun i => Fin.elim0 i
  refine ⟨fun i => Fin.elim0 i, B, ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
  · intro x y hxy; simp
  · simp [gtIndic, gtAvg_const, Real.sqrt_nonneg]
  · intro x
    have hTop (y : gtMod N) : (gt73Join B).r x y := fun i => Fin.elim0 i
    have hc : gtCondAvg N (gt73Join B) (fun y => ν N y-1) x = gtAvg (gtMod N) (fun y => ν N y-1) := by
      have hEq : Finset.univ.filter ((gt73Join B).r x) = (Finset.univ : Finset (gtMod N)) := by
        ext y
        simp [hTop]
      unfold gtCondAvg
      rw [hEq]
      simp [gtAvgFinset, gtAvg]
    simpa [hc, gtIndic, gt35Avg_sub, gtAvg_const] using hN

theorem gt81_of_good_step (hParts : claim_27) (hStep : gt81StepHyp) : claim_21 := by
  classical
  intro k hk ν hν e he he1 ηT hηT
  obtain ⟨e₀, he₀, he₀1, hStep⟩ := hStep
  let ε := min e (e₀/2)
  have hε : 0 < ε := lt_min he (by positivity)
  have hεle : ε ≤ e := min_le_left _ _
  have hεlt : ε < e₀ := (min_le_right _ _).trans_lt (by linarith)
  have hε1 : ε < 1 := hεlt.trans_le he₀1
  obtain ⟨A, hA, hPart⟩ := hParts k hk
  let Δ := gt81Delta k ε
  have hΔ : 0 < Δ := by dsimp [Δ, gt81Delta]; positivity
  obtain ⟨J : ℕ, hJ⟩ := exists_nat_gt (4/Δ)
  have hJ' : (4 : ℝ) < (J : ℝ)*Δ := (div_lt_iff₀ hΔ).mp hJ
  let PosReal := {x : ℝ // 0 < x}
  have hChoice (j : ℕ) (c : PosReal) := hStep k j hk A ε c.val hA hε hεlt c.property
  choose η₀ C' hη₀ hC' hC'le hStep' using hChoice
  let Cs : ℕ → PosReal := Nat.rec ⟨1, by norm_num⟩ (fun j c => ⟨C' j c, hC' j c⟩)
  let b := min 1 ηT
  have hb : 0 < b := lt_min (by norm_num) hηT
  let tol (i : Fin (J+1)) := min (1/4 : ℝ) (min (η₀ i.val (Cs i.val)) ((b/((Cs i.val).val+1))^2))
  let U := (Finset.univ : Finset (Fin (J+1)))
  have hU : U.Nonempty := ⟨0, Finset.mem_univ _⟩
  let ηmin := U.inf' hU tol
  have hηmin : 0 < ηmin := by
    apply (Finset.lt_inf'_iff _).2
    intro i hi
    have hCi : 0 < (Cs i.val).val := (Cs i.val).property
    exact lt_min (by norm_num) (lt_min (hη₀ _ _) (by positivity))
  let η := ηmin / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hTol (i : Fin (J+1)) : η < tol i := by
    have hbelow : η < ηmin := by dsimp [η]; linarith
    exact hbelow.trans_le (Finset.inf'_le tol (Finset.mem_univ i))
  have hη1 : η < 1/2 := (hTol 0).trans_le ((min_le_left _ _).trans (by norm_num))
  have hηstep (i : Fin (J+1)) : η < η₀ i.val (Cs i.val) :=
    (hTol i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηsmall (i : Fin (J+1)) : (Cs i.val).val*Real.sqrt η < b := by
    have hCi : 0 < (Cs i.val).val := (Cs i.val).property
    have hsq : η < (b/((Cs i.val).val+1))^2 :=
      (hTol i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hm : 0 < b/((Cs i.val).val+1) := by positivity
    have H := Real.sqrt_lt_sqrt hη.le hsq
    rw [Real.sqrt_sq hm.le] at H
    have H' := (lt_div_iff₀ (by positivity : 0 < (Cs i.val).val+1)).mp H
    nlinarith only [H', Real.sqrt_nonneg η]
  obtain ⟨E, hE, hP⟩ := hPart ε hε hε1 η hη hη1
  have hSteps : ∀ᶠ N in gtPrimeLimit, ∀ i : Fin J,
      (∀ G : gtMod N → gtDualInterval k, ∃ B, gt72Spec N k ν A ε η E G B) →
        ∀ f : gtMod N → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν N x) →
        ∀ S : gt81State N k i.val ν A ε η (Cs i.val).val E,
          ε^(1/(2 : ℝ)^k) < gtGowers N (k-1) (gt81Residual S f) →
            ∃ T : gt81State N k (i.val+1) ν A ε η (Cs (i.val+1)).val E,
              gt81Energy S f + Δ ≤ gt81Energy T f := by
    apply Filter.eventually_all.mpr
    intro i
    have H := hStep' i.val (Cs i.val) η hη (hηstep i.castSucc) E hE ν hν
    filter_upwards [H] with N h
    intro hP f hf S hb
    obtain ⟨T, _, _, _, hT⟩ := h hP f hf S hb
    exact ⟨T, hT⟩
  have hStart : ∀ᶠ N in gtPrimeLimit, |gtAvg (gtMod N) (ν N) - 1| ≤ Real.sqrt η := by
    filter_upwards [Metric.tendsto_nhds.mp hν.1.2 _ (Real.sqrt_pos.2 hη)] with N hN
    simpa only [Real.dist_eq] using hN.le
  filter_upwards [hP ν hν, hSteps, hStart] with N hPar hSteps hStart
  intro f hf
  let S (j : ℕ) := gt81State N k j ν A ε η (Cs j).val E
  let bad (j : ℕ) (T : S j) : Prop := ε^(1/(2 : ℝ)^k) < gtGowers N (k-1) (gt81Residual T f)
  let En (j : ℕ) (T : S j) := gt81Energy T f
  let s₀ : S 0 := gt81Start N k ν A ε η E hStart
  have hCap (j : ℕ) (hj : j ≤ J) (T : S j) : En j T ≤ 4 := by
    have H : (Cs j).val * Real.sqrt η < b := hηsmall ⟨j, by omega⟩
    exact gt81Energy_cap T f hf (H.le.trans (min_le_left _ _))
  have hOne (j : ℕ) (hj : j < J) (T : S j) (hb : bad j T) :
      ∃ T' : S (j+1), En j T + Δ ≤ En (j+1) T' := hSteps ⟨j,hj⟩ hPar f hf T hb
  obtain ⟨j, hj, T, hStop⟩ := gt81_finite_stop bad En s₀ (gt81Energy_nonneg s₀ f) J 4 Δ hJ' hCap hOne
  have hSmall : (Cs j).val*Real.sqrt η < ηT := (hηsmall ⟨j, by omega⟩).trans_le (min_le_right _ _)
  refine ⟨gt73Join T.B, T.Ω, T.measurable, ?_, fun x => (T.uniform x).trans_lt hSmall, ?_⟩
  · apply lt_of_le_of_lt (le_trans ?_ T.mass) hSmall
    exact gtAvg_mono (fun x => mul_le_mul_of_nonneg_right (by linarith : ν N x ≤ ν N x+1)
      (gt73IndicBounds N T.Ω x).1)
  · exact (le_of_not_gt hStop).trans (Real.rpow_le_rpow hε.le hεle (by positivity))

noncomputable def gt72ScaleClip (k : ℕ) (a : ℝ) : ContinuousMap (gtDualInterval k) (gtDualInterval k) :=
  ⟨fun x => gtClip k (a * (x : ℝ)), by
    apply Continuous.subtype_mk
    change Continuous (fun x : gtDualInterval k => max (-gtDualRange k) (min (a * (x : ℝ)) (gtDualRange k)))
    exact continuous_const.max ((continuous_const.mul continuous_subtype_val).min continuous_const)⟩

noncomputable def gt72ScaleTests (k : ℕ) (a : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ)) : Set (ContinuousMap (gtDualInterval k) ℝ) :=
  (fun Ψ : ContinuousMap (gtDualInterval k) ℝ => Ψ.comp (gt72ScaleClip k a)) '' E

theorem gt72ScaleTests_compact (k : ℕ) (a : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ)) (hE : IsCompact E) :
    IsCompact (gt72ScaleTests k a E) :=
  hE.image (ContinuousMap.continuous_precomp (gt72ScaleClip k a))

theorem gt72_condAvg_smul (N : gtPrimeMod) (B : Setoid (gtMod N))
    (a : ℝ) (f : gtMod N → ℝ) (x : gtMod N) :
    gtCondAvg N B (fun y => a * f y) x = a * gtCondAvg N B f x := by
  unfold gtCondAvg gtAvgFinset
  rw [← Finset.mul_sum, mul_div_assoc]

theorem gt72Spec_scale_down (N : gtPrimeMod) (k : ℕ) (ν : gtWeights) (C ε η a : ℝ)
    (ha : 1 ≤ a)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ))
    (X Y : gtMod N → gtDualInterval k) (B : Setoid (gtMod N))
    (hXY : ∀ x, (Y x : ℝ) = a * (X x : ℝ)) (h : gt72Spec N k ν C ε η E Y B) :
    gt72Spec N k ν C ε η (gt72ScaleTests k a E) X B := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro D x
    have H := h.1 D x
    change |(Y x : ℝ) - gtCondAvg N (gt72Join D B) (fun y => (Y y : ℝ)) x| ≤ ε at H
    simp only [hXY, gt72_condAvg_smul, ← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans ha)] at H
    exact (le_mul_of_one_le_left (abs_nonneg _) ha).trans H
  · intro x
    obtain ⟨Ψ, hΨ, hrange, happrox⟩ := h.2.2 x
    refine ⟨Ψ.comp (gt72ScaleClip k a), ⟨Ψ, hΨ, rfl⟩, fun z => hrange _, ?_⟩
    have he (y : gtMod N) : gt72ScaleClip k a (X y) = Y y := by
      apply Subtype.ext
      change (gtClip k (a * (X y : ℝ)) : ℝ) = (Y y : ℝ)
      rw [← hXY y, gt73Clip k _ (Y y).property]
    simp only [ContinuousMap.comp_apply, he]
    exact happrox

theorem gt72_dual_scaled_range (N : gtPrimeMod) (k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (f : gtMod N → ℝ) (x : gtMod N)
    (hY : gtDual N (k - 1) f x ∈ gtDualInterval k) :
    (gtDual N (k - 1) (fun y => a⁻¹ * f y) x ∈ gtDualInterval k) ∧
    gtDual N (k - 1) f x = a ^ (2 ^ (k - 1) - 1 : ℕ) *
      gtDual N (k - 1) (fun y => a⁻¹ * f y) x := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hi : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hi1 : a⁻¹ ≤ 1 := (inv_le_one₀ ha0).2 ha
  have hR : |gtDual N (k - 1) f x| ≤ gtDualRange k := abs_le.2 hY
  rw [gt62Dual_scale]
  refine ⟨abs_le.1 ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hi _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hi hi1)).trans hR
  · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow, one_mul]

theorem gt72_dual_eventually_abs_of_scaled (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights)
    (hν : gtPseudorandom ν k) (a : ℝ) (ha : 1 ≤ a)
    (haq : a ^ (2 ^ (k - 1) - 1 : ℕ) ≤ 17 / 16) :
    ∀ᶠ N in gtPrimeLimit, ∀ f : gtMod N → ℝ,
      (∀ x, |f x| ≤ a * (ν N x + 1)) → ∀ x,
      |gtDual N (k - 1) f x| ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ) := by
  let q := 2 ^ (k - 1) - 1
  let R := (2 : ℝ) ^ q
  have hR : 0 < R := by dsimp [R]; positivity
  have he := (prove_claim_9 k hk ν hν).2 (R / 20) (by positivity)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  filter_upwards [he] with N hN
  intro f hf x
  let g := fun y => a⁻¹ * f y
  have hg (y : gtMod N) : |g y| ≤ ν N y + 1 := by
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ha0.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ ha0).2 (by simpa only [mul_comm] using hf y)
  have hfg : f = (fun y => a * g y) := by
    funext y
    dsimp [g]
    rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
  have hh : gtDual N (k - 1) f x = a ^ q * gtDual N (k - 1) g x := by
    calc
      _ = gtDual N (k - 1) (fun y => a * g y) x := congrArg (fun F => gtDual N (k - 1) F x) hfg
      _ = _ := gt62Dual_scale N _ a g x
  rw [hh, abs_mul, abs_of_nonneg (pow_nonneg ha0.le _)]
  calc
    a ^ q * |gtDual N (k - 1) g x| ≤ a ^ q * (R + R / 20) :=
      mul_le_mul_of_nonneg_left (hN g hg x) (pow_nonneg ha0.le _)
    _ ≤ (17 / 16) * (R + R / 20) := mul_le_mul_of_nonneg_right haq (by positivity)
    _ ≤ (9 / 8) * R := by linarith

theorem gt72_dual_bound_range (k : ℕ) (u : ℝ)
    (h : |u| ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ)) :
    u ∈ gtDualInterval k := by
  let q := 2 ^ (k - 1) - 1
  let R := (2 : ℝ) ^ q
  have hq : q + 1 = 2 ^ (k - 1) := by
    have hp : 0 < (2 : ℕ) ^ (k - 1) := by positivity
    dsimp [q]
    omega
  have hD : gtDualRange k = R * 2 := by
    unfold gtDualRange
    rw [← hq, pow_succ]
  apply abs_le.1
  rw [hD]
  have hR : 0 < R := by dsimp [R]; positivity
  change |u| ≤ (9 / 8 : ℝ) * R at h
  linarith

def gt82MeasFun (N : gtPrimeMod) (B : Setoid (gtMod N)) (g : gtMod N → ℝ) : Prop :=
  ∀ x y, B.r x y → g x = g y

def gt82Inner (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) : Set (gtMod N) :=
  {x | ∀ y, B.r x y → y ∈ S}

theorem gt82Inner_subset (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) :
    gt82Inner N B S ⊆ S := fun x hx => hx x (B.iseqv.refl x)

theorem gt82Inner_meas (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) :
    gtMeasurable N B (gt82Inner N B S) := by
  intro x y hxy
  exact ⟨fun h z hyz => h z (B.iseqv.trans hxy hyz),
    fun h z hxz => h z (B.iseqv.trans (B.iseqv.symm hxy) hxz)⟩

theorem gt82Inner_eq (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N))
    (hS : gtMeasurable N B S) : gt82Inner N B S = S := by
  ext x
  exact ⟨fun hx => gt82Inner_subset N B S hx, fun hx y hxy => (hS x y hxy).1 hx⟩

theorem gt82Cond_meas (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ) :
    gt82MeasFun N B (gtCondAvg N B f) := by
  classical
  intro x y hxy
  have hS : Finset.univ.filter (B.r x) = Finset.univ.filter (B.r y) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun H => B.iseqv.trans (B.iseqv.symm hxy) H, fun H => B.iseqv.trans hxy H⟩
  unfold gtCondAvg
  rw [hS]

theorem gt82Bound_off_inner (N : gtPrimeMod) (B : Setoid (gtMod N)) (Ω : Set (gtMod N))
    (u : gtMod N → ℝ) (hu : gt82MeasFun N B u) (C : ℝ) (hC : ∀ x ∉ Ω, u x ≤ C) :
    ∀ x ∉ gt82Inner N B Ω, u x ≤ C := by
  classical
  intro x hx
  have H : ¬ ∀ y, B.r x y → y ∈ Ω := hx
  push Not at H
  obtain ⟨y, hxy, hy⟩ := H
  exact (hu x y hxy).trans_le (hC y hy)

theorem gt82_project_test (N : gtPrimeMod) (B : Setoid (gtMod N)) (f g : gtMod N → ℝ)
    (hg : gt82MeasFun N B g) : gtInner N (gtCondAvg N B f) g = gtInner N f g := by
  classical
  let S (x : gtMod N) := Finset.univ.filter (B.r x)
  let m (x : gtMod N) : ℝ := (S x).card
  have hm (x : gtMod N) : m x ≠ 0 := by
    have hS : (S x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.iseqv.refl _⟩⟩
    change ((S x).card : ℝ) ≠ 0
    exact_mod_cast hS.card_ne_zero
  have hmy (x y : gtMod N) (hxy : B.r x y) : m x = m y := by
    suffices H : S x = S y by simp [m, H]
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun H => B.iseqv.trans (B.iseqv.symm hxy) H, fun H => B.iseqv.trans hxy H⟩
  have hpoint (x : gtMod N) : gtCondAvg N B f x * g x =
      ∑ y, if B.r y x then f y * g y / m y else 0 := by
    change ((∑ y ∈ S x, f y) / m x) * g x = _
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    change (∑ y ∈ Finset.univ.filter (B.r x), f y * g x / m x) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases H : B.r x y
    · simp only [ite_eq_left H, ite_eq_left (B.iseqv.symm H), hg _ _ H, hmy _ _ H]
    · have H' : ¬ B.r y x := fun h => H (B.iseqv.symm h)
      simp only [ite_eq_right H, ite_eq_right H']
  unfold gtInner gtAvg
  simp only [hpoint]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter]
  change (∑ _ ∈ S y, f y * g y / m y) = f y * g y
  simp only [Finset.sum_const, nsmul_eq_mul]
  change m y * (f y * g y / m y) = f y * g y
  field_simp [hm y]

noncomputable def gt82Cut (N : gtPrimeMod) (S : Set (gtMod N)) (g : gtMod N → ℝ)
    (x : gtMod N) : ℝ := by
  classical
  exact if x ∈ S then 0 else g x

theorem gt82Cut_meas (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N))
    (g : gtMod N → ℝ) (hS : gtMeasurable N B S) (hg : gt82MeasFun N B g) :
    gt82MeasFun N B (gt82Cut N S g) := by
  classical
  intro x y hxy
  unfold gt82Cut
  simp only [hS x y hxy, hg x y hxy]

theorem gt82Inner_sub_right (N : gtPrimeMod) (f g h : gtMod N → ℝ) :
    gtInner N f (fun x => g x - h x) = gtInner N f g - gtInner N f h := by
  unfold gtInner gtAvg
  simp only [mul_sub, Finset.sum_sub_distrib, sub_div]

theorem gt82Inner_sub_left (N : gtPrimeMod) (f g h : gtMod N → ℝ) :
    gtInner N (fun x => f x - g x) h = gtInner N f h - gtInner N g h := by
  unfold gtInner gtAvg
  simp only [sub_mul, Finset.sum_sub_distrib, sub_div]

noncomputable def gt82Energy (N : gtPrimeMod) (S : Set (gtMod N)) (g : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N) (fun x => (gt82Cut N S g x)^2)

noncomputable def gt82Mass (N : gtPrimeMod) (S : Set (gtMod N)) (ν : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N) (fun x => gtIndic N S x * (ν x + 1))

theorem gt82Energy_union_cost (N : gtPrimeMod) (S T V : Set (gtMod N)) (u ν : gtMod N → ℝ)
    (hSV : S ⊆ V) (hV : V ⊆ S ∪ T) (hν : ∀ x, 0 ≤ ν x)
    (hu₀ : ∀ x, 0 ≤ u x) (hu : ∀ x ∉ S, u x ≤ 2) :
    gt82Energy N S u ≤ gt82Energy N V u + 4 * gt82Mass N T ν := by
  classical
  unfold gt82Energy gt82Mass
  rw [← gtAvg_mul, ← gtAvg_add]
  apply gtAvg_mono
  intro x
  by_cases hS : x ∈ S
  · simp only [gt82Cut, ite_eq_left hS, ite_eq_left (hSV hS), zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have hI := (gt73IndicBounds N T x).1
    have h := hν x
    positivity
  · by_cases hVx : x ∈ V
    · have hT : x ∈ T := (hV hVx).resolve_left hS
      simp only [gt82Cut, gtIndic, ite_eq_right hS, ite_eq_left hVx, ite_eq_left hT, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_mul]
      nlinarith only [hu x hS, hu₀ x, hν x, sq_nonneg (u x - 2), mul_nonneg (hu₀ x) (sub_nonneg.mpr (hu x hS))]
    · simp only [gt82Cut, ite_eq_right hS, ite_eq_right hVx]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg (gt73IndicBounds N T x).1 (by linarith [hν x])))

theorem gt82Energy_mono (N : gtPrimeMod) (S T : Set (gtMod N)) (u : gtMod N → ℝ)
    (hST : S ⊆ T) : gt82Energy N T u ≤ gt82Energy N S u := by
  classical
  unfold gt82Energy
  apply gtAvg_mono
  intro x
  by_cases hT : x ∈ T
  · simpa only [gt82Cut, ite_eq_left hT, zero_pow (by norm_num : 2 ≠ 0)] using sq_nonneg (gt82Cut N S u x)
  · have hS : x ∉ S := fun h => hT (hST h)
    simp [gt82Cut, hT, hS]

theorem gt82Energy_expand (N : gtPrimeMod) (S : Set (gtMod N)) (u v : gtMod N → ℝ) :
    gt82Energy N S v = gt82Energy N S u + gt82Energy N S (fun x => v x - u x) +
      2 * gtInner N (fun x => v x - u x) (gt82Cut N S u) := by
  classical
  unfold gt82Energy gtInner
  rw [← gtAvg_mul, ← gtAvg_add, ← gtAvg_add]
  congr 1
  funext x
  by_cases h : x ∈ S
  · simp [gt82Cut, h]
  · simp only [gt82Cut, ite_eq_right h]
    ring

theorem gt82Cond_nonneg (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : gtMod N) : 0 ≤ gtCondAvg N B f x := by
  classical
  unfold gtCondAvg gtAvgFinset
  exact div_nonneg (Finset.sum_nonneg fun i _ => hf i) (by positivity)

-- Finite energy bookkeeping when the original exceptional set is arbitrary.
theorem gt82_energy_increment_core (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (hRef : ∀ x y, D.r x y → B.r x y) (Ω Γ : Set (gtMod N)) (hΓ : gtMeasurable N D Γ)
    (f ν : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu : ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2) (hv : ∀ x ∉ Γ, gtCondAvg N D f x ≤ 2) :
    let u := gtCondAvg N B f
    let v := gtCondAvg N D f
    gt82Energy N Ω u + gt82Energy N (gt82Inner N B Ω ∪ Γ) (fun x => v x - u x) -
      12 * gt82Mass N Γ ν - 4 * gt82Mass N Ω ν ≤ gt82Energy N (Ω ∪ Γ) v := by
  classical
  let u := gtCondAvg N B f
  let v := gtCondAvg N D f
  let A := gt82Inner N B Ω
  let S₀ := A ∪ Γ
  let S := Ω ∪ Γ
  let a := gt82Cut N A u
  let g := gt82Cut N S₀ u
  let Δ := fun x => v x - u x
  have hν (x : gtMod N) : 0 ≤ ν x := (hf₀ x).trans (hfν x)
  have hA : gtMeasurable N B A := gt82Inner_meas N B Ω
  have hAO : A ⊆ Ω := gt82Inner_subset N B Ω
  have hS₀ : gtMeasurable N D S₀ := by
    intro x y H
    exact or_congr (hA x y (hRef x y H)) (hΓ x y H)
  have hSu : S₀ ⊆ S := fun _ h => h.elim (fun hh => Or.inl (hAO hh)) Or.inr
  have hvS₀ (x : gtMod N) (hx : x ∉ S₀) : v x ≤ 2 := hv x fun H => hx (Or.inr H)
  have huB : gt82MeasFun N B u := gt82Cond_meas N B f
  have huD : gt82MeasFun N D u := fun x y H => huB x y (hRef x y H)
  have hgD : gt82MeasFun N D g := gt82Cut_meas N D S₀ u hS₀ huD
  have haB : gt82MeasFun N B a := gt82Cut_meas N B A u hA huB
  have haD : gt82MeasFun N D a := fun x y H => haB x y (hRef x y H)
  have huA : ∀ x ∉ A, u x ≤ 2 := gt82Bound_off_inner N B Ω u huB 2 hu
  have hu₀ : ∀ x, 0 ≤ u x := gt82Cond_nonneg N B f hf₀
  have hv₀ : ∀ x, 0 ≤ v x := gt82Cond_nonneg N D f hf₀
  have haZero : gtInner N Δ a = 0 := by
    change gtInner N (fun x => v x - u x) a = 0
    rw [gt82Inner_sub_left, gt82_project_test N D f a haD, gt82_project_test N B f a haB, sub_self]
  have hTest : gt82MeasFun N D (fun x => g x - a x) := fun x y h => by
    change g x - a x = g y - a y
    rw [hgD x y h, haD x y h]
  have hCross : gtInner N Δ g = gtInner N (fun x => f x - u x) (fun x => g x - a x) := by
    calc
      _ = gtInner N Δ (fun x => g x - a x) := by rw [gt82Inner_sub_right, haZero, sub_zero]
      _ = _ := by
        change gtInner N (fun x => v x - u x) _ = _
        rw [gt82Inner_sub_left, gt82Inner_sub_left, gt82_project_test N D f _ hTest]
  have hCostCross : -(4 * gt82Mass N Γ ν) ≤ gtInner N Δ g := by
    rw [hCross]
    unfold gt82Mass gtInner
    rw [← neg_mul, ← gtAvg_mul]
    apply gtAvg_mono
    intro x
    have hν₁ : 0 ≤ ν x + 1 := by linarith [hν x]
    have hI := (gt73IndicBounds N Γ x).1
    by_cases hxA : x ∈ A
    · have hxS : x ∈ S₀ := Or.inl hxA
      simpa only [a, g, gt82Cut, ite_eq_left hxA, ite_eq_left hxS, sub_self, mul_zero] using
        mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-4 : ℝ) ≤ 0) (mul_nonneg hI hν₁)
    · by_cases hxΓ : x ∈ Γ
      · have hxS : x ∈ S₀ := Or.inr hxΓ
        simp only [a, g, gt82Cut, ite_eq_left hxS, ite_eq_right hxA, gtIndic, ite_eq_left hxΓ, one_mul, zero_sub, neg_mul]
        have H : u x * f x ≤ 2 * ν x := (mul_le_mul_of_nonneg_left (hfν x) (hu₀ x)).trans
          (mul_le_mul_of_nonneg_right (huA x hxA) (hν x))
        nlinarith only [H, hν x, sq_nonneg (u x)]
      · have hxS : x ∉ S₀ := fun H => H.elim hxA hxΓ
        simp [a, g, gt82Cut, hxS, hxA, hxΓ, gtIndic]
  have hOld₁ : gt82Energy N Ω u ≤ gt82Energy N A u := gt82Energy_mono N A Ω u hAO
  have hOld₂ : gt82Energy N A u ≤ gt82Energy N S₀ u + 4 * gt82Mass N Γ ν :=
    gt82Energy_union_cost N A Γ S₀ u ν (Set.subset_union_left) (by rfl) hν hu₀ huA
  have hNew : gt82Energy N S₀ v ≤ gt82Energy N S v + 4 * gt82Mass N Ω ν :=
    gt82Energy_union_cost N S₀ Ω S v ν hSu
      (fun x hx => hx.elim Or.inr (fun h => Or.inl (Or.inr h))) hν hv₀ hvS₀
  have hExpand := gt82Energy_expand N S₀ u v
  change gt82Energy N S₀ v = gt82Energy N S₀ u + gt82Energy N S₀ Δ + 2 * gtInner N Δ g at hExpand
  change gt82Energy N Ω u + gt82Energy N S₀ Δ - 12 * gt82Mass N Γ ν - 4 * gt82Mass N Ω ν ≤ gt82Energy N S v
  linarith only [hCostCross, hOld₁, hOld₂, hNew, hExpand]

theorem gt82Cond_abs_le_const (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ)
    (M : ℝ) (hf : ∀ x, |f x| ≤ M) (x : gtMod N) : |gtCondAvg N B f x| ≤ M := by
  classical
  let S := Finset.univ.filter (B.r x)
  have hs : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.iseqv.refl _⟩⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  change |(∑ i ∈ S, f i) / (S.card : ℝ)| ≤ M
  rw [abs_div, abs_of_pos hcard]
  apply (div_le_iff₀ hcard).mpr
  calc
    |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, M := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem gt82ProjCut_test (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (S : Set (gtMod N)) (hS : gtMeasurable N D S)
    (f H : gtMod N → ℝ) :
    gtInner N (gt82Cut N S (fun x => f x - gtCondAvg N B f x)) (gtCondAvg N D H) =
      gtInner N (gt82Cut N S (fun x => gtCondAvg N D f x - gtCondAvg N B f x)) (gtCondAvg N D H) := by
  classical
  let G := gtCondAvg N D H
  let T := gt82Cut N S G
  have hT : gt82MeasFun N D T := gt82Cut_meas N D S G hS (gt82Cond_meas N D H)
  have hmove (u : gtMod N → ℝ) : gtInner N (gt82Cut N S u) G = gtInner N u T := by
    unfold gtInner
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [T, gt82Cut, hx]
  change gtInner N (gt82Cut N S _) G = gtInner N (gt82Cut N S _) G
  rw [hmove, hmove, gt82Inner_sub_left, gt82Inner_sub_left, gt82_project_test N D f T hT]

theorem gt82_test_corr_error (N : gtPrimeMod) (A Ω Γ : Set (gtMod N)) (hA : A ⊆ Ω)
    (u f ν H G : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu₀ : ∀ x, 0 ≤ u x) (hu : ∀ x ∉ A, u x ≤ 2)
    (M e : ℝ) (_hM : 0 ≤ M) (_he : 0 ≤ e)
    (hH : ∀ x, |H x| ≤ M) (hG : ∀ x, |H x - G x| ≤ e) :
    |gtInner N (gt82Cut N Ω (fun x => f x - u x)) H -
      gtInner N (gt82Cut N (A ∪ Γ) (fun x => f x - u x)) G| ≤
      2 * M * (gt82Mass N Ω ν + gt82Mass N Γ ν) +
      2 * e * gtAvg (gtMod N) (fun x => ν x + 1) := by
  classical
  let r := gt82Cut N Ω (fun x => f x - u x)
  let s := gt82Cut N (A ∪ Γ) (fun x => f x - u x)
  have hν (x : gtMod N) : 0 ≤ ν x := (hf₀ x).trans (hfν x)
  have hpos (x : gtMod N) : 0 ≤ ν x + 1 := by linarith [hν x]
  have hr (x : gtMod N) (hx : x ∉ A) : |f x - u x| ≤ 2 * (ν x + 1) :=
    abs_le.mpr ⟨by linarith [hf₀ x, hu x hx, hν x], by linarith [hfν x, hu₀ x, hν x]⟩
  have hs (x : gtMod N) : |s x| ≤ 2 * (ν x + 1) := by
    by_cases hx : x ∈ A ∪ Γ
    · simpa only [s, gt82Cut, ite_eq_left hx, abs_zero] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hpos x)
    · simpa only [s, gt82Cut, ite_eq_right hx] using hr x (fun hy => hx (Or.inl hy))
  have hdiff (x : gtMod N) : |r x - s x| ≤
      2 * ((gtIndic N Ω x + gtIndic N Γ x) * (ν x + 1)) := by
    have hnonneg : 0 ≤ 2 * ((gtIndic N Ω x + gtIndic N Γ x) * (ν x + 1)) :=
      mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (gt73IndicBounds N Ω x).1 (gt73IndicBounds N Γ x).1) (hpos x))
    by_cases hx : x ∈ A
    · have hx1 := hA hx
      have hx2 : x ∈ A ∪ Γ := Or.inl hx
      simpa only [r, s, gt82Cut, ite_eq_left hx1, ite_eq_left hx2, sub_self, abs_zero] using hnonneg
    · by_cases hx1 : x ∈ Ω <;> by_cases hx2 : x ∈ Γ
      · simp [r, s, gt82Cut, gtIndic, hx1, hx2, hpos x]
      · have H : |u x - f x| ≤ 2 * (ν x + 1) := (abs_sub_comm _ _).trans_le (hr x hx)
        simpa [r, s, gt82Cut, gtIndic, hx, hx1, hx2] using H
      · simpa [r, s, gt82Cut, gtIndic, hx, hx1, hx2] using hr x hx
      · simp [r, s, gt82Cut, gtIndic, hx, hx1, hx2]
  have hpoint (x : gtMod N) : |r x * H x - s x * G x| ≤
        2 * M * (gtIndic N Ω x * (ν x + 1) + gtIndic N Γ x * (ν x + 1)) + 2 * e * (ν x + 1) := by
    rw [show r x * H x - s x * G x = (r x - s x) * H x + s x * (H x - G x) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have hI₁ := (gt73IndicBounds N Ω x).1
    have hI₂ := (gt73IndicBounds N Γ x).1
    have H₁ := mul_le_mul (hdiff x) (hH x) (abs_nonneg _) <|
      mul_nonneg (by norm_num) (mul_nonneg (add_nonneg hI₁ hI₂) (hpos x))
    have H₂ := mul_le_mul (hs x) (hG x) (abs_nonneg _) <|
      mul_nonneg (by norm_num) (hpos x)
    refine (add_le_add H₁ H₂).trans_eq ?_
    ring
  have hAvg : gtInner N r H - gtInner N s G = gtAvg (gtMod N) (fun x => r x * H x - s x * G x) := by
    unfold gtInner gtAvg
    rw [← sub_div, ← Finset.sum_sub_distrib]
  change |gtInner N r H - gtInner N s G| ≤ _
  rw [hAvg]
  apply (gt73AbsAvg _).trans
  refine (gtAvg_mono hpoint).trans_eq ?_
  unfold gt82Mass
  rw [gtAvg_add, gtAvg_mul, gtAvg_add, gtAvg_mul]

-- This finite statement isolates the common analytic use of (8.17)–(8.19).
theorem gt82_energy_from_dual_test (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (hRef : ∀ x y, D.r x y → B.r x y) (Ω Γ : Set (gtMod N)) (hΓ : gtMeasurable N D Γ)
    (f ν H : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu : ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2) (hv : ∀ x ∉ Γ, gtCondAvg N D f x ≤ 2)
    (M e t : ℝ) (hM : 0 < M) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hH : ∀ x, |H x| ≤ M) (hG : ∀ x, |H x - gtCondAvg N D H x| ≤ e)
    (hCorr : t + (2 * M * (gt82Mass N Ω ν + gt82Mass N Γ ν) +
      2 * e * gtAvg (gtMod N) (fun x => ν x + 1)) ≤
      |gtInner N (gt82Cut N Ω (fun x => f x - gtCondAvg N B f x)) H|) :
    gt82Energy N Ω (gtCondAvg N B f) + t^2 / M^2 - 12 * gt82Mass N Γ ν - 4 * gt82Mass N Ω ν ≤
      gt82Energy N (Ω ∪ Γ) (gtCondAvg N D f) := by
  classical
  let u := gtCondAvg N B f
  let v := gtCondAvg N D f
  let A := gt82Inner N B Ω
  let S₀ := A ∪ Γ
  let G := gtCondAvg N D H
  let r := gt82Cut N Ω (fun x => f x - u x)
  let s := gt82Cut N S₀ (fun x => f x - u x)
  let Δ := gt82Cut N S₀ (fun x => v x - u x)
  have huA : ∀ x ∉ A, u x ≤ 2 := gt82Bound_off_inner N B Ω u (gt82Cond_meas N B f) _ hu
  have hA : gtMeasurable N B A := gt82Inner_meas N B Ω
  have hS₀ : gtMeasurable N D S₀ := fun x y h => or_congr (hA x y (hRef x y h)) (hΓ x y h)
  have hErr := gt82_test_corr_error N A Ω Γ (gt82Inner_subset N B Ω) u f ν H G hf₀ hfν
    (gt82Cond_nonneg N B f hf₀) huA M e hM.le he hH hG
  change |gtInner N r H - gtInner N s G| ≤ _ at hErr
  have htri := abs_add_le (gtInner N r H - gtInner N s G) (gtInner N s G)
  rw [sub_add_cancel] at htri
  have ht' : t ≤ |gtInner N s G| := by linarith only [htri, hErr, hCorr]
  rw [show gtInner N s G = gtInner N Δ G from gt82ProjCut_test N B D S₀ hS₀ f H] at ht'
  have ht2 : t^2 ≤ (gtInner N Δ G)^2 := by
    have HH := pow_le_pow_left₀ ht ht' 2
    simpa only [sq_abs] using HH
  have hGbound (x : gtMod N) : |G x| ≤ M := gt82Cond_abs_le_const N D H M hH x
  have hE : 0 ≤ gt82Energy N S₀ (fun x => v x - u x) := gtAvg_nonneg _ (fun x => sq_nonneg (Δ x))
  have hGS : (gtAvg (gtMod N) fun x => (G x)^2) ≤ M^2 := by
    rw [← gtAvg_const (α := gtMod N) (M^2)]
    exact gtAvg_mono fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGbound x) _
  have hCS : (gtInner N Δ G)^2 ≤ gt82Energy N S₀ (fun x => v x - u x) *
      (gtAvg (gtMod N) fun x => (G x)^2) := gtAvg_CS Δ G
  have hGain : t^2 / M^2 ≤ gt82Energy N S₀ (fun x => v x - u x) :=
    (div_le_iff₀ (sq_pos_of_pos hM)).2 ((ht2.trans hCS).trans (mul_le_mul_of_nonneg_left hGS hE))
  have hEnergy := gt82_energy_increment_core N B D hRef Ω Γ hΓ f ν hf₀ hfν hu hv
  linarith only [hGain, hEnergy]

theorem gt82_exact_increment_from_budget (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (hRef : ∀ x y, D.r x y → B.r x y) (Ω Γ : Set (gtMod N)) (hΓ : gtMeasurable N D Γ)
    (f ν H : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu : ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2) (hv : ∀ x ∉ Γ, gtCondAvg N D f x ≤ 2)
    (M₀ ε : ℝ) (hM₀ : 0 < M₀) (hε : 0 ≤ ε)
    (hH : ∀ x, |H x| ≤ (9/8) * M₀) (hG : ∀ x, |H x - gtCondAvg N D H x| ≤ 2 * ε)
    (hCorr : Real.sqrt ε ≤ |gtInner N (gt82Cut N Ω (fun x => f x - gtCondAvg N B f x)) H|)
    (hErr : 2 * ((9/8) * M₀) * (gt82Mass N Ω ν + gt82Mass N Γ ν) +
      2 * (2 * ε) * gtAvg (gtMod N) (fun x => ν x + 1) ≤ Real.sqrt ε / 8)
    (hBudget : 12 * gt82Mass N Γ ν + 4 * gt82Mass N Ω ν ≤ ε / (16 * M₀^2)) :
    gt82Energy N Ω (gtCondAvg N B f) + ε / (2 * M₀^2) ≤ gt82Energy N (Ω ∪ Γ) (gtCondAvg N D f) := by
  have hh := gt82_energy_from_dual_test N B D hRef Ω Γ hΓ f ν H hf₀ hfν hu hv
    ((9/8:ℝ) * M₀) (2 * ε) ((7/8:ℝ) * Real.sqrt ε) (by positivity) (by positivity) (by positivity)
    hH hG (by linarith only [hErr, hCorr])
  have hSq : (((7/8:ℝ) * Real.sqrt ε)^2 / (((9/8:ℝ) * M₀)^2)) = (49/81:ℝ) * (ε / M₀^2) := by
    rw [mul_pow, Real.sq_sqrt hε, mul_pow]
    field_simp
    ring
  rw [hSq] at hh
  have hS : 0 ≤ ε / M₀^2 := by positivity
  have hb : ε / (16 * M₀^2) = (1/16:ℝ) * (ε / M₀^2) := by ring
  have hc : ε / (2 * M₀^2) = (1/2:ℝ) * (ε / M₀^2) := by ring
  rw [hb] at hBudget
  rw [hc]
  linarith only [hh, hBudget, hS]

theorem gt82Cond_mono (N : gtPrimeMod) (B : Setoid (gtMod N)) (f g : gtMod N → ℝ)
    (h : ∀ x, f x ≤ g x) (x : gtMod N) : gtCondAvg N B f x ≤ gtCondAvg N B g x := by
  classical
  unfold gtCondAvg gtAvgFinset
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem gt82Cond_sub_one (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ)
    (x : gtMod N) : gtCondAvg N B (fun y => f y - 1) x = gtCondAvg N B f x - 1 := by
  classical
  let S := Finset.univ.filter (B.r x)
  have hs : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.iseqv.refl _⟩⟩
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  unfold gtCondAvg gtAvgFinset
  change (∑ i ∈ S, (f i - 1)) / (S.card : ℝ) = (∑ i ∈ S, f i) / (S.card : ℝ) - 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hcard]

theorem gt82_majorants (N : gtPrimeMod) (B : Setoid (gtMod N)) (Ω : Set (gtMod N))
    (f ν : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x) (β : ℝ) (hβ : 0 ≤ β)
    (hΩ : ∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N B (fun y => ν y - 1) x| ≤ β) :
    (∀ x, |gt82Cut N Ω (gtCondAvg N B f) x| ≤ 1 + β) ∧
    (∀ x, |gt82Cut N Ω (fun y => f y - gtCondAvg N B f y) x| ≤ (1 + β) * (ν x + 1)) := by
  classical
  have hν₀ (x : gtMod N) : 0 ≤ ν x := (hf₀ x).trans (hfν x)
  have hfCond₀ := gt82Cond_nonneg N B f hf₀
  have hu (x : gtMod N) (hx : x ∉ Ω) : gtCondAvg N B f x ≤ 1 + β := by
    have H := hΩ x
    simp only [gtIndic, ite_eq_right hx, sub_zero, one_mul, gt82Cond_sub_one] at H
    exact (gt82Cond_mono N B f ν hfν x).trans (by linarith only [(abs_le.mp H).2])
  constructor
  · intro x
    by_cases hx : x ∈ Ω
    · simp only [gt82Cut, ite_eq_left hx, abs_zero]; linarith
    · simpa only [gt82Cut, ite_eq_right hx, abs_of_nonneg (hfCond₀ x)] using hu x hx
  · intro x
    by_cases hx : x ∈ Ω
    · simp only [gt82Cut, ite_eq_left hx, abs_zero]
      have H := hν₀ x
      positivity
    · simp only [gt82Cut, ite_eq_right hx]
      refine abs_le.mpr ⟨?_, ?_⟩ <;>
        nlinarith only [hf₀ x, hfν x, hfCond₀ x, hu x hx, hβ, hν₀ x, mul_nonneg hβ (hν₀ x)]

theorem gt82_near_zero (g : ℝ → ℝ) (hg : Continuous g) (b : ℝ) (hb : g 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 ≤ η → η < δ → g η ≤ b := by
  have hh : ∀ᶠ η in nhds (0:ℝ), g η < b := hg.continuousAt (gt_mem_nhds hb)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨δ, hδ, fun η hη₀ hη => ?_⟩
  exact (h (show dist η (0:ℝ) < δ by simpa [Real.dist_eq, abs_of_nonneg hη₀] using hη)).le

theorem gt82_budget_threshold (C D M₀ ε : ℝ) (hM₀ : 0 < M₀) (hε : 0 < ε) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 ≤ η → η < δ →
      (1 + C * Real.sqrt η)^q ≤ 17/16 ∧
      C * Real.sqrt η ≤ 1 ∧ D * Real.sqrt η ≤ 1 ∧
      2 * ((9/8:ℝ) * M₀) * ((C + D) * Real.sqrt η) ≤ Real.sqrt ε / 16 ∧
      (12 * D + 4 * C) * Real.sqrt η ≤ ε / (16 * M₀^2) := by
  obtain ⟨δ₁,hδ₁,H₁⟩ := gt82_near_zero (fun η => (1+C*Real.sqrt η)^q) (by fun_prop) (17/16) (by norm_num)
  obtain ⟨δ₂,hδ₂,H₂⟩ := gt82_near_zero (fun η => C*Real.sqrt η) (by fun_prop) 1 (by norm_num)
  obtain ⟨δ₃,hδ₃,H₃⟩ := gt82_near_zero (fun η => D*Real.sqrt η) (by fun_prop) 1 (by norm_num)
  obtain ⟨δ₄,hδ₄,H₄⟩ := gt82_near_zero (fun η => 2*((9/8:ℝ)*M₀)*((C+D)*Real.sqrt η))
    (by fun_prop) (Real.sqrt ε/16) (by simpa using div_pos (Real.sqrt_pos.2 hε) (by norm_num : (0:ℝ)<16))
  obtain ⟨δ₅,hδ₅,H₅⟩ := gt82_near_zero (fun η => (12*D+4*C)*Real.sqrt η)
    (by fun_prop) (ε/(16*M₀^2)) (by simpa using div_pos hε (by positivity : (0:ℝ)<16*M₀^2))
  let δ := min δ₁ (min δ₂ (min δ₃ (min δ₄ δ₅)))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ hδ₅)))
  refine ⟨δ,hδ,fun η hη hηδ => ?_⟩
  have h := lt_min_iff.mp hηδ
  have h' := lt_min_iff.mp h.2
  have h'' := lt_min_iff.mp h'.2
  have h''' := lt_min_iff.mp h''.2
  exact ⟨H₁ η hη h.1,H₂ η hη h'.1,H₃ η hη h''.1,H₄ η hη h'''.1,H₅ η hη h'''.2⟩

theorem gt82_small_eps (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1/40000) :
    12*ε ≤ Real.sqrt ε / 16 := by
  have h₀ := Real.sqrt_nonneg ε
  have h₁ := Real.sq_sqrt hε
  have h₂ : Real.sqrt ε ≤ 1/200 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num; exact hε')
  nlinarith only [h₀, h₁, h₂, mul_nonneg h₀ (sub_nonneg.mpr h₂)]

theorem gt82Cut_indic (N : gtPrimeMod) (Ω : Set (gtMod N)) (f : gtMod N → ℝ) :
    gt82Cut N Ω f = fun x => (1 - gtIndic N Ω x) * f x := by
  classical
  funext x
  by_cases hx : x ∈ Ω <;> simp [gt82Cut, gtIndic, hx]

theorem gt82Mass_union_le (N : gtPrimeMod) (Ω Γ : Set (gtMod N)) (ν : gtMod N → ℝ)
    (hν : ∀ x, 0 ≤ ν x) :
    gt82Mass N (Ω ∪ Γ) ν ≤ gt82Mass N Ω ν + gt82Mass N Γ ν := by
  classical
  unfold gt82Mass
  rw [← gtAvg_add]
  apply gtAvg_mono
  intro x
  have hx0 : 0 ≤ ν x + 1 := by linarith only [hν x]
  by_cases hx : x ∈ Ω <;> by_cases hy : x ∈ Γ <;> simp [gtIndic, hx, hy, hx0]

theorem gt82_off_bound (N : gtPrimeMod) (B : Setoid (gtMod N)) (Ω : Set (gtMod N))
    (f ν : gtMod N → ℝ) (hfν : ∀ x, f x ≤ ν x) (β : ℝ) (hβ : β ≤ 1)
    (hUniform : ∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N B (fun y => ν y - 1) x| ≤ β) :
    ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2 := by
  classical
  intro x hx
  have hu := hUniform x
  simp only [gtIndic, ite_eq_right hx, sub_zero, one_mul, gt82Cond_sub_one] at hu
  linarith only [(abs_le.mp hu).2, hβ, gt82Cond_mono N B f ν hfν x]

theorem gt82_corr_of_not_uniform (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights)
    (hν : gtPseudorandom ν k) (N : gtPrimeMod) (R : gtMod N → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hR : ε^(1/(2:ℝ)^k) < gtGowers N (k-1) R) :
    Real.sqrt ε ≤ |gtInner N R (gtDual N (k-1) R)| := by
  have hpow : (2:ℝ)^k = (2:ℝ)^(k-1) * 2 := by
    have h : k - 1 + 1 = k := by omega
    nth_rw 1 [← h]
    rw [pow_succ]
  have hexp : (1/(2:ℝ)^k) * ((2^(k-1) : ℕ) : ℝ) = 1/2 := by
    push_cast
    rw [hpow]
    field_simp
  have he : (ε^(1/(2:ℝ)^k))^(2^(k-1) : ℕ) = Real.sqrt ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, hexp, Real.sqrt_eq_rpow]
  rw [(prove_claim_9 k hk ν hν).1 N R |>.1]
  exact he ▸ (pow_le_pow_left₀ (Real.rpow_nonneg hε.le _) hR.le _).trans (le_abs_self _)

-- Proposition 8.2 (including the measured case used by the iteration in Proposition 8.1).
-- Omega is allowed to be arbitrary, exactly as in the printed hypotheses.
def gt82Iterative : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ (k K : ℕ), 3 ≤ k → ∀ (A ε C : ℝ), 0 < A → 0 < ε → ε < ε₀ → 0 < C →
      ∃ η₀ C' : ℝ, 0 < η₀ ∧ 0 < C' ∧ C ≤ C' ∧
        ∀ η : ℝ, 0 < η → η < η₀ →
          ∀ E : Set (ContinuousMap (gtDualInterval k) ℝ), IsCompact E →
            ∀ ν : gtWeights, gtPseudorandom ν k → ∀ᶠ N in gtPrimeLimit,
              ∀ (f : gtMod N → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ ν N x) →
                ∀ (F : Fin K → gtMod N → ℝ),
                  (∀ j x, |F j x| ≤ (1+C*Real.sqrt η)*(ν N x+1)) →
                  ∀ (B : Fin K → Setoid (gtMod N)),
                    (∀ j, gt72Spec N k ν A ε η E
                      (fun x => gtClip k (gtDual N (k-1) (F j) x)) (B j)) →
                    ∀ Ω : Set (gtMod N),
                      (gtAvg (gtMod N) fun x => (ν N x+1)*gtIndic N Ω x) ≤ C*Real.sqrt η →
                      (∀ x, |(1-gtIndic N Ω x)*gtCondAvg N (gt73Join B) (fun y => ν N y-1) x| ≤
                        C*Real.sqrt η) →
                      let R := fun x => (1-gtIndic N Ω x)*(f x-gtCondAvg N (gt73Join B) f x)
                      ε^(1/(2:ℝ)^k) < gtGowers N (k-1) R →
                      (∀ x, |(1-gtIndic N Ω x)*gtCondAvg N (gt73Join B) f x| ≤ 1+C'*Real.sqrt η) ∧
                      (∀ x, |R x| ≤ (1+C'*Real.sqrt η)*(ν N x+1)) ∧
                      ∀ Bplus : Setoid (gtMod N),
                        gt72Spec N k ν A ε η E (fun x => gtClip k (gtDual N (k-1) R x)) Bplus →
                        let D := gt73Join (Fin.snoc B Bplus)
                        ∃ Ω' : Set (gtMod N), Ω ⊆ Ω' ∧
                          (gtMeasurable N (gt73Join B) Ω → gtMeasurable N D Ω') ∧
                          (gtAvg (gtMod N) fun x => (ν N x+1)*gtIndic N Ω' x) ≤ C'*Real.sqrt η ∧
                          (∀ x, |(1-gtIndic N Ω' x)*gtCondAvg N D (fun y => ν N y-1) x| ≤
                            C'*Real.sqrt η) ∧
                          (gtAvg (gtMod N) fun x => ((1-gtIndic N Ω x)*gtCondAvg N (gt73Join B) f x)^2)
                            + ε/(2*((2:ℝ)^(2^(k-1)-1 : ℕ))^2) ≤
                            (gtAvg (gtMod N) fun x => ((1-gtIndic N Ω' x)*gtCondAvg N D f x)^2)

theorem gt82_iterative_of_73 (hUniform : claim_28) : gt82Iterative := by
  classical
  refine ⟨(1/40000 : ℝ), by norm_num, by norm_num, ?_⟩
  intro k K hk A ε C hA hε he hC
  have hε1 : ε < 1 := he.trans (by norm_num)
  obtain ⟨η1, D0, hη1, _, hD0, hUni⟩ :=
    hUniform k (K+1) hk (by omega) A ε hA hε hε1
  let q : ℕ := 2^(k-1)-1
  let M₀ : ℝ := (2:ℝ)^q
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  obtain ⟨δ, hδ, hBud⟩ := gt82_budget_threshold C D0 M₀ ε hM₀ hε q
  refine ⟨min η1 δ, C+D0, lt_min hη1 hδ, by positivity, by linarith, ?_⟩
  intro η hη hηmin E hE ν hν
  obtain ⟨hη1', hηδ⟩ := lt_min_iff.mp hηmin
  let a := 1+C*Real.sqrt η
  let s := a^q
  have ha : 1 ≤ a := by dsimp [a]; linarith [mul_nonneg hC.le (Real.sqrt_nonneg η)]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hs : 1 ≤ s := one_le_pow₀ ha
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  obtain ⟨hsa, hCa, hDa, hErrη, hCostη⟩ := hBud η hη.le hηδ
  let E' := gt72ScaleTests k s E
  have hE' : IsCompact E' := gt72ScaleTests_compact k s E hE
  have hU := hUni η hη hη1' E' hE' ν hν
  have hAbs := gt72_dual_eventually_abs_of_scaled k hk ν hν a ha hsa
  have hMean := (tendsto_order.1 hν.1.2).2 (2:ℝ) (by norm_num)
  filter_upwards [hU, hAbs, hMean] with N hUN hAbsN hMeanN
  intro f hf F hF B hB Ω hΩmass hΩuniform
  let R := fun x => (1-gtIndic N Ω x)*(f x-gtCondAvg N (gt73Join B) f x)
  change ε^(1/(2:ℝ)^k) < gtGowers N (k-1) R → _
  intro hR
  have hνN := hν.1.1 N
  have hRcut : gt82Cut N Ω (fun x => f x-gtCondAvg N (gt73Join B) f x) = R :=
    gt82Cut_indic N Ω _
  have hβ : 0 ≤ C*Real.sqrt η := mul_nonneg hC.le (Real.sqrt_nonneg η)
  obtain ⟨hProj, hRmajor⟩ := gt82_majorants N (gt73Join B) Ω f (ν N)
    (fun x => (hf x).1) (fun x => (hf x).2) (C*Real.sqrt η) hβ hΩuniform
  rw [gt82Cut_indic] at hProj
  rw [hRcut] at hRmajor
  have hβle : C*Real.sqrt η ≤ (C+D0)*Real.sqrt η := by
    nlinarith only [mul_nonneg hD0.le (Real.sqrt_nonneg η)]
  refine ⟨fun x => (hProj x).trans (by linarith), fun x => (hRmajor x).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith only [hνN x])
  intro Bplus hBplus
  let Bt : Fin (K+1) → Setoid (gtMod N) := Fin.snoc B Bplus
  let D := gt73Join Bt
  let Ft : Fin (K+1) → gtMod N → ℝ := Fin.snoc F R
  let F' := fun j x => a⁻¹ * Ft j x
  have hRef : ∀ x y, D.r x y → (gt73Join B).r x y := by
    intro x y hxy j
    have h : (Bt j.castSucc).r x y := hxy j.castSucc
    have hj : Bt j.castSucc = B j :=
      Fin.snoc_castSucc (α := fun _ => Setoid (gtMod N)) Bplus B j
    rw [hj] at h
    exact h
  have hFt (j : Fin (K+1)) (x : gtMod N) : |Ft j x| ≤ a*(ν N x+1) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Ft, a] using hRmajor x
    · simpa [Ft, a] using hF i x
  have hBt (j : Fin (K+1)) : gt72Spec N k ν A ε η E
      (fun x => gtClip k (gtDual N (k-1) (Ft j) x)) (Bt j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Ft, Bt] using hBplus
    · simpa [Ft, Bt] using hB i
  have hF' (j : Fin (K+1)) (x : gtMod N) : |F' j x| ≤ ν N x + 1 := by
    dsimp [F']
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ha0.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ ha0).2 (by simpa only [mul_comm] using hFt j x)
  have hAbsFt (j : Fin (K+1)) (x : gtMod N) :
      |gtDual N (k-1) (Ft j) x| ≤ (9/8:ℝ)*M₀ := hAbsN _ (hFt j) x
  have hRange (j : Fin (K+1)) (x : gtMod N) :=
    gt72_dual_scaled_range N k a ha (Ft j) x (gt72_dual_bound_range k _ (hAbsFt j x))
  have hB' (j : Fin (K+1)) : gt72Spec N k ν A ε η E'
      (fun x => gtClip k (gtDual N (k-1) (F' j) x)) (Bt j) := by
    refine gt72Spec_scale_down N k ν A ε η s hs E _ _ _ (fun x => ?_) (hBt j)
    rw [gt73Clip k _ (gt72_dual_bound_range k _ (hAbsFt j x)), gt73Clip k _ (hRange j x).1]
    exact (hRange j x).2
  obtain ⟨hNear, Γ, hΓ, hΓmass, hΓuni⟩ := hUN F' hF' Bt hB'
  let H := gtDual N (k-1) R
  have hH : ∀ x, |H x| ≤ (9/8:ℝ)*M₀ := hAbsN _ hRmajor
  have hHnear (x : gtMod N) : |H x - gtCondAvg N D H x| ≤ 2*ε := by
    let G := gtDual N (k-1) (F' (Fin.last K))
    have hHG : H = fun y => s*G y := by
      funext y
      simpa [H, G, Ft, F', s, q] using (hRange (Fin.last K) y).2
    have hGx : |G x - gtCondAvg N D G x| ≤ ε := hNear (Fin.last K) x
    rw [hHG, gt72_condAvg_smul, ← mul_sub, abs_mul, abs_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hGx hs0).trans
      (mul_le_mul_of_nonneg_right (hsa.trans (by norm_num)) hε.le)
  have hCorr := gt82_corr_of_not_uniform k hk ν hν N R ε hε hR
  have hMassΩ : gt82Mass N Ω (ν N) ≤ C*Real.sqrt η := by
    simpa only [gt82Mass, mul_comm (gtIndic N Ω _)] using hΩmass
  have hMassΓ : gt82Mass N Γ (ν N) ≤ D0*Real.sqrt η := by
    simpa only [gt82Mass, mul_comm (gtIndic N Γ _)] using hΓmass
  have hAvg : (gtAvg (gtMod N) fun x => ν N x + 1) ≤ 3 := by
    rw [gtAvg_add, gtAvg_const]
    linarith
  have hCorErr : 2*((9/8:ℝ)*M₀)*(gt82Mass N Ω (ν N)+gt82Mass N Γ (ν N)) +
      2*(2*ε)*(gtAvg (gtMod N) fun x => ν N x + 1) ≤ Real.sqrt ε/8 := by
    have hm : gt82Mass N Ω (ν N)+gt82Mass N Γ (ν N) ≤ (C+D0)*Real.sqrt η := by
      linarith only [hMassΩ, hMassΓ]
    have hb := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*((9/8:ℝ)*M₀))).trans hErrη
    have ha' := mul_le_mul_of_nonneg_left hAvg (by positivity : 0 ≤ 2*(2*ε))
    linarith only [hb, ha', gt82_small_eps ε hε.le he.le]
  have hCost : 12*gt82Mass N Γ (ν N)+4*gt82Mass N Ω (ν N) ≤ ε/(16*M₀^2) := by
    refine le_trans ?_ hCostη
    linarith only [hMassΩ, hMassΓ]
  have hu := gt82_off_bound N (gt73Join B) Ω f (ν N) (fun x => (hf x).2) _
    hCa hΩuniform
  have hv := gt82_off_bound N D Γ f (ν N) (fun x => (hf x).2) _ hDa hΓuni
  have hEnergy := gt82_exact_increment_from_budget N (gt73Join B) D hRef Ω Γ hΓ f (ν N) H
    (fun x => (hf x).1) (fun x => (hf x).2) hu hv M₀ ε hM₀ hε.le hH hHnear
    (by rw [hRcut]; exact hCorr) hCorErr hCost
  refine ⟨Ω ∪ Γ, Set.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro hΩ x y hxy
    exact or_congr (hΩ x y (hRef x y hxy)) (hΓ x y hxy)
  · have hm := gt82Mass_union_le N Ω Γ (ν N) hνN
    have h := hm.trans (show gt82Mass N Ω (ν N)+gt82Mass N Γ (ν N) ≤ (C+D0)*Real.sqrt η by
      linarith only [hMassΩ, hMassΓ])
    simpa only [gt82Mass, mul_comm (gtIndic N (Ω ∪ Γ) _)] using h
  · intro x
    have h0 : 0 ≤ (C+D0)*Real.sqrt η := by positivity
    by_cases hx : x ∈ Ω ∪ Γ
    · simpa only [gtIndic, ite_eq_left hx, sub_self, zero_mul, abs_zero] using h0
    · have hy : x ∉ Γ := fun h => hx (Or.inr h)
      have H := (hΓuni x).trans (show D0*Real.sqrt η ≤ (C+D0)*Real.sqrt η by linarith only [hβ])
      simpa only [gtIndic, ite_eq_right hx, ite_eq_right hy] using H
  · simpa only [gt82Energy, gt82Cut_indic, M₀, q] using hEnergy

theorem gt82_good_step (hStep : gt82Iterative) : gt81StepHyp := by
  classical
  obtain ⟨ε₀, hε₀, hε₀1, hStep⟩ := hStep
  refine ⟨ε₀, hε₀, hε₀1, ?_⟩
  intro k K hk A ε C hA hε hεsmall hC
  obtain ⟨η₀, C', hη₀, hC', hCC', hStep⟩ := hStep k K hk A ε C hA hε hεsmall hC
  refine ⟨η₀, C', hη₀, hC', hCC', ?_⟩
  intro η hη hηsmall E hE ν hν
  filter_upwards [hStep η hη hηsmall E hE ν hν] with N hSN
  intro hParts f hf S hBad
  obtain ⟨_, hRmajor, hNext⟩ :=
    hSN f hf S.F S.major S.B S.parts S.Ω S.mass S.uniform hBad
  let R := gt81Residual S f
  obtain ⟨Bplus, hBplus⟩ := hParts (fun x => gtClip k (gtDual N (k-1) R x))
  obtain ⟨Ω', hsub, hmeas, hmass, hunif, hEinc⟩ := hNext Bplus hBplus
  let T : gt81State N k (K+1) ν A ε η C' E := {
    F := Fin.snoc S.F R
    B := Fin.snoc S.B Bplus
    Ω := Ω'
    major := fun j x => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]
        exact hRmajor x
      · have hle : (1+C*Real.sqrt η)*(ν N x+1) ≤ (1+C'*Real.sqrt η)*(ν N x+1) := by
          have h₀ := mul_le_mul_of_nonneg_right hCC' (Real.sqrt_nonneg η)
          have h₁ : 0 ≤ ν N x+1 := by linarith only [hν.1.1 N x]
          exact mul_le_mul_of_nonneg_right (by linarith only [h₀]) h₁
        simpa using (S.major i x).trans hle
    parts := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hBplus
      · simpa using S.parts i
    measurable := hmeas S.measurable
    mass := hmass
    uniform := hunif }
  exact ⟨T, hsub, fun i => by simp [T], by simp [T, R], hEinc⟩

/- Szemeredi input: Gabriel Dahia, Copyright 2026, Apache-2.0.
Source: gdahia/densityhalesjewett at 478533c4; gdahia/ShelahHalesJewett at 8a91fc0.
Adapted to prover version 4.36 and to a standalone file with qualified declarations.
License text is reproduced in the accompanying metadata. -/

open Combinatorics
























open Finset Function in
open Combinatorics in
variable {η α ι θ κ : Type*} in
lemma DensityHalesJewett.Subspace.injective (V : Combinatorics.Subspace η α ι) :
    Function.Injective V := by
  intro x y hxy
  funext e
  obtain ⟨i, hi⟩ := V.proper e
  simpa [V.apply_inr hi] using congrFun hxy i


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.range [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) : Finset (ι → α) :=
  univ.image V

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.mem_range [Fintype (η → α)] [DecidableEq (ι → α)]
    {V : Combinatorics.Subspace η α ι} {w : ι → α} :
    w ∈ range V ↔ ∃ x, V x = w := by
  simp [range]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.IsContained (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : Prop :=
  ∀ x, V x ∈ A


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η) :
    Combinatorics.Subspace θ α ι where
  idxFun i := (V.idxFun i).elim Sum.inl W.idxFun
  proper e := by
    obtain ⟨j, hj⟩ := W.proper e
    obtain ⟨i, hi⟩ := V.proper j
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, hj]

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.compose_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → α) : compose V W x = V (W x) := by
  funext i
  cases hi : V.idxFun i <;> simp [compose, Combinatorics.Subspace.coe_apply, hi]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.repeatInitial {m M : ℕ} (α : Type*) (hm : 1 ≤ m) (hmM : m ≤ M) :
    Combinatorics.Subspace (Fin m) α (Fin M) where
  idxFun i := Sum.inr <|
    if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, Nat.zero_lt_of_lt hm⟩
  proper e := by
    refine ⟨Fin.castLE hmM e, ?_⟩
    simp only [Fin.castLE, e.isLt, ↓reduceDIte]

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.repeatInitial_map {β : Type*} {m M : ℕ} {α : Type*} (hm : 1 ≤ m) (hmM : m ≤ M)
    (f : β → α) (x : Fin m → β) :
    repeatInitial α hm hmM (f ∘ x) = f ∘ repeatInitial β hm hmM x := by
  funext i
  simp only [Function.comp_apply, (repeatInitial α hm hmM).apply_inr rfl,
    (repeatInitial β hm hmM).apply_inr rfl]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.concat (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ) :
    Combinatorics.Subspace (η ⊕ θ) α (ι ⊕ κ) where
  idxFun := Sum.elim
    (fun i ↦ (V.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inl e))
    (fun i ↦ (W.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inr e))
  proper e := by
    cases e with
    | inl e =>
      obtain ⟨i, hi⟩ := V.proper e
      refine ⟨Sum.inl i, ?_⟩
      simp only [hi, Sum.elim_inl, Sum.elim_inr]
    | inr e =>
      obtain ⟨i, hi⟩ := W.proper e
      refine ⟨Sum.inr i, ?_⟩
      simp only [hi, Sum.elim_inr]

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.concat_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ)
    (x : η → α) (y : θ → α) : concat V W (Sum.elim x y) =
      Sum.elim (V x) (W y) := by
  funext i
  cases i with
  | inl i => cases hi : V.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]
  | inr i => cases hi : W.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.lineToSubspaceFinOne (l : Combinatorics.Line α ι) :
    Combinatorics.Subspace (Fin 1) α ι :=
  l.toSubspaceUnit.reindex finOneEquiv.symm (Equiv.refl _) (Equiv.refl _)

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.lineToSubspaceFinOne_apply (l : Combinatorics.Line α ι) (x : Fin 1 → α) :
    lineToSubspaceFinOne l x = l (x 0) := by
  funext i
  simp [lineToSubspaceFinOne, Fin.eq_zero]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.relativeDensity [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : ℚ≥0 :=
  (univ.filter fun x ↦ V x ∈ A).dens


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.Lines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) :=
  {l : Combinatorics.Line α ι // ∀ a, l a ∈ range V}


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := by
    obtain ⟨e, he⟩ := l.proper
    obtain ⟨i, hi⟩ := V.proper e
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, he]

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.composeLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : composeLine V l a = V (l a) := by
  funext i
  cases hi : V.idxFun i <;>
    simp [composeLine, Combinatorics.Line.coe_apply, Combinatorics.Subspace.coe_apply, hi]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.composeLineToLines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) : Lines V :=
  ⟨composeLine V l, fun a ↦ mem_range.mpr ⟨l a, (composeLine_apply V l a).symm⟩⟩


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
noncomputable def DensityHalesJewett.Subspace.parameterWord [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) : η → α :=
  Classical.choose <| mem_range.mp (q.2 a)

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
lemma DensityHalesJewett.Subspace.parameterWord_apply [Fintype (η → α)] [DecidableEq (ι → α)]
    {V : Combinatorics.Subspace η α ι} (q : Lines V) (a : α) :
    V (parameterWord V q a) = q.1 a :=
  Classical.choose_spec <| mem_range.mp (q.2 a)


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
noncomputable def DensityHalesJewett.Subspace.properCoordinate (V : Combinatorics.Subspace η α ι) (e : η) : ι :=
  Classical.choose <| V.proper e

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
lemma DensityHalesJewett.Subspace.properCoordinate_spec (V : Combinatorics.Subspace η α ι) (e : η) :
    V.idxFun (properCoordinate V e) = Sum.inr e :=
  Classical.choose_spec <| V.proper e


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
noncomputable def DensityHalesJewett.Subspace.uncomposeLine [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) : Combinatorics.Line α η where
  idxFun e := q.1.idxFun (properCoordinate V e)
  proper := by
    obtain ⟨j, hj⟩ := q.1.proper
    cases hVj : V.idxFun j with
    | inl b =>
      obtain ⟨a, hab⟩ := exists_ne b
      refine absurd ?_ hab
      rw [← q.1.apply_none a j hj, ← parameterWord_apply q a]
      exact V.apply_inl hVj
    | inr e =>
      cases hq : q.1.idxFun (properCoordinate V e) with
      | none => exact ⟨e, hq⟩
      | some c =>
        obtain ⟨a, hac⟩ := exists_ne c
        exact absurd (by rw [← q.1.apply_none a j hj, ← q.1.apply_some hq,
          ← parameterWord_apply q a, V.apply_inr (properCoordinate_spec V e),
          V.apply_inr hVj]) hac

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
lemma DensityHalesJewett.Subspace.uncomposeLine_apply [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    {V : Combinatorics.Subspace η α ι} (q : Lines V) (a : α) :
    V (uncomposeLine V q a) = q.1 a := by
  funext i
  cases hi : V.idxFun i with
  | inl b => rw [V.apply_inl hi, ← parameterWord_apply q a, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi]
    change q.1 a (properCoordinate V e) = q.1 a i
    rw [← parameterWord_apply q a, V.apply_inr (properCoordinate_spec V e), V.apply_inr hi]



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
noncomputable def DensityHalesJewett.Subspace.linesEquiv [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) :
    Combinatorics.Line α η ≃ Lines V where
  toFun := composeLineToLines V
  invFun := uncomposeLine V
  left_inv := by
    intro l
    apply Combinatorics.Line.coe_injective
    funext a
    apply injective V
    rw [uncomposeLine_apply]
    exact composeLine_apply V l a
  right_inv := by
    intro q
    apply Subtype.ext
    change composeLine V (uncomposeLine V q) = q.1
    apply Combinatorics.Line.coe_injective
    funext a
    rw [composeLine_apply]
    exact uncomposeLine_apply q a


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.mapLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι :=
  composeLine V l

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
lemma DensityHalesJewett.Subspace.mapLine_eq_composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    mapLine V l = composeLine V l :=
  rfl

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.mapLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : mapLine V l a = V (l a) :=
  composeLine_apply V l a


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.restrictAlphabet {β : Type*} [Fintype (η → β)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (e : β ↪ α) : Finset (ι → α) :=
  univ.image fun x ↦ V (e ∘ x)


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.map {β : Type*} (f : α → β) (V : Combinatorics.Subspace η α ι) :
    Combinatorics.Subspace η β ι where
  idxFun i := (V.idxFun i).map f id
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨i, by simp [hi]⟩

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.map_apply {β : Type*} (f : α → β) (V : Combinatorics.Subspace η α ι) (x : η → α) :
    map f V (f ∘ x) = f ∘ V x := by
  funext i
  cases hi : V.idxFun i <;> simp [map, Combinatorics.Subspace.coe_apply, hi]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.fixSuffix {κ : Type*} (V : Combinatorics.Subspace η α ι) (y : κ → α) :
    Combinatorics.Subspace η α (ι ⊕ κ) where
  idxFun := Sum.elim V.idxFun (Sum.inl ∘ y)
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨Sum.inl i, hi⟩

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.fixSuffix_apply {κ : Type*} (V : Combinatorics.Subspace η α ι) (y : κ → α) (x : η → α) :
    fixSuffix V y x = Sum.elim (V x) y := by
  funext i
  cases i <;> simp [fixSuffix, Combinatorics.Subspace.coe_apply]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
def DensityHalesJewett.Subspace.fixSuffixReindex {κ ζ : Type*} (e : ι ⊕ κ ≃ ζ) (V : Combinatorics.Subspace η α ι)
    (y : κ → α) : Combinatorics.Subspace η α ζ :=
  (fixSuffix V y).reindex (Equiv.refl _) (Equiv.refl _) e

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {η α ι θ κ : Type*} in
@[simp]
lemma DensityHalesJewett.Subspace.fixSuffixReindex_apply {κ ζ : Type*} (e : ι ⊕ κ ≃ ζ) (V : Combinatorics.Subspace η α ι)
    (y : κ → α) (x : η → α) : fixSuffixReindex e V y x = Sum.elim (V x) y ∘ e.symm := by
  funext i
  simp [fixSuffixReindex, Combinatorics.Subspace.reindex_apply]



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
def DensityHalesJewett.transportSubspace {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) : Combinatorics.Subspace η α ι where
  idxFun c := Sum.elim (fun a ↦ Sum.inl (z a)) V.idxFun (e c)
  proper x := by
    obtain ⟨c, hc⟩ := V.proper x
    exact ⟨e.symm (Sum.inr c), by simp only [Equiv.apply_symm_apply, Sum.elim_inr, hc]⟩

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
@[simp]
lemma DensityHalesJewett.transportSubspace_apply {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) (x : η → α) :
    transportSubspace e z V x = Sum.elim z (V x) ∘ e := by
  funext c
  simp only [Combinatorics.Subspace.coe_apply, transportSubspace, Function.comp_apply]
  cases e c <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Combinatorics.Subspace.coe_apply]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
noncomputable def DensityHalesJewett.parameterPreimage {η α ι : Type*} [Fintype (η → α)]
    (V : Combinatorics.Subspace η α ι) (D : Finset (ι → α)) : Finset (η → α) := by
  classical
  apply univ.filter
  intro x
  exact V x ∈ D
































open Finset in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) (x : ι → α) : Finset (κ → α) :=
  univ.filter fun y ↦ Sum.elim x y ∈ A

open Finset in
open scoped BigOperators in
open DensityHalesJewett in
@[simp]
lemma DensityHalesJewett.mem_fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {A : Finset (ι ⊕ κ → α)} {x : ι → α} {y : κ → α} :
    y ∈ fiber A x ↔ Sum.elim x y ∈ A := by
  simp [fiber]


open Finset in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.average_density_fiber {α ι κ : Type*} [Fintype (ι → α)] [Fintype (κ → α)]
    [Fintype (ι ⊕ κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) :
    (𝔼 x : ι → α, ((fiber A x).dens : ℝ)) = (A.dens : ℝ) := by
  classical
  simp_rw [← expect_indicator_one]
  rw [← expect_product']
  apply expect_equiv (Equiv.sumArrowEquivProdArrow ι κ α).symm
  · simp
  · rintro ⟨x, y⟩ -
    simp [Set.indicator_apply, Equiv.sumArrowEquivProdArrow]



open Finset in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.density_ge_threshold {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {a b : ℝ} (hf₁ : ∀ x, f x ≤ 1)
    (hba : b < a) (havg : a ≤ 𝔼 x : X, f x) :
    (a - b) / (1 - b) ≤
      ((univ.filter fun x ↦ b ≤ f x).dens : ℝ) := by
  classical
  let H := univ.filter fun x ↦ b ≤ f x
  change (a - b) / (1 - b) ≤ (H.dens : ℝ)
  have h1b : 0 < 1 - b := by
    rw [sub_pos]
    exact hba.trans_le <| havg.trans <|
      expect_le univ_nonempty fun x _ ↦ hf₁ x
  rw [div_le_iff₀ h1b, sub_le_iff_le_add]
  apply havg.trans
  convert expect_le_expect (s := univ) (f := f)
    (g := fun x ↦ b + (1 - b) * Set.indicator (H : Set X) 1 x) ?_ using 1
  · symm
    rw [expect_add_distrib]
    simp only [Fintype.expect_const, ← mul_expect, expect_indicator_one]
    ring
  · intro x _
    by_cases hx : b ≤ f x <;> simp [H, hx] <;> linarith [hf₁ x]
































open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.IsDHJDimension (k : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ A : Finset (Fin n → Fin k), δ * (k : ℝ) ^ n ≤ #A →
    ∃ l : Combinatorics.Line (Fin k) (Fin n), ∀ a, l a ∈ A



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.IsDHJDimension.mono {k n : ℕ} {δ ρ : ℝ} (h : IsDHJDimension k δ n) (hδρ : δ ≤ ρ) :
    IsDHJDimension k ρ n :=
  fun A hA ↦ h A ((mul_le_mul_of_nonneg_right hδρ (by positivity)).trans hA)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.IsDHJBound (k : ℕ) (F : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n, F δ ≤ n → IsDHJDimension k δ n



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_one_of_density {k n : ℕ} {δ : ℝ} (h : IsDHJDimension k δ n)
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin 1) (Fin k) (Fin n), IsContained V A := by
  obtain ⟨l, hl⟩ := h A hA
  refine ⟨lineToSubspaceFinOne l, ?_⟩
  intro x
  simpa using hl (x 0)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
noncomputable def DensityHalesJewett.Subspace.lineIndexEquiv (α ι : Type*) :
    Combinatorics.Line α ι ≃
      {f : ι → Option α // ¬ ∀ i, f i ≠ none} where
  toFun l := ⟨l.idxFun, by simpa using l.proper⟩
  invFun f := ⟨f, by simpa using f.property⟩
  left_inv l := by cases l; rfl
  right_inv _ := Subtype.ext rfl


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
noncomputable def DensityHalesJewett.Subspace.fixedIndexWordEquiv (α ι : Type*) [Nonempty α] :
    {f : ι → Option α // ∀ i, f i ≠ none} ≃ (ι → α) where
  toFun f i := (f.1 i).getD (Classical.arbitrary α)
  invFun x := ⟨some ∘ x, by simp⟩
  left_inv f := by
    refine Subtype.ext (funext ?_)
    intro i
    cases hi : f.1 i with
    | none => exact (f.2 i hi).elim
    | some b => simp [hi]
  right_inv x := by simp


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.card_line {k : ℕ} (m : ℕ) (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] :
    Fintype.card (Combinatorics.Line (Fin k) (Fin m)) = (k + 1) ^ m - k ^ m := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Fintype.card_congr (lineIndexEquiv (Fin k) (Fin m)),
    Fintype.card_subtype_compl (fun f : Fin m → Option (Fin k) ↦ ∀ i, f i ≠ none),
    Fintype.card_pi_const, Fintype.card_option, Fintype.card_fin,
    Fintype.card_congr (fixedIndexWordEquiv (Fin k) (Fin m)),
    Fintype.card_pi_const, Fintype.card_fin]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
noncomputable abbrev DensityHalesJewett.Subspace.lineFintype (k m : ℕ) : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
  Fintype.ofInjective (fun l ↦ l.idxFun) fun l₁ l₂ h ↦ by
    cases l₁
    cases l₂
    cases h
    rfl


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.emptyAlphabetSubspace {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Combinatorics.Subspace (Fin m) (Fin 0) (Fin n) where
  idxFun i := Sum.inr ⟨i.val % m, Nat.mod_lt _ (Nat.zero_lt_of_lt hm)⟩
  proper e := ⟨Fin.castLE hmn e, by simp [Nat.mod_eq_of_lt e.isLt]⟩


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.density_le_of_card_le {k n : ℕ} (hk : 0 < k) {δ : ℝ}
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    δ ≤ (A.dens : ℝ) := by
  rw [nnratCast_dens, le_div_iff₀ (by simp [hk])]
  simpa using hA



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.card_le_of_density_le {k n : ℕ} (hk : 0 < k) {δ : ℝ}
    {A : Finset (Fin n → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    δ * (k : ℝ) ^ n ≤ #A := by
  rw [nnratCast_dens, le_div_iff₀ (by simp [hk])] at hA
  simpa using hA


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_fiber_density {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset X) (f : X → Y) :
    ∃ y, (s.filter fun x ↦ f x = y).dens ≥ (s.dens : ℝ) / Fintype.card Y := by
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (fun _ _ ↦ mem_univ _)
    univ_nonempty (s := s) (f := f) (b := (#s : ℝ) / Fintype.card Y) (by simp [mul_div_cancel₀])
  refine ⟨y, ?_⟩
  rw [ge_iff_le, nnratCast_dens, nnratCast_dens, div_right_comm]
  gcongr


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.half_density_prefixes {k p q : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    δ / 2 ≤
      ((univ.filter fun x : Fin p → Fin k ↦ δ / 2 ≤ ((fiber A x).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hδ₁ : δ ≤ 1 := hA.trans (by exact_mod_cast dens_le_one)
  refine le_trans ?_ (density_ge_threshold (fun x ↦ by exact_mod_cast dens_le_one)
    (by linarith : δ / 2 < δ) (by rwa [average_density_fiber]))
  rw [le_div_iff₀ (by linarith)]
  nlinarith


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_line_of_fiber_density {k p q : ℕ} (hk : 0 < k) {δ : ℝ}
    (hq : IsDHJDimension k δ q)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} {x : Fin p → Fin k}
    (hx : δ ≤ ((fiber A x).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q), ∀ a, Sum.elim x (l a) ∈ A := by
  obtain ⟨l, hl⟩ := hq (fiber A x) (card_le_of_density_le hk hx)
  exact ⟨l, fun a ↦ mem_fiber.mp (hl a)⟩





open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_line_forall_mem_slices {P : Type*} [Fintype P] {k q : ℕ} (hk : 0 < k) {δ ρ : ℝ}
    (hq : IsDHJDimension k δ q) (S : P → Finset (Fin q → Fin k)) {B : Finset P} (hρ : 0 < ρ)
    (hB : ρ ≤ (B.dens : ℝ)) (hS : ∀ y ∈ B, δ ≤ ((S y).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q),
      ρ / ((k + 1) ^ q - k ^ q : ℕ) ≤ ((univ.filter fun y ↦ ∀ a, l a ∈ S y).dens : ℝ) := by
  classical
  let := lineFintype k q
  have hline (y : P) (hy : y ∈ B) : ∃ l : Combinatorics.Line (Fin k) (Fin q), ∀ a, l a ∈ S y :=
    hq (S y) (card_le_of_density_le hk (hS y hy))
  obtain ⟨y₀, hy₀⟩ := (dens_pos (s := B)).1 (by exact_mod_cast hρ.trans_le hB)
  have : Nonempty (Combinatorics.Line (Fin k) (Fin q)) := ⟨(hline y₀ hy₀).choose⟩
  choose! lineAt hlineAt using hline
  obtain ⟨l, hl⟩ := exists_fiber_density B lineAt
  refine ⟨l, le_trans ?_ (hl.trans ?_)⟩
  · rw [← card_line q hk]
    gcongr
  · refine mod_cast dens_le_dens ?_
    intro y hy
    obtain ⟨hyB, rfl⟩ := mem_filter.1 hy
    simpa using hlineAt y hyB


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_common_dense_line {k p q : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) (hq : IsDHJDimension k (δ / 2) q)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q),
      δ / (2 * ((k + 1) ^ q - k ^ q : ℕ)) ≤
        ((univ.filter fun x : Fin p → Fin k ↦ ∀ a, Sum.elim x (l a) ∈ A).dens : ℝ) := by
  obtain ⟨l, hl⟩ := exists_line_forall_mem_slices hk hq (fiber A) (half_pos hδ)
    (half_density_prefixes hk hδ hA) fun x hx ↦ (mem_filter.1 hx).2
  exact ⟨l, by simpa [div_div] using hl⟩


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : Finset (Fin p ⊕ Fin q → Fin alphabet) :=
  A.map (e.arrowCongr (Equiv.refl (Fin alphabet))).symm.toEmbedding

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
@[simp]
lemma DensityHalesJewett.Subspace.mem_splitWords {alphabet p q n : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {A : Finset (Fin n → Fin alphabet)} {w : Fin p ⊕ Fin q → Fin alphabet} :
    w ∈ splitWords e A ↔ w ∘ e.symm ∈ A := by
  rw [splitWords, mem_map_equiv, Equiv.symm_symm]
  rfl

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
@[simp]
lemma DensityHalesJewett.Subspace.dens_splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : (splitWords e A).dens = A.dens := by
  rw [splitWords, dens_map_equiv]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.cutEquiv {p q n : ℕ} (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
noncomputable def DensityHalesJewett.Subspace.densityBound (k : ℕ) (F : ℝ → ℕ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | 1, δ => F δ
  | m + 2, δ =>
    densityBound k F (m + 1)
        (δ / (2 * ((k + 1) ^ max 1 (F (δ / 2)) - k ^ max 1 (F (δ / 2)) : ℕ))) +
      max 1 (F (δ / 2))

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.densityBound_succ (k : ℕ) (F : ℝ → ℕ) {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    densityBound k F (m + 1) δ =
      densityBound k F m
          (δ / (2 * ((k + 1) ^ max 1 (F (δ / 2)) - k ^ max 1 (F (δ / 2)) : ℕ))) +
        max 1 (F (δ / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_isContained_of_concat_mem {k m p q n : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {A : Finset (Fin n → Fin k)} {V : Combinatorics.Subspace (Fin m) (Fin k) (Fin p)}
    {l : Combinatorics.Line (Fin k) (Fin q)} (h : ∀ x a, Sum.elim (V x) (l a) ∈ splitWords e A) :
    ∃ W : Combinatorics.Subspace (Fin (m + 1)) (Fin k) (Fin n), IsContained W A := by
  refine ⟨(concat V (lineToSubspaceFinOne l)).reindex finSumFinEquiv (Equiv.refl _) e, ?_⟩
  intro z
  have hz : z ∘ finSumFinEquiv = Sum.elim (fun i ↦ z (Fin.castAdd 1 i)) fun _ ↦ z (Fin.last m) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => rw [Fin.eq_zero i]; rfl
  convert mem_splitWords.1 (h (fun i ↦ z (Fin.castAdd 1 i)) (z (Fin.last m))) using 1
  funext i
  simp [Combinatorics.Subspace.reindex_apply, hz]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_of_density {k : ℕ} (hk : 0 < k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : densityBound k F m δ ≤ n)
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin n), IsContained V A := by
  classical
  induction m, hm using Nat.le_induction generalizing δ n with
  | base => exact exists_one_of_density (hF δ hδ n hn) hA
  | succ m hm ih =>
    rw [densityBound_succ k F hm] at hn
    set q := max 1 (F (δ / 2))
    have hpq : n - q + q = n := Nat.sub_add_cancel (by omega)
    obtain ⟨l, hl⟩ := exists_common_dense_line (A := splitWords (cutEquiv hpq) A) hk hδ
      (hF _ (half_pos hδ) q (le_max_right _ _)) (by simpa using density_le_of_card_le hk hA)
    obtain ⟨V, hV⟩ := ih (div_pos hδ (mul_pos two_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_left (lt_add_one k) (by positivity)))))) (by omega)
      (card_le_of_density_le hk hl)
    exact exists_isContained_of_concat_mem fun x ↦ (mem_filter.1 (hV x)).2


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.blockSubspace (α : Type*) (m : ℕ) : Combinatorics.Subspace (Fin m) α (Fin m) where
  idxFun i := Sum.inr i
  proper e := ⟨e, rfl⟩

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
@[simp]
lemma DensityHalesJewett.Subspace.blockSubspace_apply {α : Type*} {m : ℕ} (x : Fin m → α) : blockSubspace α m x = x := by
  funext i
  exact (blockSubspace α m).apply_inr rfl


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.prependFixed {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) : Combinatorics.Subspace η α (Fin (m + p)) :=
  transportSubspace finSumFinEquiv.symm u V

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
@[simp]
lemma DensityHalesJewett.Subspace.prependFixed_apply {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) (x : η → α) :
    prependFixed u V x = Sum.elim u (V x) ∘ finSumFinEquiv.symm :=
  transportSubspace_apply finSumFinEquiv.symm u V x


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.prependCoords {m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin m ⊕ Fin r :=
  ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin q))).trans
      (Equiv.sumAssoc (Fin m) (Fin p) (Fin q))).trans ((Equiv.refl (Fin m)).sumCongr e)


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.prependCut {m p q r n : ℕ} (h : m + r = n) (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin n :=
  (prependCoords e).trans (cutEquiv h)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.concat_prependFixed {alphabet η m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r)
    (u : Fin m → Fin alphabet) (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCoords e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) := by
  funext s
  cases s with
  | inl a => simp [prependCoords]
  | inr b =>
      cases hb : e.symm b <;> simp [prependCoords, hb]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.concat_prependFixed_cut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCut h e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) ∘
        (cutEquiv h).symm := by
  rw [← concat_prependFixed e u V x y]
  rfl



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.fiber_splitWords_prependCut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (A : Finset (Fin n → Fin alphabet)) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p)) (x : Fin η → Fin alphabet) :
    fiber (splitWords (prependCut h e) A) (prependFixed u V x) =
      fiber (splitWords e (fiber (splitWords (cutEquiv h) A) u)) (V x) := by
  ext y
  simp only [mem_fiber, mem_splitWords]
  rw [concat_prependFixed_cut]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_denser_fiber {alphabet m q : ℕ} (halphabet : 0 < alphabet) {ε : ℝ} (hε : 0 < ε)
    {A : Finset (Fin m ⊕ Fin q → Fin alphabet)} {u₀ : Fin m → Fin alphabet}
    (hu₀ : ((fiber A u₀).dens : ℝ) < (A.dens : ℝ) - ε) :
    ∃ u, (A.dens : ℝ) + ε / (alphabet : ℝ) ^ m ≤ ((fiber A u).dens : ℝ) := by
  by_contra! h
  have hpow : (0 : ℝ) < (alphabet : ℝ) ^ m := pow_pos (Nat.cast_pos.2 halphabet) m
  have hsum : ∑ u : Fin m → Fin alphabet,
      ((A.dens : ℝ) + ε / (alphabet : ℝ) ^ m - (fiber A u).dens) = ε := by
    rw [sum_sub_distrib, sum_const, ← card_mul_expect, average_density_fiber, card_univ,
      nsmul_eq_mul]
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
    rw [mul_add, mul_div_cancel₀ _ hpow.ne']
    ring
  linarith [(single_le_sum (fun u _ ↦ sub_nonneg.2 (h u).le) (mem_univ u₀)).trans_eq hsum,
    div_pos hε hpow]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
def DensityHalesJewett.Subspace.VariableCutFibersSufficient (alphabet dimension : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ A : Finset (Fin n → Fin alphabet),
    ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
      ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
        ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.forall_or_exists_denser_fiber {alphabet dimension r n : ℕ} (halphabet : 0 < alphabet)
    {ε : ℝ} (hε : 0 < ε) (hd : dimension + r = n) (A : Finset (Fin n → Fin alphabet)) :
    (∀ u, (A.dens : ℝ) - ε ≤ ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ)) ∨
      ∃ u, (A.dens : ℝ) + ε / (alphabet : ℝ) ^ dimension ≤
        ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ) := by
  rw [or_iff_not_imp_left, not_forall]
  rintro ⟨u₀, hu₀⟩
  simpa using exists_denser_fiber halphabet hε (A := splitWords (cutEquiv hd) A) (u₀ := u₀)
    (by rw [dens_splitWords]; exact not_le.1 hu₀)





open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_variableCut_of_one_le_add_mul {alphabet dimension : ℕ}
    (halphabet : 0 < alphabet) {ε : ℝ} (hε : 0 < ε) (t : ℕ) {n : ℕ}
    (hn : dimension * (t + 1) < n) (A : Finset (Fin n → Fin alphabet))
    (hA : 1 ≤ (A.dens : ℝ) + t * (ε / (alphabet : ℝ) ^ dimension)) :
    ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
      ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
        ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ) := by
  induction t using Nat.strong_induction_on generalizing n A with
  | _ t ih =>
    have hdn : dimension < n := (Nat.le_mul_of_pos_right _ t.succ_pos).trans_lt hn
    have hd : dimension + (n - dimension) = n := by omega
    obtain h | ⟨u, hu⟩ := forall_or_exists_denser_fiber halphabet hε hd A
    · exact ⟨dimension, n - dimension, cutEquiv hd, by omega, blockSubspace _ dimension,
        by simpa using h⟩
    have hε' := div_pos hε (pow_pos (Nat.cast_pos.2 halphabet) dimension)
    obtain _ | t := t
    · rw [Nat.cast_zero, zero_mul, add_zero] at hA
      linarith [hu.trans (by exact_mod_cast dens_le_one : _ ≤ (1 : ℝ))]
    obtain ⟨p, q, e, hq, V, hV⟩ := ih t (lt_add_one t)
      (Nat.lt_sub_of_add_lt (by rwa [mul_add_one] at hn)) (fiber (splitWords (cutEquiv hd) A) u)
      (by rw [Nat.cast_add_one] at hA; linarith)
    refine ⟨dimension + p, q, prependCut hd e, hq, prependFixed u V, ?_⟩
    intro x
    rw [fiber_splitWords_prependCut]
    linarith [hV x]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
noncomputable def DensityHalesJewett.Subspace.variableCutFibersBound (alphabet dimension : ℕ) (ε : ℝ) : ℕ :=
  dimension * (⌊(alphabet : ℝ) ^ dimension / ε⌋₊ + 1 + 1) + 1



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.variableCutFibersSufficient_of_le {alphabet dimension : ℕ}
    (hdimension : 1 ≤ dimension) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : variableCutFibersBound alphabet dimension ε ≤ n) :
    VariableCutFibersSufficient alphabet dimension ε n := by
  rw [variableCutFibersBound] at hn
  intro A
  obtain rfl | halphabet := Nat.eq_zero_or_pos alphabet
  · have hdn : dimension < n := (Nat.le_mul_of_pos_right _ (by omega)).trans_lt hn
    exact ⟨dimension, n - dimension, cutEquiv (by omega), by omega,
      emptyAlphabetSubspace hdimension le_rfl, fun x ↦ (x ⟨0, hdimension⟩).elim0⟩
  refine exists_variableCut_of_one_le_add_mul halphabet hε _ hn A
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [mul_div_assoc', ← div_div_eq_mul_div, one_le_div (by positivity)]
  exact_mod_cast (Nat.lt_floor_add_one _).le



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.variableCutFibersBound_mono {a d d' : ℕ} {ε ε' : ℝ} (ha : 1 ≤ a) (hd : d ≤ d')
    (hε' : 0 < ε') (hε : ε' ≤ ε) :
    variableCutFibersBound a d ε ≤ variableCutFibersBound a d' ε' := by
  unfold variableCutFibersBound
  gcongr
  exact_mod_cast ha



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.expect_dens_filter_comm {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop)
    [∀ x y, Decidable (P x y)] :
    𝔼 x, ((univ.filter (P x)).dens : ℝ) = 𝔼 y, ((univ.filter fun x ↦ P x y).dens : ℝ) := by
  simp_rw [← expect_indicator_one]
  rw [expect_comm]
  simp [Set.indicator_apply]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.average_restrictedParameterSlice {k M : ℕ}
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι) :
    expect univ (fun y : κ → Fin (k + 1) ↦
      ((univ.filter fun x : Fin M → Fin k ↦
        Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)) =
      expect univ (fun x : Fin M → Fin k ↦
        ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) :=
  (expect_dens_filter_comm fun x y ↦ Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).symm



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_dense_suffix_of_restricted_fibers {k M : ℕ} (hk : 0 < k) {δ : ℝ}
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hW : ∀ x : Fin M → Fin k,
      δ / 2 ≤ ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) :
    ∃ y : κ → Fin (k + 1),
      δ / 2 ≤
        ((univ.filter fun x : Fin M → Fin k ↦
          Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨y, -, hy⟩ := exists_le_of_le_expect univ_nonempty
    ((le_expect univ_nonempty fun x _ ↦ hW x).trans_eq (average_restrictedParameterSlice A W).symm)
  exact ⟨y, hy⟩



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.extend_restricted_subspace {k m M : ℕ} {ι κ ζ : Type*}
    [DecidableEq (ζ → Fin (k + 1))] {e : ι ⊕ κ ≃ ζ}
    {A : Finset (ζ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι} {y : κ → Fin (k + 1)}
    {S : Combinatorics.Subspace (Fin m) (Fin k) (Fin M)}
    (hS : ∀ x, (Sum.elim (W (Fin.castSucc ∘ S x)) y) ∘ e.symm ∈ A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ζ,
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  use compose (fixSuffixReindex e W y) (map Fin.castSucc S)
  intro w hw
  obtain ⟨x, -, rfl⟩ := mem_image.1 hw
  simpa using hS x




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
noncomputable def DensityHalesJewett.Subspace.restrictAlphabetBound (k : ℕ) (F : ℝ → ℕ) (m : ℕ) (δ : ℝ) : ℕ :=
  variableCutFibersBound (k + 1) (max 1 (densityBound k F m (δ / 2))) (δ / 2)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
lemma DensityHalesJewett.Subspace.exists_restrictAlphabet_subset {k : ℕ} (hk : 0 < k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : restrictAlphabetBound k F m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  classical
  have hA' := density_le_of_card_le k.succ_pos (A := A) (δ := δ) (by exact_mod_cast hA)
  obtain ⟨p, q, e, -, W, hW⟩ :=
    variableCutFibersSufficient_of_le (le_max_left _ _) (half_pos hδ) hn A
  obtain ⟨y, hy⟩ := exists_dense_suffix_of_restricted_fibers hk (δ := δ) (A := splitWords e A)
    (W := W) fun x ↦ by linarith [hW (Fin.castSucc ∘ x)]
  obtain ⟨S, hS⟩ := exists_of_density hk hF hm (half_pos hδ) (le_max_right 1 _)
    (card_le_of_density_le hk hy)
  refine extend_restricted_subspace (e := e) (W := W) (y := y) (S := S) ?_
  intro x
  simpa using hS x





























open Finset in
open Combinatorics in
structure Combinatorics.ArithmeticProgression (α : Type*) [AddMonoid α] (k : ℕ) where
  
  start : α
  
  diff : α
  diff_ne_zero : diff ≠ 0



open Finset in
open Combinatorics in
def Combinatorics.ArithmeticProgression.term {α : Type*} [AddMonoid α] {k : ℕ} (P : ArithmeticProgression α k)
    (i : Fin k) : α :=
  P.start + (i : ℕ) • P.diff



open Finset in
open Combinatorics in
open Combinatorics.ArithmeticProgression in
def Combinatorics.ArithmeticProgression.IsSubset {α S : Type*} [AddMonoid α] [Membership α S] {k : ℕ} (P : ArithmeticProgression α k)
    (s : S) : Prop :=
  ∀ i, P.term i ∈ s







open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.Line.baseEncode_isArithmeticProgression {k m : ℕ} (hk : 1 ≤ k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    ∃ P : Combinatorics.ArithmeticProgression ℕ k,
      ∀ a, P.term a = (finFunctionFinEquiv (l a) : ℕ) := by
  let d := ∑ i : Fin m, if l.idxFun i = none then k ^ (i : ℕ) else 0
  refine ⟨
    { start := (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ)
      diff := d
      diff_ne_zero := ?_ }, ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact Nat.ne_of_gt (sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i, mem_univ i, by simp [hi, Nat.zero_lt_of_lt hk]⟩)
  · intro a
    change (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ) + (a : ℕ) • d
      = (finFunctionFinEquiv (l a) : ℕ)
    simp only [finFunctionFinEquiv_apply]
    rw [nsmul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases hli : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hli]



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.card_sdiff_range_div_mul_lt {K N : ℕ} (hK : 0 < K) {A : Finset ℕ} (hAN : A ⊆ range N) :
    #(A \ range (N / K * K)) < K := by
  have h : A \ range (N / K * K) ⊆ Ico (N / K * K) N := fun x hx ↦ by
    rw [Finset.mem_sdiff, mem_range] at hx
    exact mem_Ico.2 ⟨not_lt.1 hx.2, mem_range.1 (hAN hx.1)⟩
  refine (card_le_card h).trans_lt ?_
  rw [Nat.card_Ico]
  have := Nat.mod_add_div' N K
  have := Nat.mod_lt N hK
  omega



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.filter_inter_range_div_eq {K Q q : ℕ} (hK : 0 < K) (A : Finset ℕ) (hq : q < Q) :
    {x ∈ A ∩ range (Q * K) | x / K = q} = A ∩ Ico (q * K) (q * K + K) := by
  have := Nat.mul_le_mul_right K hq
  rw [Nat.succ_mul] at this
  ext x
  have hx : x / K = q ↔ q * K ≤ x ∧ x < q * K + K := by
    rw [Nat.div_eq_iff hK]
    omega
  simp only [mem_filter, mem_inter, mem_range, mem_Ico, hx]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.exists_dense_digitBlock {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : 2 * K / δ ≤ N) {A : Finset ℕ} (hAN : A ⊆ range N)
    (hA : δ * N ≤ #A) :
    ∃ q : ℕ, δ / 2 * K ≤ #(A ∩ Ico (q * K) (q * K + K)) := by
  have hS : δ / 2 * N ≤ #(A ∩ range (N / K * K)) := by
    rw [← card_inter_add_card_sdiff A (range (N / K * K))] at hA
    push_cast at hA
    nlinarith [(div_le_iff₀ hδ).1 hN, (Nat.cast_lt (α := ℝ)).2 (card_sdiff_range_div_mul_lt hK hAN)]
  have hmaps (x) (hx : x ∈ A ∩ range (N / K * K)) : x / K ∈ range (N / K) :=
    mem_range.2 ((Nat.div_lt_iff_lt_mul hK).2 (mem_range.1 (mem_inter.1 hx).2))
  obtain ⟨x, hx⟩ : (A ∩ range (N / K * K)).Nonempty := card_pos.1 <| mod_cast
    (mul_pos (half_pos hδ) ((div_pos (by positivity) hδ).trans_le hN)).trans_le hS
  obtain ⟨q, hq, hcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps ⟨_, hmaps x hx⟩
    (b := δ / 2 * K) (by
      rw [card_range, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.div_mul_le_self N K : ((N / K : ℕ) : ℝ) * K ≤ N) (half_pos hδ).le])
  exact ⟨q, hcard.trans_eq (by rw [filter_inter_range_div_eq hK A (mem_range.1 hq)])⟩







open Finset in
open Combinatorics in
open Combinatorics.ArithmeticProgression in
theorem Combinatorics.ArithmeticProgression.exists_of_isDHJDimension {k m : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hm : DensityHalesJewett.IsDHJDimension k (δ / 2) m) {n : ℕ} (hn : 2 * (k : ℝ) ^ m / δ ≤ n)
    (A : Finset ℕ) (hAn : A ⊆ range n) (hAδ : δ * n ≤ #A) :
    ∃ P : ArithmeticProgression ℕ k, P.IsSubset A := by
  classical
  obtain ⟨q, hq⟩ := DensityHalesJewett.exists_dense_digitBlock (pow_pos hk m) hδ
    (by simpa using hn) hAn hAδ
  let e : (Fin m → Fin k) ↪ ℕ :=
    finFunctionFinEquiv.toEmbedding.trans (Fin.valEmbedding.trans (addLeftEmbedding (q * k ^ m)))
  have he : univ.map e = Ico (q * k ^ m) (q * k ^ m + k ^ m) := by
    rw [← Finset.map_map, ← Finset.map_map, map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range,
      ← Nat.Ico_zero_eq_range, map_add_left_Ico, add_zero]
  obtain ⟨l, hl⟩ := hm (univ.filter ((· ∈ A) ∘ e)) <| by
    rwa [← card_map e, ← filter_map, he, filter_mem_eq_inter, inter_comm, ← Nat.cast_pow]
  obtain ⟨P, hP⟩ := DensityHalesJewett.Line.baseEncode_isArithmeticProgression hk l
  refine ⟨⟨q * k ^ m + P.start, P.diff, P.diff_ne_zero⟩, ?_⟩
  intro a
  have h := (mem_filter.1 (hl a)).2
  simp only [e, Function.comp_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Fin.valEmbedding_apply, addLeftEmbedding_apply, ← hP] at h
  simpa [term, add_assoc] using h



























open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.InsensitiveEquiv {α ι : Type*} (i j : α) (x y : ι → α) : Prop :=
  ∀ a, a ≠ i → a ≠ j → ∀ c, (x c = a ↔ y c = a)


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.IsInsensitive {α ι : Type*} (i j : α) (D : Finset (ι → α)) : Prop :=
  ∀ ⦃x y⦄, InsensitiveEquiv i j x y → (x ∈ D ↔ y ∈ D)


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.transportWords {α ι ι' : Type*}
    (e : ι ≃ ι') (D : Finset (ι → α)) : Finset (ι' → α) :=
  D.map ((e.arrowCongr (Equiv.refl α)).toEmbedding)

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
@[simp]
lemma DensityHalesJewett.mem_transportWords {α ι ι' : Type*}
    {e : ι ≃ ι'} {D : Finset (ι → α)} {w : ι' → α} :
    w ∈ transportWords e D ↔ w ∘ e ∈ D := by
  rw [transportWords, mem_map_equiv]
  rfl

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
@[simp]
lemma DensityHalesJewett.dens_transportWords {α ι ι' : Type*} [Fintype (ι → α)] [Fintype (ι' → α)]
    (e : ι ≃ ι') (D : Finset (ι → α)) : (transportWords e D).dens = D.dens := by
  rw [transportWords, dens_map_equiv]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.Subspace.dens_inter_range {η α ι : Type*} [Fintype (η → α)] [Fintype (ι → α)]
    [DecidableEq (ι → α)] (W : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) :
    ((A ∩ range W).dens : ℝ) = (relativeDensity W A : ℝ) * ((range W).dens : ℝ) := by
  classical
  have hA : A ∩ range W = (univ.filter fun x ↦ W x ∈ A).image W := by
    ext w
    simp only [range, mem_inter, mem_image, mem_filter, mem_univ, true_and]
    grind
  rw [hA, relativeDensity, nnratCast_dens (range W), range,
    card_image_of_injective _ (Subspace.injective W), card_univ, ← mul_div_assoc,
    nnratCast_dens_mul_natCast_card, nnratCast_dens,
    card_image_of_injective _ (Subspace.injective W)]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.IsInsensitive.reindex {α ι ι' : Type*}
    {i j : α} {D : Finset (ι → α)} (e : ι ≃ ι') (hD : IsInsensitive i j D) :
    IsInsensitive i j (DensityHalesJewett.transportWords e D) := by
  intro x y hxy
  simp only [mem_transportWords]
  apply hD
  intro a hai haj c
  exact hxy a hai haj (e c)


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
lemma DensityHalesJewett.IsInsensitive.fiberSection {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) (v : ι → α) :
    IsInsensitive i j (DensityHalesJewett.fiber D v) := by
  intro x y hxy
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => simp only [Sum.elim_inl]
  | inr c => exact hxy a hai haj c


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
lemma DensityHalesJewett.IsInsensitive.compl {α ι : Type*} [Fintype (ι → α)] [DecidableEq (ι → α)]
    {i j : α} {D : Finset (ι → α)} (hD : IsInsensitive i j D) :
    IsInsensitive i j Dᶜ := by
  intro x y hxy
  simp only [mem_compl, hD hxy]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
noncomputable def DensityHalesJewett.IsInsensitive.uncovered {η α ι : Type*} [Fintype (η → α)]
    [DecidableEq (ι → α)] (D : Finset (ι → α))
    (𝒱 : Set (Combinatorics.Subspace η α ι)) : Finset (ι → α) := by
  classical
  exact D.filter fun w ↦ ∀ V ∈ 𝒱, w ∉ Subspace.range V

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
@[simp]
lemma DensityHalesJewett.IsInsensitive.mem_uncovered {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    {D : Finset (ι → α)} {𝒱 : Set (Combinatorics.Subspace η α ι)} {w : ι → α} :
    w ∈ uncovered D 𝒱 ↔ w ∈ D ∧ ∀ V ∈ 𝒱, w ∉ Subspace.range V := by
  simp [uncovered]

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
@[simp]
lemma DensityHalesJewett.IsInsensitive.uncovered_empty {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (D : Finset (ι → α)) :
    uncovered D (∅ : Set (Combinatorics.Subspace η α ι)) = D := by
  ext w
  simp



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
lemma DensityHalesJewett.IsInsensitive.uncovered_union {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (D : Finset (ι → α)) (𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)) :
    uncovered D (𝒱 ∪ 𝒲) = uncovered (uncovered D 𝒱) 𝒲 := by
  ext w
  simp [or_imp, forall_and, and_assoc]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
noncomputable def DensityHalesJewett.IsInsensitive.intersection {r : ℕ} {X : Type*} [Fintype X]
    (D : Fin r → Finset X) : Finset X := by
  classical
  exact univ.inf D

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
@[simp]
lemma DensityHalesJewett.IsInsensitive.mem_intersection {r : ℕ} {X : Type*} [Fintype X]
    {D : Fin r → Finset X} {x : X} :
    x ∈ intersection D ↔ ∀ i, x ∈ D i := by
  simp [intersection, ← singleton_subset_iff, Finset.le_inf_iff]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
lemma DensityHalesJewett.IsInsensitive.intersection_eq_inter_last {r : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (D : Fin (r + 1) → Finset X) :
    intersection D = intersection (fun i ↦ D i.castSucc) ∩ D (Fin.last r) := by
  ext x
  simp [Fin.forall_fin_succ']



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
structure DensityHalesJewett.IsInsensitive.IsTiling {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (𝒱 : Set (Combinatorics.Subspace η α ι)) (D : Finset (ι → α)) : Prop where
  finite : 𝒱.Finite
  isContained : ∀ V ∈ 𝒱, Subspace.IsContained V D
  pairwiseDisjoint : 𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (ι → α))



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)] {D : Finset (ι → α)} {𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)} in
lemma DensityHalesJewett.IsInsensitive.IsTiling.empty : IsTiling (∅ : Set (Combinatorics.Subspace η α ι)) D :=
  ⟨Set.finite_empty, by simp, Set.pairwiseDisjoint_empty⟩



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
open DensityHalesJewett.IsInsensitive.IsTiling in
variable {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)] {D : Finset (ι → α)} {𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)} in
lemma DensityHalesJewett.IsInsensitive.IsTiling.union (h𝒱 : IsTiling 𝒱 D) (h𝒲 : IsTiling 𝒲 (uncovered D 𝒱)) :
    IsTiling (𝒱 ∪ 𝒲) D where
  finite := h𝒱.finite.union h𝒲.finite
  isContained := by
    rintro V (hV | hV) x
    · exact h𝒱.isContained V hV x
    · exact (mem_uncovered.1 (h𝒲.isContained V hV x)).1
  pairwiseDisjoint := by
    refine h𝒱.pairwiseDisjoint.union h𝒲.pairwiseDisjoint ?_
    intro V hV W hW _
    rw [Set.disjoint_left]
    intro w hwV hwW
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hwW
    exact (mem_uncovered.1 (h𝒲.isContained W hW x)).2 V hV hwV


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
open DensityHalesJewett.IsInsensitive.IsTiling in
variable {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)] {D : Finset (ι → α)} {𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)} in
lemma DensityHalesJewett.IsInsensitive.IsTiling.sdiff_uncovered_eq_biUnion (h : IsTiling 𝒱 D) :
    D \ uncovered D 𝒱 = h.finite.toFinset.biUnion Subspace.range := by
  ext x
  simp only [Finset.mem_sdiff, mem_uncovered, mem_biUnion, Set.Finite.mem_toFinset, Subspace.mem_range,
    not_and, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨hx, hcovered⟩
    exact hcovered hx
  · rintro ⟨V, hV, y, rfl⟩
    exact ⟨h.isContained V hV y, fun _ ↦ ⟨V, hV, y, rfl⟩⟩


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
open DensityHalesJewett.IsInsensitive.IsTiling in
variable {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)] {D : Finset (ι → α)} {𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)} in
lemma DensityHalesJewett.IsInsensitive.IsTiling.sum_dens_inter_range [Fintype (ι → α)] (h : IsTiling 𝒱 D) (B : Finset (ι → α)) :
    ∑ W ∈ h.finite.toFinset, ((B ∩ Subspace.range W).dens : ℝ) =
      ((B ∩ (D \ uncovered D 𝒱)).dens : ℝ) := by
  rw [h.sdiff_uncovered_eq_biUnion, inter_biUnion, dens_biUnion, NNRat.cast_sum]
  intro V hV W hW hVW
  exact (disjoint_coe.1 (h.pairwiseDisjoint (by simpa using hV) (by simpa using hW) hVW)).mono
    inter_subset_right inter_subset_right



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
open DensityHalesJewett.IsInsensitive.IsTiling in
variable {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)] {D : Finset (ι → α)} {𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)} in
lemma DensityHalesJewett.IsInsensitive.IsTiling.exists_le_relativeDensity [Fintype (ι → α)] [Nonempty α] (h : IsTiling 𝒱 D)
    {A : Finset (ι → α)} {ε : ℝ}
    (hne : (D \ uncovered D 𝒱).Nonempty)
    (hA : ε * ((D \ uncovered D 𝒱).dens : ℝ) ≤ ((A ∩ (D \ uncovered D 𝒱)).dens : ℝ)) :
    ∃ W ∈ 𝒱, ε ≤ (Subspace.relativeDensity W A : ℝ) := by
  have hD := h.sum_dens_inter_range univ
  simp only [univ_inter] at hD
  rw [← hD, ← h.sum_dens_inter_range A, mul_sum] at hA
  obtain ⟨V, hV, -⟩ := biUnion_nonempty.1 (h.sdiff_uncovered_eq_biUnion ▸ hne)
  obtain ⟨W, hW, hle⟩ := exists_le_of_sum_le ⟨V, hV⟩ hA
  rw [Subspace.dens_inter_range] at hle
  exact ⟨W, by simpa using hW, le_of_mul_le_mul_right hle
    (mod_cast dens_pos.2 ⟨_, Subspace.mem_range.2 ⟨Classical.arbitrary _, rfl⟩⟩)⟩




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
def DensityHalesJewett.IsInsensitive.TilingSufficient (k m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ i : Fin k, ∀ D : Finset (Fin n → Fin (k + 1)), IsInsensitive i.castSucc (Fin.last k) D →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 D ∧ ((uncovered D 𝒱).dens : ℝ) < 2 * β


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
lemma DensityHalesJewett.IsInsensitive.sdiff {α ι : Type*} [DecidableEq (ι → α)]
    {i j : α} {D E : Finset (ι → α)} (hD : IsInsensitive i j D)
    (hE : IsInsensitive i j E) : IsInsensitive i j (D \ E) := by
  intro x y hxy
  simp [hD hxy, hE hxy]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
lemma DensityHalesJewett.IsInsensitive.fiber_congr {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) {v w : ι → α}
    (hvw : InsensitiveEquiv i j v w) :
    DensityHalesJewett.fiber D v = DensityHalesJewett.fiber D w := by
  ext y
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => exact hvw a hai haj c
  | inr c => simp only [Sum.elim_inr]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.regroup {ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) :
    ι ≃ (ω ⊕ ν₁) ⊕ ν₂ :=
  e.trans (((Equiv.refl ω).sumCongr s).trans (Equiv.sumAssoc ω ν₁ ν₂).symm)

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.concat_comp_regroup {α ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂)
    (u : ω → α) (r : ν₁ → α) (x : ν₂ → α) :
    Sum.elim (Sum.elim u r) x ∘ regroup e s = Sum.elim u (Sum.elim r x ∘ s) ∘ e := by
  funext c
  simp only [regroup, Function.comp_apply, Equiv.trans_apply]
  cases e c with
  | inl a => simp [Equiv.sumAssoc]
  | inr n => cases hn : s n <;> simp [Equiv.sumAssoc, hn]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.fiber_transportWords_regroup {α ι ω ν ν₁ ν₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype ω]
    [Fintype ν] [DecidableEq ν] [Fintype ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) (U : Finset (ι → α)) (u : ω → α) (r : ν₁ → α) :
    DensityHalesJewett.fiber (transportWords (regroup e s) U) (Sum.elim u r) =
      DensityHalesJewett.fiber
        (transportWords s (DensityHalesJewett.fiber (transportWords e U) u)) r := by
  ext x
  simp only [mem_fiber, mem_transportWords, concat_comp_regroup]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.mem_fiber_regroup_sumComm {α ι ω ν ν₁ ν₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype ω] [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂]
    [DecidableEq ν₂]
    (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) (X : Finset (ι → α)) (u : ω → α) (y : ν₁ → α)
    (x : ν₂ → α) :
    y ∈ DensityHalesJewett.fiber
        (transportWords (regroup e (s.trans (Equiv.sumComm ν₁ ν₂))) X) (Sum.elim u x) ↔
      x ∈ DensityHalesJewett.fiber (transportWords (regroup e s) X) (Sum.elim u y) := by
  have hswap : Sum.elim x y ∘ s.trans (Equiv.sumComm ν₁ ν₂) = Sum.elim y x ∘ s := by
    funext c
    simp only [Function.comp_apply, Equiv.trans_apply]
    cases s c <;> rfl
  simp only [mem_fiber, mem_transportWords, concat_comp_regroup, hswap]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.fiber_transportWords_sdiff {α ι ω ν : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [Fintype ω]
    [Fintype ν] [DecidableEq ν]
    (e : ι ≃ ω ⊕ ν) (A B : Finset (ι → α)) (v : ω → α) :
    DensityHalesJewett.fiber (transportWords e (A \ B)) v =
      DensityHalesJewett.fiber (transportWords e A) v \
        DensityHalesJewett.fiber (transportWords e B) v := by
  ext y
  simp only [Finset.mem_sdiff, mem_fiber, mem_transportWords]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.dens_sdiff_of_subset {X : Type*} [Fintype X] [DecidableEq X] {A B : Finset X}
    (h : B ⊆ A) : (((A \ B).dens : ℝ)) = (A.dens : ℝ) - (B.dens : ℝ) := by
  push_cast [← dens_sdiff_add_dens_eq_dens h]
  ring


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.one_div_card_le_dens {X : Type*} [Fintype X] {A : Finset X} (h : A.Nonempty) :
    1 / (Fintype.card X : ℝ) ≤ (A.dens : ℝ) := by
  rw [nnratCast_dens]
  gcongr
  exact_mod_cast h.card_pos




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.exists_isContained_of_insensitive {k m b : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hm : 1 ≤ m) {i : Fin k} {β : ℝ} (hβ : 0 < β)
    (hb : Subspace.restrictAlphabetBound k F m β ≤ b)
    {E : Finset (Fin b → Fin (k + 1))}
    (hE : IsInsensitive i.castSucc (Fin.last k) E) (hdens : β ≤ (E.dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b), Subspace.IsContained V E := by
  obtain ⟨V, hV⟩ :=
    Subspace.exists_restrictAlphabet_subset i.pos hF hm hβ hb
      (by exact_mod_cast Subspace.card_le_of_density_le (Nat.succ_pos k) hdens)
  use V
  intro x
  refine (hE ?_).mpr
    (hV (mem_image.mpr ⟨fun e ↦ if h : x e = Fin.last k then i else (x e).castPred h,
      mem_univ _, rfl⟩))
  intro a hai hal c
  cases hc : V.idxFun c with
  | inl t => simp only [V.apply_inl hc]
  | inr e =>
      simp only [V.apply_inr hc, Function.comp_apply]
      by_cases hx : x e = Fin.last k
      · rw [dite_eq_left hx, hx, Fin.castSuccEmb_apply]
        apply iff_of_false
        · intro h
          exact hal h.symm
        · intro h
          exact hai h.symm
      · rw [dite_eq_right hx, Fin.castSuccEmb_apply, Fin.castSucc_castPred]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
noncomputable def DensityHalesJewett.pickSubspace {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    (E : Finset (Fin b → Fin (k + 1))) :
    Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b) := by
  classical
  exact if h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E then Classical.choose h
    else Subspace.repeatInitial (Fin (k + 1)) hm hmb

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
lemma DensityHalesJewett.pickSubspace_isContained {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {E : Finset (Fin b → Fin (k + 1))}
    (h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E) :
    Subspace.IsContained (pickSubspace hm hmb E) E := by
  classical
  rw [pickSubspace, dite_eq_left h]
  exact Classical.choose_spec h




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
def DensityHalesJewett.IsInsensitive.placeTiles {α η ι ζ ν : Type*} (e : ι ≃ ζ ⊕ ν)
    (tiles : (ζ → α) → Set (Combinatorics.Subspace η α ν)) :
    Set (Combinatorics.Subspace η α ι) :=
  ⋃ z, transportSubspace e z '' tiles z

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
lemma DensityHalesJewett.IsInsensitive.elim_comp_eq_elim_comp_iff {α ι ζ ν : Type*} {e : ι ≃ ζ ⊕ ν} {a a' : ζ → α}
    {b b' : ν → α} : Sum.elim a b ∘ e = Sum.elim a' b' ∘ e ↔ a = a' ∧ b = b' := by
  rw [e.surjective.injective_comp_right.eq_iff]
  constructor
  · intro h
    exact ⟨funext fun c ↦ congrFun h (.inl c), funext fun c ↦ congrFun h (.inr c)⟩
  · rintro ⟨rfl, rfl⟩
    rfl




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.IsTiling.placeTiles {ι ζ ν : Type*} [Fintype ι] [Fintype ζ] [Fintype ν] [DecidableEq ν]
    {e : ι ≃ ζ ⊕ ν} {D : Finset (ι → Fin (k + 1))}
    {tiles : (ζ → Fin (k + 1)) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν)}
    (h : ∀ z, IsTiling (tiles z) (fiber (transportWords e D) z)) :
    IsTiling (placeTiles e tiles) D where
  finite := Set.finite_iUnion fun z ↦ (h z).finite.image _
  isContained := by
    simp only [IsInsensitive.placeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨z, W, hW, rfl⟩ x
    simpa using (h z).isContained W hW x
  pairwiseDisjoint := by
    rw [Set.pairwiseDisjoint_iff]
    simp only [IsInsensitive.placeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨z, W, hW, rfl⟩ _ ⟨z', W', hW', rfl⟩ ⟨w, hw, hw'⟩
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.1 hw'
    rw [transportSubspace_apply, transportSubspace_apply, elim_comp_eq_elim_comp_iff] at hx'
    obtain ⟨rfl, hx'⟩ := hx'
    rw [Set.pairwiseDisjoint_iff.1 (h z').pairwiseDisjoint hW hW'
      ⟨W x, Subspace.mem_range.2 ⟨x, rfl⟩, Subspace.mem_range.2 ⟨x', hx'⟩⟩]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.fiber_uncovered_placeTiles {ι ζ ν : Type*} [Fintype ι] [Fintype ζ] [Fintype ν]
    [DecidableEq ν] (e : ι ≃ ζ ⊕ ν) (D : Finset (ι → Fin (k + 1)))
    (tiles : (ζ → Fin (k + 1)) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν))
    (z : ζ → Fin (k + 1)) :
    fiber (transportWords e (uncovered D (placeTiles e tiles))) z =
      uncovered (fiber (transportWords e D) z) (tiles z) := by
  ext y
  simp only [mem_fiber, mem_transportWords, mem_uncovered, IsInsensitive.placeTiles,
    Set.mem_iUnion, Set.mem_image, forall_exists_index, and_imp]
  rw [and_congr_right_iff]
  intro _
  constructor
  · intro h W hW hyW
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hyW
    exact h _ z W hW rfl (Subspace.mem_range.2 ⟨x, by simp⟩)
  · rintro h _ z' W hW rfl hyW
    obtain ⟨x, hx⟩ := Subspace.mem_range.1 hyW
    rw [transportSubspace_apply, elim_comp_eq_elim_comp_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact h W hW (Subspace.mem_range.2 ⟨x, rfl⟩)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.exists_tiling_of_sections {ι ζ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ζ]
    [Fintype ν] [DecidableEq ν] {e : ι ≃ ζ ⊕ ν} {D : Finset (ι → Fin (k + 1))} {c : ℝ}
    (h : ∀ z, ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν),
      IsTiling 𝒱 (fiber (transportWords e D) z) ∧
        ((uncovered (fiber (transportWords e D) z) 𝒱).dens : ℝ) < c) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι),
      IsTiling 𝒱 D ∧ ((uncovered D 𝒱).dens : ℝ) < c := by
  classical
  choose tiles htiles hc using h
  refine ⟨placeTiles e tiles, .placeTiles htiles, ?_⟩
  rw [← dens_transportWords e, ← average_density_fiber]
  simp_rw [fiber_uncovered_placeTiles]
  exact expect_lt (fun z _ ↦ (hc z).le) ⟨fun _ ↦ 0, mem_univ _, hc _⟩


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.density_of_nonempty_fibers {k b : ℕ} {ι ζ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ζ]
    [Fintype (ζ → Fin (k + 1))]
    {e : ι ≃ ζ ⊕ Fin b} {R : Finset (ι → Fin (k + 1))}
    {good : Finset (ζ → Fin (k + 1))} {β : ℝ}
    (hgood : β ≤ (good.dens : ℝ))
    (hnonempty : ∀ z ∈ good, (fiber (transportWords e R) z).Nonempty) :
    β / ((k : ℝ) + 1) ^ b ≤ (R.dens : ℝ) := by
  classical
  have hcard : (Fintype.card (Fin b → Fin (k + 1)) : ℝ) = ((k : ℝ) + 1) ^ b := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
  have hfiber (z : ζ → Fin (k + 1)) (hz : z ∈ good) :
      1 / ((k : ℝ) + 1) ^ b ≤ ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [← hcard]
    exact one_div_card_le_dens (hnonempty z hz)
  have haverage : (R.dens : ℝ) =
      𝔼 z : (ζ → Fin (k + 1)), ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [average_density_fiber, dens_transportWords]
  rw [haverage, div_eq_mul_inv, mul_comm β (((k : ℝ) + 1) ^ b)⁻¹, ← one_div]
  apply le_trans (mul_le_mul_of_nonneg_left hgood (by positivity))
  rw [← expect_indicator_one (s := good), mul_expect]
  apply expect_le_expect
  intro z _
  by_cases hz : z ∈ good
  · rw [Set.indicator_of_mem (by simpa using hz)]
    simpa [Pi.one_apply, mul_one] using hfiber z hz
  · rw [Set.indicator_of_notMem (by simpa using hz), mul_zero]
    positivity



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
noncomputable def DensityHalesJewett.IsInsensitive.pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) (β : ℝ)
    (E : Finset (Fin b → Fin (k + 1))) :
    Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b)) :=
  {V | β ≤ (E.dens : ℝ) ∧ V = pickSubspace hm hmb E}

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.isTiling_pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ}
    {E : Finset (Fin b → Fin (k + 1))}
    (hE : β ≤ (E.dens : ℝ) →
      ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b), Subspace.IsContained V E) :
    IsTiling (pickTiles hm hmb β E) E where
  finite := (Set.finite_singleton (pickSubspace hm hmb E)).subset fun _ hV ↦ hV.2
  isContained := by
    rintro _ ⟨hβ, rfl⟩
    exact pickSubspace_isContained hm hmb (hE hβ)
  pairwiseDisjoint :=
    (Set.subsingleton_singleton.anti fun _ hV ↦ hV.2 :
      (pickTiles hm hmb β E).Subsingleton).pairwise _




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.dens_uncovered_pickTiles_add_le {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {ι ζ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ζ]
    {e : ι ≃ ζ ⊕ Fin b} {U : Finset (ι → Fin (k + 1))}
    (hU : 2 * β ≤ (U.dens : ℝ))
    (htiles : ∀ z, IsTiling (pickTiles hm hmb β (fiber (transportWords e U) z))
      (fiber (transportWords e U) z)) :
    ((uncovered U (placeTiles e fun z ↦ pickTiles hm hmb β (fiber (transportWords e U) z))).dens
        : ℝ) + β / ((k : ℝ) + 1) ^ b ≤ (U.dens : ℝ) := by
  classical
  set 𝒱 := placeTiles e fun z ↦ pickTiles hm hmb β (fiber (transportWords e U) z)
  have hgood : β ≤ ((univ.filter fun z ↦
      β ≤ ((fiber (transportWords e U) z).dens : ℝ)).dens : ℝ) := by
    refine le_trans ?_ (density_ge_threshold (fun z ↦ by exact_mod_cast dens_le_one)
      (by linarith : β < 2 * β) (by rwa [average_density_fiber, dens_transportWords]))
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hcovered := density_of_nonempty_fibers (e := e) (R := U \ uncovered U 𝒱) hgood
    fun z hz ↦ by
      rw [fiber_transportWords_sdiff, fiber_uncovered_placeTiles]
      have hpick : pickSubspace hm hmb (fiber (transportWords e U) z) ∈
          pickTiles hm hmb β (fiber (transportWords e U) z) := ⟨(mem_filter.1 hz).2, rfl⟩
      exact ⟨_, Finset.mem_sdiff.2 ⟨(htiles z).isContained _ hpick (fun _ ↦ 0),
        fun h ↦ (mem_uncovered.1 h).2 _ hpick (Subspace.mem_range.2 ⟨_, rfl⟩)⟩⟩
  rw [dens_sdiff_of_subset fun _ hw ↦ (mem_uncovered.1 hw).1] at hcovered
  linarith




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.isInsensitive_fiber_uncovered_pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {β : ℝ} {i j : Fin (k + 1)} {ι ω ν ν₁ : Type*} [Fintype ι] [Fintype ω] [Fintype ν]
    [DecidableEq ν] [Fintype ν₁] [DecidableEq ν₁] {e : ι ≃ ω ⊕ ν} (s : ν ≃ ν₁ ⊕ Fin b)
    {U : Finset (ι → Fin (k + 1))}
    (hU : ∀ u, IsInsensitive i j (fiber (transportWords e U) u)) (v : ω ⊕ Fin b → Fin (k + 1)) :
    IsInsensitive i j (fiber (transportWords (regroup e (s.trans (Equiv.sumComm ν₁ (Fin b))))
      (uncovered U (placeTiles (regroup e s)
        fun z ↦ pickTiles hm hmb β (fiber (transportWords (regroup e s) U) z)))) v) := by
  rw [← Sum.elim_comp_inl_inr v]
  intro y y' hyy'
  rw [mem_fiber_regroup_sumComm, mem_fiber_regroup_sumComm, fiber_uncovered_placeTiles,
    fiber_uncovered_placeTiles, fiber_transportWords_regroup, fiber_transportWords_regroup,
    fiber_congr ((hU _).reindex s) hyy']



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.isInsensitive_fiber_regroup {i j : Fin (k + 1)} {ι ω ν ν₁ ν₂ : Type*} [Fintype ω]
    [Fintype ν] [DecidableEq ν] [Fintype ν₁] [Fintype ν₂] [DecidableEq ν₂] {e : ι ≃ ω ⊕ ν}
    (s : ν ≃ ν₁ ⊕ ν₂)
    {U : Finset (ι → Fin (k + 1))} (hU : ∀ u, IsInsensitive i j (fiber (transportWords e U) u))
    (z : ω ⊕ ν₁ → Fin (k + 1)) :
    IsInsensitive i j (fiber (transportWords (regroup e s) U) z) := by
  rw [← Sum.elim_comp_inl_inr z, fiber_transportWords_regroup]
  exact ((hU _).reindex s).fiberSection _









open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.exists_tiling_of_insensitive_sections {k : ℕ} (i : Fin k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hb : Subspace.restrictAlphabetBound k F m β ≤ b) (T : ℕ) {ι ω : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ω] (e : ι ≃ ω ⊕ Fin (T * b))
    (U : Finset (ι → Fin (k + 1)))
    (hU : ∀ v, IsInsensitive i.castSucc (Fin.last k) (fiber (transportWords e U) v)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι), IsTiling 𝒱 U ∧
      (((uncovered U 𝒱).dens : ℝ) < 2 * β ∨
        ((uncovered U 𝒱).dens : ℝ) + T * (β / ((k : ℝ) + 1) ^ b) ≤ (U.dens : ℝ)) := by
  induction T generalizing ω U with
  | zero => exact ⟨∅, .empty, .inr (by simp)⟩
  | succ S ih =>
    obtain hlt | hle := lt_or_ge (U.dens : ℝ) (2 * β)
    · exact ⟨∅, .empty, .inl (by simpa using hlt)⟩
    let s : Fin ((S + 1) * b) ≃ Fin (S * b) ⊕ Fin b :=
      (finSumFinEquiv.trans (finCongr (by ring))).symm
    have htiles (z : ω ⊕ Fin (S * b) → Fin (k + 1)) :=
      isTiling_pickTiles hm hmb (β := β) fun hz ↦
        exists_isContained_of_insensitive hF hm hβ₀ hb (isInsensitive_fiber_regroup s hU z) hz
    obtain ⟨𝒲, h𝒲, hsmall⟩ := ih _ _ (isInsensitive_fiber_uncovered_pickTiles hm hmb s hU)
    refine ⟨_ ∪ 𝒲, (IsTiling.placeTiles htiles).union h𝒲, ?_⟩
    have hstage := dens_uncovered_pickTiles_add_le hm hmb hβ₀ hβ₁ hle htiles
    rw [uncovered_union, Nat.cast_add_one]
    refine hsmall.imp_right ?_
    intro h
    linarith




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.tilingSufficient_mul {k m : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) {b : ℕ} (hmb : m ≤ b)
    (hb : Subspace.restrictAlphabetBound k F m β ≤ b) {T : ℕ}
    (hT : 1 / (β / ((k : ℝ) + 1) ^ b) < T) :
    TilingSufficient k m β (T * b) := by
  intro i D hD
  have hD₁ : (D.dens : ℝ) ≤ 1 := by exact_mod_cast dens_le_one
  obtain hβ | hβ := lt_or_ge β 1
  · obtain ⟨𝒱, h𝒱, hsmall⟩ := exists_tiling_of_insensitive_sections i hF hm hmb hβ₀ hβ hb T
      (Equiv.emptySum (Fin 0) (Fin (T * b))).symm D fun v ↦ (hD.reindex _).fiberSection v
    refine ⟨𝒱, h𝒱, hsmall.resolve_right ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hT
    intro h
    linarith [(by positivity : (0 : ℝ) ≤ (uncovered D 𝒱).dens)]
  · exact ⟨∅, .empty, by simp; linarith⟩


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.tilingSufficient_mono {k m N n : ℕ} {β : ℝ}
    (hN : TilingSufficient k m β N) (hNn : N ≤ n) :
    TilingSufficient k m β n := by
  intro i D hD
  exact exists_tiling_of_sections (e := (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm)
    fun z ↦ hN i _ ((hD.reindex _).fiberSection z)




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
noncomputable def DensityHalesJewett.IsInsensitive.tilingBound (k : ℕ) (F : ℝ → ℕ) (m : ℕ) (β : ℝ) : ℕ :=
  (⌊((k : ℝ) + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) / β⌋₊ + 1) *
    max m (Subspace.restrictAlphabetBound k F m β)


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.tilingSufficient_of_le {k m n : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) (hn : tilingBound k F m β ≤ n) : TilingSufficient k m β n := by
  refine tilingSufficient_mono
    (tilingSufficient_mul hF hm hβ₀ (le_max_left _ _) (le_max_right _ _) ?_) hn
  rw [one_div_div, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
lemma DensityHalesJewett.IsInsensitive.parameterPreimage_isInsensitive {α η ι : Type*}
    [Fintype (η → α)] {a b : α} (V : Combinatorics.Subspace η α ι) {D : Finset (ι → α)}
    (hD : IsInsensitive a b D) : IsInsensitive a b (parameterPreimage V D) := by
  classical
  intro x y hxy
  simp only [parameterPreimage, mem_filter, mem_univ, true_and]
  apply hD
  intro c hca hcb i
  cases hi : V.idxFun i with
  | inl d => rw [V.apply_inl hi, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi, V.apply_inr hi]
    exact hxy c hca hcb e



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
def DensityHalesJewett.IsInsensitive.composeTiles {α η θ ι : Type*} (𝒱 : Set (Combinatorics.Subspace θ α ι))
    (tiles : Combinatorics.Subspace θ α ι → Set (Combinatorics.Subspace η α θ)) :
    Set (Combinatorics.Subspace η α ι) :=
  ⋃ V ∈ 𝒱, Subspace.compose V '' tiles V




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.IsTiling.composeTiles (h𝒱 : IsTiling 𝒱 A)
    (htiles : ∀ V ∈ 𝒱, IsTiling (tiles V) (parameterPreimage V E)) :
    IsTiling (composeTiles 𝒱 tiles) (A ∩ E) where
  finite := h𝒱.finite.biUnion fun V hV ↦ (htiles V hV).finite.image _
  isContained := by
    simp only [IsInsensitive.composeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨V, hV, W, hW, rfl⟩ x
    have hx := (htiles V hV).isContained W hW x
    simp only [parameterPreimage, mem_filter, mem_univ, true_and] at hx
    simpa using ⟨h𝒱.isContained V hV (W x), hx⟩
  pairwiseDisjoint := by
    rw [Set.pairwiseDisjoint_iff]
    simp only [IsInsensitive.composeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨V, hV, W, hW, rfl⟩ _ ⟨V', hV', W', hW', rfl⟩ ⟨w, hw, hw'⟩
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.1 hw'
    simp only [Subspace.compose_apply] at hx'
    obtain rfl := Set.pairwiseDisjoint_iff.1 h𝒱.pairwiseDisjoint hV hV'
      ⟨V (W x), Subspace.mem_range.2 ⟨W x, rfl⟩, Subspace.mem_range.2 ⟨W' x', hx'⟩⟩
    rw [Set.pairwiseDisjoint_iff.1 (htiles V hV).pairwiseDisjoint hW hW'
      ⟨W x, Subspace.mem_range.2 ⟨x, rfl⟩, Subspace.mem_range.2 ⟨x', Subspace.injective V hx'⟩⟩]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.dens_map_subspace_eq_mul_range {α η ι : Type*}
    [Fintype (η → α)] [Fintype (ι → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (η → α)) :
    ((A.map ⟨V, Subspace.injective V⟩).dens : ℝ) =
      (A.dens : ℝ) * ((Subspace.range V).dens : ℝ) := by
  simp only [nnratCast_dens, Subspace.range, card_map]
  rw [card_image_iff.mpr (Subspace.injective V).injOn]
  by_cases h : Fintype.card (η → α) = 0
  · let : IsEmpty (η → α) := Fintype.card_eq_zero_iff.mp h
    have hA : A = ∅ := Subsingleton.elim _ _
    rw [hA]
    simp
  · field_simp
    simp only [card_univ]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.dens_biUnion_map_le (h𝒱 : IsTiling 𝒱 A)
    {L : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Finset (Fin M → Fin (k + 1))}
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hL : ∀ V ∈ 𝒱, ((L V).dens : ℝ) ≤ ε) :
    ((h𝒱.finite.toFinset.biUnion fun V ↦ (L V).map ⟨V, Subspace.injective V⟩).dens : ℝ) ≤ ε := by
  have hdisjoint : (h𝒱.finite.toFinset : Set _).PairwiseDisjoint
      fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦ Subspace.range V := by
    simpa [← pairwiseDisjoint_coe] using h𝒱.pairwiseDisjoint
  calc ((h𝒱.finite.toFinset.biUnion fun V ↦ (L V).map ⟨V, Subspace.injective V⟩).dens : ℝ)
      ≤ ∑ V ∈ h𝒱.finite.toFinset, ((L V).dens : ℝ) * ((Subspace.range V).dens : ℝ) := by
        simp_rw [← dens_map_subspace_eq_mul_range, ← NNRat.cast_sum]
        exact_mod_cast dens_biUnion_le
    _ ≤ ∑ V ∈ h𝒱.finite.toFinset, ε * ((Subspace.range V).dens : ℝ) := by
        gcongr with V hV
        exact hL V (by simpa using hV)
    _ = ε * ((h𝒱.finite.toFinset.biUnion Subspace.range).dens : ℝ) := by
        rw [dens_biUnion hdisjoint, NNRat.cast_sum, mul_sum]
    _ ≤ ε := mul_le_of_le_one_right hε₀ (by exact_mod_cast dens_le_one)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.uncovered_composeTiles_subset (h𝒱 : 𝒱.Finite) :
    uncovered (A ∩ E) (composeTiles 𝒱 tiles) ⊆ uncovered A 𝒱 ∪
      h𝒱.toFinset.biUnion fun V ↦
        (uncovered (parameterPreimage V E) (tiles V)).map ⟨V, Subspace.injective V⟩ := by
  intro w hw
  rw [mem_uncovered, mem_inter] at hw
  rw [mem_union, mem_uncovered]
  by_cases h : ∃ V ∈ 𝒱, w ∈ Subspace.range V
  · right
    obtain ⟨V, hV, hwV⟩ := h
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hwV
    refine mem_biUnion.2 ⟨V, by simpa using hV, mem_map.2 ⟨x, ?_, rfl⟩⟩
    rw [mem_uncovered]
    refine ⟨by simpa [parameterPreimage] using hw.1.2, ?_⟩
    intro W hW hxW
    obtain ⟨y, rfl⟩ := Subspace.mem_range.1 hxW
    exact hw.2 _ (Set.mem_biUnion hV (Set.mem_image_of_mem _ hW))
      (Subspace.mem_range.2 ⟨y, by simp⟩)
  · exact .inl ⟨hw.1.1, fun V hV hwV ↦ h ⟨V, hV, hwV⟩⟩



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.dens_uncovered_composeTiles_le (h𝒱 : IsTiling 𝒱 A) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ V ∈ 𝒱, ((uncovered (parameterPreimage V E) (tiles V)).dens : ℝ) ≤ ε) :
    ((uncovered (A ∩ E) (composeTiles 𝒱 tiles)).dens : ℝ) ≤ (uncovered A 𝒱).dens + ε := by
  have h := (NNRat.cast_le (K := ℝ)).2 ((dens_mono (uncovered_composeTiles_subset
    (A := A) (E := E) (tiles := tiles) h𝒱.finite)).trans (dens_union_le _ _))
  rw [NNRat.cast_add] at h
  linarith [dens_biUnion_map_le h𝒱 hε₀ hε]




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
def DensityHalesJewett.IsInsensitive.IntersectionTilingSufficient (k r m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ hrk : r ≤ k, ∀ D : Fin r → Finset (Fin n → Fin (k + 1)),
    (∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i)) →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 (intersection D) ∧ ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.intersectionTilingSufficient_one {β : ℝ} (h : TilingSufficient k m β n) :
    IntersectionTilingSufficient k 1 m β n := by
  intro hrk D hD
  have hD₀ : intersection D = D 0 := by
    ext x
    simp [Fin.forall_fin_one]
  simpa [hD₀] using h _ (D 0) (hD 0)




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.extend_intersection_tiling {r : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (houter : IntersectionTilingSufficient k r M β n) (hinner : TilingSufficient k m β M) :
    IntersectionTilingSufficient k (r + 1) m β n := by
  intro hrk D hD
  obtain ⟨𝒱, h𝒱, houter⟩ := houter (by omega) _ fun i ↦ hD i.castSucc
  choose tiles htiles hinner using fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
    hinner _ _ (parameterPreimage_isInsensitive V (hD (Fin.last r)))
  refine ⟨composeTiles 𝒱 tiles, ?_, ?_⟩
  · rw [intersection_eq_inter_last]
    exact h𝒱.composeTiles fun V _ ↦ htiles V
  · rw [intersection_eq_inter_last]
    have h := dens_uncovered_composeTiles_le h𝒱 (by positivity) fun V _ ↦ (hinner V).le
    rw [Nat.cast_add_one]
    linarith


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.intersectionTilingSufficient_mono {r N : ℕ} {β : ℝ}
    (hN : IntersectionTilingSufficient k r m β N) (hNn : N ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  intro hrk D hD
  refine exists_tiling_of_sections (e := (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm) ?_
  intro z
  have hz : fiber (transportWords (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm
      (intersection D)) z = intersection fun i ↦
        fiber (transportWords (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm (D i)) z := by
    ext y
    simp
  rw [hz]
  exact hN hrk _ fun i ↦ ((hD i).reindex _).fiberSection z




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
noncomputable def DensityHalesJewett.IsInsensitive.intersectionTilingBound (k : ℕ) (F : ℝ → ℕ) : ℕ → ℕ → ℝ → ℕ
  | 0, _, _ => 0
  | 1, m, β => tilingBound k F m β
  | r + 2, m, β => intersectionTilingBound k F (r + 1) (max 1 (tilingBound k F m β)) β



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.intersectionTilingSufficient_of_le {r : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hr₀ : 1 ≤ r) (hm : 1 ≤ m) {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k F r m β ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  refine intersectionTilingSufficient_mono ?_ hn
  clear hn
  induction r using Nat.strong_induction_on generalizing m with
  | ind r ih =>
    obtain _ | _ | r := r
    · omega
    · exact intersectionTilingSufficient_one (tilingSufficient_of_le hF hm hβ₀ le_rfl)
    · exact extend_intersection_tiling hβ₀ (ih (r + 1) (by omega) (by omega) (le_max_left _ _))
        (tilingSufficient_of_le hF hm hβ₀ (le_max_right _ _))


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
open DensityHalesJewett.IsInsensitive in
variable {k m : ℕ} in
variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))} {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))} {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))} in
lemma DensityHalesJewett.IsInsensitive.exists_disjoint_subspaces_iInter {r : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m) {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k F r m β ≤ n) {D : Fin r → Finset (Fin n → Fin (k + 1))}
    (hD : ∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 (intersection D) ∧ ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β :=
  intersectionTilingSufficient_of_le hF hr₀ hm hβ₀ hn hrk D hD































open DensityHalesJewett in
lemma DensityHalesJewett.Parameters.θ_denominator_pos (k N : ℕ) : 0 < (k + 1) ^ (N + 1) - k ^ (N + 1) :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (lt_add_one k) N.succ_ne_zero)


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
noncomputable def DensityHalesJewett.Parameters.θ (k N : ℕ) (δ : ℝ) : ℝ :=
  δ / 4 / ((k + 1) ^ (N + 1) - k ^ (N + 1) : ℕ)


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.θ_mono (k N : ℕ) {δ ρ : ℝ} (hδρ : δ ≤ ρ) : θ k N δ ≤ θ k N ρ := by
  unfold θ
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.θ_pos (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < θ k N δ := by
  unfold θ
  exact div_pos (by positivity) (Nat.cast_pos.2 (θ_denominator_pos k N))


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
noncomputable def DensityHalesJewett.Parameters.η (k N : ℕ) (δ : ℝ) : ℝ :=
  min (δ * θ k N δ / 48) (min (θ k N δ / 4) (δ / 6))


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.η_mono (k N : ℕ) {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : η k N δ ≤ η k N ρ := by
  unfold η
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ (θ_mono k N hδρ) (θ_pos k N hδ).le (hδ.trans_le hδρ).le
    · norm_num
  · exact div_le_div_of_nonneg_right (θ_mono k N hδρ) (by norm_num)
  · exact div_le_div_of_nonneg_right hδρ (by norm_num)

open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.η_pos (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < η k N δ := by
  unfold η
  apply lt_min
  · positivity [θ_pos k N hδ]
  · apply lt_min
    · positivity [θ_pos k N hδ]
    · positivity


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
noncomputable def DensityHalesJewett.Parameters.γ (k N : ℕ) (δ : ℝ) : ℝ :=
  min (δ * η k N δ ^ 2 / k) (min (η k N δ ^ 2 / 2) (3 * η k N δ))


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.γ_mono (k N : ℕ) {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : γ k N δ ≤ γ k N ρ := by
  have hη := η_mono k N hδ hδρ
  have hηsq : η k N δ ^ 2 ≤ η k N ρ ^ 2 := pow_le_pow_left₀ (η_pos k N hδ).le hη 2
  unfold γ
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ hηsq (by positivity) (hδ.trans_le hδρ).le
    · positivity
  · exact div_le_div_of_nonneg_right hηsq (by norm_num)
  · exact mul_le_mul_of_nonneg_left hη (by norm_num)

open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.γ_pos {k : ℕ} (hk : 2 ≤ k) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < γ k N δ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold γ
  positivity [η_pos k N hδ]

open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.η_lt_θ_div_two (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : η k N δ < θ k N δ / 2 := by
  unfold η
  apply lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
  linarith [θ_pos k N hδ]

open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.η_le_δ_div_six (k N : ℕ) (δ : ℝ) : η k N δ ≤ δ / 6 := by
  unfold η
  exact (min_le_right _ _).trans (min_le_right _ _)

open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.γ_le_η_sq_div_two (k N : ℕ) (δ : ℝ) : γ k N δ ≤ η k N δ ^ 2 / 2 := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_left _ _)

open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.γ_le_three_mul_η (k N : ℕ) (δ : ℝ) : γ k N δ ≤ 3 * η k N δ := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_right _ _)


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.θ_le_one (k N : ℕ) {δ : ℝ} (hδ₁ : δ ≤ 1) : θ k N δ ≤ 1 := by
  unfold θ
  rw [div_le_one (Nat.cast_pos.2 (θ_denominator_pos k N))]
  exact (by linarith : δ / 4 ≤ 1).trans (Nat.one_le_cast.2 (θ_denominator_pos k N))



open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.mul_one_sub_θ_div_four_le (k N : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) :
    (δ + 6 * η k N δ) * (1 - θ k N δ / 4) ≤ δ - 3 * η k N δ := by
  have hη : η k N δ ≤ δ * θ k N δ / 48 :=
    min_le_left (δ * θ k N δ / 48) (min (θ k N δ / 4) (δ / 6))
  nlinarith [hη, θ_pos k N hδ₀, η_pos k N hδ₀,
    mul_nonneg hδ₀.le (θ_pos k N hδ₀).le,
    mul_nonneg (η_pos k N hδ₀).le (θ_pos k N hδ₀).le]


open DensityHalesJewett in
open DensityHalesJewett.Parameters in
lemma DensityHalesJewett.Parameters.add_γ_mul_add_mul_γ_le {k : ℕ} (hk : 0 < k) (N : ℕ) {δ c : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hc : δ / 2 ≤ c) :
    (δ + γ k N δ) * c + k * γ k N δ ≤ (δ + 6 * η k N δ) * c := by
  have hγ : k * γ k N δ ≤ δ * η k N δ ^ 2 :=
    (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  have hη := η_le_δ_div_six k N δ
  nlinarith [mul_nonneg (sub_nonneg.2 (γ_le_three_mul_η k N δ)) (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_left hc (η_pos k N hδ₀).le,
    mul_le_mul_of_nonneg_left (hη.trans (by linarith) : η k N δ ≤ 1 / 6)
      (mul_pos hδ₀ (η_pos k N hδ₀)).le]








































open Combinatorics in
variable {η α ι ι' κ : Type*} in
open Combinatorics.Line in
def Combinatorics.Line.reindex (l : Line α ι) (e : ι ≃ ι') : Line α ι' where
  idxFun := l.idxFun ∘ e.symm
  proper := let ⟨i, hi⟩ := l.proper; ⟨e i, by simp [hi]⟩

open Combinatorics in
variable {η α ι ι' κ : Type*} in
open Combinatorics.Line in
@[simp]
lemma Combinatorics.Line.reindex_apply (l : Line α ι) (e : ι ≃ ι') (x : α) : Combinatorics.Line.reindex l e x = l x ∘ e.symm := rfl







open Combinatorics in
variable {η α ι ι' κ : Type*} in
open Combinatorics.Line in
theorem Combinatorics.Line.exists_map_eq_of_card_le [Finite κ] {N : ℕ} (hN : Nat.card κ ≤ N) (a b : α)
    (C : (Fin N → α) → κ) : ∃ l : Line α (Fin N), C (l a) = C (l b) := by
  cases nonempty_fintype κ
  let u (j : Fin (N + 1)) (p : Fin N) : α := if (p : ℕ) < j then a else b
  obtain ⟨j, j', hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ C (u j))
    (by simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le hN)
  wlog hlt : (j : ℕ) < j' generalizing j j'
  · exact this j' j hne.symm h.symm (by grind)
  let l : Line α (Fin N) :=
    ⟨fun p ↦ if (p : ℕ) < j then some a else if (p : ℕ) < j' then none else some b,
      ⟨⟨j, by grind⟩, by simp [hlt]⟩⟩
  refine ⟨l, ?_⟩
  convert h.symm using 2 <;> ext p <;> grind [Combinatorics.Line.coe_apply]





open Combinatorics in
variable {η α ι ι' κ : Type*} in
open Combinatorics.Subspace in
def Combinatorics.Subspace.prodLine (V : Subspace η α ι) (l : Line α ι') : Subspace (Option η) α (ι ⊕ ι') where
  idxFun := Sum.elim (fun i ↦ (V.idxFun i).map id some) fun i ↦ (l.idxFun i).elim (.inr none) .inl
  proper
    | none => let ⟨i, hi⟩ := l.proper; ⟨.inr i, by simp [hi]⟩
    | some e => let ⟨i, hi⟩ := V.proper e; ⟨.inl i, by simp [hi]⟩

open Combinatorics in
variable {η α ι ι' κ : Type*} in
open Combinatorics.Subspace in
@[simp]
lemma Combinatorics.Subspace.prodLine_apply (V : Subspace η α ι) (l : Line α ι') (x : Option η → α) :
    Combinatorics.Subspace.prodLine V l x = Sum.elim (V (x ∘ some)) (l (x none)) := by
  funext i
  cases i with
  | inl i => cases h : V.idxFun i <;> simp [prodLine, Combinatorics.Subspace.coe_apply, Combinatorics.Line.coe_apply, h]
  | inr i => cases h : l.idxFun i <;> simp [prodLine, Combinatorics.Subspace.coe_apply, Combinatorics.Line.coe_apply, h]


open Combinatorics in
variable {η α ι ι' κ : Type*} in
open Combinatorics.Subspace in
def Combinatorics.Subspace.compLine (V : Subspace η α ι) (l : Line α η) : Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := let ⟨e, he⟩ := l.proper; let ⟨i, hi⟩ := V.proper e; ⟨i, by simp [hi, he]⟩

open Combinatorics in
variable {η α ι ι' κ : Type*} in
open Combinatorics.Subspace in
@[simp]
lemma Combinatorics.Subspace.compLine_apply (V : Subspace η α ι) (l : Line α η) (x : α) : Combinatorics.Subspace.compLine V l x = V (l x) := by
  funext i
  cases h : V.idxFun i <;> simp [compLine, Combinatorics.Subspace.coe_apply, Combinatorics.Line.coe_apply, h]


























































open Combinatorics in
open Combinatorics.Subspace in
def Combinatorics.Subspace.insensitiveBound (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, r => insensitiveBound k n (r ^ k) + r ^ k ^ insensitiveBound k n (r ^ k)




open Combinatorics in
open Combinatorics.Subspace in
theorem Combinatorics.Subspace.exists_insensitive (α : Type) [Finite α] (a b : α) (η : Type) [Finite η]
    (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι),
      Fintype.card ι = insensitiveBound (Nat.card α) (Nat.card η) (Nat.card κ) ∧
      ∀ C : (ι → α) → κ, ∃ V : Subspace η α ι,
        ∀ x y : η → α, (∀ e, x e = y e ∨ x e = a ∧ y e = b) → C (V x) = C (V y) := by
  induction η using Finite.induction_empty_option generalizing κ with
  | @of_equiv η η' e ih =>
    obtain ⟨ι, _, hι, h⟩ := ih κ
    refine ⟨ι, ‹_›, Nat.card_congr e ▸ hι, ?_⟩
    intro C
    obtain ⟨V, hV⟩ := h C
    refine ⟨V.reindex e (.refl α) (.refl ι), ?_⟩
    intro x y hxy
    have key (z : η' → α) : V.reindex e (.refl α) (.refl ι) z = V (z ∘ e) := by
      ext
      simp
    rw [key, key]
    apply hV
    intro e'
    exact hxy (e e')
  | h_empty =>
    refine ⟨Empty, inferInstance, by simp [insensitiveBound], ?_⟩
    intro C
    refine ⟨⟨fun i ↦ i.elim, fun e ↦ e.elim⟩, ?_⟩
    intro x y _
    rw [Subsingleton.elim x y]
  | h_option ih =>
    obtain ⟨ι, _, hι, h⟩ := ih (α → κ)
    refine ⟨ι ⊕ Fin (Nat.card ((ι → α) → κ)), inferInstance,
      by simp [insensitiveBound, Nat.card_fun, hι], ?_⟩
    intro C
    obtain ⟨l, hl⟩ := Line.exists_map_eq_of_card_le le_rfl a b
      fun (u : Fin (Nat.card ((ι → α) → κ)) → α) (w : ι → α) ↦ C (Sum.elim w u)
    obtain ⟨V, hV⟩ := h fun w x ↦ C (Sum.elim w (l x))
    refine ⟨Combinatorics.Subspace.prodLine V l, ?_⟩
    intro x y hxy
    rw [prodLine_apply, prodLine_apply]
    apply (congrFun (hV (x ∘ some) (y ∘ some) fun e ↦ hxy (some e)) (x none)).trans
    grind [congrFun hl (V (y ∘ some))]






open Combinatorics in
open Combinatorics.Line in
def Combinatorics.Line.shelahBound : ℕ → ℕ → ℕ
  | 0, r => min r 1
  | 1, _ => 1
  | k + 2, r => Subspace.insensitiveBound (k + 2) (shelahBound (k + 1) r) r



open Combinatorics in
open Combinatorics.Line in
lemma Combinatorics.Line.exists_mono_shelahBound' (α : Type) [Finite α] (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = shelahBound (Nat.card α) (Nat.card κ) ∧
      ∀ C : (ι → α) → κ, ∃ l : Line α ι, l.IsMono C := by
  induction α using Finite.induction_empty_option generalizing κ with
  | @of_equiv α α' e ih =>
    obtain ⟨ι, _, hι, h⟩ := ih κ
    refine ⟨ι, ‹_›, Nat.card_congr e ▸ hι, ?_⟩
    intro C
    obtain ⟨l, c, hc⟩ := h fun v ↦ C (e ∘ v)
    refine ⟨l.map e, c, ?_⟩
    intro x
    rw [← e.apply_symm_apply x, Combinatorics.Line.map_apply]
    exact hc _
  | h_empty =>
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · refine ⟨Empty, inferInstance, by simp [shelahBound], ?_⟩
      intro C
      exact isEmptyElim (C isEmptyElim)
    · refine ⟨Unit, inferInstance, by simp [shelahBound, Nat.succ_le_iff], ?_⟩
      intro C
      exact ⟨default, Classical.arbitrary κ, isEmptyElim⟩
  | @h_option α _ ih =>
    rcases isEmpty_or_nonempty α with hα | hα
    · refine ⟨Unit, inferInstance, by simp [shelahBound], ?_⟩
      intro C
      refine ⟨Combinatorics.Line.diagonal _ Unit, C (Combinatorics.Line.diagonal _ Unit none), ?_⟩
      intro x
      rw [Subsingleton.elim x none]
    obtain ⟨ι', _, hι', h'⟩ := ih κ
    obtain ⟨ι, _, hι, h⟩ :=
      Subspace.exists_insensitive (Option α) none (some (Classical.arbitrary α)) ι' κ
    refine ⟨ι, ‹_›, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := α)).ne'
      rw [hι, Finite.card_option, hk, shelahBound, Nat.card_eq_fintype_card (α := ι'), hι', hk]
    intro C
    obtain ⟨V, hV⟩ := h C
    obtain ⟨l, c, hc⟩ := h' fun w ↦ C (V (some ∘ w))
    refine ⟨Combinatorics.Subspace.compLine V (l.map some), c, ?_⟩
    intro x
    rw [Subspace.compLine_apply]
    have hsome (x' : α) : C (V (l.map some (some x'))) = c := by simpa using hc x'
    rcases x with _ | x
    · rw [← hsome (Classical.arbitrary α)]
      apply hV
      intro e
      cases he : l.idxFun e <;> simp [Combinatorics.Line.map, he]
    · exact hsome x




open Combinatorics in
open Combinatorics.Line in
variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι] in
theorem Combinatorics.Line.exists_mono_of_card_eq_shelahBound
    (h : Fintype.card ι = shelahBound (Fintype.card α) (Fintype.card κ)) (C : (ι → α) → κ) :
    ∃ l : Line α ι, l.IsMono C := by
  obtain ⟨ι₀, _, hι₀, h₀⟩ :=
    exists_mono_shelahBound' (Fin (Fintype.card α)) (Fin (Fintype.card κ))
  rw [Nat.card_fin, Nat.card_fin, ← h] at hι₀
  let eα := Fintype.equivFin α
  let eκ := Fintype.equivFin κ
  let eι := Fintype.equivOfCardEq hι₀
  obtain ⟨l, c, hc⟩ := h₀ fun v ↦ eκ (C (eα.symm ∘ v ∘ eι.symm))
  refine ⟨Combinatorics.Line.reindex (l.map eα.symm) eι, eκ.symm c, ?_⟩
  intro x
  rw [reindex_apply, ← eα.symm_apply_apply x, Combinatorics.Line.map_apply]
  exact eκ.eq_symm_apply.2 (hc (eα x))




open Combinatorics in
open Combinatorics.Line in
variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι] in
theorem Combinatorics.Line.exists_mono_of_shelahBound_le [Nonempty α]
    (h : shelahBound (Fintype.card α) (Fintype.card κ) ≤ Fintype.card ι) (C : (ι → α) → κ) :
    ∃ l : Line α ι, l.IsMono C := by
  let e : Fin (shelahBound (Fintype.card α) (Fintype.card κ)) ⊕
      Fin (Fintype.card ι - shelahBound (Fintype.card α) (Fintype.card κ)) ≃ ι :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_cancel' h])
  let a : α := Classical.arbitrary α
  obtain ⟨l, c, hc⟩ := exists_mono_of_card_eq_shelahBound (by simp)
    fun v : Fin (shelahBound (Fintype.card α) (Fintype.card κ)) → α ↦
      C (Sum.elim v (fun _ ↦ a) ∘ e.symm)
  refine ⟨Combinatorics.Line.reindex (l.horizontal fun _ ↦ a) e, c, ?_⟩
  intro x
  rw [reindex_apply, Combinatorics.Line.horizontal_apply]
  exact hc x



































open Finset in
open Combinatorics in
open DensityHalesJewett in
def DensityHalesJewett.SameSupport {α ι : Type*} (x y : ι → Option α) : Prop := ∀ i, x i = none ↔ y i = none





open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Line in
variable {α ι : Type*} in
def DensityHalesJewett.Line.fillOption (l : Combinatorics.Line α ι) (v : Option α) : ι → Option α :=
  fun i ↦ (l.idxFun i).elim v some

open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Line in
variable {α ι : Type*} in
@[simp]
lemma DensityHalesJewett.Line.fillOption_some (l : Combinatorics.Line α ι) (a : α) :
    fillOption l (some a) = some ∘ l a := by
  funext i
  cases h : l.idxFun i <;> simp [fillOption, Combinatorics.Line.coe_apply, h]






open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {α η θ ι : Type*} in
def DensityHalesJewett.Subspace.wordMap (V : Combinatorics.Subspace η α ι) (x : η → Option α) : ι → Option α :=
  fun i ↦ Sum.elim some x (V.idxFun i)

open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {α η θ ι : Type*} in
lemma DensityHalesJewett.Subspace.wordMap_compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → Option α) : wordMap (compose V W) x = wordMap V (wordMap W x) := by
  funext i
  cases h : V.idxFun i <;> simp [wordMap, compose, h]

open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {α η θ ι : Type*} in
lemma DensityHalesJewett.Subspace.composeLine_idxFun (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    (composeLine V l).idxFun = wordMap V l.idxFun :=
  rfl



open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {α η θ ι : Type*} in
def DensityHalesJewett.Subspace.consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') : Combinatorics.Subspace (Fin (ℓ + 1)) α (B ⊕ B') where
  idxFun := Sum.elim (fun b ↦ (V.idxFun b).map id Fin.succ)
    fun i ↦ (l.idxFun i).elim (Sum.inr 0) Sum.inl
  proper e := by
    induction e using Fin.cases with
    | zero =>
      obtain ⟨i, hi⟩ := l.proper
      exact ⟨Sum.inr i, by simp [hi]⟩
    | succ j =>
      obtain ⟨b, hb⟩ := V.proper j
      exact ⟨Sum.inl b, by simp [hb]⟩

open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {α η θ ι : Type*} in
lemma DensityHalesJewett.Subspace.wordMap_consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') (x : Fin (ℓ + 1) → Option α) :
    wordMap (consLine V l) x
      = Sum.elim (wordMap V fun i ↦ x i.succ) (Line.fillOption l (x 0)) := by
  funext i
  cases i with
  | inl b => cases h : V.idxFun b <;> simp [wordMap, consLine, h]
  | inr i => cases h : l.idxFun i <;> simp [wordMap, consLine, Line.fillOption, h]

open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {α η θ ι : Type*} in
lemma DensityHalesJewett.Subspace.wordMap_reindex {ι' : Type*} (V : Combinatorics.Subspace η α ι) (e : ι ≃ ι')
    (x : η → Option α) :
    wordMap (V.reindex (Equiv.refl _) (Equiv.refl _) e) x = wordMap V x ∘ e.symm := by
  funext i
  cases h : V.idxFun (e.symm i) <;> simp [wordMap, Combinatorics.Subspace.reindex, h]



open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Subspace in
variable {α η θ ι : Type*} in
noncomputable def DensityHalesJewett.Subspace.padInitial (α : Type*) [Nonempty α] {N n : ℕ} (h : N ≤ n) :
    Combinatorics.Subspace (Fin N) α (Fin n) where
  idxFun i := if hi : i.val < N then Sum.inr ⟨i.val, hi⟩ else Sum.inl (Classical.arbitrary α)
  proper e := ⟨Fin.castLE h e, by simp [Fin.castLE, e.isLt]⟩








open Finset in
open Combinatorics in
open DensityHalesJewett in
open Subspace in
def DensityHalesJewett.Canonization.bound (k c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | ℓ + 1, p, s =>
    bound k c ℓ p (s + 1) +
      Combinatorics.Line.shelahBound k (c ^ (k + 1) ^ (p + bound k c ℓ p (s + 1) + s))




open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Canonization in
open Subspace in
lemma DensityHalesJewett.Canonization.exists_canonical_aux (α : Type*) [Fintype α] (κ : Type*) [Fintype κ] (ℓ : ℕ) :
    ∀ (P S : Type) [Fintype P] [Fintype S], ∃ (B : Type) (_ : Fintype B),
      Fintype.card B = bound (Fintype.card α) (Fintype.card κ) ℓ (Fintype.card P)
        (Fintype.card S) ∧
      ∀ C : (P → Option α) → (B → Option α) → (S → Option α) → κ,
        ∃ V : Combinatorics.Subspace (Fin ℓ) α B,
          ∀ (p : P → Option α) (s : S → Option α) (x y : Fin ℓ → Option α),
            SameSupport x y → C p (wordMap V x) s = C p (wordMap V y) s := by
  classical
  induction ℓ with
  | zero =>
    intro P S _ _
    refine ⟨PEmpty, inferInstance, by simp [bound], ?_⟩
    intro C
    refine ⟨⟨PEmpty.elim, fun e ↦ e.elim0⟩, ?_⟩
    intro p s _ _ _
    exact congrArg (fun w ↦ C p w s) (funext fun i ↦ i.elim)
  | succ ℓ ih =>
    intro P S _ _
    obtain ⟨B, _, hcard, hB⟩ := ih P (Unit ⊕ S)
    rw [Fintype.card_sum, Fintype.card_unit, add_comm 1] at hcard
    have hprofiles : Fintype.card ((P → Option α) → (B → Option α) → (S → Option α) → κ) =
        Fintype.card κ ^ (Fintype.card α + 1) ^ (Fintype.card P + Fintype.card B +
          Fintype.card S) := by
      simp only [Fintype.card_fun, Fintype.card_option, ← pow_mul, ← pow_add]
      congr 2
      ring
    refine ⟨B ⊕ Fin (Combinatorics.Line.shelahBound (Fintype.card α)
      (Fintype.card ((P → Option α) → (B → Option α) → (S → Option α) → κ))),
      inferInstance, by rw [Fintype.card_sum, Fintype.card_fin, hprofiles, hcard, bound], ?_⟩
    intro C
    
    obtain ⟨l, profile, hl⟩ := Combinatorics.Line.exists_mono_of_card_eq_shelahBound
      (Fintype.card_fin _) fun (u : _ → α) p b s ↦ C p (Sum.elim b (some ∘ u)) s
    have hprofile (a : α) (p : P → Option α) (b : B → Option α) (s : S → Option α) :
        C p (Sum.elim b (some ∘ l a)) s = profile p b s :=
      congrFun (congrFun (congrFun (hl a) p) b) s
    
    obtain ⟨V, hV⟩ := hB fun p b q ↦
      C p (Sum.elim b (Line.fillOption l (q (Sum.inl ())))) fun s ↦ q (Sum.inr s)
    refine ⟨consLine V l, ?_⟩
    intro p s x y hxy
    rw [wordMap_consLine, wordMap_consLine]
    refine (hV p (Sum.elim (fun _ ↦ x 0) s) (fun i ↦ x i.succ) (fun i ↦ y i.succ)
      fun i ↦ hxy i.succ).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    cases hx : x 0 with
    | none => rw [(hxy 0).1 hx]
    | some a =>
      cases hy : y 0 with
      | none => simp [(hxy 0).2 hy] at hx
      | some b => rw [Line.fillOption_some, Line.fillOption_some, hprofile a, hprofile b]





open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Canonization in
open Subspace in
variable {α κ : Type*} [Fintype α] [Fintype κ] {ℓ : ℕ} in
lemma DensityHalesJewett.Canonization.exists_canonical
    (C : (Fin (bound (Fintype.card α) (Fintype.card κ) ℓ 0 0) → Option α) → κ) :
    ∃ V : Combinatorics.Subspace (Fin ℓ) α
        (Fin (bound (Fintype.card α) (Fintype.card κ) ℓ 0 0)),
      ∀ x y : Fin ℓ → Option α, SameSupport x y → C (wordMap V x) = C (wordMap V y) := by
  obtain ⟨B, _, hcard, hB⟩ := exists_canonical_aux α κ ℓ PEmpty PEmpty
  rw [Fintype.card_pempty] at hcard
  let e := Fintype.equivFinOfCardEq hcard
  obtain ⟨V, hV⟩ := hB fun _ w _ ↦ C (w ∘ e.symm)
  refine ⟨V.reindex (Equiv.refl _) (Equiv.refl _) e, ?_⟩
  intro x y hxy
  rw [wordMap_reindex, wordMap_reindex]
  exact hV PEmpty.elim PEmpty.elim x y hxy


open Finset in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.Canonization in
open Subspace in
variable {α κ : Type*} [Fintype α] [Fintype κ] {ℓ : ℕ} in
lemma DensityHalesJewett.Canonization.exists_canonical_of_le [Nonempty α] {n : ℕ}
    (hn : bound (Fintype.card α) (Fintype.card κ) ℓ 0 0 ≤ n) (C : (Fin n → Option α) → κ) :
    ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin n),
      ∀ x y : Fin ℓ → Option α, SameSupport x y → C (wordMap V x) = C (wordMap V y) := by
  obtain ⟨V, hV⟩ := exists_canonical fun w ↦ C (wordMap (padInitial α hn) w)
  refine ⟨compose (padInitial α hn) V, ?_⟩
  intro x y hxy
  rw [wordMap_compose, wordMap_compose]
  exact hV x y hxy
























open Combinatorics.Subspace in
theorem Combinatorics.Subspace.exists_mono_of_card_eq {α κ η ι : Type*} [Fintype α] [Fintype κ] [Fintype η] [Fintype ι]
    (h : Fintype.card ι =
      Line.shelahBound (Fintype.card α ^ Fintype.card η) (Fintype.card κ) * Fintype.card η)
    (C : (ι → α) → κ) : ∃ V : Subspace η α ι, V.IsMono C := by
  classical
  set N := Line.shelahBound (Fintype.card α ^ Fintype.card η) (Fintype.card κ) with hN
  let e : Fin N × η ≃ ι := Fintype.equivOfCardEq (by simp [h])
  obtain ⟨l, hl⟩ := Line.exists_mono_of_card_eq_shelahBound (α := η → α) (ι := Fin N)
    (by simp [hN]) fun x ↦ C fun i ↦ x (e.symm i).1 (e.symm i).2
  refine ⟨l.toSubspace.reindex (Equiv.refl _) (Equiv.refl _) e, ?_⟩
  rw [Combinatorics.Subspace.reindex_isMono, Line.toSubspace_isMono]
  exact hl




































open Finset Function in
open Combinatorics in
open DensityHalesJewett in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.exists_mono_blocks {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    (h : Fintype.card ι = Line.shelahBound (2 ^ Fintype.card η) (Fintype.card κ) * Fintype.card η)
    (C : Finset ι → κ) :
    ∃ (S : Finset ι) (X : η → Finset ι), (∀ j, (X j).Nonempty) ∧ (∀ j, Disjoint S (X j)) ∧
      Pairwise (Disjoint on X) ∧ ∃ c, ∀ J : Finset η, C (S ∪ J.biUnion X) = c := by
  classical
  obtain ⟨W, c, hc⟩ :=
    Subspace.exists_mono_of_card_eq (α := Bool) (by simpa using h) fun x ↦ C {i | x i}
  refine ⟨univ.filter fun i ↦ W.idxFun i = .inl true,
    fun j ↦ univ.filter fun i ↦ W.idxFun i = .inr j, ?_, ?_, ?_, c, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := W.proper j
    exact ⟨i, by simp [hi]⟩
  · intro j
    simp only [disjoint_left, mem_filter, mem_univ, true_and]
    grind
  · intro j j' hjj'
    simp only [onFun, disjoint_left, mem_filter, mem_univ, true_and]
    grind
  · intro J
    rw [← hc fun j ↦ decide (j ∈ J)]
    congr 1
    ext i
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    rw [Subspace.coe_apply]
    cases h : W.idxFun i with
    | inl b => cases b <;> simp
    | inr j => simp



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
def DensityHalesJewett.FiniteUnions.translatedCubeBound (c n : ℕ) : ℕ :=
  Line.shelahBound (2 ^ (n + 1)) c * (n + 1)



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.exists_translatedCube {n : ℕ}
    (C : Finset (Fin (translatedCubeBound (Fintype.card κ) n)) → κ) :
    ∃ (E : Finset (Fin (translatedCubeBound (Fintype.card κ) n)))
      (G : Fin n → Finset (Fin (translatedCubeBound (Fintype.card κ) n))),
      E.Nonempty ∧ (∀ i, (G i).Nonempty) ∧ (∀ i, Disjoint E (G i)) ∧ Pairwise (Disjoint on G) ∧
        ∃ c, ∀ I : Finset (Fin n), C (E ∪ I.biUnion G) = c := by
  classical
  obtain ⟨S, X, hX, hSX, hXX, c, hc⟩ :=
    exists_mono_blocks (η := Fin (n + 1))
      (by rw [Fintype.card_fin, Fintype.card_fin, translatedCubeBound]) C
  refine ⟨S ∪ X 0, fun i ↦ X i.succ, (hX 0).mono subset_union_right, fun i ↦ hX _,
    fun i ↦ disjoint_union_left.2 ⟨hSX _, hXX (Fin.succ_ne_zero i).symm⟩,
    fun i j hij ↦ hXX fun h ↦ hij (Fin.succ_injective _ h), c, ?_⟩
  intro I
  convert hc (insert 0 (I.image Fin.succ)) using 2
  simp [union_assoc, image_biUnion]



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
def DensityHalesJewett.FiniteUnions.minCanonicalBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => translatedCubeBound c (minCanonicalBound c t)


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.pairwise_disjoint_cons {ι : Type*} {t : ℕ} {E₀ : Finset ι} {F : Fin t → Finset ι}
    (h₀ : ∀ j, Disjoint E₀ (F j)) (hF : Pairwise (Disjoint on F)) :
    Pairwise (Disjoint on (Fin.cons E₀ F : Fin (t + 1) → Finset ι)) := by
  intro i j hij
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact absurd rfl hij
  · simpa [onFun] using h₀ _
  · simpa [onFun] using (h₀ _).symm
  · simpa [onFun] using hF fun h ↦ hij (congrArg Fin.succ h)


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.pairwise_disjoint_biUnion {ι : Type*} [DecidableEq ι] {t n : ℕ}
    {I : Fin t → Finset (Fin n)} {G : Fin n → Finset ι} (hI : Pairwise (Disjoint on I))
    (hG : Pairwise (Disjoint on G)) : Pairwise (Disjoint on fun j ↦ (I j).biUnion G) := by
  intro i j hij
  simp only [onFun, disjoint_biUnion_left, disjoint_biUnion_right]
  intro b hb a ha
  exact hG fun h ↦ disjoint_left.1 (hI hij) ha (by rwa [h])



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.eq_image_succ_or_insert_zero {t : ℕ} (J : Finset (Fin (t + 1))) :
    ∃ K : Finset (Fin t), J = K.image Fin.succ ∨ J = insert 0 (K.image Fin.succ) := by
  refine ⟨univ.filter fun j ↦ j.succ ∈ J, ?_⟩
  by_cases h0 : 0 ∈ J
  · right
    ext i
    induction i using Fin.cases <;> simp [h0, Fin.succ_ne_zero]
  · left
    ext i
    induction i using Fin.cases <;> simp [h0, Fin.succ_ne_zero]

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.min'_image_succ {t : ℕ} {K : Finset (Fin t)} (hK : K.Nonempty) :
    (K.image Fin.succ).min' (hK.image _) = (K.min' hK).succ :=
  min'_image (fun _ _ h ↦ Fin.succ_le_succ_iff.2 h) K _

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.min'_insert_zero {t : ℕ} (s : Finset (Fin (t + 1))) :
    (insert 0 s).min' (insert_nonempty 0 s) = 0 :=
  le_antisymm (min'_le _ _ (mem_insert_self 0 s)) (Fin.zero_le _)



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.exists_minCanonical {t : ℕ} :
    ∀ C : Finset (Fin (minCanonicalBound (Fintype.card κ) t)) → κ,
      ∃ E : Fin t → Finset (Fin (minCanonicalBound (Fintype.card κ) t)),
        (∀ i, (E i).Nonempty) ∧ Pairwise (Disjoint on E) ∧
          ∃ f : Fin t → κ, ∀ (J : Finset (Fin t)) (hJ : J.Nonempty),
            C (J.biUnion E) = f (J.min' hJ) := by
  classical
  induction t with
  | zero =>
    intro C
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, Fin.elim0, ?_⟩
    intro J hJ
    simp [eq_empty_of_isEmpty J] at hJ
  | succ t ih =>
    rw [minCanonicalBound]
    intro C
    obtain ⟨E₀, G, hE₀, hG, hE₀G, hGG, c, hc⟩ := exists_translatedCube C
    obtain ⟨I, hI, hII, f, hf⟩ := ih fun K ↦ C (K.biUnion G)
    refine ⟨Fin.cons E₀ fun j ↦ (I j).biUnion G, ?_,
      pairwise_disjoint_cons ?_ (pairwise_disjoint_biUnion hII hGG), Fin.cons c f, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hE₀
      | succ j => simpa using (hI j).biUnion fun g _ ↦ hG g
    · intro j
      exact (disjoint_biUnion_right _ _ _).2 fun g _ ↦ hE₀G g
    · intro J hJ
      obtain ⟨K, rfl | rfl⟩ := eq_image_succ_or_insert_zero J
      · obtain hK := image_nonempty.1 hJ
        rw [min'_image_succ hK, Fin.cons_succ, image_biUnion]
        simpa [biUnion_biUnion] using hf K hK
      · rw [min'_insert_zero, Fin.cons_zero, biUnion_insert, image_biUnion]
        simpa [biUnion_biUnion] using hc (K.biUnion I)



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
def DensityHalesJewett.FiniteUnions.monochromaticUnionsBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => minCanonicalBound c (m * c + 1)




open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.FiniteUnions in
variable {κ : Type*} [Fintype κ] in
lemma DensityHalesJewett.FiniteUnions.exists_monochromaticUnions {m : ℕ} :
    ∀ C : Finset (Fin (monochromaticUnionsBound (Fintype.card κ) m)) → κ,
      ∃ E : Fin m → Finset (Fin (monochromaticUnionsBound (Fintype.card κ) m)),
        (∀ i, (E i).Nonempty) ∧ Pairwise (Disjoint on E) ∧
          ∃ c, ∀ J : Finset (Fin m), J.Nonempty → C (J.biUnion E) = c := by
  classical
  obtain _ | m := m
  · intro C
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, C ∅, ?_⟩
    intro J hJ
    simp [eq_empty_of_isEmpty J] at hJ
  rw [monochromaticUnionsBound]
  intro C
  obtain ⟨E, hE, hEE, f, hf⟩ := exists_minCanonical C
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ)
    (t := (univ : Finset κ)) (f := f) (n := m) (fun _ _ ↦ mem_univ _) (by simp [mul_comm])
  obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq (s := {i | f i = c}) (n := m + 1) hc
  refine ⟨fun j ↦ E (T.orderEmbOfFin hTcard j), fun j ↦ hE _,
    fun i j hij ↦ hEE fun h ↦ hij ((T.orderEmbOfFin hTcard).injective h), c, ?_⟩
  intro J hJ
  rw [← image_biUnion, hf _ (hJ.image _)]
  obtain ⟨j, -, hj⟩ := mem_image.1 (min'_mem _ (hJ.image (T.orderEmbOfFin hTcard)))
  rw [← hj]
  simpa using hT (T.orderEmbOfFin_mem hTcard j)





































open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open Subspace in
lemma DensityHalesJewett.GrahamRothschild.choose_eq {ι : Type*} {m : ℕ} {E : Fin m → Finset ι}
    (hEE : Pairwise (Disjoint on E)) {i : ι} {j : Fin m} (hij : i ∈ E j) (h : ∃ j, i ∈ E j) :
    h.choose = j :=
  by_contra fun hne ↦ disjoint_left.1 (hEE hne) h.choose_spec hij




open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
noncomputable def DensityHalesJewett.GrahamRothschild.ofBlocks (a₀ : α) (E : Fin m → Finset ι) (hE : ∀ j, (E j).Nonempty)
    (hEE : Pairwise (Disjoint on E)) : Combinatorics.Subspace (Fin m) α ι where
  idxFun i := if h : ∃ j, i ∈ E j then Sum.inr h.choose else Sum.inl a₀
  proper e := by
    obtain ⟨i, hi⟩ := hE e
    exact ⟨i, by rw [dite_eq_left ⟨e, hi⟩, choose_eq hEE hi]⟩


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
lemma DensityHalesJewett.GrahamRothschild.ofBlocks_idxFun_of_mem {i : ι} {j : Fin m} (hij : i ∈ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inr j := by
  simp only [ofBlocks]
  rw [dite_eq_left ⟨j, hij⟩, choose_eq hEE hij]

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
lemma DensityHalesJewett.GrahamRothschild.ofBlocks_idxFun_of_notMem {i : ι} (hi : ∀ j, i ∉ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inl a₀ :=
  dite_eq_right (by simpa using hi)



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
lemma DensityHalesJewett.GrahamRothschild.sameSupport_wordMap_ofBlocks {x : Fin m → Option α} {J : Finset (Fin m)}
    (hJ : ∀ j, j ∈ J ↔ x j = none) :
    SameSupport (wordMap (ofBlocks a₀ E hE hEE) x)
      fun i ↦ if i ∈ J.biUnion E then none else some a₀ := by
  intro i
  have hite : (if i ∈ J.biUnion E then none else some a₀ : Option α) = none ↔
      i ∈ J.biUnion E := by
    split <;> simp [*]
  rw [wordMap, hite, mem_biUnion]
  by_cases h : ∃ j, i ∈ E j
  · obtain ⟨j, hj⟩ := h
    rw [ofBlocks_idxFun_of_mem hj, Sum.elim_inr, ← hJ j]
    refine ⟨fun hjJ ↦ ⟨j, hjJ, hj⟩, ?_⟩
    rintro ⟨j', hj'J, hij'⟩
    by_contra hjJ
    exact disjoint_left.1 (hEE fun h : j = j' ↦ hjJ (h ▸ hj'J)) hj hij'
  · rw [not_exists] at h
    rw [ofBlocks_idxFun_of_notMem h]
    simp [h]


open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
noncomputable def DensityHalesJewett.GrahamRothschild.extend [Nonempty κ] (C : Combinatorics.Line α (Fin n) → κ)
    (w : Fin n → Option α) : κ :=
  if h : ∃ i, w i = none then C ⟨w, h⟩ else Classical.arbitrary κ

open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
lemma DensityHalesJewett.GrahamRothschild.extend_idxFun [Nonempty κ] (C : Combinatorics.Line α (Fin n) → κ)
    (l : Combinatorics.Line α (Fin n)) : extend C l.idxFun = C l :=
  dite_eq_left l.proper




open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
def DensityHalesJewett.GrahamRothschild.bound (k r m : ℕ) : ℕ :=
  Canonization.bound k r (FiniteUnions.monochromaticUnionsBound r m) 0 0




open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
theorem DensityHalesJewett.GrahamRothschild.exists_mapLine_eq {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ] [Nonempty κ]
    {m n : ℕ} (hn : bound (Fintype.card α) (Fintype.card κ) m ≤ n)
    (C : Combinatorics.Line α (Fin n) → κ) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      ∃ c, ∀ l : Combinatorics.Line α (Fin m), C (mapLine V l) = c := by
  classical
  obtain ⟨V, hV⟩ := Canonization.exists_canonical_of_le hn (extend C)
  obtain ⟨E, hE, hEE, c, hc⟩ := FiniteUnions.exists_monochromaticUnions fun I ↦
    extend C (wordMap V fun i ↦ if i ∈ I then none else some (Classical.arbitrary α))
  refine ⟨compose V (ofBlocks (Classical.arbitrary α) E hE hEE), c, ?_⟩
  intro l
  rw [mapLine_eq_composeLine, ← extend_idxFun C, composeLine_idxFun, wordMap_compose,
    hV _ _ (sameSupport_wordMap_ofBlocks (J := {j | l.idxFun j = none}) fun j ↦ by simp)]
  obtain ⟨j, hj⟩ := l.proper
  exact hc _ ⟨j, by simpa using hj⟩



open Finset Function in
open Combinatorics in
open DensityHalesJewett in
open DensityHalesJewett.GrahamRothschild in
open Subspace in
variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ} in
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty} {hEE : Pairwise (Disjoint on E)} in
lemma DensityHalesJewett.GrahamRothschild.exists_mapLine_mem_or_notMem {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (hn : bound (Fintype.card α) 2 m ≤ n) (L : Finset (Combinatorics.Line α (Fin n))) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      (∀ l : Combinatorics.Line α (Fin m), mapLine V l ∈ L) ∨
        (∀ l : Combinatorics.Line α (Fin m), mapLine V l ∉ L) := by
  classical
  obtain ⟨V, c, hc⟩ := exists_mapLine_eq (κ := Bool) hn fun l ↦ decide (l ∈ L)
  use V
  cases c
  · exact .inr fun l ↦ by simpa using hc l
  · exact .inl fun l ↦ by simpa using hc l



























open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.IsLineFree {α ι : Type*} (A : Finset (ι → α)) : Prop :=
  ∀ l : Combinatorics.Line α ι, ∃ a, l a ∉ A


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
def DensityHalesJewett.pullback {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι → α)) : Finset (η → α) :=
  univ.filter fun x ↦ V x ∈ A





open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_uniform_fibers_and_homogeneous_lines {k M L : ℕ} {δ : ℝ} {ι κ : Type*}
    [Fintype (κ → Fin (k + 1))] [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L) {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι}
    (hU : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
      ((∀ l : Combinatorics.Line (Fin k) (Fin M),
          Parameters.θ k N δ ≤
            ((univ.filter fun y ↦
              ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) ∨
        (∀ l : Combinatorics.Line (Fin k) (Fin M),
          ((univ.filter fun y ↦
            ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
              Parameters.θ k N δ)) := by
  classical
  let := Subspace.lineFintype (k + 1) L
  obtain ⟨R, hR⟩ := GrahamRothschild.exists_mapLine_mem_or_notMem (by simpa using hGR)
    (univ.filter fun l : Combinatorics.Line (Fin (k + 1)) (Fin L) ↦ Parameters.θ k N δ ≤
      ((univ.filter fun y ↦ ∀ a : Fin k, Sum.elim (U (l a.castSucc)) y ∈ A).dens : ℝ))
  refine ⟨Subspace.compose U R, ?_, ?_⟩
  · intro x
    simpa using hU (R x)
  · refine hR.imp ?_ ?_
    · intro h l
      simpa [Combinatorics.Line.map_apply] using h (l.map Fin.castSucc)
    · intro h l
      simpa [Combinatorics.Line.map_apply] using h (l.map Fin.castSucc)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.restrict_correlated_fibers_subspace {k m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    {δ : ℝ} {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k N δ ≤
          ((univ.filter fun y ↦
            ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  let R := Subspace.repeatInitial (Fin (k + 1)) hm hmM
  let V := Subspace.compose W R
  refine ⟨V, ?_, ?_⟩
  · intro x
    simpa [V, Subspace.compose_apply] using hfibers (R x)
  · intro l
    let Rk := Subspace.repeatInitial (Fin k) hm hmM
    simpa [V, R, Rk, Subspace.compose_apply, Subspace.composeLine_apply,
      Subspace.repeatInitial_map] using
        hlines (Subspace.composeLine Rk l)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.dense_suffixes_of_uniform_fibers {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    δ / 4 ≤
      ((univ.filter fun y : κ → Fin (k + 1) ↦
        δ / 4 ≤
          ((univ.filter fun x : Fin M → Fin k ↦
            Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hη₀ := Parameters.η_pos k N hδ₀
  have hηδ := Parameters.η_le_δ_div_six k N δ
  refine le_trans ?_ (density_ge_threshold (fun y ↦ by exact_mod_cast dens_le_one)
    (by nlinarith : δ / 4 < δ - Parameters.η k N δ ^ 2 / 2)
    ((le_expect univ_nonempty fun x _ ↦ hfibers (Fin.castSucc ∘ x)).trans_eq
      (Subspace.average_restrictedParameterSlice A W).symm))
  rw [le_div_iff₀ (by linarith)]
  nlinarith



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_popular_line_of_dense_suffixes {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hM : N + 1 ≤ M)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  let R := Subspace.repeatInitial (Fin (k + 1)) (Nat.le_add_left 1 N) hM
  let Rk := Subspace.repeatInitial (Fin k) (Nat.le_add_left 1 N) hM
  obtain ⟨l, hl⟩ := Subspace.exists_line_forall_mem_slices (by omega) hN
    (fun y ↦ univ.filter fun x ↦ Sum.elim (Subspace.compose W R (Fin.castSucc ∘ x)) y ∈ A)
    (by positivity) (dense_suffixes_of_uniform_fibers hk hδ₀ hδ₁ (W := Subspace.compose W R)
      fun x ↦ by simpa using hfibers (R x))
    fun y hy ↦ (mem_filter.1 hy).2
  refine ⟨Subspace.composeLine Rk l, hl.trans (mod_cast dens_le_dens ?_)⟩
  intro y
  simp [Subspace.compose_apply, Subspace.composeLine_apply, Subspace.repeatInitial_map, R, Rk]






open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_subspace_correlated_fibers {k M L : ℕ} (hk : 2 ≤ k)
    {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))] [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hmM : m ≤ M) (hNM : N + 1 ≤ M)
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L)
    {A : Finset (ι ⊕ κ → Fin (k + 1))} {U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι}
    (hU : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k N δ ≤
          ((univ.filter fun y ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  obtain ⟨W, hW, hgood | hsparse⟩ := exists_uniform_fibers_and_homogeneous_lines hGR hU
  · exact restrict_correlated_fibers_subspace hm hmM hW hgood
  · obtain ⟨l, hl⟩ := exists_popular_line_of_dense_suffixes hk hN hδ₀ hδ₁ hNM hW
    exact absurd hl (hsparse l).not_ge


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.suffixPullback {α η ι κ : Type*} [Fintype (η → α)]
    [DecidableEq (ι ⊕ κ → α)] (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι ⊕ κ → α)) (y : κ → α) : Finset (η → α) :=
  univ.filter fun x ↦ Sum.elim (V x) y ∈ A


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.suffixLines {k m : ℕ} {ι κ : Type*}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (A : Finset (ι ⊕ κ → Fin (k + 1))) (y : κ → Fin (k + 1)) :
    Finset (Combinatorics.Line (Fin k) (Fin m)) :=
  univ.filter fun l ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.average_suffixPullback_lower {α η ι κ : Type*} [Nonempty α] [Fintype (η → α)]
    [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {V : Combinatorics.Subspace η α ι} {A : Finset (ι ⊕ κ → α)} {r : ℝ}
    (hV : ∀ x, r ≤ ((fiber A (V x)).dens : ℝ)) :
    r ≤ 𝔼 y : κ → α, ((suffixPullback V A y).dens : ℝ) :=
  (le_expect univ_nonempty fun x _ ↦ hV x).trans_eq
    (Subspace.expect_dens_filter_comm fun x y ↦ Sum.elim (V x) y ∈ A)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.density_near_average {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {δ η : ℝ} (hη₀ : 0 < η)
    (havg : δ - η ^ 2 / 2 ≤ 𝔼 x : X, f x)
    (hupper : ∀ x, f x < δ + η ^ 2 / 2) :
    1 - η ≤ ((univ.filter fun x ↦ δ - 2 * η ≤ f x).dens : ℝ) := by
  set H := univ.filter fun x ↦ δ - 2 * η ≤ f x
  have hf (x : X) : f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η) * Set.indicator H 1 x := by
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem (by simpa using hx), Pi.one_apply, mul_one]
      linarith [hupper x]
    · rw [Set.indicator_of_notMem (by simpa using hx), mul_zero, add_zero]
      exact (not_le.1 (by simpa [H] using hx)).le
  have hexpect : 𝔼 x : X, f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η) * (H.dens : ℝ) := by
    refine (expect_le_expect fun x _ ↦ hf x).trans_eq ?_
    rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_indicator_one]
  by_contra! hH
  nlinarith [mul_le_mul_of_nonneg_left hH.le (by positivity : (0 : ℝ) ≤ η ^ 2 / 2 + 2 * η)]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.average_suffixLines_lower {k m : ℕ} {ι κ : Type*}
    [Fintype (κ → Fin (k + 1))]
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι}
    {A : Finset (ι ⊕ κ → Fin (k + 1))} {θ : ℝ}
    (hV : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      θ ≤ ((univ.filter fun y ↦
        ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    θ ≤ 𝔼 y : κ → Fin (k + 1), ((suffixLines V A y).dens : ℝ) := by
  refine (le_expect univ_nonempty fun l _ ↦ hV l).trans_eq ?_
  unfold suffixLines
  exact Subspace.expect_dens_filter_comm _



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.density_half_threshold {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hf₁ : ∀ x, f x ≤ 1) (havg : θ ≤ 𝔼 x : X, f x) :
    θ / 2 ≤ ((univ.filter fun x ↦ θ / 2 ≤ f x).dens : ℝ) := by
  refine le_trans ?_
    (density_ge_threshold hf₁ (by linarith) havg)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - θ / 2)]
  nlinarith [sq_nonneg (θ / 2)]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_mem_inter_of_large_density {X : Type*} [Fintype X]
    {S T : Finset X} {η θ : ℝ}
    (hS : 1 - η ≤ (S.dens : ℝ)) (hT : θ / 2 ≤ (T.dens : ℝ))
    (hηθ : η < θ / 2) : ∃ x, x ∈ S ∧ x ∈ T := by
  classical
  by_contra! h
  have hunion : ((S ∪ T).dens : ℝ) = (S.dens : ℝ) + (T.dens : ℝ) := by
    exact_mod_cast dens_union_of_disjoint (disjoint_left.mpr h)
  linarith [(by exact_mod_cast dens_le_one : ((S ∪ T).dens : ℝ) ≤ 1)]







open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_suffix_many_lines {k m : ℕ}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (Fin m → Fin (k + 1))]
    [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι}
    (hfiber : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    (∃ y, δ + Parameters.η k N δ ^ 2 / 2 ≤
      ((suffixPullback V A y).dens : ℝ)) ∨
    ∃ y, δ - 2 * Parameters.η k N δ ≤ ((suffixPullback V A y).dens : ℝ) ∧
      Parameters.θ k N δ / 2 ≤ ((suffixLines V A y).dens : ℝ) := by
  rw [or_iff_not_imp_left]
  intro hinc
  push Not at hinc
  obtain ⟨y, hy, hylines⟩ := exists_mem_inter_of_large_density
    (density_near_average (Parameters.η_pos k N hδ₀) (average_suffixPullback_lower hfiber) hinc)
    (density_half_threshold (Parameters.θ_pos k N hδ₀) (Parameters.θ_le_one k N hδ₁)
      (fun y ↦ by exact_mod_cast dens_le_one) (average_suffixLines_lower hlines))
    (Parameters.η_lt_θ_div_two k N hδ₀)
  exact ⟨y, (mem_filter.1 hy).2, (mem_filter.1 hylines).2⟩



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.Subspace.relativeDensity_fixSuffixReindex {k m p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin (k + 1))) (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin p))
    (y : Fin q → Fin (k + 1)) :
    Subspace.relativeDensity (Subspace.fixSuffixReindex e V y) A =
      (suffixPullback V (Subspace.splitWords e A) y).dens := by
  rw [Subspace.relativeDensity, suffixPullback]
  congr 1
  ext x
  simp



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.Subspace.filter_fixSuffixReindex_eq_suffixLines {k m p q n : ℕ}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin (k + 1))) (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin p))
    (y : Fin q → Fin (k + 1)) :
    (univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
      ∀ a, Subspace.fixSuffixReindex e V y (Fin.castSucc ∘ l a) ∈ A) =
      suffixLines V (Subspace.splitWords e A) y := by
  ext l
  simp [suffixLines]




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
noncomputable def DensityHalesJewett.manyLinesBound (k N m : ℕ) (δ : ℝ) : ℕ :=
  Subspace.variableCutFibersBound (k + 1)
    (max 1 (GrahamRothschild.bound (k + 1) 2 (max m (N + 1)))) (Parameters.η k N δ ^ 2 / 2)



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_subspace_many_lines {k : ℕ} (hk : 2 ≤ k)
    {m : ℕ} [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (hm : 1 ≤ m) {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    {n : ℕ} (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ)) :
    (∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ + Parameters.η k N δ ^ 2 / 2 ≤ (Subspace.relativeDensity V A : ℝ)) ∨
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ - 2 * Parameters.η k N δ ≤ (Subspace.relativeDensity V A : ℝ) ∧
      Parameters.θ k N δ / 2 ≤
        ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
          ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ) := by
  classical
  obtain ⟨p, q, e, -, U, hU⟩ := Subspace.variableCutFibersSufficient_of_le (le_max_left _ _)
    (by positivity [Parameters.η_pos k N hδ₀]) hn A
  obtain ⟨W, hWfiber, hWlines⟩ := exists_subspace_correlated_fibers hk hm hN hδ₀ hδ₁
    (M := max m (N + 1)) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
    (A := Subspace.splitWords e A) (U := U) fun x ↦ by linarith [hU x]
  obtain ⟨y, hy⟩ | ⟨y, hy, hylines⟩ := exists_suffix_many_lines hδ₀ hδ₁ hWfiber hWlines
  · exact .inl ⟨Subspace.fixSuffixReindex e W y, by
      rwa [Subspace.relativeDensity_fixSuffixReindex]⟩
  · exact .inr ⟨Subspace.fixSuffixReindex e W y, by
      rwa [Subspace.relativeDensity_fixSuffixReindex], by
      rwa [Subspace.filter_fixSuffixReindex_eq_suffixLines]⟩
































open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.div_add_one_pow_le {k m : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (hm : ⌈(k : ℝ) / η⌉₊ ≤ m) : ((k : ℝ) / (k + 1)) ^ m ≤ η := by
  have hk : (0 : ℝ) < k := mod_cast hk
  rw [Nat.ceil_le, div_le_iff₀ hη] at hm
  rw [(by field_simp : (k : ℝ) / (k + 1) = (1 + 1 / (k : ℝ))⁻¹), inv_pow,
    inv_le_comm₀ (by positivity) hη]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [one_div_pos.2 hk]) m)
  rw [inv_le_iff_one_le_mul₀ hη]
  field_simp
  linarith [mul_pos hk hη]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.replaceLastLetter {k m : ℕ} (i : Fin k) (x : Fin m → Fin (k + 1)) :
    Fin m → Fin (k + 1) :=
  fun c ↦ if x c = Fin.last k then i.castSucc else x c


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.endpointFamily {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (i : Fin k) : Finset (Fin m → Fin (k + 1)) :=
  univ.filter fun x ↦ V (replaceLastLetter i x) ∈ A


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.restrictedParameterWords (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Fintype.piFinset fun _ ↦ {Fin.last k}ᶜ

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.card_restrictedParameterWords (k m : ℕ) :
    (restrictedParameterWords k m).card = k ^ m := by
  simp [restrictedParameterWords, card_compl]

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.dens_restrictedParameterWords (k m : ℕ) :
    ((restrictedParameterWords k m).dens : ℝ) = ((k : ℝ) / (k + 1)) ^ m := by
  simp [nnratCast_dens, card_restrictedParameterWords, div_pow]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.endpointFamily_isInsensitive {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) (i : Fin k) :
    IsInsensitive i.castSucc (Fin.last k) (endpointFamily A V i) := by
  intro x y hxy
  have hreplace : replaceLastLetter i x = replaceLastLetter i y := by
    funext c
    by_cases hxi : x c = i.castSucc <;> by_cases hyi : y c = i.castSucc <;>
      grind [replaceLastLetter, hxy (x c), hxy (y c)]
  simp only [endpointFamily, mem_filter, mem_univ, true_and]
  rw [hreplace]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.lineEndpoint {k m : ℕ} (l : Combinatorics.Line (Fin k) (Fin m)) :
    Fin m → Fin (k + 1) :=
  fun c ↦
    match l.idxFun c with
    | none => Fin.last k
    | some a => a.castSucc


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.lineEndpoint_injective {k m : ℕ} :
    Function.Injective (lineEndpoint : Combinatorics.Line (Fin k) (Fin m) →
      (Fin m → Fin (k + 1))) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ hll
  congr
  funext c
  have hc := congrFun hll c
  cases hfc : f c <;> cases hgc : g c <;>
    simp_all [lineEndpoint, Fin.castSucc_ne_last, eq_comm (a := Fin.last k)]

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.replaceLastLetter_lineEndpoint {k m : ℕ} (i : Fin k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    replaceLastLetter i (lineEndpoint l) = Fin.castSucc ∘ l i := by
  funext c
  cases hc : l.idxFun c <;>
    simp [lineEndpoint, replaceLastLetter, Combinatorics.Line.coe_apply, hc, Fin.castSucc_ne_last]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.dens_map_lineEndpoint {k m : ℕ} (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    (s : Finset (Combinatorics.Line (Fin k) (Fin m))) :
    ((s.map ⟨lineEndpoint, lineEndpoint_injective⟩).dens : ℝ) =
      s.dens * (1 - (restrictedParameterWords k m).dens) := by
  rw [nnratCast_dens, card_map, ← nnratCast_dens_mul_natCast_card s, Subspace.card_line m hk,
    Nat.cast_sub (Nat.pow_le_pow_left k.le_succ m), dens_restrictedParameterWords, div_pow]
  simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_succ]
  field_simp



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.endpointFamily_intersection_dense {k m n : ℕ} (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] {θ : ℝ}
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    (hrestricted : ((restrictedParameterWords k m).dens : ℝ) ≤ 1 / 2)
    (hlines : θ / 2 ≤
      ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    θ / 4 ≤ ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by
  classical
  set s := univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
    ∀ a, V (Fin.castSucc ∘ l a) ∈ A
  calc θ / 4 ≤ (s.dens : ℝ) * (1 - (restrictedParameterWords k m).dens) := by
        nlinarith [(by positivity : (0 : ℝ) ≤ s.dens)]
    _ = ((s.map ⟨lineEndpoint, lineEndpoint_injective⟩).dens : ℝ) :=
        (dens_map_lineEndpoint hk s).symm
    _ ≤ _ := mod_cast dens_le_dens <| map_subset_iff_subset_preimage.2 fun l hl ↦ by
        simpa [s, endpointFamily, replaceLastLetter_lineEndpoint] using hl



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.pullback_inter_endpointFamily_subset_restricted {k m n : ℕ}
    {A : Finset (Fin n → Fin (k + 1))}
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A) :
    pullback V A ∩ IsInsensitive.intersection (endpointFamily A V) ⊆
      restrictedParameterWords k m := by
  intro x hx
  obtain ⟨hxpull, hxinter⟩ := mem_inter.mp hx
  simp only [restrictedParameterWords, Fintype.mem_piFinset, mem_compl, mem_singleton]
  intro c hc
  let p : Combinatorics.Line (Fin (k + 1)) (Fin m) := {
    idxFun := fun i ↦ if x i = Fin.last k then none else some (x i)
    proper := ⟨c, ite_eq_left hc⟩
  }
  have hp_last : p (Fin.last k) = x := by
    funext i
    by_cases hi : x i = Fin.last k <;> simp [p, Combinatorics.Line.coe_apply, hi]
  have hp_cast (i : Fin k) : p i.castSucc = replaceLastLetter i x := by
    funext j
    by_cases hj : x j = Fin.last k <;> simp [p, replaceLastLetter, Combinatorics.Line.coe_apply, hj]
  obtain ⟨a, ha⟩ := hfree (Subspace.composeLine V p)
  apply ha
  rw [Subspace.composeLine_apply]
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
  · rw [hp_cast]
    simpa [endpointFamily] using IsInsensitive.mem_intersection.mp hxinter i
  · rw [hp_last]
    simpa [pullback] using hxpull



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_endpoint_insensitive_intersection {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] {δ : ℝ} (hδ₁ : δ ≤ 1)
    (hm_large : ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k N δ)
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    (hfree : IsLineFree A)
    (hlines : Parameters.θ k N δ / 2 ≤
      ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    ∃ C : Fin k → Finset (Fin m → Fin (k + 1)),
      (∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) ∧
      Parameters.θ k N δ / 4 ≤ ((IsInsensitive.intersection C).dens : ℝ) ∧
      ((pullback V A ∩ IsInsensitive.intersection C).dens : ℝ) ≤
        Parameters.η k N δ := by
  rw [← dens_restrictedParameterWords] at hm_large
  refine ⟨endpointFamily A V, endpointFamily_isInsensitive A V, ?_, ?_⟩
  · refine endpointFamily_intersection_dense (by omega) ?_ hlines
    linarith [Parameters.η_le_δ_div_six k N δ]
  · exact le_trans (mod_cast dens_mono <|
      pullback_inter_endpointFamily_subset_restricted V hfree) hm_large



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.density_complement_bounds {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] {A C : Finset X} {δ η θ : ℝ}
    (hδ₀ : 0 ≤ δ) (hη₀ : 0 ≤ η) (hA : δ - 2 * η ≤ (A.dens : ℝ))
    (hC : θ / 4 ≤ (C.dens : ℝ))
    (hAC : ((A ∩ C).dens : ℝ) ≤ η)
    (hgain : (δ + 6 * η) * (1 - θ / 4) ≤ δ - 3 * η) :
    (δ + 6 * η) * ((Cᶜ).dens : ℝ) ≤ ((A ∩ Cᶜ).dens : ℝ) ∧
      δ - 3 * η ≤ ((A ∩ Cᶜ).dens : ℝ) := by
  have hsplitA : ((A ∩ C).dens : ℝ) + ((A ∩ Cᶜ).dens : ℝ) = (A.dens : ℝ) := by
    norm_cast
    simpa [sdiff_eq_inter_compl] using dens_inter_add_dens_sdiff A C
  have hsplitC : ((Cᶜ).dens : ℝ) + (C.dens : ℝ) = 1 := by
    norm_cast
    simpa [← compl_eq_univ_sdiff] using dens_sdiff_add_dens_eq_dens C.subset_univ
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
    (hgain.trans (by linarith)), by linarith⟩



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Finset X :=
  univ.filter fun x ↦ x ∉ C i ∧ ∀ j < i, x ∈ C j

open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
@[simp]
lemma DensityHalesJewett.mem_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {C : Fin k → Finset X} {i : Fin k} {x : X} :
    x ∈ complPiece C i ↔ x ∉ C i ∧ ∀ j < i, x ∈ C j := by
  simp [complPiece]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
def DensityHalesJewett.complPieceFamily {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Fin k → Finset X :=
  fun j ↦ if j < i then C j else if j = i then (C j)ᶜ else univ


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.complPieceFamily_isInsensitive {k : ℕ} {ι : Type*}
    [Fintype (ι → Fin (k + 1))] [DecidableEq (ι → Fin (k + 1))]
    {C : Fin k → Finset (ι → Fin (k + 1))}
    (hC : ∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) (i j : Fin k) :
    IsInsensitive j.castSucc (Fin.last k) (complPieceFamily C i j) := by
  unfold complPieceFamily
  split_ifs
  · exact hC j
  · exact (hC j).compl
  · simp [IsInsensitive]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.complPieceFamily_intersection {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) :
    IsInsensitive.intersection (complPieceFamily C i) = complPiece C i := by
  ext x
  simp only [IsInsensitive.mem_intersection, mem_complPiece, complPieceFamily]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩, ?_⟩
  rintro ⟨hi, hlt⟩ j
  obtain hj | rfl | hj := lt_trichotomy j i
  · simpa [hj] using hlt j hj
  · simpa
  · simp [hj.not_gt, hj.ne']


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.complPiece_biUnion {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    univ.biUnion (complPiece C) = (IsInsensitive.intersection C)ᶜ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_complPiece, mem_compl,
    IsInsensitive.mem_intersection, not_forall]
  refine ⟨fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩, ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | x ∉ C i} ⟨j, hj⟩
  exact ⟨i, hi, fun j hji ↦ not_not.1 fun hj ↦ hmin j hj hji⟩


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.complPiece_pairwiseDisjoint {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (complPiece C) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro x hxi hxj
  rw [mem_complPiece] at hxi hxj
  obtain hij | hji := hij.lt_or_gt
  · exact hxi.1 (hxj.2 i hij)
  · exact hxj.1 (hxi.2 j hji)


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.sum_dens_inter_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X) :
    ∑ i, ((A ∩ complPiece C i).dens : ℝ) =
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) := by
  rw [← complPiece_biUnion, inter_biUnion,
    dens_biUnion ((complPiece_pairwiseDisjoint C).mono fun _ ↦ inter_subset_right),
    NNRat.cast_sum]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.sum_dens_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    ∑ i, ((complPiece C i).dens : ℝ) = ((IsInsensitive.intersection C)ᶜ.dens : ℝ) := by
  simpa using sum_dens_inter_complPiece univ C



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_le_and_mul_le_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] {a c : ι → ℝ}
    {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hc : ∀ i, 0 ≤ c i) (hac : ∀ i, a i ≤ c i)
    (h : ε * ∑ i, c i + Fintype.card ι * γ ≤ ∑ i, a i) :
    ∃ i, γ ≤ c i ∧ ε * c i ≤ a i := by
  by_contra! hlt
  have hlt' (i : ι) : a i < ε * c i + γ := by
    by_cases hi : γ ≤ c i
    · linarith [hlt i hi]
    · nlinarith [hac i, mul_nonneg hε (hc i)]
  have hsum := sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hlt' i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_dense_complPiece {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset X} {C : Fin k → Finset X}
    (hweighted : (δ + 6 * Parameters.η k N δ) *
        ((IsInsensitive.intersection C)ᶜ.dens : ℝ) ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hlarge : δ - 3 * Parameters.η k N δ ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ)) :
    ∃ i : Fin k,
      Parameters.γ k N δ ≤ ((complPiece C i).dens : ℝ) ∧
      (δ + Parameters.γ k N δ) * ((complPiece C i).dens : ℝ) ≤
        ((A ∩ complPiece C i).dens : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hc : ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) ≤
      ((IsInsensitive.intersection C)ᶜ.dens : ℝ) := mod_cast dens_le_dens inter_subset_right
  have hγ := Parameters.γ_pos hk N hδ₀
  refine exists_le_and_mul_le_of_sum_le (by positivity) hγ.le (fun _ ↦ by positivity)
    (fun _ ↦ mod_cast dens_le_dens inter_subset_right) ?_
  rw [sum_dens_inter_complPiece, sum_dens_complPiece, Fintype.card_fin]
  linarith [Parameters.add_γ_mul_add_mul_γ_le (by omega : 0 < k) N hδ₀ hδ₁
    (c := ((IsInsensitive.intersection C)ᶜ.dens : ℝ))
    (by linarith [Parameters.η_le_δ_div_six k N δ])]


open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_structured_correlation {k : ℕ} (hk : 2 ≤ k)
    {m n : ℕ} (hm : 1 ≤ m)
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k N δ)
    (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ))
    (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      ∃ D : Fin k → Finset (Fin m → Fin (k + 1)),
        (∀ i, IsInsensitive i.castSucc (Fin.last k) (D i)) ∧
        Parameters.γ k N δ ≤ ((IsInsensitive.intersection D).dens : ℝ) ∧
        (δ + Parameters.γ k N δ) * ((IsInsensitive.intersection D).dens : ℝ) ≤
          ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ) := by
  classical
  let : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
    Fintype.ofInjective (fun l ↦ l.idxFun) fun _ _ h ↦ Combinatorics.Line.ext h
  obtain ⟨V, hV⟩ | ⟨V, hV, hlines⟩ := exists_subspace_many_lines hk hm hN hδ₀ hδ₁ hn hA
  · refine ⟨V, fun _ ↦ univ, fun _ ↦ by simp [IsInsensitive], ?_⟩
    have hη := Parameters.η_le_δ_div_six k N δ
    have hγ := Parameters.γ_le_η_sq_div_two k N δ
    rw [(by ext; simp : IsInsensitive.intersection
      (fun _ : Fin k ↦ (univ : Finset (Fin m → Fin (k + 1)))) = univ), dens_univ, inter_univ,
      NNRat.cast_one, mul_one]
    change _ ≤ ((pullback V A).dens : ℝ) at hV
    exact ⟨by nlinarith [Parameters.η_pos k N hδ₀], by linarith⟩
  obtain ⟨C, hC, hCdense, hAC⟩ :=
    exists_endpoint_insensitive_intersection hk hδ₁ hm_large hfree hlines
  obtain ⟨hweighted, hlarge⟩ := density_complement_bounds (A := pullback V A) hδ₀.le
    (Parameters.η_pos k N hδ₀).le hV hCdense hAC (Parameters.mul_one_sub_θ_div_four_le k N hδ₀)
  obtain ⟨i, hi⟩ := exists_dense_complPiece hk hδ₀ hδ₁ hweighted hlarge
  refine ⟨V, complPieceFamily C i, complPieceFamily_isInsensitive hC i, ?_⟩
  rwa [complPieceFamily_intersection]


























open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.Subspace.relativeDensity_compose {α η ζ ι : Type*}
    [Fintype (η → α)] [Fintype (ζ → α)] [DecidableEq (η → α)]
    [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace ζ α η)
    (A : Finset (ι → α)) :
    (relativeDensity (compose V W) A : ℝ) =
      (relativeDensity W (pullback V A) : ℝ) := by
  simp only [relativeDensity, pullback, mem_filter, mem_univ, true_and,
    compose_apply]



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.add_div_two_mul_dens_sdiff_le {X : Type*} [Fintype X] [DecidableEq X] {P C U : Finset X}
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hC : γ ≤ (C.dens : ℝ))
    (hPC : (δ + γ) * (C.dens : ℝ) ≤ ((P ∩ C).dens : ℝ)) (hU : (U.dens : ℝ) ≤ γ ^ 2 / 2) :
    (δ + γ / 2) * ((C \ U).dens : ℝ) ≤ ((P ∩ (C \ U)).dens : ℝ) := by
  have hP : ((P ∩ C).dens : ℝ) ≤ ((P ∩ (C \ U)).dens : ℝ) + (U.dens : ℝ) :=
    mod_cast (dens_le_dens (t := P ∩ (C \ U) ∪ U) fun x ↦ by simp; tauto).trans
      (dens_union_le _ _)
  have hCU : ((C \ U).dens : ℝ) ≤ (C.dens : ℝ) := mod_cast dens_le_dens sdiff_subset
  nlinarith [mul_le_mul_of_nonneg_left hCU (by positivity : 0 ≤ δ + γ / 2),
    mul_le_mul_of_nonneg_left hC hγ]





open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.exists_density_increment_subspace_of_structured_correlation {k d m n : ℕ} {F : ℝ → ℕ}
    (hk : 2 ≤ k) (hF : IsDHJBound k F) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ Parameters.γ k N δ ^ 2 / (4 * (k : ℝ)))
    (hm_tiling : IsInsensitive.intersectionTilingBound k F k d β ≤ m)
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    {D : Fin k → Finset (Fin m → Fin (k + 1))}
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k N δ ≤ ((IsInsensitive.intersection D).dens : ℝ))
    (hcorrelation : (δ + Parameters.γ k N δ) *
        ((IsInsensitive.intersection D).dens : ℝ) ≤
      ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      δ + Parameters.γ k N δ / 2 ≤ (Subspace.relativeDensity W A : ℝ) := by
  classical
  obtain ⟨𝒱, h𝒱, hU⟩ := IsInsensitive.exists_disjoint_subspaces_iInter hF (by omega) le_rfl hd
    hβ₀ hm_tiling (by simpa using hD)
  have hγ₀ := Parameters.γ_pos hk N hδ₀
  replace hU : ((IsInsensitive.uncovered (IsInsensitive.intersection D) 𝒱).dens : ℝ) ≤
      Parameters.γ k N δ ^ 2 / 2 := by
    linarith [(le_div_iff₀ (by exact_mod_cast (by omega : 0 < 4 * k))).1 hβ]
  have hne : (IsInsensitive.intersection D \
      IsInsensitive.uncovered (IsInsensitive.intersection D) 𝒱).Nonempty :=
    sdiff_nonempty.2 fun hsub ↦ (dens_le_dens hsub).not_gt <| mod_cast hU.trans_lt <|
      (by nlinarith [Parameters.γ_le_three_mul_η k N δ, Parameters.η_le_δ_div_six k N δ] :
        Parameters.γ k N δ ^ 2 / 2 < Parameters.γ k N δ).trans_le hDdense
  obtain ⟨W, -, hW⟩ := h𝒱.exists_le_relativeDensity (A := pullback V A) hne
    (add_div_two_mul_dens_sdiff_le hδ₀.le hγ₀.le hDdense hcorrelation hU)
  exact ⟨Subspace.compose V W, by rwa [Subspace.relativeDensity_compose]⟩




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
noncomputable def DensityHalesJewett.workingDimension (k : ℕ) (F : ℝ → ℕ) (d : ℕ) (δ : ℝ) : ℕ :=
  max (max 1 ⌈(k : ℝ) / Parameters.η k (F (δ / 4)) δ⌉₊)
    (IsInsensitive.intersectionTilingBound k F k d
      (Parameters.γ k (F (δ / 4)) δ ^ 2 / (4 * (k : ℝ))))




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
noncomputable def DensityHalesJewett.incrementBound (k : ℕ) (F : ℝ → ℕ) (d : ℕ) (δ : ℝ) : ℕ :=
  manyLinesBound k (F (δ / 4)) (workingDimension k F d δ) δ




open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.density_increment_of_le {k d m n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hd : 1 ≤ d) {δ ρ : ℝ} (hδ₀ : 0 < δ) (hδρ : δ ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hN : IsDHJDimension k (δ / 4) (N + 1)) (hm : 1 ≤ m)
    (hm_large : ⌈(k : ℝ) / Parameters.η k N δ⌉₊ ≤ m)
    (hm_tiling : IsInsensitive.intersectionTilingBound k F k d
      (Parameters.γ k N δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : ρ ≤ (A.dens : ℝ)) (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      ρ + Parameters.γ k N δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  have hρ₀ : 0 < ρ := hδ₀.trans_le hδρ
  have hη := Parameters.η_mono k N hδ₀ hδρ
  have hγ := Parameters.γ_mono k N hδ₀ hδρ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Combinatorics.Line (Fin k) (Fin m)) :=
    ⟨Combinatorics.Line.diagonal (Fin k) (Fin m)⟩
  obtain ⟨V, D, hD, hDdense, hcorrelation⟩ :=
    exists_structured_correlation hk hm (hN.mono (by linarith)) hρ₀ hρ₁
      ((div_add_one_pow_le (by omega) (Parameters.η_pos k N hδ₀) hm_large).trans hη)
      ((Subspace.variableCutFibersBound_mono (by omega) le_rfl
        (by positivity [Parameters.η_pos k N hδ₀])
        (by gcongr; positivity [Parameters.η_pos k N hδ₀])).trans hn) hA hfree
  obtain ⟨W, hW⟩ :=
    exists_density_increment_subspace_of_structured_correlation hk hF hd hρ₀ hρ₁
      (by positivity [Parameters.γ_pos hk N hδ₀, (by omega : 0 < k)])
      (by gcongr; positivity [Parameters.γ_pos hk N hδ₀]) hm_tiling hD hDdense hcorrelation
  exact ⟨W, by linarith⟩



open Finset in
open Combinatorics in
open scoped BigOperators in
open DensityHalesJewett in
variable {N : ℕ} in
lemma DensityHalesJewett.density_increment {k : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {d : ℕ} (hd : 1 ≤ d) {δ ρ : ℝ} (hδ₀ : 0 < δ) (hδρ : δ ≤ ρ) (hρ₁ : ρ ≤ 1)
    {n : ℕ} (hn : incrementBound k F d δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : ρ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
        ρ + Parameters.γ k (F (δ / 4)) δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  by_cases hfree : IsLineFree A
  · exact Or.inr <|
      density_increment_of_le hk hF hd hδ₀ hδρ hρ₁
        (hF (δ / 4) (by linarith) _ (Nat.le_succ _))
        ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) hn hA hfree
  · exact Or.inl (by simpa [IsLineFree] using hfree)





































open Finset in
open Combinatorics in
open DensityHalesJewett in
def DensityHalesJewett.binarySupport {ι : Type*} [Fintype ι] (w : ι → Fin 2) : Finset ι :=
  univ.filter fun i ↦ w i = 1

open Finset in
open Combinatorics in
open DensityHalesJewett in
@[simp]
lemma DensityHalesJewett.mem_binarySupport {ι : Type*} [Fintype ι] {w : ι → Fin 2} {i : ι} :
    i ∈ binarySupport w ↔ w i = 1 := by
  simp [binarySupport]



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.binary_line_iff_ssubset {ι : Type*} [Fintype ι] (x y : ι → Fin 2) :
    (∃ l : Combinatorics.Line (Fin 2) ι, l 0 = x ∧ l 1 = y) ↔
      binarySupport x ⊂ binarySupport y := by
  constructor
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨i, hi⟩ := l.proper
    refine (ssubset_iff_of_subset ?_).2 ⟨i, by simp [hi], by simp [hi]⟩
    intro j hj
    cases hj' : l.idxFun j <;> simp_all
  · intro h
    obtain ⟨i, hiy, hix⟩ := exists_of_ssubset h
    rw [mem_binarySupport] at hiy hix
    have hsub (j : ι) (hj : x j = 1) : y j = 1 := by simpa using h.1 (mem_binarySupport.2 hj)
    clear h
    refine ⟨⟨fun j ↦ if x j = y j then some (x j) else none, i, by grind⟩, ?_, ?_⟩ <;>
      funext j <;> grind [Combinatorics.Line.coe_apply]


open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.binarySupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (binarySupport : (ι → Fin 2) → Finset ι) := by
  intro x y hxy
  funext i
  have hi : x i = 1 ↔ y i = 1 := by simpa using Finset.ext_iff.mp hxy i
  grind


open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.centralBinom_ratio_sq_mul_le (m : ℕ) :
    ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 * (3 * m + 1) ≤ 1 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
      have hrec : ((m + 1 : ℕ) : ℝ) * Nat.centralBinom (m + 1) =
          2 * (2 * m + 1) * Nat.centralBinom m := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hratio : (Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1) =
          ((Nat.centralBinom m : ℝ) / 4 ^ m) *
            ((2 * m + 1 : ℝ) / (2 * (m + 1))) := by
        rw [pow_succ]
        field_simp
        push_cast at hrec ⊢
        linear_combination 2 * hrec
      rw [hratio, mul_pow, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ih
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos (by positivity))).mpr
      push_cast
      ring_nf
      nlinarith



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.centralBinom_ratio_le_inv_sqrt (m : ℕ) :
    (Nat.centralBinom m : ℝ) / 4 ^ m ≤ (√(3 * m + 1))⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  simpa [one_pow] using centralBinom_ratio_sq_mul_le m



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.two_pow_two_mul (m : ℕ) : (2 : ℝ) ^ (2 * m) = 4 ^ m := by
  rw [pow_mul]
  norm_num



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.middleBinomial_ratio_le_central (n : ℕ) :
    (n.choose (n / 2) : ℝ) / 2 ^ n ≤
      (Nat.centralBinom (n / 2) : ℝ) / 4 ^ (n / 2) := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst n
    rw [Nat.mul_div_cancel_left m two_pos, Nat.centralBinom, two_pow_two_mul]
  · subst n
    rw [(by omega : (2 * m + 1) / 2 = m), Nat.centralBinom]
    cases m with
    | zero => norm_num
    | succ m =>
      have hchoose : (2 * (m + 1) + 1).choose (m + 1) ≤
          2 * Nat.centralBinom (m + 1) := by
        rw [Nat.choose_succ_left (2 * (m + 1)) (m + 1) (by grind)]
        simpa [Nat.add_sub_cancel, two_mul] using
          add_le_add (Nat.choose_le_centralBinom m (m + 1))
            (Nat.choose_le_centralBinom (m + 1) (m + 1))
      rw [pow_succ, two_pow_two_mul, mul_comm (4 ^ (m + 1) : ℝ) 2]
      apply le_trans (b := (2 * Nat.centralBinom (m + 1) : ℝ) /
        (2 * 4 ^ (m + 1)))
      · exact (div_le_div_iff_of_pos_right
          (by positivity : (0 : ℝ) < 2 * 4 ^ (m + 1))).mpr <| by
            exact_mod_cast hchoose
      · field_simp
        rfl



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.middleBinomial_lt {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 * ⌈1 / δ ^ 2⌉₊ ≤ n) :
    (n.choose (n / 2) : ℝ) < δ * 2 ^ n := by
  have hMn : ⌈1 / δ ^ 2⌉₊ ≤ n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by grind)
  have hsq : 1 / δ ^ 2 < 3 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have hceil : 1 / δ ^ 2 ≤ ((n / 2 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hMn)
    linarith [(Nat.cast_nonneg (n / 2) : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ))]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
  apply (middleBinomial_ratio_le_central n).trans_lt
  apply (centralBinom_ratio_le_inv_sqrt (n / 2)).trans_lt
  rw [inv_lt_comm₀ (Real.sqrt_pos.2 (by positivity)) hδ]
  apply Real.lt_sqrt_of_sq_lt
  rwa [inv_pow, ← one_div]


open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.exists_line_of_binary_density {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 * ⌈1 / δ ^ 2⌉₊ ≤ n)
    {A : Finset (Fin n → Fin 2)} (hA : δ * (2 : ℝ) ^ n ≤ #A) :
    ∃ l : Combinatorics.Line (Fin 2) (Fin n), ∀ a, l a ∈ A := by
  by_contra hline
  have hB : IsAntichain (· ⊆ ·) (A.image binarySupport : Set (Finset (Fin n))) := by
    intro s hs t ht hst hsub
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    obtain ⟨l, rfl, rfl⟩ :=
      (binary_line_iff_ssubset x y).2 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hst⟩)
    exact hline ⟨l, Fin.forall_fin_two.2 ⟨hx, hy⟩⟩
  have hcard : #A ≤ n.choose (n / 2) := by
    rw [← card_image_of_injective A binarySupport_injective]
    simpa using hB.sperner
  exact (not_lt_of_ge (hA.trans <| by exact_mod_cast hcard)) (middleBinomial_lt hδ hn)


open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.isDHJBound_two : IsDHJBound 2 fun δ ↦ 2 * ⌈1 / δ ^ 2⌉₊ :=
  fun δ hδ n hn A hA ↦ exists_line_of_binary_density hδ hn (by exact_mod_cast hA)


open Finset in
open Combinatorics in
open DensityHalesJewett in
def DensityHalesJewett.prefixCoordinateSubspace {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) : Combinatorics.Subspace (Fin m) α (Fin n) where
  idxFun i := ((Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm i).elim Sum.inr (Sum.inl ∘ y)
  proper e := ⟨Subspace.cutEquiv (Nat.add_sub_of_le hmn) (Sum.inl e), by simp⟩

open Finset in
open Combinatorics in
open DensityHalesJewett in
@[simp]
lemma DensityHalesJewett.prefixCoordinateSubspace_apply {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) (x : Fin m → α) :
    prefixCoordinateSubspace hmn y x =
      Sum.elim x y ∘ (Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm := by
  funext i
  cases h : (Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm i <;>
    simp [prefixCoordinateSubspace, Combinatorics.Subspace.coe_apply, h]



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.exists_density_preserving_subspace_of_le {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      (A.dens : ℝ) ≤ (Subspace.relativeDensity V A : ℝ) := by
  let e := (Equiv.sumComm _ _).trans (Subspace.cutEquiv (Nat.add_sub_of_le hmn))
  obtain ⟨y, -, hy⟩ := exists_le_of_le_expect
    (f := fun y ↦ ((fiber (Subspace.splitWords e A) y).dens : ℝ)) univ_nonempty
    (by rw [average_density_fiber, Subspace.dens_splitWords])
  refine ⟨prefixCoordinateSubspace hmn y, hy.trans_eq ?_⟩
  congr 2
  ext x
  simp [e, ← Function.comp_assoc, Sum.elim_swap]




open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.density_increment_chain_step {k R n j : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ → ℕ} (hd : ∀ t, t ≤ R → 1 ≤ d t)
    (hstep : ∀ t, t < R → incrementBound k F (d (t + 1)) δ ≤ d t)
    (hj : j < R) {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n)}
    (hV : δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
      (Subspace.relativeDensity V A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ W : Combinatorics.Subspace (Fin (d (j + 1))) (Fin (k + 1)) (Fin n),
        δ + ((j + 1 : ℕ) : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
          (Subspace.relativeDensity W A : ℝ) := by
  have hγ := Parameters.γ_pos hk (F (δ / 4)) hδ
  have hδρ : δ ≤ δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) :=
    le_add_of_nonneg_right (by positivity)
  obtain ⟨l, hl⟩ | ⟨U, hU⟩ := density_increment hk hF
    (hd (j + 1) (Nat.succ_le_of_lt hj)) hδ hδρ
    (hV.trans (by exact_mod_cast dens_le_one (s := pullback V A))) (hstep j hj)
    (A := pullback V A) (by simpa [Subspace.relativeDensity, pullback] using hV)
  · left
    use Subspace.mapLine V l
    intro a
    simpa [Subspace.mapLine_apply, pullback] using hl a
  · right
    use Subspace.compose V U
    rw [Subspace.relativeDensity_compose]
    push_cast
    linarith



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.line_or_density_increment_chain {k R n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ → ℕ} (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R → incrementBound k F (d (j + 1)) δ ≤ d j)
    {A : Finset (Fin n → Fin (k + 1))}
    {V₀ : Combinatorics.Subspace (Fin (d 0)) (Fin (k + 1)) (Fin n)}
    (hV₀ : δ ≤ (Subspace.relativeDensity V₀ A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin (d R)) (Fin (k + 1)) (Fin n),
        δ + (R : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
          (Subspace.relativeDensity V A : ℝ) := by
  suffices ∀ j, j ≤ R →
      (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
        ∃ V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n),
          δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
            (Subspace.relativeDensity V A : ℝ) by
    exact this R le_rfl
  intro j hj
  induction j with
  | zero =>
      right
      exact ⟨V₀, by simpa using hV₀⟩
  | succ j ih =>
      obtain hline | ⟨V, hV⟩ := ih (Nat.le_of_succ_le hj)
      · left
        exact hline
      · exact density_increment_chain_step hk hF hδ hd hstep (Nat.lt_of_succ_le hj) hV







open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.line_or_iterated_density_le_one {k R n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℕ}
    (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R → incrementBound k F (d (j + 1)) δ ≤ d j)
    (hn : d 0 ≤ n) {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      δ + (R : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤ 1 := by
  obtain ⟨V₀, hV₀⟩ := exists_density_preserving_subspace_of_le hn A
  obtain hline | ⟨V, hV⟩ := line_or_density_increment_chain hk hF hδ hd hstep (hA.trans hV₀)
  · left
    exact hline
  · right
    exact hV.trans (mod_cast dens_le_one (s := pullback V A))


open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.one_le_iterate_max_one (f : ℕ → ℕ) (t : ℕ) : 1 ≤ (fun d ↦ max 1 (f d))^[t] 1 := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact le_max_left _ _



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.le_iterate_max_one_sub (f : ℕ → ℕ) {R j : ℕ} (hj : j < R) :
    f ((fun d ↦ max 1 (f d))^[R - (j + 1)] 1) ≤ (fun d ↦ max 1 (f d))^[R - j] 1 := by
  rw [(by omega : R - j = R - (j + 1) + 1), Function.iterate_succ_apply']
  exact le_max_right _ _




open Finset in
open Combinatorics in
open DensityHalesJewett in
noncomputable def DensityHalesJewett.stepBound (k : ℕ) (F : ℝ → ℕ) (δ : ℝ) : ℕ :=
  (fun d ↦ max 1 (incrementBound k F d δ))^[⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1] 1



open Finset in
open Combinatorics in
open DensityHalesJewett in
lemma DensityHalesJewett.IsDHJBound.step {k : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F) :
    IsDHJBound (k + 1) (stepBound k F) := by
  intro δ hδ n hn A hA
  let R := ⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1
  refine (line_or_iterated_density_le_one hk hF hδ (R := R)
    (d := fun j ↦ (fun d ↦ max 1 (incrementBound k F d δ))^[R - j] 1)
    (fun _ _ ↦ one_le_iterate_max_one _ _)
    (fun _ ↦ le_iterate_max_one_sub (fun d ↦ incrementBound k F d δ)) hn
    (Subspace.density_le_of_card_le (Nat.zero_lt_succ k) (mod_cast hA))).resolve_right ?_
  intro h
  have hγ := Parameters.γ_pos hk (F (δ / 4)) hδ
  have hceil := (div_le_iff₀ hγ).1 (Nat.le_ceil (2 / Parameters.γ k (F (δ / 4)) δ))
  simp only [R, Nat.cast_add_one] at h
  nlinarith

































open Combinatorics in
lemma Combinatorics.pow_le_two_pow_ack_three {b x : ℕ} (hx : b ≤ x) : b ^ x ≤ 2 ^ ack 3 x := by
  apply (Nat.pow_le_pow_left (hx.trans Nat.lt_two_pow_self.le) x).trans
  rw [← pow_mul, ← sq]
  apply Nat.pow_le_pow_right two_pos
  exact (Nat.pow_le_pow_left (by grind [ack_zero]) 2).trans (ack_add_one_sq_lt_ack_add_three 0 x)

open Combinatorics in
lemma Combinatorics.add_pow_le_ack_three {b x : ℕ} (hx : b ≤ x) : x + b ^ x ≤ ack 3 (ack 3 x) := by
  grind [pow_le_two_pow_ack_three hx, ack_three (ack 3 x), Nat.lt_two_pow_self (n := ack 3 x),
    lt_ack_right 3 x]

open Combinatorics in
lemma Combinatorics.add_pow_pow_le_ack_four {b m : ℕ} (hb : 2 ≤ b) (hm : b ≤ ack 4 m) :
    ack 4 m + b ^ b ^ ack 4 m ≤ ack 4 (m + 4) := by
  rw [ack_succ_succ, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  apply (ack_mono_right 3 (ack_mono_right 3 (add_pow_le_ack_three hm))).trans'
  apply (add_pow_le_ack_three (b := b) (x := ack 4 m + b ^ ack 4 m) (by grind)).trans'
  gcongr ?_ + b ^ ?_ <;> grind


open Combinatorics in
open Combinatorics.Subspace in
lemma Combinatorics.Subspace.insensitiveBound_pow_add_le_ack (k r i j : ℕ) :
    insensitiveBound k i (r ^ k ^ j) + j + i ≤ ack 4 (5 * i + j + k + r + 2) := by
  induction i generalizing j with
  | zero => grind [insensitiveBound, lt_ack_right 4 (5 * 0 + j + k + r + 2)]
  | succ i ih =>
    rw [insensitiveBound, ← pow_mul r, ← pow_succ, ← pow_mul, ← pow_add,
      (by grind : 5 * (i + 1) + j + k + r + 2 = 5 * i + (j + 1) + k + r + 2 + 4)]
    have h : r ^ k ^ (j + insensitiveBound k i (r ^ k ^ (j + 1))) ≤
        (k + r + 2) ^ (k + r + 2) ^ ack 4 (5 * i + (j + 1) + k + r + 2) := by
      gcongr <;> grind
    grind [add_pow_pow_le_ack_four (b := k + r + 2) (m := 5 * i + (j + 1) + k + r + 2) (by grind)
      (by grind [lt_ack_right 4 (5 * i + (j + 1) + k + r + 2)])]



open Combinatorics in
open Combinatorics.Subspace in
theorem Combinatorics.Subspace.insensitiveBound_le_ack (k n r : ℕ) :
    insensitiveBound k n r ≤ ack 4 (5 * n + k + r + 2) := by
  grind [insensitiveBound_pow_add_le_ack k r n 0]



open Combinatorics in
open Combinatorics.Line in
lemma Combinatorics.Line.shelahBound_succ_le_ack (j r : ℕ) : shelahBound (j + 1) r ≤ ack 5 (2 * j + r) := by
  induction j with
  | zero => grind [shelahBound, ack_pos 5 r]
  | succ j ih =>
    rw [shelahBound, (by grind : 2 * (j + 1) + r = 2 * j + r + 1 + 1), ack_succ_succ,
      ack_succ_succ]
    apply (Subspace.insensitiveBound_le_ack _ _ _).trans
    apply ack_mono_right 4
    grind [add_lt_ack 5 (2 * j + r), ack_three (ack 5 (2 * j + r)),
      Nat.lt_two_pow_self (n := ack 5 (2 * j + r)),
      ack_le_ack (by grind : 3 ≤ 4) (le_refl (ack 5 (2 * j + r)))]


open Combinatorics in
open Combinatorics.Line in
theorem Combinatorics.Line.shelahBound_lt_ack (k r : ℕ) : shelahBound k r < ack 5 (2 * k + r) := by
  rcases k with _ | j
  · grind [shelahBound, one_lt_ack_succ_left 4 r]
  · exact (shelahBound_succ_le_ack j r).trans_lt (ack_strictMono_right 5 (by grind))





open Combinatorics in
open Combinatorics.Line in
variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι] in
theorem Combinatorics.Line.exists_mono_of_ack_le [Nonempty α]
    (h : ack 5 (2 * Fintype.card α + Fintype.card κ) ≤ Fintype.card ι) (C : (ι → α) → κ) :
    ∃ l : Line α ι, l.IsMono C :=
  exists_mono_of_shelahBound_le ((shelahBound_lt_ack _ _).le.trans h) C



















































open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.add_le_ack (a b : ℕ) : a + b ≤ ack 2 (max a b) := by
  rw [ack_two]
  omega

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.sq_add_three_le (m : ℕ) : m * m + 3 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    nlinarith

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.mul_le_ack (a b : ℕ) : a * b ≤ ack 3 (max a b) := by
  rw [ack_three]
  have h := sq_add_three_le (max a b)
  have h' : a * b ≤ max a b * max a b := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  omega

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.two_pow_le_ack (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  have : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  omega

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.pow_le_ack (a b : ℕ) : a ^ b ≤ ack 5 (max a b) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ ack 3 (a * b) := two_pow_le_ack _
    _ ≤ ack 3 (ack 3 (max a b)) := ack_mono_right _ (mul_le_ack a b)
    _ ≤ ack 5 (max a b) := (ack_ack_lt_ack_max_add_two 3 3 _).le

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.ack_four_one : ack 4 1 = 65533 := by
  have h1 : ack 4 1 = ack 3 (ack 4 0) := ack_succ_succ 3 0
  have h2 : ack 4 0 = ack 3 1 := ack_succ_zero 3
  rw [h1, h2, ack_three, ack_three]
  norm_num

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.add_le_ack_four {c s : ℕ} (hc : c ≤ 65532) (hs : 1 ≤ s) : c + s ≤ ack 4 s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have h := (ack_strictMono_right 4).add_le_nat t 1
  rw [ack_four_one] at h
  omega

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.ack_add_le {M c s : ℕ} (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack (M + 1) (c + s) ≤ ack (M + 3) s :=
  calc ack (M + 1) (c + s) ≤ ack (M + 1) (ack (M + 2) s) :=
        ack_mono_right _ ((add_le_ack_four hc hs).trans (ack_mono_left s (by omega)))
    _ = ack (M + 2) (s + 1) := (ack_succ_succ (M + 1) s).symm
    _ ≤ ack (M + 3) s := ack_succ_right_le_ack_succ_left (M + 2) s

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.ack_ack_add_le {M c s : ℕ} (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack (M + 3) (ack (M + 1) (c + s)) ≤ ack (M + 4) s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  calc ack (M + 3) (ack (M + 1) (c + (t + 1))) ≤ ack (M + 3) (ack (M + 3) (t + 1)) :=
        ack_mono_right _ (ack_add_le hM hc hs)
    _ ≤ ack (M + 3) (ack (M + 4) t) :=
        ack_mono_right _ (ack_succ_right_le_ack_succ_left (M + 3) t)
    _ = ack (M + 4) (t + 1) := (ack_succ_succ (M + 3) t).symm

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.le_iterate_ack (M c s : ℕ) : s ≤ (ack M)^[c] s := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_ack_right _ _).le

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.iterate_ack_le (M t x : ℕ) : (ack M)^[t] x ≤ ack (M + 1) (t + x) := by
  induction t with
  | zero => simpa using (lt_ack_right _ _).le
  | succ t ih =>
    rw [Function.iterate_succ_apply', (by omega : t + 1 + x = t + x + 1), ack_succ_succ]
    exact ack_mono_right _ ih

open Combinatorics Finset in
open DensityHalesJewett in
lemma DensityHalesJewett.iterate_add_le {f : ℕ → ℕ} (hf : StrictMono f) (t y q : ℕ) :
    f^[t] y + q ≤ f^[t] (y + q) := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine (ih (f y)).trans ((hf.iterate t).monotone ?_)
    simpa [add_comm] using hf.add_le_nat q y


open Combinatorics Finset in
open DensityHalesJewett in
def DensityHalesJewett.AckBounded (M s c x : ℕ) : Prop := x ≤ (ack M)^[c] s



open Combinatorics Finset in
open DensityHalesJewett in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.of_le (h : x ≤ s) : AckBounded M s 0 x := h

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.num (hM : 5 ≤ M) (x : ℕ) (h : x ≤ 65533 := by norm_num) : AckBounded M s 1 x := by
  change x ≤ ack M s
  exact (h.trans_eq ack_four_one.symm).trans
    ((ack_succ_zero 4).symm.le.trans (ack_le_ack hM (Nat.zero_le s)))

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.mono (h : AckBounded M s c x) (hc : c ≤ c') : AckBounded M s c' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [AckBounded, add_comm, Function.iterate_add_apply]
  exact h.trans (le_iterate_ack M d _)

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.le (h : AckBounded M s c y) (hxy : x ≤ y) : AckBounded M s c x := hxy.trans h

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.size (h : AckBounded M s c x) (hs : s ≤ s') : AckBounded M s' c x :=
  h.trans ((ack_mono_right M).iterate c hs)

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.lift (h : AckBounded M s c x) (hM : M ≤ M') : AckBounded M' s c x :=
  h.trans (Monotone.iterate_le_of_le (ack_mono_right M) (fun y ↦ ack_mono_left y hM) c s)

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.join (hx : AckBounded M s c x) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c') (max x y) :=
  max_le (hx.mono (le_max_left _ _)) (hy.mono (le_max_right _ _))

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.comp (hx : AckBounded M s c x) (hg : g ≤ M) (hy : y ≤ ack g x) :
    AckBounded M s (c + 1) y := by
  rw [AckBounded, Function.iterate_succ_apply']
  exact hy.trans (ack_le_ack hg hx)

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.trans (hx : AckBounded M s c x) (hy : AckBounded M x c' y) :
    AckBounded M s (c' + c) y := by
  rw [AckBounded, Function.iterate_add_apply]
  exact le_trans hy ((ack_mono_right M).iterate c' hx)

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.add (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x + y) :=
  (hx.join hy).comp (by omega) (add_le_ack x y)

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.mul (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x * y) :=
  (hx.join hy).comp (by omega) (mul_le_ack x y)

open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.pow (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x ^ y) :=
  (hx.join hy).comp hM (pow_le_ack x y)


open Combinatorics Finset in
open DensityHalesJewett in
open DensityHalesJewett.AckBounded in
variable {M M' s s' c c' x y g : ℕ} in
lemma DensityHalesJewett.AckBounded.le_ack (h : AckBounded M s c x) (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    x ≤ ack (M + 3) s :=
  (le_trans h (iterate_ack_le M c s)).trans (ack_add_le hM hc hs)




open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.iterate_le_ack {f : ℕ → ℕ} {M σ c : ℕ} (hf : ∀ x, AckBounded M (max σ x) c (f x))
    (t x₀ : ℕ) : f^[t] x₀ ≤ ack (M + 1) (c * t + max σ x₀) := by
  refine le_trans ?_ (iterate_ack_le M _ _)
  induction t with
  | zero => exact le_max_right σ x₀
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, add_comm (c * t) c,
      Function.iterate_add_apply]
    exact le_trans (hf _) ((ack_mono_right M).iterate c
      (max_le ((le_max_left σ x₀).trans (le_iterate_ack M _ _)) ih))



open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.ackBounded_translatedCubeBound {s c n : ℕ} (hc : c ≤ s) (hn : n ≤ s) :
    AckBounded 5 s 7 (FiniteUnions.translatedCubeBound c n) := by
  have h1 : AckBounded 5 s _ (n + 1) := (of_le hn).add le_rfl (num le_rfl 1)
  have h2 : AckBounded 5 s _ (2 * 2 ^ (n + 1) + c) :=
    ((num le_rfl 2).mul le_rfl ((num le_rfl 2).pow le_rfl h1)).add le_rfl (of_le hc)
  exact ((h2.comp le_rfl (Line.shelahBound_lt_ack _ _).le).mul le_rfl h1).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.minCanonicalBound_eq (c t : ℕ) :
    FiniteUnions.minCanonicalBound c t = (FiniteUnions.translatedCubeBound c)^[t] 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [FiniteUnions.minCanonicalBound, ih, Function.iterate_succ_apply']

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.minCanonicalBound_le {s c : ℕ} (hc : c ≤ s) (t : ℕ) :
    FiniteUnions.minCanonicalBound c t ≤ ack 6 (7 * t + s) := by
  rw [minCanonicalBound_eq]
  simpa using iterate_le_ack (f := FiniteUnions.translatedCubeBound c) (σ := s)
    (fun x ↦ ackBounded_translatedCubeBound (hc.trans (le_max_left _ _)) (le_max_right _ _)) t 0

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.ackBounded_monochromaticUnionsBound {s c m : ℕ} (hc : c ≤ s) (hm : m ≤ s) :
    AckBounded 6 s 5 (FiniteUnions.monochromaticUnionsBound c m) := by
  obtain _ | m := m
  · exact of_le (Nat.zero_le s) |>.mono (Nat.zero_le 5)
  have h6 : 5 ≤ 6 := by norm_num
  have ht : AckBounded 6 s _ (7 * (m * c + 1) + s) :=
    ((num h6 7).mul h6 (((of_le ((Nat.le_succ m).trans hm)).mul h6 (of_le hc)).add h6
      (num h6 1))).add h6 (of_le le_rfl)
  exact (ht.comp le_rfl (minCanonicalBound_le hc _)).mono (by grind)


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.ackBounded_canonizationStep {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ)
    (hp : p ≤ σ) (B s : ℕ) :
    AckBounded 5 (max σ (max B s)) 7 (B + Line.shelahBound k (c ^ (k + 1) ^ (p + B + s))) := by
  have hσ : σ ≤ max σ (max B s) := le_max_left _ _
  have hB : AckBounded 5 (max σ (max B s)) 0 B := of_le ((le_max_left _ _).trans (le_max_right _ _))
  have harg : AckBounded 5 (max σ (max B s)) _ (2 * k + c ^ (k + 1) ^ (p + B + s)) :=
    ((num le_rfl 2).mul le_rfl (of_le ((Nat.le_succ k).trans (hk.trans hσ)))).add le_rfl
      ((of_le (hc.trans hσ)).pow le_rfl ((of_le (hk.trans hσ)).pow le_rfl
        (((of_le (hp.trans hσ)).add le_rfl hB).add le_rfl
          (of_le ((le_max_right _ _).trans (le_max_right _ _))))))
  exact (hB.add le_rfl (harg.comp le_rfl (Line.shelahBound_lt_ack _ _).le)).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.canonizationBound_le_iterate {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ)
    (hp : p ≤ σ) (ℓ s : ℕ) : Canonization.bound k c ℓ p s ≤ (ack 5)^[7 * ℓ] (σ + s + ℓ) := by
  induction ℓ generalizing s with
  | zero => simp [Canonization.bound]
  | succ ℓ ih =>
    rw [Canonization.bound, Nat.mul_succ, add_comm (7 * ℓ) 7, Function.iterate_add_apply,
      (by omega : σ + s + (ℓ + 1) = σ + (s + 1) + ℓ)]
    refine le_trans (ackBounded_canonizationStep hk hc hp _ s)
      ((ack_mono_right 5).iterate 7 (max_le ?_ (max_le (ih _) ?_)))
    · exact (by omega : σ ≤ σ + (s + 1) + ℓ).trans (le_iterate_ack _ _ _)
    · exact (by omega : s ≤ σ + (s + 1) + ℓ).trans (le_iterate_ack _ _ _)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.canonizationBound_le {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ) (hp : p ≤ σ)
    (ℓ s : ℕ) : Canonization.bound k c ℓ p s ≤ ack 6 (8 * ℓ + σ + s) :=
  (canonizationBound_le_iterate hk hc hp ℓ s).trans
    ((iterate_ack_le 5 _ _).trans (ack_mono_right 6 (by omega)))


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.ackBounded_grahamRothschildBound {s k r m : ℕ} (hk : k + 1 ≤ s) (hr : r ≤ s)
    (hm : m ≤ s) : AckBounded 6 s 8 (GrahamRothschild.bound k r m) := by
  have h6 : 5 ≤ 6 := by norm_num
  have harg : AckBounded 6 s _ (8 * FiniteUnions.monochromaticUnionsBound r m + s) :=
    ((num h6 8).mul h6 (ackBounded_monochromaticUnionsBound hr hm)).add h6 (of_le le_rfl)
  exact (harg.comp le_rfl (canonizationBound_le hk hr (Nat.zero_le _) _ 0)).mono (by grind)





open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_mul_le {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 1 / a ≤ A)
    (hB : 1 / b ≤ B) : 1 / (a * b) ≤ A * B := by
  rw [← one_div_mul_one_div]
  exact mul_le_mul hA hB (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / a).trans hA)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_div_le {a c A : ℝ} (hc : 0 ≤ c) (hA : 1 / a ≤ A) :
    1 / (a / c) ≤ c * A := by
  rw [one_div_div, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hA hc

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_sq_le {a A : ℝ} (ha : 0 < a) (hA : 1 / a ≤ A) : 1 / a ^ 2 ≤ A ^ 2 := by
  rw [← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) hA 2

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_min_le {a b E : ℝ} (ha : 1 / a ≤ E) (hb : 1 / b ≤ E) : 1 / min a b ≤ E := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.floor_div_le {a E : ℕ} {ε : ℝ} (hE : 1 / ε ≤ E) : ⌊(a : ℝ) / ε⌋₊ ≤ a * E := by
  refine Nat.floor_le_of_le ?_
  rw [div_eq_mul_one_div, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_half_le (hn : 1 / δ ≤ n) : 1 / (δ / 2) ≤ ((2 * n : ℕ) : ℝ) := by
  exact_mod_cast one_div_div_le zero_le_two hn

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_quarter_le (hn : 1 / δ ≤ n) : 1 / (δ / 4) ≤ ((4 * n : ℕ) : ℝ) := by
  exact_mod_cast one_div_div_le zero_le_four hn


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.variableCutFibersBound_le {a d E : ℕ} {ε : ℝ} (hE : 1 / ε ≤ E) :
    Subspace.variableCutFibersBound a d ε ≤ d * (a ^ d * E + 1 + 1) + 1 := by
  have h : ⌊(a : ℝ) ^ d / ε⌋₊ ≤ a ^ d * E := by exact_mod_cast floor_div_le (a := a ^ d) hE
  unfold Subspace.variableCutFibersBound
  gcongr


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
def DensityHalesJewett.invθBound (k N n : ℕ) : ℕ := 4 * n * (k + 1) ^ (N + 1)


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
def DensityHalesJewett.invηBound (k N n : ℕ) : ℕ := 48 * n * invθBound k N n + 4 * invθBound k N n + 6 * n


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
def DensityHalesJewett.invγBound (k N n : ℕ) : ℕ :=
  k * n * invηBound k N n ^ 2 + 2 * invηBound k N n ^ 2 + invηBound k N n

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_θ_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.θ k N δ ≤ invθBound k N n := by
  have hden : (((k + 1) ^ (N + 1) - k ^ (N + 1) : ℕ) : ℝ) ≤ (k + 1) ^ (N + 1) := by
    exact_mod_cast Nat.sub_le _ _
  have hnδ : 1 ≤ n * δ := by rwa [div_le_iff₀ hδ] at hn
  rw [Parameters.θ, one_div_div, invθBound, div_div_eq_mul_div, div_le_iff₀ hδ]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hnδ (by positivity : (0 : ℝ) ≤ 4 * (k + 1) ^ (N + 1))]

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.max_max_le_add_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    max x (max y z) ≤ x + y + z := by
  refine max_le ?_ (max_le ?_ ?_) <;> linarith

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_η_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.η k N δ ≤ invηBound k N n := by
  have hθ := one_div_θ_le (k := k) (N := N) hδ hn
  calc 1 / Parameters.η k N δ
      ≤ max (48 * ((n : ℝ) * invθBound k N n)) (max (4 * (invθBound k N n : ℝ)) (6 * n)) :=
        one_div_min_le (le_max_of_le_left (one_div_div_le (by norm_num)
          (one_div_mul_le hδ (Parameters.θ_pos k N hδ) hn hθ)))
          (one_div_min_le (le_max_of_le_right (le_max_of_le_left (one_div_div_le (by norm_num) hθ)))
            (le_max_of_le_right (le_max_of_le_right (one_div_div_le (by norm_num) hn))))
    _ ≤ 48 * ((n : ℝ) * invθBound k N n) + 4 * (invθBound k N n : ℝ) + 6 * n :=
        max_max_le_add_add (by positivity) (by positivity) (by positivity)
    _ = invηBound k N n := by
        unfold invηBound
        push_cast
        ring

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_γ_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.γ k N δ ≤ invγBound k N n := by
  have hη := one_div_η_le (k := k) (N := N) hδ hn
  have hη₀ := Parameters.η_pos k N hδ
  calc 1 / Parameters.γ k N δ
      ≤ max ((k : ℝ) * (n * (invηBound k N n : ℝ) ^ 2))
          (max (2 * (invηBound k N n : ℝ) ^ 2) (1 / 3 * invηBound k N n)) :=
        one_div_min_le (le_max_of_le_left (one_div_div_le k.cast_nonneg
          (one_div_mul_le hδ (by positivity) hn (one_div_sq_le hη₀ hη))))
          (one_div_min_le (le_max_of_le_right (le_max_of_le_left
            (one_div_div_le zero_le_two (one_div_sq_le hη₀ hη))))
            (le_max_of_le_right (le_max_of_le_right
              (one_div_mul_le (by norm_num) hη₀ (le_refl (1 / 3 : ℝ)) hη))))
    _ ≤ (k : ℝ) * (n * (invηBound k N n : ℝ) ^ 2) + 2 * (invηBound k N n : ℝ) ^ 2 +
          1 / 3 * invηBound k N n :=
        max_max_le_add_add (by positivity) (by positivity) (by positivity)
    _ ≤ invγBound k N n := by
        unfold invγBound
        push_cast
        linarith [(by positivity : (0 : ℝ) ≤ invηBound k N n)]


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k N n : ℕ} {δ : ℝ} in
lemma DensityHalesJewett.one_div_nested_le {q : ℕ} (hδ : 0 < δ) (hn : 1 / δ ≤ n) (hq : 1 ≤ q) :
    0 < δ / (2 * (((k + 1) ^ q - k ^ q : ℕ) : ℝ)) ∧
      1 / (δ / (2 * (((k + 1) ^ q - k ^ q : ℕ) : ℝ))) ≤ ((2 * (k + 1) ^ q * n : ℕ) : ℝ) := by
  have hD : 0 < (k + 1) ^ q - k ^ q :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left k.lt_succ_self (by omega))
  refine ⟨div_pos hδ (mul_pos two_pos (Nat.cast_pos.2 hD)),
    (one_div_div_le (by positivity) hn).trans ?_⟩
  push_cast
  gcongr
  exact_mod_cast Nat.sub_le _ _






open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
def DensityHalesJewett.AtLevel (k L : ℕ) (F : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 / δ ≤ n → F δ ≤ ack L (max (k + 2) n)



open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.AtLevel.ackBounded_half (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M)
    (hk : k + 2 ≤ s) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 3 (F (δ / 2)) :=
  (((of_le hk).join ((num hM 2).mul hM (of_le hn))).comp hLM
    (hF _ (by positivity) _ (one_div_half_le hnδ))).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.AtLevel.ackBounded_quarter (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M)
    (hk : k + 2 ≤ s) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 3 (F (δ / 4)) :=
  (((of_le hk).join ((num hM 4).mul hM (of_le hn))).comp hLM
    (hF _ (by positivity) _ (one_div_quarter_le hnδ))).mono (by grind)


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.ackBounded_densityBound_step (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) : AckBounded L (max σ n) 7
      (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n) + max 1 (F (δ / 2))) := by
  have hσ : σ ≤ max σ n := le_max_left _ _
  have hq : AckBounded L (max σ n) _ (max 1 (F (δ / 2))) :=
    (num hL 1).join (hF.ackBounded_half hL le_rfl (hk.trans hσ) (le_max_right _ _) hδ hnδ)
  exact (((of_le hσ).join (((num hL 2).mul hL
    ((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL hq)).mul hL
      (of_le (le_max_right _ _)))).add hL hq).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.densityBound_succ_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    Subspace.densityBound k F (m + 1) δ ≤ (ack L)^[7 * m + 1] (max σ n) := by
  induction m generalizing δ n with
  | zero => exact (hF δ hδ n hnδ).trans (ack_mono_right L (max_le_max_right n hk))
  | succ m ih =>
    rw [Subspace.densityBound_succ k F (by omega : 1 ≤ m + 1)]
    obtain ⟨hδ', hnδ'⟩ := one_div_nested_le (k := k) hδ hnδ (le_max_left 1 (F (δ / 2)))
    calc _ ≤ (ack L)^[7 * m + 1] (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n)) +
            max 1 (F (δ / 2)) :=
          Nat.add_le_add_right (ih hδ' hnδ') _
      _ ≤ (ack L)^[7 * m + 1]
            (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n) + max 1 (F (δ / 2))) :=
          iterate_add_le (ack_strictMono_right L) _ _ _
      _ ≤ (ack L)^[7 * m + 1] ((ack L)^[7] (max σ n)) :=
          (ack_mono_right L).iterate _ (ackBounded_densityBound_step hF hL hk hδ hnδ)
      _ = (ack L)^[7 * (m + 1) + 1] (max σ n) := by
          rw [← Function.iterate_add_apply]
          congr 1

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.densityBound_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    Subspace.densityBound k F m δ ≤ ack (L + 1) (7 * m + max σ n) := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    exact (densityBound_succ_le hF hL hk m hδ hnδ).trans
      ((iterate_ack_le L _ _).trans (ack_mono_right _ (by omega)))

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.ackBounded_restrictAlphabetBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (m : ℕ) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 1) (max σ (max m n)) 10 (Subspace.restrictAlphabetBound k F m δ) := by
  have hL' : 5 ≤ L + 1 := by omega
  have hσ : σ ≤ max σ (max m n) := le_max_left _ _
  have h2n : AckBounded (L + 1) (max σ (max m n)) _ (2 * n) :=
    (num hL' 2).mul hL' (of_le ((le_max_right _ _).trans (le_max_right _ _)))
  have hd : AckBounded (L + 1) (max σ (max m n)) _
      (max 1 (Subspace.densityBound k F m (δ / 2))) :=
    (num hL' 1).join ((((num hL' 7).mul hL'
      (of_le ((le_max_left _ _).trans (le_max_right _ _)))).add hL' ((of_le hσ).join h2n)).comp
        le_rfl
        (densityBound_le hF hL hk m (by positivity) (one_div_half_le hnδ)))
  exact ((((hd.mul hL' (((((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL' hd).mul hL'
    h2n).add hL' (num hL' 1)).add hL' (num hL' 1))).add hL' (num hL' 1))).le
      (variableCutFibersBound_le (one_div_half_le hnδ))).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.ackBounded_tilingBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    {β : ℝ} {E : ℕ} (hβ : 0 < β) (hE : 1 / β ≤ E) :
    AckBounded (L + 1) (max σ (max m E)) 14 (IsInsensitive.tilingBound k F m β) := by
  have hL' : 5 ≤ L + 1 := by omega
  have hσ : σ ≤ max σ (max m E) := le_max_left _ _
  have hb : AckBounded (L + 1) (max σ (max m E)) _
      (max m (Subspace.restrictAlphabetBound k F m β)) :=
    (of_le ((le_max_left _ _).trans (le_max_right _ _))).join
      (ackBounded_restrictAlphabetBound hF hL hk m hβ hE)
  have hfloor : ⌊((k : ℝ) + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) / β⌋₊ ≤
      (k + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) * E := by
    exact_mod_cast floor_div_le (a := (k + 1) ^ max m (Subspace.restrictAlphabetBound k F m β)) hE
  exact ((((((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL' hb).mul hL'
    (of_le ((le_max_right _ _).trans (le_max_right _ _)))).add hL' (num hL' 1)).mul hL' hb).le
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hfloor 1))).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.intersectionTilingBound_succ_le (r m : ℕ) (β : ℝ) :
    IsInsensitive.intersectionTilingBound k F (r + 1) m β ≤
      (fun x ↦ max 1 (IsInsensitive.tilingBound k F x β))^[r + 1] m := by
  induction r generalizing m with
  | zero => exact le_max_right _ _
  | succ r ih =>
    rw [IsInsensitive.intersectionTilingBound, Function.iterate_succ_apply]
    exact ih _

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.intersectionTilingBound_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (r m : ℕ) {β : ℝ} {E : ℕ} (hβ : 0 < β) (hE : 1 / β ≤ E) :
    IsInsensitive.intersectionTilingBound k F r m β ≤
      ack (L + 2) (14 * r + max (max σ E) m) := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r =>
    exact (intersectionTilingBound_succ_le r m β).trans (iterate_le_ack (fun x ↦
      (((num (by omega) 1).join (ackBounded_tilingBound hF hL hk x hβ hE)).mono
        (by grind)).size (by omega)) (r + 1) m)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.ackBounded_invηBound (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M) (hk : k + 2 ≤ s)
    (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 9 (invηBound k (F (δ / 4)) n) := by
  have hθ : AckBounded M s _ (invθBound k (F (δ / 4)) n) :=
    ((num hM 4).mul hM (of_le hn)).mul hM ((of_le (by omega : k + 1 ≤ s)).pow hM
      ((hF.ackBounded_quarter hM hLM hk hn hδ hnδ).add hM (num hM 1)))
  exact (((((num hM 48).mul hM (of_le hn)).mul hM hθ).add hM ((num hM 4).mul hM hθ)).add hM
    ((num hM 6).mul hM (of_le hn))).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.ackBounded_invγBound (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M) (hk : k + 2 ≤ s)
    (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 13 (invγBound k (F (δ / 4)) n) := by
  have hη := ackBounded_invηBound hF hM hLM hk hn hδ hnδ
  have hsq : AckBounded M s _ (invηBound k (F (δ / 4)) n ^ 2) := hη.pow hM (num hM 2)
  exact (((((of_le (by omega : k ≤ s)).mul hM (of_le hn)).mul hM hsq).add hM
    ((num hM 2).mul hM hsq)).add hM hη).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.ackBounded_workingDimension (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k)
    (hk : k + 2 ≤ s) (d : ℕ) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 2) (max s d) 17 (workingDimension k F d δ) := by
  have hM : 5 ≤ L + 2 := by omega
  have hs : s ≤ max s d := le_max_left _ _
  have hkS : AckBounded (L + 2) (max s d) 0 k := of_le (by omega)
  have hγ := Parameters.γ_pos hk2 (F (δ / 4)) hδ
  have hceil : ⌈(k : ℝ) / Parameters.η k (F (δ / 4)) δ⌉₊ ≤ k * invηBound k (F (δ / 4)) n := by
    rw [Nat.ceil_le, ← one_div_div]
    exact_mod_cast one_div_div_le k.cast_nonneg (one_div_η_le hδ hnδ)
  have hβ : 1 / (Parameters.γ k (F (δ / 4)) δ ^ 2 / (4 * (k : ℝ))) ≤
      ((4 * k * invγBound k (F (δ / 4)) n ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact one_div_div_le (by positivity) (one_div_sq_le hγ (one_div_γ_le hδ hnδ))
  have harg : AckBounded (L + 2) (max s d) _
      (14 * k + max (max (max s d) (4 * k * invγBound k (F (δ / 4)) n ^ 2)) d) :=
    ((num hM 14).mul hM hkS).add hM (((of_le le_rfl).join (((num hM 4).mul hM hkS).mul hM
      ((ackBounded_invγBound hF hM (by omega) (hk.trans hs) (hn.trans hs) hδ hnδ).pow hM
        (num hM 2)))).join (of_le (le_max_right s d)))
  exact (((num hM 1).join ((hkS.mul hM (ackBounded_invηBound hF hM (by omega) (hk.trans hs)
    (hn.trans hs) hδ hnδ)).le hceil)).join (harg.comp le_rfl
      (intersectionTilingBound_le hF hL (hk.trans hs) k d (by positivity) hβ))).mono (by grind)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.ackBounded_incrementBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k)
    (hk : k + 2 ≤ s) (d : ℕ) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 2) (max s d) 31 (incrementBound k F d δ) := by
  have hM : 5 ≤ L + 2 := by omega
  have hs : s ≤ max s d := le_max_left _ _
  have harg : AckBounded (L + 2) (max s d) _
      (max (k + 2) (max (workingDimension k F d δ) (F (δ / 4) + 1))) :=
    (of_le (hk.trans hs)).join ((ackBounded_workingDimension hF hL hk2 hk d hn hδ hnδ).join
      ((hF.ackBounded_quarter hM (by omega) (hk.trans hs) (hn.trans hs) hδ hnδ).add hM
        (num hM 1)))
  have hgr : AckBounded (L + 2) (max s d) _ (max 1 (GrahamRothschild.bound (k + 1) 2
      (max (workingDimension k F d δ) (F (δ / 4) + 1)))) :=
    (num hM 1).join (harg.trans ((ackBounded_grahamRothschildBound (le_max_left _ _)
      ((by omega : 2 ≤ k + 2).trans (le_max_left _ _)) (le_max_right _ _)).lift (by omega)))
  have hε : 1 / (Parameters.η k (F (δ / 4)) δ ^ 2 / 2) ≤
      ((2 * invηBound k (F (δ / 4)) n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast one_div_div_le zero_le_two
      (one_div_sq_le (Parameters.η_pos k (F (δ / 4)) hδ) (one_div_η_le hδ hnδ))
  have hE : AckBounded (L + 2) (max s d) _ (2 * invηBound k (F (δ / 4)) n ^ 2) :=
    (num hM 2).mul hM ((ackBounded_invηBound hF hM (by omega) (hk.trans hs) (hn.trans hs) hδ
      hnδ).pow hM (num hM 2))
  exact ((((hgr.mul hM (((((of_le (by omega : k + 1 ≤ max s d)).pow hM hgr).mul hM hE).add hM
    (num hM 1)).add hM (num hM 1))).add hM (num hM 1))).le
      (variableCutFibersBound_le hε)).mono (by grind)



open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ} in
lemma DensityHalesJewett.AtLevel.step (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k) :
    AtLevel (k + 1) (L + 4) (stepBound k F) := by
  intro δ hδ n hnδ
  have hk : k + 2 ≤ max (k + 1 + 2) n := by omega
  have hn : n ≤ max (k + 1 + 2) n := le_max_right _ _
  have ht : ⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ ≤ 2 * invγBound k (F (δ / 4)) n := by
    rw [Nat.ceil_le, ← one_div_div]
    exact_mod_cast one_div_div_le zero_le_two (one_div_γ_le hδ hnδ)
  have hX : AckBounded L (max (k + 1 + 2) n) 17
      (31 * (⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1) + max (max (k + 1 + 2) n) 1) :=
    (((num hL 31).mul hL ((((num hL 2).mul hL (ackBounded_invγBound hF hL le_rfl hk hn hδ hnδ)).le
      ht).add hL (num hL 1))).add hL ((of_le le_rfl).join (num hL 1))).mono (by grind)
  calc stepBound k F δ
      ≤ ack (L + 3) (31 * (⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1) + max (max (k + 1 + 2) n) 1) :=
        iterate_le_ack (fun x ↦ ((num (by omega) 1).join
          (ackBounded_incrementBound hF hL hk2 hk x hn hδ hnδ)).mono (by grind)) _ 1
    _ ≤ ack (L + 3) (ack (L + 1) (17 + max (k + 1 + 2) n)) :=
        ack_mono_right _ (le_trans hX (iterate_ack_le L 17 _))
    _ ≤ ack (L + 4) (max (k + 1 + 2) n) := ack_ack_add_le (by omega) (by norm_num) (by omega)


open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.atLevel_two : AtLevel 2 5 fun δ ↦ 2 * ⌈1 / δ ^ 2⌉₊ := by
  intro δ hδ n hnδ
  have hceil : ⌈1 / δ ^ 2⌉₊ ≤ n * n := by
    rw [Nat.ceil_le]
    exact_mod_cast (one_div_sq_le hδ hnδ).trans_eq (sq _)
  calc 2 * ⌈1 / δ ^ 2⌉₊ ≤ ack 2 (n * n) := by
        rw [ack_two]
        omega
    _ ≤ ack 2 (ack 3 n) := ack_mono_right 2 (by simpa using mul_le_ack n n)
    _ ≤ ack 5 n := (ack_ack_lt_ack_max_add_two 2 3 n).le
    _ ≤ ack 5 (max (2 + 2) n) := ack_mono_right 5 (le_max_right _ _)



open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.exists_isDHJBound_atLevel (k : ℕ) :
    ∃ F, IsDHJBound (k + 2) F ∧ AtLevel (k + 2) (4 * k + 5) F := by
  induction k with
  | zero => exact ⟨_, isDHJBound_two, atLevel_two⟩
  | succ k ih =>
    obtain ⟨F, hF, hL⟩ := ih
    refine ⟨stepBound (k + 2) F, hF.step (by omega), ?_⟩
    rw [(by omega : 4 * (k + 1) + 5 = 4 * k + 5 + 4)]
    exact hL.step (by omega) (by omega)

open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.ack_max_le {M k n : ℕ} (hn : 0 < n) : ack M (max (k + 4) n) ≤ ack (M + 1) (k + 2 + n) :=
  (ack_mono_right M (by omega : max (k + 4) n ≤ k + 2 + n + 1)).trans
    (ack_succ_right_le_ack_succ_left M _)



open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
lemma DensityHalesJewett.exists_isDHJDimension_ackBounded (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {M s c N : ℕ}
    (hM : 4 * k + 5 ≤ M) (hs : k + 4 ≤ s) (hN : AckBounded M s c N) (hδN : 1 / δ ≤ N) :
    ∃ d, IsDHJDimension (k + 2) δ d ∧ AckBounded M s (c + 1) d := by
  obtain ⟨F, hF, hL⟩ := exists_isDHJBound_atLevel k
  exact ⟨F δ, hF δ hδ _ le_rfl,
    (((of_le hs).join hN).comp hM (hL δ hδ N hδN)).mono (by omega)⟩



open Combinatorics Finset in
open DensityHalesJewett in
open AckBounded in
theorem DensityHalesJewett.isDHJBound_ack {k : ℕ} (hk : 2 ≤ k) :
    IsDHJBound k fun δ ↦ ack (4 * k) (k + ⌈1 / δ⌉₊) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨F, hF, hL⟩ := exists_isDHJBound_atLevel k
  intro δ hδ n hn
  refine hF δ hδ n (le_trans ?_ hn)
  calc F δ ≤ ack (4 * k + 5) (max (k + 4) ⌈1 / δ⌉₊) := hL δ hδ _ (Nat.le_ceil _)
    _ ≤ ack (4 * k + 5 + 1) (k + 2 + ⌈1 / δ⌉₊) := ack_max_le (Nat.ceil_pos.2 (by positivity))
    _ ≤ ack (4 * (k + 2)) (k + 2 + ⌈1 / δ⌉₊) := ack_mono_left _ (by omega)











































open Finset in
open Combinatorics in
open Combinatorics.ArithmeticProgression in
open DensityHalesJewett AckBounded in
lemma Combinatorics.ArithmeticProgression.exists_threshold (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {s c N : ℕ} (hs : k + 4 ≤ s)
    (hN : AckBounded (4 * k + 5) s c N) (hδN : 1 / δ ≤ N) :
    ∃ m, AckBounded (4 * k + 5) s (max 1 c + 5) m ∧
      ∀ n, m ≤ n → ∀ A : Finset ℕ, A ⊆ range n → δ * n ≤ #A →
        ∃ P : ArithmeticProgression ℕ (k + 2), P.IsSubset A := by
  have hM : 5 ≤ 4 * k + 5 := by omega
  obtain ⟨d, hd, hdb⟩ := exists_isDHJDimension_ackBounded k (half_pos hδ) le_rfl hs
    ((num hM 2).mul hM hN) (one_div_half_le hδN)
  refine ⟨2 * (k + 2) ^ d * N, ?_, ?_⟩
  · exact (((num hM 2).mul hM ((of_le (by omega : k + 2 ≤ s)).pow hM hdb)).mul hM hN).mono
      (by omega)
  · intro n hn A hAn hA
    refine exists_of_isDHJDimension (by omega) hδ hd ?_ A hAn hA
    calc 2 * ((k + 2 : ℕ) : ℝ) ^ d / δ = 2 * ((k + 2 : ℕ) : ℝ) ^ d * (1 / δ) := by ring
      _ ≤ 2 * ((k + 2 : ℕ) : ℝ) ^ d * N := by gcongr
      _ ≤ n := by exact_mod_cast hn



open Finset in
open Combinatorics in
open Combinatorics.ArithmeticProgression in
open DensityHalesJewett AckBounded in
theorem Combinatorics.ArithmeticProgression.exists_of_density_nat {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : ack (4 * k + 1) (k + ⌈1 / δ⌉₊) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n)
    (hAδ : δ * n ≤ #A) : ∃ P : ArithmeticProgression ℕ k, P.IsSubset A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  obtain ⟨m, hm, h⟩ := exists_threshold k hδ (le_max_left _ ⌈1 / δ⌉₊) (of_le (le_max_right _ _))
    (Nat.le_ceil _)
  refine h n (le_trans ?_ hn) A hAn hAδ
  exact (hm.le_ack (by omega) (by norm_num) (by omega)).trans
    (ack_max_le (Nat.ceil_pos.2 (by positivity)))

def gtDHJNatInput : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ k : ℕ, 3 ≤ k →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.range n →
      δ * (n : ℝ) ≤ A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val*d ∈ A

theorem gtDHJClaim3OfNatInput (H : gtDHJNatInput) : claim_3 := by
  classical
  intro δ hδ k hk
  obtain ⟨n₀, hn₀⟩ := H δ hδ k hk
  refine ⟨max n₀ k, ?_⟩
  intro N hN A hA
  let e : gtMod N ↪ ℕ := ⟨ZMod.val, fun x y h => by
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : gtMod N)) h⟩
  let B := A.map e
  have hBr : B ⊆ Finset.range N.val := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mpr z.val_lt
  have hBc : δ * (N.val : ℝ) ≤ B.card := by simpa [B] using hA
  obtain ⟨a, d, hd, hterms⟩ := hn₀ N.val ((le_max_left _ _).trans hN) B hBr hBc
  let i₁ : Fin k := ⟨1, by omega⟩
  have had : a + d < N.val := by
    simpa [i₁] using Finset.mem_range.mp (hBr (hterms i₁))
  have hdN : d < N.val := by omega
  have hd' : (d : gtMod N) ≠ 0 := by
    intro h
    have hval : ((d : gtMod N)).val = d := ZMod.val_natCast_of_lt hdN
    rw [h, ZMod.val_zero] at hval
    omega
  refine ⟨(a : gtMod N), (d : gtMod N), hd', ?_, ?_⟩
  · intro i j hij
    have hcast : ∀ t : Fin k, ((t.val : gtMod N)).val = t.val :=
      fun t => ZMod.val_natCast_of_lt (t.isLt.trans_le ((le_max_right _ _).trans hN))
    have h := congrArg ZMod.val (mul_right_cancel₀ hd' (add_left_cancel hij))
    exact Fin.ext (by simpa only [hcast] using h)
  · intro i
    obtain ⟨z, hz, hzval⟩ := Finset.mem_map.mp (hterms i)
    change z.val = a + i.val*d at hzval
    have hcast := congrArg (fun n : ℕ => (n : gtMod N)) hzval
    simp only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at hcast
    rw [← hcast]
    exact hz

/- A cyclic counting input and its two finitary deductions. -/
noncomputable def gtSzIndicator {α : Type} (A : Finset α) (x : α) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

def gtSzCyclicCount : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : gtPrimeMod, N₀ ≤ N.val →
      ∀ A : Finset (gtMod N), δ * (N.val : ℝ) ≤ A.card →
        c ≤ gtAPAvg N k (fun _ => gtSzIndicator A)

theorem gtSzIndicator_nonneg {α : Type} (A : Finset α) (x : α) :
    0 ≤ gtSzIndicator A x := by
  classical
  simp only [gtSzIndicator]
  split <;> norm_num

theorem gtSzIndicator_le_one {α : Type} (A : Finset α) (x : α) :
    gtSzIndicator A x ≤ 1 := by
  classical
  simp only [gtSzIndicator]
  split <;> norm_num

theorem gtSzCardZmod (N : gtPrimeMod) : Fintype.card (gtMod N) = N.val := ZMod.card _

theorem gtSzNatCastFin_injective (N : gtPrimeMod) (k : ℕ) (hk : k ≤ N.val) :
    Function.Injective (fun i : Fin k => (i.val : gtMod N)) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg ZMod.val hij
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hk),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hk)] using hv

theorem gtSzDiagonal (N : gtPrimeMod) (k : ℕ) (A : Finset (gtMod N))
    (h : ∀ a d : gtMod N, d ≠ 0 → ∃ i : Fin k, a + (i.val : gtMod N) * d ∉ A) :
    gtAPAvg N k (fun _ => gtSzIndicator A) ≤ 1 / (N.val : ℝ) := by
  classical
  have hprod (a d : gtMod N) :
      (∏ i : Fin k, gtSzIndicator A (a + (i.val : gtMod N) * d)) ≤
        if d = 0 then (1 : ℝ) else 0 := by
    by_cases hd : d = 0
    · rw [ite_eq_left hd]
      have hle : (∏ i : Fin k, gtSzIndicator A (a + (i.val : gtMod N) * d)) ≤
          ∏ _i : Fin k, (1 : ℝ) := by
        gcongr with i
        · exact fun i _ => gtSzIndicator_nonneg _ _
        · exact gtSzIndicator_le_one _ _
      simpa using hle
    · rw [ite_eq_right hd]
      obtain ⟨i, hi⟩ := h a d hd
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gtSzIndicator, hi])]
  have hcount : (∑ x : gtMod N × gtMod N, (if x.2 = 0 then (1 : ℝ) else 0)) = N.val := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', nsmul_eq_mul]
  unfold gtAPAvg gtAvg
  rw [Fintype.card_prod, gtSzCardZmod, Nat.cast_mul]
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  calc
    _ ≤ (∑ x : gtMod N × gtMod N, if x.2 = 0 then (1 : ℝ) else 0) /
        ((N.val : ℝ) * N.val) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hprod x.1 x.2) (by positivity)
    _ = _ := by rw [hcount]; field_simp

theorem gtSzClaim3OfCyclicCount (hC : gtSzCyclicCount) : claim_3 := by
  classical
  intro δ hδ k hk
  obtain ⟨c, hc, N₀, hcount⟩ := hC k (by omega) δ hδ
  obtain ⟨L : ℕ, hL⟩ := exists_nat_gt (1 / c)
  refine ⟨max (max k N₀) L, ?_⟩
  intro N hN A hA
  have hN₀ : N₀ ≤ N.val := (le_max_right k N₀).trans ((le_max_left (max k N₀) L).trans hN)
  have hkN : k ≤ N.val := (le_max_left k N₀).trans ((le_max_left (max k N₀) L).trans hN)
  have hLN : (L : ℝ) ≤ (N.val : ℝ) := by exact_mod_cast ((le_max_right (max k N₀) L).trans hN)
  have hNpos : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hcN : 1 / (N.val : ℝ) < c := by
    apply (div_lt_iff₀ hNpos).2
    have h' := (div_lt_iff₀ hc).1 (hL.trans_le hLN)
    rwa [mul_comm]
  have hExists : ∃ a d : gtMod N, d ≠ 0 ∧ ∀ i : Fin k, a + (i.val : gtMod N) * d ∈ A := by
    by_contra! ha
    have ht := (hcount N hN₀ A hA).trans (gtSzDiagonal N k A ha)
    exact (not_lt_of_ge ht) hcN
  obtain ⟨a, d, hd, hp⟩ := hExists
  refine ⟨a, d, hd, ?_, hp⟩
  intro i j h
  exact gtSzNatCastFin_injective N k hkN (mul_right_cancel₀ hd (add_left_cancel h))

theorem gtSzThresholdDensity (N : gtPrimeMod) (δ : ℝ) (f : gtMod N → ℝ)
    (hδ : 0 ≤ δ) (hf : ∀ x, f x ≤ 1) (hm : δ ≤ gtAvg (gtMod N) f) :
    (δ / 2) * (N.val : ℝ) ≤ ((Finset.univ.filter fun x => δ / 2 ≤ f x).card : ℝ) := by
  classical
  let A := Finset.univ.filter fun x => δ / 2 ≤ f x
  let B := Finset.univ.filter fun x => ¬δ / 2 ≤ f x
  have hmass : δ * (N.val : ℝ) ≤ ∑ x, f x := by
    unfold gtAvg at hm
    rw [gtSzCardZmod] at hm
    exact (le_div_iff₀ (by exact_mod_cast N.property.pos)).mp hm
  have hsplit : (∑ x ∈ A, f x) + ∑ x ∈ B, f x = ∑ x, f x := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => δ / 2 ≤ f x) f
  have ha : (∑ x ∈ A, f x) ≤ (A.card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hf x)
      _ = _ := by simp
  have hb0 : (∑ x ∈ B, f x) ≤ ∑ _x ∈ B, δ / 2 := by
    exact Finset.sum_le_sum (fun x hx => (lt_of_not_ge (Finset.mem_filter.mp hx).2).le)
  have hb : (∑ x ∈ B, f x) ≤ (N.val : ℝ) * (δ / 2) := by
    apply hb0.trans
    rw [Finset.sum_const, nsmul_eq_mul]
    have hB : B.card ≤ N.val := by
      simpa [gtSzCardZmod] using (Finset.card_le_univ B)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
  change (δ / 2) * (N.val : ℝ) ≤ (A.card : ℝ)
  nlinarith only [hmass, hsplit, ha, hb]

theorem gtSzThresholdCount (N : gtPrimeMod) (k : ℕ) (δ : ℝ) (f : gtMod N → ℝ)
    (hδ : 0 ≤ δ) (hf : ∀ x, 0 ≤ f x) :
    (δ / 2)^k * gtAPAvg N k (fun _ => gtSzIndicator (Finset.univ.filter fun x => δ / 2 ≤ f x)) ≤
      gtAPAvg N k (fun _ => f) := by
  classical
  let A := Finset.univ.filter fun x => δ / 2 ≤ f x
  let g := gtSzIndicator A
  have hg (x : gtMod N) : (δ / 2) * g x ≤ f x := by
    by_cases h : δ / 2 ≤ f x
    · simp [g, A, gtSzIndicator, h]
    · simpa [g, A, gtSzIndicator, h] using hf x
  have hpoint (x : gtMod N × gtMod N) :
      (δ / 2)^k * (∏ i : Fin k, g (x.1 + (i.val : gtMod N) * x.2)) ≤
        ∏ i : Fin k, f (x.1 + (i.val : gtMod N) * x.2) := by
    have hprod :
        (∏ i : Fin k, (δ / 2) * g (x.1 + (i.val : gtMod N) * x.2)) ≤
          ∏ i : Fin k, f (x.1 + (i.val : gtMod N) * x.2) := by
      gcongr with i
      · exact fun i _ => mul_nonneg (by positivity) (gtSzIndicator_nonneg _ _)
      · exact hg _
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
  change (δ / 2)^k * gtAPAvg N k (fun _ => g) ≤ gtAPAvg N k (fun _ => f)
  unfold gtAPAvg gtAvg
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpoint x) (by positivity)

theorem gtSzAverageLengthOne (N : gtPrimeMod) (f : gtMod N → ℝ) :
    gtAPAvg N 1 (fun _ => f) = gtAvg (gtMod N) f := by
  unfold gtAPAvg gtAvg
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
  have hN : (Fintype.card (gtMod N) : ℝ) ≠ 0 := by
    rw [gtSzCardZmod]
    exact_mod_cast N.property.ne_zero
  field_simp

theorem gtSzClaim4OfCyclicCount (hC : gtSzCyclicCount) : claim_4 := by
  classical
  intro k hk δ hδ hδ1
  by_cases hk1 : k = 1
  · subst k
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    filter_upwards [] with N f hf hmass
    rw [gtSzAverageLengthOne]
    linarith
  · obtain ⟨c, hc, N₀, hcount⟩ := hC k (by omega) (δ / 2) (by positivity)
    refine ⟨(δ / 2)^k * c, by positivity, ?_⟩
    intro ε hε
    have ht : Tendsto (fun N : gtPrimeMod => N.val) gtPrimeLimit atTop := tendsto_comap
    filter_upwards [ht.eventually (eventually_ge_atTop N₀)] with N hN f hf hmass
    let A := Finset.univ.filter fun x : gtMod N => δ / 2 ≤ f x
    have hA : (δ / 2) * (N.val : ℝ) ≤ (A.card : ℝ) :=
      gtSzThresholdDensity N δ f hδ.le (fun x => (hf x).2) hmass
    have hg := hcount N hN A hA
    have hw := gtSzThresholdCount N k δ f hδ.le (fun x => (hf x).1)
    have hs := mul_le_mul_of_nonneg_left hg (show 0 ≤ (δ / 2)^k by positivity)
    exact (sub_le_self _ hε.le).trans (hs.trans hw)

/- Varnavides's counting argument: use all affine copies of a fixed short
   interval, and apply the existential cyclic theorem inside the interval. -/
noncomputable def gtVWindow (p : gtPrimeMod) (L : ℕ) : Finset (gtMod p) :=
  Finset.univ.image (fun j : Fin L => (j.val : gtMod p))

theorem gtVWindow_card (p : gtPrimeMod) (L : ℕ) (hL : L ≤ p.val) :
    (gtVWindow p L).card = L := by
  classical
  unfold gtVWindow
  rw [Finset.card_image_of_injective _ (gtSzNatCastFin_injective p L hL),
    Finset.card_univ, Fintype.card_fin]

theorem gtVWindow_val_lt (p : gtPrimeMod) (L : ℕ) (hL : L ≤ p.val)
    {x : gtMod p} (hx : x ∈ gtVWindow p L) : x.val < L := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  rw [ZMod.val_natCast_of_lt (j.isLt.trans_le hL)]
  exact j.isLt

theorem gtVNonwrap (p : gtPrimeMod) (L m : ℕ) (hLp : 2 * L ≤ p.val)
    (a d : gtMod p)
    (hsmall : ∀ j : ℕ, j < m → (a + (j : gtMod p) * d).val < L) :
    let v := fun j : ℕ => (a + (j : gtMod p) * d).val
    ∀ j : ℕ, j < m → (v j : ℤ) = (v 0 : ℤ) + (j : ℤ) * ((v 1 : ℤ) - v 0) := by
  let v := fun j : ℕ => (a + (j : gtMod p) * d).val
  change ∀ j : ℕ, j < m → (v j : ℤ) = (v 0 : ℤ) + (j : ℤ) * ((v 1 : ℤ) - v 0)
  have hrec (j : ℕ) (hj : j + 2 < m) :
      (v (j + 2) : ℤ) + v j = 2 * (v (j + 1) : ℤ) := by
    have hc (i : ℕ) : (v i : gtMod p) = a + (i : gtMod p) * d :=
      ZMod.natCast_zmod_val _
    have hz : ((v (j + 2) + v j : ℕ) : gtMod p) =
        ((2 * v (j + 1) : ℕ) : gtMod p) := by
      simp only [Nat.cast_add, Nat.cast_mul, hc]
      norm_num
      ring
    have hs₀ : v (j + 2) + v j < p.val := by
      have h₁ : v (j + 2) < L := hsmall _ hj
      have h₂ : v j < L := hsmall _ (by omega)
      omega
    have hs₁ : 2 * v (j + 1) < p.val := by
      have h₁ : v (j + 1) < L := hsmall _ (by omega)
      omega
    have hv := congrArg (fun z : gtMod p => z.val) hz
    simp only [ZMod.val_natCast_of_lt hs₀, ZMod.val_natCast_of_lt hs₁] at hv
    exact_mod_cast hv
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hj
      rcases j with _ | _ | j
      · simp
      · simp
      · have h₀ := ih j (by omega) (by omega)
        have h₁ := ih (j + 1) (by omega) (by omega)
        have h₂ := hrec j (by omega)
        have he : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by push_cast; ring
        change (v (j + 2) : ℤ) = (v 0 : ℤ) + ((j + 2 : ℕ) : ℤ) * ((v 1 : ℤ) - v 0)
        have hh : (v (j + 2) : ℤ) = 2 * (v (j + 1) : ℤ) - v j := by omega
        rw [hh, h₀, h₁, he, Nat.cast_add, Nat.cast_one]
        ring

noncomputable def gtVFiber (p N : gtPrimeMod) (L : ℕ) (A : Finset (gtMod N))
    (br : gtMod N × gtMod N) : Finset (gtMod p) :=
  (gtVWindow p L).filter (fun z => br.1 + (z.val : gtMod N) * br.2 ∈ A)

noncomputable def gtVGood (p N : gtPrimeMod) (L : ℕ) (A : Finset (gtMod N))
    (δ : ℝ) : Finset (gtMod N × gtMod N) := by
  classical
  exact Finset.univ.filter fun br =>
    br.2 ≠ 0 ∧ (δ / 2) * L ≤ ((gtVFiber p N L A br).card : ℝ)

noncomputable def gtVHits (N : gtPrimeMod) (k : ℕ) (A : Finset (gtMod N)) :
    Finset (gtMod N × gtMod N) := by
  classical
  exact Finset.univ.filter fun ad => ∀ i : Fin k, ad.1 + (i.val : gtMod N) * ad.2 ∈ A

theorem gtVSum_indicator {α : Type} [Fintype α] (A : Finset α) :
    (∑ x, gtSzIndicator A x) = (A.card : ℝ) := by
  classical
  simp only [gtSzIndicator, ← Finset.sum_filter]
  simp

theorem gtVFiber_sum (p N : gtPrimeMod) (L : ℕ) (hL : L ≤ p.val) (A : Finset (gtMod N)) :
    (∑ br : gtMod N × gtMod N, ((gtVFiber p N L A br).card : ℝ)) =
      (L : ℝ) * A.card * (N.val : ℝ) := by
  classical
  have hf (br : gtMod N × gtMod N) : ((gtVFiber p N L A br).card : ℝ) =
      ∑ z ∈ gtVWindow p L, gtSzIndicator A (br.1 + (z.val : gtMod N) * br.2) := by
    simp only [gtSzIndicator, gtVFiber]
    simp
  have htrans (z : gtMod p) (r : gtMod N) :
      (∑ b : gtMod N, gtSzIndicator A (b + (z.val : gtMod N) * r)) = (A.card : ℝ) := by
    exact (Equiv.sum_comp (Equiv.addRight ((z.val : gtMod N) * r)) (gtSzIndicator A)).trans
      (gtVSum_indicator A)
  simp only [hf]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  have hswap (z : gtMod p) :
      (∑ b : gtMod N, ∑ r : gtMod N, gtSzIndicator A (b + (z.val : gtMod N) * r)) =
      (N.val : ℝ) * A.card := by
    rw [Finset.sum_comm]
    simp only [htrans, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, gtSzCardZmod]
  simp only [hswap, Finset.sum_const, gtVWindow_card p L hL, nsmul_eq_mul]
  ring

theorem gtVGood_abundant (p N : gtPrimeMod) (L : ℕ) (hL : L ≤ p.val) (hLp : 0 < L)
    (A : Finset (gtMod N)) (δ : ℝ) (hδ : 0 < δ) (hA : δ * N.val ≤ (A.card : ℝ))
    (hN : 4 / δ ≤ (N.val : ℝ)) :
    (δ / 4) * (N.val : ℝ)^2 ≤ ((gtVGood p N L A δ).card : ℝ) := by
  classical
  let G := gtVGood p N L A δ
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hLp
  have hNpos : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hpt (br : gtMod N × gtMod N) :
      ((gtVFiber p N L A br).card : ℝ) ≤
      (L : ℝ) * gtSzIndicator G br + (δ / 2) * L +
        (L : ℝ) * (if br.2 = 0 then 1 else 0) := by
    have hcard : (gtVFiber p N L A br).card ≤ L := by
      exact (Finset.card_filter_le _ _).trans (gtVWindow_card p L hL).le
    have hB : ((gtVFiber p N L A br).card : ℝ) ≤ L := by exact_mod_cast hcard
    have hδL : 0 ≤ (δ / 2) * (L : ℝ) := by positivity
    by_cases h0 : br.2 = 0
    · have hnG : br ∉ G := by simp [G, gtVGood, h0]
      simp only [gtSzIndicator, hnG, ite_false, h0, ite_true, mul_zero, mul_one, zero_add]
      linarith only [hB, hδL]
    · by_cases hdense : (δ / 2) * (L : ℝ) ≤ (gtVFiber p N L A br).card
      · have hG : br ∈ G := by simp [G, gtVGood, h0, hdense]
        simp only [gtSzIndicator, hG, ite_true, h0, ite_false, mul_zero, mul_one, add_zero]
        linarith only [hB, hδL]
      · have hnG : br ∉ G := by simp [G, gtVGood, h0, hdense]
        simpa [gtSzIndicator, hnG, h0] using (le_of_lt (lt_of_not_ge hdense))
  have hs := Finset.sum_le_sum (fun br (_ : br ∈ Finset.univ) => hpt br)
  have hzero :
      (∑ br : gtMod N × gtMod N, (if br.2 = 0 then (1 : ℝ) else 0)) = N.val := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', nsmul_eq_mul]
  rw [gtVFiber_sum p N L hL A, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, gtVSum_indicator,
    ← Finset.mul_sum _ (fun br : gtMod N × gtMod N => if br.2 = 0 then 1 else 0) (L : ℝ), hzero,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, gtSzCardZmod,
    nsmul_eq_mul, Nat.cast_mul] at hs
  have hf : (A.card : ℝ) * N.val ≤
      (G.card : ℝ) + (N.val : ℝ)^2 * (δ / 2) + N.val := by
    apply le_of_mul_le_mul_left _ hLpos
    convert hs using 1 <;> ring
  have ha := mul_le_mul_of_nonneg_right hA hNpos.le
  have hN₄ : 4 ≤ (N.val : ℝ) * δ := (div_le_iff₀ hδ).mp hN
  have hh := mul_le_mul_of_nonneg_right hN₄ hNpos.le
  nlinarith only [hf, ha, hh]

theorem gtVAPAvg_hits (N : gtPrimeMod) (k : ℕ) (A : Finset (gtMod N)) :
    gtAPAvg N k (fun _ => gtSzIndicator A) =
      ((gtVHits N k A).card : ℝ) / (N.val : ℝ)^2 := by
  classical
  have hprod (ad : gtMod N × gtMod N) :
      (∏ i : Fin k, gtSzIndicator A (ad.1 + (i.val : gtMod N) * ad.2)) =
        gtSzIndicator (gtVHits N k A) ad := by
    by_cases h : ∀ i : Fin k, ad.1 + (i.val : gtMod N) * ad.2 ∈ A
    · simp [gtVHits, gtSzIndicator, h]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hn : ¬ ∀ j : Fin k, ad.1 + (j.val : gtMod N) * ad.2 ∈ A := fun hj => hi (hj i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gtSzIndicator, hi])]
      simp [gtVHits, gtSzIndicator, hn]
  simp only [gtAPAvg, gtAvg, hprod, gtVSum_indicator, Fintype.card_prod,
    gtSzCardZmod, Nat.cast_mul, pow_two]

theorem gtVGood_extract (p : gtPrimeMod) (L k : ℕ)
    (hLp : 2 * L ≤ p.val) (hL₈ : p.val ≤ 8 * L) (δ : ℝ) (hδ : 0 < δ)
    (p₀ : ℕ) (hp₀ : p₀ ≤ p.val)
    (haux : ∀ q : gtPrimeMod, p₀ ≤ q.val → ∀ B : Finset (gtMod q),
      (δ / 16) * (q.val : ℝ) ≤ B.card →
      ∃ a d : gtMod q, d ≠ 0 ∧
        (Function.Injective fun i : Fin (max k 3) => a + (i.val : gtMod q) * d) ∧
        ∀ i : Fin (max k 3), a + (i.val : gtMod q) * d ∈ B)
    (N : gtPrimeMod) (A : Finset (gtMod N)) (br : gtMod N × gtMod N)
    (hbr : br ∈ gtVGood p N L A δ) :
    ∃ (ad : gtMod N × gtMod N) (u v : Fin L),
      ad ∈ gtVHits N k A ∧ u ≠ v ∧
      ad.1 = br.1 + (u.val : gtMod N) * br.2 ∧
      ad.2 = ((v.val : gtMod N) - (u.val : gtMod N)) * br.2 := by
  classical
  let m := max k 3
  let B := gtVFiber p N L A br
  have hL : L ≤ p.val := by omega
  have hm : 2 ≤ m := le_trans (by decide : 2 ≤ 3) (le_max_right _ _)
  have hdense : (δ / 2) * (L : ℝ) ≤ (B.card : ℝ) := by
    simpa [gtVGood, B] using ((Finset.mem_filter.mp hbr).2.2)
  have h₈ : (p.val : ℝ) ≤ 8 * (L : ℝ) := by exact_mod_cast hL₈
  have hdense' : (δ / 16) * (p.val : ℝ) ≤ (B.card : ℝ) := by
    apply le_trans _ hdense
    have hh := mul_le_mul_of_nonneg_left h₈ (show 0 ≤ δ / 16 by positivity)
    linarith only [hh]
  obtain ⟨a, d, hdnz, hi, hmem⟩ := haux p hp₀ B hdense'
  let w := fun i : ℕ => (a + (i : gtMod p) * d).val
  have hwindow (i : ℕ) (hi' : i < m) : w i < L :=
    gtVWindow_val_lt p L hL (Finset.mem_filter.mp (hmem ⟨i, hi'⟩)).1
  have hw (i : ℕ) (hi' : i < m) :
      (w i : ℤ) = (w 0 : ℤ) + (i : ℤ) * ((w 1 : ℤ) - w 0) :=
    gtVNonwrap p L m hLp a d hwindow i hi'
  let u : Fin L := ⟨w 0, hwindow 0 (by omega)⟩
  let v : Fin L := ⟨w 1, hwindow 1 (by omega)⟩
  have huv : u ≠ v := by
    intro he
    have he' : w 0 = w 1 := congrArg Fin.val he
    have hz := congrArg (fun t : ℕ => (t : gtMod p)) he'
    simp only [w, ZMod.natCast_zmod_val] at hz
    have hbad : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hi hz
    exact Nat.zero_ne_one (congrArg Fin.val hbad)
  let ad : gtMod N × gtMod N :=
    (br.1 + (u.val : gtMod N) * br.2, ((v.val : gtMod N) - (u.val : gtMod N)) * br.2)
  refine ⟨ad, u, v, ?_, huv, rfl, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  have him : i.val < m := i.isLt.trans_le (le_max_left _ _)
  have hloc := congrArg (fun t : ℤ => (t : gtMod N)) (hw i.val him)
  push_cast at hloc
  have hIn : br.1 + (w i.val : gtMod N) * br.2 ∈ A :=
    (Finset.mem_filter.mp (hmem ⟨i.val, him⟩)).2
  convert hIn using 1
  change br.1 + (w 0 : gtMod N) * br.2 +
    (i.val : gtMod N) * (((w 1 : gtMod N) - (w 0 : gtMod N)) * br.2) =
    br.1 + (w i.val : gtMod N) * br.2
  rw [hloc]
  ring

theorem gtVGood_card_le (p N : gtPrimeMod) (L k : ℕ) (hLN : L ≤ N.val)
    (A : Finset (gtMod N)) (δ : ℝ)
    (h : ∀ br ∈ gtVGood p N L A δ, ∃ (ad : gtMod N × gtMod N) (u v : Fin L),
      ad ∈ gtVHits N k A ∧ u ≠ v ∧
      ad.1 = br.1 + (u.val : gtMod N) * br.2 ∧
      ad.2 = ((v.val : gtMod N) - (u.val : gtMod N)) * br.2) :
    (gtVGood p N L A δ).card ≤ (gtVHits N k A).card * L^2 := by
  classical
  let G := gtVGood p N L A δ
  let H := gtVHits N k A
  have hh (br : ↥G) := h br.val br.property
  choose ad u v hmem hne hfst hsnd using hh
  let T (br : ↥G) : ↥H × Fin L × Fin L := (⟨ad br, hmem br⟩, u br, v br)
  have hT : Function.Injective T := by
    intro b c Hbc
    have he : ad b = ad c := congrArg (fun q : ↥H × Fin L × Fin L => q.1.val) Hbc
    have hu : u b = u c := congrArg (fun q : ↥H × Fin L × Fin L => q.2.1) Hbc
    have hv : v b = v c := congrArg (fun q : ↥H × Fin L × Fin L => q.2.2) Hbc
    have hd : ((v b).val : gtMod N) - ((u b).val : gtMod N) ≠ 0 := by
      intro hz
      exact hne b ((gtSzNatCastFin_injective N L hLN (sub_eq_zero.mp hz)).symm)
    have hr : b.val.2 = c.val.2 := by
      apply mul_left_cancel₀ hd
      have hs := congrArg Prod.snd he
      rw [hsnd b, hsnd c, ← hu, ← hv] at hs
      exact hs
    have hb : b.val.1 = c.val.1 := by
      have hs := congrArg Prod.fst he
      rw [hfst b, hfst c, ← hu, ← hr] at hs
      exact add_right_cancel hs
    exact Subtype.ext (Prod.ext hb hr)
  simpa [G, H, Fintype.card_prod, pow_two, Nat.mul_assoc] using Fintype.card_le_of_injective T hT

theorem gtVarnavides_of_claim3 (h : claim_3) : gtSzCyclicCount := by
  classical
  intro k _hk δ hδ
  obtain ⟨p₀, haux⟩ := h (δ / 16) (by positivity) (max k 3) (le_max_right _ _)
  obtain ⟨q, hq, hqprime⟩ := Nat.exists_infinite_primes (max 8 p₀)
  let p : gtPrimeMod := ⟨q, hqprime⟩
  have hp8 : 8 ≤ p.val := (le_max_left _ _).trans hq
  have hp₀ : p₀ ≤ p.val := (le_max_right _ _).trans hq
  let L := p.val / 4
  have hLpos : 0 < L := by dsimp [L]; omega
  have hL : L ≤ p.val := by dsimp [L]; omega
  have hLp : 2 * L ≤ p.val := by dsimp [L]; omega
  have hL₈ : p.val ≤ 8 * L := by dsimp [L]; omega
  have hLposR : 0 < (L : ℝ) := by exact_mod_cast hLpos
  obtain ⟨R : ℕ, hR⟩ := exists_nat_gt (4 / δ)
  refine ⟨(δ / 4) / (L : ℝ)^2, by positivity, max p.val R, ?_⟩
  intro N hN A hA
  have hpN : p.val ≤ N.val := (le_max_left _ _).trans hN
  have hRN : (R : ℝ) ≤ N.val := by exact_mod_cast ((le_max_right p.val R).trans hN)
  have hNpos : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hG := gtVGood_abundant p N L hL hLpos A δ hδ hA (hR.le.trans hRN)
  have hC := gtVGood_card_le p N L k (hL.trans hpN) A δ
    (gtVGood_extract p L k hLp hL₈ δ hδ p₀ hp₀ haux N A)
  have hC' : ((gtVGood p N L A δ).card : ℝ) ≤ (gtVHits N k A).card * (L : ℝ)^2 := by
    exact_mod_cast hC
  rw [gtVAPAvg_hits]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 ((hG.trans hC'))

theorem gtVarnavidesClaim4OfClaim3 (h : claim_3) : claim_4 :=
  gtSzClaim4OfCyclicCount (gtVarnavides_of_claim3 h)

theorem gtDHJNatInputFromDahia : gtDHJNatInput := by
  intro δ hδ k hk
  refine ⟨ack (4*k+1) (k+⌈1/δ⌉₊), ?_⟩
  intro n hn A hAn hA
  obtain ⟨P,hP⟩ := Combinatorics.ArithmeticProgression.exists_of_density_nat hk hδ hn A hAn hA
  refine ⟨P.start, P.diff, Nat.pos_of_ne_zero P.diff_ne_zero, ?_⟩
  intro i
  have hi := hP i
  change P.start + i.val • P.diff ∈ A at hi
  rwa [Nat.nsmul_eq_mul] at hi

theorem prove_claim_3 : claim_3 := gtDHJClaim3OfNatInput gtDHJNatInputFromDahia

theorem prove_claim_4 : claim_4 := gtVarnavidesClaim4OfClaim3 prove_claim_3

def claim_29 : Prop := gt82Iterative

theorem prove_claim_29 : claim_29 := gt82_iterative_of_73 prove_claim_28

theorem prove_claim_21 : claim_21 := gt81_of_good_step prove_claim_27 (gt82_good_step prove_claim_29)

theorem prove_claim_6 : claim_6 := gt35_of_dense_structure prove_claim_4 prove_claim_21 prove_claim_8

end Audit.A2540
