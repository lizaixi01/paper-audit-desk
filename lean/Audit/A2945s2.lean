import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s2

abbrev I01 : Set ℝ := Set.Icc 0 1

noncomputable def μI01 : MeasureTheory.Measure ↥I01 :=
  MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume

structure MeasPresBij where
  toEquiv : Equiv.Perm ↥I01
  measurable_toFun : Measurable toEquiv
  measurable_invFun : Measurable toEquiv.symm
  measurePreserving' : MeasureTheory.MeasurePreserving toEquiv μI01 μI01

def W : Set (↥I01 → ↥I01 → ℝ) :=
  { f | Measurable (Function.uncurry f) ∧
        (∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) ∧
        (∀ x y, f x y = f y x) }

open Classical in
noncomputable def extendToReal (f : ↥I01 → ↥I01 → ℝ) (x y : ℝ) : ℝ :=
  if h : x ∈ I01 ∧ y ∈ I01 then f ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

noncomputable def dBox (f g : ↥I01 → ↥I01 → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ S T : Set ℝ, S ⊆ I01 ∧ T ⊆ I01 ∧ MeasurableSet S ∧ MeasurableSet T ∧
    r = |∫ p in S ×ˢ T, (extendToReal f p.1 p.2 - extendToReal g p.1 p.2)| }

noncomputable def tau (g : ↥I01 → ↥I01 → ℝ) : Set (↥I01 → ↥I01 → ℝ) :=
  { f ∈ W | ∀ ε : ℝ, 0 < ε → ∃ σ : MeasPresBij,
    dBox f (fun x y => g (σ.toEquiv x) (σ.toEquiv y)) < ε }

noncomputable def Wtilde : Set (Set (↥I01 → ↥I01 → ℝ)) :=
  { s | ∃ g ∈ W, s = tau g }

noncomputable def deltaBox (x y : ↥Wtilde) : ℝ :=
  sInf { r : ℝ | ∃ f ∈ x.1, ∃ g ∈ y.1, r = dBox f g }

instance : TopologicalSpace ↥Wtilde :=
  TopologicalSpace.mk
    (fun U => ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ y, deltaBox x y < r → y ∈ U)
    (fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩)
    (fun s t hs ht x hx =>
      let ⟨r1, hr1, h1⟩ := hs x hx.1
      let ⟨r2, hr2, h2⟩ := ht x hx.2
      ⟨min r1 r2, lt_min hr1 hr2, fun y hy =>
        ⟨h1 y (lt_of_lt_of_le hy (min_le_left _ _)),
         h2 y (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩)
    (fun S hS x ⟨s, hsS, hxs⟩ =>
      let ⟨r, hr, hrsub⟩ := hS s hsS x hxs
      ⟨r, hr, fun y hy => ⟨s, hsS, hrsub y hy⟩⟩)

instance : MeasurableSpace ↥Wtilde := borel ↥Wtilde

noncomputable def IpScalar (p u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p)))

noncomputable def IpGraphon (p : ℝ) (h : ↥I01 → ↥I01 → ℝ) : ℝ :=
  ∫ q in I01 ×ˢ I01, IpScalar p (extendToReal h q.1 q.2)

noncomputable def IpTilde (p : ℝ) (ht : ↥Wtilde) : ℝ :=
  sInf { r : ℝ | ∃ h ∈ ht.1, r = IpGraphon p h }

open Classical in
noncomputable def graphonOfGraphSet (n : ℕ) (G : SimpleGraph (Fin n)) : Set (↥I01 × ↥I01) :=
  ⋃ i : Fin n, ⋃ j : Fin n,
    (if G.Adj i j ∨ G.Adj j i then
      ((fun p : ↥I01 × ↥I01 => p.1.1) ⁻¹' Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) ∩
      ((fun p : ↥I01 × ↥I01 => p.2.1) ⁻¹' Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n))
    else ∅)

open Classical in
noncomputable def graphonOfGraph (n : ℕ) (G : SimpleGraph (Fin n)) : ↥I01 → ↥I01 → ℝ :=
  fun x y => (graphonOfGraphSet n G).indicator (fun _ => (1 : ℝ)) (x, y)

open Classical in
private def graphonOfGraph_mem_W (n : ℕ) (G : SimpleGraph (Fin n)) :
    graphonOfGraph n G ∈ W := by
  refine ⟨?_, ?_, ?_⟩
  · have hS : MeasurableSet (graphonOfGraphSet n G) := by
      refine MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => ?_))
      by_cases hij : G.Adj i j ∨ G.Adj j i
      · rw [if_pos hij]
        exact (measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_fst)).inter
          (measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_snd))
      · rw [if_neg hij]
        exact MeasurableSet.empty
    exact measurable_const.indicator hS
  · intro x y
    simp only [graphonOfGraph, Set.indicator_apply]
    split_ifs <;> norm_num
  · intro x y
    simp only [graphonOfGraph, Set.indicator_apply]
    have hmem : (x, y) ∈ graphonOfGraphSet n G ↔ (y, x) ∈ graphonOfGraphSet n G := by
      simp only [graphonOfGraphSet, Set.mem_iUnion]
      constructor
      · rintro ⟨i, j, hij⟩
        by_cases hadj : G.Adj i j ∨ G.Adj j i
        · refine ⟨j, i, ?_⟩
          rw [if_pos hadj.symm]
          rw [if_pos hadj] at hij
          exact ⟨hij.2, hij.1⟩
        · rw [if_neg hadj] at hij
          exact False.elim hij
      · rintro ⟨i, j, hij⟩
        by_cases hadj : G.Adj i j ∨ G.Adj j i
        · refine ⟨j, i, ?_⟩
          rw [if_pos hadj.symm]
          rw [if_pos hadj] at hij
          exact ⟨hij.2, hij.1⟩
        · rw [if_neg hadj] at hij
          exact False.elim hij
    by_cases h : (y, x) ∈ graphonOfGraphSet n G
    · rw [if_pos (hmem.mpr h), if_pos h]
    · rw [if_neg (mt hmem.mp h), if_neg h]

abbrev Config (n : ℕ) : Type :=
  { e : Fin n × Fin n // e.1 < e.2 } → Bool

def graphOfConfig (n : ℕ) (ω : Config n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j : Fin n => ∃ h : i < j, ω ⟨(i, j), h⟩ = true)

noncomputable def tildeGraphOfConfig (n : ℕ) (ω : Config n) : ↥Wtilde :=
  ⟨tau (graphonOfGraph n (graphOfConfig n ω)),
    ⟨graphonOfGraph n (graphOfConfig n ω),
      graphonOfGraph_mem_W n (graphOfConfig n ω), rfl⟩⟩

noncomputable def erWeight (n : ℕ) (p : ℝ) (ω : Config n) : ℝ :=
  ∏ e : { e : Fin n × Fin n // e.1 < e.2 }, if ω e = true then p else 1 - p

noncomputable def erMeasureWtilde (n : ℕ) (p : ℝ) : MeasureTheory.Measure ↥Wtilde :=
  ∑ ω : Config n,
    (ENNReal.ofReal (erWeight n p ω)) • MeasureTheory.Measure.dirac (tildeGraphOfConfig n ω)

noncomputable def condERMeasureWtilde (n : ℕ) (p : ℝ) (Ftilde : Set ↥Wtilde) :
    MeasureTheory.Measure ↥Wtilde :=
  ((erMeasureWtilde n p) Ftilde)⁻¹ • (erMeasureWtilde n p).restrict Ftilde

noncomputable def minimizers (p : ℝ) (Ftilde : Set ↥Wtilde) : Set ↥Wtilde :=
  { h ∈ Ftilde | ∀ h' ∈ Ftilde, IpTilde p h ≤ IpTilde p h' }

noncomputable def distToSet (g : ↥Wtilde) (S : Set ↥Wtilde) : ℝ :=
  sInf { r : ℝ | ∃ h ∈ S, r = deltaBox g h }

def claim_1 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ∀ Ftilde : Set ↥Wtilde, IsClosed Ftilde →
      sInf (IpTilde p '' interior Ftilde) = sInf (IpTilde p '' Ftilde) →
      0 < sInf (IpTilde p '' Ftilde) →
      (minimizers p Ftilde).Nonempty ∧
      IsCompact (minimizers p Ftilde) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ n : ℕ,
            ((erMeasureWtilde n p)
              ({ g : ↥Wtilde | ε ≤ distToSet g (minimizers p Ftilde) } ∩ Ftilde)).toReal /
            ((erMeasureWtilde n p) Ftilde).toReal ≤ Real.exp (-C * (n : ℝ) ^ 2)) ∧
      (∀ h_star : ↥Wtilde, minimizers p Ftilde = {h_star} →
        ∀ φ : ↥Wtilde → ℝ, Continuous φ → (∃ B : ℝ, ∀ x, |φ x| ≤ B) →
          Filter.Tendsto
            (fun n : ℕ => ∫ x, φ x ∂(condERMeasureWtilde n p Ftilde))
            Filter.atTop
            (nhds (φ h_star)))

end Audit.A2945s2
