import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Norm.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11306

open Module Finset
open scoped Classical

variable (K : Type) [Field K] [Fintype K]
variable (F : Type) [Field F] [Algebra K F] [FiniteDimensional K F]

noncomputable def scFrob (i : ℕ) : F ≃ₐ[K] F :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K F) ^ i

variable {F}

noncomputable def scPoly (k : ℕ) (a : ℕ → F) : Module.End K F :=
  ∑ i ∈ Finset.range (k+1), a i • (scFrob K F i).toLinearMap

noncomputable def scDiff (t : F) : Module.End K F :=
  ((scFrob K F 1).toLinearMap - LinearMap.id).comp
    (t⁻¹ • (LinearMap.id : Module.End K F))

noncomputable def scAux (a : ℕ → F) (t : F) (i : ℕ) : F :=
  - ∑ j ∈ Finset.range (i+1), a j * scFrob K F j t

noncomputable def scCoeff {k : ℕ} (hk : 0 < k) (η : F) (h : ℕ)
    (v : Fin k → F) (i : ℕ) : F :=
  if hi : i < k then v ⟨i, hi⟩ else η * scFrob K F h (v ⟨0, hk⟩)

noncomputable def scFamily {k : ℕ} (hk : 0 < k) (η : F) (h : ℕ) : Set (Module.End K F) :=
  Set.range fun v : Fin k → F => scPoly K k (scCoeff K hk η h v)

def scParameters (F : Type) [Field F] [Algebra K F] [FiniteDimensional K F]
    (k : ℕ) (C : Set (Module.End K F)) : Prop :=
  let n := finrank K F
  let δ := n - k + 1
  (∃ U : Submodule K (Module.End K F), (U : Set (Module.End K F)) = C ∧
    finrank K U = n * k) ∧
  finrank K (Module.End K F) = n * n ∧
  IsLeast {r : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ finrank K (LinearMap.range (X - Y)) = r} δ ∧
  Nat.card C = Fintype.card K ^ (n * (n - δ + 1))

-- We use the paper's identification of square matrices with base-linear
-- endomorphisms. The distance is rank of the difference of DISTINCT maps.
-- The Frobenius powers for natural h run through all residues modulo n.
-- [REPAIR] We state 0 < k explicitly, as in the parameter convention for
-- the comparison family and the displayed list f_0 through f_(k-1).
-- At k = 0 there is no free f_0, and a singleton has no least distance
-- between distinct words. No nonzero restriction is put on eta.
def claim_1 : Prop :=
  ∀ (K F : Type) [Field K] [Fintype K] [Field F] [Algebra K F] [FiniteDimensional K F],
    ∀ (k : ℕ) (hk : 0 < k), k < finrank K F → ∀ (η : F) (h : ℕ),
      Algebra.norm K η ≠ (-1 : K) ^ (finrank K F * k) →
      scParameters K F k (scFamily K hk η h) ∧
      scParameters K F k (scFamily K hk (0 : F) 0)

variable {K}

theorem scDiffBound (t : F) (ht : t ≠ 0) :
    finrank K (LinearMap.ker (scDiff K t)) ≤ 1 := by
  have : Finite F := Module.finite_of_finite K
  have hker : LinearMap.ker (scDiff K t) ≤ Submodule.span K ({t} : Set F) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    change scFrob K F 1 (t⁻¹ * x) - t⁻¹ * x = 0 at hx
    rw [scFrob, pow_one, sub_eq_zero] at hx
    have hbase : t⁻¹ * x ∈ Set.range (algebraMap K F) := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K F).2 σ
      rw [AlgEquiv.coe_pow]
      exact Function.iterate_fixed hx i.val
    obtain ⟨a, ha⟩ := hbase
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [Algebra.smul_def, ha, mul_comm, mul_inv_cancel_left₀ ht]
  exact (Submodule.finrank_mono hker).trans_eq (finrank_span_singleton ht)

omit [Fintype K] in
theorem scKerLoss (D Y X : Module.End K F) (hx : X = Y.comp D)
    (hd : finrank K (LinearMap.ker D) ≤ 1) :
    finrank K (LinearMap.ker X) ≤ finrank K (LinearMap.ker Y) + 1 := by
  rw [hx, LinearMap.ker_comp]
  refine le_trans ?_ (Nat.add_le_add_left hd _)
  have h := LinearMap.lift_rank_comap_le (f := D) (LinearMap.ker Y)
  simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at h
  exact_mod_cast h

theorem scTel (k : ℕ) (a : ℕ → F) (t : F) (ht : t ≠ 0)
    (hx : scPoly K (k+1) a t = 0) :
    scPoly K (k+1) a = (scPoly K k (scAux K a t)).comp (scDiff K t) ∧
    scAux K a t 0 = -(a 0 * t) ∧
    scAux K a t k = a (k+1) * scFrob K F (k+1) t ∧
    ((∀ i, i ≤ k → scAux K a t i = 0) → ∀ i, i ≤ k+1 → a i = 0) := by
  have eval (m : ℕ) (c : ℕ → F) (x : F) :
      scPoly K m c x = ∑ i ∈ range (m+1), c i * scFrob K F i x := by
    simp only [scPoly, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      AlgEquiv.toLinearMap_apply]
  rw [eval] at hx
  have top : scAux K a t k = a (k+1) * scFrob K F (k+1) t := by
    rw [sum_range_succ] at hx
    exact neg_eq_of_add_eq_zero_right hx
  refine ⟨?_, ?_, top, ?_⟩
  · apply LinearMap.ext
    intro z
    have diff (i : ℕ) : scFrob K F i (scDiff K t z) =
        scFrob K F (i+1) (t⁻¹ * z) - scFrob K F i (t⁻¹ * z) := by
      change scFrob K F i (scFrob K F 1 (t⁻¹ * z) - t⁻¹ * z) = _
      rw [map_sub]
      unfold scFrob
      rw [pow_one, pow_succ, AlgEquiv.mul_apply]
    have prod (i : ℕ) : a i * scFrob K F i z =
        a i * scFrob K F i t * scFrob K F i (t⁻¹ * z) := by
      rw [mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    have telescope (m : ℕ) :
        (∑ i ∈ range m, scAux K a t i * scFrob K F i (scDiff K t z)) =
          (∑ i ∈ range m, a i * scFrob K F i z) -
          (∑ i ∈ range m, a i * scFrob K F i t) * scFrob K F m (t⁻¹ * z) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, sum_range_succ, sum_range_succ, ih, diff m, prod m,
          scAux, sum_range_succ]
        ring
    rw [LinearMap.comp_apply, eval, eval, telescope, sum_range_succ, prod (k+1)]
    rw [sub_eq_add_neg, ← neg_mul, ← scAux, top]
  · simp [scAux, scFrob]
  · intro hb i hi
    have sums (m : ℕ) (hm : m ≤ k+2) : (∑ j ∈ range m, a j * scFrob K F j t) = 0 := by
      by_cases h : m = k+2
      · subst m
        exact hx
      cases m with
      | zero => simp
      | succ n => exact neg_eq_zero.mp (hb n (by omega))
    have h := sums (i+1) (by omega)
    rw [sum_range_succ, sums i (by omega), zero_add] at h
    apply (mul_eq_zero.mp h).resolve_right
    intro e
    exact ht ((scFrob K F i).injective (e.trans (map_zero _).symm))

theorem scNormPow (i : ℕ) (t : F) :
    Algebra.norm K (scFrob K F i t) = Algebra.norm K t :=
  Algebra.norm_eq_of_algEquiv (scFrob K F i) t

theorem scNormStep (k : ℕ) (A B t : F) (ht : t ≠ 0)
    (he : Algebra.norm K (-(A*t)) =
      (-1 : K) ^ (finrank K F * k) * Algebra.norm K (B * scFrob K F (k+1) t)) :
    Algebra.norm K A = (-1 : K) ^ (finrank K F * (k+1)) * Algebra.norm K B := by
  have hs : Algebra.norm K (-1 : F) = (-1 : K) ^ finrank K F := by
    simpa only [map_neg, map_one] using Algebra.norm_algebraMap (S := F) (-1 : K)
  rw [← neg_one_mul (A * t), map_mul, map_mul, map_mul, hs, scNormPow,
    ← mul_assoc, ← mul_assoc] at he
  have hn : Algebra.norm K t ≠ 0 := Algebra.norm_ne_zero_iff.mpr ht
  have hc := mul_right_cancel₀ hn he
  rw [Nat.mul_succ, pow_add, mul_comm _ ((-1 : K) ^ finrank K F), mul_assoc, ← hc,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem scNormExclude (k h : ℕ) (η z : F)
    (hη : Algebra.norm K η ≠ (-1 : K) ^ (finrank K F * k)) (hz : z ≠ 0)
    (he : Algebra.norm K z =
      (-1 : K) ^ (finrank K F * k) * Algebra.norm K (η * scFrob K F h z)) : False := by
  rw [map_mul, scNormPow, ← mul_assoc] at he
  have hn : Algebra.norm K z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
  have hc : 1 = (-1 : K) ^ (finrank K F * k) * Algebra.norm K η :=
    mul_right_cancel₀ hn ((one_mul _).trans he)
  apply hη
  calc
    Algebra.norm K η = (-1 : K) ^ (finrank K F * k) *
        ((-1 : K) ^ (finrank K F * k) * Algebra.norm K η) := by
      rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    _ = _ := by rw [← hc, mul_one]

theorem scLinearity {k : ℕ} (hk : 0 < k) (η : F) (h : ℕ) :
    ∃ T : (Fin k → F) →ₗ[K] Module.End K F,
      ∀ v : Fin k → F, T v = scPoly K k (scCoeff K hk η h v) := by
  refine ⟨{ toFun := fun v => scPoly K k (scCoeff K hk η h v)
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro v w
    have hcoeff (i : ℕ) : scCoeff K hk η h (v + w) i =
        scCoeff K hk η h v i + scCoeff K hk η h w i := by
      by_cases hi : i < k
      · simp [scCoeff, hi]
      · simp [scCoeff, hi, mul_add]
    simp only [scPoly, hcoeff, add_smul, Finset.sum_add_distrib]
  · intro c v
    have hcoeff (i : ℕ) : scCoeff K hk η h (c • v) i = c • scCoeff K hk η h v i := by
      by_cases hi : i < k
      · simp [scCoeff, hi]
      · simp only [scCoeff, dite_eq_right hi, Pi.smul_apply]
        change η * (scFrob K F h).toLinearMap (c • v ⟨0, hk⟩) =
          c • (η * (scFrob K F h).toLinearMap (v ⟨0, hk⟩))
        rw [map_smul, mul_smul_comm]
    simp only [scPoly, hcoeff, RingHom.id_apply, smul_assoc, Finset.smul_sum]

omit [Fintype K] in
theorem scWitness {k : ℕ} (hk : 0 < k) (hkn : k < finrank K F)
    (U : Submodule K (Module.End K F)) (hu : finrank K U = finrank K F * k) :
    ∃ f : Module.End K F, f ∈ U ∧ f ≠ 0 ∧ finrank K (LinearMap.range f) ≤ finrank K F - k + 1 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (show k - 1 ≤ finrank K F by omega)
  let E : U →ₗ[K] (Fin (k - 1) → F) :=
    { toFun := fun f i => f.val (v i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hdim : finrank K (Fin (k - 1) → F) < finrank K U := by
    rw [hu, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hker : LinearMap.ker E ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (K := K) (V := ↥U)
      (V₂ := Fin (k - 1) → F) (f := E) hdim
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨f.val, f.property, fun h => hne (Subtype.ext h), ?_⟩
  have hspan : Submodule.span K (Set.range v) ≤ LinearMap.ker f.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hf) i
  have hlow := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hv, Fintype.card_fin] at hlow
  have hrank := LinearMap.finrank_range_add_finrank_ker f.val
  omega

-- Eliminate a nonzero root. Each step loses at most one kernel dimension.
theorem scOre (k : ℕ) (a : ℕ → F)
    (hr : k ≤ finrank K (LinearMap.ker (scPoly K k a))) :
    (∀ i, i ≤ k → a i = 0) ∨
    (a 0 ≠ 0 ∧ Algebra.norm K (a 0) =
      (-1 : K) ^ (finrank K F * k) * Algebra.norm K (a k)) := by
  induction k generalizing a with
  | zero =>
    by_cases h0 : a 0 = 0
    · left
      intro i hi
      rwa [Nat.eq_zero_of_le_zero hi]
    · exact Or.inr ⟨h0, by simp⟩
  | succ k ih =>
    have hd : 0 < finrank K (LinearMap.ker (scPoly K (k+1) a)) := lt_of_lt_of_le (Nat.succ_pos k) hr
    obtain ⟨t, ht⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
    have ht' : (t : F) ≠ 0 := fun h => ht (Subtype.ext h)
    obtain ⟨hfac, h0, hk, hvan⟩ :=
      scTel (K := K) k a t ht' (LinearMap.mem_ker.mp t.property)
    have hloss := scKerLoss _ _ _ hfac (scDiffBound (K := K) (t : F) ht')
    have hr' : k ≤ finrank K (LinearMap.ker (scPoly K k (scAux K a t))) :=
      Nat.le_of_succ_le_succ (hr.trans hloss)
    rcases ih _ hr' with hz | ⟨hn, he⟩
    · exact Or.inl (hvan hz)
    · rw [h0, hk] at he
      refine Or.inr ⟨?_, scNormStep k (a 0) (a (k+1)) t ht' he⟩
      intro ha
      exact hn (by rw [h0, ha, zero_mul, neg_zero])

theorem scLower {k : ℕ} (hk : 0 < k) (hkn : k < finrank K F) (η : F) (h : ℕ)
    (hη : Algebra.norm K η ≠ (-1 : K) ^ (finrank K F * k))
    (v : Fin k → F) (hv : v ≠ 0) :
    finrank K F - k + 1 ≤ finrank K (LinearMap.range (scPoly K k (scCoeff K hk η h v))) := by
  let a := scCoeff K hk η h v
  have hlt : finrank K (LinearMap.ker (scPoly K k a)) < k := by
    by_contra! hker
    rcases scOre k a hker with hz | ⟨hn, he⟩
    · apply hv
      funext i
      simpa [a, scCoeff, i.isLt] using hz i.val i.isLt.le
    · have hnk : a k = η * scFrob K F h (a 0) := by simp [a, scCoeff, hk]
      rw [hnk] at he
      exact scNormExclude k h η _ hη hn he
  have hdim := LinearMap.finrank_range_add_finrank_ker (scPoly K k a)
  change finrank K F - k + 1 ≤ finrank K (LinearMap.range (scPoly K k a))
  omega

theorem scParametersOfMap {k : ℕ} (hk : 0 < k) (hkn : k < finrank K F)
    (T : (Fin k → F) →ₗ[K] Module.End K F)
    (hl : ∀ v, v ≠ 0 → finrank K F - k + 1 ≤ finrank K (LinearMap.range (T v))) :
    scParameters K F k (Set.range T) := by
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro v hz
    by_contra hv
    have h := hl v hv
    have hr : LinearMap.range (T v) = ⊥ := LinearMap.range_eq_bot.mpr hz
    rw [hr, finrank_bot] at h
    omega
  let U := LinearMap.range T
  have hu : finrank K U = finrank K F * k := by
    change finrank K (LinearMap.range T) = _
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  have hset : Set.range T = (U : Set (Module.End K F)) := rfl
  rw [hset]
  have hlow : ∀ X ∈ U, X ≠ 0 → finrank K F - k + 1 ≤ finrank K (LinearMap.range X) := by
    rintro X ⟨v, rfl⟩ hne
    exact hl v fun hv => hne (by rw [hv, map_zero])
  have hspace : finrank K (Module.End K F) = finrank K F * finrank K F :=
    Module.finrank_linearMap K K F F
  refine ⟨⟨U, rfl, hu⟩, hspace, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨X, hX, hx, hle⟩ := scWitness hk hkn U hu
    refine ⟨X, hX, 0, U.zero_mem, hx, ?_⟩
    rw [sub_zero]
    exact le_antisymm hle (hlow X hX hx)
  · rintro _ ⟨X, hx, Y, hy, hxy, rfl⟩
    exact hlow _ (U.sub_mem hx hy) (sub_ne_zero.mpr hxy)
  · change Nat.card U = _
    rw [Module.natCard_eq_pow_finrank (K := K), hu, Nat.card_eq_fintype_card]
    have he : finrank K F - (finrank K F - k + 1) + 1 = k := by omega
    rw [he]

theorem scGeneral {k : ℕ} (hk : 0 < k) (hkn : k < finrank K F)
    (η : F) (h : ℕ) (hη : Algebra.norm K η ≠ (-1 : K) ^ (finrank K F * k)) :
    scParameters K F k (scFamily K hk η h) := by
  obtain ⟨T, hT⟩ := scLinearity (K := K) hk η h
  have hr : scFamily K hk η h = Set.range T := by
    exact congrArg Set.range (funext hT).symm
  rw [hr]
  refine scParametersOfMap hk hkn T ?_
  intro v hv
  rw [hT]
  exact scLower hk hkn η h hη v hv

theorem prove_claim_1 : claim_1 := by
  intro K F _ _ _ _ _ k hk hkn η h hη
  refine ⟨scGeneral hk hkn η h hη, scGeneral hk hkn (0 : F) 0 ?_⟩
  rw [Algebra.norm_zero]
  exact Ne.symm (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end Audit.A11306
