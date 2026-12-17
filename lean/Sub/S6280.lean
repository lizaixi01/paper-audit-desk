import Audit.A4037
import Audit.A4037s10
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6280

open scoped Classical

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

private def toGc : Audit.A4037s10.GF4 → Audit.A4037.GcFour
  | .zero => (0, 0)
  | .one => (1, 0)
  | .omega => (0, 1)
  | .omega2 => (1, 1)

private def ofGc (p : Audit.A4037.GcFour) : Audit.A4037s10.GF4 :=
  Audit.A4037s10.gf4OfBits p.1 p.2

private lemma ofGc_toGc (x : Audit.A4037s10.GF4) : ofGc (toGc x) = x := by
  cases x <;> decide

private lemma toGc_ofGc (p : Audit.A4037.GcFour) : toGc (ofGc p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma toGc_zero : toGc .zero = 0 := rfl

private lemma toGc_add (x y : Audit.A4037s10.GF4) :
    toGc (Audit.A4037s10.gf4Add x y) = toGc x + toGc y := by
  cases x <;> cases y <;> decide

private lemma toGc_tracePair (x y : Audit.A4037s10.GF4) :
    Audit.A4037s10.gf4Tr (Audit.A4037s10.gf4Mul x (Audit.A4037s10.gf4Conj y)) =
      Audit.A4037.gcTracePair (toGc x) (toGc y) := by
  cases x <;> cases y <;> decide

private lemma toGc_ne_zero_iff (x : Audit.A4037s10.GF4) : x ≠ .zero ↔ toGc x ≠ 0 := by
  cases x <;> decide

private def wordToGc {ι : Type} (w : ι → Audit.A4037s10.GF4) : Audit.A4037.GcWord ι :=
  fun i => toGc (w i)

private def wordOfGc {ι : Type} (u : Audit.A4037.GcWord ι) : ι → Audit.A4037s10.GF4 :=
  fun i => ofGc (u i)

private lemma wordOfGc_wordToGc {ι : Type} (w : ι → Audit.A4037s10.GF4) :
    wordOfGc (wordToGc w) = w := by
  funext i
  exact ofGc_toGc (w i)

private lemma wordToGc_wordOfGc {ι : Type} (u : Audit.A4037.GcWord ι) :
    wordToGc (wordOfGc u) = u := by
  funext i
  exact toGc_ofGc (u i)

private lemma wordToGc_zero {ι : Type} : wordToGc (Audit.A4037s10.vecZero (ι := ι)) = 0 := rfl

private lemma wordToGc_add {ι : Type} (u v : ι → Audit.A4037s10.GF4) :
    wordToGc (Audit.A4037s10.vecAdd u v) = wordToGc u + wordToGc v := by
  funext i
  exact toGc_add (u i) (v i)

private lemma traceInner_eq_gcTraceDot {ι : Type} [Fintype ι] (u v : ι → Audit.A4037s10.GF4) :
    Audit.A4037s10.traceInner u v = Audit.A4037.gcTraceDot (wordToGc u) (wordToGc v) := by
  unfold Audit.A4037s10.traceInner Audit.A4037.gcTraceDot wordToGc
  apply Finset.sum_congr rfl
  intro i _
  exact toGc_tracePair (u i) (v i)

private lemma hammingWeight_eq_gcWeight {ι : Type} [Fintype ι] (u : ι → Audit.A4037s10.GF4) :
    Audit.A4037s10.hammingWeight u = Audit.A4037.gcWeight (wordToGc u) := by
  unfold Audit.A4037s10.hammingWeight Audit.A4037.gcWeight Audit.A4037.gcSupport wordToGc
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact toGc_ne_zero_iff (u i)

private def addEquivToLin {m : ℕ} (f : (Fin m → ZMod 2) ≃+ (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun := f
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
  map_add' := f.map_add
  map_smul' c x := by
    rcases zmod2_cases c with rfl | rfl
    · simp [zero_smul]
    · simp [one_smul]

private def transposeMap {m : ℕ} (g : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun v i := ∑ j : Fin m, g (Pi.single i 1) j * v j
  map_add' v w := by
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp [Finset.mul_sum, mul_left_comm]

private lemma dot_transpose {m : ℕ} (g : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (a v : Fin m → ZMod 2) :
    Audit.A4037s10.simplexDot (g a) v = Audit.A4037s10.simplexDot a (transposeMap g v) := by
  unfold Audit.A4037s10.simplexDot transposeMap
  have ha : a = ∑ i : Fin m, a i • Pi.single i (1 : ZMod 2) := by
    funext k
    simp [Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum]
  simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin m, a i * g (Pi.single i 1) j * v j) =
      a i * (∑ j : Fin m, g (Pi.single i 1) j * v j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma transposeMap_comp {m : ℕ}
    (g1 g2 : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    transposeMap (g1.comp g2) = (transposeMap g2).comp (transposeMap g1) := by
  apply LinearMap.ext
  intro v
  funext i
  have h1 := dot_transpose (g1.comp g2) (Pi.single i 1) v
  have h2 := dot_transpose g1 (g2 (Pi.single i 1)) v
  have h3 := dot_transpose g2 (Pi.single i 1) (transposeMap g1 v)
  have hdot : ∀ w : Fin m → ZMod 2, Audit.A4037s10.simplexDot (Pi.single i 1) w = w i := by
    intro w
    unfold Audit.A4037s10.simplexDot
    simp [Pi.single_apply]
  have heq : Audit.A4037s10.simplexDot (Pi.single i 1) (transposeMap (g1.comp g2) v) =
      Audit.A4037s10.simplexDot (Pi.single i 1) (transposeMap g2 (transposeMap g1 v)) := by
    rw [← h1, LinearMap.comp_apply, h2, h3]
  simpa [hdot] using heq

private lemma transposeMap_id {m : ℕ} :
    transposeMap (LinearMap.id (R := ZMod 2) (M := Fin m → ZMod 2)) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  simp [transposeMap, Pi.single_apply]

private def transposeEquiv {m : ℕ} (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) where
  toLinearMap := transposeMap f.toLinearMap
  invFun := transposeMap f.symm.toLinearMap
  left_inv v := by
    have h := congrArg (fun L => L v) (transposeMap_comp f.toLinearMap f.symm.toLinearMap)
    have hcomp : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      simp
    rw [hcomp, transposeMap_id] at h
    exact h.symm
  right_inv v := by
    have h := congrArg (fun L => L v) (transposeMap_comp f.symm.toLinearMap f.toLinearMap)
    have hcomp : f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      simp
    rw [hcomp, transposeMap_id] at h
    exact h.symm

private lemma transposeEquiv_fpf {m : ℕ} (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (hf : ∀ a : Fin m → ZMod 2, f a = a → a = 0) :
    ∀ v : Fin m → ZMod 2, v ≠ 0 → transposeEquiv f v ≠ v := by
  intro v hv hfix
  let D : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := f.toLinearMap - LinearMap.id
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : f a = a := sub_eq_zero.mp ha
    exact hf a this
  have hsurj : Function.Surjective D := Finite.injective_iff_surjective.mp hinj
  have hex : ∃ i : Fin m, v i ≠ 0 := by
    by_contra hno
    apply hv
    funext i
    by_contra hi
    exact hno ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  obtain ⟨a, ha⟩ := hsurj (Pi.single i 1)
  have hdot1 : Audit.A4037s10.simplexDot (D a) v = v i := by
    rw [ha]
    unfold Audit.A4037s10.simplexDot
    simp [Pi.single_apply]
  have hdot2 : Audit.A4037s10.simplexDot (D a) v = 0 := by
    have hD : D a = f.toLinearMap a - a := rfl
    rw [hD]
    have hsub : Audit.A4037s10.simplexDot (f.toLinearMap a - a) v =
        Audit.A4037s10.simplexDot (f.toLinearMap a) v - Audit.A4037s10.simplexDot a v := by
      unfold Audit.A4037s10.simplexDot
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsub, dot_transpose f.toLinearMap a v]
    change Audit.A4037s10.simplexDot a (transposeEquiv f v) - Audit.A4037s10.simplexDot a v = 0
    rw [hfix, sub_self]
  exact hi (hdot1.symm.trans hdot2)

private lemma m_ge_two_of_fpf {m : ℕ} (hm : 1 ≤ m)
    (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (hf : ∀ v : Fin m → ZMod 2, v ≠ 0 → f v ≠ v) : 2 ≤ m := by
  by_contra hlt
  have hm1 : m = 1 := by omega
  subst hm1
  let e : Fin 1 → ZMod 2 := fun _ => 1
  have he_ne : e ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [e] at this
  have hfe_ne : f e ≠ 0 := by
    intro h0
    have h0' : f e = f 0 := by simpa using h0
    exact he_ne (f.injective h0')
  have hfe_eq : f e = e := by
    funext i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hv : f e 0 ≠ 0 := by
      intro h0
      apply hfe_ne
      funext j
      rw [Subsingleton.elim j 0, h0]
      rfl
    rcases zmod2_cases (f e 0) with h0 | h1
    · exact False.elim (hv h0)
    · exact h1
  exact hf e he_ne hfe_eq

private lemma two_pow_ge_add_two {m : ℕ} (hm : 2 ≤ m) : m + 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma gcSimplexGenerated_iff {m : ℕ} (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (u : Audit.A4037.GcWord (Fin m → ZMod 2)) :
    Audit.A4037.gcSimplexGenerated f.toAddEquiv u ↔
      wordOfGc u ∈ Audit.A4037s10.gottesmanCode m (transposeEquiv f) := by
  unfold Audit.A4037.gcSimplexGenerated Audit.A4037s10.gottesmanCode
  constructor
  · rintro ⟨a, s, t, hu⟩
    refine ⟨a, s, t, fun x => ?_⟩
    have hx := hu x
    have hmul : Audit.A4037.gcSimplexWord a x +
        Audit.A4037.gcMul Audit.A4037.gcOmega (Audit.A4037.gcSimplexWord (f a) x) + (s, t) =
        (Audit.A4037s10.simplexDot a x + s, Audit.A4037s10.simplexDot a (transposeEquiv f x) + t) := by
      unfold Audit.A4037.gcSimplexWord Audit.A4037.gcMul Audit.A4037.gcOmega
      have hdot : Audit.A4037.gcBinaryDot (f a) x = Audit.A4037s10.simplexDot a (transposeEquiv f x) :=
        dot_transpose f.toLinearMap a x
      change (Audit.A4037.gcBinaryDot a x + (0 * Audit.A4037.gcBinaryDot (f a) x + 1 * 0) + s,
        0 + (0 * 0 + 1 * Audit.A4037.gcBinaryDot (f a) x + 1 * 0) + t) = _
      rw [hdot]
      simp [Audit.A4037.gcBinaryDot, Audit.A4037s10.simplexDot]
    change u x = Audit.A4037.gcSimplexWord a x +
        Audit.A4037.gcMul Audit.A4037.gcOmega (Audit.A4037.gcSimplexWord (f a) x) + (s, t) at hx
    rw [hmul] at hx
    change ofGc (u x) = _
    rw [hx]
    rfl
  · rintro ⟨a, s, t, hu⟩
    refine ⟨a, s, t, fun x => ?_⟩
    have hx := congrArg toGc (hu x)
    rw [wordOfGc, toGc_ofGc] at hx
    have hrhs : toGc (Audit.A4037s10.gf4OfBits (Audit.A4037s10.simplexDot a x + s)
        (Audit.A4037s10.simplexDot a (transposeEquiv f x) + t)) =
        (Audit.A4037s10.simplexDot a x + s, Audit.A4037s10.simplexDot a (transposeEquiv f x) + t) :=
      toGc_ofGc (Audit.A4037s10.simplexDot a x + s, Audit.A4037s10.simplexDot a (transposeEquiv f x) + t)
    rw [hrhs] at hx
    rw [hx]
    unfold Audit.A4037.gcSimplexWord Audit.A4037.gcMul Audit.A4037.gcOmega
    have hdot : Audit.A4037.gcBinaryDot (f a) x = Audit.A4037s10.simplexDot a (transposeEquiv f x) :=
      dot_transpose f.toLinearMap a x
    change _ = (Audit.A4037.gcBinaryDot a x + (0 * Audit.A4037.gcBinaryDot (f a) x + 1 * 0) + s,
      0 + (0 * 0 + 1 * Audit.A4037.gcBinaryDot (f a) x + 1 * 0) + t)
    rw [hdot]
    simp [Audit.A4037.gcBinaryDot, Audit.A4037s10.simplexDot]

private lemma m2_exists_weight_three (f : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2))
    (hf : ∀ a : Fin 2 → ZMod 2, f a = a → a = 0) :
    ∃ u : Audit.A4037.GcWord (Fin 2 → ZMod 2),
      Audit.A4037.gcSimplexGenerated f.toAddEquiv u ∧ u ≠ 0 ∧ Audit.A4037.gcWeight u = 3 := by
  let a : Fin 2 → ZMod 2 := Pi.single 0 1
  have ha_ne : a ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [a] at this
  have hfa_ne : f a ≠ 0 := by
    intro h0
    exact ha_ne (f.injective (by simpa using h0))
  have hfa_ne_a : f a ≠ a := fun h => ha_ne (hf a h)
  let u : Audit.A4037.GcWord (Fin 2 → ZMod 2) :=
    fun x => (Audit.A4037.gcBinaryDot a x, Audit.A4037.gcBinaryDot (f a) x)
  have hu_gen : Audit.A4037.gcSimplexGenerated f.toAddEquiv u := by
    refine ⟨a, 0, 0, fun x => ?_⟩
    unfold Audit.A4037.gcSimplexWord Audit.A4037.gcMul Audit.A4037.gcOmega
    change (Audit.A4037.gcBinaryDot a x, Audit.A4037.gcBinaryDot (f a) x) =
      (Audit.A4037.gcBinaryDot a x + (0 * Audit.A4037.gcBinaryDot (f a) x + 1 * 0) + 0,
       0 + (0 * 0 + 1 * Audit.A4037.gcBinaryDot (f a) x + 1 * 0) + 0)
    simp
  have hsupp : Audit.A4037.gcSupport u = Finset.univ.erase 0 := by
    ext x
    simp only [Audit.A4037.gcSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · intro hne hx0
      subst hx0
      apply hne
      simp [u, Audit.A4037.gcBinaryDot]
    · intro hx0 hux0
      apply hx0
      have h1 : Audit.A4037.gcBinaryDot a x = 0 := congrArg Prod.fst hux0
      have h2 : Audit.A4037.gcBinaryDot (f a) x = 0 := congrArg Prod.snd hux0
      have hx00 : x 0 = 0 := by
        unfold Audit.A4037.gcBinaryDot at h1
        simpa [a, Fin.sum_univ_two] using h1
      have hfa1 : f a 1 ≠ 0 := by
        intro hzero
        apply hfa_ne_a
        funext i
        fin_cases i
        · have hfa0 : f a 0 ≠ 0 := by
            intro hz0
            apply hfa_ne
            funext j
            fin_cases j
            · exact hz0
            · exact hzero
          rcases zmod2_cases (f a 0) with h0 | h1
          · exact False.elim (hfa0 h0)
          · exact h1
        · exact hzero
      have hx01 : x 1 = 0 := by
        unfold Audit.A4037.gcBinaryDot at h2
        rw [Fin.sum_univ_two, hx00, mul_zero, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_left hfa1
      funext i
      fin_cases i
      · exact hx00
      · exact hx01
  have hwt : Audit.A4037.gcWeight u = 3 := by
    unfold Audit.A4037.gcWeight
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    decide
  have hne : u ≠ 0 := by
    intro h0
    rw [h0] at hwt
    have : Audit.A4037.gcWeight (0 : Audit.A4037.GcWord (Fin 2 → ZMod 2)) = 0 := by
      simp [Audit.A4037.gcWeight, Audit.A4037.gcSupport]
    omega
  exact ⟨u, hu_gen, hne, hwt⟩

private lemma gcTraceDot_add_left {ι : Type} [Fintype ι] (u v w : Audit.A4037.GcWord ι) :
    Audit.A4037.gcTraceDot (u + v) w =
      Audit.A4037.gcTraceDot u w + Audit.A4037.gcTraceDot v w := by
  unfold Audit.A4037.gcTraceDot Audit.A4037.gcTracePair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ((u i).1 + (v i).1) * (w i).2 + ((u i).2 + (v i).2) * (w i).1 = _
  ring

private lemma gcTraceDot_add_right {ι : Type} [Fintype ι] (u v w : Audit.A4037.GcWord ι) :
    Audit.A4037.gcTraceDot u (v + w) =
      Audit.A4037.gcTraceDot u v + Audit.A4037.gcTraceDot u w := by
  unfold Audit.A4037.gcTraceDot Audit.A4037.gcTracePair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (u i).1 * ((v i).2 + (w i).2) + (u i).2 * ((v i).1 + (w i).1) = _
  ring

private lemma dual_card_eq_of_additive {m : ℕ} (C : Finset (Audit.A4037.GcWord (Fin m → ZMod 2)))
    (hadd : Audit.A4037.gcAdditive (Audit.A4037.gcAsSet C))
    (hself : Audit.A4037.gcSelfOrth (Audit.A4037.gcAsSet C))
    (hcard : C.card = 2 ^ (2 ^ m)) :
    Audit.A4037.gcDual (Audit.A4037.gcAsSet C) = Audit.A4037.gcAsSet C := by
  let S : Submodule (ZMod 2) (Audit.A4037.GcWord (Fin m → ZMod 2)) :=
    { carrier := Audit.A4037.gcAsSet C
      zero_mem' := hadd.1
      add_mem' := fun ha hb => hadd.2 _ ha _ hb
      smul_mem' := fun c _ hx => by
        rcases zmod2_cases c with rfl | rfl
        · simpa using hadd.1
        · simpa using hx }
  let D : Submodule (ZMod 2) (Audit.A4037.GcWord (Fin m → ZMod 2)) :=
    { carrier := Audit.A4037.gcDual (Audit.A4037.gcAsSet C)
      zero_mem' := fun v _ => by
        simp [Audit.A4037.gcTraceDot, Audit.A4037.gcTracePair]
      add_mem' := fun {u v} hu hv w hw => by
        rw [gcTraceDot_add_left, hu w hw, hv w hw, add_zero]
      smul_mem' := fun c _ hu w hw => by
        rcases zmod2_cases c with rfl | rfl
        · simp [Audit.A4037.gcTraceDot, Audit.A4037.gcTracePair]
        · simpa using hu w hw }
  let Φ : Audit.A4037.GcWord (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
    { toFun := fun u =>
        { toFun := fun v => Audit.A4037.gcTraceDot u v.1
          map_add' := fun v w => gcTraceDot_add_right u v.1 w.1
          map_smul' := fun c v => by
            rcases zmod2_cases c with rfl | rfl
            · simp [Audit.A4037.gcTraceDot, Audit.A4037.gcTracePair]
            · simp }
      map_add' := fun u1 u2 => by
        apply LinearMap.ext
        intro v
        exact gcTraceDot_add_left u1 u2 v.1
      map_smul' := fun c u => by
        apply LinearMap.ext
        intro v
        rcases zmod2_cases c with rfl | rfl
        · simp [Audit.A4037.gcTraceDot, Audit.A4037.gcTracePair]
        · simp }
  have hker : LinearMap.ker Φ = D := by
    ext u
    rw [LinearMap.mem_ker]
    constructor
    · intro h v hv
      exact LinearMap.congr_fun h ⟨v, hv⟩
    · intro h
      apply LinearMap.ext
      intro v
      exact h v.1 v.2
  let Ψ : Audit.A4037.GcWord (Fin m → ZMod 2) →ₗ[ZMod 2]
      Module.Dual (ZMod 2) (Audit.A4037.GcWord (Fin m → ZMod 2)) :=
    { toFun := fun u =>
        { toFun := fun v => Audit.A4037.gcTraceDot u v
          map_add' := fun v w => gcTraceDot_add_right u v w
          map_smul' := fun c v => by
            rcases zmod2_cases c with rfl | rfl
            · simp [Audit.A4037.gcTraceDot, Audit.A4037.gcTracePair]
            · simp }
      map_add' := fun u1 u2 => by
        apply LinearMap.ext
        intro v
        exact gcTraceDot_add_left u1 u2 v
      map_smul' := fun c u => by
        apply LinearMap.ext
        intro v
        rcases zmod2_cases c with rfl | rfl
        · simp [Audit.A4037.gcTraceDot, Audit.A4037.gcTracePair]
        · simp }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext i
    have h1 := LinearMap.congr_fun hu (fun j => if j = i then (0, 1) else (0, 0))
    have h2 := LinearMap.congr_fun hu (fun j => if j = i then (1, 0) else (0, 0))
    have hu1 : (u i).1 = 0 := by
      change Audit.A4037.gcTraceDot u (fun j => if j = i then (0, 1) else (0, 0)) = 0 at h1
      unfold Audit.A4037.gcTraceDot Audit.A4037.gcTracePair at h1
      rw [Finset.sum_eq_single i] at h1
      · simpa using h1
      · intro j _ hji
        simp [hji]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hu2 : (u i).2 = 0 := by
      change Audit.A4037.gcTraceDot u (fun j => if j = i then (1, 0) else (0, 0)) = 0 at h2
      unfold Audit.A4037.gcTraceDot Audit.A4037.gcTracePair at h2
      rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hji
        simp [hji]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact Prod.ext hu1 hu2
  have hΨ_surj : Function.Surjective Ψ := by
    have hrankΨ := LinearMap.finrank_range_add_finrank_ker Ψ
    have hkerΨ : LinearMap.ker Ψ = ⊥ := LinearMap.ker_eq_bot.mpr hΨ_inj
    rw [hkerΨ, finrank_bot, add_zero] at hrankΨ
    have htop : LinearMap.range Ψ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrankΨ.trans Subspace.dual_finrank_eq.symm)
    exact LinearMap.range_eq_top.mp htop
  have hΦ_surj : Function.Surjective Φ := by
    intro φ
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective S.subtype S.ker_subtype
    obtain ⟨u, hu⟩ := hΨ_surj (φ.comp g)
    refine ⟨u, ?_⟩
    apply LinearMap.ext
    intro v
    have h1 := LinearMap.congr_fun hu v.1
    have h2 : g (S.subtype v) = v := LinearMap.congr_fun hg v
    change Audit.A4037.gcTraceDot u v.1 = φ v
    calc Audit.A4037.gcTraceDot u v.1
        = (φ.comp g) v.1 := h1
      _ = φ (g (S.subtype v)) := rfl
      _ = φ v := by rw [h2]
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Subspace.dual_finrank_eq, hker] at hrank
  have htot : Module.finrank (ZMod 2) (Audit.A4037.GcWord (Fin m → ZMod 2)) = 2 * 2 ^ m := by
    have h4 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    change Module.finrank (ZMod 2) ((Fin m → ZMod 2) → (ZMod 2 × ZMod 2)) = 2 * 2 ^ m
    rw [Module.finrank_pi_fintype]
    simp [h4, Fintype.card_fin, ZMod.card, mul_comm]
  have hScard : Fintype.card S = 2 ^ (2 ^ m) := by
    have : Fintype.card S = C.card := by
      rw [← Set.ncard_coe_finset C]
      exact Nat.card_eq_fintype_card.symm.trans (Set.ncard_def (Audit.A4037.gcAsSet C)).symm
    omega
  have hSfin : Module.finrank (ZMod 2) S = 2 ^ m := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
    rw [ZMod.card, hScard] at hpow
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow.symm
  have hDfin : Module.finrank (ZMod 2) D = 2 ^ m := by omega
  have hSD : S ≤ D := hself
  have heq : S = D := Submodule.eq_of_le_of_finrank_eq hSD (by omega)
  exact congrArg SetLike.coe heq.symm

theorem solution : Audit.A4037.claim_10 ↔ Audit.A4037s10.claim_1 := by
  constructor
  · intro h m hm f hf
    have hfT : ∀ a : Fin m → ZMod 2, (transposeEquiv f).toAddEquiv a = a → a = 0 := by
      intro a ha
      by_contra hne
      exact transposeEquiv_fpf f (fun v hv => by by_contra hv0; exact hf v hv0 hv) a hne ha
    obtain ⟨C, hCmem, hCcard, hCode⟩ := h m (transposeEquiv f).toAddEquiv hm hfT
    have hGeq : ∀ w : (Fin m → ZMod 2) → Audit.A4037s10.GF4,
        w ∈ Audit.A4037s10.gottesmanCode m f ↔ wordToGc w ∈ C := by
      intro w
      rw [hCmem]
      have htrans : transposeEquiv (transposeEquiv f) = f := by
        apply LinearEquiv.ext
        intro x
        funext i
        have h1 := dot_transpose (transposeEquiv f).toLinearMap (Pi.single i 1) x
        have h2 := dot_transpose f.toLinearMap x (Pi.single i 1)
        have hsymm : ∀ a b : Fin m → ZMod 2,
            Audit.A4037s10.simplexDot a b = Audit.A4037s10.simplexDot b a := by
          intro a b
          unfold Audit.A4037s10.simplexDot
          apply Finset.sum_congr rfl
          intro j _
          exact mul_comm _ _
        have hdot : ∀ y : Fin m → ZMod 2, Audit.A4037s10.simplexDot (Pi.single i 1) y = y i := by
          intro y
          unfold Audit.A4037s10.simplexDot
          simp [Pi.single_apply]
        have heq : Audit.A4037s10.simplexDot (Pi.single i 1) (transposeEquiv (transposeEquiv f) x) =
            Audit.A4037s10.simplexDot (Pi.single i 1) (f x) := by
          change Audit.A4037s10.simplexDot (Pi.single i 1) (transposeMap (transposeEquiv f).toLinearMap x) = _
          rw [← h1]
          change Audit.A4037s10.simplexDot (transposeEquiv f (Pi.single i 1)) x = _
          rw [hsymm]
          change Audit.A4037s10.simplexDot x (transposeMap f.toLinearMap (Pi.single i 1)) = _
          rw [← h2, hsymm]
          rfl
        simpa [hdot] using heq
      have hiff := gcSimplexGenerated_iff (transposeEquiv f) (wordToGc w)
      rw [wordOfGc_wordToGc, htrans] at hiff
      exact hiff.symm
    obtain ⟨_, hadd, hself, _, hdist, hk0⟩ := hCode
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨(hGeq _).mpr hadd.1, fun u hu v hv => ?_⟩
      rw [hGeq, wordToGc_add]
      exact hadd.2 _ ((hGeq u).mp hu) _ ((hGeq v).mp hv)
    · intro u hu v hv
      rw [traceInner_eq_gcTraceDot]
      exact hself ((hGeq u).mp hu) _ ((hGeq v).mp hv)
    · have hbij : Nat.card (Audit.A4037s10.gottesmanCode m f) = C.card := by
        rw [← Set.ncard_coe_finset C, Set.ncard_def]
        refine Nat.card_congr ?_
        exact
          { toFun := fun ⟨w, hw⟩ => ⟨wordToGc w, (hGeq w).mp hw⟩
            invFun := fun ⟨u, hu⟩ => ⟨wordOfGc u, (hGeq (wordOfGc u)).mpr (by rwa [wordToGc_wordOfGc])⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext (wordOfGc_wordToGc w)
            right_inv := fun ⟨u, _⟩ => Subtype.ext (wordToGc_wordOfGc u) }
      rw [hbij, hCcard]
    · intro w hw hne hor
      have hw_dual : wordToGc w ∈ Audit.A4037.gcDual (Audit.A4037.gcAsSet C) := by
        intro v hv
        have hvG : wordOfGc v ∈ Audit.A4037s10.gottesmanCode m f :=
          (hGeq _).mpr (by rwa [wordToGc_wordOfGc])
        have h0 := hw (wordOfGc v) hvG
        rw [traceInner_eq_gcTraceDot, wordToGc_wordOfGc] at h0
        exact h0
      rw [hammingWeight_eq_gcWeight]
      rcases hor with hnot | heq2
      · exact hdist (wordToGc w) hw_dual (fun hmem => hnot ((hGeq w).mpr hmem))
      · have hkzero : 2 ^ m - m - 2 = 0 := by omega
        obtain ⟨heqDual, hmin⟩ := hk0 hkzero
        have hwC : wordToGc w ∈ Audit.A4037.gcAsSet C := heqDual ▸ hw_dual
        have hne' : wordToGc w ≠ 0 := by
          intro h0
          apply hne
          have := congrArg wordOfGc h0
          rwa [wordOfGc_wordToGc] at this
        exact hmin.2 (wordToGc w) hwC hne'
  · intro h m f hm hf
    let fL := addEquivToLin f
    have hfL : ∀ a : Fin m → ZMod 2, fL a = a → a = 0 := hf
    have hfT : ∀ v : Fin m → ZMod 2, v ≠ 0 → transposeEquiv fL v ≠ v := transposeEquiv_fpf fL hfL
    have hm2 : 2 ≤ m := m_ge_two_of_fpf hm (transposeEquiv fL) hfT
    have h2pow : m + 2 ≤ 2 ^ m := two_pow_ge_add_two hm2
    obtain ⟨hadd, hself, hcard, hdist⟩ := h m hm (transposeEquiv fL) hfT
    let C : Finset (Audit.A4037.GcWord (Fin m → ZMod 2)) :=
      Finset.univ.filter (fun u => Audit.A4037.gcSimplexGenerated f u)
    have hCmem : ∀ u, u ∈ C ↔ Audit.A4037.gcSimplexGenerated f u := by
      intro u
      simp [C]
    have hCiffG : ∀ u, u ∈ C ↔ wordOfGc u ∈ Audit.A4037s10.gottesmanCode m (transposeEquiv fL) := by
      intro u
      rw [hCmem]
      exact gcSimplexGenerated_iff fL u
    have hCcard : C.card = 2 ^ (m + 2) := by
      have hbij : Nat.card (Audit.A4037s10.gottesmanCode m (transposeEquiv fL)) = C.card := by
        rw [← Set.ncard_coe_finset C, Set.ncard_def]
        refine Nat.card_congr ?_
        exact
          { toFun := fun ⟨w, hw⟩ => ⟨wordToGc w, (hCiffG (wordToGc w)).mpr (by rwa [wordOfGc_wordToGc])⟩
            invFun := fun ⟨u, hu⟩ => ⟨wordOfGc u, (hCiffG u).mp hu⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext (wordOfGc_wordToGc w)
            right_inv := fun ⟨u, _⟩ => Subtype.ext (wordToGc_wordOfGc u) }
      omega
    have haddC : Audit.A4037.gcAdditive (Audit.A4037.gcAsSet C) := by
      refine ⟨(hCiffG 0).mpr hadd.1, fun u hu v hv => ?_⟩
      change u ∈ C at hu
      change v ∈ C at hv
      change u + v ∈ C
      rw [hCiffG] at hu hv ⊢
      have hsum : wordOfGc (u + v) = Audit.A4037s10.vecAdd (wordOfGc u) (wordOfGc v) := by
        have := congrArg wordOfGc (wordToGc_add (wordOfGc u) (wordOfGc v))
        rw [wordOfGc_wordToGc, wordToGc_wordOfGc, wordToGc_wordOfGc] at this
        exact this.symm
      rw [hsum]
      exact hadd.2 _ hu _ hv
    have hselfC : Audit.A4037.gcSelfOrth (Audit.A4037.gcAsSet C) := by
      intro u hu v hv
      have hu' := (hCiffG u).mp hu
      have hv' := (hCiffG v).mp hv
      have h0 := hself _ hu' _ hv'
      rw [traceInner_eq_gcTraceDot, wordToGc_wordOfGc, wordToGc_wordOfGc] at h0
      exact h0
    have hcard_idx : Fintype.card (Audit.A4037.gcBinaryWord m) = 2 ^ m := by
      change Fintype.card (Fin m → ZMod 2) = 2 ^ m
      simp [Fintype.card_fin, ZMod.card]
    refine ⟨C, hCmem, hCcard, ?_⟩
    refine ⟨by rw [hcard_idx]; omega, haddC, hselfC, ?_, ?_, ?_⟩
    · rw [hcard_idx]
      have hsub : 2 ^ m - (2 ^ m - m - 2) = m + 2 := by omega
      rw [hsub, hCcard]
    · intro u hu hnotC
      have hu_dual : wordOfGc u ∈ Audit.A4037s10.dualCode (Audit.A4037s10.gottesmanCode m (transposeEquiv fL)) := by
        intro v hv
        have hvC : wordToGc v ∈ C := (hCiffG (wordToGc v)).mpr (by rwa [wordOfGc_wordToGc])
        rw [traceInner_eq_gcTraceDot, wordToGc_wordOfGc]
        exact hu (wordToGc v) hvC
      have hne : wordOfGc u ≠ Audit.A4037s10.vecZero := by
        intro h0
        apply hnotC
        have : u = 0 := by
          have := congrArg wordToGc h0
          rwa [wordToGc_wordOfGc] at this
        subst this
        exact haddC.1
      have hnotG : wordOfGc u ∉ Audit.A4037s10.gottesmanCode m (transposeEquiv fL) :=
        fun hmem => hnotC ((hCiffG u).mpr hmem)
      have hwt := hdist (wordOfGc u) hu_dual hne (Or.inl hnotG)
      rwa [hammingWeight_eq_gcWeight, wordToGc_wordOfGc] at hwt
    · intro hk0
      have heq2m : 2 ^ m = m + 2 := by omega
      have hdualEq : Audit.A4037.gcDual (Audit.A4037.gcAsSet C) = Audit.A4037.gcAsSet C :=
        dual_card_eq_of_additive C haddC hselfC (by rw [hCcard, heq2m])
      refine ⟨hdualEq, ?_, ?_⟩
      · have hm_eq2 : m = 2 := by
          by_contra hne2
          have hm3 : 3 ≤ m := by omega
          have hgt : ∀ k : ℕ, 3 ≤ k → k + 2 < 2 ^ k := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => decide
            | succ n hn ih =>
              rw [pow_succ]
              omega
          have hlt := hgt m hm3
          omega
        subst hm_eq2
        obtain ⟨u, hgen, hne, hwt⟩ := m2_exists_weight_three fL hfL
        exact ⟨u, (hCmem u).mpr hgen, hne, hwt⟩
      · intro u hu hne
        have hu_dual : wordOfGc u ∈ Audit.A4037s10.dualCode (Audit.A4037s10.gottesmanCode m (transposeEquiv fL)) := by
          intro v hv
          have hvC : wordToGc v ∈ C := (hCiffG (wordToGc v)).mpr (by rwa [wordOfGc_wordToGc])
          rw [traceInner_eq_gcTraceDot, wordToGc_wordOfGc]
          exact hselfC hu (wordToGc v) hvC
        have hne' : wordOfGc u ≠ Audit.A4037s10.vecZero := by
          intro h0
          apply hne
          have := congrArg wordToGc h0
          rwa [wordToGc_wordOfGc] at this
        have hwt := hdist (wordOfGc u) hu_dual hne' (Or.inr heq2m)
        rwa [hammingWeight_eq_gcWeight, wordToGc_wordOfGc] at hwt

end Sub.S6280
