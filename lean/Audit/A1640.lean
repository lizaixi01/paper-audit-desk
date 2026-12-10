import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Extreme
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Convert

set_option autoImplicit false

namespace Audit.A1640

open scoped Classical

/-- A finite matroid on `Fin N` given by independent sets. -/
structure FinMatroid (N : ℕ) where
  indep : Finset (Fin N) → Prop
  empty_indep : indep ∅
  subset_indep : ∀ {I J : Finset (Fin N)}, I ⊆ J → indep J → indep I
  exchange : ∀ {I J : Finset (Fin N)}, indep I → indep J → I.card < J.card →
    ∃ j ∈ J \ I, indep (insert j I)

/-- `B` is a basis of `M` if it is a maximal independent subset. -/
def isBasis {N : ℕ} (M : FinMatroid N) (B : Finset (Fin N)) : Prop :=
  M.indep B ∧ ∀ I : Finset (Fin N), M.indep I → B ⊆ I → I = B

/-- The finite set of all bases of `M`. -/
noncomputable def basesFinset {N : ℕ} (M : FinMatroid N) : Finset (Finset (Fin N)) :=
  Finset.univ.filter (fun B => isBasis M B)

/-- The rank function `rk_M(T) = max { |T ∩ B| : B ∈ B(M) }`. -/
noncomputable def matroidRankFun {N : ℕ} (M : FinMatroid N) (T : Finset (Fin N)) : ℕ :=
  (basesFinset M).sup (fun B => (T ∩ B).card)

/-- The rank `rk(M) = rk_M([N])`. -/
noncomputable def matroidRank {N : ℕ} (M : FinMatroid N) : ℕ :=
  matroidRankFun M Finset.univ

/-- Isomorphism of two finite matroids on `Fin N`. -/
def matroidIso {N : ℕ} (M1 M2 : FinMatroid N) : Prop :=
  ∃ σ : Equiv.Perm (Fin N), ∀ I : Finset (Fin N), M1.indep I ↔ M2.indep (I.map σ.toEmbedding)

/-- Transport a `FinMatroid` along an equality of ground-set sizes. -/
def castMatroid {N1 N2 : ℕ} (h : N1 = N2) (M : FinMatroid N1) : FinMatroid N2 :=
  h ▸ M

/-- The empty matroid on 0 elements. -/
def emptyMatroid : FinMatroid 0 where
  indep _ := True
  empty_indep := trivial
  subset_indep := fun _ _ => trivial
  exchange := by
    intro I J _ _ hcard
    have hI : I = ∅ := Subsingleton.elim I ∅
    have hJ : J = ∅ := Subsingleton.elim J ∅
    simp [hI, hJ] at hcard

/-- The uniform matroid `U_{k, N}` on `Fin N` of rank `min k N`. -/
def uniformMatroid (k N : ℕ) : FinMatroid N where
  indep I := I.card ≤ k
  empty_indep := by simp
  subset_indep := by
    intro I J hIJ hJ
    exact le_trans (Finset.card_le_card hIJ) hJ
  exchange := by
    intro I J _ hJ hcard
    have hne : (J \ I).Nonempty := Finset.sdiff_nonempty.mpr (fun hJI =>
      not_le_of_gt hcard (Finset.card_le_card hJI))
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, hj, ?_⟩
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    rw [Finset.card_insert_of_notMem hjI]
    exact le_trans (Nat.succ_le_of_lt hcard) hJ

/-- The Schubert matroid `SM_N(S)` on `Fin N` via the tail-cardinality characterization
    equivalent to `I ⊆ B` for some basis `B ≤ S`. -/
def schubertMatroid (N : ℕ) (S : Finset (Fin N)) : FinMatroid N where
  indep I := ∀ x : Fin N, (I.filter (fun y => x ≤ y)).card ≤ (S.filter (fun y => x ≤ y)).card
  empty_indep := by
    intro x
    simp
  subset_indep := by
    intro I J hIJ hJ x
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hIJ)) (hJ x)
  exchange := by
    intro I J hI hJ hcard
    have hne : (J \ I).Nonempty := Finset.sdiff_nonempty.mpr (fun hJI =>
      not_le_of_gt hcard (Finset.card_le_card hJI))
    refine ⟨(J \ I).min' hne, Finset.min'_mem (J \ I) hne, ?_⟩
    intro x
    set j := (J \ I).min' hne
    have hjI : j ∉ I := (Finset.mem_sdiff.mp (Finset.min'_mem (J \ I) hne)).2
    by_cases hxj : x ≤ j
    · have hlt_sub : J.filter (fun y => ¬ x ≤ y) ⊆ I.filter (fun y => ¬ x ≤ y) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨?_, hy.2⟩
        by_contra hyI
        have hyJI : y ∈ J \ I := Finset.mem_sdiff.mpr ⟨hy.1, hyI⟩
        have hjle : j ≤ y := Finset.min'_le (J \ I) y hyJI
        exact hy.2 (le_trans hxj hjle)
      have hlt_card : (J.filter (fun y => ¬ x ≤ y)).card ≤ (I.filter (fun y => ¬ x ≤ y)).card :=
        Finset.card_le_card hlt_sub
      have hI_split := Finset.card_filter_add_card_filter_not (s := I) (p := fun y => x ≤ y)
      have hJ_split := Finset.card_filter_add_card_filter_not (s := J) (p := fun y => x ≤ y)
      have hlt_tail : (I.filter (fun y => x ≤ y)).card < (J.filter (fun y => x ≤ y)).card := by omega
      have hle_S : (I.filter (fun y => x ≤ y)).card + 1 ≤ (S.filter (fun y => x ≤ y)).card :=
        Nat.succ_le_of_lt (lt_of_lt_of_le hlt_tail (hJ x))
      simp only [Finset.filter_insert, hxj, ↓reduceIte]
      rw [Finset.card_insert_of_notMem]
      · exact hle_S
      · simp [hjI]
    · simp only [Finset.filter_insert, hxj, ↓reduceIte]
      exact hI x

/-- Direct sum `M1 ⊕ M2` on `Fin (N1 + N2)`. -/
def directSumMatroid {N1 N2 : ℕ} (M1 : FinMatroid N1) (M2 : FinMatroid N2) :
    FinMatroid (N1 + N2) where
  indep I :=
    M1.indep (Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ I)) ∧
    M2.indep (Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ I))
  empty_indep := by
    constructor
    · simpa using M1.empty_indep
    · simpa using M2.empty_indep
  subset_indep := by
    intro I J hIJ hJ
    constructor
    · refine M1.subset_indep ?_ hJ.1
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hIJ hi.2⟩
    · refine M2.subset_indep ?_ hJ.2
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hIJ hj.2⟩
  exchange := by
    intro I J hI hJ hcard
    set I1 := Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ I)
    set I2 := Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ I)
    set J1 := Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ J)
    set J2 := Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ J)
    have hsplit : ∀ K : Finset (Fin (N1 + N2)),
        (Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).card +
        (Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).card = K.card := by
      intro K
      have hdisj : Disjoint
          ((Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).map (Fin.castAddEmb N2))
          ((Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).map (Fin.natAddEmb N1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨j, _, hEq⟩
        have hlt : i.1 < N1 := i.2
        have hv : i.1 = N1 + j.1 := congrArg Fin.val hEq.symm
        omega
      have hunion :
          ((Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).map (Fin.castAddEmb N2)) ∪
          ((Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).map (Fin.natAddEmb N1)) = K := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact hi
          · exact hj
        · intro hx
          by_cases hlt : x.1 < N1
          · left
            refine ⟨⟨x.1, hlt⟩, ?_, ?_⟩
            · convert hx using 1
              ext
              rfl
            · ext
              rfl
          · right
            refine ⟨⟨x.1 - N1, by omega⟩, ?_, ?_⟩
            · convert hx using 1
              ext
              change N1 + (x.1 - N1) = x.1
              omega
            · ext
              change N1 + (x.1 - N1) = x.1
              omega
      calc
        (Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).card +
            (Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).card
          = (((Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).map (Fin.castAddEmb N2)) ∪
              ((Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).map (Fin.natAddEmb N1))).card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
        _ = K.card := by rw [hunion]
    have hIcard : I1.card + I2.card = I.card := hsplit I
    have hJcard : J1.card + J2.card = J.card := hsplit J
    by_cases h1 : I1.card < J1.card
    · obtain ⟨i, hi, hi_ind⟩ := M1.exchange hI.1 hJ.1 h1
      rw [Finset.mem_sdiff] at hi
      refine ⟨Fin.castAdd N2 i, ?_, ?_, ?_⟩
      · rw [Finset.mem_sdiff]
        exact ⟨(Finset.mem_filter.mp hi.1).2, fun hmem => hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)⟩
      · convert hi_ind using 1
        ext a
        simp [I1, Fin.castAdd_inj]
      · convert hI.2 using 1
        ext b
        simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro (hEq | hb)
          · exfalso
            have hv : (Fin.natAdd N1 b).1 = (Fin.castAdd N2 i).1 := congrArg Fin.val hEq
            simp at hv
            omega
          · exact hb
        · intro hb
          exact Or.inr hb
    · have h2 : I2.card < J2.card := by omega
      obtain ⟨j, hj, hj_ind⟩ := M2.exchange hI.2 hJ.2 h2
      rw [Finset.mem_sdiff] at hj
      refine ⟨Fin.natAdd N1 j, ?_, ?_, ?_⟩
      · rw [Finset.mem_sdiff]
        exact ⟨(Finset.mem_filter.mp hj.1).2, fun hmem => hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)⟩
      · convert hI.1 using 1
        ext a
        simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro (hEq | ha)
          · exfalso
            have hv : (Fin.castAdd N2 a).1 = (Fin.natAdd N1 j).1 := congrArg Fin.val hEq
            simp at hv
            omega
          · exact ha
        · intro ha
          exact Or.inr ha
      · convert hj_ind using 1
        ext b
        simp [I2, Fin.natAdd_inj]

/-- The defining subset S of the (a, b)-Catalan matroid C_n^{a,b} on [n(a+b)],
    corresponding to run-length sequence (a, b, ..., a, b) of length 2n. -/
def catalanSet (n a b : ℕ) : Finset (Fin (n * (a + b))) :=
  Finset.univ.filter (fun i => a ≤ i.1 % (a + b))

/-- The (a, b)-Catalan matroid C_n^{a,b} on Fin (n * (a + b)). -/
def catalanMatroid (n a b : ℕ) : FinMatroid (n * (a + b)) :=
  schubertMatroid (n * (a + b)) (catalanSet n a b)

/-- The standard Catalan matroid `C_n = C_n^{1,1}` on `Fin (2 * n)`. -/
def catalanMatroidStd (n : ℕ) : FinMatroid (2 * n) :=
  schubertMatroid (2 * n) (Finset.univ.filter (fun i : Fin (2 * n) => i.1 % 2 = 1))

/-- Notched rectangle Schubert matroid `SM_{r1+r2+r3+r4}(S)` with `r(S) = (r1, r2, r3, r4)`. -/
def notchedSet (r1 r2 r3 r4 : ℕ) : Finset (Fin (r1 + r2 + r3 + r4)) :=
  Finset.univ.filter (fun i => (r1 ≤ i.1 ∧ i.1 < r1 + r2) ∨ r1 + r2 + r3 ≤ i.1)

def notchedMatroid (r1 r2 r3 r4 : ℕ) : FinMatroid (r1 + r2 + r3 + r4) :=
  schubertMatroid (r1 + r2 + r3 + r4) (notchedSet r1 r2 r3 r4)

/-- Direct sum of a list of uniform matroids U_{k, m} for (k, m) ∈ L. -/
def directSumUniformList : (L : List (ℕ × ℕ)) → FinMatroid (L.map Prod.snd).sum
  | [] => emptyMatroid
  | (k, m) :: rest => directSumMatroid (uniformMatroid k m) (directSumUniformList rest)

/-- Direct sum of a list of standard Catalan matroids `C_m` for `m ∈ ps`. -/
def directSumCatalanList : (ps : List ℕ) → FinMatroid (ps.map (fun m => 2 * m)).sum
  | [] => emptyMatroid
  | m :: rest => directSumMatroid (catalanMatroidStd m) (directSumCatalanList rest)

/-- Helper sum lemma for scaling a list of parts. -/
theorem listMapMulSum (c : ℕ) : ∀ ps : List ℕ, (ps.map (fun m => m * c)).sum = ps.sum * c
  | [] => by simp
  | m :: rest => by
    simp [listMapMulSum c rest, add_mul]

/-- Helper sum lemma for `2 * m`. -/
theorem listMapTwoMulSum : ∀ ps : List ℕ, (ps.map (fun m => 2 * m)).sum = 2 * ps.sum
  | [] => by simp
  | m :: rest => by
    simp [listMapTwoMulSum rest, mul_add]

/-- Direct sum `U_λ^{a,b} = ⊕_i U_{λ_i b, λ_i(a+b)}` on `Fin (n * (a + b))` for `λ ⊢ n`. -/
def directSumUniformPart (n a b : ℕ) (lam : Nat.Partition n) : FinMatroid (n * (a + b)) :=
  let ps := lam.parts.sort (· ≥ ·)
  have hsum : ((ps.map (fun m => (m * b, m * (a + b)))).map Prod.snd).sum = n * (a + b) := by
    have h1 : (ps.map (fun m => (m * b, m * (a + b)))).map Prod.snd = ps.map (fun m => m * (a + b)) := by
      simp [List.map_map]
    rw [h1, listMapMulSum (a + b) ps]
    have hps : ps.sum = n := by
      rw [← Multiset.sum_coe]
      simpa [ps] using lam.parts_sum
    rw [hps]
  castMatroid hsum (directSumUniformList (ps.map (fun m => (m * b, m * (a + b)))))

/-- Direct sum `U_λ = ⊕_i U_{λ_i, 2 λ_i}` on `Fin (2 * n)` for `λ ⊢ n`. -/
def directSumUniformPartStd (n : ℕ) (lam : Nat.Partition n) : FinMatroid (2 * n) :=
  let ps := lam.parts.sort (· ≥ ·)
  have hsum : ((ps.map (fun m => (m, 2 * m))).map Prod.snd).sum = 2 * n := by
    have h1 : (ps.map (fun m => (m, 2 * m))).map Prod.snd = ps.map (fun m => 2 * m) := by
      simp [List.map_map]
    rw [h1, listMapTwoMulSum ps]
    have hps : ps.sum = n := by
      rw [← Multiset.sum_coe]
      simpa [ps] using lam.parts_sum
    rw [hps]
  castMatroid hsum (directSumUniformList (ps.map (fun m => (m, 2 * m))))

/-- Direct sum `C_λ = ⊕_i C_{λ_i}` on `Fin (2 * n)` for `λ ⊢ n`. -/
def directSumCatalanPart (n : ℕ) (lam : Nat.Partition n) : FinMatroid (2 * n) :=
  let ps := lam.parts.sort (· ≥ ·)
  have hsum : (ps.map (fun m => 2 * m)).sum = 2 * n := by
    rw [listMapTwoMulSum ps]
    have hps : ps.sum = n := by
      rw [← Multiset.sum_coe]
      simpa [ps] using lam.parts_sum
    rw [hps]
  castMatroid hsum (directSumCatalanList ps)

/-- A matroid on `Fin N` is a direct sum of uniform matroids if it is isomorphic to
    `⊕_{(k, m) ∈ L} U_{k, m}` with `k ≤ m` and `∑ m = N`. -/
def isDirectSumOfUniform {N : ℕ} (M : FinMatroid N) : Prop :=
  ∃ (L : List (ℕ × ℕ)) (h : (L.map Prod.snd).sum = N),
    (∀ p ∈ L, p.1 ≤ p.2) ∧ matroidIso M (castMatroid h (directSumUniformList L))

/-- Standard basis vector `e_B ∈ ℝ^N`. -/
def basisVec {N : ℕ} (B : Finset (Fin N)) : Fin N → ℝ :=
  fun i => if i ∈ B then 1 else 0

/-- The matroid base polytope `P(M) = conv { e_B : B ∈ B(M) } ⊆ ℝ^N`. -/
def matroidPolytope {N : ℕ} (M : FinMatroid N) : Set (Fin N → ℝ) :=
  convexHull ℝ {x : Fin N → ℝ | ∃ B : Finset (Fin N), isBasis M B ∧ x = basisVec B}

/-- Pointwise indicator function of a subset `X ⊆ ℝ^N` with values in `ℝ`. -/
noncomputable def setIndicator {N : ℕ} (X : Set (Fin N → ℝ)) : (Fin N → ℝ) → ℝ :=
  fun x => if x ∈ X then 1 else 0

/-- Labeled indicator function `\overline{1}(P(M))` of a matroid polytope. -/
noncomputable def matroidIndicator {N : ℕ} (M : FinMatroid N) : (Fin N → ℝ) → ℝ :=
  setIndicator (matroidPolytope M)

/-- Symmetrized (`S_N`-averaged) indicator function representing the isomorphism class `[M]`. -/
noncomputable def symMatroidIndicator {N : ℕ} (M : FinMatroid N) : (Fin N → ℝ) → ℝ :=
  fun x => ((1 : ℝ) / (Nat.factorial N : ℝ)) *
    ∑ σ : Equiv.Perm (Fin N), matroidIndicator M (x ∘ σ)

/-- The labeled polytope of all matroids `\overline{\Omega}_{k, N}`, realized in the space of
    polytope indicator functions (linearly isomorphic to the Schubert coordinate realization). -/
def labeledMatroidPolytope (k N : ℕ) : Set ((Fin N → ℝ) → ℝ) :=
  convexHull ℝ {f : (Fin N → ℝ) → ℝ | ∃ M : FinMatroid N, matroidRank M = k ∧ f = matroidIndicator M}

/-- The unlabeled polytope of all matroids `\Omega_{k, N}`, realized in the space of
    symmetrized indicator functions. -/
def unlabeledMatroidPolytope (k N : ℕ) : Set ((Fin N → ℝ) → ℝ) :=
  convexHull ℝ {f : (Fin N → ℝ) → ℝ | ∃ M : FinMatroid N, matroidRank M = k ∧ f = symMatroidIndicator M}

/-- Relative interior of a convex set `P` in a real vector space (invariant under linear
    isomorphism and agreeing with `intrinsicInterior` for finite-dimensional polytopes). -/
def isRelInterior {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V) (x : V) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, ∃ z ∈ P, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ x = (1 - θ) • y + θ • z

/-- Partition centralizer size `z_λ = ∏_{i=1}^n i^{α_i} α_i!`. -/
def zLambda {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (lam.parts.count i) * Nat.factorial (lam.parts.count i)

/-- Multinomial count of permutations of parts of `λ`, `p(λ) = ℓ(λ)! / ∏ α_i!`, over `ℚ`. -/
def pLambdaQ {n : ℕ} (lam : Nat.Partition n) : ℚ :=
  (Nat.factorial lam.parts.card : ℚ) /
    (∏ i ∈ Finset.Icc 1 n, (Nat.factorial (lam.parts.count i) : ℚ))

/-- A valuative invariant on all finite matroids taking values in an abelian group `A`. -/
def isValuativeInvariant {A : Type} [AddCommGroup A]
    (f : ∀ {N : ℕ}, FinMatroid N → A) : Prop :=
  (∀ {N : ℕ} (M1 M2 : FinMatroid N), matroidIso M1 M2 → f M1 = f M2) ∧
  (∀ (k N m : ℕ) (Ms : Fin m → FinMatroid N) (cs : Fin m → ℤ),
    (∀ i, matroidRank (Ms i) = k) →
    (∀ x : Fin N → ℝ, ∑ i : Fin m, (cs i : ℝ) * matroidIndicator (Ms i) x = 0) →
    ∑ i : Fin m, cs i • f (Ms i) = 0)

/-- Greedy filling algorithm `|F_S(w)|` of Fan and Guo (Theorem 2.1). -/
def fillingAux {N : ℕ} : List (Fin N) → Finset (Fin N) → ℕ
  | [], _ => 0
  | x :: xs, emptyBoxes =>
    let candidates := emptyBoxes.filter (fun row => x ≤ row)
    if h : candidates.Nonempty then
      1 + fillingAux xs (emptyBoxes.erase (candidates.min' h))
    else
      fillingAux xs emptyBoxes

def fillingSize {N : ℕ} (S : Finset (Fin N)) (w : List (Fin N)) : ℕ :=
  fillingAux w S

/-- Cyclically shifted Catalan matroid polytope `P(C_{n, m})` for `m ∈ {0, ..., n-1}`. -/
def shiftedCatalanPolytope (n m : ℕ) : Set (Fin (2 * n) → ℝ) :=
  {x : Fin (2 * n) → ℝ |
    (fun i : Fin (2 * n) => x ⟨(i.1 + 2 * m) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) ∈
      matroidPolytope (catalanMatroidStd n)}

/-- Intersection `Q(A) = ⋂_{j ∈ A} P(C_{n, j-1})` for `A ⊆ Fin n`. -/
def QSet (n : ℕ) (A : Finset (Fin n)) : Set (Fin (2 * n) → ℝ) :=
  ⋂ j ∈ A, shiftedCatalanPolytope n j.1

/-- Consecutive differences of a sorted list of naturals. -/
def listGapsAux : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: listGapsAux (b :: rest)

/-- Circular gap multiset `λ(A)` on the cycle `1, ..., n` (represented on `Fin n`). -/
def circularGaps (n : ℕ) (A : Finset (Fin n)) : Multiset ℕ :=
  match (A.sort (· ≤ ·)).map Fin.val with
  | [] => 0
  | a :: rest =>
    let last := (a :: rest).getLast (List.cons_ne_nil a rest)
    ↑((n + a - last) :: listGapsAux (a :: rest))

/-- Ehrhart lattice-point count `i(P, t) = |t P ∩ ℤ^N|`. -/
noncomputable def ehrhartCount {N : ℕ} (P : Set (Fin N → ℝ)) (t : ℕ) : ℕ :=
  Set.ncard {z : Fin N → ℤ | ∃ x ∈ P, ∀ j : Fin N, (z j : ℝ) = (t : ℝ) * x j}

/-- Projection from `ℝ^N` to `ℝ^{N-1}` dropping the last coordinate, used to compute
    the relative (N-1)-dimensional volume of a matroid polytope in {x : ∑ x_i = k}. -/
def projLast (N : ℕ) (x : Fin N → ℝ) : Fin (N - 1) → ℝ :=
  fun i => x ⟨i.1, by have := i.2; omega⟩

/-- Number of descents of a permutation `σ ∈ S_m`. -/
def descentCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => ∃ h : i.1 + 1 < m, σ ⟨i.1 + 1, h⟩ < σ i)).card

/-- Eulerian number `A(m, k)` counting permutations of `[m]` with exactly `k - 1` descents. -/
def eulerianNumber (m k : ℕ) : ℕ :=
  if k = 0 then 0 else
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => descentCount σ = k - 1)).card

/-- Tutte polynomial `T_M(x, y) ∈ ℚ[x, y]` (with `X 0 = x`, `X 1 = y`). -/
noncomputable def tuttePoly {N : ℕ} (M : FinMatroid N) : MvPolynomial (Fin 2) ℚ :=
  ∑ A : Finset (Fin N),
    (MvPolynomial.X 0 - 1) ^ (matroidRank M - matroidRankFun M A) *
    (MvPolynomial.X 1 - 1) ^ (A.card - matroidRankFun M A)

/-- `F` is a flat of `M` if adding any element outside `F` strictly increases rank. -/
def isFlat {N : ℕ} (M : FinMatroid N) (F : Finset (Fin N)) : Prop :=
  ∀ e : Fin N, e ∉ F → matroidRankFun M F < matroidRankFun M (insert e F)

/-- The finite lattice of flats `L(M)`. -/
noncomputable def flatsFinset {N : ℕ} (M : FinMatroid N) : Finset (Finset (Fin N)) :=
  Finset.univ.filter (fun F => isFlat M F)

/-- Mobius function `μ(F, G)` on the lattice of flats `L(M)` via structural recursion on fuel. -/
noncomputable def mobiusAux {N : ℕ} (M : FinMatroid N) (F G : Finset (Fin N)) : ℕ → ℤ
  | 0 => if F = G then 1 else 0
  | d + 1 =>
    if F = G then 1
    else if F ⊆ G then
      - ∑ H ∈ (flatsFinset M).filter (fun H => F ⊆ H ∧ H ⊂ G), mobiusAux M F H d
    else 0

/-- Characteristic polynomial `χ_{[F, G]}(t)` of the interval `[F, G]` in `L(M)`. -/
noncomputable def charPolyInterval {N : ℕ} (M : FinMatroid N) (F G : Finset (Fin N)) : Polynomial ℚ :=
  ∑ H ∈ (flatsFinset M).filter (fun H => F ⊆ H ∧ H ⊆ G),
    Polynomial.C (mobiusAux M F H N : ℚ) * Polynomial.X ^ (matroidRankFun M G - matroidRankFun M H)

/-- Kazhdan-Lusztig polynomial `P_{[F, G]}(t)` on an interval `[F, G]` in `L(M)`. -/
noncomputable def klPolyAux {N : ℕ} (M : FinMatroid N) (F G : Finset (Fin N)) : ℕ → Polynomial ℚ
  | 0 => if F = G then 1 else 0
  | d + 1 =>
    if F = G then 1
    else if F ⊆ G then
      let rhs : Polynomial ℚ :=
        ∑ H ∈ (flatsFinset M).filter (fun H => F ⊂ H ∧ H ⊆ G),
          charPolyInterval M F H * klPolyAux M H G d
      let rkDiff := matroidRankFun M G - matroidRankFun M F
      ∑ j ∈ Finset.range ((rkDiff + 1) / 2), Polynomial.C (-(rhs.coeff j)) * Polynomial.X ^ j
    else 0

/-- Kazhdan-Lusztig polynomial `P_M(t)` of a loopless matroid `M`. -/
noncomputable def klPoly {N : ℕ} (M : FinMatroid N) : Polynomial ℚ :=
  klPolyAux M ∅ Finset.univ N

/-- Inverse Kazhdan-Lusztig polynomial `Q_{[F, G]}(t)` on an interval `[F, G]` in `L(M)`. -/
noncomputable def invKlPolyAux {N : ℕ} (M : FinMatroid N) (F G : Finset (Fin N)) : ℕ → Polynomial ℚ
  | 0 => if F = G then 1 else 0
  | d + 1 =>
    if F = G then 1
    else if F ⊆ G then
      - ∑ H ∈ (flatsFinset M).filter (fun H => F ⊂ H ∧ H ⊆ G),
          ((-1 : Polynomial ℚ) ^ (matroidRankFun M H - matroidRankFun M F)) *
            klPolyAux M F H N * invKlPolyAux M H G d
    else 0

/-- Inverse Kazhdan-Lusztig polynomial `Q_M(t)` of a loopless matroid `M`. -/
noncomputable def invKlPoly {N : ℕ} (M : FinMatroid N) : Polynomial ℚ :=
  invKlPolyAux M ∅ Finset.univ N

/-- `Z`-polynomial `Z_M(t) = ∑_{F ∈ L(M)} t^{rk(F)} P_{M/F}(t)`. -/
noncomputable def zPoly {N : ℕ} (M : FinMatroid N) : Polynomial ℚ :=
  ∑ F ∈ flatsFinset M, Polynomial.X ^ (matroidRankFun M F) * klPolyAux M F Finset.univ N

/-- Whitney polynomial `W_M(x) = ∑_{i=0}^k W_i x^i = ∑_{F ∈ L(M)} x^{rk(F)}`. -/
noncomputable def whitneyPoly {N : ℕ} (M : FinMatroid N) : Polynomial ℚ :=
  ∑ F ∈ flatsFinset M, Polynomial.X ^ (matroidRankFun M F)

/-- Generalized binomial coefficient `C(x, k)` for `x : ℚ` and `k : ℕ`, avoiding `ℕ` underflow. -/
def ratChoose (x : ℚ) (k : ℕ) : ℚ :=
  (∏ j ∈ Finset.range k, (x - (j : ℚ))) / (Nat.factorial k : ℚ)

/-- Theorem 1.2: For `n ≥ 2`, `C_n` is non-extremal in `\Omega_{n, 2n}`, and `p_{[C_n]}` lies in
    the relative interior of the convex hull of the coordinate vectors of direct sums of uniform
    matroids in `\Omega_{n, 2n}`. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    symMatroidIndicator (catalanMatroidStd n) ∉
      (unlabeledMatroidPolytope n (2 * n)).extremePoints ℝ ∧
    isRelInterior
      (convexHull ℝ {f : (Fin (2 * n) → ℝ) → ℝ |
        ∃ M : FinMatroid (2 * n), matroidRank M = n ∧ isDirectSumOfUniform M ∧
          f = symMatroidIndicator M})
      (symMatroidIndicator (catalanMatroidStd n))

/-- Corollary 1.3, Eq. (1.2): For any valuative invariant `f` (with values in a `ℚ`-algebra) and
    the paper's product definition `f(U_λ^{a,b}) := ∏ f(U_{λ_i}^{a,b})`,
    `f(C_n^{a,b}) = ∑_{λ ⊢ n} (1 / z_λ) f(U_λ^{a,b})`. -/
def claim_2 : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℚ A] (f : ∀ {N : ℕ}, FinMatroid N → A),
    isValuativeInvariant f →
    ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
      f (catalanMatroid n a b) =
        ∑ lam : Nat.Partition n,
          algebraMap ℚ A ((1 : ℚ) / (zLambda lam : ℚ)) *
            (lam.parts.map (fun m => f (uniformMatroid (m * b) (m * (a + b))))).prod

/-- Theorem 2.1, Eq. (2.2): For any permutation `w` of `T ⊆ [n]`, `rk_S(T) = |F_S(w)|`. -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (S T : Finset (Fin n)) (w : List (Fin n)),
    w.Nodup → w.toFinset = T →
    matroidRankFun (schubertMatroid n S) T = fillingSize S w

/-- Lemma 2.2, Eq. (2.3): Inequality description of `P(SM_n(S))` as stated in the paper
    (with `x ∈ ℝ^n_{≥ 0}` and no `x_i ≤ 1` bound). -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)),
    matroidPolytope (schubertMatroid n S) =
      {x : Fin n → ℝ |
        (∀ i : Fin n, 0 ≤ x i) ∧
        (∑ i : Fin n, x i = (S.card : ℝ)) ∧
        (∀ j : Fin S.card,
          (j.1 + 1 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ S.orderEmbOfFin rfl j), x i)}

/-- Proposition 3.1, Eq. (3.3): `P(U_n) = ⋃_{j=1}^n P(C_{n, j-1})`. -/
def claim_5 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    matroidPolytope (uniformMatroid n (2 * n)) =
      ⋃ j : Fin n, shiftedCatalanPolytope n j.1

/-- Lemma 3.2: If `A ⊆ [n]` is nonempty with `λ(A) = λ ⊢ n`, then `\overline{1}(Q(A)) = \overline{1}(C_λ)`. -/
def claim_6 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (lam : Nat.Partition n) (A : Finset (Fin n)),
    A.Nonempty → circularGaps n A = lam.parts →
    setIndicator (QSet n A) = matroidIndicator (directSumCatalanPart n lam)

/-- Lemma 3.3: `#{A ⊆ [n] : λ(A) = λ} = (n / ℓ(λ)) * p(λ)` for every `λ ⊢ n`. -/
def claim_7 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (lam : Nat.Partition n),
    ((Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ circularGaps n A = lam.parts)).card : ℚ) =
      (n : ℚ) / (lam.parts.card : ℚ) * pLambdaQ lam

/-- Proposition 3.4: Indicator decomposition `\overline{1}(P(C_n)) = ∑ (1/z_λ) \overline{1}(P(U_λ))`
    and interior position in `\overline{\Omega}_{n, 2n}`. -/
def claim_8 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ x : Fin (2 * n) → ℝ,
      matroidIndicator (catalanMatroidStd n) x =
        ∑ lam : Nat.Partition n,
          ((1 : ℝ) / (zLambda lam : ℝ)) * matroidIndicator (directSumUniformPartStd n lam) x) ∧
    isRelInterior (labeledMatroidPolytope n (2 * n)) (matroidIndicator (catalanMatroidStd n))

/-- Proposition 3.5: Indicator decomposition `\overline{1}(P(C_n^{a,b})) = ∑ (1/z_λ) \overline{1}(P(U_λ^{a,b}))`
    and interior position in `\overline{\Omega}_{nb, n(a+b)}`. -/
def claim_9 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
    (∀ x : Fin (n * (a + b)) → ℝ,
      matroidIndicator (catalanMatroid n a b) x =
        ∑ lam : Nat.Partition n,
          ((1 : ℝ) / (zLambda lam : ℝ)) * matroidIndicator (directSumUniformPart n a b lam) x) ∧
    isRelInterior (labeledMatroidPolytope (n * b) (n * (a + b))) (matroidIndicator (catalanMatroid n a b))

/-- Corollary 4.1, Eq. (4.1): Ehrhart polynomial of `C_n^{a,b}`. -/
def claim_10 : Prop :=
  ∀ (n a b t : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b → 1 ≤ t →
    (ehrhartCount (matroidPolytope (catalanMatroid n a b)) t : ℚ) =
      ∑ lam : Nat.Partition n,
        ((1 : ℚ) / (zLambda lam : ℚ)) *
          (lam.parts.map (fun m => (ehrhartCount (matroidPolytope (uniformMatroid (m * b) (m * (a + b)))) t : ℚ))).prod

/-- Conjecture 4.2: Ehrhart identity for `Pan_{b+1, a+b, a+b+2}` (which corresponds to `r(S) = (a,b,1,1)`),
    i((1,1,a,b), t), and ((a+1)/(a+b+1) * t + 1) * i(U_{b, a+b+1}, t). -/
def claim_11 : Prop :=
  ∀ (a b t : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ t →
    (ehrhartCount (matroidPolytope (notchedMatroid a b 1 1)) t : ℚ) =
      (ehrhartCount (matroidPolytope (notchedMatroid 1 1 a b)) t : ℚ) ∧
    (ehrhartCount (matroidPolytope (notchedMatroid 1 1 a b)) t : ℚ) =
      (((a + 1 : ℚ) / (a + b + 1 : ℚ)) * (t : ℚ) + 1) *
        (ehrhartCount (matroidPolytope (uniformMatroid b (a + b + 1))) t : ℚ)

/-- Corollary 4.3, Eq. (4.2): Relative volume formula `vol(P(C_n^{a,b})) = A(n(a+b)-1, nb) / (n (2n-1)!)`. -/
def claim_12 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
    (MeasureTheory.volume (projLast (n * (a + b)) '' matroidPolytope (catalanMatroid n a b))).toReal =
      (eulerianNumber (n * (a + b) - 1) (n * b) : ℝ) / ((n * Nat.factorial (2 * n - 1) : ℕ) : ℝ)

/-- Corollary 4.5, Eq. (4.3): Tutte polynomial of `C_n^{a,b}`. -/
def claim_13 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
    tuttePoly (catalanMatroid n a b) =
      ∑ lam : Nat.Partition n,
        MvPolynomial.C ((1 : ℚ) / (zLambda lam : ℚ)) *
          (lam.parts.map (fun m => tuttePoly (uniformMatroid (m * b) (m * (a + b))))).prod

/-- Theorem 4.6, Eq. (4.4): Closed formula for the Kazhdan-Lusztig coefficients `c_{k,n}^i` of `U_{k,n}`. -/
def claim_14 : Prop :=
  ∀ (k n i : ℕ), 1 ≤ k → k < n → i ≤ (k - 1) / 2 →
    (klPoly (uniformMatroid k n)).coeff i =
      ((1 : ℚ) / ((k : ℚ) - (i : ℚ))) * (Nat.choose n i : ℚ) *
        ∑ h ∈ Finset.range (n - k),
          (Nat.choose (k - i + h) (h + i + 1) : ℚ) * ratChoose ((i : ℚ) - 1 + (h : ℚ)) h

/-- Corollary 4.7, Eq. (4.5): Kazhdan-Lusztig polynomial of `C_n^{a,b}`. -/
def claim_15 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
    klPoly (catalanMatroid n a b) =
      ∑ lam : Nat.Partition n,
        Polynomial.C ((1 : ℚ) / (zLambda lam : ℚ)) *
          (lam.parts.map (fun m => klPoly (uniformMatroid (m * b) (m * (a + b))))).prod

/-- Theorem 4.9: Closed formula for the inverse Kazhdan-Lusztig polynomial `Q_{U_{k,n}}(t)`. -/
def claim_16 : Prop :=
  ∀ (k n : ℕ), 1 ≤ k → k < n →
    invKlPoly (uniformMatroid k n) =
      Polynomial.C (Nat.choose n k : ℚ) *
        ∑ j ∈ Finset.range ((k + 1) / 2),
          Polynomial.C (((((n : ℚ) - (k : ℚ)) * ((k : ℚ) - 2 * (j : ℚ))) /
            (((n : ℚ) - (k : ℚ) + (j : ℚ)) * ((n : ℚ) - (j : ℚ)))) * (Nat.choose k j : ℚ)) *
            Polynomial.X ^ j

/-- Corollary 4.10, Eq. (4.6): Inverse Kazhdan-Lusztig polynomial of `C_n^{a,b}` (in univariate `t`). -/
def claim_17 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
    invKlPoly (catalanMatroid n a b) =
      ∑ lam : Nat.Partition n,
        Polynomial.C ((1 : ℚ) / (zLambda lam : ℚ)) *
          (lam.parts.map (fun m => invKlPoly (uniformMatroid (m * b) (m * (a + b))))).prod

/-- Theorem 4.12, Eq. (4.8): Closed formula for the `Z`-polynomial coefficients `z_{k,n}^i` of `U_{k,n}`. -/
def claim_18 : Prop :=
  ∀ (k n i : ℕ), 1 ≤ k → k < n → i ≤ k →
    (zPoly (uniformMatroid k n)).coeff i =
      ((Nat.choose n (i + (n - k)) : ℚ) * (Nat.choose n i : ℚ) / (Nat.choose n (n - k) : ℚ)) *
        ∑ h ∈ Finset.range (n - k),
          ((((i : ℚ) * ((h : ℚ) - (n : ℚ) + (k : ℚ) + 1) + ((n : ℚ) - (k : ℚ))) /
            (((h : ℚ) + 1) * ((n : ℚ) - (k : ℚ)))) *
            ratChoose ((i : ℚ) - 1 + (h : ℚ)) h * (Nat.choose (k - i + h) h : ℚ))

/-- Corollary 4.13, Eq. (4.9): `Z`-polynomial of `C_n^{a,b}`. -/
def claim_19 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
    zPoly (catalanMatroid n a b) =
      ∑ lam : Nat.Partition n,
        Polynomial.C ((1 : ℚ) / (zLambda lam : ℚ)) *
          (lam.parts.map (fun m => zPoly (uniformMatroid (m * b) (m * (a + b))))).prod

/-- Corollary 4.16: Whitney polynomial of `C_n^{a,b}`. -/
def claim_20 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
    whitneyPoly (catalanMatroid n a b) =
      ∑ lam : Nat.Partition n,
        Polynomial.C ((1 : ℚ) / (zLambda lam : ℚ)) *
          (lam.parts.map (fun m => whitneyPoly (uniformMatroid (m * b) (m * (a + b))))).prod

end Audit.A1640
