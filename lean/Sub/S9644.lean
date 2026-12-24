import Mathlib
import Audit.A9038

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9644

def aux632RowSpace {F : Type*} [Field F] {m ι : Type*} [Fintype m] [Fintype ι]
    (X : Matrix m ι F) : Submodule F (ι → F) :=
  LinearMap.range X.transpose.mulVecLin

def aux632ColSubmatrix {F : Type*} [Field F] {n : ℕ} (U : Finset (Fin n)) :
    Matrix (Fin n) (Fin U.card) F :=
  (1 : Matrix (Fin n) (Fin n) F).submatrix id (U.orderEmbOfFin rfl)

lemma aux632_finrank_rowSpace {F : Type*} [Field F] {m ι : Type*} [Fintype m] [Fintype ι]
    (X : Matrix m ι F) :
    Module.finrank F ↥(aux632RowSpace X) = X.rank := by
  show X.transpose.rank = X.rank
  exact Matrix.rank_transpose X

lemma aux632_rowSpace_le_of_rows {F : Type*} [Field F] {m ι : Type*}
    [Fintype m] [Fintype ι] (M : Matrix m ι F) (W : Submodule F (ι → F))
    (h : ∀ i, M i ∈ W) : aux632RowSpace M ≤ W := by
  intro v hv
  obtain ⟨c, rfl⟩ := hv
  have hsum : M.transpose.mulVecLin c = ∑ i, c i • M i := by
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hsum]
  exact Submodule.sum_mem W (fun i _ => Submodule.smul_mem W (c i) (h i))

lemma aux632_rowSpace_eq_span_rows {F : Type*} [Field F] {m ι : Type*}
    [Fintype m] [Fintype ι] (M : Matrix m ι F) :
    aux632RowSpace M = Submodule.span F (Set.range M) := by
  show LinearMap.range M.transpose.mulVecLin = _
  rw [Matrix.range_mulVecLin]
  have hrange : Set.range M.transpose.col = Set.range M := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by funext j; simp [Matrix.col]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by funext j; simp [Matrix.col]⟩
  rw [hrange]

lemma aux632_graph_mem {F : Type*} [Field F] {n m d : ℕ}
    {U : Finset (Fin n)} (L : Matrix (Fin n) (Fin U.card) F)
    (r : Matrix (Fin n) (Fin m) F) (E' : Matrix (Fin d) (Fin m) F)
    (hUL : (aux632ColSubmatrix (F := F) U).transpose * L = -1)
    (hUr : (aux632ColSubmatrix (F := F) U).transpose * r = 0)
    (v : Fin n ⊕ Fin m → F) :
    v ∈ aux632RowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin d) (Fin n) F) E')) ↔
      L.transpose.mulVec (v ∘ Sum.inl) = 0 ∧
      (v ∘ Sum.inr) - r.transpose.mulVec (v ∘ Sum.inl) ∈
        aux632RowSpace E' := by
  set B : Matrix (Fin U.card) (Fin n) F :=
    (aux632ColSubmatrix (F := F) U).transpose with hB
  have hLB : L.transpose * (aux632ColSubmatrix (F := F) U) = -1 := by
    have h := congrArg Matrix.transpose hUL
    rwa [hB, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
      Matrix.transpose_one] at h
  have hrB : r.transpose * (aux632ColSubmatrix (F := F) U) = 0 := by
    have h := congrArg Matrix.transpose hUr
    rwa [hB, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] at h
  have hP : ∀ w : Fin n → F,
      (1 + L * B).transpose.mulVec w = w + (aux632ColSubmatrix (F := F) U).mulVec
        (L.transpose.mulVec w) := by
    intro w
    rw [hB, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
  have hmem : ∀ w : Fin n → F, ∀ z : Fin d → F,
      (Matrix.fromRows
        (Matrix.fromCols (1 + L * B) r)
        (Matrix.fromCols (0 : Matrix (Fin d) (Fin n) F) E')).transpose.mulVecLin
        (Sum.elim w z) =
      Sum.elim ((1 + L * B).transpose.mulVec w)
        (r.transpose.mulVec w + E'.transpose.mulVec z) := by
    intro w z
    rw [Matrix.transpose_fromRows, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec,
      Matrix.transpose_fromCols, Matrix.transpose_fromCols, Matrix.fromRows_mulVec,
      Matrix.fromRows_mulVec]
    funext i
    cases i with
    | inl i =>
      simp
    | inr i =>
      simp
  constructor
  · intro hv
    obtain ⟨wz, hwz⟩ := hv
    obtain ⟨w, z, hwz2⟩ : ∃ w : Fin n → F, ∃ z : Fin d → F, wz = Sum.elim w z :=
      ⟨wz ∘ Sum.inl, wz ∘ Sum.inr, by
        funext i
        cases i with
        | inl i => rfl
        | inr i => rfl⟩
    subst hwz2
    rw [hmem w z] at hwz
    rw [← hwz]
    constructor
    · show L.transpose.mulVec ((1 + L * B).transpose.mulVec w) = 0
      rw [hP w, Matrix.mulVec_add, Matrix.mulVec_mulVec, hLB,
        Matrix.neg_mulVec, Matrix.one_mulVec, add_neg_cancel]
    · refine ⟨z, ?_⟩
      show E'.transpose.mulVecLin z =
        (r.transpose.mulVec w + E'.transpose.mulVec z) -
          r.transpose.mulVec ((1 + L * B).transpose.mulVec w)
      rw [hP w, Matrix.mulVec_add, Matrix.mulVec_mulVec, hrB,
        Matrix.zero_mulVec, add_zero]
      simp only [Matrix.mulVecLin_apply]
      abel
  · rintro ⟨hL, he⟩
    obtain ⟨z, hz⟩ := he
    refine ⟨Sum.elim (v ∘ Sum.inl) z, ?_⟩
    rw [hmem (v ∘ Sum.inl) z, hP (v ∘ Sum.inl), hL, Matrix.mulVec_zero, add_zero]
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      show r.transpose.mulVec (v ∘ Sum.inl) i + E'.transpose.mulVec z i = v (Sum.inr i)
      have hzi := congrFun hz i
      simp only [Matrix.mulVecLin_apply] at hzi
      rw [hzi]
      simp only [Function.comp_apply, Pi.sub_apply]
      abel

lemma aux632_graph_finrank {F : Type*} [Field F] {n m d : ℕ}
    {U : Finset (Fin n)} (L : Matrix (Fin n) (Fin U.card) F)
    (r : Matrix (Fin n) (Fin m) F) (E' : Matrix (Fin d) (Fin m) F)
    (hUL : (aux632ColSubmatrix (F := F) U).transpose * L = -1)
    (hUr : (aux632ColSubmatrix (F := F) U).transpose * r = 0) :
    Module.finrank F ↥(aux632RowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin d) (Fin n) F) E'))) =
      (n - U.card) + E'.rank := by
  have hsurj : Function.Surjective L.transpose.mulVecLin := by
    intro c
    refine ⟨-((aux632ColSubmatrix (F := F) U).mulVec c), ?_⟩
    show L.transpose.mulVec (-((aux632ColSubmatrix (F := F) U).mulVec c)) = c
    have hLB : L.transpose * (aux632ColSubmatrix (F := F) U) = -1 := by
      have h := congrArg Matrix.transpose hUL
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
        Matrix.transpose_one] at h
    have hneg : L.transpose.mulVec (-((aux632ColSubmatrix (F := F) U).mulVec c)) =
        -((L.transpose * (aux632ColSubmatrix (F := F) U)).mulVec c) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [hneg, hLB]
    simp [Matrix.neg_mulVec]
  have hker : Module.finrank F ↥(LinearMap.ker L.transpose.mulVecLin) = n - U.card := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L.transpose.mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  let φ : ↥(aux632RowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin d) (Fin n) F) E'))) →ₗ[F]
      ↥(LinearMap.ker L.transpose.mulVecLin) × ↥(aux632RowSpace E') :=
    { toFun := fun v =>
        (⟨(v : Fin n ⊕ Fin m → F) ∘ Sum.inl,
          (aux632_graph_mem L r E' hUL hUr v).mp v.2 |>.1⟩,
         ⟨(v : Fin n ⊕ Fin m → F) ∘ Sum.inr -
            r.transpose.mulVec ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl),
          (aux632_graph_mem L r E' hUL hUr v).mp v.2 |>.2⟩)
      map_add' := fun v w => by
        apply Prod.ext
        · apply Subtype.ext
          show ((v : Fin n ⊕ Fin m → F) + (w : Fin n ⊕ Fin m → F)) ∘ Sum.inl =
            ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl) +
              ((w : Fin n ⊕ Fin m → F) ∘ Sum.inl)
          funext i
          simp
        · apply Subtype.ext
          show ((v : Fin n ⊕ Fin m → F) + (w : Fin n ⊕ Fin m → F)) ∘ Sum.inr -
              r.transpose.mulVec
                (((v : Fin n ⊕ Fin m → F) + (w : Fin n ⊕ Fin m → F)) ∘ Sum.inl) =
            (((v : Fin n ⊕ Fin m → F) ∘ Sum.inr) -
              r.transpose.mulVec ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl)) +
            (((w : Fin n ⊕ Fin m → F) ∘ Sum.inr) -
              r.transpose.mulVec ((w : Fin n ⊕ Fin m → F) ∘ Sum.inl))
          have hc : ((v : Fin n ⊕ Fin m → F) + (w : Fin n ⊕ Fin m → F)) ∘
                Sum.inl =
              ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl) +
                ((w : Fin n ⊕ Fin m → F) ∘ Sum.inl) := rfl
          rw [hc, Matrix.mulVec_add]
          funext i
          simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
          abel
      map_smul' := fun c v => by
        apply Prod.ext
        · apply Subtype.ext
          show (c • (v : Fin n ⊕ Fin m → F)) ∘ Sum.inl =
            c • ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl)
          funext i
          simp
        · apply Subtype.ext
          show (c • (v : Fin n ⊕ Fin m → F)) ∘ Sum.inr -
              r.transpose.mulVec ((c • (v : Fin n ⊕ Fin m → F)) ∘ Sum.inl) =
            c • (((v : Fin n ⊕ Fin m → F) ∘ Sum.inr) -
              r.transpose.mulVec ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl))
          have hc : (c • (v : Fin n ⊕ Fin m → F)) ∘ Sum.inl =
              c • ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl) := rfl
          rw [hc, Matrix.mulVec_smul]
          funext i
          simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
            RingHom.id_apply, smul_sub] }
  have hinj : Function.Injective φ := by
    intro v w hvw
    have hinl : (v : Fin n ⊕ Fin m → F) ∘ Sum.inl =
        (w : Fin n ⊕ Fin m → F) ∘ Sum.inl :=
      congrArg Subtype.val (congrArg Prod.fst hvw)
    have hinr : (v : Fin n ⊕ Fin m → F) ∘ Sum.inr -
        r.transpose.mulVec ((v : Fin n ⊕ Fin m → F) ∘ Sum.inl) =
        (w : Fin n ⊕ Fin m → F) ∘ Sum.inr -
        r.transpose.mulVec ((w : Fin n ⊕ Fin m → F) ∘ Sum.inl) :=
      congrArg Subtype.val (congrArg Prod.snd hvw)
    rw [hinl] at hinr
    have hinr2 : (v : Fin n ⊕ Fin m → F) ∘ Sum.inr =
        (w : Fin n ⊕ Fin m → F) ∘ Sum.inr := by
      funext i
      have hi := congrFun hinr i
      simp only [Pi.sub_apply] at hi
      linear_combination hi
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun hinl i
    | inr i => exact congrFun hinr2 i
  have hsurjφ : Function.Surjective φ := by
    rintro ⟨⟨a, ha⟩, ⟨e, he⟩⟩
    have ha0 : L.transpose.mulVec a = 0 := ha
    refine ⟨⟨Sum.elim a (r.transpose.mulVec a + e),
      (aux632_graph_mem L r E' hUL hUr _).mpr ⟨?_, ?_⟩⟩, ?_⟩
    · show L.transpose.mulVec (Sum.elim a (r.transpose.mulVec a + e) ∘ Sum.inl) = 0
      have hcomp : Sum.elim a (r.transpose.mulVec a + e) ∘ Sum.inl = a := rfl
      rw [hcomp]
      exact ha0
    · have hcomp1 : Sum.elim a (r.transpose.mulVec a + e) ∘ Sum.inl = a := rfl
      have hcomp2 : Sum.elim a (r.transpose.mulVec a + e) ∘ Sum.inr =
          r.transpose.mulVec a + e := rfl
      rw [hcomp1, hcomp2, add_sub_cancel_left]
      exact he
    · apply Prod.ext
      · apply Subtype.ext
        rfl
      · apply Subtype.ext
        show (r.transpose.mulVec a + e) - r.transpose.mulVec a = e
        rw [add_sub_cancel_left]
  have hfin := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurjφ, finrank_top, Module.finrank_prod,
    hker, aux632_finrank_rowSpace] at hfin
  have hkerφ : Module.finrank F ↥(LinearMap.ker φ) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  omega

lemma aux632_indep_insert {F : Type*} [Field F] {N n : ℕ}
    (A : Matrix (Fin N) (Fin n) F) {j : Fin n} {S : Finset (Fin n)}
    (hj : j ∉ S)
    (hS : LinearIndependent F (fun x : S => A.col x.1))
    (hjspan : A.col j ∉ Submodule.span F (Set.range (fun x : S => A.col x.1))) :
    LinearIndependent F (fun x : ↥(insert j S) => A.col x.1) := by
  have hopt : LinearIndependent F
      (fun o : Option S => match o with
        | none => A.col j
        | some x => A.col x.1) :=
    (linearIndependent_option
      (v := fun o : Option S => match o with
        | none => A.col j
        | some x => A.col x.1)).mpr
      ⟨hS, hjspan⟩
  let g : ↥(insert j S) → Option S := fun x =>
    if h : x.1 = j then none
    else some ⟨x.1, by
      have hx := x.2
      rw [Finset.mem_insert] at hx
      exact hx.resolve_left h⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx : x.1 = j <;> by_cases hy : y.1 = j
    · rw [hx, hy]
    · simp only [g, dif_pos hx, dif_neg hy] at hxy
      exact absurd hxy (by simp)
    · simp only [g, dif_neg hx, dif_pos hy] at hxy
      exact absurd hxy (by simp)
    · simp only [g, dif_neg hx, dif_neg hy, Option.some_inj,
        Subtype.mk.injEq] at hxy
      exact hxy
  have hcomp : (fun o : Option S => match o with
        | none => A.col j
        | some x => A.col x.1) ∘ g =
      (fun x : ↥(insert j S) => A.col x.1) := by
    funext x
    by_cases hx : x.1 = j
    · simp only [Function.comp_apply, g, dif_pos hx]
      rw [hx]
    · simp only [Function.comp_apply, g, dif_neg hx]
  rw [← hcomp]
  exact hopt.comp g hg_inj

lemma aux632_pivot {F : Type*} [Field F] {N n : ℕ}
    (A : Matrix (Fin N) (Fin n) F) :
    ∃ S : Finset (Fin n), S.card = A.rank ∧
      ∀ v ∈ aux632RowSpace A, (∀ j ∈ S, v j = 0) → v = 0 := by
  classical
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image
    (Finset.univ.powerset.filter
      (fun S : Finset (Fin n) =>
        LinearIndependent F (fun x : S => A.col x.1)))
    Finset.card
    ⟨∅, by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      exact linearIndependent_empty_type⟩
  rw [Finset.mem_filter] at hSmem
  obtain ⟨-, hSindep⟩ := hSmem
  have hspan : Submodule.span F (Set.range (fun x : S => A.col x.1)) =
      Submodule.span F (Set.range A.col) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro z ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rw [Submodule.span_le]
      rintro z ⟨j, rfl⟩
      by_cases hjS : j ∈ S
      · exact Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩
      · by_contra hjspan
        have hindep := aux632_indep_insert A hjS hSindep hjspan
        have hmem : insert j S ∈ Finset.univ.powerset.filter
            (fun S : Finset (Fin n) =>
              LinearIndependent F (fun x : S => A.col x.1)) := by
          simp only [Finset.mem_filter, Finset.mem_powerset,
            Finset.subset_univ, true_and]
          exact hindep
        have hle := hSmax (insert j S) hmem
        rw [Finset.card_insert_of_notMem hjS] at hle
        omega
  have hcard : S.card = A.rank := by
    have h1 : Module.finrank F
        ↥(Submodule.span F (Set.range (fun x : S => A.col x.1))) = S.card := by
      rw [finrank_span_eq_card hSindep, Fintype.card_coe]
    have h2 : Module.finrank F
        ↥(Submodule.span F (Set.range A.col)) = A.rank := by
      rw [← Matrix.range_mulVecLin]
      rfl
    rw [hspan] at h1
    omega
  refine ⟨S, hcard, ?_⟩
  intro v hv hvS
  obtain ⟨w, hw⟩ := hv
  let φ : (Fin N → F) →ₗ[F] F :=
    { toFun := fun z => ∑ i, z i * w i
      map_add' := fun z₁ z₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  have hφcol : ∀ j : Fin n, φ (A.col j) = v j := by
    intro j
    rw [← hw]
    show (∑ i, A.col j i * w i) = A.transpose.mulVecLin w j
    simp only [Matrix.col, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
  have hker : Submodule.span F (Set.range (fun x : S => A.col x.1)) ≤
      LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro z ⟨x, rfl⟩
    show φ (A.col x.1) = 0
    rw [hφcol x.1]
    exact hvS x.1 x.2
  funext j
  simp only [Pi.zero_apply]
  rw [← hφcol j]
  have hmem : A.col j ∈ Submodule.span F (Set.range A.col) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [← hspan] at hmem
  exact LinearMap.mem_ker.mp (hker hmem)

lemma aux632_orderEmb_mem {n : ℕ} (U : Finset (Fin n)) (k : Fin U.card) :
    U.orderEmbOfFin rfl k ∈ U :=
  (U.orderIsoOfFin rfl k).2

lemma aux632_col_transpose_mul {F : Type*} [Field F] {n p : ℕ}
    (U : Finset (Fin n)) (Z : Matrix (Fin n) (Fin p) F) (k : Fin U.card) :
    ((aux632ColSubmatrix (F := F) U).transpose * Z) k = Z (U.orderEmbOfFin rfl k) := by
  funext j
  rw [Matrix.mul_apply]
  calc (∑ i, (aux632ColSubmatrix (F := F) U).transpose k i * Z i j)
      = (aux632ColSubmatrix (F := F) U).transpose k
          (U.orderEmbOfFin rfl k) * Z (U.orderEmbOfFin rfl k) j := by
        apply Finset.sum_eq_single
        · intro i _ hi
          show (1 : Matrix (Fin n) (Fin n) F) i (U.orderEmbOfFin rfl k) *
              Z i j = 0
          rw [Matrix.one_apply_ne hi, zero_mul]
        · simp
    _ = Z (U.orderEmbOfFin rfl k) j := by
        show (1 : Matrix (Fin n) (Fin n) F) (U.orderEmbOfFin rfl k)
            (U.orderEmbOfFin rfl k) * Z (U.orderEmbOfFin rfl k) j = _
        rw [Matrix.one_apply_eq, one_mul]

lemma aux632_mul_col_transpose_apply {F : Type*} [Field F] {n : ℕ}
    (U : Finset (Fin n)) (L : Matrix (Fin n) (Fin U.card) F)
    (i j : Fin n) :
    (L * (aux632ColSubmatrix (F := F) U).transpose) i j =
      if hj : j ∈ U then
        L i ((U.orderIsoOfFin rfl).symm ⟨j, hj⟩)
      else 0 := by
  by_cases hj : j ∈ U
  · rw [dif_pos hj]
    set k₀ := (U.orderIsoOfFin rfl).symm ⟨j, hj⟩ with hk₀
    have hk₀j : U.orderEmbOfFin rfl k₀ = j := by
      have h := congrArg Subtype.val
        ((U.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
      exact h
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single k₀]
    · show L i k₀ * (1 : Matrix (Fin n) (Fin n) F) j
          (U.orderEmbOfFin rfl k₀) = L i k₀
      rw [hk₀j, Matrix.one_apply_eq, mul_one]
    · intro k _ hk
      have hne : j ≠ U.orderEmbOfFin rfl k := by
        intro h
        apply hk
        apply (U.orderEmbOfFin rfl).injective
        rw [hk₀j, h]
      simp only [Matrix.transpose_apply, aux632ColSubmatrix,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply, if_neg hne,
        mul_zero]
    · simp
  · rw [dif_neg hj, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hne : j ≠ U.orderEmbOfFin rfl k := by
      intro h
      exact hj (h ▸ aux632_orderEmb_mem U k)
    simp only [Matrix.transpose_apply, aux632ColSubmatrix,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, if_neg hne,
      mul_zero]

lemma aux632_reduction_exists {F : Type*} [Field F] {N n m : ℕ}
    (A : Matrix (Fin N) (Fin n) F) (y : Matrix (Fin N) (Fin m) F)
    (h : (Matrix.fromCols A y).rank = N) :
    ∃ (r : Matrix (Fin n) (Fin m) F) (U : Finset (Fin n))
      (L : Matrix (Fin n) (Fin U.card) F)
      (E : Matrix (Fin (N - A.rank)) (Fin m) F),
      U.card = n - A.rank ∧
      (aux632ColSubmatrix (F := F) U).transpose * r = 0 ∧
      (aux632ColSubmatrix (F := F) U).transpose * L = -1 ∧
      E.rank = N - A.rank ∧
      aux632RowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E)) =
        aux632RowSpace (Matrix.fromCols A y) := by
  classical
  obtain ⟨S, hScard, hpivot⟩ := aux632_pivot A
  set U : Finset (Fin n) := Sᶜ with hUdef
  have hArank_n : A.rank ≤ n := by
    have hb := Matrix.rank_le_width A
    simpa using hb
  have hArank_N : A.rank ≤ N := by
    have hb := Matrix.rank_le_height A
    simpa using hb
  have hUcard : U.card = n - A.rank := by
    rw [hUdef, Finset.card_compl, hScard, Fintype.card_fin]
  have hmemU : ∀ j : Fin n, j ∈ U ↔ j ∉ S := by
    intro j
    rw [hUdef, Finset.mem_compl]
  let π : (Fin n → F) →ₗ[F] (S → F) :=
    { toFun := fun v j => v j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let πA := π.domRestrict (aux632RowSpace A)
  have hπA_inj : Function.Injective πA := by
    intro a b hab
    apply Subtype.ext
    have hsub : a.1 - b.1 ∈ aux632RowSpace A :=
      Submodule.sub_mem _ a.2 b.2
    have hzero : a.1 - b.1 = 0 := by
      apply hpivot _ hsub
      intro j hj
      have hjj := congrFun hab ⟨j, hj⟩
      show a.1 j - b.1 j = 0
      have : a.1 j = b.1 j := hjj
      rw [this, sub_self]
    exact sub_eq_zero.mp hzero
  have hπA_surj : Function.Surjective πA := by
    have hfin : Module.finrank F ↥(aux632RowSpace A) =
        Module.finrank F (S → F) := by
      rw [aux632_finrank_rowSpace, Module.finrank_pi, Fintype.card_coe,
        hScard]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hfin).mp hπA_inj
  have hchoice : ∀ i : S, ∃ w : Fin N → F,
      ∀ j : S, A.transpose.mulVec w j.1 = if j = i then 1 else 0 := by
    intro i
    obtain ⟨a, ha⟩ := hπA_surj (Pi.single i 1)
    obtain ⟨w, hw⟩ := a.2
    refine ⟨w, fun j => ?_⟩
    have hjj := congrFun ha j
    have h1 : a.1 j.1 = if j = i then 1 else 0 := by
      have h2 := hjj
      rw [Pi.single_apply] at h2
      exact h2
    rw [← h1, ← hw]
    rfl
  choose w hw using hchoice
  set r : Matrix (Fin n) (Fin m) F := Matrix.of (fun i =>
    if hi : i ∈ S then y.transpose.mulVec (w ⟨i, hi⟩) else 0) with hrdef
  set L : Matrix (Fin n) (Fin U.card) F := Matrix.of (fun i k =>
    if hi : i ∈ S then
      A.transpose.mulVec (w ⟨i, hi⟩) (U.orderEmbOfFin rfl k)
    else if U.orderEmbOfFin rfl k = i then -1 else 0) with hLdef
  have hUr : (aux632ColSubmatrix (F := F) U).transpose * r = 0 := by
    ext k j
    have hrow := congrFun (aux632_col_transpose_mul U r k) j
    rw [hrow]
    have hnotS : U.orderEmbOfFin rfl k ∉ S :=
      (hmemU _).mp (aux632_orderEmb_mem U k)
    simp [hrdef, hnotS]
  have hUL : (aux632ColSubmatrix (F := F) U).transpose * L = -1 := by
    ext k₁ k₂
    have hrow := congrFun (aux632_col_transpose_mul U L k₁) k₂
    rw [hrow]
    have hnotS : U.orderEmbOfFin rfl k₁ ∉ S :=
      (hmemU _).mp (aux632_orderEmb_mem U k₁)
    have hemb : (U.orderEmbOfFin rfl k₂ = U.orderEmbOfFin rfl k₁) ↔
        k₂ = k₁ :=
      ⟨fun hh => (U.orderEmbOfFin rfl).injective hh,
       fun hh => by rw [hh]⟩
    by_cases hk : k₁ = k₂
    · subst hk
      simp [hLdef, hnotS]
    · have hk2 : k₂ ≠ k₁ := fun hh => hk hh.symm
      simp [hLdef, hnotS, hemb, hk, hk2, Matrix.one_apply]
  have htop : ∀ i : Fin n,
      (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r) i ∈
        aux632RowSpace (Matrix.fromCols A y) := by
    intro i
    by_cases hi : i ∈ S
    · have hrow : (Matrix.fromCols
            (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r) i =
          (Matrix.fromCols A y).transpose.mulVec (w ⟨i, hi⟩) := by
        funext t
        cases t with
        | inl j =>
          have hLHS : (Matrix.fromCols
                (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r) i (Sum.inl j) =
              (if i = j then (1 : F) else 0) +
                (L * (aux632ColSubmatrix (F := F) U).transpose) i j := by
            simp [Matrix.fromCols, Matrix.add_apply, Matrix.one_apply]
          have hRHS : (Matrix.fromCols A y).transpose.mulVec (w ⟨i, hi⟩)
                (Sum.inl j) = A.transpose.mulVec (w ⟨i, hi⟩) j := by
            simp [Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
          rw [hLHS, hRHS, aux632_mul_col_transpose_apply]
          by_cases hj : j ∈ U
          · rw [dif_pos hj]
            have hjS : j ∉ S := (hmemU j).mp hj
            have hij : i ≠ j := fun hh => hjS (hh ▸ hi)
            have hk0 : U.orderEmbOfFin rfl
                ((U.orderIsoOfFin rfl).symm ⟨j, hj⟩) = j :=
              congrArg Subtype.val
                ((U.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
            have hLval : L i ((U.orderIsoOfFin rfl).symm ⟨j, hj⟩) =
                A.transpose.mulVec (w ⟨i, hi⟩) j := by
              simp only [hLdef, Matrix.of_apply, dif_pos hi, hk0]
            rw [hLval, if_neg hij, zero_add]
          · rw [dif_neg hj, add_zero]
            have hjS : j ∈ S := by
              by_contra hh
              exact hj ((hmemU j).mpr hh)
            have hval := hw ⟨i, hi⟩ ⟨j, hjS⟩
            rw [hval]
            by_cases hij : i = j
            · subst hij
              simp
            · have hji : (⟨j, hjS⟩ : S) ≠ ⟨i, hi⟩ := by
                intro hh
                exact hij (congrArg Subtype.val hh).symm
              simp [hij, hji]
        | inr j =>
          have hLHS : (Matrix.fromCols
                (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r) i (Sum.inr j) =
              y.transpose.mulVec (w ⟨i, hi⟩) j := by
            simp [Matrix.fromCols, hrdef, hi]
          have hRHS : (Matrix.fromCols A y).transpose.mulVec (w ⟨i, hi⟩)
                (Sum.inr j) = y.transpose.mulVec (w ⟨i, hi⟩) j := by
            simp [Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
          rw [hLHS, hRHS]
      rw [hrow]
      exact ⟨w ⟨i, hi⟩, rfl⟩
    · have hiU : i ∈ U := (hmemU i).mpr hi
      have hrow : (Matrix.fromCols
            (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r) i = 0 := by
        funext t
        cases t with
        | inl j =>
          have hLHS : (Matrix.fromCols
                (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r) i (Sum.inl j) =
              (if i = j then (1 : F) else 0) +
                (L * (aux632ColSubmatrix (F := F) U).transpose) i j := by
            simp [Matrix.fromCols, Matrix.add_apply, Matrix.one_apply]
          rw [hLHS, aux632_mul_col_transpose_apply]
          by_cases hj : j ∈ U
          · rw [dif_pos hj]
            have hk0 : U.orderEmbOfFin rfl
                ((U.orderIsoOfFin rfl).symm ⟨j, hj⟩) = j :=
              congrArg Subtype.val
                ((U.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
            have hLval : L i ((U.orderIsoOfFin rfl).symm ⟨j, hj⟩) =
                if j = i then (-1 : F) else 0 := by
              simp only [hLdef, Matrix.of_apply, dif_neg hi, hk0]
            rw [hLval]
            by_cases hij : i = j
            · subst hij
              simp
            · have hji : j ≠ i := fun hh => hij hh.symm
              simp [hij, hji]
          · rw [dif_neg hj, add_zero]
            have hjS : j ∈ S := by
              by_contra hh
              exact hj ((hmemU j).mpr hh)
            have hij : i ≠ j := fun hh => hi (hh ▸ hjS)
            simp [hij]
        | inr j =>
          simp [Matrix.fromCols, hrdef, hi]
      rw [hrow]
      exact Submodule.zero_mem _
  let ιm : (Fin m → F) →ₗ[F] (Fin n ⊕ Fin m → F) :=
    { toFun := fun e => Sum.elim 0 e
      map_add' := fun e₁ e₂ => by
        funext t
        cases t with
        | inl j => simp
        | inr j => simp
      map_smul' := fun c e => by
        funext t
        cases t with
        | inl j => simp
        | inr j => simp }
  let K : Submodule F (Fin m → F) :=
    Submodule.comap ιm (aux632RowSpace (Matrix.fromCols A y))
  have hΦmem : ∀ v : ↥(aux632RowSpace (Matrix.fromCols A y)),
      v.1 ∘ Sum.inl ∈ aux632RowSpace A := by
    intro v
    obtain ⟨c, hc⟩ := v.2
    refine ⟨c, ?_⟩
    show A.transpose.mulVecLin c = v.1 ∘ Sum.inl
    rw [← hc]
    funext j
    rfl
  let Φ : ↥(aux632RowSpace (Matrix.fromCols A y)) →ₗ[F]
      ↥(aux632RowSpace A) :=
    { toFun := fun v => ⟨v.1 ∘ Sum.inl, hΦmem v⟩
      map_add' := fun v₁ v₂ => Subtype.ext rfl
      map_smul' := fun c v => Subtype.ext rfl }
  have hΦ_surj : Function.Surjective Φ := by
    intro a
    obtain ⟨c, hc⟩ := a.2
    refine ⟨⟨(Matrix.fromCols A y).transpose.mulVecLin c, ⟨c, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    show (Matrix.fromCols A y).transpose.mulVecLin c ∘ Sum.inl = a.1
    rw [← hc]
    funext j
    rfl
  have hkerΦ : Module.finrank F ↥(LinearMap.ker Φ) = N - A.rank := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top,
      aux632_finrank_rowSpace, aux632_finrank_rowSpace, h] at hsum
    omega
  let φ : ↥K →ₗ[F] ↥(LinearMap.ker Φ) :=
    { toFun := fun e => ⟨⟨Sum.elim 0 e.1, e.2⟩, by
        show Φ ⟨Sum.elim 0 e.1, e.2⟩ = 0
        apply Subtype.ext
        funext j
        simp [Φ]⟩
      map_add' := fun e₁ e₂ => by
        apply Subtype.ext
        apply Subtype.ext
        funext t
        cases t with
        | inl j => simp
        | inr j => simp
      map_smul' := fun c e => by
        apply Subtype.ext
        apply Subtype.ext
        funext t
        cases t with
        | inl j => simp
        | inr j => simp }
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ he
    apply Subtype.ext
    funext j
    have hval : Sum.elim (0 : Fin n → F) e₁.1 =
        Sum.elim (0 : Fin n → F) e₂.1 :=
      congrArg (fun v : ↥(LinearMap.ker Φ) => v.1.1) he
    exact congrFun hval (Sum.inr j)
  have hφ_surj : Function.Surjective φ := by
    intro v
    have hinl : v.1.1 ∘ Sum.inl = 0 := by
      have hv := v.2
      rw [LinearMap.mem_ker] at hv
      have hval := congrArg Subtype.val hv
      exact hval
    have heq : Sum.elim (0 : Fin n → F) (v.1.1 ∘ Sum.inr) = v.1.1 := by
      funext t
      cases t with
      | inl j =>
        have hjj := congrFun hinl j
        simpa using hjj.symm
      | inr j => rfl
    refine ⟨⟨v.1.1 ∘ Sum.inr, heq ▸ v.1.2⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact heq
  have hKfin : Module.finrank F ↥K = N - A.rank := by
    have hequiv := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).finrank_eq
    rw [hkerΦ] at hequiv
    exact hequiv
  let b := Module.finBasisOfFinrankEq F K hKfin
  set E : Matrix (Fin (N - A.rank)) (Fin m) F :=
    Matrix.of (fun i => (b i).1) with hEdef
  have hErows : ∀ i, E i ∈ K := by
    intro i
    show (b i).1 ∈ K
    exact (b i).2
  have hErowSpace : aux632RowSpace E = K := by
    apply Submodule.eq_of_le_of_finrank_eq
      (aux632_rowSpace_le_of_rows E K hErows)
    have hindepE : LinearIndependent F (fun i => E i) := by
      have hmap := b.linearIndependent.map (f := Submodule.subtype K) (by
        rw [Submodule.ker_subtype]
        exact disjoint_bot_right)
      exact hmap
    rw [aux632_rowSpace_eq_span_rows, finrank_span_eq_card hindepE,
      Fintype.card_fin, hKfin]
  have hErank : E.rank = N - A.rank := by
    rw [← aux632_finrank_rowSpace, hErowSpace, hKfin]
  have hbottom : ∀ i : Fin (N - A.rank),
      (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E) i ∈
        aux632RowSpace (Matrix.fromCols A y) := by
    intro i
    have hrow : (Matrix.fromCols
          (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E) i =
        Sum.elim (0 : Fin n → F) (E i) := by
      funext t
      cases t with
      | inl j => rfl
      | inr j => rfl
    rw [hrow]
    exact hErows i
  have hblock_le : aux632RowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E)) ≤
      aux632RowSpace (Matrix.fromCols A y) := by
    apply aux632_rowSpace_le_of_rows
    intro i
    cases i with
    | inl i =>
      have hrow : (Matrix.fromRows
            (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
            (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E))
            (Sum.inl i) =
          (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r) i := by
        funext t
        rfl
      rw [hrow]
      exact htop i
    | inr i =>
      have hrow : (Matrix.fromRows
            (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
            (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E))
            (Sum.inr i) =
          (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E) i := by
        funext t
        rfl
      rw [hrow]
      exact hbottom i
  have hblock_eq : aux632RowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + L * (aux632ColSubmatrix (F := F) U).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E)) =
      aux632RowSpace (Matrix.fromCols A y) := by
    apply Submodule.eq_of_le_of_finrank_eq hblock_le
    have hgraph := aux632_graph_finrank L r E hUL hUr
    rw [hgraph, hErank, hUcard, aux632_finrank_rowSpace, h]
    omega
  exact ⟨r, U, L, E, hUcard, hUr, hUL, hErank, hblock_eq⟩

theorem prove_claim_1 : Audit.A9038.claim_1 := by
  intro F _ _ N n m A y h
  exact aux632_reduction_exists A y h

end Sub.S9644
