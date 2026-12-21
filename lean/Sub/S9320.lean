import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9320

open Audit.A8662

def w65_dot {K : Type} [Field K] {m : ℕ} (u v : Fin m -> K) : K :=
  ∑ x, u x * v x

theorem w65_dot_comm {K : Type} [Field K] {m : ℕ} (u v : Fin m -> K) :
    w65_dot u v = w65_dot v u := by
  unfold w65_dot
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm]

theorem w65_dot_add_left {K : Type} [Field K] {m : ℕ}
    (u v w : Fin m -> K) :
    w65_dot (u + v) w = w65_dot u w + w65_dot v w := by
  unfold w65_dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp [Pi.add_apply, add_mul]

theorem w65_dot_smul_left {K : Type} [Field K] {m : ℕ}
    (c : K) (u w : Fin m -> K) :
    w65_dot (c • u) w = c * w65_dot u w := by
  unfold w65_dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem w65_dot_sum_left {K : Type} [Field K] {m : ℕ} {ι : Type} [DecidableEq ι]
    (s : Finset ι) (g : ι -> K) (v : ι -> (Fin m -> K))
    (w : Fin m -> K) :
    w65_dot (∑ i ∈ s, g i • v i) w = ∑ i ∈ s, g i * w65_dot (v i) w := by
  induction s using Finset.induction with
  | empty => simp [w65_dot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w65_dot_add_left,
      w65_dot_smul_left, ih]

theorem w65_dot_zero_left {K : Type} [Field K] {m : ℕ} (w : Fin m -> K) :
    w65_dot 0 w = 0 := by
  simp [w65_dot]

-- Characteristic vectors over a general field, for a finite universe.
def w65_char {α : Type} [Fintype α] [DecidableEq α] (K : Type) [CommRing K]
    (B : Finset α) : α -> K :=
  fun x => if x ∈ B then 1 else 0

theorem w65_char_apply {α : Type} [Fintype α] [DecidableEq α] (K : Type) [CommRing K]
    (B : Finset α) (x : α) :
    w65_char K B x = if x ∈ B then 1 else 0 := rfl

theorem w65_dot_char {n ell : ℕ} [Fact (Nat.Prime ell)]
    (B C : Finset (Fin n)) :
    w65_dot (w65_char (ZMod ell) B) (w65_char (ZMod ell) C) =
      ((B ∩ C).card : ZMod ell) := by
  unfold w65_dot
  have hterm : ∀ x : Fin n,
      w65_char (ZMod ell) B x * w65_char (ZMod ell) C x =
        if x ∈ B ∩ C then 1 else 0 := by
    intro x
    by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [w65_char_apply, hxB, hxC]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hfil : Finset.univ.filter (fun x : Fin n => x ∈ B ∩ C) = B ∩ C := by
    ext x
    simp
  rw [Finset.sum_boole, hfil]

theorem w65_mem_interSet {n : ℕ} {S : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ interSet S ↔ ∀ B ∈ S, x ∈ B := by
  simp [interSet]

theorem w65_interSet_pair {n : ℕ} (B C : Finset (Fin n)) :
    interSet {B, C} = B ∩ C := by
  ext x
  simp [w65_mem_interSet]

theorem w65_interSet_singleton {n : ℕ} (B : Finset (Fin n)) :
    interSet {B} = B := by
  ext x
  simp [w65_mem_interSet]

theorem w65_interSet_insert {n : ℕ} (B : Finset (Fin n))
    (S : Finset (Finset (Fin n))) :
    interSet (insert B S) = B ∩ interSet S := by
  ext x
  simp only [w65_mem_interSet, Finset.mem_insert, Finset.mem_inter]
  constructor
  · intro h
    exact ⟨h B (Or.inl rfl), fun C hC => h C (Or.inr hC)⟩
  · rintro ⟨hxB, hxS⟩ C (rfl | hC)
    · exact hxB
    · exact hxS C hC

theorem w65_even_cast {m : ℕ} : Even m ↔ ((m : ZMod 2) = 0) := by
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]

theorem w65_charVec_eq {n : ℕ} (B : Finset (Fin n)) :
    charVec B = w65_char (ZMod 2) B := rfl

theorem w65_dot_charVec {n : ℕ} (B C : Finset (Fin n)) :
    w65_dot (charVec B) (charVec C) = ((B ∩ C).card : ZMod 2) := by
  rw [w65_charVec_eq, w65_charVec_eq]
  exact w65_dot_char B C

theorem w65_indep_triangular {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {v w : ι -> (Fin m -> K)}
    (hdiag : ∀ i, w65_dot (v i) (w i) ≠ 0)
    (hoff : ∀ i j, i < j -> w65_dot (v i) (w j) = 0) :
    LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  classical
  set t := s.filter (fun j => g j ≠ 0) with ht
  have htne : t.Nonempty := ⟨i, by simp [ht, hi, hgi]⟩
  set j := t.max' htne with hj
  have hjmem : j ∈ t := Finset.max'_mem t htne
  have hjs : j ∈ s := by
    have := Finset.mem_filter.mp hjmem
    exact this.1
  have hgj : g j ≠ 0 := (Finset.mem_filter.mp hjmem).2
  have hmax : ∀ a ∈ s, g a ≠ 0 -> a ≤ j := by
    intro a has hga
    apply Finset.le_max'
    simp [ht, has, hga]
  have hdot := congrArg (fun u => w65_dot u (w j)) hg
  simp only [w65_dot_sum_left, w65_dot_zero_left] at hdot
  have hsingle : ∑ a ∈ s, g a * w65_dot (v a) (w j) =
      g j * w65_dot (v j) (w j) := by
    apply Finset.sum_eq_single j
    · intro a has haj
      rcases lt_trichotomy a j with hlt | heq | hgt
      · rw [hoff a j hlt, mul_zero]
      · exact absurd heq haj
      · have hga : g a = 0 := by
          by_contra hga
          exact absurd (hmax a has hga) (not_le.mpr hgt)
        rw [hga, zero_mul]
    · intro hjnot
      exact absurd hjs hjnot
  rw [hsingle] at hdot
  exact mul_ne_zero hgj (hdiag j) hdot

theorem w65_card_le_of_indep {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι -> (Fin m -> K)}
    (hv : LinearIndependent K v) : Fintype.card ι ≤ m := by
  have h := hv.fintype_card_le_finrank
  rwa [Module.finrank_pi, Fintype.card_fin] at h

theorem w65_mem_linClosure {n : ℕ} {A : Finset (Finset (Fin n))}
    {B : Finset (Fin n)} :
    B ∈ linClosure A ↔
      charVec B ∈ Submodule.span (ZMod 2) (charVec '' (A : Set (Finset (Fin n)))) := by
  simp [linClosure]

theorem w65_subset_linClosure {n : ℕ} (A : Finset (Finset (Fin n))) :
    A ⊆ linClosure A := by
  intro B hB
  rw [w65_mem_linClosure]
  exact Submodule.subset_span ⟨B, hB, rfl⟩

theorem w65_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem w65_linClosure_card {n : ℕ} (A : Finset (Finset (Fin n))) :
    (linClosure A).card =
      2 ^ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (charVec '' (A : Set (Finset (Fin n))))) := by
  classical
  set V := Submodule.span (ZMod 2) (charVec '' (A : Set (Finset (Fin n)))) with hV
  have hcard : Fintype.card V =
      2 ^ Module.finrank (ZMod 2) V := by
    have h := FiniteField.pow_finrank_eq_card 2 V
    rw [← h]
  rw [← hcard, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine
    { toFun := fun B => ⟨charVec B.val, w65_mem_linClosure.mp B.property⟩
      invFun := fun v => ⟨Finset.univ.filter (fun x => v.val x ≠ 0), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [w65_mem_linClosure]
    have hsupp : charVec (Finset.univ.filter (fun x => v.val x ≠ 0)) = v.val := by
      funext x
      by_cases hx : v.val x = 0
      · simp [charVec, hx]
      · have h1 : v.val x = 1 := (w65_zmod2_cases (v.val x)).resolve_left hx
        simp [charVec, hx, h1]
    rw [hsupp]
    exact v.property
  · intro B
    apply Subtype.ext
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_contra hxB
      apply hx
      simp [charVec, hxB]
    · intro hxB
      simp [charVec, hxB]
  · intro v
    apply Subtype.ext
    funext x
    by_cases hx : v.val x = 0
    · simp [charVec, hx]
    · have h1 : v.val x = 1 := (w65_zmod2_cases (v.val x)).resolve_left hx
      simp [charVec, hx, h1]

theorem w65_eventown_le {n : ℕ} {A : Finset (Finset (Fin n))}
    (hpair : ∀ B ∈ A, ∀ C ∈ A, Even (B ∩ C).card) :
    A.card ≤ 2 ^ (n / 2) := by
  classical
  set V := Submodule.span (ZMod 2) (charVec '' (A : Set (Finset (Fin n)))) with hV
  have hdot_gen : ∀ u ∈ V, ∀ C ∈ A, w65_dot u (charVec C) = 0 := by
    intro u hu C hC
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨B, hB, rfl⟩ := hu
      rw [w65_dot_charVec]
      exact w65_even_cast.mp (hpair B hB C hC)
    | zero => exact w65_dot_zero_left _
    | add u v _ _ ihu ihv => rw [w65_dot_add_left, ihu, ihv, add_zero]
    | smul c u _ ih => rw [w65_dot_smul_left, ih, mul_zero]
  have hdot_all : ∀ u ∈ V, ∀ v ∈ V, w65_dot u v = 0 := by
    intro u hu v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨C, hC, rfl⟩ := hv
      exact hdot_gen u hu C hC
    | zero =>
      rw [w65_dot_comm]
      exact w65_dot_zero_left _
    | add v w _ _ ihv ihw =>
      rw [w65_dot_comm, w65_dot_add_left, w65_dot_comm v u,
        w65_dot_comm w u, ihv, ihw, add_zero]
    | smul c v _ ih =>
      rw [w65_dot_comm, w65_dot_smul_left, w65_dot_comm v u, ih, mul_zero]
  -- The dot product bilinear form and its orthogonal complement.
  set Bform : LinearMap.BilinForm (ZMod 2) (Fin n -> ZMod 2) :=
    Matrix.toBilin' 1 with hBform
  have hBapply : ∀ u v : Fin n -> ZMod 2, Bform u v = w65_dot u v := by
    intro u v
    rw [hBform, Matrix.toBilin'_apply]
    unfold w65_dot
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Matrix.one_apply_ne (fun h => hji h.symm)]
      simp
    · simp
  have hdot_single : ∀ (u : Fin n -> ZMod 2) (x : Fin n),
      w65_dot u (Pi.single x 1) = u x := by
    intro u x
    unfold w65_dot
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [Pi.single_apply, hyx]
    · simp
  have hnondeg : Bform.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
      Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    funext x
    have hx : Bform u (Pi.single x 1) = 0 := by
      rw [hu]
      rfl
    rw [hBapply, hdot_single] at hx
    rw [hx]
    rfl
  have hle : V ≤ Bform.orthogonal V := by
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    rw [hBapply]
    exact hdot_all v hv u hu
  have hfin_orth := LinearMap.BilinForm.finrank_orthogonal hnondeg V
  rw [Module.finrank_pi, Fintype.card_fin] at hfin_orth
  have hfin_le : Module.finrank (ZMod 2) V ≤
      Module.finrank (ZMod 2) (Bform.orthogonal V) :=
    Submodule.finrank_mono hle
  have hfin_half : Module.finrank (ZMod 2) V ≤ n / 2 := by omega
  calc A.card ≤ (linClosure A).card :=
        Finset.card_le_card (w65_subset_linClosure A)
    _ = 2 ^ Module.finrank (ZMod 2) V := w65_linClosure_card A
    _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) hfin_half

-- Block union families.
def w65_unionFam {n s : ℕ} (B : Fin s -> Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (fun S : Finset (Fin s) => S.biUnion B)

theorem w65_mem_unionFam {n s : ℕ} {B : Fin s -> Finset (Fin n)}
    {X : Finset (Fin n)} :
    X ∈ w65_unionFam B ↔ ∃ S : Finset (Fin s), X = S.biUnion B := by
  simp only [w65_unionFam, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, h⟩
    exact ⟨S, h.symm⟩
  · rintro ⟨S, h⟩
    exact ⟨S, h.symm⟩

theorem w65_block_subset_union {n s : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hne : ∀ i, (B i).Nonempty) {S : Finset (Fin s)} {i : Fin s} :
    i ∈ S ↔ B i ⊆ S.biUnion B := by
  constructor
  · intro hi
    exact Finset.subset_biUnion_of_mem B hi
  · intro hsub
    obtain ⟨x, hx⟩ := hne i
    have hxU := hsub hx
    simp only [Finset.mem_biUnion] at hxU
    obtain ⟨j, hjS, hxj⟩ := hxU
    by_cases hij : i = j
    · rwa [hij]
    · exfalso
      have hd : Disjoint (B i) (B j) := hdisj hij
      rw [Finset.disjoint_left] at hd
      exact hd hx hxj

theorem w65_unionFam_card {n s : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hne : ∀ i, (B i).Nonempty) :
    (w65_unionFam B).card = 2 ^ s := by
  unfold w65_unionFam
  rw [Finset.card_image_of_injOn]
  · simp
  · intro S _ T _ hST
    change S.biUnion B = T.biUnion B at hST
    ext i
    rw [w65_block_subset_union hdisj hne, w65_block_subset_union hdisj hne, hST]

theorem w65_biUnion_card_mod {n s ell : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcard : ∀ i, ell ∣ (B i).card) (S : Finset (Fin s)) :
    (S.biUnion B).card % ell = 0 := by
  rw [Finset.card_biUnion]
  · apply Nat.mod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro i _
    exact hcard i
  · intro i _ j _ hij
    exact hdisj hij

theorem w65_inter_unionFam_mod {n s ell : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcard : ∀ i, ell ∣ (B i).card)
    {T : Finset (Finset (Fin n))} (hT : T ⊆ w65_unionFam B)
    (hne : T.Nonempty) :
    (interSet T).card % ell = 0 := by
  classical
  set I := Finset.univ.filter (fun i => ∀ X ∈ T, B i ⊆ X) with hI
  have hinter : interSet T = I.biUnion B := by
    ext x
    constructor
    · intro hx
      rw [w65_mem_interSet] at hx
      obtain ⟨X0, hX0⟩ := hne
      obtain ⟨S0, rfl⟩ := w65_mem_unionFam.mp (hT hX0)
      have hxU := hx (S0.biUnion B) hX0
      simp only [Finset.mem_biUnion] at hxU
      obtain ⟨i, hiS0, hxi⟩ := hxU
      have hiI : i ∈ I := by
        simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
        intro X hX
        obtain ⟨S, rfl⟩ := w65_mem_unionFam.mp (hT hX)
        have hxX := hx (S.biUnion B) hX
        simp only [Finset.mem_biUnion] at hxX
        obtain ⟨j, hjS, hxj⟩ := hxX
        have hij : i = j := by
          by_contra hij
          have hd : Disjoint (B i) (B j) := hdisj hij
          rw [Finset.disjoint_left] at hd
          exact hd hxi hxj
        rw [hij]
        exact Finset.subset_biUnion_of_mem B hjS
      exact Finset.mem_biUnion.mpr ⟨i, hiI, hxi⟩
    · intro hx
      simp only [Finset.mem_biUnion] at hx
      obtain ⟨i, hiI, hxi⟩ := hx
      rw [w65_mem_interSet]
      intro X hX
      have hiI' : ∀ X ∈ T, B i ⊆ X := by
        have := Finset.mem_filter.mp hiI
        exact this.2
      exact hiI' X hX hxi
  rw [hinter]
  exact w65_biUnion_card_mod hdisj hcard I

theorem w65_inter_card_cast {n : ℕ} (S : Finset (Finset (Fin n))) :
    ((interSet S).card : ZMod 2) = ∑ x, ∏ B ∈ S, charVec B x := by
  have hterm : ∀ x : Fin n, ∏ B ∈ S, charVec B x =
      if x ∈ interSet S then 1 else 0 := by
    intro x
    by_cases hx : x ∈ interSet S
    · rw [if_pos hx]
      apply Finset.prod_eq_one
      intro B hB
      have hxB : x ∈ B := (w65_mem_interSet.mp hx) B hB
      simp [charVec, hxB]
    · rw [if_neg hx]
      rw [w65_mem_interSet] at hx
      push Not at hx
      obtain ⟨B, hB, hxB⟩ := hx
      apply Finset.prod_eq_zero hB
      simp [charVec, hxB]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_boole]
  have hfil : Finset.univ.filter (fun x : Fin n => x ∈ interSet S) =
      interSet S := by
    ext x
    simp
  rw [hfil]

def w65_atom {n : ℕ} (A P : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∀ B ∈ A, (x ∈ B ↔ B ∈ P))

theorem w65_mem_atom {n : ℕ} {A P : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ w65_atom A P ↔ ∀ B ∈ A, (x ∈ B ↔ B ∈ P) := by
  simp [w65_atom]

theorem w65_atom_card_cast {n : ℕ} {A P : Finset (Finset (Fin n))}
    (hP : P ⊆ A) :
    ((w65_atom A P).card : ZMod 2) =
      ∑ U ∈ (A \ P).powerset, ((interSet (P ∪ U)).card : ZMod 2) := by
  classical
  have hpoint : ∀ x : Fin n,
      (if x ∈ w65_atom A P then (1 : ZMod 2) else 0) =
        ∑ U ∈ (A \ P).powerset, ∏ B ∈ P ∪ U, charVec B x := by
    intro x
    have hexpand : (∑ U ∈ (A \ P).powerset, ∏ B ∈ P ∪ U, charVec B x) =
        (∏ B ∈ P, charVec B x) *
          ∏ B ∈ A \ P, (1 + charVec B x) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      rw [Finset.mem_powerset] at hU
      have hdisjPU : Disjoint P U := by
        rw [Finset.disjoint_left]
        intro B hBP hBU
        have hB := hU hBU
        simp only [Finset.mem_sdiff] at hB
        exact hB.2 hBP
      rw [Finset.prod_union hdisjPU]
    rw [hexpand]
    by_cases hx : x ∈ w65_atom A P
    · rw [if_pos hx]
      have hx' := w65_mem_atom.mp hx
      have h1 : ∏ B ∈ P, charVec B x = 1 := by
        apply Finset.prod_eq_one
        intro B hB
        have hxB : x ∈ B := (hx' B (hP hB)).mpr hB
        simp [charVec, hxB]
      have h2 : ∏ B ∈ A \ P, (1 + charVec B x) = 1 := by
        apply Finset.prod_eq_one
        intro B hB
        simp only [Finset.mem_sdiff] at hB
        have hxB : x ∉ B := by
          intro h
          exact hB.2 ((hx' B hB.1).mp h)
        simp [charVec, hxB]
      rw [h1, h2, mul_one]
    · rw [if_neg hx]
      rw [w65_mem_atom] at hx
      push Not at hx
      obtain ⟨B, hBA, hB⟩ := hx
      rcases hB with ⟨hxB, hBP⟩ | ⟨hxB, hBP⟩
      · have hBmem : B ∈ A \ P := Finset.mem_sdiff.mpr ⟨hBA, hBP⟩
        have h2 : ∏ C ∈ A \ P, (1 + charVec C x) = 0 := by
          apply Finset.prod_eq_zero hBmem
          simp only [charVec, if_pos hxB]
          decide
        rw [h2, mul_zero]
      · have h1 : ∏ C ∈ P, charVec C x = 0 :=
          Finset.prod_eq_zero hBP (by simp [charVec, hxB])
        rw [h1, zero_mul]
  calc ((w65_atom A P).card : ZMod 2)
      = ∑ x, (if x ∈ w65_atom A P then (1 : ZMod 2) else 0) := by
        rw [Finset.sum_boole]
        have hfil : Finset.univ.filter
            (fun x : Fin n => x ∈ w65_atom A P) = w65_atom A P := by
          ext x
          simp
        rw [hfil]
    _ = ∑ U ∈ (A \ P).powerset, ∑ x, ∏ B ∈ P ∪ U, charVec B x := by
        rw [Finset.sum_congr rfl (fun x _ => hpoint x),
          Finset.sum_comm]
    _ = ∑ U ∈ (A \ P).powerset, ((interSet (P ∪ U)).card : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro U _
        rw [w65_inter_card_cast]

theorem w65_atom_disjoint {n : ℕ} {A P Q : Finset (Finset (Fin n))}
    (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : P ≠ Q) :
    Disjoint (w65_atom A P) (w65_atom A Q) := by
  rw [Finset.disjoint_left]
  intro x hxP hxQ
  apply hPQ
  ext B
  constructor
  · intro hB
    have hxB : x ∈ B := (w65_mem_atom.mp hxP B (hP hB)).mpr hB
    exact (w65_mem_atom.mp hxQ B (hP hB)).mp hxB
  · intro hB
    have hxB : x ∈ B := (w65_mem_atom.mp hxQ B (hQ hB)).mpr hB
    exact (w65_mem_atom.mp hxP B (hQ hB)).mp hxB

theorem w65_atoms_blocks {n : ℕ} {A : Finset (Finset (Fin n))}
    (h : ∀ k : ℕ, 1 ≤ k -> kwiseEven n k A) :
    ∃ (s : ℕ) (B : Fin s -> Finset (Fin n)),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        (∀ i, Even (B i).card) ∧ (∀ i, (B i).Nonempty) ∧
        A ⊆ w65_unionFam B := by
  classical
  set ι := {P : Finset (Finset (Fin n)) // P ⊆ A ∧ P.Nonempty ∧
    (w65_atom A P).Nonempty} with hι
  set e := Fintype.equivFin ι with he
  refine ⟨Fintype.card ι, fun i => w65_atom A (e.symm i).val, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply w65_atom_disjoint (e.symm i).property.1 (e.symm j).property.1
    intro hval
    apply hij
    have : e.symm i = e.symm j := Subtype.ext hval
    have := congrArg e this
    simpa using this
  · intro i
    set P := (e.symm i).val with hPdef
    have hPsub : P ⊆ A := (e.symm i).property.1
    have hPne : P.Nonempty := (e.symm i).property.2.1
    rw [w65_even_cast, w65_atom_card_cast hPsub]
    apply Finset.sum_eq_zero
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hsub : P ∪ U ⊆ A := by
      intro B hB
      simp only [Finset.mem_union] at hB
      rcases hB with hB | hB
      · exact hPsub hB
      · exact (Finset.mem_sdiff.mp (hU hB)).1
    have hcard : 1 ≤ (P ∪ U).card := by
      obtain ⟨B, hB⟩ := hPne
      exact Finset.card_pos.mpr ⟨B, Finset.mem_union_left U hB⟩
    exact w65_even_cast.mp (h (P ∪ U).card hcard (P ∪ U) hsub rfl)
  · intro i
    exact (e.symm i).property.2.2
  · intro X hX
    rw [w65_mem_unionFam]
    refine ⟨Finset.univ.filter (fun i => X ∈ (e.symm i).val), ?_⟩
    ext x
    constructor
    · intro hxX
      set P := A.filter (fun B => x ∈ B) with hPdef
      have hPsub : P ⊆ A := Finset.filter_subset _ _
      have hPne : P.Nonempty :=
        ⟨X, Finset.mem_filter.mpr ⟨hX, hxX⟩⟩
      have hxatom : x ∈ w65_atom A P := by
        rw [w65_mem_atom]
        intro B hB
        simp [hPdef, hB]
      have hatom : (w65_atom A P).Nonempty := ⟨x, hxatom⟩
      set i := e ⟨P, hPsub, hPne, hatom⟩ with hidef
      apply Finset.mem_biUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsymm : e.symm i = ⟨P, hPsub, hPne, hatom⟩ := by
          rw [hidef]
          exact e.symm_apply_apply _
        rw [hsymm]
        exact Finset.mem_filter.mpr ⟨hX, hxX⟩
      · have hsymm : e.symm i = ⟨P, hPsub, hPne, hatom⟩ := by
          rw [hidef]
          exact e.symm_apply_apply _
        rw [hsymm]
        exact hxatom
    · intro hxU
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] at hxU
      obtain ⟨i, hiX, hxi⟩ := hxU
      have hPsub : (e.symm i).val ⊆ A := (e.symm i).property.1
      exact (w65_mem_atom.mp hxi X hX).mpr hiX

theorem w65_span_charVec_repr {n : ℕ} {A : Finset (Finset (Fin n))}
    {v : Fin n -> ZMod 2}
    (hv : v ∈ Submodule.span (ZMod 2)
      (charVec '' (A : Set (Finset (Fin n))))) :
    ∃ T ⊆ A, v = ∑ B ∈ T, charVec B := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨B, hB, rfl⟩ := hv
    exact ⟨{B}, by simpa using hB, by simp⟩
  | zero => exact ⟨∅, Finset.empty_subset A, by simp⟩
  | add v w _ _ ihv ihw =>
    obtain ⟨T1, hT1, rfl⟩ := ihv
    obtain ⟨T2, hT2, rfl⟩ := ihw
    refine ⟨symmDiff T1 T2, ?_, ?_⟩
    · intro B hB
      rw [Finset.mem_symmDiff] at hB
      rcases hB with ⟨hB, _⟩ | ⟨hB, _⟩
      · exact hT1 hB
      · exact hT2 hB
    · have hdecomp : symmDiff T1 T2 = (T1 \ T2) ∪ (T2 \ T1) := by
        ext B
        simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
      have hdisj1 : Disjoint (T1 \ T2) (T2 \ T1) := by
        rw [Finset.disjoint_left]
        intro B hB1 hB2
        simp only [Finset.mem_sdiff] at hB1 hB2
        exact hB1.2 hB2.1
      have hT1decomp : T1 = (T1 \ T2) ∪ (T1 ∩ T2) := by
        ext B
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hT2decomp : T2 = (T2 \ T1) ∪ (T1 ∩ T2) := by
        ext B
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hdisj2 : Disjoint (T1 \ T2) (T1 ∩ T2) := by
        rw [Finset.disjoint_left]
        intro B hB1 hB2
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hB1 hB2
        exact hB1.2 hB2.2
      have hdisj3 : Disjoint (T2 \ T1) (T1 ∩ T2) := by
        rw [Finset.disjoint_left]
        intro B hB1 hB2
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hB1 hB2
        exact hB1.2 hB2.1
      have hcc : (∑ B ∈ T1 ∩ T2, charVec B) +
          (∑ B ∈ T1 ∩ T2, charVec B) = 0 := by
        have h2 : ((2 : ZMod 2)) • (∑ B ∈ T1 ∩ T2, charVec B) = 0 := by
          rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
        rw [two_smul] at h2
        exact h2
      have hsumsymm : (∑ B ∈ symmDiff T1 T2, charVec B) =
          (∑ B ∈ T1 \ T2, charVec B) + ∑ B ∈ T2 \ T1, charVec B := by
        rw [hdecomp, Finset.sum_union hdisj1]
      have hsum1 : (∑ B ∈ T1, charVec B) =
          (∑ B ∈ T1 \ T2, charVec B) + ∑ B ∈ T1 ∩ T2, charVec B := by
        nth_rewrite 1 [hT1decomp]
        rw [Finset.sum_union hdisj2]
      have hsum2 : (∑ B ∈ T2, charVec B) =
          (∑ B ∈ T2 \ T1, charVec B) + ∑ B ∈ T1 ∩ T2, charVec B := by
        nth_rewrite 1 [hT2decomp]
        rw [Finset.sum_union hdisj3]
      rw [hsumsymm, hsum1, hsum2]
      have : ((∑ B ∈ T1 \ T2, charVec B) + ∑ B ∈ T1 ∩ T2, charVec B) +
          ((∑ B ∈ T2 \ T1, charVec B) + ∑ B ∈ T1 ∩ T2, charVec B) =
          ((∑ B ∈ T1 \ T2, charVec B) + ∑ B ∈ T2 \ T1, charVec B) +
            ((∑ B ∈ T1 ∩ T2, charVec B) +
              ∑ B ∈ T1 ∩ T2, charVec B) := by abel
      rw [this, hcc, add_zero]
  | smul c v _ ih =>
    obtain ⟨T, hT, rfl⟩ := ih
    rcases w65_zmod2_cases c with rfl | rfl
    · exact ⟨∅, Finset.empty_subset A, by simp⟩
    · exact ⟨T, hT, by simp⟩

theorem w65_prod_attach_cast {n : ℕ} {T : Finset (Finset (Fin n))}
    {f : Finset (Fin n) -> Finset (Fin n)} :
    ((interSet (T.image f)).card : ZMod 2) =
      ∑ x, ∏ X ∈ T.attach, charVec (f X.val) x := by
  have hterm : ∀ x : Fin n, ∏ X ∈ T.attach, charVec (f X.val) x =
      if x ∈ interSet (T.image f) then 1 else 0 := by
    intro x
    by_cases hx : x ∈ interSet (T.image f)
    · rw [if_pos hx]
      apply Finset.prod_eq_one
      intro X _
      have hmem : f X.val ∈ T.image f :=
        Finset.mem_image.mpr ⟨X.val, X.property, rfl⟩
      have hxX : x ∈ f X.val := (w65_mem_interSet.mp hx) _ hmem
      simp [charVec, hxX]
    · rw [if_neg hx]
      rw [w65_mem_interSet] at hx
      push Not at hx
      obtain ⟨Y, hY, hxY⟩ := hx
      simp only [Finset.mem_image] at hY
      obtain ⟨X, hX, rfl⟩ := hY
      apply Finset.prod_eq_zero (Finset.mem_attach T ⟨X, hX⟩)
      simp [charVec, hxY]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_boole]
  have hfil : Finset.univ.filter
      (fun x : Fin n => x ∈ interSet (T.image f)) =
      interSet (T.image f) := by
    ext x
    simp
  rw [hfil]

theorem aux_claim_8_helper : claim_8 := by
  intro n k A hA j hj1 hjk T hTsub hTcard
  classical
  have hrepr : ∀ X : Finset (Fin n), ∃ U ⊆ A,
      X ∈ T -> charVec X = ∑ B ∈ U, charVec B := by
    intro X
    by_cases hX : X ∈ T
    · have hXlin : X ∈ linClosure A := hTsub hX
      obtain ⟨U, hUsub, hUeq⟩ :=
        w65_span_charVec_repr (w65_mem_linClosure.mp hXlin)
      exact ⟨U, hUsub, fun _ => hUeq⟩
    · exact ⟨∅, Finset.empty_subset A, fun h => absurd h hX⟩
  choose U hUsub hUeq using hrepr
  rw [w65_even_cast, w65_inter_card_cast]
  have hexpand : ∀ x : Fin n, ∏ X ∈ T, charVec X x =
      ∑ p ∈ T.pi U, ∏ X ∈ T.attach, charVec (p X.val X.property) x := by
    intro x
    rw [Finset.prod_congr rfl (fun X hX => by
      rw [hUeq X hX, Finset.sum_apply]
      : ∀ X ∈ T, charVec X x = ∑ B ∈ U X, charVec B x)]
    exact Finset.prod_sum T U (fun X B => charVec B x)
  rw [Finset.sum_congr rfl (fun x _ => hexpand x), Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_pi] at hp
  set f : Finset (Fin n) -> Finset (Fin n) :=
    fun X => if h : X ∈ T then p X h else ∅ with hf
  have hf_eq : ∀ X (hX : X ∈ T), f X = p X hX := by
    intro X hX
    rw [hf]
    simp only [dif_pos hX]
  have himage_sub : T.image f ⊆ A := by
    intro Y hY
    simp only [Finset.mem_image] at hY
    obtain ⟨X, hX, rfl⟩ := hY
    rw [hf_eq X hX]
    exact hUsub X (hp X hX)
  have hcard_le : (T.image f).card ≤ k :=
    le_trans (le_trans Finset.card_image_le (le_of_eq hTcard)) hjk
  have hcard_pos : 1 ≤ (T.image f).card := by
    apply Finset.card_pos.mpr
    have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; omega)
    obtain ⟨X, hX⟩ := hTne
    exact ⟨f X, Finset.mem_image.mpr ⟨X, hX, rfl⟩⟩
  have heven : Even (interSet (T.image f)).card :=
    hA (T.image f).card hcard_pos hcard_le (T.image f) himage_sub rfl
  calc (∑ x, ∏ X ∈ T.attach, charVec (p X.val X.property) x)
      = ∑ x, ∏ X ∈ T.attach, charVec (f X.val) x := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.prod_congr rfl
        intro X _
        rw [hf_eq X.val X.property]
    _ = ((interSet (T.image f)).card : ZMod 2) :=
        (w65_prod_attach_cast (T := T) (f := f)).symm
    _ = 0 := w65_even_cast.mp heven

-- Indicator expansions over ZMod ell and Lemma 16.
theorem w65_lemma15_aux {n k : ℕ} (A : Finset (Finset (Fin n)))
    (hA : kwiseEven n k A) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (A' : Finset (Finset (Fin n))) (R B : ι -> Finset (Fin n)),
      A' ⊆ A ∧ strongKwiseEven n k A' ∧
        A.card ≤ A'.card + (k - 1) * Fintype.card ι ∧
        (∀ i, w65_dot (charVec (R i)) (charVec (B i)) = 1) ∧
        (∀ i j, i < j -> w65_dot (charVec (R i)) (charVec (B j)) = 0) ∧
        ∀ i, B i ∈ A := by
  classical
  have key : ∀ m : ℕ, ∀ A : Finset (Finset (Fin n)), A.card = m ->
      kwiseEven n k A ->
      ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
        (A' : Finset (Finset (Fin n))) (R B : ι -> Finset (Fin n)),
        A' ⊆ A ∧ strongKwiseEven n k A' ∧
          A.card ≤ A'.card + (k - 1) * Fintype.card ι ∧
          (∀ i, w65_dot (charVec (R i)) (charVec (B i)) = 1) ∧
          (∀ i j, i < j -> w65_dot (charVec (R i)) (charVec (B j)) = 0) ∧
          ∀ i, B i ∈ A := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro A hcard hA
      by_cases hstrong : strongKwiseEven n k A
      · refine ⟨Fin 0, inferInstance, inferInstance, A,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          Finset.Subset.refl A, hstrong, by simp, ?_, ?_, ?_⟩
        · intro i
          exact Fin.elim0 i
        · intro i
          exact Fin.elim0 i
        · intro i
          exact Fin.elim0 i
      · -- Find a failing j < k and a maximal odd subfamily.
        rw [strongKwiseEven] at hstrong
        push Not at hstrong
        obtain ⟨j, hj1, hjk, hjnot⟩ := hstrong
        have hjk' : j < k := by
          by_contra h
          have : j = k := by omega
          rw [this] at hjnot
          exact hjnot hA
        rw [kwiseEven] at hjnot
        push Not at hjnot
        obtain ⟨S, hSsub, hScard, hSodd⟩ := hjnot
        set Cand := A.powerset.filter
          (fun T => T.card < k ∧ ¬ Even (interSet T).card) with hCand
        have hSne : Cand.Nonempty := by
          refine ⟨S, ?_⟩
          simp only [hCand, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hSsub, by omega, Nat.not_even_iff_odd.mpr hSodd⟩
        obtain ⟨T, hTmem, hTmax⟩ :=
          Finset.exists_max_image Cand Finset.card hSne
        simp only [hCand, Finset.mem_filter, Finset.mem_powerset] at hTmem
        obtain ⟨hTsub, hTcard_lt, hTodd⟩ := hTmem
        have hTcard_pos : 1 ≤ T.card := by
          have hle := hTmax S (by
            simp only [hCand, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨hSsub, by omega, Nat.not_even_iff_odd.mpr hSodd⟩)
          omega
        obtain ⟨B0, hB0⟩ := Finset.card_pos.mp hTcard_pos
        have hlt : (A \ T).card < m := by
          rw [Finset.card_sdiff_of_subset hTsub, ← hcard]
          have hTle : T.card ≤ A.card := Finset.card_le_card hTsub
          omega
        obtain ⟨ι, hιfin, hιord, A', R, B, hA'sub, hA'strong, hcardle,
          hdiag, hoff, hBmem⟩ :=
          ih (A \ T).card hlt (A \ T) rfl (fun S hS hScard =>
            hA S (fun X hX => (Finset.mem_sdiff.mp (hS hX)).1) hScard)
        refine ⟨WithBot ι, inferInstance, inferInstance, A',
          fun i => match i with
            | none => interSet T
            | some i => R i,
          fun i => match i with
            | none => B0
            | some i => B i,
          fun X hX => (Finset.mem_sdiff.mp (hA'sub hX)).1,
          hA'strong, ?_, ?_, ?_, ?_⟩
        · have hcardA : A.card = (A \ T).card + T.card := by
            rw [Finset.card_sdiff_of_subset hTsub]
            have hTle : T.card ≤ A.card := Finset.card_le_card hTsub
            omega
          have hFintype : Fintype.card (WithBot ι) = Fintype.card ι + 1 :=
            Fintype.card_option
          rw [hFintype]
          have hmul : (k - 1) * (Fintype.card ι + 1) =
              (k - 1) * Fintype.card ι + (k - 1) := by ring
          rw [hmul]
          omega
        · intro i
          rcases i with _ | i
          · show w65_dot (charVec (interSet T)) (charVec B0) = 1
            rw [w65_dot_charVec]
            have hinter : interSet T ∩ B0 = interSet T := by
              apply Finset.inter_eq_left.mpr
              intro x hx
              exact (w65_mem_interSet.mp hx) B0 hB0
            rw [hinter]
            rcases w65_zmod2_cases ((interSet T).card : ZMod 2) with h | h
            · exact absurd (w65_even_cast.mpr h) hTodd
            · exact h
          · show w65_dot (charVec (R i)) (charVec (B i)) = 1
            exact hdiag i
        · intro i j hij
          rcases i with _ | i
          · rcases j with _ | j
            · exact absurd hij (lt_irrefl _)
            · show w65_dot (charVec (interSet T)) (charVec (B j)) = 0
              rw [w65_dot_charVec]
              have hBjA : B j ∈ A :=
                (Finset.mem_sdiff.mp (hBmem j)).1
              have hBjT : B j ∉ T :=
                (Finset.mem_sdiff.mp (hBmem j)).2
              have hinter : interSet T ∩ B j =
                  interSet (insert (B j) T) := by
                rw [w65_interSet_insert, Finset.inter_comm]
              rw [hinter]
              have heven : Even (interSet (insert (B j) T)).card := by
                by_cases hcard_eq : (insert (B j) T).card = k
                · exact hA (insert (B j) T)
                    (by
                      intro X hX
                      simp only [Finset.mem_insert] at hX
                      rcases hX with rfl | hX
                      · exact hBjA
                      · exact hTsub hX)
                    hcard_eq
                · by_contra hodd
                  have hcard_insert : (insert (B j) T).card =
                      T.card + 1 :=
                    Finset.card_insert_of_notMem hBjT
                  have hmem : insert (B j) T ∈ Cand := by
                    simp only [hCand, Finset.mem_filter,
                      Finset.mem_powerset]
                    refine ⟨?_, ?_, hodd⟩
                    · intro X hX
                      simp only [Finset.mem_insert] at hX
                      rcases hX with rfl | hX
                      · exact hBjA
                      · exact hTsub hX
                    · omega
                  have hle := hTmax (insert (B j) T) hmem
                  omega
              exact w65_even_cast.mp heven
          · rcases j with _ | j
            · exfalso
              exact absurd hij.le (WithBot.not_coe_le_bot i)
            · show w65_dot (charVec (R i)) (charVec (B j)) = 0
              apply hoff
              exact WithBot.coe_lt_coe.mp hij
        · intro i
          rcases i with _ | i
          · show B0 ∈ A
            exact hTsub hB0
          · show B i ∈ A
            exact (Finset.mem_sdiff.mp (hBmem i)).1
  exact key A.card A rfl hA

theorem aux_claim_9_helper : claim_9 := by
  intro n k A hA
  classical
  obtain ⟨ι, hιfin, hιord, A', R, B, hA'sub, hA'strong, hcardle,
    hdiag, hoff, hBmem⟩ := w65_lemma15_aux A hA
  refine ⟨A', hA'sub, hA'strong, ?_⟩
  have hindep : LinearIndependent (ZMod 2) (fun i => charVec (R i)) := by
    apply w65_indep_triangular (w := fun i => charVec (B i))
    · intro i
      rw [hdiag i]
      exact one_ne_zero
    · intro i j hij
      exact hoff i j hij
  have hcardι : Fintype.card ι ≤ n := w65_card_le_of_indep hindep
  calc A.card ≤ A'.card + (k - 1) * Fintype.card ι := hcardle
    _ ≤ A'.card + (k - 1) * n := by
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_left _ hcardι

-- Lemma 14 in the stronger exponent form, and Theorem 3 second part.
theorem w65_strong_pair_even {n k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Finset (Fin n))} (hstrong : strongKwiseEven n k A)
    {X Y : Finset (Fin n)} (hX : X ∈ A) (hY : Y ∈ A) :
    Even (X ∩ Y).card := by
  by_cases hXY : X = Y
  · subst hXY
    rw [Finset.inter_self]
    have h := hstrong 1 (le_refl 1) (by omega) {X}
      (by simpa using hX) (by simp)
    rwa [w65_interSet_singleton] at h
  · have h := hstrong 2 (by norm_num) hk {X, Y}
      (by
        intro Z hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl
        · exact hX
        · exact hY)
      (Finset.card_pair hXY)
    rwa [w65_interSet_pair] at h

theorem w65_two_pow_ge {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ]
      ring
    omega

theorem w65_lemma14_strong {n k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Finset (Fin n))} (hstrong : strongKwiseEven n k A)
    (hnot : ¬ kwiseEven n (k + 1) A) :
    A.card ≤ 2 ^ (n / 2 - (2 ^ k - k - 2)) := by
  classical
  rw [kwiseEven] at hnot
  push Not at hnot
  obtain ⟨S0, hS0sub, hS0card, hS0odd⟩ := hnot
  have hS0ne : S0.Nonempty :=
    Finset.card_pos.mp (by rw [hS0card]; omega)
  obtain ⟨a0, ha0⟩ := hS0ne
  set S0' := S0.erase a0 with hS0'def
  have hS0'card : S0'.card = k := by
    rw [hS0'def, Finset.card_erase_of_mem ha0, hS0card]
    omega
  have hS0'sub : S0' ⊆ S0 := Finset.erase_subset a0 S0
  set SS := S0'.powerset \
    ({∅} ∪ S0'.image (fun a => {a}) ∪ {S0'}) with hSSdef
  have hSSmem : ∀ S : Finset (Finset (Fin n)), S ∈ SS ↔
      S ⊆ S0' ∧ 2 ≤ S.card ∧ S.card ≤ k - 1 := by
    intro S
    constructor
    · intro hS
      have hS' := Finset.mem_sdiff.mp hS
      have hSsub : S ⊆ S0' := Finset.mem_powerset.mp hS'.1
      have hnotmem := hS'.2
      have hSne : S ≠ ∅ := by
        intro hSeq
        apply hnotmem
        rw [hSeq]
        simp
      have hSnotsing : ∀ a ∈ S0', S ≠ {a} := by
        intro a ha hSeq
        apply hnotmem
        rw [hSeq]
        simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      have hSne' : S ≠ S0' := by
        intro hSeq
        apply hnotmem
        rw [hSeq]
        simp
      refine ⟨hSsub, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        interval_cases hcard : S.card
        · exact hSne (Finset.card_eq_zero.mp hcard)
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
          exact hSnotsing a (hSsub (by simp)) rfl
      · by_contra hgt
        push Not at hgt
        have hcard_le : S.card ≤ k := by
          rw [← hS0'card]
          exact Finset.card_le_card hSsub
        have hcard_eq : S.card = S0'.card := by omega
        exact hSne' (Finset.eq_of_subset_of_card_le hSsub
          (le_of_eq hcard_eq.symm))
    · rintro ⟨hSsub, hcard1, hcard2⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_powerset.mpr hSsub, ?_⟩
      intro hmem
      simp only [Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image] at hmem
      rcases hmem with (hSeq | ⟨a, _, hSeq⟩) | hSeq
      · rw [hSeq] at hcard1
        simp at hcard1
      · rw [← hSeq] at hcard1
        simp at hcard1
      · rw [hSeq, hS0'card] at hcard2
        omega
  have hSScard : SS.card = 2 ^ k - k - 2 := by
    have hremoved_sub : ({∅} ∪ S0'.image (fun a => {a}) ∪ {S0'}) ⊆
        S0'.powerset := by
      intro S hS
      simp only [Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_powerset] at hS ⊢
      rcases hS with (rfl | ⟨a, ha, rfl⟩) | rfl
      · exact Finset.empty_subset S0'
      · simpa using ha
      · exact Finset.Subset.refl S0'
    have hremoved_card :
        ({∅} ∪ S0'.image (fun a => {a}) ∪ {S0'} :
          Finset (Finset (Finset (Fin n)))).card = k + 2 := by
      have hdisj1 : Disjoint ({∅} : Finset (Finset (Finset (Fin n))))
          (S0'.image (fun a => {a})) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        simp only [Finset.mem_singleton] at hS1
        simp only [Finset.mem_image] at hS2
        obtain ⟨a, _, ha⟩ := hS2
        rw [hS1] at ha
        simp at ha
      have hdisj2 : Disjoint
          ({∅} ∪ S0'.image (fun a => {a}) :
            Finset (Finset (Finset (Fin n)))) {S0'} := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        simp only [Finset.mem_singleton] at hS2
        subst hS2
        simp only [Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image] at hS1
        rcases hS1 with h | ⟨a, _, ha⟩
        · rw [h] at hS0'card
          simp at hS0'card
          omega
        · have : S0'.card = 1 := by rw [← ha]; simp
          omega
      rw [Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1]
      have himage : (S0'.image (fun a : Finset (Fin n) =>
            ({a} : Finset (Finset (Fin n))))).card = k := by
        rw [Finset.card_image_of_injective]
        · exact hS0'card
        · intro a b hab
          change ({a} : Finset (Finset (Fin n))) = {b} at hab
          exact Finset.singleton_inj.mp hab
      rw [himage]
      simp
      omega
    rw [hSSdef, Finset.card_sdiff_of_subset hremoved_sub,
      Finset.card_powerset, hS0'card, hremoved_card]
    have hge := w65_two_pow_ge hk
    omega
  set C := A ∪ SS.image interSet with hCdef
  have hCpair : ∀ X ∈ C, ∀ Y ∈ C, Even (X ∩ Y).card := by
    intro X hX Y hY
    simp only [hCdef, Finset.mem_union, Finset.mem_image] at hX hY
    have hstrong_inter : ∀ S : Finset (Finset (Fin n)), S ⊆ A ->
        1 ≤ S.card -> S.card ≤ k -> Even (interSet S).card :=
      fun S hS h1 h2 => hstrong S.card h1 h2 S hS rfl
    rcases hX with hXA | ⟨S, hS, rfl⟩ <;>
      rcases hY with hYA | ⟨T, hT, rfl⟩
    · exact w65_strong_pair_even hk hstrong hXA hYA
    · have hT' := (hSSmem T).mp hT
      have hinter : X ∩ interSet T = interSet (insert X T) := by
        rw [w65_interSet_insert, Finset.inter_comm]
      rw [hinter]
      apply hstrong_inter
      · intro Z hZ
        simp only [Finset.mem_insert] at hZ
        rcases hZ with rfl | hZ
        · exact hXA
        · exact hS0sub (hS0'sub (hT'.1 hZ))
      · exact Finset.card_pos.mpr ⟨X, Finset.mem_insert_self X T⟩
      · calc (insert X T).card ≤ T.card + 1 := Finset.card_insert_le X T
          _ ≤ k := by omega
    · have hS' := (hSSmem S).mp hS
      have hinter : interSet S ∩ Y = interSet (insert Y S) := by
        rw [w65_interSet_insert, Finset.inter_comm]
      rw [hinter]
      apply hstrong_inter
      · intro Z hZ
        simp only [Finset.mem_insert] at hZ
        rcases hZ with rfl | hZ
        · exact hYA
        · exact hS0sub (hS0'sub (hS'.1 hZ))
      · exact Finset.card_pos.mpr ⟨Y, Finset.mem_insert_self Y S⟩
      · calc (insert Y S).card ≤ S.card + 1 := Finset.card_insert_le Y S
          _ ≤ k := by omega
    · have hS' := (hSSmem S).mp hS
      have hT' := (hSSmem T).mp hT
      have hinter : interSet S ∩ interSet T = interSet (S ∪ T) := by
        ext x
        simp only [Finset.mem_inter, w65_mem_interSet, Finset.mem_union]
        constructor
        · rintro ⟨hxS, hxT⟩ B (hB | hB)
          · exact hxS B hB
          · exact hxT B hB
        · intro hx
          exact ⟨fun B hB => hx B (Or.inl hB),
            fun B hB => hx B (Or.inr hB)⟩
      rw [hinter]
      apply hstrong_inter
      · intro Z hZ
        simp only [Finset.mem_union] at hZ
        rcases hZ with hZ | hZ
        · exact hS0sub (hS0'sub (hS'.1 hZ))
        · exact hS0sub (hS0'sub (hT'.1 hZ))
      · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨B, hB⟩ := hSne
        exact Finset.card_pos.mpr ⟨B, Finset.mem_union_left T hB⟩
      · have hsub : S ∪ T ⊆ S0' := by
          intro Z hZ
          simp only [Finset.mem_union] at hZ
          rcases hZ with hZ | hZ
          · exact hS'.1 hZ
          · exact hT'.1 hZ
        calc (S ∪ T).card ≤ S0'.card := Finset.card_le_card hsub
          _ = k := hS0'card
  have hCstrong2 : strongKwiseEven n 2 C := by
    intro j hj1 hj2 T hTsub hTcard
    interval_cases j
    · obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp hTcard
      rw [w65_interSet_singleton]
      have hX : X ∈ C := hTsub (by simp)
      have h := hCpair X hX X hX
      rwa [Finset.inter_self] at h
    · obtain ⟨X, Y, hXY, rfl⟩ := Finset.card_eq_two.mp hTcard
      rw [w65_interSet_pair]
      exact hCpair X (hTsub (by simp)) Y (hTsub (by simp [hXY]))
  have hclosure_pair : ∀ X ∈ linClosure C, ∀ Y ∈ linClosure C,
      Even (X ∩ Y).card := by
    have hstrong := aux_claim_8_helper n 2 C hCstrong2
    intro X hX Y hY
    exact w65_strong_pair_even (le_refl 2) hstrong hX hY
  have hclosure_le : (linClosure C).card ≤ 2 ^ (n / 2) :=
    w65_eventown_le hclosure_pair
  set VA := Submodule.span (ZMod 2) (charVec '' (A : Set (Finset (Fin n))))
    with hVAdef
  set VC := Submodule.span (ZMod 2) (charVec '' (C : Set (Finset (Fin n))))
    with hVCdef
  have hfinC_le : Module.finrank (ZMod 2) VC ≤ n / 2 := by
    have hcard_eq : (linClosure C).card =
        2 ^ Module.finrank (ZMod 2) VC := w65_linClosure_card C
    rw [hcard_eq] at hclosure_le
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hclosure_le
  have hVA_le_VC : VA ≤ VC := by
    apply Submodule.span_mono
    intro v hv
    obtain ⟨X, hX, rfl⟩ := hv
    exact ⟨X, by
      simp only [hCdef, Finset.mem_union, Finset.mem_coe]
      exact Or.inl hX, rfl⟩
  set W := VA.comap VC.subtype with hWdef
  have hfinW : Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) VA := by
    have hmap : W.map VC.subtype = VA := by
      rw [hWdef, Submodule.map_comap_subtype]
      exact inf_eq_right.mpr hVA_le_VC
    have h := Submodule.finrank_map_subtype_eq VC W
    rw [hmap] at h
    exact h.symm
  set v : SS -> VC := fun S => ⟨charVec (interSet S.val), by
    apply Submodule.subset_span
    refine ⟨interSet S.val, ?_, rfl⟩
    simp only [hCdef, Finset.mem_union, Finset.mem_image,
      Finset.mem_coe]
    exact Or.inr ⟨S.val, S.property, rfl⟩⟩ with hvdef
  have hindep : LinearIndependent (ZMod 2)
      (fun S : SS => (Submodule.Quotient.mk (v S) : VC ⧸ W)) := by
    rw [linearIndependent_iff']
    intro s g hg T hT
    by_contra hgT
    -- Choose a maximal-card index with nonzero coefficient.
    set s' := s.filter (fun S => g S ≠ 0) with hs'def
    have hs'ne : s'.Nonempty :=
      ⟨T, Finset.mem_filter.mpr ⟨hT, hgT⟩⟩
    obtain ⟨U, hUmem, hUmax⟩ :=
      Finset.exists_max_image s' (fun S => S.val.card) hs'ne
    simp only [hs'def, Finset.mem_filter] at hUmem
    obtain ⟨hUs, hgU⟩ := hUmem
    have hU' := (hSSmem U.val).mp U.property
    -- The sum lies in VA.
    have hsum_mem : (∑ S ∈ s, g S • charVec (interSet S.val)) ∈ VA := by
      have hmk : (Submodule.Quotient.mk
          (∑ S ∈ s, g S • v S) : VC ⧸ W) = 0 := by
        rw [show (Submodule.Quotient.mk _ : VC ⧸ W) =
          Submodule.mkQ W _ from rfl, map_sum]
        rw [← hg]
        apply Finset.sum_congr rfl
        intro S _
        rw [map_smul]
        rfl
      have hmemW : (∑ S ∈ s, g S • v S) ∈ W :=
        (Submodule.Quotient.mk_eq_zero W).mp hmk
      have hval : (∑ S ∈ s, g S • v S).val =
          ∑ S ∈ s, g S • charVec (interSet S.val) := by
        simp [hvdef, map_sum]
      rw [← hval]
      exact hmemW
    -- Dot with the test vector.
    set wtest := charVec (interSet (S0 \ U.val)) with hwtest
    have hdot_zero : w65_dot (∑ S ∈ s, g S • charVec (interSet S.val))
        wtest = 0 := by
      have hgen : ∀ v ∈ VA, w65_dot v wtest = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨X, hX, rfl⟩ := hv
          rw [hwtest, w65_dot_charVec]
          have hinter : X ∩ interSet (S0 \ U.val) =
              interSet (insert X (S0 \ U.val)) := by
            rw [w65_interSet_insert, Finset.inter_comm]
          rw [hinter]
          apply w65_even_cast.mp
          apply hstrong (insert X (S0 \ U.val)).card
            (Finset.card_pos.mpr ⟨X, Finset.mem_insert_self X _⟩) _ _
            (by
              intro Z hZ
              simp only [Finset.mem_insert] at hZ
              rcases hZ with rfl | hZ
              · exact hX
              · exact hS0sub (Finset.mem_sdiff.mp hZ).1)
            rfl
          have hcard_sdiff : (S0 \ U.val).card = k + 1 - U.val.card := by
            rw [Finset.card_sdiff_of_subset
              (fun Z hZ => hS0'sub (hU'.1 hZ)), hS0card]
          calc (insert X (S0 \ U.val)).card
              ≤ (S0 \ U.val).card + 1 := Finset.card_insert_le X _
            _ ≤ k := by omega
        | zero => exact w65_dot_zero_left _
        | add v w _ _ ihv ihw =>
          rw [w65_dot_add_left, ihv, ihw, add_zero]
        | smul c v _ ih =>
          rw [w65_dot_smul_left, ih, mul_zero]
      exact hgen _ hsum_mem
    rw [w65_dot_sum_left] at hdot_zero
    have hdot_union : ∀ S : SS,
        w65_dot (charVec (interSet S.val)) wtest =
          ((interSet (S.val ∪ (S0 \ U.val))).card : ZMod 2) := by
      intro S
      rw [hwtest, w65_dot_charVec]
      have hinter : interSet S.val ∩ interSet (S0 \ U.val) =
          interSet (S.val ∪ (S0 \ U.val)) := by
        ext x
        simp only [Finset.mem_inter, w65_mem_interSet, Finset.mem_union]
        constructor
        · rintro ⟨hx1, hx2⟩ B (hB | hB)
          · exact hx1 B hB
          · exact hx2 B hB
        · intro hx
          exact ⟨fun B hB => hx B (Or.inl hB),
            fun B hB => hx B (Or.inr hB)⟩
      rw [hinter]
    have hsingle : (∑ S ∈ s, g S *
        w65_dot (charVec (interSet S.val)) wtest) = g U := by
      rw [Finset.sum_eq_single U]
      · rw [hdot_union U]
        have hunion : U.val ∪ (S0 \ U.val) = S0 := by
          ext B
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (hB | ⟨hB, _⟩)
            · exact hS0'sub (hU'.1 hB)
            · exact hB
          · intro hB
            by_cases hBU : B ∈ U.val
            · exact Or.inl hBU
            · exact Or.inr ⟨hB, hBU⟩
        rw [hunion]
        rcases w65_zmod2_cases ((interSet S0).card : ZMod 2) with h | h
        · exact absurd (w65_even_cast.mpr h) (Nat.not_even_iff_odd.mpr hS0odd)
        · rw [h, mul_one]
      · intro S hSs hSU
        by_cases hgS : g S = 0
        · rw [hgS, zero_mul]
        · have hS' := (hSSmem S.val).mp S.property
          have hnotsub : ¬ U.val ⊆ S.val := by
            intro hsub
            apply hSU
            apply Subtype.ext
            have hcard1 : U.val.card ≤ S.val.card :=
              Finset.card_le_card hsub
            have hcard2 : S.val.card ≤ U.val.card :=
              hUmax S (Finset.mem_filter.mpr ⟨hSs, hgS⟩)
            exact (Finset.eq_of_subset_of_card_le hsub
              (le_of_eq (le_antisymm hcard2 hcard1))).symm
          rw [hdot_union S]
          have heven : Even (interSet (S.val ∪ (S0 \ U.val))).card := by
            apply hstrong (S.val ∪ (S0 \ U.val)).card _ _ _
              (by
                intro Z hZ
                simp only [Finset.mem_union] at hZ
                rcases hZ with hZ | hZ
                · exact hS0sub (hS0'sub (hS'.1 hZ))
                · exact hS0sub (Finset.mem_sdiff.mp hZ).1)
              rfl
            · have hSne : S.val.Nonempty :=
                Finset.card_pos.mp (by omega)
              obtain ⟨B, hB⟩ := hSne
              exact Finset.card_pos.mpr
                ⟨B, Finset.mem_union_left _ hB⟩
            · have hsubS0 : S.val ∪ (S0 \ U.val) ⊆ S0 := by
                intro Z hZ
                simp only [Finset.mem_union] at hZ
                rcases hZ with hZ | hZ
                · exact hS0'sub (hS'.1 hZ)
                · exact (Finset.mem_sdiff.mp hZ).1
              have hneS0 : S.val ∪ (S0 \ U.val) ≠ S0 := by
                intro heq
                apply hnotsub
                intro B hB
                have hBS0 : B ∈ S0 := hS0'sub (hU'.1 hB)
                have : B ∈ S.val ∪ (S0 \ U.val) := by
                  rw [heq]
                  exact hBS0
                simp only [Finset.mem_union, Finset.mem_sdiff] at this
                rcases this with h | ⟨_, h⟩
                · exact h
                · exact absurd hB h
              have hlt : (S.val ∪ (S0 \ U.val)).card < S0.card :=
                Finset.card_lt_card
                  (Finset.ssubset_iff_subset_ne.mpr ⟨hsubS0, hneS0⟩)
              omega
          rw [w65_even_cast.mp heven, mul_zero]
      · intro hUnotin
        exact absurd hUs hUnotin
    rw [hsingle] at hdot_zero
    exact hgU hdot_zero
  have hcardSS_le : SS.card ≤ Module.finrank (ZMod 2) (VC ⧸ W) := by
    have h := hindep.fintype_card_le_finrank
    rwa [Fintype.card_coe] at h
  have hquot := Submodule.finrank_quotient_add_finrank W
  have hAcard_le : A.card ≤ 2 ^ Module.finrank (ZMod 2) VA := by
    calc A.card ≤ (linClosure A).card :=
          Finset.card_le_card (w65_subset_linClosure A)
      _ = 2 ^ Module.finrank (ZMod 2) VA := w65_linClosure_card A
  have hexp_le : Module.finrank (ZMod 2) VA ≤ n / 2 - SS.card := by
    omega
  calc A.card ≤ 2 ^ Module.finrank (ZMod 2) VA := hAcard_le
    _ ≤ 2 ^ (n / 2 - SS.card) :=
        Nat.pow_le_pow_right (by norm_num) hexp_le
    _ = 2 ^ (n / 2 - (2 ^ k - k - 2)) := by rw [hSScard]

theorem w65_two_pow_ge3 {j : ℕ} (hj : 3 ≤ j) : j + 5 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [pow_succ]
      ring
    omega

theorem prove_claim_2 : claim_2 := by
  intro n k hk hn A hA hsize
  classical
  obtain ⟨A', hA'sub, hA'strong, hA'card⟩ := aux_claim_9_helper n k A hA
  have hA'size : 3 * 2 ^ (n / 2) < 4 * A'.card := by
    have hmul : 4 * (k - 1) * n = 4 * ((k - 1) * n) := by ring
    omega
  have hclog : 1 ≤ Nat.clog 2 (k - 1) :=
    Nat.clog_pos (by norm_num) (by omega)
  have hn6 : 6 ≤ n := by omega
  have hm3 : 3 ≤ n / 2 := by omega
  -- A' is k-wise for every positive k.
  have hstrong_all : ∀ j : ℕ, k ≤ j -> strongKwiseEven n j A' := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hA'strong
    | succ j hj ih =>
      intro t ht1 htj
      by_cases htj' : t ≤ j
      · exact ih t ht1 htj'
      · have ht_eq : t = j + 1 := by omega
        rw [ht_eq]
        by_contra hnot
        have hbound := w65_lemma14_strong (by omega : 2 ≤ j) ih hnot
        have hd3 : 3 ≤ 2 ^ j - j - 2 := by
          have h := w65_two_pow_ge3 (by omega : 3 ≤ j)
          omega
        have hbound2 : A'.card ≤ 2 ^ (n / 2 - 3) := by
          apply le_trans hbound
          apply Nat.pow_le_pow_right (by norm_num)
          omega
        have hpow : 2 ^ (n / 2) = 8 * 2 ^ (n / 2 - 3) := by
          conv_lhs => rw [show n / 2 = (n / 2 - 3) + 3 from by omega]
          rw [pow_add]
          norm_num
          ring
        omega
  have hall : ∀ j : ℕ, 1 ≤ j -> kwiseEven n j A' := by
    intro j hj1
    by_cases hjk : j ≤ k
    · exact hA'strong j hj1 hjk
    · exact hstrong_all j (by omega) j hj1 (le_refl j)
  obtain ⟨s, B, hdisj, hevenB, hneB, hA'blocks⟩ := w65_atoms_blocks hall
  have hcardB_ge : ∀ i, 2 ≤ (B i).card := by
    intro i
    obtain ⟨r, hr⟩ := hevenB i
    have hne : (B i).card ≠ 0 :=
      Finset.card_ne_zero.mpr (hneB i)
    omega
  have hunion_card : (w65_unionFam B).card = 2 ^ s :=
    w65_unionFam_card hdisj hneB
  have hA'le : A'.card ≤ 2 ^ s := by
    calc A'.card ≤ (w65_unionFam B).card :=
          Finset.card_le_card hA'blocks
      _ = 2 ^ s := hunion_card
  have hsum_blocks : ∑ i, (B i).card ≤ n := by
    rw [← Finset.card_biUnion]
    · calc (Finset.univ.biUnion B).card ≤ Finset.univ.card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    · intro i _ j _ hij
      exact hdisj hij
  have hs_le : s ≤ n / 2 := by
    have hsum_ge : 2 * s ≤ ∑ i, (B i).card := by
      calc 2 * s = ∑ _i : Fin s, 2 := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i, (B i).card :=
            Finset.sum_le_sum (fun i _ => hcardB_ge i)
    omega
  have hs_ge : n / 2 ≤ s := by
    by_contra h
    push Not at h
    have hpow : 2 * 2 ^ s ≤ 2 ^ (n / 2) := by
      have h1 : 2 ^ (s + 1) ≤ 2 ^ (n / 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h1
      omega
    omega
  have hs_eq : s = n / 2 := le_antisymm hs_le hs_ge
  subst hs_eq
  have hcardB : ∀ i, (B i).card = 2 := by
    intro i
    by_contra hne
    have hcard_i : 4 ≤ (B i).card := by
      obtain ⟨r, hr⟩ := hevenB i
      have hge := hcardB_ge i
      omega
    have hsum_split : (B i).card +
        ∑ j ∈ Finset.univ.erase i, (B j).card =
        ∑ j, (B j).card :=
      Finset.add_sum_erase Finset.univ (fun j => (B j).card)
        (Finset.mem_univ i)
    have hsum_erase_ge : 2 * (n / 2 - 1) ≤
        ∑ j ∈ Finset.univ.erase i, (B j).card := by
      calc 2 * (n / 2 - 1) = ∑ _j ∈ Finset.univ.erase i, 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem
              (Finset.mem_univ i)]
            simp [smul_eq_mul]
            omega
        _ ≤ ∑ j ∈ Finset.univ.erase i, (B j).card :=
            Finset.sum_le_sum (fun j _ => hcardB_ge j)
    omega
  have hunion_blocks_card : (Finset.univ.biUnion B).card = 2 * (n / 2) := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i _ => hcardB i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    · intro i _ j _ hij
      exact hdisj hij
  -- Every member of A is a union of blocks, up to the uncovered point.
  have hkey : ∀ X ∈ A, ∀ i, (∃ x, x ∈ B i ∧ x ∈ X) -> B i ⊆ X := by
    intro X hX i ⟨x, hxB, hxX⟩
    by_contra hnotsub
    obtain ⟨y, hyB, hyX⟩ : ∃ y ∈ B i, y ∉ X := by
      by_contra h
      push Not at h
      exact hnotsub h
    have hxy : x ≠ y := by
      intro h
      rw [h] at hxX
      exact hyX hxX
    have hBi : B i = {x, y} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hz'
        push Not at hz'
        have hsub : ({x, y, z} : Finset (Fin n)) ⊆ B i := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hxB
          · exact hyB
          · exact hz
        have hcard3 : ({x, y, z} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair
            (Ne.symm hz'.2)]
          simp [hxy, Ne.symm hz'.1]
        have hle := Finset.card_le_card hsub
        have hci := hcardB i
        omega
      · rw [hcardB i, Finset.card_pair hxy]
    set A'' := A'.filter (fun Y => B i ⊆ Y) with hA''def
    have hA''card_gt : 2 ^ (n / 2) < 4 * A''.card := by
      have hcover : A' ⊆ A'' ∪
          (Finset.univ.erase i).powerset.image
            (fun S => S.biUnion B) := by
        intro Y hY
        by_cases hYi : B i ⊆ Y
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hY, hYi⟩)
        · apply Finset.mem_union_right
          obtain ⟨S, hSeq⟩ := w65_mem_unionFam.mp (hA'blocks hY)
          have hiS : i ∉ S := by
            intro hi
            apply hYi
            rw [hSeq]
            exact Finset.subset_biUnion_of_mem B hi
          exact Finset.mem_image.mpr ⟨S,
            Finset.mem_powerset.mpr (fun j hj =>
              Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hj),
                Finset.mem_univ j⟩),
            hSeq.symm⟩
      have hcard_le : A'.card ≤ A''.card + 2 ^ (n / 2 - 1) := by
        calc A'.card ≤ (A'' ∪ (Finset.univ.erase i).powerset.image
                (fun S => S.biUnion B)).card :=
              Finset.card_le_card hcover
          _ ≤ A''.card + ((Finset.univ.erase i).powerset.image
                (fun S => S.biUnion B)).card := Finset.card_union_le _ _
          _ ≤ A''.card + 2 ^ (n / 2 - 1) := by
              apply Nat.add_le_add_left
              calc ((Finset.univ.erase i).powerset.image
                      (fun S => S.biUnion B)).card
                  ≤ (Finset.univ.erase i).powerset.card :=
                    Finset.card_image_le
                _ = 2 ^ (n / 2 - 1) := by
                    rw [Finset.card_powerset, Finset.card_erase_of_mem
                      (Finset.mem_univ i)]
                    simp
      have hpow : 2 ^ (n / 2) = 2 * 2 ^ (n / 2 - 1) := by
        conv_lhs => rw [show n / 2 = (n / 2 - 1) + 1 from by omega]
        rw [pow_succ]
        ring
      omega
    -- Index sets of members of A'' containing the block i.
    set U := Finset.univ.erase i with hUdef
    set 𝒮 := U.powerset.filter
      (fun S => B i ∪ S.biUnion B ∈ A'') with h𝒮def
    have h𝒮card : 𝒮.card = A''.card := by
      apply Finset.card_bij (fun S _ => B i ∪ S.biUnion B)
      · intro S hS
        exact (Finset.mem_filter.mp hS).2
      · intro S hS T hT hST
        simp only [h𝒮def, Finset.mem_filter, Finset.mem_powerset] at hS hT
        ext j
        constructor
        · intro hjS
          have hjU : j ∈ U := hS.1 hjS
          have hjne : j ≠ i := (Finset.mem_erase.mp hjU).1
          have hBj : B j ⊆ B i ∪ T.biUnion B := by
            rw [← hST]
            exact subset_trans (Finset.subset_biUnion_of_mem B hjS) Finset.subset_union_right
          obtain ⟨z, hz⟩ := hneB j
          have hz' := hBj hz
          simp only [Finset.mem_union, Finset.mem_biUnion] at hz'
          rcases hz' with hz' | ⟨t, htT, hzt⟩
          · exfalso
            have hd : Disjoint (B j) (B i) := hdisj hjne
            rw [Finset.disjoint_left] at hd
            exact hd hz hz'
          · by_cases hjt : j = t
            · rwa [hjt]
            · exfalso
              have hd : Disjoint (B j) (B t) := hdisj hjt
              rw [Finset.disjoint_left] at hd
              exact hd hz hzt
        · intro hjT
          have hjU : j ∈ U := hT.1 hjT
          have hjne : j ≠ i := (Finset.mem_erase.mp hjU).1
          have hBj : B j ⊆ B i ∪ S.biUnion B := by
            rw [hST]
            exact subset_trans (Finset.subset_biUnion_of_mem B hjT) Finset.subset_union_right
          obtain ⟨z, hz⟩ := hneB j
          have hz' := hBj hz
          simp only [Finset.mem_union, Finset.mem_biUnion] at hz'
          rcases hz' with hz' | ⟨t, htS, hzt⟩
          · exfalso
            have hd : Disjoint (B j) (B i) := hdisj hjne
            rw [Finset.disjoint_left] at hd
            exact hd hz hz'
          · by_cases hjt : j = t
            · rwa [hjt]
            · exfalso
              have hd : Disjoint (B j) (B t) := hdisj hjt
              rw [Finset.disjoint_left] at hd
              exact hd hz hzt
      · intro Y hY
        have hYA' : Y ∈ A' := (Finset.mem_filter.mp hY).1
        have hYi : B i ⊆ Y := (Finset.mem_filter.mp hY).2
        obtain ⟨T, hTeq⟩ := w65_mem_unionFam.mp (hA'blocks hYA')
        have hiT : i ∈ T := by
          by_contra hi
          obtain ⟨z, hz⟩ := hneB i
          have hzY := hYi hz
          rw [hTeq] at hzY
          simp only [Finset.mem_biUnion] at hzY
          obtain ⟨t, htT, hzt⟩ := hzY
          have hit : i ≠ t := fun h => hi (h ▸ htT)
          have hd : Disjoint (B i) (B t) := hdisj hit
          rw [Finset.disjoint_left] at hd
          exact hd hz hzt
        refine ⟨T.erase i, ?_, ?_⟩
        · simp only [h𝒮def, Finset.mem_filter, Finset.mem_powerset]
          constructor
          · intro j hj
            exact Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
          · have hYeq : B i ∪ (T.erase i).biUnion B = Y := by
              rw [hTeq]
              ext z
              simp only [Finset.mem_union, Finset.mem_biUnion,
                Finset.mem_erase]
              constructor
              · rintro (hz | ⟨t, ⟨_, htT⟩, hzt⟩)
                · exact ⟨i, hiT, hz⟩
                · exact ⟨t, htT, hzt⟩
              · rintro ⟨t, htT, hzt⟩
                by_cases hti : t = i
                · exact Or.inl (hti ▸ hzt)
                · exact Or.inr ⟨t, ⟨hti, htT⟩, hzt⟩
            rw [hYeq]
            exact hY
        · ext z
          simp only [Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_erase]
          constructor
          · rintro (hz | ⟨t, ⟨_, htT⟩, hzt⟩)
            · exact hYi hz
            · rw [hTeq]
              exact Finset.mem_biUnion.mpr ⟨t, htT, hzt⟩
          · intro hzY
            rw [hTeq] at hzY
            simp only [Finset.mem_biUnion] at hzY
            obtain ⟨t, htT, hzt⟩ := hzY
            by_cases hti : t = i
            · exact Or.inl (hti ▸ hzt)
            · exact Or.inr ⟨t, ⟨hti, htT⟩, hzt⟩
    obtain ⟨S, hS𝒮, hcomp𝒮⟩ : ∃ S ∈ 𝒮, U \ S ∈ 𝒮 := by
      by_contra hcon
      push Not at hcon
      have hdisj𝒮 : Disjoint 𝒮 (𝒮.image (fun S => U \ S)) := by
        rw [Finset.disjoint_left]
        intro Z hZ𝒮 hZim
        simp only [Finset.mem_image] at hZim
        obtain ⟨S, hS𝒮, rfl⟩ := hZim
        exact hcon S hS𝒮 hZ𝒮
      have hsub : 𝒮 ∪ 𝒮.image (fun S => U \ S) ⊆ U.powerset := by
        intro Z hZ
        simp only [Finset.mem_union, Finset.mem_image] at hZ
        rcases hZ with hZ | ⟨S, hS𝒮, rfl⟩
        · exact (Finset.mem_filter.mp hZ).1
        · exact Finset.mem_powerset.mpr Finset.sdiff_subset
      have hcard_le : 𝒮.card + 𝒮.card ≤ 2 ^ (n / 2 - 1) := by
        calc 𝒮.card + 𝒮.card
            = (𝒮 ∪ 𝒮.image (fun S => U \ S)).card := by
              rw [Finset.card_union_of_disjoint hdisj𝒮,
                Finset.card_image_of_injOn]
              intro S hS T hT hST
              simp only [h𝒮def, Finset.mem_coe, Finset.mem_filter,
                Finset.mem_powerset] at hS hT
              change U \ S = U \ T at hST
              ext j
              by_cases hjU : j ∈ U
              · constructor
                · intro hjS
                  by_contra hjT
                  have : j ∈ U \ T := Finset.mem_sdiff.mpr ⟨hjU, hjT⟩
                  rw [← hST] at this
                  exact (Finset.mem_sdiff.mp this).2 hjS
                · intro hjT
                  by_contra hjS
                  have : j ∈ U \ S := Finset.mem_sdiff.mpr ⟨hjU, hjS⟩
                  rw [hST] at this
                  exact (Finset.mem_sdiff.mp this).2 hjT
              · constructor
                · intro hjS
                  exact absurd (hS.1 hjS) hjU
                · intro hjT
                  exact absurd (hT.1 hjT) hjU
          _ ≤ U.powerset.card := Finset.card_le_card hsub
          _ = 2 ^ (n / 2 - 1) := by
              rw [Finset.card_powerset, hUdef,
                Finset.card_erase_of_mem (Finset.mem_univ i)]
              simp
      have hpow : 2 ^ (n / 2) = 2 * 2 ^ (n / 2 - 1) := by
        conv_lhs => rw [show n / 2 = (n / 2 - 1) + 1 from by omega]
        rw [pow_succ]
        ring
      omega
    set X1 := B i ∪ S.biUnion B with hX1def
    set X2 := B i ∪ (U \ S).biUnion B with hX2def
    have hX1A'' : X1 ∈ A'' := (Finset.mem_filter.mp hS𝒮).2
    have hX2A'' : X2 ∈ A'' := (Finset.mem_filter.mp hcomp𝒮).2
    have hX1X2 : X1 ∩ X2 = B i := by
      ext z
      constructor
      · intro hz
        simp only [Finset.mem_inter, hX1def, hX2def, Finset.mem_union,
          Finset.mem_biUnion] at hz
        rcases hz with ⟨hz | ⟨a, haS, hza⟩, hz' | ⟨b, hbS, hzb⟩⟩
        · exact hz
        · exact hz
        · exact hz'
        · exfalso
          by_cases hab : a = b
          · subst hab
            exact (Finset.mem_sdiff.mp hbS).2 haS
          · have hd : Disjoint (B a) (B b) := hdisj hab
            rw [Finset.disjoint_left] at hd
            exact hd hza hzb
      · intro hz
        simp only [Finset.mem_inter, hX1def, hX2def, Finset.mem_union]
        exact ⟨Or.inl hz, Or.inl hz⟩
    have hA''ge : k ≤ A''.card := by
      have hkle : 4 * (k - 1) ≤ 2 ^ (n / 2) := by
        calc 4 * (k - 1) ≤ 4 * 2 ^ Nat.clog 2 (k - 1) :=
              Nat.mul_le_mul_left 4 (Nat.le_pow_clog (by norm_num) _)
          _ = 2 ^ (Nat.clog 2 (k - 1) + 2) := by
              rw [pow_add]
              norm_num
              ring
          _ ≤ 2 ^ (n / 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hX1neX2 : X1 ≠ X2 := by
      intro heq
      have hSsub : S ⊆ U :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hS𝒮).1
      have hUne : U.Nonempty := by
        have hcardU : U.card = n / 2 - 1 := by
          rw [hUdef, Finset.card_erase_of_mem (Finset.mem_univ i)]
          simp
        exact Finset.card_pos.mp (by omega)
      obtain ⟨a, haU⟩ := hUne
      have haS : a ∈ S ↔ a ∈ U \ S := by
        constructor
        · intro haS
          have hBa : B a ⊆ X2 := by
            rw [← heq]
            exact subset_trans (Finset.subset_biUnion_of_mem B haS) Finset.subset_union_right
          obtain ⟨z, hz⟩ := hneB a
          have hz' := hBa hz
          simp only [hX2def, Finset.mem_union, Finset.mem_biUnion] at hz'
          rcases hz' with hz' | ⟨t, htS, hzt⟩
          · exfalso
            have hai : a ≠ i := (Finset.mem_erase.mp haU).1
            have hd : Disjoint (B a) (B i) := hdisj hai
            rw [Finset.disjoint_left] at hd
            exact hd hz hz'
          · by_cases hat : a = t
            · rwa [hat]
            · exfalso
              have hd : Disjoint (B a) (B t) := hdisj hat
              rw [Finset.disjoint_left] at hd
              exact hd hz hzt
        · intro haS
          have hBa : B a ⊆ X1 := by
            rw [heq]
            exact subset_trans (Finset.subset_biUnion_of_mem B haS) Finset.subset_union_right
          obtain ⟨z, hz⟩ := hneB a
          have hz' := hBa hz
          simp only [hX1def, Finset.mem_union, Finset.mem_biUnion] at hz'
          rcases hz' with hz' | ⟨t, htS, hzt⟩
          · exfalso
            have hai : a ≠ i := (Finset.mem_erase.mp haU).1
            have hd : Disjoint (B a) (B i) := hdisj hai
            rw [Finset.disjoint_left] at hd
            exact hd hz hz'
          · by_cases hat : a = t
            · rwa [hat]
            · exfalso
              have hd : Disjoint (B a) (B t) := hdisj hat
              rw [Finset.disjoint_left] at hd
              exact hd hz hzt
      by_cases haS' : a ∈ S
      · exact (Finset.mem_sdiff.mp (haS.mp haS')).2 haS'
      · exact haS' (haS.mpr (Finset.mem_sdiff.mpr ⟨haU, haS'⟩))
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (s := A'' \ {X1, X2}) (n := k - 3) (by
        rw [Finset.card_sdiff_of_subset]
        · simp [Finset.card_pair hX1neX2]
          omega
        · intro Z hZ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl
          · exact hX1A''
          · exact hX2A'')
    set F0 := insert X (insert X1 (insert X2 T)) with hF0def
    have hXA'' : X ∉ A'' := by
      intro h
      exact hnotsub (Finset.mem_filter.mp h).2
    have hF0card : F0.card = k := by
      have hX2T : X2 ∉ T := by
        intro h
        have := hTsub h
        simp only [Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] at this
        exact this.2 (by simp)
      have hX1T : X1 ∉ insert X2 T := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨hX1neX2, ?_⟩
        intro h
        have := hTsub h
        simp only [Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] at this
        exact this.2 (by simp)
      have hXT : X ∉ insert X1 (insert X2 T) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun h => hXA'' (h ▸ hX1A''), fun h => hXA'' (h ▸ hX2A''),
          fun h => hXA'' ?_⟩
        have := hTsub h
        exact (Finset.mem_sdiff.mp this).1
      rw [hF0def, Finset.card_insert_of_notMem hXT,
        Finset.card_insert_of_notMem hX1T,
        Finset.card_insert_of_notMem hX2T, hTcard]
      omega
    have hF0sub : F0 ⊆ A := by
      intro Z hZ
      simp only [hF0def, Finset.mem_insert] at hZ
      rcases hZ with rfl | rfl | rfl | hZ
      · exact hX
      · exact hA'sub (Finset.mem_filter.mp hX1A'').1
      · exact hA'sub (Finset.mem_filter.mp hX2A'').1
      · have := hTsub hZ
        exact hA'sub (Finset.mem_filter.mp
          (Finset.mem_sdiff.mp this).1).1
    have hF0inter : interSet F0 = X ∩ B i := by
      ext z
      constructor
      · intro hz
        rw [w65_mem_interSet] at hz
        have hzX : z ∈ X := hz X (by simp [hF0def])
        have hzX1 : z ∈ X1 := hz X1 (by simp [hF0def])
        have hzX2 : z ∈ X2 := hz X2 (by simp [hF0def])
        have hzB : z ∈ B i := by
          have : z ∈ X1 ∩ X2 := Finset.mem_inter.mpr ⟨hzX1, hzX2⟩
          rwa [hX1X2] at this
        exact Finset.mem_inter.mpr ⟨hzX, hzB⟩
      · intro hz
        obtain ⟨hzX, hzB⟩ := Finset.mem_inter.mp hz
        rw [w65_mem_interSet]
        intro Z hZ
        simp only [hF0def, Finset.mem_insert] at hZ
        rcases hZ with rfl | rfl | rfl | hZ
        · exact hzX
        · exact Finset.mem_union_left _ hzB
        · exact Finset.mem_union_left _ hzB
        · have hZT := hTsub hZ
          have hZA'' := (Finset.mem_sdiff.mp hZT).1
          exact (Finset.mem_filter.mp hZA'').2 hzB
    have heven := hA F0 hF0sub hF0card
    rw [hF0inter, hBi] at heven
    have hXinter : X ∩ {x, y} = {x} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzX, rfl | rfl⟩
        · rfl
        · exact absurd hzX hyX
      · intro hz
        rw [hz]
        exact ⟨hxX, Or.inl rfl⟩
    rw [hXinter] at heven
    simp at heven
  -- Assemble the Construction 1 family.
  have hbase_card : (w65_unionFam B).card = 2 ^ (n / 2) := hunion_card
  have hD_of_X : ∀ X ∈ A, ∃ D ∈ w65_unionFam B, D ⊆ X ∧
      ∀ z ∈ X, z ∈ Finset.univ.biUnion B -> z ∈ D := by
    intro X hX
    set S := Finset.univ.filter (fun i => B i ⊆ X) with hSdef
    refine ⟨S.biUnion B, w65_mem_unionFam.mpr ⟨S, rfl⟩, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_biUnion, hSdef, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz
      obtain ⟨i, hiX, hzi⟩ := hz
      exact hiX hzi
    · intro z hzX hzU
      simp only [Finset.mem_biUnion] at hzU
      obtain ⟨i, _, hzi⟩ := hzU
      have hiX : B i ⊆ X := hkey X hX i ⟨z, hzi, hzX⟩
      exact Finset.mem_biUnion.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiX⟩, hzi⟩
  by_cases hEven : Even n
  · refine ⟨w65_unionFam B, Or.inl ⟨B, hcardB, hdisj, rfl⟩, ?_⟩
    intro X hX
    obtain ⟨D, hDbase, hDX, hDcover⟩ := hD_of_X X hX
    have hXeq : X = D := by
      apply Finset.Subset.antisymm _ hDX
      intro z hzX
      apply hDcover z hzX
      have hunion_eq : Finset.univ.biUnion B = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hunion_blocks_card]
        simp
        obtain ⟨r, hr⟩ := hEven
        omega
      rw [hunion_eq]
      exact Finset.mem_univ z
    rw [hXeq]
    exact hDbase
  · have hOdd : Odd n := Nat.not_even_iff_odd.mp hEven
    have hcompl_card : (Finset.univ \ Finset.univ.biUnion B).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        hunion_blocks_card]
      simp
      obtain ⟨r, hr⟩ := hOdd
      omega
    obtain ⟨i0, hi0eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hi0B : ∀ i, i0 ∉ B i := by
      intro i hi
      have : i0 ∈ Finset.univ.biUnion B :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
      have : i0 ∈ Finset.univ \ Finset.univ.biUnion B := by
        rw [hi0eq]
        simp
      exact (Finset.mem_sdiff.mp this).2 (by assumption)
    have hi0base : ∀ D ∈ w65_unionFam B, i0 ∉ D := by
      intro D hD hi0D
      obtain ⟨S, rfl⟩ := w65_mem_unionFam.mp hD
      simp only [Finset.mem_biUnion] at hi0D
      obtain ⟨i, _, hi⟩ := hi0D
      exact hi0B i hi
    set C0 := (w65_unionFam B).filter (fun D => insert i0 D ∈ A)
      with hC0def
    have hC0card : C0.card ≤ k - 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨Dset, hDsub, hDcard⟩ := Finset.exists_subset_card_eq
        (s := C0) (n := k) (by omega)
      set F0 := Dset.image (fun D => insert i0 D) with hF0def
      have hF0sub : F0 ⊆ A := by
        intro Z hZ
        simp only [hF0def, Finset.mem_image] at hZ
        obtain ⟨D, hD, rfl⟩ := hZ
        exact (Finset.mem_filter.mp (hDsub hD)).2
      have hF0card : F0.card = k := by
        rw [hF0def, Finset.card_image_of_injOn, hDcard]
        intro D hD E hE hDE
        simp only [Finset.mem_coe] at hD hE
        change insert i0 D = insert i0 E at hDE
        have hi0D : i0 ∉ D :=
          hi0base D (Finset.mem_filter.mp (hDsub hD)).1
        have hi0E : i0 ∉ E :=
          hi0base E (Finset.mem_filter.mp (hDsub hE)).1
        have h1 : (insert i0 D).erase i0 = D :=
          Finset.erase_insert hi0D
        have h2 : (insert i0 E).erase i0 = E :=
          Finset.erase_insert hi0E
        rw [hDE] at h1
        rw [h1] at h2
        exact h2
      have hF0inter : interSet F0 = insert i0 (interSet Dset) := by
        ext z
        constructor
        · intro hz
          rw [w65_mem_interSet] at hz
          by_cases hzi0 : z = i0
          · rw [hzi0]
            exact Finset.mem_insert_self i0 _
          · apply Finset.mem_insert_of_mem
            rw [w65_mem_interSet]
            intro D hD
            have hmem := hz (insert i0 D)
              (Finset.mem_image.mpr ⟨D, hD, rfl⟩)
            simp only [Finset.mem_insert] at hmem
            rcases hmem with h | h
            · exact absurd h hzi0
            · exact h
        · intro hz
          rw [w65_mem_interSet]
          intro Z hZ
          simp only [hF0def, Finset.mem_image] at hZ
          obtain ⟨D, hD, rfl⟩ := hZ
          simp only [Finset.mem_insert] at hz
          rcases hz with hzi0 | hz
          · rw [hzi0]
            exact Finset.mem_insert_self i0 D
          · exact Finset.mem_insert_of_mem
              ((w65_mem_interSet.mp hz) D hD)
      have heven_inter : Even (interSet Dset).card := by
        have hsub : Dset ⊆ w65_unionFam B := by
          intro D hD
          exact (Finset.mem_filter.mp (hDsub hD)).1
        have hne : Dset.Nonempty :=
          Finset.card_pos.mp (by rw [hDcard]; omega)
        have h := w65_inter_unionFam_mod hdisj
          (fun i => by rw [hcardB i]) hsub hne
        rwa [Nat.even_iff]
      have heven := hA F0 hF0sub hF0card
      rw [hF0inter] at heven
      have hi0inter : i0 ∉ interSet Dset := by
        intro h
        have hne : Dset.Nonempty :=
          Finset.card_pos.mp (by rw [hDcard]; omega)
        obtain ⟨D, hD⟩ := hne
        have hi0D : i0 ∈ D := (w65_mem_interSet.mp h) D hD
        exact hi0base D (Finset.mem_filter.mp (hDsub hD)).1 hi0D
      rw [Finset.card_insert_of_notMem hi0inter] at heven
      obtain ⟨r, hr⟩ := heven_inter
      obtain ⟨r', hr'⟩ := heven
      omega
    have hkle : k - 1 ≤ 2 ^ (n / 2) := by
      calc k - 1 ≤ 2 ^ Nat.clog 2 (k - 1) :=
            Nat.le_pow_clog (by norm_num) _
        _ ≤ 2 ^ (n / 2) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq
      (s := w65_unionFam B \ C0) (n := (k - 1) - C0.card) (by
        rw [Finset.card_sdiff_of_subset]
        · rw [hbase_card]
          omega
        · exact Finset.filter_subset _ _)
    set C' := C0 ∪ E with hC'def
    have hC'sub : C' ⊆ w65_unionFam B := by
      intro D hD
      simp only [hC'def, Finset.mem_union] at hD
      rcases hD with hD | hD
      · exact (Finset.mem_filter.mp hD).1
      · exact (Finset.mem_sdiff.mp (hEsub hD)).1
    have hC'card : C'.card = k - 1 := by
      have hdisjCE : Disjoint C0 E := by
        rw [Finset.disjoint_left]
        intro D hD hDE
        exact (Finset.mem_sdiff.mp (hEsub hDE)).2 hD
      rw [hC'def, Finset.card_union_of_disjoint hdisjCE, hEcard]
      omega
    refine ⟨w65_unionFam B ∪ C'.image (fun D => insert i0 D),
      Or.inr ⟨hOdd, B, i0, C', hcardB, hdisj, hi0B, hC'sub, hC'card,
        rfl⟩, ?_⟩
    intro X hX
    obtain ⟨D, hDbase, hDX, hDcover⟩ := hD_of_X X hX
    by_cases hi0X : i0 ∈ X
    · have hXeq : X = insert i0 D := by
        apply Finset.Subset.antisymm
        · intro z hzX
          by_cases hzi0 : z = i0
          · rw [hzi0]
            exact Finset.mem_insert_self i0 D
          · apply Finset.mem_insert_of_mem
            apply hDcover z hzX
            by_contra hzU
            have : z ∈ Finset.univ \ Finset.univ.biUnion B :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzU⟩
            rw [hi0eq] at this
            simp only [Finset.mem_singleton] at this
            exact hzi0 this
        · intro z hz
          simp only [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact hi0X
          · exact hDX hz
      have hDC' : D ∈ C' := by
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hDbase, by rw [← hXeq]; exact hX⟩
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨D, hDC', hXeq.symm⟩
    · have hXeq : X = D := by
        apply Finset.Subset.antisymm _ hDX
        intro z hzX
        apply hDcover z hzX
        by_contra hzU
        have : z ∈ Finset.univ \ Finset.univ.biUnion B :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzU⟩
        rw [hi0eq] at this
        simp only [Finset.mem_singleton] at this
        rw [this] at hzX
        exact hi0X hzX
      apply Finset.mem_union_left
      rw [hXeq]
      exact hDbase

end Sub.S9320
