import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9313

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

theorem prove_claim_9 : claim_9 := by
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

end Sub.S9313
