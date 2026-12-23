import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9301

open Audit.A8662

def w65_char {α : Type} [Fintype α] [DecidableEq α] (K : Type) [CommRing K]
    (B : Finset α) : α -> K :=
  fun x => if x ∈ B then 1 else 0

theorem w65_mem_interSet {n : ℕ} {S : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ interSet S ↔ ∀ B ∈ S, x ∈ B := by
  simp [interSet]

theorem w65_even_cast {m : ℕ} : Even m ↔ ((m : ZMod 2) = 0) := by
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]

theorem w65_cast_eq_zero_of_mod {ell m : ℕ} (h : m % ell = 0) :
    ((m : ZMod ell) = 0) := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero h

theorem w65_mem_linClosure {n : ℕ} {A : Finset (Finset (Fin n))}
    {B : Finset (Fin n)} :
    B ∈ linClosure A ↔
      charVec B ∈ Submodule.span (ZMod 2) (charVec '' (A : Set (Finset (Fin n)))) := by
  simp [linClosure]

theorem w65_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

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

theorem prove_claim_3 : claim_3 := by
  intro n A h
  obtain ⟨s, B, hdisj, heven, _, hsub⟩ := w65_atoms_blocks h
  exact ⟨s, B, hdisj, heven, hsub⟩

theorem prove_claim_6 : claim_6 := by
  intro n k hk A hstrong hnot
  classical
  rw [kwiseEven] at hnot
  push Not at hnot
  obtain ⟨S0, hS0sub, hS0card, hodd⟩ := hnot
  have hodd' : ¬ Even (interSet S0).card := Nat.not_even_iff_odd.mpr hodd
  set PP := S0.powerset.filter (fun P => P.Nonempty) with hPP
  have hatom : ∀ P ∈ PP, (w65_atom S0 P).Nonempty := by
    intro P hP
    simp only [hPP, Finset.mem_filter, Finset.mem_powerset] at hP
    obtain ⟨hPsub, hPne⟩ := hP
    have hcast : ((w65_atom S0 P).card : ZMod 2) = 1 := by
      rw [w65_atom_card_cast hPsub]
      rw [Finset.sum_eq_single (S0 \ P)]
      · have hunion : P ∪ (S0 \ P) = S0 := by
          ext B
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (hB | ⟨hB, _⟩)
            · exact hPsub hB
            · exact hB
          · intro hB
            by_cases hBP : B ∈ P
            · exact Or.inl hBP
            · exact Or.inr ⟨hB, hBP⟩
        rw [hunion]
        rcases w65_zmod2_cases ((interSet S0).card : ZMod 2) with h | h
        · exact absurd (w65_even_cast.mpr h) hodd'
        · exact h
      · intro U hU hUne
        rw [Finset.mem_powerset] at hU
        have hsub : P ∪ U ⊆ A := by
          intro B hB
          simp only [Finset.mem_union] at hB
          rcases hB with hB | hB
          · exact hS0sub (hPsub hB)
          · exact hS0sub (Finset.mem_sdiff.mp (hU hB)).1
        have hcardpos : 1 ≤ (P ∪ U).card := by
          obtain ⟨B, hB⟩ := hPne
          exact Finset.card_pos.mpr ⟨B, Finset.mem_union_left U hB⟩
        have hcardle : (P ∪ U).card ≤ k := by
          have hsubS0 : P ∪ U ⊆ S0 := by
            intro B hB
            simp only [Finset.mem_union] at hB
            rcases hB with hB | hB
            · exact hPsub hB
            · exact (Finset.mem_sdiff.mp (hU hB)).1
          have hneS0 : P ∪ U ≠ S0 := by
            intro heq
            apply hUne
            apply Finset.Subset.antisymm hU
            intro B hB
            simp only [Finset.mem_sdiff] at hB
            have : B ∈ P ∪ U := by rw [heq]; exact hB.1
            simp only [Finset.mem_union] at this
            rcases this with h | h
            · exact absurd h hB.2
            · exact h
          have hlt : (P ∪ U).card < S0.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsubS0, hneS0⟩)
          omega
        exact w65_even_cast.mp
          (hstrong (P ∪ U).card hcardpos hcardle (P ∪ U) hsub rfl)
      · intro hnotmem
        exfalso
        apply hnotmem
        rw [Finset.mem_powerset]
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hcast
    simp at hcast
  have hPPcard : PP.card = 2 ^ (k + 1) - 1 := by
    have heq : PP = S0.powerset \ {∅} := by
      ext P
      simp [hPP, Finset.nonempty_iff_ne_empty]
    rw [heq, Finset.card_sdiff_of_subset]
    · rw [Finset.card_powerset, hS0card]
      simp
    · intro P hP
      simp only [Finset.mem_singleton] at hP
      rw [hP]
      exact Finset.empty_mem_powerset S0
  have hsum : PP.card ≤ ∑ P ∈ PP, (w65_atom S0 P).card := by
    calc PP.card = ∑ P ∈ PP, 1 := by simp
      _ ≤ ∑ P ∈ PP, (w65_atom S0 P).card := by
          apply Finset.sum_le_sum
          intro P hP
          exact Finset.card_pos.mpr (hatom P hP)
  have hbiUnion : (∑ P ∈ PP, (w65_atom S0 P).card) ≤ n := by
    rw [← Finset.card_biUnion]
    · calc (PP.biUnion (w65_atom S0)).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    · intro P hP Q hQ hPQ
      simp only [Finset.mem_coe, hPP, Finset.mem_filter,
        Finset.mem_powerset] at hP hQ
      exact w65_atom_disjoint hP.1 hQ.1 hPQ
  omega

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

theorem prove_claim_8 : claim_8 := by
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
theorem w65_inter_card_cast_mod {ell n : ℕ} (S : Finset (Finset (Fin n))) :
    ((interSet S).card : ZMod ell) =
      ∑ x, ∏ B ∈ S, w65_char (ZMod ell) B x := by
  classical
  have hterm : ∀ x : Fin n, ∏ B ∈ S, w65_char (ZMod ell) B x =
      if x ∈ interSet S then 1 else 0 := by
    intro x
    by_cases hx : x ∈ interSet S
    · rw [if_pos hx]
      apply Finset.prod_eq_one
      intro B hB
      have hxB : x ∈ B := (w65_mem_interSet.mp hx) B hB
      simp [w65_char, hxB]
    · rw [if_neg hx]
      rw [w65_mem_interSet] at hx
      push Not at hx
      obtain ⟨B, hB, hxB⟩ := hx
      apply Finset.prod_eq_zero hB
      simp [w65_char, hxB]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_boole]
  have hfil : Finset.univ.filter (fun x : Fin n => x ∈ interSet S) =
      interSet S := by
    ext x
    simp
  rw [hfil]

theorem w65_union_card_cast_mod {ell n : ℕ} (S : Finset (Finset (Fin n))) :
    ((S.biUnion id).card : ZMod ell) =
      ∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
        (-1 : ZMod ell) ^ (U.card + 1) * ((interSet U).card : ZMod ell) := by
  classical
  have hpoint : ∀ x : Fin n,
      (if x ∈ S.biUnion id then (1 : ZMod ell) else 0) =
        ∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
          (-1 : ZMod ell) ^ (U.card + 1) *
            ∏ B ∈ U, w65_char (ZMod ell) B x := by
    intro x
    have hexpand : (∏ B ∈ S, (1 - w65_char (ZMod ell) B x)) =
        ∑ U ∈ S.powerset, (-1 : ZMod ell) ^ U.card *
          ∏ B ∈ U, w65_char (ZMod ell) B x := by
      have h1 : ∀ B : Finset (Fin n),
          (1 - w65_char (ZMod ell) B x) =
            1 + (- w65_char (ZMod ell) B x) :=
        fun B => sub_eq_add_neg 1 _
      rw [Finset.prod_congr rfl (fun B _ => h1 B), Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.prod_neg]
    have hsplit : (∑ U ∈ S.powerset, (-1 : ZMod ell) ^ U.card *
          ∏ B ∈ U, w65_char (ZMod ell) B x) =
        1 + ∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
          (-1 : ZMod ell) ^ U.card *
            ∏ B ∈ U, w65_char (ZMod ell) B x := by
      have hmem : (∅ : Finset (Finset (Fin n))) ∈ S.powerset :=
        Finset.empty_mem_powerset S
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase : S.powerset.erase ∅ =
          S.powerset.filter (fun U => U.Nonempty) := by
        ext U
        simp [Finset.nonempty_iff_ne_empty]
        tauto
      rw [herase]
      simp
    by_cases hx : x ∈ S.biUnion id
    · rw [if_pos hx]
      simp only [Finset.mem_biUnion, id_eq] at hx
      obtain ⟨B, hB, hxB⟩ := hx
      have hprod : (∏ C ∈ S, (1 - w65_char (ZMod ell) C x)) = 0 := by
        apply Finset.prod_eq_zero hB
        simp [w65_char, hxB]
      rw [hexpand, hsplit] at hprod
      have hsum : (∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
            (-1 : ZMod ell) ^ (U.card + 1) *
              ∏ B ∈ U, w65_char (ZMod ell) B x) =
          - ∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
            (-1 : ZMod ell) ^ U.card *
              ∏ B ∈ U, w65_char (ZMod ell) B x := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro U _
        rw [pow_succ]
        ring
      rw [hsum]
      exact add_eq_zero_iff_eq_neg.mp hprod
    · rw [if_neg hx]
      have hprod : (∏ C ∈ S, (1 - w65_char (ZMod ell) C x)) = 1 := by
        apply Finset.prod_eq_one
        intro C hC
        have hxC : x ∉ C := by
          intro h
          apply hx
          exact Finset.mem_biUnion.mpr ⟨C, hC, h⟩
        simp [w65_char, hxC]
      rw [hexpand, hsplit] at hprod
      have hsum : (∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
            (-1 : ZMod ell) ^ (U.card + 1) *
              ∏ B ∈ U, w65_char (ZMod ell) B x) =
          - ∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
            (-1 : ZMod ell) ^ U.card *
              ∏ B ∈ U, w65_char (ZMod ell) B x := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro U _
        rw [pow_succ]
        ring
      rw [hsum]
      have h0 : (∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
          (-1 : ZMod ell) ^ U.card *
            ∏ B ∈ U, w65_char (ZMod ell) B x) = 0 :=
        add_left_cancel (a := (1 : ZMod ell)) (by simpa using hprod)
      rw [h0, neg_zero]
  calc ((S.biUnion id).card : ZMod ell)
      = ∑ x, (if x ∈ S.biUnion id then (1 : ZMod ell) else 0) := by
        rw [Finset.sum_boole]
        have hfil : Finset.univ.filter
            (fun x : Fin n => x ∈ S.biUnion id) = S.biUnion id := by
          ext x
          simp
        rw [hfil]
    _ = ∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
          ∑ x, (-1 : ZMod ell) ^ (U.card + 1) *
            ∏ B ∈ U, w65_char (ZMod ell) B x := by
        rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_comm]
    _ = ∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
          (-1 : ZMod ell) ^ (U.card + 1) *
            ((interSet U).card : ZMod ell) := by
        apply Finset.sum_congr rfl
        intro U _
        rw [← Finset.mul_sum, ← w65_inter_card_cast_mod]

theorem w65_castAdd_mem_dupSet {n : ℕ} {Y : Finset (Fin n)} {x : Fin n} :
    Fin.castAdd n x ∈ dupSet Y ↔ x ∈ Y := by
  constructor
  · intro h
    simp only [dupSet, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨z, hzY, hz⟩ | ⟨z, _, hz⟩
    · have : z = x := by
        have hval := congrArg Fin.val hz
        simp only [Fin.val_castAdd] at hval
        exact Fin.ext hval
      rwa [this] at hzY
    · exfalso
      have hval := congrArg Fin.val hz
      simp only [Fin.val_castAdd, Fin.addNat] at hval
      have hx := x.isLt
      omega
  · intro hx
    simp only [dupSet, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨x, hx, rfl⟩

theorem w65_addNat_mem_dupSet {n : ℕ} {Y : Finset (Fin n)} {x : Fin n} :
    Fin.addNat x n ∈ dupSet Y ↔ x ∉ Y := by
  constructor
  · intro h
    simp only [dupSet, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at h
    rcases h with ⟨z, _, hz⟩ | ⟨z, hzY, hz⟩
    · exfalso
      have hval := congrArg Fin.val hz
      simp only [Fin.val_castAdd, Fin.addNat] at hval
      have hx := x.isLt
      omega
    · have : z = x := by
        have hval := congrArg Fin.val hz
        simp only [Fin.addNat] at hval
        apply Fin.ext
        omega
      rwa [this] at hzY
  · intro hx
    simp only [dupSet, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨x, hx, rfl⟩

theorem w65_dupSet_injective {n : ℕ} :
    Function.Injective (dupSet : Finset (Fin n) -> Finset (Fin (n + n))) := by
  intro Y Z h
  ext x
  have hx : Fin.castAdd n x ∈ dupSet Y ↔ Fin.castAdd n x ∈ dupSet Z := by
    rw [h]
  rwa [w65_castAdd_mem_dupSet, w65_castAdd_mem_dupSet] at hx

theorem w65_dup_inter_card {n : ℕ} (S : Finset (Finset (Fin n))) :
    (interSet (S.image dupSet)).card =
      (interSet S).card + (Finset.univ \ S.biUnion id).card := by
  classical
  have heq : interSet (S.image dupSet) =
      (interSet S).image (Fin.castAdd n) ∪
        (Finset.univ \ S.biUnion id).image (fun x => Fin.addNat x n) := by
    ext y
    by_cases hy : y.val < n
    · set x : Fin n := ⟨y.val, hy⟩ with hxdef
      have hyx : y = Fin.castAdd n x := Fin.ext rfl
      constructor
      · intro h
        rw [w65_mem_interSet] at h
        have hxinter : x ∈ interSet S := by
          rw [w65_mem_interSet]
          intro Y hY
          have hmem := h (dupSet Y)
            (Finset.mem_image.mpr ⟨Y, hY, rfl⟩)
          rw [hyx, w65_castAdd_mem_dupSet] at hmem
          exact hmem
        simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨x, hxinter, hyx.symm⟩
      · intro h
        simp only [Finset.mem_union, Finset.mem_image] at h
        rcases h with ⟨z, hzinter, hz⟩ | ⟨z, _, hz⟩
        · rw [w65_mem_interSet]
          intro W hW
          simp only [Finset.mem_image] at hW
          obtain ⟨Y, hY, rfl⟩ := hW
          have hzy : z = x := by
            have hval := congrArg Fin.val hz
            simp only [Fin.val_castAdd] at hval
            apply Fin.ext
            rw [← hval]
          rw [hyx, w65_castAdd_mem_dupSet, ← hzy]
          exact (w65_mem_interSet.mp hzinter) Y hY
        · exfalso
          have hval := congrArg Fin.val hz
          simp only [Fin.addNat] at hval
          omega
    · have hyn : n ≤ y.val := by omega
      set x : Fin n := ⟨y.val - n, by
        have := y.isLt
        omega⟩ with hxdef
      have hyx : y = Fin.addNat x n := by
        apply Fin.ext
        simp only [Fin.addNat]
        show y.val = y.val - n + n
        omega
      constructor
      · intro h
        rw [w65_mem_interSet] at h
        have hxunion : x ∉ S.biUnion id := by
          intro hxu
          simp only [Finset.mem_biUnion, id_eq] at hxu
          obtain ⟨Y, hY, hxY⟩ := hxu
          have hmem := h (dupSet Y)
            (Finset.mem_image.mpr ⟨Y, hY, rfl⟩)
          rw [hyx, w65_addNat_mem_dupSet] at hmem
          exact hmem hxY
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨x, hxunion, hyx.symm⟩
      · intro h
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at h
        rcases h with ⟨z, _, hz⟩ | ⟨z, hzunion, hz⟩
        · exfalso
          have hval := congrArg Fin.val hz
          simp only [Fin.val_castAdd] at hval
          omega
        · rw [w65_mem_interSet]
          intro W hW
          simp only [Finset.mem_image] at hW
          obtain ⟨Y, hY, rfl⟩ := hW
          have hzy : z = x := by
            have hval := congrArg Fin.val hz
            simp only [Fin.addNat] at hval
            apply Fin.ext
            show z.val = y.val - n
            omega
          rw [hyx, w65_addNat_mem_dupSet, ← hzy]
          intro hzY
          apply hzunion
          exact Finset.mem_biUnion.mpr ⟨Y, hY, hzY⟩
  rw [heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · intro a _ b _ hab
      have hval := congrArg Fin.val hab
      change a.val + n = b.val + n at hval
      apply Fin.ext
      omega
    · intro a _ b _ hab
      have hval := congrArg Fin.val hab
      simp only [Fin.val_castAdd] at hval
      exact Fin.ext hval
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_image] at hy1 hy2
    obtain ⟨a, _, rfl⟩ := hy1
    obtain ⟨b, _, hb⟩ := hy2
    have hval := congrArg Fin.val hb
    simp only [Fin.val_castAdd, Fin.addNat] at hval
    have ha := a.isLt
    omega

theorem prove_claim_14 : claim_14 := by
  intro ell n k hell hdvd hodd A hA
  classical
  refine ⟨?_, Finset.card_image_of_injective A w65_dupSet_injective⟩
  intro j hj1 hjk T hTsub hTcard
  set S := A.filter (fun Y => dupSet Y ∈ T) with hSdef
  have hSsub : S ⊆ A := Finset.filter_subset _ _
  have hTS : T = S.image dupSet := by
    ext W
    constructor
    · intro hW
      have hWA := hTsub hW
      simp only [Finset.mem_image] at hWA
      obtain ⟨Y, hY, rfl⟩ := hWA
      exact Finset.mem_image.mpr ⟨Y,
        Finset.mem_filter.mpr ⟨hY, hW⟩, rfl⟩
    · intro hW
      simp only [Finset.mem_image] at hW
      obtain ⟨Y, hY, rfl⟩ := hW
      exact (Finset.mem_filter.mp hY).2
  have hScard : S.card = j := by
    have h := congrArg Finset.card hTS
    rw [hTcard, Finset.card_image_of_injective S
      w65_dupSet_injective] at h
    exact h.symm
  rw [hTS, w65_dup_inter_card]
  have hcast : (((interSet S).card +
      (Finset.univ \ S.biUnion id).card : ℕ) : ZMod ell) = 0 := by
    have hunion_le : (S.biUnion id).card ≤ n := by
      calc (S.biUnion id).card ≤ Finset.univ.card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hsdiff : (Finset.univ \ S.biUnion id).card =
        n - (S.biUnion id).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp
    rw [hsdiff, Nat.cast_add, Nat.cast_sub hunion_le]
    have hncast : ((n : ℕ) : ZMod ell) = 0 :=
      (ZMod.natCast_eq_zero_iff n ell).mpr hdvd
    rw [hncast, zero_sub, w65_union_card_cast_mod]
    by_cases hjk' : j ≤ k - 1
    · have hinter0 : ((interSet S).card : ZMod ell) = 0 :=
        w65_cast_eq_zero_of_mod (hA j hj1 hjk' S hSsub hScard)
      rw [hinter0, zero_add]
      rw [Finset.sum_eq_zero]
      · simp
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powerset] at hU
        have hUsubA : U ⊆ A := fun B hB => hSsub (hU.1 hB)
        have hUcard_pos : 1 ≤ U.card := Finset.card_pos.mpr hU.2
        have hUcard_le : U.card ≤ k - 1 :=
          le_trans (le_trans (Finset.card_le_card hU.1)
            (le_of_eq hScard)) hjk'
        rw [w65_cast_eq_zero_of_mod
          (hA U.card hUcard_pos hUcard_le U hUsubA rfl), mul_zero]
    · have hjk_eq : j = k := by omega
      have hsum : (∑ U ∈ S.powerset.filter (fun U => U.Nonempty),
            (-1 : ZMod ell) ^ (U.card + 1) *
              ((interSet U).card : ZMod ell)) =
          ((interSet S).card : ZMod ell) := by
        rw [Finset.sum_eq_single S]
        · rw [hScard, hjk_eq]
          have hpow : (-1 : ZMod ell) ^ (k + 1) = 1 := by
            obtain ⟨m, hm⟩ := hodd
            rw [hm]
            have : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
            rw [this, pow_mul]
            simp
          rw [hpow, one_mul]
        · intro U hU hUne
          simp only [Finset.mem_filter, Finset.mem_powerset] at hU
          have hUsubA : U ⊆ A := fun B hB => hSsub (hU.1 hB)
          have hUcard_pos : 1 ≤ U.card := Finset.card_pos.mpr hU.2
          have hUcard_lt : U.card < k := by
            have hlt : U.card < S.card :=
              Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hU.1, hUne⟩)
            omega
          rw [w65_cast_eq_zero_of_mod
            (hA U.card hUcard_pos (by omega) U hUsubA rfl), mul_zero]
        · intro hnotmem
          exfalso
          apply hnotmem
          simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.Subset.refl S, ?_⟩
          exact Finset.card_pos.mp (by rw [hScard]; omega)
      rw [hsum]
      simp
  have hdvd' : ell ∣ (interSet S).card +
      (Finset.univ \ S.biUnion id).card :=
    (ZMod.natCast_eq_zero_iff _ ell).mp hcast
  exact Nat.mod_eq_zero_of_dvd hdvd'

-- Lemma 15, with the removed blocks tracked for the skew bound.

end Sub.S9301
