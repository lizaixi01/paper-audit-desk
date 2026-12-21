import Mathlib
import Audit.A8778

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9337

open Finset
open Audit.A8778

noncomputable def monoTerm {n : ℕ} {F : Type} [Field F]
    (P : MvPolynomial (Fin n) F) (a b : Fin n → F)
    (s : Fin n →₀ ℕ) (T : Finset (Fin n)) : F :=
  P.coeff s * (∏ i ∈ T, a i) * ∏ i ∈ s.support \ T, (-b i)

theorem supp_card_le_aux {n d : ℕ} {F : Type} [Field F]
    (P : MvPolynomial (Fin n) F)
    (hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i P ≤ 1)
    (htot : MvPolynomial.totalDegree P ≤ d)
    {s : Fin n →₀ ℕ} (hs : s ∈ P.support) : s.support.card ≤ d := by
  have hsi : ∀ i ∈ s.support, s i = 1 := by
    intro i hi
    have h1 : s i ≤ 1 := le_trans (MvPolynomial.le_degreeOf_of_mem_support i hs) (hdeg i)
    have h2 : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
    omega
  have hcard : s.support.card = s.sum (fun _ e => e) := by
    rw [Finsupp.sum]
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsi i hi]
  rw [hcard]
  exact le_trans (MvPolynomial.le_totalDegree hs) htot

theorem eval_eq_sum_term_aux {n : ℕ} {F : Type} [Field F]
    (P : MvPolynomial (Fin n) F)
    (hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i P ≤ 1)
    (a b : Fin n → F) :
    MvPolynomial.eval (a - b) P =
      ∑ s ∈ P.support, ∑ T ∈ s.support.powerset, monoTerm P a b s T := by
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro s hs
  have hsi : ∀ i ∈ s.support, s i = 1 := by
    intro i hi
    have h1 : s i ≤ 1 := le_trans (MvPolynomial.le_degreeOf_of_mem_support i hs) (hdeg i)
    have h2 : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
    omega
  have hprod : (∏ i ∈ s.support, (a - b) i ^ s i) =
      ∏ i ∈ s.support, (a i + -b i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hsi i hi, pow_one]
    simp [Pi.sub_apply, sub_eq_add_neg]
  rw [hprod, Finset.prod_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  unfold monoTerm
  ring

noncomputable def vecW {n d : ℕ} {F : Type} [Field F]
    (P : MvPolynomial (Fin n) F) (a : Fin n → F) :
    ({T : Finset (Fin n) // T.card ≤ d / 2} ⊕
      {T : Finset (Fin n) // T.card ≤ d / 2}) → F
  | Sum.inl T => ∏ i ∈ T.val, a i
  | Sum.inr U => ∑ s ∈ P.support,
      ∑ T ∈ s.support.powerset.filter
          (fun T => d / 2 < T.card ∧ s.support \ T = U.val),
        P.coeff s * (-1) ^ U.val.card * ∏ i ∈ T, a i

noncomputable def vecV {n d : ℕ} {F : Type} [Field F]
    (P : MvPolynomial (Fin n) F) (b : Fin n → F) :
    ({T : Finset (Fin n) // T.card ≤ d / 2} ⊕
      {T : Finset (Fin n) // T.card ≤ d / 2}) → F
  | Sum.inl T => ∑ s ∈ P.support,
      if T.val ⊆ s.support then
        P.coeff s * (-1) ^ (s.support \ T.val).card *
          ∏ i ∈ s.support \ T.val, b i
      else 0
  | Sum.inr U => ∏ i ∈ U.val, b i

theorem dot_eq_eval_aux {n d : ℕ} {F : Type} [Field F]
    (P : MvPolynomial (Fin n) F)
    (hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i P ≤ 1)
    (htot : MvPolynomial.totalDegree P ≤ d)
    (a b : Fin n → F) :
    (∑ x, vecW (d := d) P a x * vecV (d := d) P b x) =
      MvPolynomial.eval (a - b) P := by
  have hfirst :
      (∑ T : {T : Finset (Fin n) // T.card ≤ d / 2},
        vecW (d := d) P a (Sum.inl T) * vecV (d := d) P b (Sum.inl T)) =
      ∑ s ∈ P.support,
        ∑ T ∈ s.support.powerset.filter (fun T => T.card ≤ d / 2),
          monoTerm P a b s T := by
    calc
      _ = ∑ T : {T : Finset (Fin n) // T.card ≤ d / 2},
            ∑ s ∈ P.support,
              if T.val ⊆ s.support then monoTerm P a b s T.val else 0 := by
        apply Finset.sum_congr rfl
        intro T _
        unfold vecW vecV
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hsub : T.val ⊆ s.support
        · rw [if_pos hsub, if_pos hsub]
          unfold monoTerm
          rw [Finset.prod_neg]
          ring
        · rw [if_neg hsub, if_neg hsub, mul_zero]
      _ = ∑ s ∈ P.support,
            ∑ T : {T : Finset (Fin n) // T.card ≤ d / 2},
              if T.val ⊆ s.support then monoTerm P a b s T.val else 0 :=
        Finset.sum_comm
      _ = ∑ s ∈ P.support,
            ∑ T ∈ s.support.powerset.filter (fun T => T.card ≤ d / 2),
              monoTerm P a b s T := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.sum_subtype
          (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d / 2))
          (by simp) (fun T => if T ⊆ s.support then monoTerm P a b s T else 0)]
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun T _ => rfl)
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powerset]
        tauto
  have hsecond :
      (∑ U : {T : Finset (Fin n) // T.card ≤ d / 2},
        vecW (d := d) P a (Sum.inr U) * vecV (d := d) P b (Sum.inr U)) =
      ∑ s ∈ P.support,
        ∑ T ∈ s.support.powerset.filter (fun T => d / 2 < T.card),
          monoTerm P a b s T := by
    calc
      _ = ∑ U : {T : Finset (Fin n) // T.card ≤ d / 2},
            ∑ s ∈ P.support,
              ∑ T ∈ s.support.powerset.filter
                  (fun T => d / 2 < T.card ∧ s.support \ T = U.val),
                monoTerm P a b s T := by
        apply Finset.sum_congr rfl
        intro U _
        unfold vecW vecV
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro T hT
        have hU : s.support \ T = U.val :=
          (Finset.mem_filter.mp hT).2.2
        unfold monoTerm
        rw [hU, Finset.prod_neg]
        ring
      _ = ∑ s ∈ P.support,
            ∑ U : {T : Finset (Fin n) // T.card ≤ d / 2},
              ∑ T ∈ s.support.powerset.filter
                  (fun T => d / 2 < T.card ∧ s.support \ T = U.val),
                monoTerm P a b s T :=
        Finset.sum_comm
      _ = ∑ s ∈ P.support,
            ∑ T ∈ s.support.powerset.filter (fun T => d / 2 < T.card),
              monoTerm P a b s T := by
        apply Finset.sum_congr rfl
        intro s hs
        calc
          _ = ∑ U : {T : Finset (Fin n) // T.card ≤ d / 2},
                ∑ T ∈ s.support.powerset,
                  if d / 2 < T.card ∧ s.support \ T = U.val then
                    monoTerm P a b s T else 0 := by
            apply Finset.sum_congr rfl
            intro U _
            rw [Finset.sum_filter]
          _ = ∑ T ∈ s.support.powerset,
                ∑ U : {T : Finset (Fin n) // T.card ≤ d / 2},
                  if d / 2 < T.card ∧ s.support \ T = U.val then
                    monoTerm P a b s T else 0 :=
            Finset.sum_comm
          _ = ∑ T ∈ s.support.powerset,
                if d / 2 < T.card then monoTerm P a b s T else 0 := by
            apply Finset.sum_congr rfl
            intro T hT
            by_cases hTcard : d / 2 < T.card
            · rw [if_pos hTcard]
              have hsub : T ⊆ s.support := Finset.mem_powerset.mp hT
              have hcard_le : (s.support \ T).card ≤ d / 2 := by
                have h1 := supp_card_le_aux P hdeg htot hs
                have h2 := Finset.card_sdiff (s := T) (t := s.support)
                rw [Finset.inter_eq_left.mpr hsub] at h2
                have h3 := Finset.card_le_card hsub
                omega
              have hsum :
                  (∑ U : {T : Finset (Fin n) // T.card ≤ d / 2},
                    if d / 2 < T.card ∧ s.support \ T = U.val then
                      monoTerm P a b s T else 0) =
                  ∑ U : {T : Finset (Fin n) // T.card ≤ d / 2},
                    if U = ⟨s.support \ T, hcard_le⟩ then
                      monoTerm P a b s T else 0 := by
                apply Finset.sum_congr rfl
                intro U _
                by_cases hU : U = ⟨s.support \ T, hcard_le⟩
                · rw [if_pos hU, if_pos ⟨hTcard, congrArg Subtype.val hU.symm⟩]
                · rw [if_neg hU, if_neg]
                  rintro ⟨-, hval⟩
                  apply hU
                  exact Subtype.ext hval.symm
              rw [hsum, Finset.sum_ite_eq']
              simp
            · rw [if_neg hTcard]
              apply Finset.sum_eq_zero
              intro U _
              rw [if_neg]
              rintro ⟨h, -⟩
              exact hTcard h
          _ = ∑ T ∈ s.support.powerset.filter (fun T => d / 2 < T.card),
                monoTerm P a b s T := by
            rw [Finset.sum_filter]
  rw [Fintype.sum_sum_type, hfirst, hsecond,
    eval_eq_sum_term_aux P hdeg a b, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [show s.support.powerset.filter (fun T => d / 2 < T.card) =
      s.support.powerset.filter (fun T => ¬ T.card ≤ d / 2) from by
    ext T
    simp [not_le]]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem card_low_aux (n d : ℕ) :
    Fintype.card {T : Finset (Fin n) // T.card ≤ d / 2} =
      ∑ i ∈ Finset.range (d / 2 + 1), Nat.choose n i := by
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range (d / 2 + 1)) ?_]
  · apply Finset.sum_congr rfl
    intro i hi
    have hset : (Finset.univ.filter
        (fun T : Finset (Fin n) => T.card ≤ d / 2)).filter
        (fun T => T.card = i) = Finset.powersetCard i Finset.univ := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨-, h2⟩
        exact ⟨Finset.subset_univ T, h2⟩
      · rintro ⟨-, h2⟩
        refine ⟨?_, h2⟩
        rw [h2]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hset, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
  · intro T hT
    have hT' : T.card ≤ d / 2 := (Finset.mem_filter.mp hT).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hT')

theorem prove_claim_2 : Audit.A8778.claim_2 := by
  intro n d _hn F _ P A hdeg htot hcard hvan
  by_contra hne
  have hsum_pos : 0 < ∑ i ∈ Finset.range (d / 2 + 1), Nat.choose n i := by
    have h := Finset.single_le_sum (f := fun i => Nat.choose n i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < d / 2 + 1))
    simp at h
    omega
  have hAfin : A.Finite :=
    Set.finite_of_ncard_pos (by omega)
  set A' : Finset (Fin n → F) := hAfin.toFinset with hA'def
  haveI : Fintype A := hAfin.fintype
  have hA'card : Finset.card A' = A.ncard := by
    show Finset.card hAfin.toFinset = A.ncard
    rw [Set.Finite.card_toFinset hAfin, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  have hmem : ∀ a : A', a.val ∈ A := by
    intro a
    exact (Set.Finite.mem_toFinset hAfin).mp a.property
  have hindep : LinearIndependent F
      (fun a : A' => vecW (n := n) (d := d) P a.val) := by
    rw [linearIndependent_iff']
    intro s g hg a ha
    have hdot :
        (∑ x, (∑ a' ∈ s, g a' • vecW (n := n) (d := d) P a'.val) x *
          vecV (n := n) (d := d) P a.val x) = 0 := by
      rw [hg]
      simp
    have hswap :
        (∑ x, (∑ a' ∈ s, g a' • vecW (n := n) (d := d) P a'.val) x *
          vecV (n := n) (d := d) P a.val x) =
        ∑ a' ∈ s, g a' * MvPolynomial.eval (a'.val - a.val) P := by
      calc
        _ = ∑ x, ∑ a' ∈ s,
              (g a' * vecW (n := n) (d := d) P a'.val x) *
                vecV (n := n) (d := d) P a.val x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a' _
          simp [Pi.smul_apply, smul_eq_mul]
        _ = ∑ a' ∈ s, ∑ x,
              (g a' * vecW (n := n) (d := d) P a'.val x) *
                vecV (n := n) (d := d) P a.val x :=
          Finset.sum_comm
        _ = ∑ a' ∈ s, g a' *
              MvPolynomial.eval (a'.val - a.val) P := by
          apply Finset.sum_congr rfl
          intro a' _
          rw [← dot_eq_eval_aux P hdeg htot a'.val a.val, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    rw [hswap] at hdot
    have hsingle :
        (∑ a' ∈ s, g a' * MvPolynomial.eval (a'.val - a.val) P) =
          g a * MvPolynomial.eval 0 P := by
      rw [Finset.sum_eq_single a]
      · rw [sub_self]
      · intro a' _ haa'
        have hne' : a'.val ≠ a.val := by
          intro hval
          exact haa' (Subtype.ext hval)
        rw [hvan a'.val (hmem a') a.val (hmem a) hne', mul_zero]
      · intro hna
        exact absurd ha hna
    rw [hsingle] at hdot
    rcases mul_eq_zero.mp hdot with h | h
    · exact h
    · exact absurd h hne
  have hle := hindep.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_sum, card_low_aux,
    Fintype.card_coe] at hle
  omega

end Sub.S9337
