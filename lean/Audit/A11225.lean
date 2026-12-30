import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11225

open Finset
open scoped Classical

abbrev HV (n : ℕ) := Finset (Fin n)
abbrev HE (n : ℕ) := Finset (HV n)
abbrev HT (n : ℕ) := ℕ → HV n
abbrev HR (n : ℕ) := Fin n → ℕ → HE n

structure HData (n : ℕ) where
  r : ℕ
  E : HE n
  τ : ℝ
  ζ : ℝ

variable {n : ℕ}

def hReg (G : HData n) : Prop := ∀ e ∈ G.E, e.card = G.r

noncomputable def hInc (G : HData n) (S : HV n) : ℝ :=
  (G.E.filter (fun e => e ⊆ S)).card

noncomputable def hDeg (G : HData n) (u : Fin n) : ℝ :=
  (G.E.filter (fun e => u ∈ e)).card

noncomputable def hMass (G : HData n) (U : HV n) : ℝ := ∑ u ∈ U, hDeg G u

noncomputable def hD (G : HData n) : ℝ := hMass G univ

noncomputable def hMu (G : HData n) (U : HV n) : ℝ := hMass G U / hD G

noncomputable def hMax (G : HData n) (j : ℕ) (u : Fin n) : ℝ :=
  ((univ.filter (fun S : HV n => u ∈ S ∧ S.card = j)).sup
    (fun S => (G.E.filter (fun e => S ⊆ e)).card) : ℕ)

noncomputable def hPow (t : ℕ) : ℝ := (2 : ℝ) ^ (t.choose 2)

-- For D = 0 the displayed real divisions give zero, as in the co-degree definition.
noncomputable def hDelta (G : HData n) : ℝ :=
  hPow G.r / 2 * ∑ j ∈ Icc 2 G.r,
    ((∑ u, hMax G j u) / (G.τ^(j-1) * hD G)) / hPow (j-1)

def hSimple (G : HData n) : Prop :=
  ∀ u v : Fin n, u ≠ v → (G.E.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 1

def hSparse (G : HData n) (I : HV n) : Prop :=
  hInc G I = 0 ∨
  (∀ S ⊆ I, hInc G S ≤ (⌊G.τ ^ (G.r - 1) * G.ζ * G.E.card / n⌋₊ : ℝ) * S.card) ∨
  hInc G I ≤ 2 * (G.r : ℝ) * G.τ ^ G.r * G.E.card / G.ζ

def hTarget (G : HData n) : Prop :=
  ∃ C : (Fin G.r → HV n) → HV n,
    (∀ I : HV n, hSparse G I → ∃ T : Fin G.r → HV n,
      (∀ i, T i ⊆ I) ∧ I ⊆ C T ∧
      (∀ i, hMu G (T i) ≤ 2 * G.τ / G.ζ) ∧
      (∀ i, ((T i).card : ℝ) ≤ 2 * G.τ * n / G.ζ^2) ∧
      hMu G (C T) ≤ 1 - 1 / (G.r.factorial : ℝ) + 4*G.ζ + 2*G.r*G.τ/G.ζ) ∧
    (hSimple G → ∀ T w, C T ∩ Iic w = C (fun i => T i ∩ Iic w) ∩ Iic w)

-- [REPAIR] The degree measure is undefined in the source when the total degree is
-- zero. Use the zero extension there, without interpreting it as a probability.
-- [REPAIR] We retain even n = 0 or r = 0 with the trivial cover. Empty maxima
-- of nonnegative counts, empty sums and division by zero are zero, and r-1
-- uses natural subtraction. The proof on positive total degree needs none
-- of these conventions for empty graphs.
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : HData n), hReg G → 0 < G.τ → 0 < G.ζ → hDelta G ≤ G.ζ → hTarget G

noncomputable def hScale (G : HData n) (s : ℕ) : ℝ := G.τ ^ (G.r - s)

noncomputable def hL (G : HData n) (s j : ℕ) (u : Fin n) : ℝ :=
  ∑ k ∈ Icc 2 G.r, if j ≤ k then
    hPow G.r * (2 : ℝ)^(k-j) / hPow (s+(k-j)) * (hMax G k u / G.τ^(k-1)) else 0

noncomputable def hW (G : HData n) (s : ℕ) : ℝ :=
  if s < G.r then ∑ u, hL G (s+1) 2 u else 0

def hTrim : ℕ → HV n → HV n
  | 0, e => e
  | k+1, e => let f := hTrim k e
               if h : f.Nonempty then f.erase (f.min' h) else ∅

def hTail (s : ℕ) (e : HV n) : HV n := hTrim (e.card - s) e

def hLead (s : ℕ) (e : HV n) (v : Fin n) : Prop :=
  v ∈ hTail (s+1) e ∧ ∀ u ∈ hTail (s+1) e, v ≤ u

noncomputable def hCodeg (P : HE n) (s : ℕ) (S : HV n) : ℝ :=
  (P.filter (fun e => S ⊆ hTail s e)).card

noncomputable def hSum (P : HE n) (s : ℕ) (U : HV n) : ℝ :=
  ∑ u ∈ U, hCodeg P s {u}

def hBad (G : HData n) (s : ℕ) (P : HE n) (S : HV n) : Prop :=
  (∃ u, S = {u} ∧ hScale G s * hDeg G u < hCodeg P s S) ∨
  (2 ≤ S.card ∧ S.card ≤ s ∧ ∃ u ∈ S,
    (2 : ℝ)^s * hScale G s * G.τ^(S.card-1) * hL G (s+1) S.card u < hCodeg P s S)

def hCut (R : HR n) (v : Fin n) (s : ℕ) : HE n :=
  (Iio v).biUnion (fun u => R u s)

def hP (G : HData n) (R : HR n) (s : ℕ) : HE n :=
  if s = G.r then G.E else univ.biUnion (fun v => R v s)

noncomputable def hF (G : HData n) (R : HR n) (s : ℕ) (v : Fin n) : HE n :=
  (if s+1 = G.r then G.E else hCut R v (s+1)).filter (fun e =>
    hLead s e v ∧ ∀ S ⊆ hTail s e, ¬hBad G s (hCut R v s) S)

def hEligible (G : HData n) (R : HR n) (s : ℕ) (v : Fin n) : Prop :=
  G.ζ * (hD G / n) ≤ hDeg G v ∧
  G.ζ * hScale G (s+1) * hDeg G v ≤ ((hF G R s v).card : ℝ)

def hReplay (G : HData n) (R : HR n) (T : HT n) : Prop :=
  ∀ v s, R v s = if 1 ≤ s ∧ s < G.r ∧ v ∈ T s then hF G R s v else ∅

noncomputable def hLow (G : HData n) : HV n :=
  univ.filter (fun v => hDeg G v < G.ζ * (hD G / n))

noncomputable def hOver (G : HData n) (R : HR n) (s : ℕ) : HV n :=
  univ.filter (fun v => hScale G s * hDeg G v < hCodeg (hP G R s) s {v})

noncomputable def hA (G : HData n) (R : HR n) (s : ℕ) : HV n :=
  if s = G.r then univ else univ.filter (fun v =>
    v ∈ hLow G ∨ (∃ j, 1 ≤ j ∧ j < G.r ∧ hEligible G R j v) ∨
    ∃ j, 1 ≤ j ∧ j ≤ s ∧ v ∈ hOver G R j)

def hJ (G : HData n) (T : HT n) : HV n := (range G.r).biUnion T

def hChosen (G : HData n) (I : HV n) (R : HR n) (T : HT n) : Prop :=
  hReplay G R T ∧ T 0 = I ∩ (hOver G R 1 \ hLow G) ∧
  ∀ s, 1 ≤ s → s < G.r → T s = I.filter (hEligible G R s)

noncomputable def hCover (G : HData n) (R : HR n) (T : HT n) : HV n :=
  (univ \ hA G R 1) ∪ hLow G ∪ hJ G T

noncomputable def hY (G : HData n) (R : HR n) (s : ℕ) : HE n :=
  (hP G R s).filter (fun e => Disjoint (hTail s e) (hA G R (s-1)))

noncomputable def hH (G : HData n) (R : HR n) (s : ℕ) : HE n :=
  hY G R s ∪ (hP G R s).filter (fun e => 2 ≤ (hTail s e \ hA G R s).card)

noncomputable def hNorm (G : HData n) (s : ℕ) (U : HE n) : ℝ :=
  (U.card : ℝ) / (hScale G s * hD G)

structure HGood (G : HData n) : Prop where
  reg : hReg G
  ht : 0 < G.τ
  hz : 0 < G.ζ
  dz : hDelta G ≤ G.ζ
  pos : 0 < hD G
  small : G.ζ < 1/4
  rank : 2 ≤ G.r

theorem hct_trim_step (e : HV n) (k : ℕ) (h : (hTrim k e).Nonempty) :
    hTrim (k + 1) e = (hTrim k e).erase ((hTrim k e).min' h) := by
  rw [hTrim]
  exact dite_eq_left h

theorem hct_trim (e : HV n) (k : ℕ) (hk : k ≤ e.card) :
    (hTrim k e).card = e.card - k ∧ hTrim k e ⊆ e := by
  induction k with
  | zero => simp [hTrim]
  | succ k ih =>
    obtain ⟨hcard, hsub⟩ := ih (by omega)
    have hn : (hTrim k e).Nonempty := card_pos.mp (by omega)
    rw [hct_trim_step e k hn, card_erase_of_mem (min'_mem _ hn), hcard]
    exact ⟨by omega, Subset.trans (erase_subset _ _) hsub⟩

theorem hc_tail_card (e : HV n) (s : ℕ) (hs : s ≤ e.card) : (hTail s e).card = s := by
  rw [hTail, (hct_trim e (e.card - s) (Nat.sub_le _ _)).1, Nat.sub_sub_self hs]

theorem hc_tail_full (e : HV n) : hTail e.card e = e := by
  rw [hTail, Nat.sub_self, hTrim]

theorem hc_tail_sub (e : HV n) (s : ℕ) : hTail s e ⊆ e :=
  (hct_trim e (e.card - s) (Nat.sub_le _ _)).2

theorem hc_lead_exists (e : HV n) (s : ℕ) (hs : s < e.card) : ∃ v, hLead s e v := by
  have hn : (hTail (s + 1) e).Nonempty := by
    rw [← card_pos, hc_tail_card e (s + 1) hs]
    exact Nat.succ_pos _
  exact ⟨_, min'_mem _ hn, fun u hu => min'_le _ u hu⟩

theorem hc_lead_unique {s : ℕ} {e : HV n} {u v : Fin n}
    (hu : hLead s e u) (hv : hLead s e v) : u = v :=
  le_antisymm (hu.2 _ hv.1) (hv.2 _ hu.1)

theorem hc_lead_split {s : ℕ} {e : HV n} {v : Fin n} (hs : s < e.card)
    (h : hLead s e v) : hTail (s+1) e = insert v (hTail s e) ∧ ∀ u ∈ hTail s e, v < u := by
  have hn : (hTail (s + 1) e).Nonempty := ⟨v, h.1⟩
  have hm : (hTail (s + 1) e).min' hn = v :=
    hc_lead_unique ⟨min'_mem _ hn, fun u hu => min'_le _ u hu⟩ h
  have he : hTail s e = (hTail (s + 1) e).erase v := by
    rw [← hm, hTail, show e.card - s = e.card - (s + 1) + 1 by omega]
    exact hct_trim_step e (e.card - (s + 1)) hn
  rw [he, insert_erase h.1]
  refine ⟨rfl, fun u hu => ?_⟩
  obtain ⟨huv, hue⟩ := mem_erase.mp hu
  exact lt_of_le_of_ne (h.2 u hue) (Ne.symm huv)

theorem hc_degree_nn (G : HData n) (u : Fin n) : 0 ≤ hDeg G u :=
  Nat.cast_nonneg _

theorem hc_mass_nn (G : HData n) (S : HV n) : 0 ≤ hMass G S :=
  sum_nonneg fun u _ => hc_degree_nn G u

theorem hc_mass_mono (G : HData n) {S U : HV n} (h : S ⊆ U) :
    hMass G S ≤ hMass G U :=
  sum_le_sum_of_subset_of_nonneg h fun u _ _ => hc_degree_nn G u

theorem hc_mass_union (G : HData n) (U V : HV n) :
    hMass G (U ∪ V) ≤ hMass G U + hMass G V := by
  unfold hMass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (hc_mass_nn G (U ∩ V))

theorem hc_mass_compl (G : HData n) (U : HV n) :
    hMass G (univ \ U) = hD G - hMass G U :=
  sum_sdiff_eq_sub (subset_univ U)

-- Count incidences in both orders, retaining the original edge as the index.
theorem hcm_swap {α β : Type} (U : Finset α) (P : Finset β)
    (R : α → β → Prop) [∀ u e, Decidable (R u e)] :
    (∑ u ∈ U, ((P.filter fun e => R u e).card : ℝ)) =
      ∑ e ∈ P, ((U.filter fun u => R u e).card : ℝ) := by
  simp only [natCast_card_filter]
  exact sum_comm

theorem hc_total (G : HData n) (hg : hReg G) :
    hD G = (G.r : ℝ) * G.E.card := by
  unfold hD hMass hDeg
  rw [hcm_swap univ G.E (fun u e => u ∈ e)]
  calc
    _ = ∑ _e ∈ G.E, (G.r : ℝ) := by
      refine sum_congr rfl fun e he => ?_
      rw [filter_mem_eq_inter, univ_inter, hg e he]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem hc_codeg_nn (P : HE n) (s : ℕ) (S : HV n) : 0 ≤ hCodeg P s S :=
  Nat.cast_nonneg _

theorem hc_codeg_mono {P Q : HE n} (h : P ⊆ Q) (s : ℕ) (S : HV n) :
    hCodeg P s S ≤ hCodeg Q s S :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

theorem hc_double (P : HE n) (s : ℕ) (U : HV n) :
    hSum P s U = ∑ e ∈ P, ((hTail s e ∩ U).card : ℝ) := by
  simp only [hSum, hCodeg, singleton_subset_iff]
  rw [hcm_swap U P (fun u e => u ∈ hTail s e)]
  refine sum_congr rfl fun e _ => ?_
  rw [filter_mem_eq_inter, inter_comm]

theorem hc_double_sets (P : HE n) (s : ℕ) (U : HE n) :
    (∑ S ∈ U, hCodeg P s S) =
      ∑ e ∈ P, ((U.filter (fun S => S ⊆ hTail s e)).card : ℝ) :=
  hcm_swap U P (fun S e => S ⊆ hTail s e)

theorem hc_row_mem {G : HData n} {R : HR n} {T : HT n} (h : hReplay G R T)
    {v : Fin n} {s : ℕ} {e : HV n} (he : e ∈ R v s) :
    1 ≤ s ∧ s < G.r ∧ v ∈ T s ∧ e ∈ hF G R s v := by
  rw [h v s] at he
  split at he
  · rename_i hrow
    exact ⟨hrow.1, hrow.2.1, hrow.2.2, he⟩
  · exact (notMem_empty e he).elim

theorem hcy_cut_sub_of_ne (G : HData n) (R : HR n) (s : ℕ) (hs : s ≠ G.r)
    (v : Fin n) : hCut R v s ⊆ hP G R s := by
  rw [hP, ite_eq_right hs]
  intro e he
  obtain ⟨u, _, hu⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨u, mem_univ _, hu⟩

theorem hc_cut_sub (G : HData n) (R : HR n) (s : ℕ) (hs : s < G.r)
    (v : Fin n) : hCut R v s ⊆ hP G R s :=
  hcy_cut_sub_of_ne G R s hs.ne v

theorem hc_F_sub (G : HData n) (R : HR n) (s : ℕ) (v : Fin n) :
    hF G R s v ⊆ hP G R (s+1) := by
  intro e he
  have hprev := (mem_filter.mp he).1
  by_cases htop : s+1 = G.r
  · rw [ite_eq_left htop] at hprev
    rw [hP, ite_eq_left htop]
    exact hprev
  · rw [ite_eq_right htop] at hprev
    exact hcy_cut_sub_of_ne G R (s+1) htop v hprev

theorem hc_P_sub {G : HData n} {R : HR n} {T : HT n} (h : hReplay G R T)
    (s : ℕ) (hs : s ≤ G.r) : hP G R s ⊆ G.E := by
  refine Nat.decreasingInduction (motive := fun k _ => hP G R k ⊆ G.E) ?_ ?_ hs
  · intro k hk ih e he
    rw [hP, ite_eq_right hk.ne] at he
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp he
    exact ih (hc_F_sub G R k v (hc_row_mem h hv).2.2.2)
  · simp [hP]

theorem hc_P_early {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (h : hReplay G R T) {s : ℕ} (hs : s < G.r) {e : HV n}
    (he : e ∈ hP G R (s+1)) {v : Fin n} (hv : hLead s e v) :
    e ∈ (if s+1 = G.r then G.E else hCut R v (s+1)) := by
  have hE := hc_P_sub h (s+1) hs he
  split
  · exact hE
  · rename_i htop
    rw [hP, ite_eq_right htop] at he
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp he
    have hlead : hLead (s+1) e u := (mem_filter.mp (hc_row_mem h hu).2.2.2).2.1
    have hcard : s+1 < e.card := by
      rw [g.reg e hE]
      exact lt_of_le_of_ne hs htop
    have huv := (hc_lead_split hcard hlead).2 v hv.1
    exact mem_biUnion.mpr ⟨u, mem_Iio.mpr huv, hu⟩

theorem hc_pow_pos (t : ℕ) : 0 < hPow t := by
  unfold hPow
  positivity

theorem hc_pow_succ (t : ℕ) : hPow (t+1) = (2 : ℝ)^t * hPow t := by
  unfold hPow
  rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right, pow_add]

lemma hcc_term_nn (G : HData n) (ht : 0 < G.τ) (s j k : ℕ) (u : Fin n) :
    0 ≤ (if j ≤ k then
      hPow G.r * (2 : ℝ)^(k-j) / hPow (s+(k-j)) * (hMax G k u / G.τ^(k-1)) else 0) := by
  split
  · unfold hPow hMax
    positivity
  · exact le_rfl

theorem hc_L_nn (G : HData n) (ht : 0 < G.τ) (s j : ℕ) (u : Fin n) :
    0 ≤ hL G s j u :=
  sum_nonneg fun k _ => hcc_term_nn G ht s j k u

theorem hc_L_top (G : HData n) (ht : 0 < G.τ) (j : ℕ) (hj : 2 ≤ j)
    (hr : j ≤ G.r) (u : Fin n) : hMax G j u ≤ G.τ^(j-1) * hL G G.r j u := by
  apply (div_le_iff₀' (pow_pos ht (j-1))).mp
  have hjmem : j ∈ Icc 2 G.r := mem_Icc.mpr ⟨hj, hr⟩
  have h := single_le_sum (fun k _ => hcc_term_nn G ht G.r j k u) hjmem
  simpa only [hL, ite_eq_left (le_refl j), Nat.sub_self, pow_zero, mul_one, Nat.add_zero,
    div_self (hc_pow_pos G.r).ne', one_mul] using h

-- In the first summand the factor 2^s cancels together with the entire 2^l.
lemma hcc_shift (r s l : ℕ) (x : ℝ) :
    (2 : ℝ)^s * (hPow r * 2^l / hPow (s+1+l) * x) = hPow r / hPow (s+l) * x := by
  rw [show s+1+l = s+l+1 by omega, hc_pow_succ, pow_add]
  have h := hc_pow_pos (s+l)
  field_simp

theorem hc_L_rec (G : HData n) (ht : 0 < G.τ) (s j : ℕ) (u : Fin n) :
    (2 : ℝ)^s * hL G (s+1) j u + hL G (s+1) (j+1) u ≤ hL G s j u := by
  unfold hL
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hj : j ≤ k
  · rw [ite_eq_left hj, ite_eq_left hj, hcc_shift]
    by_cases hj' : j+1 ≤ k
    · rw [ite_eq_left hj', show s+1+(k-(j+1)) = s+(k-j) by omega, ← add_mul, ← add_div]
      have hx : 0 ≤ hMax G k u / G.τ^(k-1) := by unfold hMax; positivity
      apply mul_le_mul_of_nonneg_right _ hx
      apply div_le_div_of_nonneg_right _ (hc_pow_pos _).le
      rw [show k-j = k-(j+1)+1 by omega, pow_succ]
      have hp : (1 : ℝ) ≤ 2^(k-(j+1)) := one_le_pow₀ (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left hp (hc_pow_pos G.r).le]
    · rw [ite_eq_right hj', show k-j = 0 by omega, pow_zero, mul_one, add_zero]
  · have hj' : ¬ j+1 ≤ k := by omega
    rw [ite_eq_right hj, ite_eq_right hj', ite_eq_right hj, mul_zero, add_zero]

theorem hc_W_one {G : HData n} (g : HGood G) : hW G 1 = hD G * hDelta G := by
  rw [hW, ite_eq_left (show 1 < G.r from g.rank)]
  unfold hL hDelta
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk2 := (mem_Icc.mp hk).1
  have hQ : hPow k = (2 : ℝ)^(k-2) * 2 * hPow (k-1) := by
    have h := hc_pow_succ (k-1)
    rw [show k-1+1 = k by omega] at h
    rw [h, ← pow_succ, show k-2+1 = k-1 by omega]
  simp only [ite_eq_left hk2, show 1+1+(k-2) = k by omega, ← mul_sum, ← sum_div]
  rw [hQ]
  have ht := g.ht
  have hDpos := g.pos
  have hQpos := hc_pow_pos (k-1)
  field_simp

lemma hce_W_nn {G : HData n} (g : HGood G) (s : ℕ) : 0 ≤ hW G s := by
  unfold hW
  split
  · exact sum_nonneg fun u _ => hc_L_nn G g.ht _ _ u
  · exact le_rfl

-- The same contraction also covers the transition to the top layer and all later layers.
lemma hce_step {G : HData n} (g : HGood G) (s : ℕ) (hs : 1 ≤ s) :
    4 * hW G (s+1) ≤ hW G s := by
  by_cases hr : s+1 < G.r
  · rw [hW, ite_eq_left hr, hW, ite_eq_left (show s < G.r by omega), mul_sum]
    apply sum_le_sum
    intro u _
    have hp : (4 : ℝ) ≤ 2^(s+1) := by
      rw [show (4 : ℝ) = 2^2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_right hp (hc_L_nn G g.ht _ _ u)).trans
      ((le_add_of_nonneg_right (hc_L_nn G g.ht (s+1+1) (2+1) u)).trans
        (hc_L_rec G g.ht (s+1) 2 u))
  · rw [hW, ite_eq_right hr, mul_zero]
    exact hce_W_nn g s

theorem hc_W_upper {G : HData n} (g : HGood G) (s : ℕ) (hs : 1 ≤ s) :
    hW G s ≤ hD G * G.ζ := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [hc_W_one g]
    exact mul_le_mul_of_nonneg_left g.dz g.pos.le
  | succ s hs ih =>
    linarith only [ih, hce_step g s hs, hce_W_nn g (s+1)]

theorem hc_W_weight {G : HData n} (g : HGood G) (s : ℕ) (hs : 2 ≤ s) :
    ((s : ℝ)-1) * hW G s ≤ hD G * G.ζ / 4 := by
  induction s, hs using Nat.le_induction with
  | base =>
    norm_num
    linarith only [hce_step g 1 le_rfl, hc_W_upper g 1 le_rfl]
  | succ s hs ih =>
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    rw [Nat.cast_succ]
    calc
      _ ≤ (((s : ℝ)-1) * 4) * hW G (s+1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hs']) (hce_W_nn g _)
      _ ≤ ((s : ℝ)-1) * hW G s := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hce_step g s (by omega)) (by linarith only [hs'])
      _ ≤ _ := ih

-- Maximize the adding vertex only over rows that contribute to this codegree.
theorem hcl_latest {G : HData n} {R : HR n} {s : ℕ} (hr : s < G.r) (S : HV n)
    (hp : 0 < hCodeg (hP G R s) s S) :
    ∃ v : Fin n, (∃ e ∈ R v s, S ⊆ hTail s e) ∧
      ∀ u : Fin n, ∀ e ∈ R u s, S ⊆ hTail s e → u ≤ v := by
  let U := univ.filter (fun u : Fin n => ∃ e ∈ R u s, S ⊆ hTail s e)
  have hU : U.Nonempty := by
    unfold hCodeg at hp
    obtain ⟨e, he⟩ := card_pos.mp (Nat.cast_pos.mp hp)
    obtain ⟨hPmem, hS⟩ := mem_filter.mp he
    rw [hP, ite_eq_right hr.ne] at hPmem
    obtain ⟨u, hu, heu⟩ := mem_biUnion.mp hPmem
    exact ⟨u, mem_filter.mpr ⟨hu, e, heu, hS⟩⟩
  refine ⟨U.max' hU, (mem_filter.mp (U.max'_mem hU)).2, ?_⟩
  intro u e he hS
  exact U.le_max' u (mem_filter.mpr ⟨mem_univ _, e, he, hS⟩)

theorem hcl_step {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {s : ℕ} (hr : s < G.r) {v : Fin n} {e S : HV n}
    (hFmem : e ∈ hF G R s v) (hS : S ⊆ hTail s e) :
    v ∉ S ∧ ¬ hBad G s (hCut R v s) S ∧
      e ∈ hP G R (s+1) ∧ insert v S ⊆ hTail (s+1) e := by
  have hu := hc_F_sub G R s v hFmem
  have hcard : s < e.card := by
    rw [g.reg e (hc_P_sub run (s+1) hr hu)]
    exact hr
  obtain ⟨hlead, hsafe⟩ := (mem_filter.mp hFmem).2
  obtain ⟨hsplit, hlt⟩ := hc_lead_split hcard hlead
  refine ⟨fun hv => (lt_irrefl v) (hlt v (hS hv)), hsafe S hS, hu, ?_⟩
  rw [hsplit]
  exact insert_subset_insert v hS

theorem hc_last {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {s : ℕ} (hs : 1 ≤ s) (hr : s < G.r) (S : HV n)
    (hp : 0 < hCodeg (hP G R s) s S) :
    ∃ v : Fin n, v ∉ S ∧ ¬ hBad G s (hCut R v s) S ∧
      hCodeg (hP G R s) s S ≤ hCodeg (hCut R v s) s S +
        hCodeg (hP G R (s+1)) (s+1) (insert v S) := by
  obtain ⟨v, ⟨e, he, hS⟩, hmax⟩ := hcl_latest hr S hp
  have hrow : R v s = hF G R s v :=
    (run v s).trans (ite_eq_left ⟨hs, hr, (hc_row_mem run he).2.2.1⟩)
  rw [hrow] at he
  obtain ⟨hv, hsafe, _⟩ := hcl_step g run hr he hS
  refine ⟨v, hv, hsafe, ?_⟩
  unfold hCodeg
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro f hf
  obtain ⟨hPf, hSf⟩ := mem_filter.mp hf
  rw [hP, ite_eq_right hr.ne] at hPf
  obtain ⟨u, _, hfu⟩ := mem_biUnion.mp hPf
  rcases (hmax u f hfu hSf).lt_or_eq with hlt | rfl
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨u, mem_Iio.mpr hlt, hfu⟩, hSf⟩)
  · rw [hrow] at hfu
    exact mem_union_right _ (mem_filter.mpr (hcl_step g run hr hfu hSf).2.2)

theorem hcb_scale {G : HData n} {s : ℕ} (hr : s < G.r) :
    hScale G (s+1) * G.τ = hScale G s := by
  unfold hScale
  rw [← pow_succ, show G.r - (s+1) + 1 = G.r - s by omega]

theorem hcb_top (G : HData n) {S : HV n} {u : Fin n} (hu : u ∈ S) :
    hCodeg G.E G.r S ≤ hMax G S.card u := by
  unfold hCodeg hMax
  rw [Nat.cast_le]
  apply Finset.le_sup_of_le (b := S) (mem_filter.mpr ⟨mem_univ _, hu, rfl⟩)
  apply card_le_card
  intro e he
  obtain ⟨he', hS⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he', Subset.trans hS (hc_tail_sub e _)⟩

-- At the last contributing row the old codegree is still within the threshold.
theorem hc_code_bound {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {s : ℕ} (hr : s ≤ G.r) {S : HV n} (hj : 2 ≤ S.card)
    (hs : S.card ≤ s) {u : Fin n} (hu : u ∈ S) :
    hCodeg (hP G R s) s S ≤ hScale G s * G.τ^(S.card-1) * hL G s S.card u := by
  refine Nat.decreasingInduction (motive := fun k _ => ∀ {S : HV n}, 2 ≤ S.card →
    S.card ≤ k → u ∈ S → hCodeg (hP G R k) k S ≤
      hScale G k * G.τ^(S.card-1) * hL G k S.card u) ?_ ?_ hr hj hs hu
  · intro s hr ih S hj hs hu
    have hp : 0 ≤ hScale G s * G.τ^(S.card-1) :=
      mul_nonneg (pow_nonneg g.ht.le _) (pow_nonneg g.ht.le _)
    rcases le_or_gt (hCodeg (hP G R s) s S) 0 with hz | hz
    · exact hz.trans (mul_nonneg hp (hc_L_nn G g.ht _ _ _))
    obtain ⟨v, hv, hsafe, hstep⟩ := hc_last g run (by omega) hr S hz
    have hold : hCodeg (hCut R v s) s S ≤
        (2 : ℝ)^s * hScale G s * G.τ^(S.card-1) * hL G (s+1) S.card u :=
      le_of_not_gt fun h => hsafe (.inr ⟨hj, hs, u, hu, h⟩)
    have hcard := card_insert_of_notMem hv
    have hnew := ih (S := insert v S) (by omega) (by omega) (mem_insert_of_mem hu)
    rw [hcard, Nat.add_sub_cancel] at hnew
    refine (hstep.trans (add_le_add hold hnew)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc_L_rec G g.ht s S.card u) hp)
    rw [← hcb_scale hr, show G.τ ^ S.card = G.τ ^ (S.card-1) * G.τ by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ S.card)]]
    exact le_of_eq (by ring)
  · intro S hj hs hu
    rw [hP, ite_eq_left rfl, hScale, Nat.sub_self, pow_zero, one_mul]
    exact (hcb_top G hu).trans (hc_L_top G g.ht _ hj hs u)

theorem hcb_single {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {s : ℕ} (hs : 1 ≤ s) (hr : s < G.r) (u : Fin n) :
    hCodeg (hP G R s) s {u} ≤ hScale G s * (hDeg G u + hL G (s+1) 2 u) := by
  rcases le_or_gt (hCodeg (hP G R s) s {u}) 0 with hz | hz
  · exact hz.trans (mul_nonneg (pow_nonneg g.ht.le _)
      (add_nonneg (hc_degree_nn G _) (hc_L_nn G g.ht _ _ _)))
  obtain ⟨v, hv, hsafe, hstep⟩ := hc_last g run hs hr {u} hz
  have hold : hCodeg (hCut R v s) s {u} ≤ hScale G s * hDeg G u :=
    le_of_not_gt fun h => hsafe (.inl ⟨u, rfl, h⟩)
  have hcard : (insert v ({u} : HV n)).card = 2 := by
    rw [card_insert_of_notMem hv, card_singleton]
  have hnew := hc_code_bound g run (s := s+1) hr (S := insert v {u})
    hcard.ge (by omega) (mem_insert_of_mem (mem_singleton_self u))
  rw [hcard, show 2 - 1 = (1 : ℕ) by rfl, pow_one, hcb_scale hr] at hnew
  rw [mul_add]
  exact hstep.trans (add_le_add hold hnew)

theorem hc_sum_bound {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) (s : ℕ) (hs : 1 ≤ s) (hr : s ≤ G.r) (U : HV n) :
    hSum (hP G R s) s U ≤ hScale G s * (hMass G U + hW G s) := by
  rcases hr.lt_or_eq with hlt | rfl
  · rw [hW, ite_eq_left hlt]
    calc
      _ ≤ ∑ u ∈ U, hScale G s * (hDeg G u + hL G (s+1) 2 u) :=
        sum_le_sum fun u _ => hcb_single g run hs hlt u
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg g.ht.le _)
        exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ U)
          fun u _ _ => hc_L_nn G g.ht _ _ u)
  · simp only [hP, ite_true, hScale, Nat.sub_self, pow_zero, one_mul, hW,
      lt_self_iff_false, ite_false, add_zero]
    apply sum_le_sum
    intro u _
    unfold hCodeg hDeg
    rw [Nat.cast_le]
    apply card_le_card
    intro e he
    obtain ⟨he', hS⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he', hc_tail_sub e _ (singleton_subset_iff.mp hS)⟩

theorem hc_reverse {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) (s : ℕ) (hs : 1 ≤ s) (hr : s < G.r) (S : HV n)
    (hj : 2 ≤ S.card) (hb : hBad G s (hP G R s) S) :
    (2 : ℝ)^s * G.τ * hCodeg (hP G R (s+1)) (s+1) S ≤ hCodeg (hP G R s) s S := by
  rcases hb with ⟨u, rfl, _⟩ | ⟨_, hS, u, hu, hbad⟩
  · rw [card_singleton] at hj
    omega
  have htwo : (0 : ℝ) ≤ 2 ^ s :=
    zero_le_one.trans (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hs)).le
  have hup := hc_code_bound g run (s := s+1) hr hj (by omega) hu
  refine le_trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg htwo g.ht.le)) (le_trans ?_ hbad.le)
  rw [← hcb_scale hr]
  exact le_of_eq (by ring)

-- A simultaneous update extends the initial segment on which the equations already hold.
theorem hcr_fixed {α : Type} [Inhabited α] (step : Fin n → (Fin n → α) → α)
    (locality : ∀ v X Y, (∀ u, u < v → X u = Y u) → step v X = step v Y) :
    ∃ X, ∀ v, X v = step v X := by
  have partialSol (t : ℕ) : ∃ X, ∀ v : Fin n, v.val < t → X v = step v X := by
    induction t with
    | zero => exact ⟨fun _ => default, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      obtain ⟨X, hX⟩ := ih
      refine ⟨fun v => step v X, ?_⟩
      intro v hv
      apply locality
      intro u hu
      exact hX u (Nat.lt_of_lt_of_le hu (Nat.le_of_lt_succ hv))
  obtain ⟨X, hX⟩ := partialSol n
  exact ⟨X, fun v => hX v v.isLt⟩

theorem hcr_candidates (G : HData n) {R R' : HR n} {v : Fin n}
    (prev : ∀ u, u < v → R u = R' u) (s : ℕ) :
    hF G R s v = hF G R' s v := by
  have cuts (j : ℕ) : hCut R v j = hCut R' v j := by
    apply Finset.biUnion_congr rfl
    intro u hu
    exact congrFun (prev u (mem_Iio.mp hu)) j
  simp only [hF, cuts]

theorem hcr_eligible (G : HData n) {R R' : HR n} {v : Fin n}
    (prev : ∀ u, u < v → R u = R' u) (s : ℕ) :
    hEligible G R s v ↔ hEligible G R' s v := by
  simp only [hEligible, hcr_candidates G prev]

theorem hcr_step_eq (G : HData n) {R R' : HR n} {T T' : HT n} {v : Fin n}
    (prev : ∀ u, u < v → R u = R' u)
    (same : ∀ s, 1 ≤ s → s < G.r → (v ∈ T s ↔ v ∈ T' s)) (s : ℕ) :
    (if 1 ≤ s ∧ s < G.r ∧ v ∈ T s then hF G R s v else ∅) =
    (if 1 ≤ s ∧ s < G.r ∧ v ∈ T' s then hF G R' s v else ∅) := by
  have condEq : (1 ≤ s ∧ s < G.r ∧ v ∈ T s) ↔ (1 ≤ s ∧ s < G.r ∧ v ∈ T' s) :=
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,(same s a b).mp c⟩, fun ⟨a,b,c⟩ => ⟨a,b,(same s a b).mpr c⟩⟩
  simp only [condEq, hcr_candidates G prev]

-- Only the coordinates used by the update need to depend on strictly earlier vertices.
theorem hcr_run (G : HData n) (pick : HR n → HT n)
    (locality : ∀ v R R', (∀ u, u < v → R u = R' u) →
      ∀ s, 1 ≤ s → s < G.r → (v ∈ pick R s ↔ v ∈ pick R' s)) :
    ∃ R, hReplay G R (pick R) := by
  let step : Fin n → HR n → ℕ → HE n := fun v R s =>
    if 1 ≤ s ∧ s < G.r ∧ v ∈ pick R s then hF G R s v else ∅
  have hs : ∀ v R R', (∀ u, u < v → R u = R' u) → step v R = step v R' := by
    intro v R R' prev
    funext s
    exact hcr_step_eq G prev (locality v R R' prev) s
  obtain ⟨R, hR⟩ := hcr_fixed step hs
  exact ⟨R, fun v s => congrFun (hR v) s⟩

theorem hc_replay_exists (G : HData n) (T : HT n) : ∃ R : HR n, hReplay G R T :=
  hcr_run G (fun _ => T) (fun _ _ _ _ _ _ _ => Iff.rfl)

theorem hc_chosen_exists (G : HData n) (I : HV n) :
    ∃ (R : HR n) (T : HT n), hChosen G I R T := by
  let pick : HR n → HT n := fun R s =>
    if s = 0 then I ∩ (hOver G R 1 \ hLow G) else I.filter (hEligible G R s)
  have run : ∃ R, hReplay G R (pick R) := by
    apply hcr_run
    intro v R R' prev s hs _
    simp only [pick, ite_eq_right (Nat.ne_of_gt hs), mem_filter, hcr_eligible G prev]
  obtain ⟨R, hR⟩ := run
  refine ⟨R, pick R, hR, ite_eq_left rfl, ?_⟩
  intro s hs _
  exact ite_eq_right (Nat.ne_of_gt hs)

theorem hc_replay_prefix (G : HData n) {R R' : HR n} {T T' : HT n}
    (a : hReplay G R T) (b : hReplay G R' T') (w : Fin n)
    (h : ∀ s, 1 ≤ s → s < G.r → ∀ v, v ≤ w → (v ∈ T s ↔ v ∈ T' s)) :
    (∀ v, v ≤ w → R v = R' v) ∧
    ∀ s v, v ≤ w → (hEligible G R s v ↔ hEligible G R' s v) := by
  have agree (t : ℕ) : ∀ v : Fin n, v.val < t → v ≤ w → R v = R' v := by
    induction t with
    | zero => exact fun _ hv => (Nat.not_lt_zero _ hv).elim
    | succ t ih =>
      intro v hv hw
      have prev : ∀ u, u < v → R u = R' u :=
        fun u hu => ih u (Nat.lt_of_lt_of_le hu (Nat.le_of_lt_succ hv)) (hu.le.trans hw)
      funext s
      rw [a v s, b v s]
      exact hcr_step_eq G prev (fun j hj hr => h j hj hr v hw) s
  have eqn : ∀ v, v ≤ w → R v = R' v := fun v => agree n v v.isLt
  exact ⟨eqn, fun s _ hv => hcr_eligible G (fun u hu => eqn u (hu.le.trans hv)) s⟩

-- A batch contributing to the degree of v must have been added strictly before v.
theorem hcv_local_degree {G : HData n} {R : HR n} {T : HT n}
    (g : HGood G) (a : hReplay G R T) {s : ℕ} (hs : s < G.r) (v : Fin n) :
    hCodeg (hP G R s) s {v} = hCodeg (hCut R v s) s {v} := by
  have heq : (hP G R s).filter (fun e => {v} ⊆ hTail s e) =
      (hCut R v s).filter (fun e => {v} ⊆ hTail s e) := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (hc_cut_sub G R s hs v))
    intro e he
    obtain ⟨hp, hv⟩ := mem_filter.mp he
    have hcard : s < e.card := by
      rw [g.reg e (hc_P_sub a s hs.le hp)]
      exact hs
    rw [hP, ite_eq_right hs.ne] at hp
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hp
    have hl : hLead s e u := (mem_filter.mp (hc_row_mem a hu).2.2.2).2.1
    have huv := (hc_lead_split hcard hl).2 v (singleton_subset_iff.mp hv)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, mem_Iio.mpr huv, hu⟩, hv⟩
  unfold hCodeg
  rw [heq]

theorem hcv_A_one {G : HData n} (g : HGood G) (R : HR n) (v : Fin n) :
    v ∈ hA G R 1 ↔ v ∈ hLow G ∨
      (∃ j, 1 ≤ j ∧ j < G.r ∧ hEligible G R j v) ∨ v ∈ hOver G R 1 := by
  have hr : 1 < G.r := g.rank
  simp only [hA, ite_eq_right hr.ne, mem_filter, mem_univ, true_and]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, fun hv => ⟨1, le_rfl, le_rfl, hv⟩⟩)
  rintro ⟨j, hj, hj', hv⟩
  exact le_antisymm hj' hj ▸ hv

theorem hc_cover_prefix {G : HData n} {R R' : HR n} {T T' : HT n}
    (g : HGood G) (a : hReplay G R T) (b : hReplay G R' T') (w : Fin n)
    (h : ∀ s, s < G.r → ∀ v, v ≤ w → (v ∈ T s ↔ v ∈ T' s)) :
    hCover G R T ∩ Iic w = hCover G R' T' ∩ Iic w := by
  obtain ⟨rows, elig⟩ := hc_replay_prefix G a b w (fun s _ => h s)
  ext v
  by_cases hv : v ≤ w
  · have hr : 1 < G.r := g.rank
    have cuts : hCut R v 1 = hCut R' v 1 := by
      apply Finset.biUnion_congr rfl
      intro u hu
      exact congrFun (rows u ((mem_Iio.mp hu).le.trans hv)) 1
    have over : v ∈ hOver G R 1 ↔ v ∈ hOver G R' 1 := by
      simp only [hOver, mem_filter, hcv_local_degree g a hr, hcv_local_degree g b hr, cuts]
    have ae : v ∈ hA G R 1 ↔ v ∈ hA G R' 1 := by
      simp only [hcv_A_one g, over, fun s => elig s v hv]
    have je : v ∈ hJ G T ↔ v ∈ hJ G T' := by
      simp only [hJ, mem_biUnion, mem_range]
      exact exists_congr fun s => and_congr_right fun hs => h s hs v hv
    simp only [mem_inter, hCover, mem_union, mem_sdiff, ae, je]
  · simp only [mem_inter, mem_Iic, hv, and_false]

theorem hc_covered {G : HData n} {R : HR n} {T : HT n} {I : HV n}
    (g : HGood G) (run : hChosen G I R T) : I ⊆ hCover G R T := by
  intro v hv
  by_cases ha : v ∈ hA G R 1
  · rcases (hcv_A_one g R v).mp ha with low | ⟨s, hs, hr, elig⟩ | over
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr low)))
    · refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨s, mem_range.mpr hr, ?_⟩))
      rw [run.2.2 s hs hr]
      exact mem_filter.mpr ⟨hv, elig⟩
    · by_cases low : v ∈ hLow G
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr low)))
      · have hr : 0 < G.r := lt_trans Nat.zero_lt_one g.rank
        refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨0, mem_range.mpr hr, ?_⟩))
        rw [run.2.1]
        exact mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨over, low⟩⟩
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_univ _, ha⟩))))

-- A surviving edge number can be introduced only at its unique leading vertex.
theorem hcf_disjoint {G : HData n} {R : HR n} {T : HT n}
    (h : hReplay G R T) (s : ℕ) (U : HV n) :
    (U : Set (Fin n)).PairwiseDisjoint (fun v => R v s) := by
  intro u _ v _ huv
  refine Finset.disjoint_left.mpr fun e heu hev => huv ?_
  exact hc_lead_unique (mem_filter.mp (hc_row_mem h heu).2.2.2).2.1
    (mem_filter.mp (hc_row_mem h hev).2.2.2).2.1

theorem hcf_lower {G : HData n} {R : HR n} {T : HT n} {I : HV n}
    (run : hChosen G I R T) (s : ℕ) (hs : 1 ≤ s) (hr : s < G.r) :
    G.ζ * hScale G (s+1) * hMass G (T s) ≤ ((hP G R s).card : ℝ) := by
  rw [hMass, mul_sum]
  calc
    _ ≤ ∑ v ∈ T s, ((R v s).card : ℝ) := by
      refine sum_le_sum fun v hv => ?_
      rw [run.1 v s, ite_eq_left ⟨hs, hr, hv⟩]
      rw [run.2.2 s hs hr] at hv
      exact (mem_filter.mp hv).2.2
    _ ≤ ∑ v, ((R v s).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    _ = _ := by
      rw [hP, ite_eq_right hr.ne, card_biUnion (hcf_disjoint run.1 s univ), Nat.cast_sum]

theorem hcf_edges_le_sum {G : HData n} {R : HR n} {T : HT n}
    (g : HGood G) (h : hReplay G R T) (s : ℕ) (hs : 1 ≤ s) (hr : s ≤ G.r) :
    ((hP G R s).card : ℝ) ≤ hSum (hP G R s) s univ := by
  rw [hc_double]
  calc
    _ = ∑ _e ∈ hP G R s, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun e he => ?_
      have hc := g.reg e (hc_P_sub h s hr he)
      rw [inter_univ, hc_tail_card e s (hr.trans_eq hc.symm)]
      exact_mod_cast hs

theorem hc_positive_mass {G : HData n} {R : HR n} {T : HT n} {I : HV n}
    (g : HGood G) (run : hChosen G I R T) (s : ℕ) (hs : 1 ≤ s) (hr : s < G.r)
    (upper : hSum (hP G R s) s univ ≤ hScale G s * (hD G + hW G s))
    (err : hW G s ≤ hD G * G.ζ) :
    hMass G (T s) ≤ 2 * G.τ / G.ζ * hD G := by
  have ha : 0 < hScale G (s+1) := pow_pos g.ht _
  have hz := g.hz
  have step : hScale G s = hScale G (s+1) * G.τ := by
    unfold hScale
    rw [show G.r - s = G.r - (s+1) + 1 by omega, pow_succ]
  have hw : hW G s ≤ hD G :=
    err.trans (mul_le_of_le_one_right g.pos.le (by linarith [g.small]))
  apply (mul_le_mul_iff_right₀ (mul_pos hz ha)).mp
  calc
    _ ≤ ((hP G R s).card : ℝ) := hcf_lower run s hs hr
    _ ≤ hSum (hP G R s) s univ := hcf_edges_le_sum g run.1 s hs hr.le
    _ ≤ hScale G s * (hD G + hW G s) := upper
    _ ≤ hScale G s * (hD G + hD G) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (pow_pos g.ht (G.r - s)).le
    _ = _ := by
      rw [step]
      field_simp
      ring

-- The vertices removed from an active original edge all belong to the fingerprint.
theorem hcu_trace {G : HData n} {R : HR n} {T : HT n}
    (g : HGood G) (h : hReplay G R T) (s : ℕ) (hs : s ≤ G.r) (e : HV n) :
    e ∈ hP G R s → e ⊆ hTail s e ∪ hJ G T := by
  refine Nat.decreasingInduction
    (motive := fun k _ => e ∈ hP G R k → e ⊆ hTail k e ∪ hJ G T) ?_ ?_ hs
  · intro k hk ih he
    have hcard : k < e.card := by
      rw [g.reg e (hc_P_sub h k hk.le he)]
      exact hk
    rw [hP, ite_eq_right hk.ne] at he
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp he
    obtain ⟨_, _, ht, hf⟩ := hc_row_mem h hv
    have hu := ih (hc_F_sub G R k v hf)
    rw [(hc_lead_split hcard (mem_filter.mp hf).2.1).1] at hu
    intro u hue
    rcases mem_union.mp (hu hue) with htail | hj
    · rcases mem_insert.mp htail with rfl | hu'
      · exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_range.mpr hk, ht⟩)
      · exact mem_union_left _ hu'
    · exact mem_union_right _ hj
  · intro he
    rw [hP, ite_eq_left rfl] at he
    rw [← g.reg e he, hc_tail_full]
    exact subset_union_left

-- At layer one only edges whose last vertex is in T₀ contribute.
theorem hcu_last {G : HData n} {R : HR n} {T : HT n}
    (g : HGood G) (h : hReplay G R T) :
    hSum (hP G R 1) 1 (T 0) ≤ hInc G (hJ G T) := by
  have hr : 1 ≤ G.r := le_trans (by decide : 1 ≤ 2) g.rank
  have hp := hc_P_sub h 1 hr
  rw [hc_double]
  calc
    _ ≤ (((hP G R 1).filter (fun e => e ⊆ hJ G T)).card : ℝ) := by
      rw [natCast_card_filter]
      refine sum_le_sum fun e he => ?_
      obtain ⟨u, hu⟩ := card_eq_one.mp (hc_tail_card e 1 (by rw [g.reg e (hp he)]; exact hr))
      rw [hu]
      by_cases hut : u ∈ T 0
      · have ht : hTail 1 e ⊆ hJ G T := by
          rw [hu, singleton_subset_iff]
          exact mem_biUnion.mpr ⟨0, mem_range.mpr hr, hut⟩
        have hj : e ⊆ hJ G T :=
          Subset.trans (hcu_trace g h 1 hr e he) (union_subset ht (Subset.refl _))
        rw [ite_eq_left hj, singleton_inter_of_mem hut, card_singleton, Nat.cast_one]
      · rw [singleton_inter_of_notMem hut, card_empty, Nat.cast_zero]
        split <;> simp
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hp))

theorem hc_zero_count {G : HData n} {R : HR n} {T : HT n} {I : HV n}
    (g : HGood G) (run : hChosen G I R T) :
    hScale G 1 * hMass G (T 0) ≤ hInc G (hJ G T) := by
  refine le_trans ?_ (hcu_last g run.1)
  rw [hMass, mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [run.2.1] at hu
  have hOverU := (mem_sdiff.mp (mem_inter.mp hu).2).1
  exact (mem_filter.mp hOverU).2.le

theorem hcp_nested (G : HData n) (R : HR n) (s : ℕ) (hs : 2 ≤ s) (hr : s ≤ G.r) :
    hA G R (s-1) ⊆ hA G R s := by
  by_cases h : s = G.r
  · unfold hA
    rw [ite_eq_left h]
    exact subset_univ _
  intro v hv
  simp only [hA, ite_eq_right h, ite_eq_right (show s-1 ≠ G.r by omega), mem_filter, mem_univ,
    true_and] at hv ⊢
  rcases hv with hlow | hq | ⟨j, hj, hj', hover⟩
  · exact Or.inl hlow
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr ⟨j, hj, by omega, hover⟩)

theorem hcp_lower {G : HData n} (g : HGood G) (R : HR n) (s : ℕ) (hs : 2 ≤ s)
    (hr : s ≤ G.r) :
    hScale G s * (hMass G (hA G R s) - hMass G (hA G R (s-1))) ≤
      hSum (hP G R s) s (hA G R s \ hA G R (s-1)) := by
  unfold hMass hSum
  rw [← sum_sdiff_eq_sub (hcp_nested G R s hs hr), mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨hv, hold⟩ := mem_sdiff.mp hv
  by_cases ht : s = G.r
  · subst s
    have hf : G.E.filter (fun e => ({v} : HV n) ⊆ hTail G.r e) =
        G.E.filter (fun e => v ∈ e) := by
      refine filter_congr fun e he => ?_
      rw [← g.reg e he, hc_tail_full, singleton_subset_iff]
    rw [hScale, Nat.sub_self, pow_zero, one_mul, hCodeg, hP, ite_eq_left rfl, hf, hDeg]
  simp only [hA, ite_eq_right ht, ite_eq_right (show s-1 ≠ G.r by omega), mem_filter, mem_univ,
    true_and] at hv hold
  rcases hv with hlow | hq | ⟨j, hj, hj', hover⟩
  · exact (hold (Or.inl hlow)).elim
  · exact (hold (Or.inr (Or.inl hq))).elim
  have hjn : ¬ j ≤ s-1 := fun h => hold (Or.inr (Or.inr ⟨j, hj, h, hover⟩))
  have heq : j = s := by omega
  subst j
  exact (mem_filter.mp hover).2.le

-- Partition each suffix into old, newly added, and outside vertices.
theorem hcp_partition (f A B : HV n) (hab : A ⊆ B) :
    (f ∩ (B \ A)).card + (f ∩ A).card + (f \ B).card = f.card := by
  have h := card_sdiff_add_card_inter (f ∩ B) A
  rw [inter_sdiff_assoc, Finset.inter_assoc, Finset.inter_eq_right.mpr hab] at h
  rw [h, card_inter_add_card_sdiff]

theorem hcp_edge (G : HData n) (R : HR n) (s : ℕ) (hs : 2 ≤ s) (hr : s ≤ G.r)
    (e : HV n) (he : e ∈ hP G R s) (hf : (hTail s e).card = s) :
    ((hTail s e ∩ (hA G R s \ hA G R (s-1))).card : ℝ) +
        3/2 * (if e ∈ hH G R s then (1 : ℝ) else 0) ≤
      ((s : ℝ)-1) * (hTail s e ∩ hA G R (s-1)).card +
        ((s : ℝ)+3/2) * (if e ∈ hY G R s then (1 : ℝ) else 0) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have part := hcp_partition (hTail s e) _ _ (hcp_nested G R s hs hr)
  rw [hf] at part
  by_cases hy : e ∈ hY G R s
  · have hh : e ∈ hH G R s := mem_union.mpr (Or.inl hy)
    rw [ite_eq_left hy, ite_eq_left hh]
    have hle : ((hTail s e ∩ (hA G R s \ hA G R (s-1))).card : ℝ) ≤ s :=
      Nat.cast_le.mpr (by omega)
    linarith only [hle, mul_nonneg (sub_nonneg.mpr hs')
      (Nat.cast_nonneg (α := ℝ) (hTail s e ∩ hA G R (s-1)).card)]
  have hn : ¬ Disjoint (hTail s e) (hA G R (s-1)) :=
    fun hd => hy (mem_filter.mpr ⟨he, hd⟩)
  have hp := card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hn)
  have hp' : (1 : ℝ) ≤ (hTail s e ∩ hA G R (s-1)).card := by
    exact_mod_cast (show 1 ≤ (hTail s e ∩ hA G R (s-1)).card by omega)
  have hmul := mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hs')
  rw [ite_eq_right hy]
  by_cases hh : e ∈ hH G R s
  · rw [ite_eq_left hh]
    have hout := (mem_filter.mp ((mem_union.mp hh).resolve_left hy)).2
    have hle : ((hTail s e ∩ (hA G R s \ hA G R (s-1))).card : ℝ) + 3 ≤ s := by
      exact_mod_cast (show (hTail s e ∩ (hA G R s \ hA G R (s-1))).card + 3 ≤ s by omega)
    linarith only [hle, hmul]
  rw [ite_eq_right hh]
  have hle : ((hTail s e ∩ (hA G R s \ hA G R (s-1))).card : ℝ) + 1 ≤ s := by
    exact_mod_cast (show (hTail s e ∩ (hA G R s \ hA G R (s-1))).card + 1 ≤ s by omega)
  linarith only [hle, hmul]

theorem hcp_count {P Q : HE n} (h : Q ⊆ P) :
    (∑ e ∈ P, if e ∈ Q then (1 : ℝ) else 0) = Q.card := by
  rw [sum_boole, filter_mem_eq_inter, Finset.inter_eq_right.mpr h]

theorem hcp_sum {G : HData n} (g : HGood G) (R : HR n) (s : ℕ) (hs : 2 ≤ s)
    (hr : s ≤ G.r) (sub : hP G R s ⊆ G.E) :
    hSum (hP G R s) s (hA G R s \ hA G R (s-1)) + 3/2 * (hH G R s).card ≤
      ((s : ℝ)-1) * hSum (hP G R s) s (hA G R (s-1)) +
        ((s : ℝ)+3/2) * (hY G R s).card := by
  have hy : hY G R s ⊆ hP G R s := filter_subset _ _
  have hh : hH G R s ⊆ hP G R s := union_subset hy (filter_subset _ _)
  rw [hc_double, hc_double, ← hcp_count hh, ← hcp_count hy, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e he => hcp_edge G R s hs hr e he (hc_tail_card e s ?_)
  rw [g.reg e (sub he)]
  exact hr

theorem hcp_normalize {a d x b y h w s z : ℝ} (ha : 0 < a) (hd : 0 < d)
    (he : a * (x - b) + 3/2 * h ≤ (s-1) * (a * (b+w)) + (s+3/2) * y)
    (hw : (s-1) * w ≤ d * z / 4) :
    x / d + 3/2 * (h / (a*d)) ≤ s * (b/d) + (s+3/2) * (y/(a*d)) + z/4 := by
  calc
    _ = (a*x + 3/2*h) / (a*d) := by field_simp
    _ ≤ (s*a*b + (s+3/2)*y + a*d*z/4) / (a*d) := by
      apply div_le_div_of_nonneg_right _ (mul_pos ha hd).le
      linarith only [he, mul_le_mul_of_nonneg_left hw ha.le]
    _ = _ := by field_simp

theorem hc_potential {G : HData n} (g : HGood G) (R : HR n) (s : ℕ) (hs : 2 ≤ s)
    (hr : s ≤ G.r) (sub : hP G R s ⊆ G.E)
    (up : ∀ U, hSum (hP G R s) s U ≤ hScale G s * (hMass G U + hW G s))
    (hw : ((s : ℝ)-1) * hW G s ≤ hD G * G.ζ / 4) :
    hMu G (hA G R s) + 3/2 * hNorm G s (hH G R s) ≤
      (s : ℝ) * hMu G (hA G R (s-1)) + ((s : ℝ)+3/2) * hNorm G s (hY G R s) + G.ζ/4 := by
  have ha : 0 < hScale G s := pow_pos g.ht _
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  refine hcp_normalize ha g.pos ?_ hw
  exact (add_le_add_left (hcp_lower g R s hs hr) _).trans
    ((hcp_sum g R s hs hr sub).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (up _) (sub_nonneg.mpr hs')) _))

-- Work with k = s - 1. Each missed edge is counted by its lead or by
-- at least one final forbidden subset of its tail, always retaining its label.
noncomputable def hck_sets (G : HData n) (R : HR n) (k : ℕ) : HE n :=
  univ.filter (fun S : HV n => 2 ≤ S.card ∧ S.card ≤ k ∧
    Disjoint S (hA G R k) ∧ hBad G k (hP G R k) S)

noncomputable def hck_support (G : HData n) (R : HR n) (k : ℕ) : HE n :=
  if k = 1 then ∅ else hH G R k

theorem hck_free {G : HData n} {R : HR n} {k : ℕ} (hk : 1 ≤ k) (hr : k < G.r)
    {v : Fin n} (hv : v ∉ hA G R k) :
    ((hF G R k v).card : ℝ) ≤ G.ζ * hScale G (k+1) * hDeg G v := by
  rw [hA, ite_eq_right hr.ne] at hv
  have hd : G.ζ * (hD G / n) ≤ hDeg G v := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)⟩)
  by_contra! h
  exact hv (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨k, hk, hr, hd, h.le⟩)⟩)

theorem hck_witness {G : HData n} {R : HR n} {k : ℕ} (hk : 1 ≤ k) (hr : k < G.r)
    {v : Fin n} {S : HV n} (hd : Disjoint S (hA G R k))
    (hb : hBad G k (hCut R v k) S) : S ∈ hck_sets G R k := by
  have hmono := hc_codeg_mono (hc_cut_sub G R k hr v) k S
  rcases hb with ⟨u, rfl, hu⟩ | ⟨h₂, hₖ, u, hu, hbad⟩
  · have hover : u ∈ hOver G R k :=
      mem_filter.mpr ⟨mem_univ _, hu.trans_le hmono⟩
    have ha : u ∈ hA G R k := by
      rw [hA, ite_eq_right hr.ne]
      exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨k, hk, le_rfl, hover⟩)⟩
    exact (disjoint_left.mp hd (mem_singleton_self u) ha).elim
  · exact mem_filter.mpr ⟨mem_univ _, h₂, hₖ, hd,
      Or.inr ⟨h₂, hₖ, u, hu, hbad.trans_le hmono⟩⟩

theorem hck_cover {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {k : ℕ} (hk : 1 ≤ k) (hr : k < G.r) :
    hY G R (k+1) ⊆ ((univ \ hA G R k).biUnion (hF G R k)) ∪
      (hck_sets G R k).biUnion (fun S => (hP G R (k+1)).filter
        (fun e => S ⊆ hTail (k+1) e)) := by
  intro e he
  obtain ⟨hp, hd⟩ := mem_filter.mp he
  change Disjoint (hTail (k+1) e) (hA G R k) at hd
  have hcard : k < e.card := by
    rw [g.reg e (hc_P_sub run (k+1) hr hp)]
    exact hr
  obtain ⟨v, hv⟩ := hc_lead_exists e k hcard
  by_cases h : ∀ S ⊆ hTail k e, ¬hBad G k (hCut R v k) S
  · have hv' := disjoint_left.mp hd hv.1
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr
      ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv'⟩,
        mem_filter.mpr ⟨hc_P_early g run hr hp hv, hv, h⟩⟩))
  · push Not at h
    obtain ⟨S, hs, hb⟩ := h
    have hs' : S ⊆ hTail (k+1) e := by
      rw [(hc_lead_split hcard hv).1]
      exact hs.trans (subset_insert _ _)
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨S, hck_witness hk hr (Disjoint.mono_left hs' hd) hb, mem_filter.mpr ⟨hp, hs'⟩⟩))

theorem hck_count {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {k : ℕ} (hk : 1 ≤ k) (hr : k < G.r) :
    ((hY G R (k+1)).card : ℝ) ≤ G.ζ * hScale G (k+1) * hD G +
      ∑ S ∈ hck_sets G R k, hCodeg (hP G R (k+1)) (k+1) S := by
  have h := (card_le_card (hck_cover g run hk hr)).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at h'
  refine h'.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ ∑ v ∈ univ \ hA G R k, G.ζ * hScale G (k+1) * hDeg G v :=
      sum_le_sum fun _ hv => hck_free hk hr (mem_sdiff.mp hv).2
    _ = G.ζ * hScale G (k+1) * hMass G (univ \ hA G R k) := by
      rw [hMass, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc_mass_mono G (subset_univ _))
      (mul_nonneg g.hz.le (pow_nonneg g.ht.le _))

-- A forbidden set is large enough to force two vertices outside A_k.
theorem hck_restrict {G : HData n} {R : HR n} {k : ℕ} {S : HV n}
    (h : S ∈ hck_sets G R k) :
    hCodeg (hP G R k) k S ≤ hCodeg (hck_support G R k) k S := by
  obtain ⟨h₂, hₖ, hd, _⟩ := (mem_filter.mp h).2
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro e he
  obtain ⟨hp, hs⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨?_, hs⟩
  rw [hck_support, ite_eq_right (show k ≠ 1 by omega)]
  have hsub : S ⊆ hTail k e \ hA G R k :=
    fun _ hu => mem_sdiff.mpr ⟨hs hu, disjoint_left.mp hd hu⟩
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, h₂.trans (card_le_card hsub)⟩))

theorem hck_support_sub (G : HData n) (R : HR n) (k : ℕ) :
    hck_support G R k ⊆ hP G R k := by
  unfold hck_support
  split
  · exact empty_subset _
  · exact union_subset (filter_subset _ _) (filter_subset _ _)

theorem hck_power {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {k : ℕ} (hr : k < G.r) :
    (∑ S ∈ hck_sets G R k, hCodeg (hP G R k) k S) ≤
      (2 : ℝ)^k * (hck_support G R k).card := by
  refine (sum_le_sum fun _ h => hck_restrict h).trans ?_
  rw [hc_double_sets]
  calc
    _ ≤ ∑ _e ∈ hck_support G R k, (2 : ℝ)^k := by
      refine sum_le_sum fun e he => ?_
      have hE := hc_P_sub run k hr.le (hck_support_sub G R k he)
      have htail : (hTail k e).card = k :=
        hc_tail_card e k (by rw [g.reg e hE]; exact hr.le)
      have hsub : (hck_sets G R k).filter (fun S => S ⊆ hTail k e) ⊆
          (hTail k e).powerset :=
        fun _ h => mem_powerset.mpr (mem_filter.mp h).2
      have h := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
      rw [card_powerset, htail, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem hck_charge {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) {k : ℕ} (hr : k < G.r)
    (rev : ∀ S : HV n, 2 ≤ S.card → hBad G k (hP G R k) S →
      (2 : ℝ)^k * G.τ * hCodeg (hP G R (k+1)) (k+1) S ≤ hCodeg (hP G R k) k S) :
    G.τ * (∑ S ∈ hck_sets G R k, hCodeg (hP G R (k+1)) (k+1) S) ≤
      (hck_support G R k).card := by
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ)^k by positivity)
  rw [← mul_assoc, mul_sum]
  refine le_trans (sum_le_sum ?_) (hck_power g run hr)
  intro S h
  obtain ⟨h₂, _, _, hb⟩ := (mem_filter.mp h).2
  exact rev S h₂ hb

theorem hck_normalize {G : HData n} {R : HR n} {k : ℕ} (g : HGood G)
    (hr : k < G.r) {b : ℝ}
    (hc : ((hY G R (k+1)).card : ℝ) ≤ G.ζ * hScale G (k+1) * hD G + b)
    (hb : G.τ * b ≤ (hck_support G R k).card) :
    hNorm G (k+1) (hY G R (k+1)) ≤ G.ζ + hNorm G k (hck_support G R k) := by
  have scale : hScale G k = G.τ * hScale G (k+1) := by
    rw [hScale, hScale, show G.r - k = G.r - (k+1) + 1 by omega, pow_succ']
  have hd : 0 < hScale G (k+1) * hD G := mul_pos (pow_pos g.ht _) g.pos
  unfold hNorm
  refine (div_le_div_of_nonneg_right hc hd.le).trans ?_
  rw [add_div, mul_assoc, mul_div_cancel_right₀ _ hd.ne', scale, mul_assoc]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ hd (mul_pos g.ht hd), ← mul_assoc, mul_comm b]
  exact mul_le_mul_of_nonneg_right hb hd.le

theorem hc_block {G : HData n} {R : HR n} {T : HT n} (g : HGood G)
    (run : hReplay G R T) (s : ℕ) (hs : 2 ≤ s) (hr : s ≤ G.r)
    (rev : ∀ S : HV n, 2 ≤ S.card → hBad G (s-1) (hP G R (s-1)) S →
      (2 : ℝ)^(s-1) * G.τ * hCodeg (hP G R s) s S ≤ hCodeg (hP G R (s-1)) (s-1) S) :
    hNorm G s (hY G R s) ≤ G.ζ +
      (if s = 2 then 0 else hNorm G (s-1) (hH G R (s-1))) := by
  cases s with
  | zero => omega
  | succ k =>
    have hk : 1 ≤ k := by omega
    have h := hck_normalize g hr (hck_count g run hk hr) (hck_charge g run hr rev)
    by_cases he : k = 1
    · subst k
      simpa [hck_support, hNorm] using h
    · simpa [hck_support, he, show k+1 ≠ 2 by omega] using h

-- The extra quarter at level two pays for the transition to level three.
noncomputable def hcn_credit (s : ℕ) : ℝ := if s = 2 then 9/4 else 2

lemma hcn_credit_step (s : ℕ) (hs : 2 ≤ s) :
    (↑(s+1) : ℝ) + 7/4 + hcn_credit (s+1) ≤ ↑(s+1) * hcn_credit s := by
  by_cases h2 : s = 2
  · subst s
    norm_num [hcn_credit]
  · have hne : s+1 ≠ 2 := by omega
    have h3 : (3 : ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by omega)
    simp only [hcn_credit, ite_eq_right h2, ite_eq_right hne, Nat.cast_add, Nat.cast_one]
    linarith

lemma hcn_step (t a b u v y z c d : ℝ) (ht : 3 ≤ t) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hp : a + 3/2 * u ≤ t * b + (t + 3/2) * y + z/4)
    (hy : y ≤ z + v) (hc : t + 7/4 + c ≤ t * d) :
    a + 3/2 * u + c * z ≤ t * (b + 3/2 * v + d * z) := by
  have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ t + 3/2 by linarith)
  have h2 := mul_le_mul_of_nonneg_right ht hv
  have h3 := mul_le_mul_of_nonneg_right hc hz
  linarith only [hp, h1, h2, h3]

theorem hc_number (r : ℕ) (ζ : ℝ) (m h y : ℕ → ℝ) (hr : 2 ≤ r) (hz : 0 ≤ ζ)
    (hn : ∀ s, 0 ≤ h s) (hm : m r = 1)
    (hp : ∀ s, 2 ≤ s → s ≤ r →
      m s + 3/2 * h s ≤ (s : ℝ) * m (s-1) + ((s : ℝ) + 3/2) * y s + ζ/4)
    (hy : y 2 ≤ ζ) (hy' : ∀ s, 3 ≤ s → s ≤ r → y s ≤ ζ + h (s-1)) :
    1 / (r.factorial : ℝ) - 3*ζ ≤ m 1 := by
  have bound : ∀ s : ℕ, 2 ≤ s → s ≤ r →
      m s + 3/2 * h s + hcn_credit s * ζ ≤ (s.factorial : ℝ) * (m 1 + 3*ζ) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro _
      have h2 := hp 2 le_rfl hr
      norm_num [hcn_credit, Nat.factorial] at h2 ⊢
      linarith only [hy, h2]
    | succ s hs ih =>
      intro hsr
      have ht : 3 ≤ s+1 := by omega
      have ht' : (3 : ℝ) ≤ ↑(s+1) := by exact_mod_cast ht
      rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
      exact (hcn_step _ _ _ _ _ _ _ _ _ ht' hz (hn s)
        (hp (s+1) (by omega) hsr) (hy' (s+1) ht hsr) (hcn_credit_step s hs)).trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [sub_le_iff_le_add, div_le_iff₀ hf, mul_comm (m 1 + 3*ζ)]
  apply le_trans _ (bound r hr le_rfl)
  have hc : 0 ≤ hcn_credit r := by unfold hcn_credit; split <;> norm_num
  linarith only [hm, hn r, mul_nonneg hc hz]

-- A rank-one edge is uniquely specified by its vertex.
def hco_support (G : HData n) : HV n :=
  univ.filter (fun v => {v} ∈ G.E)

theorem hco_inc (G : HData n) (hg : hReg G) (hr : G.r = 1) (S : HV n) :
    hInc G S = ((S ∩ hco_support G).card : ℝ) := by
  unfold hInc
  symm
  refine congrArg Nat.cast (card_bij (fun u _ => {u}) ?_ ?_ ?_)
  · intro u hu
    obtain ⟨hs, hu'⟩ := mem_inter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu').2, singleton_subset_iff.mpr hs⟩
  · intro a _ b _ h
    exact singleton_inj.mp h
  · intro e he
    obtain ⟨he', hs⟩ := mem_filter.mp he
    obtain ⟨u, rfl⟩ := card_eq_one.mp ((hg e he').trans hr)
    exact ⟨u, mem_inter.mpr ⟨singleton_subset_iff.mp hs,
      mem_filter.mpr ⟨mem_univ u, he'⟩⟩, rfl⟩

theorem hco_mass (G : HData n) (hg : hReg G) (hr : G.r = 1) (S : HV n) :
    hMass G S = ((S ∩ hco_support G).card : ℝ) := by
  rw [← hco_inc G hg hr S]
  simp only [hMass, hDeg, hInc, natCast_card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨u, rfl⟩ := card_eq_one.mp ((hg e he).trans hr)
  simp [singleton_subset_iff]

theorem hc_one (G : HData n) (hg : hReg G) (ht : 0 < G.τ) (hz : 0 < G.ζ)
    (hd : 0 < hD G) (hs : G.ζ < 1/4) (hr : G.r = 1) : hTarget G := by
  let U := hco_support G
  have hD₁ : hD G = (U.card : ℝ) := by
    rw [hD, hco_mass G hg hr, univ_inter]
  have hm : (G.E.card : ℝ) = U.card := by
    simpa [hInc, U] using hco_inc G hg hr univ
  have hu : 0 < (U.card : ℝ) := hD₁ ▸ hd
  have hun : (U.card : ℝ) ≤ n := Nat.cast_le.mpr (by simpa using U.card_le_univ)
  have hz₁ : G.ζ < 1 := by linarith
  have hun' : G.ζ * (U.card : ℝ) < n := by
    exact lt_of_lt_of_le (mul_lt_of_lt_one_left hu hz₁) hun
  have hb : ⌊G.ζ * (U.card : ℝ) / n⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr ((div_lt_one (hu.trans_le hun)).mpr hun')
  let i₀ : Fin G.r := ⟨0, by omega⟩
  refine ⟨fun T => (univ \ U) ∪ T i₀, ?_, ?_⟩
  · intro I hi
    have he : hInc G I ≤ 2 * G.τ * U.card / G.ζ := by
      rcases hi with hi | hi | hi
      · rw [hi]
        positivity
      · have hi' := hi I (Subset.refl _)
        rw [hr, Nat.sub_self, pow_zero, one_mul, hm, hb, Nat.cast_zero, zero_mul] at hi'
        exact hi'.trans (by positivity)
      · simpa only [hr, Nat.cast_one, mul_one, pow_one, hm] using hi
    let A := I ∩ U
    have ha : (A.card : ℝ) ≤ 2 * G.τ * U.card / G.ζ := by
      rw [hco_inc G hg hr] at he
      exact he
    have hμ : (A.card : ℝ) / hD G ≤ 2 * G.τ / G.ζ := by
      apply (div_le_iff₀ hd).mpr
      rw [hD₁, div_mul_eq_mul_div]
      exact ha
    refine ⟨fun _ => A, fun _ => inter_subset_left, ?_, ?_, ?_, ?_⟩
    · intro u hu'
      by_cases h : u ∈ U
      · exact mem_union_right _ (mem_inter.mpr ⟨hu', h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    · intro i
      have hAU : A ∩ U = A := inter_eq_left.mpr inter_subset_right
      change hMu G A ≤ _
      rw [hMu, hco_mass G hg hr, hAU]
      exact hμ
    · intro i
      apply ha.trans
      rw [div_le_div_iff₀ hz (pow_pos hz 2)]
      calc
        _ = 2 * G.τ * (G.ζ * U.card) * G.ζ := by ring
        _ ≤ _ := by gcongr
    · have hCU : ((univ \ U) ∪ A) ∩ U = A := by
        ext u
        simp only [A, mem_inter, mem_union, mem_sdiff, mem_univ]
        tauto
      change hMu G ((univ \ U) ∪ A) ≤ _
      rw [hMu, hco_mass G hg hr, hCU, hr]
      apply hμ.trans
      norm_num
      linarith
  · intro _ T w
    ext u
    simp only [mem_inter, mem_union]
    tauto

theorem hcs_n {G : HData n} (g : HGood G) : (0 : ℝ) < n := by
  by_cases hn : n = 0
  · subst n
    exact False.elim ((ne_of_gt g.pos) (by simp [hD, hMass]))
  exact_mod_cast Nat.pos_of_ne_zero hn

theorem hcs_sub {G : HData n} {I : HV n} {R : HR n} {T : HT n}
    (h : hChosen G I R T) (s : ℕ) (hs : s < G.r) {v : Fin n}
    (hv : v ∈ T s) : v ∈ I ∧ G.ζ * (hD G / n) ≤ hDeg G v := by
  cases s with
  | zero =>
    rw [h.2.1] at hv
    obtain ⟨hi, hn⟩ := mem_inter.mp hv
    exact ⟨hi, le_of_not_gt (fun bad =>
      (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨mem_univ v, bad⟩))⟩
  | succ k =>
    rw [h.2.2 _ (Nat.succ_pos k) hs] at hv
    exact ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩

theorem hcs_union {G : HData n} {I : HV n} {R : HR n} {T : HT n}
    (h : hChosen G I R T) {v : Fin n} (hv : v ∈ hJ G T) :
    v ∈ I ∧ G.ζ * (hD G / n) ≤ hDeg G v := by
  obtain ⟨s, hs, hvs⟩ := mem_biUnion.mp hv
  exact hcs_sub h s (mem_range.mp hs) hvs

theorem hcs_heavy {G : HData n} {U : HV n}
    (h : ∀ v ∈ U, G.ζ * (hD G / n) ≤ hDeg G v) :
    G.ζ * (hD G / n) * U.card ≤ hMass G U := by
  have z := sum_le_sum (s := U) (f := fun _ => G.ζ * (hD G / n)) (g := hDeg G) h
  simpa only [hMass,sum_const,nsmul_eq_mul,mul_comm] using z

theorem hcs_inc_mono (G : HData n) {U V : HV n} (h : U ⊆ V) :
    hInc G U ≤ hInc G V := by
  unfold hInc
  apply Nat.cast_le.mpr
  refine card_le_card (fun e he => ?_)
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, Subset.trans (mem_filter.mp he).2 h⟩

theorem hcs_join (G : HData n) (T : HT n) (hr : 2 ≤ G.r) (c : ℝ)
    (h : ∀ s, 1 ≤ s → s < G.r → hMass G (T s) ≤ c) :
    hMass G (hJ G T) ≤ hMass G (T 0) + ((G.r:ℝ) - 1) * c := by
  have aux : ∀ k : ℕ, k < G.r →
      hMass G ((range (k+1)).biUnion T) ≤ hMass G (T 0) + (k : ℝ) * c := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [range_add_one,biUnion_insert,Nat.cast_succ,add_mul,one_mul]
      apply (hc_mass_union G _ _).trans
      linarith only [h _ (Nat.succ_pos k) hk, ih (by omega)]
  have bound := aux (G.r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ G.r), Nat.cast_sub (by omega : 1 ≤ G.r),
      Nat.cast_one] at bound
  exact bound

theorem hcs_degenerate {G : HData n} (g : HGood G) (U : HV n)
    (heavy : G.ζ * (hD G / n) * U.card ≤ hMass G U)
    (degen : hInc G U ≤ (⌊G.τ^(G.r-1) * G.ζ * G.E.card / n⌋₊ : ℝ) * U.card) :
    (G.r : ℝ) * hInc G U ≤ hScale G 1 * hMass G U := by
  have ht := g.ht
  have hz := g.hz
  have hn := hcs_n g
  have ha : 0 ≤ hScale G 1 := by unfold hScale; positivity
  have fld := Nat.floor_le (by positivity : 0 ≤ G.τ^(G.r-1) * G.ζ * G.E.card / n)
  calc
    _ ≤ (G.r : ℝ) * (G.τ^(G.r-1) * G.ζ * G.E.card / n * U.card) :=
        mul_le_mul_of_nonneg_left (degen.trans (mul_le_mul_of_nonneg_right fld
          (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    _ = hScale G 1 * (G.ζ * (hD G / n) * U.card) := by
      rw [hc_total G g.reg]
      unfold hScale
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left heavy ha

theorem hcs_sparse {G : HData n} {I : HV n} {R : HR n} {T : HT n}
    (g : HGood G) (run : hChosen G I R T) (h : hSparse G I)
    (hzcount : hScale G 1 * hMass G (T 0) ≤ hInc G (hJ G T))
    (hpos : ∀ s, 1 ≤ s → s < G.r → hMass G (T s) ≤ 2 * G.τ / G.ζ * hD G) :
    hMass G (T 0) ≤ 2 * G.τ / G.ζ * hD G := by
  have ht := g.ht
  have hz := g.hz
  have hd := g.pos
  have hr := g.rank
  have hs : 0 < hScale G 1 := by unfold hScale; positivity
  have sub : hJ G T ⊆ I := fun _ hv => (hcs_union run hv).1
  have upper := hzcount.trans (hcs_inc_mono G sub)
  rcases h with h0 | hdeg | hfew
  · apply le_of_mul_le_mul_left _ hs
    exact (upper.trans_eq h0).trans (by positivity)
  · have heavy := hcs_heavy (G := G) (U := hJ G T) (fun _ hv => (hcs_union run hv).2)
    have hdg := hcs_degenerate g (hJ G T) heavy (hdeg _ sub)
    have aux : (G.r : ℝ) * hMass G (T 0) ≤ hMass G (hJ G T) := by
      apply le_of_mul_le_mul_left _ hs
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hzcount (Nat.cast_nonneg _)).trans hdg
    have hrp : (1 : ℝ) < G.r := by exact_mod_cast (show 1 < G.r from hr)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hrp)
    linarith only [aux,hcs_join G T hr (2 * G.τ / G.ζ * hD G) hpos]
  · apply le_of_mul_le_mul_left _ hs
    refine (upper.trans hfew).trans_eq ?_
    rw [hc_total G g.reg]
    unfold hScale
    have e : G.τ^G.r = G.τ^(G.r-1)*G.τ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ G.r)]
    rw [e]
    ring

theorem hc_excluded {G : HData n} {R : HR n} {T : HT n}
    (g : HGood G) (run : hReplay G R T) :
    1 / (G.r.factorial : ℝ) - 3 * G.ζ ≤ hMu G (hA G R 1) := by
  have step (s : ℕ) (hs : 2 ≤ s) (hr : s ≤ G.r) :
      hNorm G s (hY G R s) ≤ G.ζ + (if s = 2 then 0 else hNorm G (s-1) (hH G R (s-1))) := by
    refine hc_block g run s hs hr ?_
    intro S hS hb
    have z := hc_reverse g run (s-1) (by omega) (by omega) S hS hb
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at z
    exact z
  refine hc_number G.r G.ζ (fun s => hMu G (hA G R s))
    (fun s => hNorm G s (hH G R s)) (fun s => hNorm G s (hY G R s))
    g.rank g.hz.le ?_ ?_ ?_ ?_ ?_
  · intro s
    have hd := g.pos
    have ht := g.ht
    unfold hNorm hScale
    positivity
  · have he : hA G R G.r = univ := by simp [hA]
    rw [he]
    exact div_self g.pos.ne'
  · intro s hs hr
    exact hc_potential g R s hs hr (hc_P_sub run s hr)
      (hc_sum_bound g run s (by omega) hr) (hc_W_weight g s hs)
  · simpa using step 2 le_rfl g.rank
  · intro s hs hr
    simpa [show s ≠ 2 by omega] using step s (by omega) hr

theorem hc_light {G : HData n} (g : HGood G) :
    hMass G (hLow G) ≤ G.ζ * hD G := by
  have hn := hcs_n g
  have hz := g.hz
  have hd := g.pos
  have cnt : ((hLow G).card : ℝ) ≤ n := by
    exact_mod_cast (show (hLow G).card ≤ n by simpa using card_le_univ (hLow G))
  calc
    _ ≤ ∑ _ ∈ hLow G, G.ζ * (hD G / n) :=
      sum_le_sum (fun _ hv => (mem_filter.mp hv).2.le)
    _ = ((hLow G).card : ℝ) * (G.ζ * (hD G / n)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ n * (G.ζ * (hD G / n)) := mul_le_mul_of_nonneg_right cnt (by positivity)
    _ = _ := by field_simp

theorem hc_finger_all {G : HData n} {R : HR n} {T : HT n} {I : HV n}
    (g : HGood G) (run : hChosen G I R T) (hi : hSparse G I) :
    ∀ s, s < G.r → hMass G (T s) ≤ 2 * G.τ / G.ζ * hD G := by
  have aux : ∀ s, 1 ≤ s → s < G.r → hMass G (T s) ≤ 2 * G.τ / G.ζ * hD G := by
    intro s hs hr
    exact hc_positive_mass g run s hs hr
      (hc_sum_bound g run.1 s hs hr.le univ) (hc_W_upper g s hs)
  intro s hs
  cases s with
  | zero => exact hcs_sparse g run hi (hc_zero_count g run) aux
  | succ s => exact aux _ s.succ_pos hs

theorem hc_card_all {G : HData n} {R : HR n} {T : HT n} {I : HV n}
    (g : HGood G) (run : hChosen G I R T) (hi : hSparse G I) (s : ℕ) (hs : s < G.r) :
    ((T s).card : ℝ) ≤ 2 * G.τ * n / G.ζ^2 := by
  have hn := hcs_n g
  have hz := g.hz
  have hd := g.pos
  apply le_of_mul_le_mul_left _ (show 0 < G.ζ * (hD G / n) by positivity)
  have h := hcs_heavy (G := G) (U := T s) (fun _ h => (hcs_sub run s hs h).2)
  refine (h.trans (hc_finger_all g run hi s hs)).trans_eq ?_
  field_simp

theorem hc_cover_size {G : HData n} {R : HR n} {T : HT n} {I : HV n}
    (g : HGood G) (run : hChosen G I R T) (hi : hSparse G I) :
    hMu G (hCover G R T) ≤ 1 - 1 / (G.r.factorial : ℝ) + 4*G.ζ + 2*G.r*G.τ/G.ζ := by
  have bound := hc_finger_all g run hi
  have hz := g.hz
  have hd := g.pos
  have hr := g.rank
  have j : hMass G (hJ G T) ≤ 2 * G.r * G.τ / G.ζ * hD G := by
    refine (hcs_join G T hr (2 * G.τ / G.ζ * hD G) (fun s _ => bound s)).trans ?_
    exact (add_le_add_left (bound 0 (by omega)) _).trans_eq (by ring)
  have ex := (le_div_iff₀ hd).mp (hc_excluded g run.1)
  apply (div_le_iff₀ hd).mpr
  unfold hCover
  refine (hc_mass_union G _ _).trans ?_
  refine (add_le_add (hc_mass_union G _ _) j).trans ?_
  rw [hc_mass_compl]
  linarith only [ex, hc_light g]

noncomputable def hc_expand (G : HData n) (t : Fin G.r → HV n) : HT n :=
  fun i => if hi : i < G.r then t ⟨i, hi⟩ else ∅

theorem hc_expand_at (G : HData n) (t : Fin G.r → HV n) (s : ℕ) (hs : s < G.r) :
    hc_expand G t s = t ⟨s, hs⟩ := by
  simp [hc_expand, hs]

theorem hc_nondegenerate {G : HData n} (g : HGood G) : hTarget G := by
  let run := fun t : Fin G.r → HV n => (hc_replay_exists G (hc_expand G t)).choose
  have spec (t : Fin G.r → HV n) : hReplay G (run t) (hc_expand G t) :=
    (hc_replay_exists G _).choose_spec
  let C := fun t => hCover G (run t) (hc_expand G t)
  refine ⟨C, ?_, ?_⟩
  · intro I hi
    obtain ⟨R, T, hr⟩ := hc_chosen_exists G I
    let t := fun i : Fin G.r => T i.val
    have eq : C t = hCover G R T := by
      ext v
      have eqpre := hc_cover_prefix g (spec t) hr.1 v (by
        intro s hs u _
        rw [hc_expand_at G t s hs])
      have z := congrArg (fun S : HV n => v ∈ S) eqpre
      simpa only [C, mem_inter, mem_Iic, le_refl, and_true] using Iff.of_eq z
    refine ⟨t, ?_, eq.symm ▸ hc_covered g hr, ?_, ?_, ?_⟩
    · intro i v hv
      exact (hcs_sub hr i.val i.isLt hv).1
    · intro i
      exact (div_le_iff₀ g.pos).mpr (hc_finger_all g hr hi i.val i.isLt)
    · intro i
      exact hc_card_all g hr hi i.val i.isLt
    · rw [eq]
      exact hc_cover_size g hr hi
  · intro _ t w
    apply hc_cover_prefix g (spec t) (spec (fun i => t i ∩ Iic w)) w
    intro s hs v hv
    rw [hc_expand_at G t s hs, hc_expand_at G _ s hs]
    simp [hv]

theorem hc_trivial (G : HData n) (ht : 0 < G.τ) (hz : 0 < G.ζ)
    (small : hD G = 0 ∨ 1/4 ≤ G.ζ) : hTarget G := by
  have hfac : 1 / (G.r.factorial : ℝ) ≤ 1 := by
    have a : (1 : ℝ) ≤ G.r.factorial := by exact_mod_cast Nat.factorial_pos G.r
    exact (div_le_iff₀ (zero_lt_one.trans_le a)).mpr (by simpa using a)
  have pos : 0 ≤ 2 * (G.r : ℝ) * G.τ / G.ζ := by positivity
  have h : hMu G univ ≤ 1 - 1 / (G.r.factorial : ℝ) + 4*G.ζ + 2*G.r*G.τ/G.ζ := by
    change hD G / hD G ≤ _
    by_cases hd : hD G = 0
    · rw [hd, div_zero]
      linarith only [hfac,hz,pos]
    · rw [div_self hd]
      linarith only [hfac,small.resolve_left hd,pos]
  refine ⟨fun _ => univ, ?_, fun _ _ _ => rfl⟩
  intro I _
  refine ⟨fun _ => ∅, fun _ => empty_subset _, subset_univ _, ?_, ?_, h⟩
  · intro _
    simpa [hMu,hMass] using (show 0 ≤ 2 * G.τ / G.ζ by positivity)
  · intro _
    simpa using (show 0 ≤ 2 * G.τ * n / G.ζ^2 by positivity)

theorem prove_claim_1 : claim_1 := by
  intro n G hg ht hz hδ
  by_cases hd : hD G = 0
  · exact hc_trivial G ht hz (.inl hd)
  have hd' : 0 < hD G := lt_of_le_of_ne (hc_mass_nn G univ) (Ne.symm hd)
  rcases lt_or_ge G.ζ (1/4) with hs | hs
  · have hr : G.r ≠ 0 := by
      intro he
      apply hd
      rw [hc_total G hg, he, Nat.cast_zero, zero_mul]
    by_cases h1 : G.r = 1
    · exact hc_one G hg ht hz hd' hs h1
    · exact hc_nondegenerate ⟨hg, ht, hz, hδ, hd', hs, by omega⟩
  · exact hc_trivial G ht hz (.inr hs)

end Audit.A11225
