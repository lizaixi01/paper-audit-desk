import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Audit.A1640

set_option autoImplicit false

namespace Sub.S2200

open scoped BigOperators

def gapPoints (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => a :: gapPoints (a + b) bs

theorem gapPoints_ne_nil (a : ℕ) (bs : List ℕ) : gapPoints a bs ≠ [] := by
  cases bs <;> simp [gapPoints]

theorem gapPoints_last (a : ℕ) (bs : List ℕ) :
    (gapPoints a bs).getLast (gapPoints_ne_nil a bs) = a + bs.sum := by
  induction bs generalizing a with
  | nil => simp [gapPoints]
  | cons b bs ih =>
    change (a :: gapPoints (a + b) bs).getLast _ = _
    rw [List.getLast_cons (gapPoints_ne_nil (a + b) bs), ih]
    simp [Nat.add_assoc]

theorem gapPoints_gaps (a : ℕ) (bs : List ℕ) :
    Audit.A1640.listGapsAux (gapPoints a bs) = bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => simp [gapPoints, Audit.A1640.listGapsAux]
    | cons c cs =>
      simpa [gapPoints, Audit.A1640.listGapsAux] using
        congrArg (List.cons b) (ih (a + b))

theorem gapPoints_mem_le (a : ℕ) (bs : List ℕ) :
    ∀ x ∈ gapPoints a bs, a ≤ x ∧ x ≤ a + bs.sum := by
  induction bs generalizing a with
  | nil => simp [gapPoints]
  | cons b bs ih =>
    intro x hx
    simp only [gapPoints, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have h := ih (a + b) x hx
      simp only [List.sum_cons]
      omega

theorem gapPoints_strict (a : ℕ) (bs : List ℕ)
    (h : ∀ b ∈ bs, 0 < b) : (gapPoints a bs).Pairwise (· < ·) := by
  induction bs generalizing a with
  | nil => simp [gapPoints]
  | cons b bs ih =>
    rw [gapPoints, List.pairwise_cons]
    constructor
    · intro x hx
      have hb := h b (by simp)
      have hx := (gapPoints_mem_le (a + b) bs x hx).1
      omega
    · exact ih (a + b) (fun c hc => h c (by simp [hc]))

theorem gapPoints_reconstruct (a : ℕ) (bs : List ℕ)
    (h : (a :: bs).Pairwise (· < ·)) :
    gapPoints a (Audit.A1640.listGapsAux (a :: bs)) = a :: bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hab : a ≤ b := Nat.le_of_lt ((List.pairwise_cons.mp h).1 b (by simp))
    simp only [Audit.A1640.listGapsAux, gapPoints]
    rw [Nat.add_sub_of_le hab, ih b (List.pairwise_cons.mp h).2]

noncomputable def gapArrangements (s : Multiset ℕ) : Finset (List ℕ) :=
  s.toList.permutations.toFinset

theorem mem_gapArrangements (s : Multiset ℕ) (l : List ℕ) :
    l ∈ gapArrangements s ↔ (l : Multiset ℕ) = s := by
  simp [gapArrangements, List.mem_permutations, ← Multiset.coe_eq_coe]

theorem gapArrangements_cons (s : Multiset ℕ) :
    (gapArrangements s).filter (fun l => l ≠ []) =
      ((s.toFinset).sigma (fun x => gapArrangements (s.erase x))).image
        (fun p => p.1 :: p.2) := by
  ext l
  simp only [Finset.mem_filter, mem_gapArrangements, Finset.mem_image,
    Finset.mem_sigma, Multiset.mem_toFinset]
  constructor
  · rintro ⟨hl, hne⟩
    cases l with
    | nil => exact (hne rfl).elim
    | cons a l =>
      refine ⟨⟨a, l⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [← hl]
        simp
      · rw [← hl]
        simp
  · rintro ⟨⟨a, l⟩, ⟨ha, hl⟩, rfl⟩
    constructor
    · change a ::ₘ (l : Multiset ℕ) = s
      rw [hl, Multiset.cons_erase ha]
    · simp

def gapFactor (n : ℕ) (s : Multiset ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, (s.count i).factorial

theorem gapFactor_erase (n : ℕ) (s : Multiset ℕ) (x : ℕ)
    (hx : x ∈ s) (hb : x ∈ Finset.Icc 1 n) :
    gapFactor n s = s.count x * gapFactor n (s.erase x) := by
  have hc : 0 < s.count x := Multiset.count_pos.mpr hx
  unfold gapFactor
  rw [Finset.prod_eq_mul_prod_sdiff_singleton x (fun i => (s.count i).factorial)
    (fun h => (h hb).elim)]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton x (fun i => ((s.erase x).count i).factorial)
    (fun h => (h hb).elim)]
  rw [Multiset.count_erase_self]
  have hfac : (s.count x).factorial = s.count x * (s.count x - 1).factorial := by
    have he : s.count x - 1 + 1 = s.count x := by omega
    simpa only [he] using Nat.factorial_succ (s.count x - 1)
  rw [hfac, mul_assoc]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hix : i ≠ x := by simpa using (Finset.mem_sdiff.mp hi).2
  rw [Multiset.count_erase_of_ne hix]

theorem gapArrangements_card (n : ℕ) (s : Multiset ℕ)
    (hb : ∀ x ∈ s, x ∈ Finset.Icc 1 n) :
    (gapArrangements s).card * gapFactor n s = s.card.factorial := by
  classical
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    rw [← hs]
    by_cases hz : s = 0
    · subst s
      simp [gapArrangements, gapFactor]
    have hk : 0 < s.card := Multiset.card_pos.mpr hz
    have hnil : [] ∉ gapArrangements s := by
      simpa [mem_gapArrangements] using Ne.symm hz
    have he : gapArrangements s =
        (s.toFinset.sigma (fun x => gapArrangements (s.erase x))).image
          (fun p => p.1 :: p.2) := by
      rw [← gapArrangements_cons]
      symm
      exact Finset.filter_eq_self.mpr (fun l hl => fun h => hnil (h ▸ hl))
    rw [he, Finset.card_image_of_injective]
    · rw [Finset.card_sigma, Finset.sum_mul]
      have hsum : ∑ x ∈ s.toFinset, s.count x = s.card :=
        Multiset.toFinset_sum_count_eq s
      calc
        (∑ x ∈ s.toFinset, (gapArrangements (s.erase x)).card * gapFactor n s) =
            ∑ x ∈ s.toFinset, s.count x * (s.card - 1).factorial := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxs : x ∈ s := Multiset.mem_toFinset.mp hx
          have hec := Multiset.card_erase_add_one hxs
          have hi := ih (s.erase x).card (by omega) (s.erase x)
            (fun y hy => hb y (Multiset.mem_of_mem_erase hy)) rfl
          rw [gapFactor_erase n s x hxs (hb x hxs)]
          rw [mul_left_comm, hi]
          congr 2
          omega
        _ = s.card * (s.card - 1).factorial := by rw [← Finset.sum_mul, hsum]
        _ = s.card.factorial := by
          have hec : s.card - 1 + 1 = s.card := by omega
          simpa only [hec] using (Nat.factorial_succ (s.card - 1)).symm
    · intro a b h
      cases a
      cases b
      simp_all

theorem gapArrangements_weight (n : ℕ) (s : Multiset ℕ)
    (hb : ∀ x ∈ s, x ∈ Finset.Icc 1 n) (hne : s ≠ 0) :
    (∑ l ∈ gapArrangements s, l.headD 0) * gapFactor n s =
      s.sum * (s.card - 1).factorial := by
  classical
  have hnil : [] ∉ gapArrangements s := by
    simpa [mem_gapArrangements] using Ne.symm hne
  have he : gapArrangements s =
      (s.toFinset.sigma (fun x => gapArrangements (s.erase x))).image
        (fun p => p.1 :: p.2) := by
    rw [← gapArrangements_cons]
    symm
    exact Finset.filter_eq_self.mpr (fun l hl => fun h => hnil (h ▸ hl))
  rw [he, Finset.sum_image]
  · simp only [List.headD_cons, Finset.sum_sigma, Finset.sum_const,
      smul_eq_mul, Finset.sum_mul]
    calc
      (∑ x ∈ s.toFinset, (gapArrangements (s.erase x)).card * x * gapFactor n s) =
          ∑ x ∈ s.toFinset, x * s.count x * (s.card - 1).factorial := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxs : x ∈ s := Multiset.mem_toFinset.mp hx
        have hi := gapArrangements_card n (s.erase x)
          (fun y hy => hb y (Multiset.mem_of_mem_erase hy))
        have hc := Multiset.card_erase_add_one hxs
        rw [gapFactor_erase n s x hxs (hb x hxs)]
        calc
          _ = x * s.count x *
              ((gapArrangements (s.erase x)).card * gapFactor n (s.erase x)) := by ring
          _ = _ := by rw [hi]; congr 2; omega
      _ = s.sum * (s.card - 1).factorial := by
        rw [← Finset.sum_mul]
        congr 1
        simpa [mul_comm] using (Finset.sum_multiset_count s).symm
  · intro a _ b _ h
    cases a
    cases b
    simp_all

def gapSorted {n : ℕ} (A : Finset (Fin n)) : List ℕ :=
  (A.sort (· ≤ ·)).map Fin.val

theorem gapSorted_mem {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    i.val ∈ gapSorted A ↔ i ∈ A := by
  simp [gapSorted, Fin.val_inj]

theorem gapSorted_bound {n : ℕ} (A : Finset (Fin n)) :
    ∀ x ∈ gapSorted A, x < n := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem gapSorted_strict {n : ℕ} (A : Finset (Fin n)) :
    (gapSorted A).Pairwise (· < ·) := by
  exact List.pairwise_map.mpr A.sortedLT_sort.pairwise

theorem gapSorted_injective {n : ℕ} :
    Function.Injective (gapSorted (n := n)) := by
  intro A B h
  ext i
  rw [← gapSorted_mem, ← gapSorted_mem, h]

theorem gapSorted_ne_nil {n : ℕ} (A : Finset (Fin n)) :
    gapSorted A ≠ [] ↔ A.Nonempty := by
  rw [← List.length_pos_iff_ne_nil]
  simp [gapSorted, Finset.card_pos]

theorem gapGaps_pos (a : ℕ) (bs : List ℕ)
    (h : (a :: bs).Pairwise (· < ·)) :
    ∀ b ∈ Audit.A1640.listGapsAux (a :: bs), 0 < b := by
  induction bs generalizing a with
  | nil => simp [Audit.A1640.listGapsAux]
  | cons b bs ih =>
    simp only [Audit.A1640.listGapsAux, List.mem_cons]
    intro c hc
    rcases hc with rfl | hc
    · exact Nat.sub_pos_of_lt ((List.pairwise_cons.mp h).1 b (by simp))
    · exact ih b (List.pairwise_cons.mp h).2 c hc

def gapCode {n : ℕ} (A : Finset (Fin n)) : Σ _ : List ℕ, ℕ :=
  match gapSorted A with
  | [] => ⟨[], 0⟩
  | a :: bs =>
    ⟨(n + a - (a :: bs).getLast (by simp)) :: Audit.A1640.listGapsAux (a :: bs), a⟩

theorem gapCode_parts {n : ℕ} (A : Finset (Fin n)) :
    ((gapCode A).1 : Multiset ℕ) = Audit.A1640.circularGaps n A := by
  unfold gapCode Audit.A1640.circularGaps
  change (↑(match gapSorted A with
    | [] => ⟨[], 0⟩
    | a :: bs => ⟨(n + a - (a :: bs).getLast (by simp)) ::
        Audit.A1640.listGapsAux (a :: bs), a⟩ : Σ _ : List ℕ, ℕ).1 : Multiset ℕ) =
    match gapSorted A with
    | [] => 0
    | a :: bs => ↑((n + a - (a :: bs).getLast (by simp)) ::
        Audit.A1640.listGapsAux (a :: bs))
  cases gapSorted A <;> rfl

theorem gapCode_reconstruct {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    gapPoints (gapCode A).2 (gapCode A).1.tail = gapSorted A := by
  have hs := gapSorted_strict A
  have hn := (gapSorted_ne_nil A).mpr hA
  unfold gapCode
  cases he : gapSorted A with
  | nil => exact (hn he).elim
  | cons a bs =>
    simp only [List.tail_cons]
    exact gapPoints_reconstruct a bs (he ▸ hs)

theorem gapCode_first {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    (gapCode A).2 < (gapCode A).1.headD 0 := by
  have hn := (gapSorted_ne_nil A).mpr hA
  have hb := gapSorted_bound A
  unfold gapCode
  cases he : gapSorted A with
  | nil => exact (hn he).elim
  | cons a bs =>
    rw [he] at hb
    have hl : (a :: bs).getLast (by simp) < n := by
      exact hb _ (List.getLast_mem (by simp))
    simp only [List.headD_cons]
    omega

theorem gapCode_injective {n : ℕ} {A B : Finset (Fin n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (h : gapCode A = gapCode B) : A = B := by
  apply gapSorted_injective
  rw [← gapCode_reconstruct A hA, ← gapCode_reconstruct B hB, h]

def gapDecode (n : ℕ) (p : Σ _ : List ℕ, ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val ∈ gapPoints p.2 p.1.tail)

theorem gapSorted_decode (n a : ℕ) (bs : List ℕ)
    (hp : ∀ b ∈ bs, 0 < b) (hb : a + bs.sum < n) :
    gapSorted (gapDecode n ⟨0 :: bs, a⟩) = gapPoints a bs := by
  have hs := gapPoints_strict a bs hp
  have hsort := gapSorted_strict (gapDecode n ⟨0 :: bs, a⟩)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim)
    hsort hs
  apply (List.perm_ext_iff_of_nodup hsort.nodup hs.nodup).mpr
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hi)).2
  · intro hx
    have hxb : x < n := lt_of_le_of_lt (gapPoints_mem_le a bs x hx).2 hb
    exact (gapSorted_mem _ ⟨x, hxb⟩).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

theorem gapDecode_code (n : ℕ) (s : Multiset ℕ)
    (hp : ∀ x ∈ s, 0 < x) (hs : s.sum = n)
    (p : Σ _ : List ℕ, ℕ)
    (hl : (p.1 : Multiset ℕ) = s) (ha : p.2 < p.1.headD 0) :
    (gapDecode n p).Nonempty ∧ gapCode (gapDecode n p) = p := by
  rcases p with ⟨l, a⟩
  cases l with
  | nil => simp at ha
  | cons g bs =>
    have hsum : g + bs.sum = n := by
      simpa using (congrArg Multiset.sum hl).trans hs
    have hpos : ∀ b ∈ bs, 0 < b := by
      intro b hb
      apply hp b
      rw [← hl]
      simp [hb]
    have hab : a < g := ha
    have hbound : a + bs.sum < n := by omega
    have heq : gapDecode n ⟨g :: bs, a⟩ = gapDecode n ⟨0 :: bs, a⟩ := rfl
    have he := gapSorted_decode n a bs hpos hbound
    rw [← heq] at he
    have hne : (gapDecode n ⟨g :: bs, a⟩).Nonempty := by
      apply (gapSorted_ne_nil _).mp
      rw [he]
      exact gapPoints_ne_nil _ _
    refine ⟨hne, ?_⟩
    unfold gapCode
    rw [he]
    cases bs with
    | nil =>
      simp only [gapPoints, List.getLast_singleton, Audit.A1640.listGapsAux]
      have hg : n = g := by simpa using hsum.symm
      simp [hg]
    | cons b bs =>
      change (⟨(n + a - (gapPoints a (b :: bs)).getLast _) ::
        Audit.A1640.listGapsAux (gapPoints a (b :: bs)), a⟩ : Σ _ : List ℕ, ℕ) = _
      rw [gapPoints_last, gapPoints_gaps]
      have hg : n + a - (a + (b :: bs).sum) = g := by omega
      rw [hg]

theorem gapCircular_count (n : ℕ) (s : Multiset ℕ)
    (hp : ∀ x ∈ s, 0 < x) (hs : s.sum = n) :
    (Finset.univ.filter (fun A : Finset (Fin n) =>
      A.Nonempty ∧ Audit.A1640.circularGaps n A = s)).card =
        ∑ l ∈ gapArrangements s, l.headD 0 := by
  classical
  have hc : ((gapArrangements s).sigma (fun l => Finset.range (l.headD 0))).card =
      ∑ l ∈ gapArrangements s, l.headD 0 := by simp [Finset.card_sigma]
  rw [← hc]
  apply Finset.card_bij (fun A _ => gapCode A)
  · intro A hA
    have ha := (Finset.mem_filter.mp hA).2
    apply Finset.mem_sigma.mpr
    constructor
    · apply (mem_gapArrangements s _).mpr
      rw [gapCode_parts, ha.2]
    · exact Finset.mem_range.mpr (gapCode_first A ha.1)
  · intro A hA B hB he
    exact gapCode_injective (Finset.mem_filter.mp hA).2.1
      (Finset.mem_filter.mp hB).2.1 he
  · intro p hp'
    have hpm := Finset.mem_sigma.mp hp'
    have hl := (mem_gapArrangements s p.1).mp hpm.1
    have ha := Finset.mem_range.mp hpm.2
    have hd := gapDecode_code n s hp hs p hl ha
    refine ⟨gapDecode n p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.1, ?_⟩, hd.2⟩
    rw [← gapCode_parts, hd.2]
    exact hl

theorem solution : Audit.A1640.claim_7 := by
  classical
  intro n hn lam
  have hp : ∀ x ∈ lam.parts, x ∈ Finset.Icc 1 n := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨lam.parts_pos hx, lam.le_of_mem_parts hx⟩
  have hne : lam.parts ≠ 0 := by
    intro h
    have hs := lam.parts_sum
    rw [h, Multiset.sum_zero] at hs
    omega
  have hk : 0 < lam.parts.card := Multiset.card_pos.mpr hne
  have hf : gapFactor n lam.parts ≠ 0 := by
    unfold gapFactor
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
  have hcount := gapArrangements_weight n lam.parts hp hne
  rw [lam.parts_sum] at hcount
  rw [gapCircular_count n lam.parts (fun _ hx => lam.parts_pos hx) lam.parts_sum]
  unfold Audit.A1640.pLambdaQ
  have hfac : lam.parts.card.factorial =
      lam.parts.card * (lam.parts.card - 1).factorial := by
    have he : lam.parts.card - 1 + 1 = lam.parts.card := by omega
    simpa only [he] using Nat.factorial_succ (lam.parts.card - 1)
  have hcast : (∏ i ∈ Finset.Icc 1 n,
      ((lam.parts.count i).factorial : ℚ)) = (gapFactor n lam.parts : ℚ) := by
    simp [gapFactor]
  rw [hcast, hfac]
  push_cast
  have hq : (gapFactor n lam.parts : ℚ) ≠ 0 := by exact_mod_cast hf
  have hkq : (lam.parts.card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  apply (mul_right_cancel₀ hq)
  calc
    _ = (n : ℚ) * ((lam.parts.card - 1).factorial : ℚ) := by exact_mod_cast hcount
    _ = _ := by field_simp [hq, hkq]

end Sub.S2200
