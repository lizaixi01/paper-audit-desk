import Mathlib
import Audit.A1674

set_option autoImplicit false

namespace Sub.S2206

open scoped BigOperators

private lemma perm_symm {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) {x y : ι}
    (h : ∃ m : ℕ, (σ ^ m) x = y) : ∃ k : ℕ, (σ ^ k) y = x := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => σ ^ k)
  have hpow : ∃ d : ℕ, 0 < d ∧ σ ^ d = 1 := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hi : σ ^ i * σ ^ (j - i) = σ ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, hEq, mul_one]
      exact mul_left_cancel hi
    · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      have hj : σ ^ j * σ ^ (i - j) = σ ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, hEq.symm, mul_one]
      exact mul_left_cancel hj
  obtain ⟨d, hdpos, hd⟩ := hpow
  refine ⟨d * m - m, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hdpos),
    pow_mul, hd, one_pow, Equiv.Perm.one_apply]

private lemma perm_trans {ι : Type*} (σ : Equiv.Perm ι) {x y z : ι}
    (h1 : ∃ m : ℕ, (σ ^ m) x = y) (h2 : ∃ k : ℕ, (σ ^ k) y = z) :
    ∃ n : ℕ, (σ ^ n) x = z := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k + m, by rw [pow_add, Equiv.Perm.mul_apply]⟩

private noncomputable def orb {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (x : ι) : Finset ι :=
  @Finset.filter ι (fun y => ∃ m : ℕ, (p ^ m) x = y) (Classical.decPred _) Finset.univ

private lemma mem_orb_iff {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (x y : ι) :
    y ∈ orb p x ↔ ∃ m : ℕ, (p ^ m) x = y := by
  simp [orb]

private lemma mem_orb_self {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (x : ι) :
    x ∈ orb p x :=
  (mem_orb_iff p x x).mpr ⟨0, rfl⟩

private lemma orb_eq_of_mem {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) {x y : ι}
    (h : y ∈ orb p x) : orb p y = orb p x := by
  rw [mem_orb_iff] at h
  ext z
  rw [mem_orb_iff, mem_orb_iff]
  exact ⟨fun hz => perm_trans p h hz, fun hz => perm_trans p (perm_symm p h) hz⟩

private lemma orb_mem_comm {ι : Type*} [Fintype ι] {p : Equiv.Perm ι} {x y : ι}
    (h : x ∈ orb p y) : y ∈ orb p x := by
  rw [mem_orb_iff] at h ⊢
  exact perm_symm p h

private lemma orb_mem_trans {ι : Type*} [Fintype ι] {p : Equiv.Perm ι} {x y z : ι}
    (h1 : y ∈ orb p x) (h2 : z ∈ orb p y) : z ∈ orb p x :=
  (orb_eq_of_mem p h1) ▸ h2

private lemma apply_mem_orb {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) {x y : ι}
    (hy : y ∈ orb p x) : p y ∈ orb p x := by
  rw [mem_orb_iff] at hy ⊢
  obtain ⟨m, rfl⟩ := hy
  exact ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

private lemma symm_mem_orb {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) {x y : ι}
    (hy : y ∈ orb p x) : p.symm y ∈ orb p x := by
  rw [mem_orb_iff] at hy ⊢
  exact perm_symm p (perm_trans p ⟨1, by simp⟩ (perm_symm p hy))

private lemma orb_eq_of_eq_on {ι : Type*} [Fintype ι] {p q : Equiv.Perm ι} {x : ι}
    (h : ∀ z ∈ orb p x, q z = p z) : orb q x = orb p x := by
  have hpow : ∀ m : ℕ, (q ^ m) x = (p ^ m) x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ih]
      exact h _ ((mem_orb_iff p x _).mpr ⟨m, rfl⟩)
  have hmem : ∀ z ∈ orb q x, z ∈ orb p x := by
    intro z hz
    rw [mem_orb_iff] at hz ⊢
    obtain ⟨m, rfl⟩ := hz
    exact ⟨m, (hpow m).symm⟩
  ext z
  refine ⟨hmem z, fun hz => ?_⟩
  rw [mem_orb_iff] at hz ⊢
  obtain ⟨m, rfl⟩ := hz
  exact ⟨m, hpow m⟩

private noncomputable def orbits {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι) :
    Finset (Finset ι) :=
  Finset.univ.image (orb p)

private noncomputable def numOrbits {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι) : ℕ :=
  (orbits p).card

private lemma numOrbits_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι) :
    numOrbits p = (orbits p).card := rfl

private lemma orb_mem_orbits {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι) (x : ι) :
    orb p x ∈ orbits p :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

private lemma orb_mul_swap_disj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) {a b : ι} (hb : b ∉ orb p a) :
    orb (p * Equiv.swap a b) a = orb p a ∪ orb p b := by
  let q := p * Equiv.swap a b
  have hinv_union : ∀ z ∈ orb p a ∪ orb p b, q z ∈ orb p a ∪ orb p b := by
    intro z hz
    by_cases hza : z = a
    · rw [hza]
      refine Finset.mem_union_right _ ?_
      change p (Equiv.swap a b a) ∈ orb p b
      rw [Equiv.swap_apply_left]
      exact apply_mem_orb p (mem_orb_self p b)
    · by_cases hzb : z = b
      · rw [hzb]
        refine Finset.mem_union_left _ ?_
        change p (Equiv.swap a b b) ∈ orb p a
        rw [Equiv.swap_apply_right]
        exact apply_mem_orb p (mem_orb_self p a)
      · have hq : q z = p z := by simp [q, Equiv.swap_apply_of_ne_of_ne hza hzb]
        rw [hq]
        rcases Finset.mem_union.mp hz with h | h
        · exact Finset.mem_union_left _ (apply_mem_orb p h)
        · exact Finset.mem_union_right _ (apply_mem_orb p h)
  have hsub : orb q a ⊆ orb p a ∪ orb p b := by
    intro z hz
    rw [mem_orb_iff] at hz
    obtain ⟨m, rfl⟩ := hz
    induction m with
    | zero => exact Finset.mem_union_left _ (mem_orb_self p a)
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hinv_union _ ih
  have ha_not_b : a ∉ orb p b := fun h => hb (orb_mem_comm h)
  have hb_in_q : p b ∈ orb q a := by
    have h1 : q a = p b := by simp [q]
    rw [← h1]
    exact apply_mem_orb q (mem_orb_self q a)
  have hsub_b : orb p b ⊆ orb q a := by
    have hpb : orb p b = orb p (p b) := (orb_eq_of_mem p (apply_mem_orb p (mem_orb_self p b))).symm
    rw [hpb]
    intro z hz
    rw [mem_orb_iff] at hz
    obtain ⟨m, rfl⟩ := hz
    induction m with
    | zero => exact hb_in_q
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hm_in_b : (p ^ m) (p b) ∈ orb p b := by
        rw [hpb]
        exact (mem_orb_iff p (p b) _).mpr ⟨m, rfl⟩
      have hne_a : (p ^ m) (p b) ≠ a := fun heq => ha_not_b (heq ▸ hm_in_b)
      by_cases hne_b : (p ^ m) (p b) = b
      · rw [hne_b]
        exact hb_in_q
      · have hq : p ((p ^ m) (p b)) = q ((p ^ m) (p b)) := by
          simp [q, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        rw [hq]
        exact apply_mem_orb q ih
  have ha_in_q : p a ∈ orb q a := by
    have hb_mem : b ∈ orb q a := hsub_b (mem_orb_self p b)
    have h1 : q b = p a := by simp [q]
    rw [← h1]
    exact apply_mem_orb q hb_mem
  have hsub_a : orb p a ⊆ orb q a := by
    have hpa : orb p a = orb p (p a) := (orb_eq_of_mem p (apply_mem_orb p (mem_orb_self p a))).symm
    rw [hpa]
    intro z hz
    rw [mem_orb_iff] at hz
    obtain ⟨m, rfl⟩ := hz
    induction m with
    | zero => exact ha_in_q
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hm_in_a : (p ^ m) (p a) ∈ orb p a := by
        rw [hpa]
        exact (mem_orb_iff p (p a) _).mpr ⟨m, rfl⟩
      have hne_b : (p ^ m) (p a) ≠ b := fun heq => hb (heq ▸ hm_in_a)
      by_cases hne_a : (p ^ m) (p a) = a
      · rw [hne_a]
        exact ha_in_q
      · have hq : p ((p ^ m) (p a)) = q ((p ^ m) (p a)) := by
          simp [q, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        rw [hq]
        exact apply_mem_orb q ih
  exact Finset.Subset.antisymm hsub (Finset.union_subset hsub_a hsub_b)

private lemma numOrbits_mul_swap_disj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) {a b : ι} (hb : b ∉ orb p a) :
    numOrbits (p * Equiv.swap a b) + 1 = numOrbits p := by
  let q := p * Equiv.swap a b
  have hU : orb q a = orb p a ∪ orb p b := orb_mul_swap_disj p hb
  have hne_ab : orb p a ≠ orb p b := fun h => hb (h ▸ mem_orb_self p b)
  have hnot_in : orb p a ∪ orb p b ∉ ((orbits p).erase (orb p a)).erase (orb p b) := by
    intro hm
    have hm' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    rw [orbits, Finset.mem_image] at hm'
    obtain ⟨x, _, hx⟩ := hm'
    have hxa : x ∈ orb p a ∪ orb p b := hx ▸ mem_orb_self p x
    rcases Finset.mem_union.mp hxa with ha | hbx
    · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)) (hx.symm.trans (orb_eq_of_mem p ha))
    · exact (Finset.ne_of_mem_erase hm) (hx.symm.trans (orb_eq_of_mem p hbx))
  have horb_eq : orbits q = insert (orb p a ∪ orb p b) (((orbits p).erase (orb p a)).erase (orb p b)) := by
    ext S
    constructor
    · intro hS
      rw [orbits, Finset.mem_image] at hS
      obtain ⟨x, _, rfl⟩ := hS
      by_cases hxa : x ∈ orb p a
      · have hx_q : x ∈ orb q a := hU ▸ Finset.mem_union_left _ hxa
        rw [orb_eq_of_mem q hx_q, hU]
        exact Finset.mem_insert_self _ _
      · by_cases hxb : x ∈ orb p b
        · have hx_q : x ∈ orb q a := hU ▸ Finset.mem_union_right _ hxb
          rw [orb_eq_of_mem q hx_q, hU]
          exact Finset.mem_insert_self _ _
        · have heq : orb q x = orb p x := by
            refine orb_eq_of_eq_on fun z hz => ?_
            have hza : z ≠ a := fun h => hxa (orb_mem_comm (h ▸ hz))
            have hzb : z ≠ b := fun h => hxb (orb_mem_comm (h ▸ hz))
            simp [q, Equiv.swap_apply_of_ne_of_ne hza hzb]
          rw [heq]
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, orb_mem_orbits p x⟩⟩)
          · exact fun h => hxb (h ▸ mem_orb_self p x)
          · exact fun h => hxa (h ▸ mem_orb_self p x)
    · intro hS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hU ▸ orb_mem_orbits q a
      · have hS' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS)
        rw [orbits, Finset.mem_image] at hS'
        obtain ⟨x, _, rfl⟩ := hS'
        have hxa : x ∉ orb p a := fun h =>
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hS)) (orb_eq_of_mem p h)
        have hxb : x ∉ orb p b := fun h =>
          (Finset.ne_of_mem_erase hS) (orb_eq_of_mem p h)
        have heq : orb q x = orb p x := by
          refine orb_eq_of_eq_on fun z hz => ?_
          have hza : z ≠ a := fun h => hxa (orb_mem_comm (h ▸ hz))
          have hzb : z ≠ b := fun h => hxb (orb_mem_comm (h ▸ hz))
          simp [q, Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact heq ▸ orb_mem_orbits q x
  have hca : orb p a ∈ orbits p := orb_mem_orbits p a
  have hcb : orb p b ∈ (orbits p).erase (orb p a) :=
    Finset.mem_erase.mpr ⟨hne_ab.symm, orb_mem_orbits p b⟩
  rw [numOrbits_eq_card, numOrbits_eq_card]
  rw [horb_eq, Finset.card_insert_of_notMem hnot_in,
    Finset.card_erase_of_mem hcb, Finset.card_erase_of_mem hca]
  have h2 : 2 ≤ (orbits p).card := by
    have hsub : ({orb p a, orb p b} : Finset (Finset ι)) ⊆ orbits p := by
      intro S hS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hca
      · rw [Finset.mem_singleton] at hS
        subst hS
        exact orb_mem_orbits p b
    have hc : ({orb p a, orb p b} : Finset (Finset ι)).card = 2 := Finset.card_pair hne_ab
    rw [← hc]
    exact Finset.card_le_card hsub
  omega

private lemma numOrbits_mul_swap_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) (a b : ι) :
    numOrbits (p * Equiv.swap a b) ≤ numOrbits p + 1 := by
  let q := p * Equiv.swap a b
  by_cases hb : b ∉ orb p a
  · have h := numOrbits_mul_swap_disj p hb
    omega
  · push Not at hb
    have hsub : orbits q ⊆ insert (orb q a) (insert (orb q b) ((orbits p).erase (orb p a))) := by
      intro S hS
      rw [orbits, Finset.mem_image] at hS
      obtain ⟨x, _, rfl⟩ := hS
      by_cases hxa : x ∈ orb p a
      · have hnot : ¬ (a ∉ orb q x ∧ b ∉ orb q x) := by
          rintro ⟨haq, hbq⟩
          have heq : orb q x = orb p x := by
            refine orb_eq_of_eq_on fun z hz => ?_
            have hzq : z ∈ orb q x := by
              rw [mem_orb_iff] at hz ⊢
              obtain ⟨m, rfl⟩ := hz
              have hpow : ∀ k : ℕ, (q ^ k) x = (p ^ k) x := by
                intro k
                induction k with
                | zero => rfl
                | succ k ih =>
                  have hkm : (p ^ k) x ∈ orb q x := (mem_orb_iff q x _).mpr ⟨k, ih⟩
                  have hza : (p ^ k) x ≠ a := fun h => haq (h ▸ hkm)
                  have hzb : (p ^ k) x ≠ b := fun h => hbq (h ▸ hkm)
                  rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ih]
                  simp [q, Equiv.swap_apply_of_ne_of_ne hza hzb]
              exact ⟨m, hpow m⟩
            have hza : z ≠ a := fun h => haq (h ▸ hzq)
            have hzb : z ≠ b := fun h => hbq (h ▸ hzq)
            simp [q, Equiv.swap_apply_of_ne_of_ne hza hzb]
          have ha_in : a ∈ orb p x := (orb_eq_of_mem p hxa).symm ▸ mem_orb_self p a
          exact haq (heq ▸ ha_in)
        rcases not_and_or.mp hnot with haq | hbq
        · rw [not_not] at haq
          rw [← orb_eq_of_mem q haq]
          exact Finset.mem_insert_self _ _
        · rw [not_not] at hbq
          rw [← orb_eq_of_mem q hbq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hxb : x ∉ orb p b := fun h => hxa ((orb_eq_of_mem p hb) ▸ h)
        have heq : orb q x = orb p x := by
          refine orb_eq_of_eq_on fun z hz => ?_
          have hza : z ≠ a := fun h => hxa (orb_mem_comm (h ▸ hz))
          have hzb : z ≠ b := fun h => hxb (orb_mem_comm (h ▸ hz))
          simp [q, Equiv.swap_apply_of_ne_of_ne hza hzb]
        rw [heq]
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, orb_mem_orbits p x⟩))
        exact fun h => hxa (h ▸ mem_orb_self p x)
    have hc1 := Finset.card_le_card hsub
    have hc2 : (insert (orb q a) (insert (orb q b) ((orbits p).erase (orb p a)))).card ≤
        ((orbits p).erase (orb p a)).card + 2 := by
      calc
        (insert (orb q a) (insert (orb q b) ((orbits p).erase (orb p a)))).card
          ≤ (insert (orb q b) ((orbits p).erase (orb p a))).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((orbits p).erase (orb p a)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = ((orbits p).erase (orb p a)).card + 2 := by ring
    have hmem : orb p a ∈ orbits p := orb_mem_orbits p a
    have hpos : 1 ≤ (orbits p).card := Finset.card_pos.mpr ⟨orb p a, hmem⟩
    have hc3 : ((orbits p).erase (orb p a)).card = (orbits p).card - 1 :=
      Finset.card_erase_of_mem hmem
    rw [numOrbits_eq_card, numOrbits_eq_card]
    change (orbits q).card ≤ (orbits p).card + 1
    omega

private noncomputable def skip1 {ι : Type*} [DecidableEq ι] (q : Equiv.Perm ι) (a : ι) :
    Equiv.Perm ι :=
  q * Equiv.swap a (q.symm a)

private lemma skip1_self {ι : Type*} [DecidableEq ι] (q : Equiv.Perm ι) (a : ι) :
    skip1 q a a = a := by
  simp [skip1]

private lemma skip1_of_ne {ι : Type*} [DecidableEq ι] (q : Equiv.Perm ι) {a x : ι}
    (hx1 : x ≠ a) (hx2 : x ≠ q.symm a) : skip1 q a x = q x := by
  simp [skip1, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

private lemma skip1_symm_apply {ι : Type*} [DecidableEq ι] (q : Equiv.Perm ι) (a : ι) :
    skip1 q a (q.symm a) = q a := by
  simp [skip1]

private lemma orb_skip1_sing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) (a : ι) : orb (skip1 q a) a = {a} := by
  ext z
  rw [mem_orb_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact skip1_self q a
  · rintro rfl
    exact ⟨0, rfl⟩

private lemma orb_skip1_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) {a : ι} (ha : q a ≠ a) :
    orb (skip1 q a) (q a) = (orb q a).erase a := by
  let q₁ := skip1 q a
  have hqa_mem : q a ∈ (orb q a).erase a :=
    Finset.mem_erase.mpr ⟨ha, apply_mem_orb q (mem_orb_self q a)⟩
  have hsub1 : orb q₁ (q a) ⊆ (orb q a).erase a := by
    intro z hz
    rw [mem_orb_iff] at hz
    obtain ⟨m, rfl⟩ := hz
    induction m with
    | zero => exact hqa_mem
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hmem_a : (q₁ ^ m) (q a) ∈ orb q a := Finset.mem_of_mem_erase ih
      have hne_a : (q₁ ^ m) (q a) ≠ a := Finset.ne_of_mem_erase ih
      by_cases hsym : (q₁ ^ m) (q a) = q.symm a
      · rw [hsym, skip1_symm_apply]
        exact hqa_mem
      · rw [skip1_of_ne q hne_a hsym]
        refine Finset.mem_erase.mpr ⟨?_, apply_mem_orb q hmem_a⟩
        intro h
        exact hsym (q.injective (by rw [Equiv.apply_symm_apply, h]))
  have hsub2 : (orb q a).erase a ⊆ orb q₁ (q a) := by
    intro z hz
    have hza : z ≠ a := Finset.ne_of_mem_erase hz
    have hz_qa : z ∈ orb q (q a) := by
      rw [orb_eq_of_mem q (apply_mem_orb q (mem_orb_self q a))]
      exact Finset.mem_of_mem_erase hz
    rw [mem_orb_iff] at hz_qa
    obtain ⟨m, hm⟩ := hz_qa
    have hclaim : ∀ k : ℕ, (q ^ k) (q a) ≠ a → (q ^ k) (q a) ∈ orb q₁ (q a) := by
      intro k hk
      induction k with
      | zero => exact mem_orb_self q₁ (q a)
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply] at hk ⊢
        by_cases hka : (q ^ k) (q a) = a
        · rw [hka]
          exact mem_orb_self q₁ (q a)
        · have hksym : (q ^ k) (q a) ≠ q.symm a := by
            intro h
            apply hk
            rw [h, Equiv.apply_symm_apply]
          rw [← skip1_of_ne q hka hksym]
          exact apply_mem_orb q₁ (ih hka)
    rw [← hm]
    exact hclaim m (hm.symm ▸ hza)
  exact Finset.Subset.antisymm hsub1 hsub2

private lemma numOrbits_skip1_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) {a : ι} (ha : q a ≠ a) :
    numOrbits (skip1 q a) = numOrbits q + 1 := by
  let q₁ := skip1 q a
  have hsing : orb q₁ a = {a} := orb_skip1_sing q a
  have herase_orb : orb q₁ (q a) = (orb q a).erase a := orb_skip1_of_ne q ha
  have horbits : orbits q₁ = insert {a} (insert ((orb q a).erase a) ((orbits q).erase (orb q a))) := by
    ext S
    constructor
    · intro hS
      rw [orbits, Finset.mem_image] at hS
      obtain ⟨x, _, rfl⟩ := hS
      by_cases hxa : x = a
      · subst hxa
        rw [hsing]
        exact Finset.mem_insert_self _ _
      · by_cases hx_orb : x ∈ orb q a
        · have hx_in : x ∈ orb q₁ (q a) := herase_orb ▸ Finset.mem_erase.mpr ⟨hxa, hx_orb⟩
          rw [orb_eq_of_mem q₁ hx_in, herase_orb]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have heq : orb q₁ x = orb q x := by
            refine orb_eq_of_eq_on fun z hz => ?_
            have hza : z ≠ a := fun h => hx_orb (orb_mem_comm (h ▸ hz))
            have hzsym : z ≠ q.symm a := fun h =>
              hx_orb (orb_mem_trans (symm_mem_orb q (mem_orb_self q a)) (orb_mem_comm (h ▸ hz)))
            exact skip1_of_ne q hza hzsym
          rw [heq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun h => hx_orb (h ▸ mem_orb_self q x), orb_mem_orbits q x⟩))
    · intro hS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hsing ▸ orb_mem_orbits q₁ a
      · rcases Finset.mem_insert.mp hS with rfl | hS
        · exact herase_orb ▸ orb_mem_orbits q₁ (q a)
        · have hS' := Finset.mem_of_mem_erase hS
          rw [orbits, Finset.mem_image] at hS'
          obtain ⟨x, _, rfl⟩ := hS'
          have hxa : x ∉ orb q a := fun h => (Finset.ne_of_mem_erase hS) (orb_eq_of_mem q h)
          have heq : orb q₁ x = orb q x := by
            refine orb_eq_of_eq_on fun z hz => ?_
            have hza : z ≠ a := fun h => hxa (orb_mem_comm (h ▸ hz))
            have hzsym : z ≠ q.symm a := fun h =>
              hxa (orb_mem_trans (symm_mem_orb q (mem_orb_self q a)) (orb_mem_comm (h ▸ hz)))
            exact skip1_of_ne q hza hzsym
          exact heq ▸ orb_mem_orbits q₁ x
  have hne1 : ({a} : Finset ι) ∉ insert ((orb q a).erase a) ((orbits q).erase (orb q a)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact Finset.notMem_erase a (orb q a) (h ▸ Finset.mem_singleton_self a)
    · have h' := Finset.mem_of_mem_erase h
      rw [orbits, Finset.mem_image] at h'
      obtain ⟨x, _, hx⟩ := h'
      have hax : a ∈ orb q x := hx.symm ▸ Finset.mem_singleton_self a
      exact (Finset.ne_of_mem_erase h) (hx.symm.trans (orb_eq_of_mem q (orb_mem_comm hax)))
  have hne2 : (orb q a).erase a ∉ (orbits q).erase (orb q a) := by
    intro hm
    have hm' := Finset.mem_of_mem_erase hm
    rw [orbits, Finset.mem_image] at hm'
    obtain ⟨x, _, hx⟩ := hm'
    have hqax : q a ∈ orb q x := hx.symm ▸ Finset.mem_erase.mpr ⟨ha, apply_mem_orb q (mem_orb_self q a)⟩
    have hqx_eq : orb q x = orb q a :=
      orb_eq_of_mem q (orb_mem_trans (apply_mem_orb q (mem_orb_self q a)) (orb_mem_comm hqax))
    exact (Finset.ne_of_mem_erase hm) (hx.symm.trans hqx_eq)
  have hmem : orb q a ∈ orbits q := orb_mem_orbits q a
  have hpos : 1 ≤ (orbits q).card := Finset.card_pos.mpr ⟨orb q a, hmem⟩
  rw [numOrbits_eq_card, numOrbits_eq_card]
  rw [horbits, Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
    Finset.card_erase_of_mem hmem]
  omega

private noncomputable def skip2 {ι : Type*} [DecidableEq ι] (q : Equiv.Perm ι) (d e : ι) :
    Equiv.Perm ι :=
  skip1 (skip1 q d) e

private lemma skip2_fixes_fst {ι : Type*} [DecidableEq ι] (q : Equiv.Perm ι) {d e : ι}
    (hne : d ≠ e) : skip2 q d e d = d := by
  have h1 : skip1 q d d = d := skip1_self q d
  have hsym : (skip1 q d).symm e ≠ d := by
    intro h
    apply hne
    have h2 := congrArg (skip1 q d) h
    rw [Equiv.apply_symm_apply, h1] at h2
    exact h2.symm
  rw [skip2, skip1_of_ne (skip1 q d) hne hsym.symm, h1]

private lemma skip2_fixes_snd {ι : Type*} [DecidableEq ι] (q : Equiv.Perm ι) (d e : ι) :
    skip2 q d e e = e :=
  skip1_self (skip1 q d) e

private def restrictPerm {ι : Type*} (q : Equiv.Perm ι) {d e : ι}
    (hd : q d = d) (he : q e = e) :
    Equiv.Perm {x : ι // x ≠ d ∧ x ≠ e} where
  toFun x := ⟨q x.1,
    fun h => x.2.1 (q.injective (h.trans hd.symm)),
    fun h => x.2.2 (q.injective (h.trans he.symm))⟩
  invFun x := ⟨q.symm x.1,
    fun h => x.2.1 (by have h1 := congrArg q h; rw [Equiv.apply_symm_apply, hd] at h1; exact h1),
    fun h => x.2.2 (by have h1 := congrArg q h; rw [Equiv.apply_symm_apply, he] at h1; exact h1)⟩
  left_inv x := Subtype.ext (q.symm_apply_apply x.1)
  right_inv x := Subtype.ext (q.apply_symm_apply x.1)

private lemma restrictPerm_mul {ι : Type*} (p q : Equiv.Perm ι) {d e : ι}
    (hpd : p d = d) (hpe : p e = e) (hqd : q d = d) (hqe : q e = e) :
    restrictPerm (p * q) (by simp [hpd, hqd]) (by simp [hpe, hqe]) =
      restrictPerm p hpd hpe * restrictPerm q hqd hqe := by
  ext x
  rfl

private lemma numOrbits_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) {d e : ι} (hne : d ≠ e) (hd : q d = d) (he : q e = e) :
    numOrbits q = numOrbits (restrictPerm q hd he) + 2 := by
  let ι' := {x : ι // x ≠ d ∧ x ≠ e}
  let q' := restrictPerm q hd he
  have hsing_d : orb q d = {d} := by
    have hpow : ∀ m : ℕ, (q ^ m) d = d := by
      intro m; induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd]
    ext z
    rw [mem_orb_iff, Finset.mem_singleton]
    exact ⟨fun ⟨m, hm⟩ => hm.symm.trans (hpow m), fun h => ⟨0, h.symm⟩⟩
  have hsing_e : orb q e = {e} := by
    have hpow : ∀ m : ℕ, (q ^ m) e = e := by
      intro m; induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, he]
    ext z
    rw [mem_orb_iff, Finset.mem_singleton]
    exact ⟨fun ⟨m, hm⟩ => hm.symm.trans (hpow m), fun h => ⟨0, h.symm⟩⟩
  have horb_val : ∀ x : ι', orb q x.1 = (orb q' x).image Subtype.val := by
    intro x
    have hpow : ∀ m : ℕ, ((q' ^ m) x).1 = (q ^ m) x.1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg q ih
    ext z
    rw [mem_orb_iff, Finset.mem_image]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨(q' ^ m) x, (mem_orb_iff q' x _).mpr ⟨m, rfl⟩, hpow m⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_orb_iff] at hy
      obtain ⟨m, rfl⟩ := hy
      exact ⟨m, (hpow m).symm⟩
  let f : Finset ι' → Finset ι := Finset.image Subtype.val
  have hf_inj : Function.Injective f := by
    intro A B hAB
    ext y
    have : y.1 ∈ f A ↔ y.1 ∈ f B := by rw [hAB]
    simpa [f, Subtype.val_inj] using this
  have horb_eq : orbits q = insert {d} (insert {e} ((orbits q').image f)) := by
    ext S
    constructor
    · intro hS
      rw [orbits, Finset.mem_image] at hS
      obtain ⟨x, _, rfl⟩ := hS
      by_cases hxd : x = d
      · subst hxd; rw [hsing_d]; exact Finset.mem_insert_self _ _
      · by_cases hxe : x = e
        · subst hxe; rw [hsing_e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          rw [horb_val ⟨x, hxd, hxe⟩]
          exact Finset.mem_image_of_mem _ (orb_mem_orbits q' ⟨x, hxd, hxe⟩)
    · intro hS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hsing_d ▸ orb_mem_orbits q d
      · rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hsing_e ▸ orb_mem_orbits q e
        · rw [Finset.mem_image] at hS
          obtain ⟨A, hA, rfl⟩ := hS
          rw [orbits, Finset.mem_image] at hA
          obtain ⟨x, _, rfl⟩ := hA
          change f (orb q' x) ∈ orbits q
          dsimp [f]
          rw [← horb_val x]
          exact orb_mem_orbits q x.1
  have hd_not : ({d} : Finset ι) ∉ insert {e} ((orbits q').image f) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hne (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self d))
    · rw [Finset.mem_image] at h
      obtain ⟨A, _, hA⟩ := h
      have hd_mem : d ∈ f A := hA ▸ Finset.mem_singleton_self d
      rw [Finset.mem_image] at hd_mem
      obtain ⟨y, _, hy⟩ := hd_mem
      exact y.2.1 hy
  have he_not : ({e} : Finset ι) ∉ (orbits q').image f := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨A, _, hA⟩ := hm
    have he_mem : e ∈ f A := hA ▸ Finset.mem_singleton_self e
    rw [Finset.mem_image] at he_mem
    obtain ⟨y, _, hy⟩ := he_mem
    exact y.2.2 hy
  rw [numOrbits_eq_card, numOrbits_eq_card]
  rw [horb_eq, Finset.card_insert_of_notMem hd_not, Finset.card_insert_of_notMem he_not,
    Finset.card_image_of_injective _ hf_inj]

private lemma card_subtype_ne_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ι} (hne : d ≠ e) :
    Fintype.card {x : ι // x ≠ d ∧ x ≠ e} + 2 = Fintype.card ι := by
  have h1 : Fintype.card {x : ι // x ≠ d ∧ x ≠ e} =
      ((Finset.univ : Finset ι).erase d |>.erase e).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [and_comm]
  rw [h1]
  have he_mem : e ∈ (Finset.univ : Finset ι).erase d := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e⟩
  rw [Finset.card_erase_of_mem he_mem, Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ]
  have h2 : 2 ≤ Fintype.card ι := by
    have := Finset.card_le_univ ({d, e} : Finset ι)
    rw [Finset.card_pair hne] at this
    exact this
  omega

private def stepMap {ι : Type*} (α v : Equiv.Perm ι) (b : Bool) (x : ι) : ι :=
  if b then α x else v x

private def MapConnected {ι : Type*} (α v : Equiv.Perm ι) : Prop :=
  ∀ x y : ι, ∃ xs : List Bool, xs.foldl (fun z b => stepMap α v b z) x = y

private lemma mapConnected_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α v : Equiv.Perm ι} (hconn : MapConnected α v) {S : Finset ι} (hne : S.Nonempty)
    (hα : ∀ z ∈ S, α z ∈ S) (hv : ∀ z ∈ S, v z ∈ S) : S = Finset.univ := by
  ext y
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨xs, hxs⟩ := hconn x y
  induction xs generalizing x with
  | nil => rw [← hxs]; exact hx
  | cons b bs ih =>
    simp only [List.foldl_cons] at hxs
    cases b
    · exact ih (v x) (hv x hx) hxs
    · exact ih (α x) (hα x hx) hxs

private lemma case1_comm_identity {ι : Type*} [DecidableEq ι]
    (α v : Equiv.Perm ι) {d e : ι} (hde : d ≠ e) (hαd : α d = e) (hαe : α e = d)
    (hvd_ne_e : v d ≠ e) (hve_ne_d : v e ≠ d) :
    (α * Equiv.swap d e) * skip2 (v * Equiv.swap d e) d e = skip2 (α * v) d e := by
  let α₂ := α * Equiv.swap d e
  let vm := v * Equiv.swap d e
  let v₁ := skip1 vm d
  let v₂ := skip1 v₁ e
  let f := α * v
  let f₁ := skip1 f d
  let f₂ := skip1 f₁ e
  have hα_inj : ∀ x, α x = d ↔ x = e := fun x => ⟨fun h => α.injective (h.trans hαe.symm), fun h => h ▸ hαe⟩
  have hα_inj' : ∀ x, α x = e ↔ x = d := fun x => ⟨fun h => α.injective (h.trans hαd.symm), fun h => h ▸ hαd⟩
  have hvm_d : vm d = v e := by simp [vm]
  have hvm_e : vm e = v d := by simp [vm]
  have hvm_other : ∀ x, x ≠ d → x ≠ e → vm x = v x := fun x h1 h2 => by
    simp [vm, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hv_sym_ne_e : v.symm d ≠ e := fun h => hve_ne_d (by have h1 := congrArg v h; rw [Equiv.apply_symm_apply] at h1; exact h1.symm)
  have hv_sym_ne_d : v.symm e ≠ d := fun h => hvd_ne_e (by have h1 := congrArg v h; rw [Equiv.apply_symm_apply] at h1; exact h1.symm)
  have hvm_sym_d : vm.symm d = if v d = d then e else v.symm d := by
    split_ifs with h
    · apply vm.injective; simp [hvm_e, h]
    · apply vm.injective
      rw [Equiv.apply_symm_apply, hvm_other _ (fun h1 => h (by have h2 := congrArg v h1; rw [Equiv.apply_symm_apply] at h2; exact h2.symm)) hv_sym_ne_e]
      simp
  have hf_sym_d : f.symm d = v.symm e := by
    apply f.injective; simp [f, hαe]
  have hf_sym_e : f.symm e = v.symm d := by
    apply f.injective; simp [f, hαd]
  ext x
  change α₂ (v₂ x) = f₂ x
  by_cases hxd : x = d
  · rw [hxd]
    have hL : v₂ d = d := skip2_fixes_fst vm hde
    have hR : f₂ d = d := skip2_fixes_fst f hde
    rw [hL, hR]
    simp [α₂, hαe]
  · by_cases hxe : x = e
    · rw [hxe]
      have hL : v₂ e = e := skip2_fixes_snd vm d e
      have hR : f₂ e = e := skip2_fixes_snd f d e
      rw [hL, hR]
      simp [α₂, hαd]
    · have hv₂_ne_d : v₂ x ≠ d := fun h => hxd (v₂.injective (h.trans (skip2_fixes_fst vm hde).symm))
      have hv₂_ne_e : v₂ x ≠ e := fun h => hxe (v₂.injective (h.trans (skip2_fixes_snd vm d e).symm))
      have hα₂_eq : α₂ (v₂ x) = α (v₂ x) := by
        simp [α₂, Equiv.swap_apply_of_ne_of_ne hv₂_ne_d hv₂_ne_e]
      rw [hα₂_eq]
      by_cases hx_sd : x = v.symm d
      · have hvd_ne_d : v d ≠ d := fun h => hxd (by have h1 := congrArg v hx_sd; rw [Equiv.apply_symm_apply] at h1; exact v.injective (h1.trans h.symm))
        have hvm_sym_d' : vm.symm d = v.symm d := by simp [hvm_sym_d, hvd_ne_d]
        have hv₁_x : v₁ x = v e := by
          have hx_eq : x = vm.symm d := by rw [hx_sd, hvm_sym_d']
          rw [hx_eq]
          exact (skip1_symm_apply vm d).trans hvm_d
        have hv₂_x : v₂ x = if v e = e then v d else v e := by
          split_ifs with hve
          · have hv₁_sym_e : v₁.symm e = x := by
              apply v₁.injective
              rw [Equiv.apply_symm_apply, hv₁_x, hve]
            rw [← hv₁_sym_e]
            change skip1 v₁ e (v₁.symm e) = v d
            rw [skip1_symm_apply]
            have he_ne_vm_sym_d : e ≠ vm.symm d := by rw [hvm_sym_d']; exact hv_sym_ne_e.symm
            rw [skip1_of_ne vm hde.symm he_ne_vm_sym_d, hvm_e]
          · have hx_ne_v₁_sym_e : x ≠ v₁.symm e := fun h => hve (by have h1 := congrArg v₁ h; rw [Equiv.apply_symm_apply, hv₁_x] at h1; exact h1)
            exact (skip1_of_ne v₁ hxe hx_ne_v₁_sym_e).trans hv₁_x
        have hf₁_x : f₁ x = e := by
          have hx_ne_fsd : x ≠ f.symm d := by
            rw [hf_sym_d, hx_sd]
            exact fun h => hde (v.symm.injective h)
          rw [skip1_of_ne f hxd hx_ne_fsd]
          simp [f, hx_sd, hαd]
        have hf₁_sym_e : f₁.symm e = x := by
          apply f₁.injective; rw [Equiv.apply_symm_apply, hf₁_x]
        have hf₂_x : f₂ x = if v e = e then α (v d) else α (v e) := by
          rw [← hf₁_sym_e]
          change skip1 f₁ e (f₁.symm e) = _
          rw [skip1_symm_apply]
          split_ifs with hve
          · have he_eq_fsd : e = f.symm d := by
              rw [hf_sym_d]
              exact v.injective (by rw [Equiv.apply_symm_apply]; exact hve)
            change skip1 f d e = α (v d)
            rw [he_eq_fsd, skip1_symm_apply]
            simp [f]
          · have he_ne_fsd : e ≠ f.symm d := by
              rw [hf_sym_d]
              intro h
              have h1 := congrArg v h
              rw [Equiv.apply_symm_apply] at h1
              exact hve h1
            rw [skip1_of_ne f hde.symm he_ne_fsd]
            simp [f]
        rw [hv₂_x, hf₂_x]
        split_ifs <;> rfl
      · by_cases hx_se : x = v.symm e
        · have hve_ne_e : v e ≠ e := fun h => hxe (by have h1 := congrArg v hx_se; rw [Equiv.apply_symm_apply] at h1; exact v.injective (h1.trans h.symm))
          have hvm_x : vm x = v x := hvm_other x hxd hxe
          have hvx_e : v x = e := by rw [hx_se, Equiv.apply_symm_apply]
          have hvm_sym_d_ne_x : x ≠ vm.symm d := by
            rw [hvm_sym_d]
            split_ifs
            · exact hxe
            · exact hx_sd
          have hv₁_x : v₁ x = e := by rw [skip1_of_ne vm hxd hvm_sym_d_ne_x, hvm_x, hvx_e]
          have hv₁_sym_e : v₁.symm e = x := by apply v₁.injective; rw [Equiv.apply_symm_apply, hv₁_x]
          have hv₂_x : v₂ x = if v d = d then v e else v d := by
            rw [← hv₁_sym_e]
            change skip1 v₁ e (v₁.symm e) = _
            rw [skip1_symm_apply]
            split_ifs with hvd
            · have he_eq_vm_sym_d : e = vm.symm d := by simp [hvm_sym_d, hvd]
              change skip1 vm d e = v e
              nth_rw 1 [he_eq_vm_sym_d]
              rw [skip1_symm_apply, hvm_d]
            · have he_ne_vm_sym_d : e ≠ vm.symm d := by simp [hvm_sym_d, hvd, hv_sym_ne_e.symm]
              rw [skip1_of_ne vm hde.symm he_ne_vm_sym_d, hvm_e]
          have hf₁_x : f₁ x = α (v d) := by
            have hx_eq_fsd : x = f.symm d := by rw [hf_sym_d, hx_se]
            rw [hx_eq_fsd]
            change skip1 f d (f.symm d) = α (v d)
            rw [skip1_symm_apply]
            rfl
          have hf₂_x : f₂ x = if v d = d then α (v e) else α (v d) := by
            split_ifs with hvd
            · have hf₁_x' : f₁ x = e := by rw [hf₁_x, hvd, hαd]
              have hf₁_sym_e : f₁.symm e = x := by apply f₁.injective; rw [Equiv.apply_symm_apply, hf₁_x']
              rw [← hf₁_sym_e]
              change skip1 f₁ e (f₁.symm e) = α (v e)
              rw [skip1_symm_apply]
              have he_ne_fsd : e ≠ f.symm d := by
                rw [hf_sym_d]
                intro h
                have h1 := congrArg v h
                rw [Equiv.apply_symm_apply] at h1
                exact hve_ne_e h1
              rw [skip1_of_ne f hde.symm he_ne_fsd]
              rfl
            · have hx_ne_f₁_sym_e : x ≠ f₁.symm e := by
                intro h
                have hfxe : f₁ x = e := by have h1 := congrArg f₁ h; rw [Equiv.apply_symm_apply] at h1; exact h1
                rw [hf₁_x] at hfxe
                exact hvd (α.injective (hfxe.trans hαd.symm))
              rw [skip1_of_ne f₁ hxe hx_ne_f₁_sym_e, hf₁_x]
          rw [hv₂_x, hf₂_x]
          split_ifs <;> rfl
        · have hvx_ne_d : v x ≠ d := fun h => hx_sd (by have h1 := congrArg v.symm h; rw [Equiv.symm_apply_apply] at h1; exact h1)
          have hvx_ne_e : v x ≠ e := fun h => hx_se (by have h1 := congrArg v.symm h; rw [Equiv.symm_apply_apply] at h1; exact h1)
          have hvm_x : vm x = v x := hvm_other x hxd hxe
          have hx_ne_vm_sd : x ≠ vm.symm d := by
            rw [hvm_sym_d]
            split_ifs
            · exact hxe
            · exact hx_sd
          have hv₁_x : v₁ x = v x := by rw [skip1_of_ne vm hxd hx_ne_vm_sd, hvm_x]
          have hx_ne_v₁_se : x ≠ v₁.symm e := by
            intro h
            have h1 : v₁ x = e := by have h2 := congrArg v₁ h; rw [Equiv.apply_symm_apply] at h2; exact h2
            rw [hv₁_x] at h1
            exact hvx_ne_e h1
          have hv₂_x : v₂ x = v x := by rw [skip1_of_ne v₁ hxe hx_ne_v₁_se, hv₁_x]
          have hx_ne_fsd : x ≠ f.symm d := by rw [hf_sym_d]; exact hx_se
          have hf₁_x : f₁ x = α (v x) := by rw [skip1_of_ne f hxd hx_ne_fsd]; rfl
          have hx_ne_f₁_se : x ≠ f₁.symm e := by
            intro h
            have h1 : f₁ x = e := by have h2 := congrArg f₁ h; rw [Equiv.apply_symm_apply] at h2; exact h2
            rw [hf₁_x] at h1
            exact hvx_ne_d (α.injective (h1.trans hαd.symm))
          have hf₂_x : f₂ x = α (v x) := by rw [skip1_of_ne f₁ hxe hx_ne_f₁_se, hf₁_x]
          rw [hv₂_x, hf₂_x]

private lemma euler_bound_aux :
    ∀ n : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (α v : Equiv.Perm ι), Fintype.card ι = n →
      α * α = 1 → (∀ x, α x ≠ x) → MapConnected α v →
      2 * (numOrbits v : ℤ) - (Fintype.card ι : ℤ) + 2 * (numOrbits (α * v) : ℤ) ≤ 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ hne α v hcard hα2 hαne hconn
    by_cases hn2 : Fintype.card ι ≤ 2
    · obtain ⟨d⟩ := hne
      have hcard2 : Fintype.card ι = 2 := by
        have hsub : ({d, α d} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hc : ({d, α d} : Finset ι).card = 2 := Finset.card_pair (hαne d).symm
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, hc] at this
        omega
      have huniv : Finset.univ = ({d, α d} : Finset ι) := by
        refine Finset.eq_of_subset_of_card_le (fun x _ => ?_) (by
          rw [Finset.card_pair (hαne d).symm, Finset.card_univ, hcard2])
        by_contra hx
        have h3 : ({x, d, α d} : Finset ι).card = 3 := by
          rw [Finset.card_insert_of_notMem hx, Finset.card_pair (hαne d).symm]
        have := Finset.card_le_univ ({x, d, α d} : Finset ι)
        omega
      have hαd : α (α d) = d := by
        have := congrArg (fun f : Equiv.Perm ι => f d) hα2
        simpa using this
      have hvd_cases : v d = d ∨ v d = α d := by
        have : v d ∈ ({d, α d} : Finset ι) := huniv ▸ Finset.mem_univ _
        simpa using this
      rcases hvd_cases with hvd | hvd
      · have hvad : v (α d) = α d := by
          have hmem : v (α d) ∈ ({d, α d} : Finset ι) := huniv ▸ Finset.mem_univ _
          rcases (by simpa using hmem : v (α d) = d ∨ v (α d) = α d) with h | h
          · exact absurd (v.injective (h.trans hvd.symm)) (hαne d)
          · exact h
        have hv_eq : v = 1 := by
          ext x
          have : x ∈ ({d, α d} : Finset ι) := huniv ▸ Finset.mem_univ _
          rcases (by simpa using this : x = d ∨ x = α d) with rfl | rfl <;> simp [hvd, hvad]
        have horb_v : numOrbits v ≤ 2 := by
          rw [numOrbits_eq_card]
          calc (orbits v).card ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
          _ = 2 := by rw [Finset.card_univ, hcard2]
        have horb_av : numOrbits (α * v) = 1 := by
          rw [hv_eq, mul_one]
          have hall : orb α d = Finset.univ := by
            rw [huniv]
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              have : z ∈ ({d, α d} : Finset ι) := huniv ▸ Finset.mem_univ _
              simpa using this
            · intro hz
              rcases hz with hz | hz
              · rw [hz]; exact mem_orb_self α d
              · rw [hz]; exact (mem_orb_iff α d _).mpr ⟨1, by simp⟩
          have horbs : orbits α = {Finset.univ} := by
            ext S
            rw [orbits, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨x, _, rfl⟩
              have hx : x ∈ orb α d := hall ▸ Finset.mem_univ x
              rw [orb_eq_of_mem α hx, hall]
            · rintro rfl
              exact ⟨d, Finset.mem_univ d, hall⟩
          rw [numOrbits_eq_card, horbs, Finset.card_singleton]
        omega
      · have hvad : v (α d) = d := by
          have hmem : v (α d) ∈ ({d, α d} : Finset ι) := huniv ▸ Finset.mem_univ _
          rcases (by simpa using hmem : v (α d) = d ∨ v (α d) = α d) with h | h
          · exact h
          · exact absurd (v.injective (h.trans hvd.symm)) (hαne d)
        have hav_eq : α * v = 1 := by
          ext x
          have : x ∈ ({d, α d} : Finset ι) := huniv ▸ Finset.mem_univ _
          rcases (by simpa using this : x = d ∨ x = α d) with hx | hx
          · rw [hx]; simp [hvd, hαd]
          · rw [hx]; simp [hvad]
        have horb_v : numOrbits v = 1 := by
          have hall : orb v d = Finset.univ := by
            rw [huniv]
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              have : z ∈ ({d, α d} : Finset ι) := huniv ▸ Finset.mem_univ _
              simpa using this
            · intro hz
              rcases hz with hz | hz
              · rw [hz]; exact mem_orb_self v d
              · rw [hz]; exact (mem_orb_iff v d _).mpr ⟨1, by simp [hvd]⟩
          have horbs : orbits v = {Finset.univ} := by
            ext S
            rw [orbits, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨x, _, rfl⟩
              rw [orb_eq_of_mem v (hall ▸ Finset.mem_univ x), hall]
            · rintro rfl
              exact ⟨d, Finset.mem_univ d, hall⟩
          rw [numOrbits_eq_card, horbs, Finset.card_singleton]
        have horb_av : numOrbits (α * v) ≤ 2 := by
          rw [hav_eq, numOrbits_eq_card]
          calc (orbits (1 : Equiv.Perm ι)).card ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
          _ = 2 := by rw [Finset.card_univ, hcard2]
        omega
    · have hgt2 : 2 < Fintype.card ι := Nat.lt_of_not_le hn2
      by_cases hex : ∃ d : ι, α d ∉ orb v d
      · obtain ⟨d, hd_not⟩ := hex
        let e := α d
        have hde : d ≠ e := (hαne d).symm
        have hαd : α d = e := rfl
        have hαe : α e = d := by
          have := congrArg (fun f : Equiv.Perm ι => f d) hα2
          simpa [e] using this
        have hvd_ne_e : v d ≠ e := by
          intro h
          have : v d ∈ orb v d := apply_mem_orb v (mem_orb_self v d)
          rw [h] at this
          exact hd_not this
        have hve_ne_d : v e ≠ d := by
          intro h
          have : v e ∈ orb v e := apply_mem_orb v (mem_orb_self v e)
          rw [h] at this
          exact hd_not (orb_mem_comm this)
        let vm := v * Equiv.swap d e
        have hvm_orb_eq : orb vm d = orb v d ∪ orb v e := orb_mul_swap_disj v hd_not
        have hvm_d_ne : vm d ≠ d := by
          change v (Equiv.swap d e d) ≠ d
          rw [Equiv.swap_apply_left]
          exact hve_ne_d
        have hlarge : ∃ w₀ ∈ orb vm d, w₀ ≠ d ∧ w₀ ≠ e := by
          by_contra hnone
          push Not at hnone
          have hsub : orb vm d ⊆ {d, e} := by
            intro w hw
            by_cases hwd : w = d
            · rw [hwd]; exact Finset.mem_insert_self d {e}
            · simp [hnone w hw hwd]
          have hvd_in : v d ∈ orb vm d := hvm_orb_eq ▸ Finset.mem_union_left _ (apply_mem_orb v (mem_orb_self v d))
          have hve_in : v e ∈ orb vm d := hvm_orb_eq ▸ Finset.mem_union_right _ (apply_mem_orb v (mem_orb_self v e))
          have hcl_v : ∀ z ∈ ({d, e} : Finset ι), v z ∈ ({d, e} : Finset ι) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hz' | hz'
            · rw [hz']; exact hsub hvd_in
            · rw [Finset.mem_singleton] at hz'; rw [hz']; exact hsub hve_in
          have hcl_α : ∀ z ∈ ({d, e} : Finset ι), α z ∈ ({d, e} : Finset ι) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hz' | hz'
            · rw [hz']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
            · rw [Finset.mem_singleton] at hz'; rw [hz', hαe]; exact Finset.mem_insert_self d {e}
          have huniv_sub : ({d, e} : Finset ι) = Finset.univ :=
            mapConnected_inv hconn ⟨d, Finset.mem_insert_self d {e}⟩ hcl_α hcl_v
          have hc : (Finset.univ : Finset ι).card ≤ 2 := by
            rw [← huniv_sub]
            exact (Finset.card_pair hde).le
          rw [Finset.card_univ] at hc
          omega
        obtain ⟨w₀, hw₀_mem, hw₀_d, hw₀_e⟩ := hlarge
        have hnot_both_fixed : ¬ (v d = d ∧ v e = e) := by
          rintro ⟨hvd, hve⟩
          have hcl_v : ∀ z ∈ ({d, e} : Finset ι), v z ∈ ({d, e} : Finset ι) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hz' | hz'
            · rw [hz']; simp [hvd]
            · rw [Finset.mem_singleton] at hz'; rw [hz']; simp [hve]
          have hcl_α : ∀ z ∈ ({d, e} : Finset ι), α z ∈ ({d, e} : Finset ι) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hz' | hz'
            · rw [hz']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
            · rw [Finset.mem_singleton] at hz'; rw [hz', hαe]; exact Finset.mem_insert_self d {e}
          have huniv_sub : ({d, e} : Finset ι) = Finset.univ :=
            mapConnected_inv hconn ⟨d, Finset.mem_insert_self d {e}⟩ hcl_α hcl_v
          have hc : (Finset.univ : Finset ι).card ≤ 2 := by
            rw [← huniv_sub]; exact (Finset.card_pair hde).le
          rw [Finset.card_univ] at hc
          omega
        let v₁ := skip1 vm d
        let v₂ := skip1 v₁ e
        have hv₁_orb : orb v₁ (vm d) = (orb vm d).erase d := orb_skip1_of_ne vm hvm_d_ne
        have hv₁_e_ne : v₁ e ≠ e := by
          intro heq
          have he_in : e ∈ orb v₁ (vm d) := hv₁_orb ▸ Finset.mem_erase.mpr
            ⟨hde.symm, hvm_orb_eq ▸ Finset.mem_union_right _ (mem_orb_self v e)⟩
          have hw₀_in : w₀ ∈ orb v₁ (vm d) := hv₁_orb ▸ Finset.mem_erase.mpr ⟨hw₀_d, hw₀_mem⟩
          have hw₀_e_orb : w₀ ∈ orb v₁ e := (orb_eq_of_mem v₁ he_in).symm ▸ hw₀_in
          rw [mem_orb_iff] at hw₀_e_orb
          obtain ⟨m, hm⟩ := hw₀_e_orb
          have : ∀ k : ℕ, (v₁ ^ k) e = e := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, heq]
          exact hw₀_e (hm.symm.trans (this m))
        have hnv_m : numOrbits vm + 1 = numOrbits v := numOrbits_mul_swap_disj v hd_not
        have hnv_1 : numOrbits v₁ = numOrbits vm + 1 := numOrbits_skip1_of_ne vm hvm_d_ne
        have hnv_2 : numOrbits v₂ = numOrbits v₁ + 1 := numOrbits_skip1_of_ne v₁ hv₁_e_ne
        let α₂ := α * Equiv.swap d e
        have hv₂_d : v₂ d = d := skip2_fixes_fst vm hde
        have hv₂_e : v₂ e = e := skip2_fixes_snd vm d e
        have hα₂_d' : α₂ d = d := by simp [α₂, hαe]
        have hα₂_e' : α₂ e = e := by simp [α₂, hαd]
        have hα₂_other : ∀ x, x ≠ d → x ≠ e → α₂ x = α x := fun x h1 h2 => by
          simp [α₂, Equiv.swap_apply_of_ne_of_ne h1 h2]
        let ι' := {x : ι // x ≠ d ∧ x ≠ e}
        letI hne' : Nonempty ι' := ⟨⟨w₀, hw₀_d, hw₀_e⟩⟩
        let α' := restrictPerm α₂ hα₂_d' hα₂_e'
        let v' := restrictPerm v₂ hv₂_d hv₂_e
        have hcard' : Fintype.card ι' + 2 = Fintype.card ι := card_subtype_ne_pair hde
        have hα'2 : α' * α' = 1 := by
          ext x
          change α₂ (α₂ x.1) = x.1
          have hx_ne : α₂ x.1 ≠ d ∧ α₂ x.1 ≠ e :=
            ⟨fun h => x.2.1 (α₂.injective (h.trans hα₂_d'.symm)),
             fun h => x.2.2 (α₂.injective (h.trans hα₂_e'.symm))⟩
          rw [hα₂_other _ hx_ne.1 hx_ne.2, hα₂_other _ x.2.1 x.2.2]
          have := congrArg (fun f : Equiv.Perm ι => f x.1) hα2
          simpa using this
        have hα'ne : ∀ x : ι', α' x ≠ x := by
          intro x h
          have hx : α₂ x.1 = x.1 := congrArg Subtype.val h
          rw [hα₂_other _ x.2.1 x.2.2] at hx
          exact hαne x.1 hx
        have hconn' : MapConnected α' v' := by
          intro x y
          letI : DecidablePred (fun z : ι' => ∃ xs : List Bool,
            xs.foldl (fun u b => stepMap α' v' b u) x = z) := Classical.decPred _
          let C : Finset ι' := Finset.univ.filter (fun z => ∃ xs : List Bool,
            xs.foldl (fun u b => stepMap α' v' b u) x = z)
          have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], rfl⟩
          have hC_α : ∀ z ∈ C, α' z ∈ C := by
            intro z hz
            obtain ⟨xs, rfl⟩ := (Finset.mem_filter.mp hz).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, xs ++ [true], by simp [stepMap]⟩
          have hC_v : ∀ z ∈ C, v' z ∈ C := by
            intro z hz
            obtain ⟨xs, rfl⟩ := (Finset.mem_filter.mp hz).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, xs ++ [false], by simp [stepMap]⟩
          let S : Finset ι := C.image Subtype.val
          let O : Finset ι := (orb vm d).erase d |>.erase e
          have hO_sub : ∀ z ∈ O, z ≠ d ∧ z ≠ e := fun z hz =>
            ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩
          have hO_eq : orb v₂ w₀ = O := by
            have h2 : orb v₂ (v₁ e) = (orb v₁ e).erase e := orb_skip1_of_ne v₁ hv₁_e_ne
            have he_in_v₁ : e ∈ orb v₁ (vm d) := hv₁_orb ▸ Finset.mem_erase.mpr
              ⟨hde.symm, hvm_orb_eq ▸ Finset.mem_union_right _ (mem_orb_self v e)⟩
            have hv₁_e_eq : orb v₁ e = (orb vm d).erase d :=
              (orb_eq_of_mem v₁ he_in_v₁).trans hv₁_orb
            have hw₀_in2 : w₀ ∈ orb v₂ (v₁ e) := by
              rw [h2, hv₁_e_eq]
              exact Finset.mem_erase.mpr ⟨hw₀_e, Finset.mem_erase.mpr ⟨hw₀_d, hw₀_mem⟩⟩
            have horb_v₂e : orb v₂ (v₁ e) = O := by dsimp [O]; rw [h2, hv₁_e_eq]
            exact (orb_eq_of_mem v₂ hw₀_in2).trans horb_v₂e
          have hS_full : ∀ z ∈ S, z ∈ O → ∀ u ∈ O, u ∈ S := by
            intro z hzS hzO u huO
            have hzd := (hO_sub z hzO).1
            have hze := (hO_sub z hzO).2
            have hud := (hO_sub u huO).1
            have hue := (hO_sub u huO).2
            have hu_orb : ⟨u, hud, hue⟩ ∈ orb v' ⟨z, hzd, hze⟩ := by
              have hz_v₂ : u ∈ orb v₂ z := by
                rw [← hO_eq] at hzO huO
                rw [orb_eq_of_mem v₂ hzO]
                exact huO
              rw [mem_orb_iff] at hz_v₂ ⊢
              obtain ⟨m, hm⟩ := hz_v₂
              have hm_val : ((v' ^ m) ⟨z, hzd, hze⟩).1 = (v₂ ^ m) z := by
                clear hm
                induction m with
                | zero => rfl
                | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg v₂ ihm
              exact ⟨m, Subtype.ext (hm_val.trans hm)⟩
            rw [mem_orb_iff] at hu_orb
            obtain ⟨m, hm⟩ := hu_orb
            rcases Finset.mem_image.mp hzS with ⟨z', hz'C, hz'eq⟩
            have hz'_eq : z' = ⟨z, hzd, hze⟩ := Subtype.ext hz'eq
            have hmemC : ∀ k : ℕ, (v' ^ k) z' ∈ C := by
              intro k
              induction k with
              | zero => exact hz'C
              | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply]; exact hC_v _ ihk
            have huC : ⟨u, hud, hue⟩ ∈ C := by
              have hm' := hmemC m
              rw [hz'_eq, hm] at hm'
              exact hm'
            exact Finset.mem_image_of_mem _ huC
          by_cases hexO : ∃ z ∈ O, z ∈ S
          · obtain ⟨z₀, hz₀O, hz₀S⟩ := hexO
            let Sfull := S ∪ {d, e}
            have hO_in_Sfull : ∀ u ∈ O, u ∈ Sfull := fun u hu =>
              Finset.mem_union_left _ (hS_full z₀ hz₀S hz₀O u hu)
            have hcl_v : ∀ z ∈ Sfull, v z ∈ Sfull := by
              intro z hz
              by_cases hzd : z = d
              · rw [hzd]
                by_cases hvd_e : v d = d
                · rw [hvd_e]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                · have hv_mem : v d ∈ orb vm d := hvm_orb_eq ▸ Finset.mem_union_left _ (apply_mem_orb v (mem_orb_self v d))
                  have hvO : v d ∈ O := Finset.mem_erase.mpr ⟨hvd_ne_e, Finset.mem_erase.mpr ⟨hvd_e, hv_mem⟩⟩
                  exact hO_in_Sfull _ hvO
              · by_cases hze : z = e
                · rw [hze]
                  by_cases hve_e : v e = e
                  · rw [hve_e]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                  · have hv_mem : v e ∈ orb vm d := hvm_orb_eq ▸ Finset.mem_union_right _ (apply_mem_orb v (mem_orb_self v e))
                    have hvO : v e ∈ O := Finset.mem_erase.mpr ⟨hve_e, Finset.mem_erase.mpr ⟨hve_ne_d, hv_mem⟩⟩
                    exact hO_in_Sfull _ hvO
                · have hzS : z ∈ S := by
                    rcases Finset.mem_union.mp hz with h | h
                    · exact h
                    · simp [hzd, hze] at h
                  rcases Finset.mem_image.mp hzS with ⟨z', hz'C, rfl⟩
                  by_cases hvz_d : v z'.1 = d
                  · rw [hvz_d]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                  · by_cases hvz_e : v z'.1 = e
                    · rw [hvz_e]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                    · have hv₂_eq : v₂ z'.1 = v z'.1 := by
                        have h1 : z'.1 ≠ vm.symm d := by
                          intro h
                          have := congrArg vm h
                          rw [Equiv.apply_symm_apply] at this
                          have hvmz : vm z'.1 = v z'.1 := by simp [vm, Equiv.swap_apply_of_ne_of_ne z'.2.1 z'.2.2]
                          exact hvz_d (hvmz.symm.trans this)
                        have h2 : z'.1 ≠ v₁.symm e := by
                          intro h
                          have := congrArg v₁ h
                          rw [Equiv.apply_symm_apply, skip1_of_ne vm z'.2.1 h1] at this
                          have hvmz : vm z'.1 = v z'.1 := by simp [vm, Equiv.swap_apply_of_ne_of_ne z'.2.1 z'.2.2]
                          exact hvz_e (hvmz.symm.trans this)
                        rw [skip1_of_ne v₁ z'.2.2 h2, skip1_of_ne vm z'.2.1 h1]
                        simp [vm, Equiv.swap_apply_of_ne_of_ne z'.2.1 z'.2.2]
                      have hv'C := hC_v z' hz'C
                      change v' z' ∈ C at hv'C
                      have hv_memS : v z'.1 ∈ S := by
                        rw [← hv₂_eq]
                        exact Finset.mem_image.mpr ⟨v' z', hv'C, rfl⟩
                      exact Finset.mem_union_left _ hv_memS
            have hcl_α : ∀ z ∈ Sfull, α z ∈ Sfull := by
              intro z hz
              by_cases hzd : z = d
              · rw [hzd, hαd]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · by_cases hze : z = e
                · rw [hze, hαe]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                · have hzS : z ∈ S := by
                    rcases Finset.mem_union.mp hz with h | h
                    · exact h
                    · simp [hzd, hze] at h
                  rcases Finset.mem_image.mp hzS with ⟨z', hz'C, rfl⟩
                  have hα'C := hC_α z' hz'C
                  have hα_eq : α z'.1 = (α' z').1 := (hα₂_other z'.1 z'.2.1 z'.2.2).symm
                  rw [hα_eq]
                  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hα'C)
            have huniv : Sfull = Finset.univ :=
              mapConnected_inv hconn ⟨x.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxC)⟩ hcl_α hcl_v
            have hy_mem : y.1 ∈ Sfull := huniv ▸ Finset.mem_univ y.1
            have hyS : y.1 ∈ S := by
              rcases Finset.mem_union.mp hy_mem with h | h
              · exact h
              · simp [y.2.1, y.2.2] at h
            rcases Finset.mem_image.mp hyS with ⟨y', hy'C, hy'eq⟩
            have hy'_eq : y' = y := Subtype.ext hy'eq
            subst hy'_eq
            exact (Finset.mem_filter.mp hy'C).2
          · push Not at hexO
            have hcl_v : ∀ z ∈ S, v z ∈ S := by
              intro z hz
              rcases Finset.mem_image.mp hz with ⟨z', hz'C, rfl⟩
              have hz_not_orb : z'.1 ∉ orb vm d := by
                intro hmem
                exact hexO z'.1 (Finset.mem_erase.mpr ⟨z'.2.2, Finset.mem_erase.mpr ⟨z'.2.1, hmem⟩⟩) hz
              have hvz_ne_d : v z'.1 ≠ d := by
                intro h
                apply hz_not_orb
                have hmem : z'.1 ∈ orb v d := (mem_orb_iff v d _).mpr (perm_symm v ⟨1, by simp [h]⟩)
                exact hvm_orb_eq ▸ Finset.mem_union_left _ hmem
              have hvz_ne_e : v z'.1 ≠ e := by
                intro h
                apply hz_not_orb
                have hmem : z'.1 ∈ orb v e := (mem_orb_iff v e _).mpr (perm_symm v ⟨1, by simp [h]⟩)
                exact hvm_orb_eq ▸ Finset.mem_union_right _ hmem
              have hv₂_eq : v₂ z'.1 = v z'.1 := by
                have h1 : z'.1 ≠ vm.symm d := by
                  intro h
                  apply hvz_ne_d
                  have := congrArg vm h
                  rw [Equiv.apply_symm_apply] at this
                  simpa [vm, Equiv.swap_apply_of_ne_of_ne z'.2.1 z'.2.2] using this
                have h2 : z'.1 ≠ v₁.symm e := by
                  intro h
                  apply hvz_ne_e
                  have := congrArg v₁ h
                  rw [Equiv.apply_symm_apply, skip1_of_ne vm z'.2.1 h1] at this
                  simpa [vm, Equiv.swap_apply_of_ne_of_ne z'.2.1 z'.2.2] using this
                rw [skip1_of_ne v₁ z'.2.2 h2, skip1_of_ne vm z'.2.1 h1]
                simp [vm, Equiv.swap_apply_of_ne_of_ne z'.2.1 z'.2.2]
              rw [← hv₂_eq]
              exact Finset.mem_image_of_mem _ (hC_v z' hz'C)
            have hcl_α : ∀ z ∈ S, α z ∈ S := by
              intro z hz
              rcases Finset.mem_image.mp hz with ⟨z', hz'C, rfl⟩
              rw [← hα₂_other z'.1 z'.2.1 z'.2.2]
              exact Finset.mem_image_of_mem _ (hC_α z' hz'C)
            have huniv : S = Finset.univ :=
              mapConnected_inv hconn ⟨x.1, Finset.mem_image_of_mem _ hxC⟩ hcl_α hcl_v
            have hyS : y.1 ∈ S := huniv ▸ Finset.mem_univ y.1
            rcases Finset.mem_image.mp hyS with ⟨y', hy'C, hy'eq⟩
            have hy'_eq : y' = y := Subtype.ext hy'eq
            subst hy'_eq
            exact (Finset.mem_filter.mp hy'C).2
        have hih := ih (Fintype.card ι') (by omega) α' v' rfl hα'2 hα'ne hconn'
        have horb_v' : numOrbits v' + 1 = numOrbits v := by
          have hres := numOrbits_restrict v₂ hde hv₂_d hv₂_e
          change numOrbits v₂ = numOrbits v' + 2 at hres
          omega
        have hskip_av : numOrbits (skip2 (α * v) d e) = numOrbits (α * v) + 2 := by
          let f := α * v
          have hfd : f d ≠ d := by
            intro h
            have h1 : v d = e := α.injective (by simpa [f, hαe] using h)
            exact hvd_ne_e h1
          have hfe_ne_e : skip1 f d e ≠ e := by
            intro h
            by_cases hes : e = f.symm d
            · nth_rw 1 [hes] at h
              rw [skip1_symm_apply] at h
              have hvd : v d = d := α.injective (by simpa [f, hαd] using h)
              have hve : v e = e := by
                have he' : f e = d := by
                  have h1 := congrArg f hes
                  rw [Equiv.apply_symm_apply] at h1
                  exact h1
                exact α.injective (by simpa [f, hαe] using he')
              exact hnot_both_fixed ⟨hvd, hve⟩
            · rw [skip1_of_ne f hde.symm hes] at h
              have hve : v e = d := α.injective (by simpa [f, hαd] using h)
              exact hve_ne_d hve
          rw [skip2, numOrbits_skip1_of_ne _ hfe_ne_e, numOrbits_skip1_of_ne _ hfd]
        have hcomm : α₂ * v₂ = skip2 (α * v) d e :=
          case1_comm_identity α v hde hαd hαe hvd_ne_e hve_ne_d
        have horb_av' : numOrbits (α' * v') = numOrbits (α * v) := by
          have hm : α' * v' = restrictPerm (α₂ * v₂) (by simp [hα₂_d', hv₂_d]) (by simp [hα₂_e', hv₂_e]) :=
            (restrictPerm_mul α₂ v₂ hα₂_d' hα₂_e' hv₂_d hv₂_e).symm
          have hres := numOrbits_restrict (α₂ * v₂) hde (by simp [hα₂_d', hv₂_d]) (by simp [hα₂_e', hv₂_e])
          rw [← hm, hcomm, hskip_av] at hres
          omega
        have hcard_z : (Fintype.card ι' : ℤ) + 2 = (Fintype.card ι : ℤ) := by exact_mod_cast hcard'
        have horb_vz : (numOrbits v' : ℤ) + 1 = (numOrbits v : ℤ) := by exact_mod_cast horb_v'
        have horb_avz : (numOrbits (α' * v') : ℤ) = (numOrbits (α * v) : ℤ) := by exact_mod_cast horb_av'
        change 2 * (numOrbits v' : ℤ) - (Fintype.card {x : ι // x ≠ d ∧ x ≠ e} : ℤ) + 2 * (numOrbits (α' * v') : ℤ) ≤ 4 at hih
        change 2 * (numOrbits v' : ℤ) - (Fintype.card ι' : ℤ) + 2 * (numOrbits (α' * v') : ℤ) ≤ 4 at hih
        omega
      · push Not at hex
        obtain ⟨d⟩ := hne
        let e := α d
        have hde : d ≠ e := (hαne d).symm
        have hαd : α d = e := rfl
        have hαe : α e = d := by
          have := congrArg (fun f : Equiv.Perm ι => f d) hα2
          simpa [e] using this
        have hcl_v : ∀ z ∈ orb v d, v z ∈ orb v d := fun z hz => apply_mem_orb v hz
        have hcl_α : ∀ z ∈ orb v d, α z ∈ orb v d := fun z hz =>
          (orb_eq_of_mem v hz) ▸ hex z
        have huniv_orb : orb v d = Finset.univ :=
          mapConnected_inv hconn ⟨d, mem_orb_self v d⟩ hcl_α hcl_v
        have hnv : numOrbits v = 1 := by
          have horbs : orbits v = {Finset.univ} := by
            ext S
            rw [orbits, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨x, _, rfl⟩
              rw [orb_eq_of_mem v (huniv_orb ▸ Finset.mem_univ x), huniv_orb]
            · rintro rfl
              exact ⟨d, Finset.mem_univ d, huniv_orb⟩
          rw [numOrbits_eq_card, horbs, Finset.card_singleton]
        have hvd_ne : v d ≠ d := by
          intro h
          have hpow : ∀ m : ℕ, (v ^ m) d = d := by
            intro m; induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
          have hsing : orb v d = {d} := by
            ext z
            rw [mem_orb_iff, Finset.mem_singleton]
            exact ⟨fun ⟨m, hm⟩ => hm.symm.trans (hpow m), fun h1 => ⟨0, h1.symm⟩⟩
          have hc : (Finset.univ : Finset ι).card = 1 := by
            rw [← huniv_orb, hsing, Finset.card_singleton]
          rw [Finset.card_univ] at hc
          omega
        let v₁ := skip1 v d
        have hv₁_orb : orb v₁ (v d) = (Finset.univ : Finset ι).erase d := by
          rw [orb_skip1_of_ne v hvd_ne, huniv_orb]
        have he_in_v₁ : e ∈ orb v₁ (v d) := by
          rw [hv₁_orb]
          exact Finset.mem_erase.mpr ⟨hde.symm, Finset.mem_univ e⟩
        have hv₁_e_ne : v₁ e ≠ e := by
          intro heq
          have hpow : ∀ m : ℕ, (v₁ ^ m) e = e := by
            intro m; induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, heq]
          have hsing : orb v₁ e = {e} := by
            ext z
            rw [mem_orb_iff, Finset.mem_singleton]
            exact ⟨fun ⟨m, hm⟩ => hm.symm.trans (hpow m), fun h1 => ⟨0, h1.symm⟩⟩
          have h2 : (Finset.univ : Finset ι).erase d = {e} := by
            rw [← hv₁_orb, ← orb_eq_of_mem v₁ he_in_v₁, hsing]
          have hc : ((Finset.univ : Finset ι).erase d).card = 1 := by rw [h2, Finset.card_singleton]
          rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ] at hc
          omega
        let v₂ := skip1 v₁ e
        have hv₂_d : v₂ d = d := skip2_fixes_fst v hde
        have hv₂_e : v₂ e = e := skip2_fixes_snd v d e
        let ι' := {x : ι // x ≠ d ∧ x ≠ e}
        have hex_w : ∃ w₀ : ι, w₀ ≠ d ∧ w₀ ≠ e := by
          by_contra hnone
          push Not at hnone
          have hsub : (Finset.univ : Finset ι) ⊆ {d, e} := by
            intro w _
            by_cases hwd : w = d
            · rw [hwd]; exact Finset.mem_insert_self d {e}
            · simp [hnone w hwd]
          have := Finset.card_le_card hsub
          rw [Finset.card_univ, Finset.card_pair hde] at this
          omega
        obtain ⟨w₀, hw₀_d, hw₀_e⟩ := hex_w
        letI hne' : Nonempty ι' := ⟨⟨w₀, hw₀_d, hw₀_e⟩⟩
        let α₂ := α * Equiv.swap d e
        have hα₂_d' : α₂ d = d := by simp [α₂, hαe]
        have hα₂_e' : α₂ e = e := by simp [α₂, hαd]
        have hα₂_other : ∀ x, x ≠ d → x ≠ e → α₂ x = α x := fun x h1 h2 => by
          simp [α₂, Equiv.swap_apply_of_ne_of_ne h1 h2]
        let α' := restrictPerm α₂ hα₂_d' hα₂_e'
        let v' := restrictPerm v₂ hv₂_d hv₂_e
        have hcard' : Fintype.card ι' + 2 = Fintype.card ι := card_subtype_ne_pair hde
        have hα'2 : α' * α' = 1 := by
          ext x
          change α₂ (α₂ x.1) = x.1
          have hx_ne : α₂ x.1 ≠ d ∧ α₂ x.1 ≠ e :=
            ⟨fun h => x.2.1 (α₂.injective (h.trans hα₂_d'.symm)),
             fun h => x.2.2 (α₂.injective (h.trans hα₂_e'.symm))⟩
          rw [hα₂_other _ hx_ne.1 hx_ne.2, hα₂_other _ x.2.1 x.2.2]
          have := congrArg (fun f : Equiv.Perm ι => f x.1) hα2
          simpa using this
        have hα'ne : ∀ x : ι', α' x ≠ x := by
          intro x h
          have hx : α₂ x.1 = x.1 := congrArg Subtype.val h
          rw [hα₂_other _ x.2.1 x.2.2] at hx
          exact hαne x.1 hx
        have hv₂_orb : orb v₂ (v₁ e) = ((Finset.univ : Finset ι).erase d).erase e := by
          rw [orb_skip1_of_ne v₁ hv₁_e_ne, orb_eq_of_mem v₁ he_in_v₁, hv₁_orb]
        have hconn' : MapConnected α' v' := by
          intro x y
          have hx_in : x.1 ∈ orb v₂ (v₁ e) := by
            rw [hv₂_orb]
            exact Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩
          have hy_in : y.1 ∈ orb v₂ (v₁ e) := by
            rw [hv₂_orb]
            exact Finset.mem_erase.mpr ⟨y.2.2, Finset.mem_erase.mpr ⟨y.2.1, Finset.mem_univ _⟩⟩
          have hy_x : y.1 ∈ orb v₂ x.1 := (orb_eq_of_mem v₂ hx_in).symm ▸ hy_in
          rw [mem_orb_iff] at hy_x
          obtain ⟨m, hm⟩ := hy_x
          refine ⟨List.replicate m false, ?_⟩
          have hpow : ∀ (k : ℕ) (x : ι'), ((List.replicate k false).foldl (fun z b => stepMap α' v' b z) x).1 = (v₂ ^ k) x.1 := by
            intro k x
            induction k generalizing x with
            | zero => rfl
            | succ k ihk =>
              rw [List.replicate_succ, List.foldl_cons]
              change ((List.replicate k false).foldl (fun z b => stepMap α' v' b z) (v' x)).1 = (v₂ ^ (k + 1)) x.1
              rw [ihk (v' x), pow_succ, Equiv.Perm.mul_apply]
              rfl
          exact Subtype.ext ((hpow m x).trans hm)
        have hih := ih (Fintype.card ι') (by omega) α' v' rfl hα'2 hα'ne hconn'
        have hnv_1 : numOrbits v₁ = numOrbits v + 1 := numOrbits_skip1_of_ne v hvd_ne
        have hnv_2 : numOrbits v₂ = numOrbits v₁ + 1 := numOrbits_skip1_of_ne v₁ hv₁_e_ne
        have hnv' : numOrbits v' = 1 := by
          have hres := numOrbits_restrict v₂ hde hv₂_d hv₂_e
          change numOrbits v₂ = numOrbits v' + 2 at hres
          omega
        have hswap_v₂ : Equiv.swap d e * v₂ = v₂ * Equiv.swap d e := by
          ext x
          by_cases hxd : x = d
          · rw [hxd]; simp [hv₂_d, hv₂_e]
          · by_cases hxe : x = e
            · rw [hxe]; simp [hv₂_d, hv₂_e]
            · have hv₂x_ne_d : v₂ x ≠ d := fun h => hxd (v₂.injective (h.trans hv₂_d.symm))
              have hv₂x_ne_e : v₂ x ≠ e := fun h => hxe (v₂.injective (h.trans hv₂_e.symm))
              simp [Equiv.swap_apply_of_ne_of_ne hxd hxe, Equiv.swap_apply_of_ne_of_ne hv₂x_ne_d hv₂x_ne_e]
        have hαv₂_eq : α₂ * v₂ = (α * v₂) * Equiv.swap d e := by
          calc α₂ * v₂ = α * (Equiv.swap d e * v₂) := by simp [α₂, mul_assoc]
          _ = α * (v₂ * Equiv.swap d e) := by rw [hswap_v₂]
          _ = (α * v₂) * Equiv.swap d e := by rw [mul_assoc]
        have hαv₂_orb_d : e ∉ orb (α₂ * v₂) d := by
          have hpow : ∀ m : ℕ, ((α₂ * v₂) ^ m) d = d := by
            intro m; induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; change α₂ (v₂ d) = d; rw [hv₂_d, hα₂_d']
          have : orb (α₂ * v₂) d = {d} := by
            ext z
            rw [mem_orb_iff, Finset.mem_singleton]
            exact ⟨fun ⟨m, hm⟩ => hm.symm.trans (hpow m), fun h1 => ⟨0, h1.symm⟩⟩
          rw [this, Finset.mem_singleton]
          exact hde.symm
        have hmul_back : (α₂ * v₂) * Equiv.swap d e = α * v₂ := by
          rw [hαv₂_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
        have hord_αv₂ : numOrbits (α * v₂) + 1 = numOrbits (α₂ * v₂) := by
          rw [← hmul_back]
          exact numOrbits_mul_swap_disj (α₂ * v₂) hαv₂_orb_d
        have hres_αv₂ : numOrbits (α₂ * v₂) = numOrbits (α' * v') + 2 := by
          have hm : α' * v' = restrictPerm (α₂ * v₂) (by simp [hα₂_d', hv₂_d]) (by simp [hα₂_e', hv₂_e]) :=
            (restrictPerm_mul α₂ v₂ hα₂_d' hα₂_e' hv₂_d hv₂_e).symm
          rw [hm]
          exact numOrbits_restrict (α₂ * v₂) hde (by simp [hα₂_d', hv₂_d]) (by simp [hα₂_e', hv₂_e])
        have hv_decomp : v = (v₂ * Equiv.swap e (v₁.symm e)) * Equiv.swap d (v.symm d) := by
          dsimp [v₂, v₁, skip1]
          simp only [mul_assoc, Equiv.swap_mul_self, mul_one]
        have hαv_decomp : α * v = ((α * v₂) * Equiv.swap e (v₁.symm e)) * Equiv.swap d (v.symm d) := by
          nth_rw 1 [hv_decomp]
          simp only [mul_assoc]
        have horb_e_αv₂ : orb (α * v₂) e = {d, e} := by
          ext z
          rw [mem_orb_iff]
          constructor
          · rintro ⟨m, rfl⟩
            induction m with
            | zero => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              rcases Finset.mem_insert.mp ih with h | h
              · rw [h]; change α (v₂ d) ∈ ({d, e} : Finset ι); rw [hv₂_d, hαd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rw [Finset.mem_singleton] at h; rw [h]; change α (v₂ e) ∈ ({d, e} : Finset ι); rw [hv₂_e, hαe]; exact Finset.mem_insert_self _ _
          · intro hz
            rcases Finset.mem_insert.mp hz with h | h
            · rw [h]; exact ⟨1, by simp [hv₂_e, hαe]⟩
            · rw [Finset.mem_singleton] at h; rw [h]; exact ⟨0, rfl⟩
        have hv₁_sym_not : v₁.symm e ∉ orb (α * v₂) e := by
          rw [horb_e_αv₂]
          intro hm
          rcases Finset.mem_insert.mp hm with h | h
          · have h1 := congrArg v₁ h
            rw [Equiv.apply_symm_apply, skip1_self v d] at h1
            exact hde h1.symm
          · rw [Finset.mem_singleton] at h
            have h1 := congrArg v₁ h
            rw [Equiv.apply_symm_apply] at h1
            exact hv₁_e_ne h1.symm
        have hstep1 : numOrbits ((α * v₂) * Equiv.swap e (v₁.symm e)) + 1 = numOrbits (α * v₂) :=
          numOrbits_mul_swap_disj (α * v₂) hv₁_sym_not
        have hstep2 : numOrbits (α * v) ≤ numOrbits ((α * v₂) * Equiv.swap e (v₁.symm e)) + 1 := by
          rw [hαv_decomp]
          exact numOrbits_mul_swap_le _ _ _
        have hcard_z : (Fintype.card ι' : ℤ) + 2 = (Fintype.card ι : ℤ) := by exact_mod_cast hcard'
        have hnv1_z : (numOrbits v₁ : ℤ) = (numOrbits v : ℤ) + 1 := by exact_mod_cast hnv_1
        have hnv2_z : (numOrbits v₂ : ℤ) = (numOrbits v₁ : ℤ) + 1 := by exact_mod_cast hnv_2
        have hnv'_z : (numOrbits v' : ℤ) = 1 := by exact_mod_cast hnv'
        have hord_αv₂_z : (numOrbits (α * v₂) : ℤ) + 1 = (numOrbits (α₂ * v₂) : ℤ) := by exact_mod_cast hord_αv₂
        have hres_αv₂_z : (numOrbits (α₂ * v₂) : ℤ) = (numOrbits (α' * v') : ℤ) + 2 := by exact_mod_cast hres_αv₂
        have hstep1_z : (numOrbits ((α * v₂) * Equiv.swap e (v₁.symm e)) : ℤ) + 1 = (numOrbits (α * v₂) : ℤ) := by exact_mod_cast hstep1
        have hstep2_z : (numOrbits (α * v) : ℤ) ≤ (numOrbits ((α * v₂) * Equiv.swap e (v₁.symm e)) : ℤ) + 1 := by exact_mod_cast hstep2
        change 2 * (numOrbits v' : ℤ) - (Fintype.card {x : ι // x ≠ d ∧ x ≠ e} : ℤ) + 2 * (numOrbits (α' * v') : ℤ) ≤ 4 at hih
        change 2 * (numOrbits v' : ℤ) - (Fintype.card ι' : ℤ) + 2 * (numOrbits (α' * v') : ℤ) ≤ 4 at hih
        omega

private lemma numOrbits_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    numOrbits σ.symm = numOrbits σ := by
  have horb : ∀ x : ι, orb σ.symm x = orb σ x := by
    intro x
    ext y
    rw [mem_orb_iff, mem_orb_iff]
    constructor
    · rintro ⟨m, rfl⟩
      refine perm_symm σ ?_
      refine ⟨m, ?_⟩
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ σ m, Equiv.Perm.mul_apply, pow_succ' σ.symm m, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
        exact ih
    · rintro ⟨m, rfl⟩
      refine perm_symm σ.symm ?_
      refine ⟨m, ?_⟩
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ σ.symm m, Equiv.Perm.mul_apply, pow_succ' σ m, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
        exact ih
  unfold numOrbits orbits
  congr 1
  ext S
  simp [horb]

private lemma pair_numOrbits_eq {D : ℕ} {W B : Type} [Fintype W] [DecidableEq W]
    (G : Audit.A1674.ColoredGraph D W B) (c₁ c₂ : Fin (D + 1)) :
    ∑ p ∈ Finset.Icc 1 (Fintype.card W), Audit.A1674.faceCountLenPair G c₁ c₂ p =
      numOrbits ((G.edge c₁).trans (G.edge c₂).symm) := by
  let σ : Equiv.Perm W := (G.edge c₁).trans (G.edge c₂).symm
  have hface_iff : ∀ S : Finset W, S ∈ orbits σ ↔
      ∃ p ∈ Finset.Icc 1 (Fintype.card W), Audit.A1674.isBicoloredFace G c₁ c₂ p S := by
    intro S
    constructor
    · intro hS
      rw [orbits, Finset.mem_image] at hS
      rcases hS with ⟨w, _, rfl⟩
      refine ⟨(orb σ w).card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨w, mem_orb_self σ w⟩,
        Finset.card_le_univ _⟩, ⟨w, mem_orb_self σ w⟩, rfl, ?_, ?_⟩
      · intro u hu; exact apply_mem_orb σ hu
      · intro u hu v hv
        rw [mem_orb_iff] at hu hv
        exact perm_trans σ (perm_symm σ hu) hv
    · rintro ⟨p, _, ⟨w, hw⟩, _, hclosed, htrans⟩
      have hSw : S = orb σ w := by
        ext x
        rw [mem_orb_iff]
        constructor
        · intro hx; exact htrans w hw x hx
        · rintro ⟨m, rfl⟩
          induction m with
          | zero => exact hw
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih
      rw [hSw]
      exact orb_mem_orbits σ w
  have hterm : ∀ p ∈ Finset.Icc 1 (Fintype.card W),
      Audit.A1674.faceCountLenPair G c₁ c₂ p = (orbits σ |>.filter (fun S => S.card = p)).card := by
    intro p hp
    unfold Audit.A1674.faceCountLenPair
    haveI : Fintype {S : Finset W | Audit.A1674.isBicoloredFace G c₁ c₂ p S} := Fintype.ofFinite _
    have hfin : Fintype.card {S : Finset W | Audit.A1674.isBicoloredFace G c₁ c₂ p S} =
        (orbits σ |>.filter (fun S => S.card = p)).card := by
      rw [← Fintype.card_coe (orbits σ |>.filter (fun S => S.card = p))]
      refine Fintype.card_congr
        { toFun := fun S => ⟨S.1, Finset.mem_filter.mpr ⟨(hface_iff S.1).mpr ⟨p, hp, S.2⟩, S.2.2.1⟩⟩
          invFun := fun S => ⟨S.1, by
            have h := Finset.mem_filter.mp S.2
            obtain ⟨_, _, hne, _, hcl, htr⟩ := (hface_iff S.1).mp h.1
            exact ⟨hne, h.2, hcl, htr⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_eq_fintype_card, hfin]
  have hfib : ∑ p ∈ Finset.Icc 1 (Fintype.card W),
      (orbits σ |>.filter (fun S => S.card = p)).card = (orbits σ).card := by
    have h1 : ∀ p, (orbits σ |>.filter (fun S => S.card = p)).card =
        ∑ S ∈ orbits σ with S.card = p, 1 := fun p => by rw [Finset.card_eq_sum_ones]
    simp_rw [h1]
    have hmaps : ∀ S ∈ orbits σ, S.card ∈ Finset.Icc 1 (Fintype.card W) := by
      intro S hS
      obtain ⟨p, hp, _, rfl, _, _⟩ := (hface_iff S).mp hS
      exact hp
    rw [Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_const, smul_eq_mul, mul_one]
  exact (Finset.sum_congr rfl hterm).trans (hfib.trans (numOrbits_eq_card σ).symm)

theorem solution : Audit.A1674.claim_2 := by
  intro D hD W B _ _ _ _ hw G
  have h01 : (0 : Fin (D + 1)) ≠ 1 := by
    intro h
    have h1 := congrArg Fin.val h
    change 0 = 1 % (D + 1) at h1
    rw [Nat.mod_eq_of_lt (by omega : 1 < D + 1)] at h1
    omega
  let cycle : Equiv.Perm (Fin (D + 1)) :=
    ⟨fun c => c + 1, fun c => c - 1, fun c => add_sub_cancel_right c 1, fun c => sub_add_cancel c 1⟩
  let next (π : Equiv.Perm (Fin (D + 1))) : Equiv.Perm (Fin (D + 1)) := π * cycle * π.symm
  have hcycle_pow : ∀ (k : ℕ) (c : Fin (D + 1)),
      (cycle ^ k) c = c + ⟨k % (D + 1), Nat.mod_lt k (Nat.succ_pos D)⟩ := by
    intro k c
    induction k with
    | zero =>
      apply Fin.ext
      simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (c + ⟨k % (D + 1), Nat.mod_lt k (Nat.succ_pos D)⟩) + 1 =
        c + ⟨(k + 1) % (D + 1), Nat.mod_lt (k + 1) (Nat.succ_pos D)⟩
      apply Fin.ext
      have h1v : (1 : Fin (D + 1)).val = 1 := by
        change 1 % (D + 1) = 1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add, h1v]
      rw [Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod c.val (k % (D + 1) + 1),
        Nat.mod_add_mod]
  have hnext_trans : ∀ (π : Equiv.Perm (Fin (D + 1))) (c₁ c₂ : Fin (D + 1)),
      ∃ k : ℕ, ((next π) ^ k) c₁ = c₂ := by
    intro π c₁ c₂
    refine ⟨(π.symm c₂ - π.symm c₁).val, ?_⟩
    have hpow : ∀ k : ℕ, ((next π) ^ k) c₁ = π ((cycle ^ k) (π.symm c₁)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        dsimp [next]
        simp
    rw [hpow, hcycle_pow]
    rw [show (⟨(π.symm c₂ - π.symm c₁).val % (D + 1),
        Nat.mod_lt (π.symm c₂ - π.symm c₁).val (Nat.succ_pos D)⟩ : Fin (D + 1)) =
      π.symm c₂ - π.symm c₁ from Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    rw [add_sub_cancel, Equiv.apply_symm_apply]
  have hnext_ne : ∀ (π : Equiv.Perm (Fin (D + 1))) (c : Fin (D + 1)), next π c ≠ c := by
    intro π c h
    have h1 : cycle (π.symm c) = π.symm c := π.injective (by simpa [next] using h)
    have h2 : π.symm c + 1 = π.symm c := h1
    have h3 : (1 : Fin (D + 1)) = 0 := by
      have := congrArg (· - π.symm c) h2
      simpa using this
    exact h01 h3.symm
  have hsym_pow : ∀ (p : Equiv.Perm (Fin (D + 1))) (m : ℕ) (x : Fin (D + 1)),
      (p.symm ^ m) ((p ^ m) x) = x := by
    intro p m x
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ p.symm m, Equiv.Perm.mul_apply, pow_succ' p m, Equiv.Perm.mul_apply,
        Equiv.symm_apply_apply]
      exact ih x
  let ι := (W ⊕ B) × Fin (D + 1)
  have hWcard : Fintype.card B = Fintype.card W := (Fintype.card_congr (G.edge 0)).symm
  have hιcard : Fintype.card ι = 2 * (D + 1) * Fintype.card W := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hWcard]
    ring
  obtain ⟨w₀⟩ := hw
  letI hιne : Nonempty ι := ⟨(Sum.inl w₀, 0)⟩
  let α : Equiv.Perm ι :=
    { toFun := fun p => match p.1 with
        | Sum.inl w => (Sum.inr (G.edge p.2 w), p.2)
        | Sum.inr b => (Sum.inl ((G.edge p.2).symm b), p.2)
      invFun := fun p => match p.1 with
        | Sum.inl w => (Sum.inr (G.edge p.2 w), p.2)
        | Sum.inr b => (Sum.inl ((G.edge p.2).symm b), p.2)
      left_inv := by rintro ⟨w | b, c⟩ <;> simp
      right_inv := by rintro ⟨w | b, c⟩ <;> simp }
  have hα2 : α * α = 1 := by
    ext ⟨w | b, c⟩ <;> simp [α]
  have hαne : ∀ x : ι, α x ≠ x := by
    rintro ⟨w | b, c⟩ h <;> cases h
  have heuler_pi : ∀ π : Equiv.Perm (Fin (D + 1)),
      ∑ c : Fin (D + 1), numOrbits ((G.edge (next π c)).trans (G.edge c).symm) ≤
        2 + (D - 1) * Fintype.card W := by
    intro π
    let v : Equiv.Perm ι :=
      { toFun := fun p => match p.1 with
          | Sum.inl w => (Sum.inl w, next π p.2)
          | Sum.inr b => (Sum.inr b, (next π).symm p.2)
        invFun := fun p => match p.1 with
          | Sum.inl w => (Sum.inl w, (next π).symm p.2)
          | Sum.inr b => (Sum.inr b, next π p.2)
        left_inv := by rintro ⟨w | b, c⟩ <;> simp
        right_inv := by rintro ⟨w | b, c⟩ <;> simp }
    have hv_orbs : numOrbits v = 2 * Fintype.card W := by
      let fib (u : W ⊕ B) : Finset ι := Finset.univ.filter (fun p : ι => p.1 = u)
      have hfib_orb : ∀ u : W ⊕ B, orb v (u, 0) = fib u := by
        intro u
        ext ⟨u', c⟩
        rw [mem_orb_iff]
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨m, hm⟩
          have hfst : ((v ^ m) (u, 0)).1 = u := by
            clear hm
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              rcases hpm : (v ^ m) (u, 0) with ⟨u1, c1⟩
              rw [hpm] at ih
              rcases u1 with w1 | b1 <;> simpa [v] using ih
          have h1 := congrArg Prod.fst hm
          simp only at h1
          exact h1.symm.trans hfst
        · intro huc
          subst huc
          rcases u' with w | b
          · obtain ⟨k, hk⟩ := hnext_trans π 0 c
            refine ⟨k, ?_⟩
            have hpow : ∀ m : ℕ, (v ^ m) (Sum.inl w, 0) = (Sum.inl w, ((next π) ^ m) 0) := by
              intro m
              induction m with
              | zero => rfl
              | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
            rw [hpow, hk]
          · obtain ⟨k, hk⟩ := hnext_trans π c 0
            have hk' : ((next π).symm ^ k) 0 = c := by rw [← hk]; exact hsym_pow (next π) k c
            refine ⟨k, ?_⟩
            have hpow : ∀ m : ℕ, (v ^ m) (Sum.inr b, 0) = (Sum.inr b, ((next π).symm ^ m) 0) := by
              intro m
              induction m with
              | zero => rfl
              | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
            rw [hpow, hk']
      have horbs_eq : orbits v = Finset.univ.image fib := by
        ext S
        rw [orbits, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, c⟩, _, rfl⟩
          refine ⟨u, Finset.mem_univ u, ?_⟩
          have hmem : (u, c) ∈ orb v (u, 0) := by rw [hfib_orb]; simp [fib]
          rw [orb_eq_of_mem v hmem, hfib_orb]
        · rintro ⟨u, _, rfl⟩
          exact ⟨(u, 0), Finset.mem_univ _, hfib_orb u⟩
      have hfib_inj : Function.Injective fib := by
        intro u₁ u₂ h
        have : (u₁, (0 : Fin (D + 1))) ∈ fib u₂ := h ▸ by simp [fib]
        simpa [fib] using this
      rw [numOrbits_eq_card, horbs_eq, Finset.card_image_of_injective _ hfib_inj, Finset.card_univ, Fintype.card_sum, hWcard]
      ring
    have hconn : MapConnected α v := by
      have hsame_u : ∀ (u : W ⊕ B) (c₁ c₂ : Fin (D + 1)),
          ∃ xs : List Bool, xs.foldl (fun z b => stepMap α v b z) (u, c₁) = (u, c₂) := by
        intro u c₁ c₂
        rcases u with w | b
        · obtain ⟨k, hk⟩ := hnext_trans π c₁ c₂
          refine ⟨List.replicate k false, ?_⟩
          have hpow : ∀ (m : ℕ) (c : Fin (D + 1)),
              (List.replicate m false).foldl (fun z b => stepMap α v b z) (Sum.inl w, c) =
              (Sum.inl w, ((next π) ^ m) c) := by
            intro m c
            induction m generalizing c with
            | zero => rfl
            | succ m ih =>
              rw [List.replicate_succ, List.foldl_cons]
              change (List.replicate m false).foldl (fun z b => stepMap α v b z) (v (Sum.inl w, c)) = _
              change (List.replicate m false).foldl (fun z b => stepMap α v b z) (Sum.inl w, next π c) = _
              rw [ih (next π c), pow_succ, Equiv.Perm.mul_apply]
              rfl
          rw [hpow k c₁, hk]
        · obtain ⟨k, hk⟩ := hnext_trans π c₂ c₁
          have hk' : ((next π).symm ^ k) c₁ = c₂ := by rw [← hk]; exact hsym_pow (next π) k c₂
          refine ⟨List.replicate k false, ?_⟩
          have hpow : ∀ (m : ℕ) (c : Fin (D + 1)),
              (List.replicate m false).foldl (fun z b => stepMap α v b z) (Sum.inr b, c) =
              (Sum.inr b, ((next π).symm ^ m) c) := by
            intro m c
            induction m generalizing c with
            | zero => rfl
            | succ m ih =>
              rw [List.replicate_succ, List.foldl_cons]
              change (List.replicate m false).foldl (fun z b => stepMap α v b z) (v (Sum.inr b, c)) = _
              change (List.replicate m false).foldl (fun z b => stepMap α v b z) (Sum.inr b, (next π).symm c) = _
              rw [ih ((next π).symm c), pow_succ, Equiv.Perm.mul_apply]
          rw [hpow k c₁, hk']
      have hwalk : ∀ {u₁ u₂ : W ⊕ B}, (Audit.A1674.cgGraph G).Walk u₁ u₂ →
          ∀ c₁ c₂ : Fin (D + 1), ∃ xs : List Bool,
            xs.foldl (fun z b => stepMap α v b z) (u₁, c₁) = (u₂, c₂) := by
        intro u₁ u₂ p
        induction p with
        | nil => intro c₁ c₂; exact hsame_u _ c₁ c₂
        | cons hadj p' ih =>
          rename_i u_start u_next u_end
          intro c₁ c₂
          have hadj' : ∃ c : Fin (D + 1), α (u_start, c) = (u_next, c) := by
            rcases u_start with w₁ | b₁ <;> rcases u_next with w₂ | b₂
            · simp [Audit.A1674.cgGraph] at hadj
            · simp only [Audit.A1674.cgGraph, SimpleGraph.fromRel_adj] at hadj
              rcases hadj.2 with ⟨c, hc⟩ | ⟨c, hc⟩ <;> exact ⟨c, by simp [α, hc]⟩
            · simp only [Audit.A1674.cgGraph, SimpleGraph.fromRel_adj] at hadj
              rcases hadj.2 with ⟨c, hc⟩ | ⟨c, hc⟩ <;> exact ⟨c, by simp [α, ← hc]⟩
            · simp [Audit.A1674.cgGraph] at hadj
          obtain ⟨c, hc⟩ := hadj'
          obtain ⟨xs1, hxs1⟩ := hsame_u u_start c₁ c
          obtain ⟨xs2, hxs2⟩ := ih c c₂
          refine ⟨xs1 ++ [true] ++ xs2, ?_⟩
          rw [List.foldl_append, List.foldl_append, hxs1, List.foldl_cons, List.foldl_nil]
          change (xs2.foldl (fun z b => stepMap α v b z)) (α (u_start, c)) = (u_end, c₂)
          dsimp only
          rw [hc]
          exact hxs2
      intro x y
      obtain ⟨p⟩ := G.conn x.1 y.1
      exact hwalk p x.2 y.2
    have heul := euler_bound_aux (Fintype.card ι) α v rfl hα2 hαne hconn
    have horbs_av : numOrbits (α * v) =
        ∑ c : Fin (D + 1), numOrbits ((G.edge (next π c)).trans (G.edge c).symm) := by
      let σ (c : Fin (D + 1)) : Equiv.Perm W := (G.edge (next π c)).trans (G.edge c).symm
      let pairOrb (c : Fin (D + 1)) (S : Finset W) : Finset ι :=
        S.image (fun w => (Sum.inl w, c)) ∪ S.image (fun w => (Sum.inr (G.edge (next π c) w), next π c))
      have hsq : ∀ (c : Fin (D + 1)) (w : W),
          ((α * v) ^ 2) (Sum.inl w, c) = (Sum.inl (σ c w), c) := by
        intro c w
        rw [pow_two, Equiv.Perm.mul_apply]
        change α (v (α (v (Sum.inl w, c)))) = _
        simp [v, α, σ]
      have hpow2 : ∀ (k : ℕ) (c : Fin (D + 1)) (w : W),
          ((α * v) ^ (2 * k)) (Sum.inl w, c) = (Sum.inl (((σ c) ^ k) w), c) := by
        intro k c w
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.mul_succ, add_comm (2 * k) 2, pow_add, Equiv.Perm.mul_apply, ih, hsq, pow_succ', Equiv.Perm.mul_apply]
      have hpair_eq : ∀ (c : Fin (D + 1)) (w : W),
          orb (α * v) (Sum.inl w, c) = pairOrb c (orb (σ c) w) := by
        intro c w
        ext ⟨w' | b', c'⟩
        · simp only [pairOrb, Finset.mem_union, Finset.mem_image]
          rw [mem_orb_iff]
          constructor
          · rintro ⟨m, hm⟩
            rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [← two_mul, hpow2] at hm
              obtain ⟨hw', hc'⟩ := Prod.mk.inj hm
              have hw'' := Sum.inl.inj hw'
              left
              refine ⟨w', ?_, ?_⟩
              · rw [← hw'']
                exact (mem_orb_iff (σ c) w _).mpr ⟨k, rfl⟩
              · exact Prod.ext rfl hc'
            · rw [pow_succ', Equiv.Perm.mul_apply, hpow2] at hm
              change α (v (Sum.inl (((σ c) ^ k) w), c)) = (Sum.inl w', c') at hm
              cases hm
          · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
            · obtain ⟨hwu, hcu⟩ := Prod.mk.inj h
              have hwu' := Sum.inl.inj hwu
              rw [mem_orb_iff] at hu
              obtain ⟨k, rfl⟩ := hu
              refine ⟨2 * k, ?_⟩
              rw [hpow2, hwu', hcu]
            · cases h
        · simp only [pairOrb, Finset.mem_union, Finset.mem_image]
          rw [mem_orb_iff]
          constructor
          · rintro ⟨m, hm⟩
            rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [← two_mul, hpow2] at hm
              cases hm
            · rw [pow_succ', Equiv.Perm.mul_apply, hpow2] at hm
              change α (v (Sum.inl (((σ c) ^ k) w), c)) = (Sum.inr b', c') at hm
              have hm' : (Sum.inr (G.edge (next π c) ((σ c ^ k) w)), next π c) = (Sum.inr b', c') := hm
              right
              refine ⟨((σ c) ^ k) w, (mem_orb_iff (σ c) w _).mpr ⟨k, rfl⟩, hm'⟩
          · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
            · cases h
            · obtain ⟨hbu, hcu⟩ := Prod.mk.inj h
              rw [mem_orb_iff] at hu
              obtain ⟨k, rfl⟩ := hu
              refine ⟨2 * k + 1, ?_⟩
              rw [add_comm (2 * k) 1, pow_add, Equiv.Perm.mul_apply]
              change (α * v) (((α * v) ^ (2 * k)) (Sum.inl w, c)) = (Sum.inr b', c')
              rw [hpow2]
              exact Prod.ext hbu hcu
      have horb_bij : orbits (α * v) =
          Finset.image (fun p => pairOrb p.1 p.2) (Finset.univ.sigma (fun c => orbits (σ c))) := by
        ext T
        rw [orbits, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨⟨w | b, c⟩, _, rfl⟩
          · refine ⟨⟨c, orb (σ c) w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ c, orb_mem_orbits (σ c) w⟩, ?_⟩
            exact (hpair_eq c w).symm
          · let c' := (next π).symm c
            let w' := (G.edge c').symm b
            have hadj : (α * v) (Sum.inr b, c) = (Sum.inl w', c') := by
              change α (v (Sum.inr b, c)) = (Sum.inl w', c')
              simp [v, α, c', w']
            have hmem : (Sum.inl w', c') ∈ orb (α * v) (Sum.inr b, c) :=
              (mem_orb_iff (α * v) (Sum.inr b, c) _).mpr ⟨1, by simpa using hadj⟩
            rw [← orb_eq_of_mem (α * v) hmem, hpair_eq c' w']
            exact ⟨⟨c', orb (σ c') w'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ c', orb_mem_orbits (σ c') w'⟩, rfl⟩
        · rintro ⟨⟨c, S⟩, hmem, rfl⟩
          rw [Finset.mem_sigma, orbits, Finset.mem_image] at hmem
          dsimp only at hmem
          obtain ⟨_, ⟨w, _, hS⟩⟩ := hmem
          rw [← hS]
          exact ⟨(Sum.inl w, c), Finset.mem_univ _, hpair_eq c w⟩
      have hinj : Set.InjOn (fun p : Σ c : Fin (D + 1), Finset W => pairOrb p.1 p.2)
          (Finset.univ.sigma (fun c => orbits (σ c)) : Set (Σ c : Fin (D + 1), Finset W)) := by
        rintro ⟨c₁, S₁⟩ h₁ ⟨c₂, S₂⟩ h₂ heq
        rw [Finset.mem_coe, Finset.mem_sigma, orbits, Finset.mem_image] at h₁ h₂
        dsimp only at h₁ h₂ heq
        obtain ⟨_, ⟨w₁, _, rfl⟩⟩ := h₁
        obtain ⟨_, ⟨w₂, _, rfl⟩⟩ := h₂
        have hw₁ : (Sum.inl w₁, c₁) ∈ pairOrb c₂ (orb (σ c₂) w₂) := by
          rw [← heq]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_orb_self (σ c₁) w₁))
        simp only [pairOrb, Finset.mem_union, Finset.mem_image, Sum.inl.injEq, Prod.mk.injEq,
          reduceCtorEq, false_and] at hw₁
        have hc_eq : c₂ = c₁ := by
          rcases hw₁ with ⟨_, _, _, hc_eq⟩ | ⟨_, _, hfalse⟩
          · exact hc_eq
          · cases hfalse
        have hS_eq : orb (σ c₁) w₁ = orb (σ c₂) w₂ := by
          ext w
          have hiff : (Sum.inl w, c₁) ∈ pairOrb c₁ (orb (σ c₁) w₁) ↔
              (Sum.inl w, c₁) ∈ pairOrb c₂ (orb (σ c₂) w₂) := by
            rw [heq]
          simp only [pairOrb, Finset.mem_union, Finset.mem_image, Sum.inl.injEq, Prod.mk.injEq,
            reduceCtorEq, false_and] at hiff
          constructor
          · intro hw
            rcases hiff.mp (Or.inl ⟨w, hw, rfl, trivial⟩) with ⟨u, hu, huw, _⟩ | ⟨_, _, hfalse⟩
            · exact huw ▸ hu
            · cases hfalse
          · intro hw
            rcases hiff.mpr (Or.inl ⟨w, hw, rfl, hc_eq⟩) with ⟨u, hu, huw, _⟩ | ⟨_, _, hfalse⟩
            · exact huw ▸ hu
            · cases hfalse
        rcases hc_eq with rfl
        exact congrArg (fun S => (⟨c₂, S⟩ : Σ _ : Fin (D + 1), Finset W)) hS_eq
      rw [numOrbits_eq_card, horb_bij, Finset.card_image_of_injOn hinj, Finset.card_sigma]
      rfl
    have hιz : (Fintype.card ι : ℤ) = 2 * ((D : ℤ) + 1) * (Fintype.card W : ℤ) := by
      rw [hιcard]; push_cast; ring
    have hv_z : (numOrbits v : ℤ) = 2 * (Fintype.card W : ℤ) := by exact_mod_cast hv_orbs
    have hav_z : (numOrbits (α * v) : ℤ) =
        (∑ c : Fin (D + 1), numOrbits ((G.edge (next π c)).trans (G.edge c).symm) : ℤ) := by
      exact_mod_cast horbs_av
    rw [hv_z, hιz, hav_z] at heul
    have hD_pos : (0 : ℤ) ≤ (D : ℤ) - 1 := by omega
    have hd_sub : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := Nat.cast_sub (by omega)
    nlinarith
  let S₀ : Finset (Equiv.Perm (Fin (D + 1))) := Finset.univ.filter (fun π => next π 0 = 1)
  let M : ℕ := S₀.card
  have hcount : ∀ c₁ c₂ : Fin (D + 1), c₁ ≠ c₂ →
      (Finset.univ.filter (fun π => next π c₁ = c₂)).card = M := by
    intro c₁ c₂ hcne
    let τ₁ := Equiv.swap (0 : Fin (D + 1)) c₁
    let τ := Equiv.swap (τ₁ 1) c₂ * τ₁
    have hτ0 : τ 0 = c₁ := by
      have h01' : c₁ ≠ τ₁ 1 := by
        intro h
        apply h01
        exact τ₁.injective (by simpa [τ₁] using h)
      simp [τ, τ₁, Equiv.swap_apply_of_ne_of_ne h01' hcne]
    have hτ1 : τ 1 = c₂ := by simp [τ]
    symm
    refine Finset.card_bij (fun π _ => τ * π) (fun π hπ => ?_) (fun π₁ _ π₂ _ h => mul_left_cancel h) ?_
    · rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : next (τ * π) c₁ = τ (next π 0) := by
        dsimp [next]
        have : (τ * π).symm c₁ = π.symm 0 := by
          apply (τ * π).injective
          rw [Equiv.apply_symm_apply]
          change c₁ = (τ * π) (π.symm 0)
          simp [Equiv.Perm.mul_apply, hτ0]
        change (τ * π) (cycle ((τ * π).symm c₁)) = τ (π (cycle (π.symm 0)))
        rw [this]
        rfl
      rw [h1, hπ.2, hτ1]
    · intro π' hπ'
      rw [Finset.mem_filter] at hπ'
      have hcomp : τ * (τ.symm * π') = π' := by ext x; simp
      refine ⟨τ.symm * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcomp⟩
      have h1 : next (τ * (τ.symm * π')) c₁ = τ (next (τ.symm * π') 0) := by
        dsimp [next]
        have : (τ * (τ.symm * π')).symm c₁ = (τ.symm * π').symm 0 := by
          apply (τ * (τ.symm * π')).injective
          rw [Equiv.apply_symm_apply]
          change c₁ = (τ * (τ.symm * π')) ((τ.symm * π').symm 0)
          rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, hτ0]
        change (τ * (τ.symm * π')) (cycle ((τ * (τ.symm * π')).symm c₁)) =
          τ ((τ.symm * π') (cycle ((τ.symm * π').symm 0)))
        rw [this]
        rfl
      have h2 : next (τ * (τ.symm * π')) c₁ = c₂ := by rw [hcomp]; exact hπ'.2
      rw [h2, ← hτ1] at h1
      exact τ.injective h1.symm
  let N : ℕ := Fintype.card (Equiv.Perm (Fin (D + 1)))
  have hDM : D * M = N := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin (D + 1)))) =
        ((Finset.univ : Finset (Fin (D + 1))).erase 0).biUnion
          (fun c₂ => Finset.univ.filter (fun π => next π 0 = c₂)) := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
        true_and, and_true, true_iff]
      exact ⟨next π 0, hnext_ne π 0, rfl⟩
    have hdisj : Set.PairwiseDisjoint (((Finset.univ : Finset (Fin (D + 1))).erase 0) : Set (Fin (D + 1)))
        (fun c₂ => Finset.univ.filter (fun π => next π 0 = c₂)) := by
      intro c₂ _ c₂' _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hcard_N : N = ∑ c₂ ∈ (Finset.univ : Finset (Fin (D + 1))).erase 0,
        (Finset.univ.filter (fun π => next π 0 = c₂)).card := by
      dsimp [N]
      rw [← Finset.card_univ]
      nth_rw 1 [hpart]
      rw [Finset.card_biUnion hdisj]
    have hconst : ∑ c₂ ∈ (Finset.univ : Finset (Fin (D + 1))).erase 0,
        (Finset.univ.filter (fun π => next π 0 = c₂)).card =
        ∑ _ ∈ (Finset.univ : Finset (Fin (D + 1))).erase 0, M := by
      refine Finset.sum_congr rfl fun c₂ hc₂ => hcount 0 c₂ (Finset.ne_of_mem_erase hc₂).symm
    rw [hcard_N, hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]
  have hMpos : 0 < M := by
    have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨1⟩
    by_contra hM0
    have : M = 0 := by omega
    rw [this, mul_zero] at hDM
    omega
  have hsum_le : ∑ π : Equiv.Perm (Fin (D + 1)),
      ∑ c : Fin (D + 1), numOrbits ((G.edge (next π c)).trans (G.edge c).symm) ≤
      N * (2 + (D - 1) * Fintype.card W) := by
    calc ∑ π : Equiv.Perm (Fin (D + 1)),
          ∑ c : Fin (D + 1), numOrbits ((G.edge (next π c)).trans (G.edge c).symm)
        ≤ ∑ _ : Equiv.Perm (Fin (D + 1)), (2 + (D - 1) * Fintype.card W) :=
          Finset.sum_le_sum fun π _ => heuler_pi π
      _ = N * (2 + (D - 1) * Fintype.card W) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum_lhs : ∑ π : Equiv.Perm (Fin (D + 1)),
      ∑ c : Fin (D + 1), numOrbits ((G.edge (next π c)).trans (G.edge c).symm) =
      2 * M * Audit.A1674.faceCountTotal G := by
    rw [Finset.sum_comm]
    have hinner : ∀ c₁ : Fin (D + 1),
        ∑ π : Equiv.Perm (Fin (D + 1)), numOrbits ((G.edge (next π c₁)).trans (G.edge c₁).symm) =
        M * ∑ c₂ ∈ (Finset.univ : Finset (Fin (D + 1))).erase c₁,
          numOrbits ((G.edge c₂).trans (G.edge c₁).symm) := by
      intro c₁
      have hfib : ∑ c₂ ∈ (Finset.univ : Finset (Fin (D + 1))).erase c₁,
          ∑ π ∈ Finset.univ with next π c₁ = c₂, numOrbits ((G.edge (next π c₁)).trans (G.edge c₁).symm) =
          ∑ π : Equiv.Perm (Fin (D + 1)), numOrbits ((G.edge (next π c₁)).trans (G.edge c₁).symm) :=
        Finset.sum_fiberwise_of_maps_to
          (fun π _ => Finset.mem_erase.mpr ⟨hnext_ne π c₁, Finset.mem_univ _⟩)
          (fun π => numOrbits ((G.edge (next π c₁)).trans (G.edge c₁).symm))
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      have hcongr : ∑ π ∈ Finset.univ.filter (fun π => next π c₁ = c₂),
          numOrbits ((G.edge (next π c₁)).trans (G.edge c₁).symm) =
          ∑ _ ∈ Finset.univ.filter (fun π => next π c₁ = c₂),
            numOrbits ((G.edge c₂).trans (G.edge c₁).symm) :=
        Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hcount c₁ c₂ (Finset.ne_of_mem_erase hc₂).symm]
    simp_rw [hinner, ← Finset.mul_sum]
    have hsplit_pairs : ∑ c₁ : Fin (D + 1), ∑ c₂ ∈ (Finset.univ : Finset (Fin (D + 1))).erase c₁,
        numOrbits ((G.edge c₂).trans (G.edge c₁).symm) =
        2 * ∑ c₁ : Fin (D + 1), ∑ c₂ ∈ Finset.univ.filter (fun c => c₁ < c),
          numOrbits ((G.edge c₁).trans (G.edge c₂).symm) := by
      have h1 : ∀ c₁ c₂ : Fin (D + 1),
          numOrbits ((G.edge c₂).trans (G.edge c₁).symm) =
          numOrbits ((G.edge c₁).trans (G.edge c₂).symm) := fun c₁ c₂ => by
        rw [← numOrbits_symm]
        congr 1
      have h2 : ∑ c₁ : Fin (D + 1), ∑ c₂ ∈ (Finset.univ : Finset (Fin (D + 1))).erase c₁,
          numOrbits ((G.edge c₂).trans (G.edge c₁).symm) =
          ∑ c₁ : Fin (D + 1), (∑ c₂ ∈ Finset.univ.filter (fun c => c₁ < c),
            numOrbits ((G.edge c₁).trans (G.edge c₂).symm) +
            ∑ c₂ ∈ Finset.univ.filter (fun c => c < c₁),
            numOrbits ((G.edge c₂).trans (G.edge c₁).symm)) := by
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        have hpart : (Finset.univ : Finset (Fin (D + 1))).erase c₁ =
            Finset.univ.filter (fun c => c₁ < c) ∪ Finset.univ.filter (fun c => c < c₁) := by
          ext c₂
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
            true_and]
          exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : Disjoint (Finset.univ.filter (fun c => c₁ < c))
            (Finset.univ.filter (fun c => c < c₁)) := by
          rw [Finset.disjoint_left]
          intro c h1' h2'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
          exact lt_asymm h1' h2'
        rw [hpart, Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_congr rfl fun c₂ _ => h1 c₁ c₂
      rw [h2, Finset.sum_add_distrib]
      have hswap_sum : ∑ c₁ : Fin (D + 1), ∑ c₂ ∈ Finset.univ.filter (fun c => c < c₁),
          numOrbits ((G.edge c₂).trans (G.edge c₁).symm) =
          ∑ c₂ : Fin (D + 1), ∑ c₁ ∈ Finset.univ.filter (fun c => c₂ < c),
            numOrbits ((G.edge c₂).trans (G.edge c₁).symm) := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap_sum, two_mul]
    rw [hsplit_pairs]
    have hface_tot : Audit.A1674.faceCountTotal G =
        ∑ c₁ : Fin (D + 1), ∑ c₂ ∈ Finset.univ.filter (fun c => c₁ < c),
          numOrbits ((G.edge c₁).trans (G.edge c₂).symm) := by
      unfold Audit.A1674.faceCountTotal Audit.A1674.faceCountLen
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => pair_numOrbits_eq G c₁ c₂
    rw [hface_tot]
    ring
  rw [hsum_lhs, ← hDM] at hsum_le
  have h2F : 2 * Audit.A1674.faceCountTotal G ≤ D * (2 + (D - 1) * Fintype.card W) := by
    have : M * (2 * Audit.A1674.faceCountTotal G) ≤ M * (D * (2 + (D - 1) * Fintype.card W)) := by
      calc M * (2 * Audit.A1674.faceCountTotal G)
          = 2 * M * Audit.A1674.faceCountTotal G := by ring
        _ ≤ D * M * (2 + (D - 1) * Fintype.card W) := hsum_le
        _ = M * (D * (2 + (D - 1) * Fintype.card W)) := by ring
    exact Nat.le_of_mul_le_mul_left this hMpos
  have hdvd : 2 ∣ D * (D - 1) := by
    rcases Nat.even_or_odd D with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by rw [← two_mul]; ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  have hmul : 2 * (D * (D - 1) / 2) = D * (D - 1) := Nat.mul_div_cancel' hdvd
  have hbound : Audit.A1674.faceCountTotal G ≤ (D * (D - 1) / 2) * Fintype.card W + D := by
    have : 2 * Audit.A1674.faceCountTotal G ≤ 2 * ((D * (D - 1) / 2) * Fintype.card W + D) := by
      calc 2 * Audit.A1674.faceCountTotal G
          ≤ D * (2 + (D - 1) * Fintype.card W) := h2F
        _ = D * (D - 1) * Fintype.card W + 2 * D := by ring
        _ = 2 * (D * (D - 1) / 2) * Fintype.card W + 2 * D := by rw [hmul]
        _ = 2 * ((D * (D - 1) / 2) * Fintype.card W + D) := by ring
    omega
  unfold Audit.A1674.cgDelta
  omega

end Sub.S2206
