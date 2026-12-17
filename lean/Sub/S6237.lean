import Mathlib
import Audit.A2868

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6237

open Finset

private lemma succ_pow_ge (a r : ℕ) : a ^ r + r * a ^ (r - 1) ≤ (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ k =>
      have h1 : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := pow_succ _ _
      have h2 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ _ _
      have h3 : a ^ (k + 1) = a ^ k * a := pow_succ _ _
      have hmul : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) ih
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hexp : a ^ (k + 2) + (k + 2) * a ^ (k + 1) ≤ (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
        have hmul_a : (k + 1) * a ^ k * a = (k + 1) * a ^ (k + 1) := by rw [h3]; ring
        have hstep : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) =
            a ^ (k + 1) * a + a ^ (k + 1) + (k + 1) * a ^ k * a + (k + 1) * a ^ k := by ring
        rw [h2, hstep, hmul_a]
        have hk2 : (k + 2) * a ^ (k + 1) = a ^ (k + 1) + (k + 1) * a ^ (k + 1) := by ring
        omega
      exact hexp.trans (h1 ▸ hmul)

private lemma two_mul_pred_pow_le {B : ℕ} (hB : 1 ≤ B) : 2 * (B - 1) ^ B ≤ B ^ B := by
  cases B with
  | zero => omega
  | succ a =>
    simp only [Nat.add_sub_cancel]
    have h := succ_pow_ge a (a + 1)
    simp only [Nat.add_sub_cancel] at h
    have h2 : 2 * a ^ (a + 1) ≤ a ^ (a + 1) + (a + 1) * a ^ a := by
      have ha : a ^ (a + 1) = a * a ^ a := pow_succ' a a
      have ha1 : (a + 1) * a ^ a = a * a ^ a + a ^ a := by ring
      rw [ha, ha1]
      omega
    exact h2.trans h

private lemma pow_two_mul_pred_pow_lt {B n r : ℕ} (hB : 2 ≤ B) (hr : (n + 2) * B ≤ r) :
    2 ^ (n + 1) * (B - 1) ^ r < B ^ r := by
  have hbase : 2 * (B - 1) ^ B ≤ B ^ B := two_mul_pred_pow_le (by omega)
  have hpow : (2 * (B - 1) ^ B) ^ (n + 2) ≤ (B ^ B) ^ (n + 2) := Nat.pow_le_pow_left hbase (n + 2)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm B (n + 2)] at hpow
  have htail : (B - 1) ^ (r - (n + 2) * B) ≤ B ^ (r - (n + 2) * B) :=
    Nat.pow_le_pow_left (by omega) _
  have hcomb : 2 ^ (n + 2) * (B - 1) ^ r ≤ B ^ r := by
    calc
      2 ^ (n + 2) * (B - 1) ^ r
          = 2 ^ (n + 2) * (B - 1) ^ ((n + 2) * B) * (B - 1) ^ (r - (n + 2) * B) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
      _ ≤ B ^ ((n + 2) * B) * B ^ (r - (n + 2) * B) := Nat.mul_le_mul hpow htail
      _ = B ^ r := by rw [← pow_add, Nat.add_sub_cancel' hr]
  have hpos : 0 < (B - 1) ^ r := Nat.pow_pos (by omega)
  have hlt : 2 ^ (n + 1) < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hstrict : 2 ^ (n + 1) * (B - 1) ^ r < 2 ^ (n + 2) * (B - 1) ^ r :=
    Nat.mul_lt_mul_of_pos_right hlt hpos
  exact lt_of_lt_of_le hstrict hcomb

private lemma cval31_bounds {q : ℕ} (hq : 10 ≤ q) :
    3 * q + 1 ≤ Audit.A2868.cval31 q ∧ Audit.A2868.cval31 q ≤ 4 * q := by
  unfold Audit.A2868.cval31
  constructor
  · have hlt : ((3 * q : ℕ) : ℝ) < 31 * (q : ℝ) / 10 := by
      have hqR : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      push_cast
      linarith
    have hlt' : 3 * q < Nat.ceil (31 * (q : ℝ) / 10) := Nat.lt_ceil.mpr hlt
    omega
  · have hle : 31 * (q : ℝ) / 10 ≤ ((4 * q : ℕ) : ℝ) := by
      have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      push_cast
      linarith
    exact Nat.ceil_le.mpr hle

private lemma card_pi_filter_zero {E : Type} [Fintype E] [DecidableEq E]
    {B : ℕ} (hB : 0 < B) (S : Finset E) :
    (Finset.univ.filter (fun ω : E → Fin B => ∀ e ∈ S, ω e = ⟨0, hB⟩)).card * B ^ S.card =
      B ^ Fintype.card E := by
  classical
  let e : {ω : E → Fin B // ∀ x ∈ S, ω x = ⟨0, hB⟩} ≃ ({x : E // x ∉ S} → Fin B) :=
    { toFun := fun ω x => ω.1 x.1
      invFun := fun g =>
        ⟨fun x => if h : x ∈ S then ⟨0, hB⟩ else g ⟨x, h⟩, fun x hx => by simp [hx]⟩
      left_inv := fun ω => by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ S
        · simp [hx, ω.2 x hx]
        · simp [hx]
      right_inv := fun g => by
        funext ⟨x, hx⟩
        simp [hx] }
  have hcard1 : (Finset.univ.filter (fun ω : E → Fin B => ∀ x ∈ S, ω x = ⟨0, hB⟩)).card =
      B ^ (Fintype.card E - S.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_subtype]
    have hcompl : Finset.univ.filter (fun x : E => x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hcard1, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ S)]

private lemma card_pi_filter_ne_zero {E : Type} [Fintype E] [DecidableEq E]
    {B : ℕ} (hB : 0 < B) (S : Finset E) :
    (Finset.univ.filter (fun ω : E → Fin B => ∀ e ∈ S, ω e ≠ ⟨0, hB⟩)).card * B ^ S.card =
      (B - 1) ^ S.card * B ^ Fintype.card E := by
  classical
  let e : {ω : E → Fin B // ∀ x ∈ S, ω x ≠ ⟨0, hB⟩} ≃
      ({x : E // x ∈ S} → {t : Fin B // t ≠ ⟨0, hB⟩}) × ({x : E // x ∉ S} → Fin B) :=
    { toFun := fun ω => (fun x => ⟨ω.1 x.1, ω.2 x.1 x.2⟩, fun x => ω.1 x.1)
      invFun := fun p =>
        ⟨fun x => if h : x ∈ S then (p.1 ⟨x, h⟩).1 else p.2 ⟨x, h⟩,
         fun x hx => by simp [hx, (p.1 ⟨x, hx⟩).2]⟩
      left_inv := fun ω => by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun ⟨p1, p2⟩ => by
        apply Prod.ext
        · funext ⟨x, hx⟩; apply Subtype.ext; simp [hx]
        · funext ⟨x, hx⟩; simp [hx] }
  have hfin : Fintype.card {t : Fin B // t ≠ ⟨0, hB⟩} = B - 1 := by
    rw [Fintype.card_subtype]
    have hEq : Finset.univ.filter (fun t : Fin B => t ≠ ⟨0, hB⟩) = Finset.univ.erase ⟨0, hB⟩ := by
      ext t; simp [Finset.mem_erase]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcompl : Fintype.card {x : E // x ∉ S} = Fintype.card E - S.card := by
    rw [Fintype.card_subtype]
    have hEq : Finset.univ.filter (fun x : E => x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hcard1 : (Finset.univ.filter (fun ω : E → Fin B => ∀ x ∈ S, ω x ≠ ⟨0, hB⟩)).card =
      (B - 1) ^ S.card * B ^ (Fintype.card E - S.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_pi, Fintype.card_pi, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Finset.card_univ, hfin, Fintype.card_fin, Fintype.card_coe, hcompl]
  rw [hcard1, mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ S)]

private lemma card_lt_pairs {n : ℕ} (s : Finset (Fin n)) :
    2 * (Finset.univ.filter (fun e : {p : Fin n × Fin n // p.1 < p.2} => e.1.1 ∈ s ∧ e.1.2 ∈ s)).card =
      s.card * (s.card - 1) := by
  classical
  let A := (s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)
  let B := (s ×ˢ s).filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hA_eq : (Finset.univ.filter
      (fun e : {p : Fin n × Fin n // p.1 < p.2} => e.1.1 ∈ s ∧ e.1.2 ∈ s)).card = A.card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr he, e.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
      exact ⟨⟨p, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_product.mp hpS⟩, rfl⟩
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ h
      simp only [B, Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hA hB
    have h1 := (Finset.mem_filter.mp hA).2
    have h2 := (Finset.mem_filter.mp hB).2
    exact lt_asymm h1 h2
  have hunion : A ∪ B = (s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨h, hlt⟩)
      · exact ⟨h, ne_of_lt hlt⟩
      · exact ⟨h, ne_of_gt hlt⟩
    · rintro ⟨h, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hlt⟩
  have hdiag : ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 = p.2)).card = s.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      dsimp only at hEq hb1 hb2
      exact Prod.ext hEq (hb1.symm.trans (hEq.trans hb2))
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := s ×ˢ s) (p := fun p : Fin n × Fin n => p.1 = p.2)
  rw [hdiag, Finset.card_product] at hpart
  have hpart' : s.card + ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card = s.card * s.card := by
    simpa only [ne_eq] using hpart
  have hne_card : ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card = s.card * (s.card - 1) := by
    have hsub : s.card + s.card * (s.card - 1) = s.card * s.card := by
      cases hs : s.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  rw [hA_eq, two_mul]
  calc
    A.card + A.card = A.card + B.card := by rw [hAB]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = s.card * (s.card - 1) := by rw [hunion, hne_card]

private lemma exists_erdos_graph_param (n B k : ℕ)
    (hB2 : 2 ≤ B) (hn_even : 2 * (n / 2) = n) (hn4 : 2 ≤ n / 2)
    (h4k : 4 * k ≤ n / 2)
    (hnum1 : 4 * (n ^ 3 * B ^ 2 + n ^ 5) < n * B ^ 5)
    (hnum2 : 2 * ((n + 2) * B) ≤ k * (k - 1)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      2 ≤ Fintype.card V ∧
      (∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) ∧
      (∀ a b c d e : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) ∧
      (∀ I : Finset V, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) → 4 * I.card < Fintype.card V) := by
  classical
  have hBpos : 0 < B := by omega
  let E : Type := {p : Fin n × Fin n // p.1 < p.2}
  let mkE : ∀ a b : Fin n, a ≠ b → E := fun a b hne =>
    if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
  have mkE_eq_iff : ∀ {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d),
      mkE a b hab = mkE c d hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hab hcd
    dsimp only [mkE]
    split_ifs with h1 h2 h2
    · rw [Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨rfl, rfl⟩)
        · exact h
        · exact absurd h1 (lt_asymm h2)
    · rw [Subtype.mk.injEq, Prod.mk.injEq]
      have h2' : d < c := lt_of_le_of_ne (not_lt.mp h2) hcd.symm
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | h)
        · exact absurd h1 (lt_asymm h2')
        · exact h
    · rw [Subtype.mk.injEq, Prod.mk.injEq]
      have h1' : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
      constructor
      · intro ⟨hbc, had⟩; exact Or.inr ⟨had, hbc⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact absurd h1' (lt_asymm h2)
        · exact ⟨rfl, rfl⟩
    · rw [Subtype.mk.injEq, Prod.mk.injEq]
      have h1' : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
      have h2' : d < c := lt_of_le_of_ne (not_lt.mp h2) hcd.symm
      constructor
      · intro ⟨hbd, hac⟩; exact Or.inl ⟨hac, hbd⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, rfl⟩
        · exact absurd h1' (lt_asymm h2')
  let Ω : Type := E → Fin B
  let Gof : Ω → SimpleGraph (Fin n) := fun ω =>
    { Adj := fun a b => ∃ h : a ≠ b, ω (mkE a b h) = ⟨0, hBpos⟩
      symm := ⟨by
        intro a b ⟨hab, h0⟩
        refine ⟨hab.symm, ?_⟩
        have hEq : mkE b a hab.symm = mkE a b hab := (mkE_eq_iff hab.symm hab).mpr (Or.inr ⟨rfl, rfl⟩)
        rwa [hEq]⟩
      loopless := ⟨fun a ⟨h, _⟩ => h rfl⟩ }
  have hAdj_iff : ∀ (ω : Ω) {a b : Fin n} (hab : a ≠ b),
      (Gof ω).Adj a b ↔ ω (mkE a b hab) = ⟨0, hBpos⟩ := by
    intro ω a b hab
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hab, h⟩⟩
  let tri3 : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2
  let cyc5 : Finset (Fin n × Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      let (a, b, c, d, e) := t
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e
  let indK : Finset (Finset (Fin n)) := Finset.univ.filter fun s => s.card = k
  let tri3_in : Ω → Finset (Fin n × Fin n × Fin n) := fun ω =>
    tri3.filter fun t => (Gof ω).Adj t.1 t.2.1 ∧ (Gof ω).Adj t.2.1 t.2.2 ∧ (Gof ω).Adj t.1 t.2.2
  let cyc5_in : Ω → Finset (Fin n × Fin n × Fin n × Fin n × Fin n) := fun ω =>
    cyc5.filter fun t =>
      let (a, b, c, d, e) := t
      (Gof ω).Adj a b ∧ (Gof ω).Adj b c ∧ (Gof ω).Adj c d ∧ (Gof ω).Adj d e ∧ (Gof ω).Adj e a
  let indK_in : Ω → Finset (Finset (Fin n)) := fun ω =>
    indK.filter fun s => ∀ u ∈ s, ∀ w ∈ s, ¬ (Gof ω).Adj u w
  -- Expected count of 3-cycles
  have hsum_tri3 : (∑ ω : Ω, (tri3_in ω).card) * B ^ 3 = tri3.card * Fintype.card Ω := by
    have hswap : ∑ ω : Ω, (tri3_in ω).card =
        ∑ t ∈ tri3, (Finset.univ.filter (fun ω : Ω =>
          (Gof ω).Adj t.1 t.2.1 ∧ (Gof ω).Adj t.2.1 t.2.2 ∧ (Gof ω).Adj t.1 t.2.2)).card := by
      simp only [tri3_in, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_mul]
    have hterm : ∀ t ∈ tri3,
        (Finset.univ.filter (fun ω : Ω =>
          (Gof ω).Adj t.1 t.2.1 ∧ (Gof ω).Adj t.2.1 t.2.2 ∧ (Gof ω).Adj t.1 t.2.2)).card * B ^ 3 =
        Fintype.card Ω := by
      intro ⟨a, b, c⟩ ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨hab, hbc⟩
      have hac : a < c := lt_trans hab hbc
      have hne_ab : a ≠ b := ne_of_lt hab
      have hne_bc : b ≠ c := ne_of_lt hbc
      have hne_ac : a ≠ c := ne_of_lt hac
      let e1 := mkE a b hne_ab
      let e2 := mkE b c hne_bc
      let e3 := mkE a c hne_ac
      let S : Finset E := {e1, e2, e3}
      have hne12 : e1 ≠ e2 := fun h => by
        rcases (mkE_eq_iff hne_ab hne_bc).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_ab h1
        · exact hne_ac h1
      have hne13 : e1 ≠ e3 := fun h => by
        rcases (mkE_eq_iff hne_ab hne_ac).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hne_bc h2
        · exact hne_ab h2.symm
      have hne23 : e2 ≠ e3 := fun h => by
        rcases (mkE_eq_iff hne_bc hne_ac).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne_ab h1.symm
        · exact hne_ac h2.symm
      have hScard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne23]
        · simp [hne12, hne13]
      have hfilt :
          Finset.univ.filter (fun ω : Ω =>
            (Gof ω).Adj a b ∧ (Gof ω).Adj b c ∧ (Gof ω).Adj a c) =
          Finset.univ.filter (fun ω : Ω => ∀ e ∈ S, ω e = ⟨0, hBpos⟩) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          hAdj_iff ω hne_ab, hAdj_iff ω hne_bc, hAdj_iff ω hne_ac]
        rfl
      rw [hfilt, ← hScard, card_pi_filter_zero hBpos S]
      simp [Ω, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  -- Expected count of 5-cycles
  have hsum_cyc5 : (∑ ω : Ω, (cyc5_in ω).card) * B ^ 5 = cyc5.card * Fintype.card Ω := by
    have hswap : ∑ ω : Ω, (cyc5_in ω).card =
        ∑ t ∈ cyc5, (Finset.univ.filter (fun ω : Ω =>
          let (a, b, c, d, e) := t
          (Gof ω).Adj a b ∧ (Gof ω).Adj b c ∧ (Gof ω).Adj c d ∧ (Gof ω).Adj d e ∧ (Gof ω).Adj e a)).card := by
      simp only [cyc5_in, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_mul]
    have hterm : ∀ t ∈ cyc5,
        (Finset.univ.filter (fun ω : Ω =>
          let (a, b, c, d, e) := t
          (Gof ω).Adj a b ∧ (Gof ω).Adj b c ∧ (Gof ω).Adj c d ∧ (Gof ω).Adj d e ∧ (Gof ω).Adj e a)).card * B ^ 5 =
        Fintype.card Ω := by
      intro ⟨a, b, c, d, e⟩ ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
      let e1 := mkE a b hab
      let e2 := mkE b c hbc
      let e3 := mkE c d hcd
      let e4 := mkE d e hde
      let e5 := mkE e a hae.symm
      let S : Finset E := {e1, e2, e3, e4, e5}
      have h12 : e1 ≠ e2 := fun h => by
        rcases (mkE_eq_iff hab hbc).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1; exact hac h1]
      have h13 : e1 ≠ e3 := fun h => by
        rcases (mkE_eq_iff hab hcd).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hac h1; exact had h1]
      have h14 : e1 ≠ e4 := fun h => by
        rcases (mkE_eq_iff hab hde).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact had h1; exact hae h1]
      have h15 : e1 ≠ e5 := fun h => by
        rcases (mkE_eq_iff hab hae.symm).mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hae h1; exact hbe h2]
      have h23 : e2 ≠ e3 := fun h => by
        rcases (mkE_eq_iff hbc hcd).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hbc h1; exact hbd h1]
      have h24 : e2 ≠ e4 := fun h => by
        rcases (mkE_eq_iff hbc hde).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hbd h1; exact hbe h1]
      have h25 : e2 ≠ e5 := fun h => by
        rcases (mkE_eq_iff hbc hae.symm).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hbe h1; exact hab h1.symm]
      have h34 : e3 ≠ e4 := fun h => by
        rcases (mkE_eq_iff hcd hde).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hcd h1; exact hce h1]
      have h35 : e3 ≠ e5 := fun h => by
        rcases (mkE_eq_iff hcd hae.symm).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hce h1; exact hac h1.symm]
      have h45 : e4 ≠ e5 := fun h => by
        rcases (mkE_eq_iff hde hae.symm).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hde h1; exact had h1.symm]
      have hScard : S.card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h45]
        · simp [h34, h35]
        · simp [h23, h24, h25]
        · simp [h12, h13, h14, h15]
      have hfilt :
          Finset.univ.filter (fun ω : Ω =>
            (Gof ω).Adj a b ∧ (Gof ω).Adj b c ∧ (Gof ω).Adj c d ∧ (Gof ω).Adj d e ∧ (Gof ω).Adj e a) =
          Finset.univ.filter (fun ω : Ω => ∀ x ∈ S, ω x = ⟨0, hBpos⟩) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          hAdj_iff ω hab, hAdj_iff ω hbc, hAdj_iff ω hcd, hAdj_iff ω hde, hAdj_iff ω hae.symm]
        rfl
      rw [hfilt, ← hScard, card_pi_filter_zero hBpos S]
      simp [Ω, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  -- Expected count of k-independent sets
  let r : ℕ := k * (k - 1) / 2
  have hr_two : 2 * r = k * (k - 1) := by
    have hev : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j * (j + j - 1), by ring⟩
      · exact ⟨(2 * j + 1) * j, by simp only [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' hev
  have hsum_indK : (∑ ω : Ω, (indK_in ω).card) * B ^ r =
      indK.card * (B - 1) ^ r * Fintype.card Ω := by
    have hswap : ∑ ω : Ω, (indK_in ω).card =
        ∑ s ∈ indK, (Finset.univ.filter (fun ω : Ω => ∀ u ∈ s, ∀ w ∈ s, ¬ (Gof ω).Adj u w)).card := by
      simp only [indK_in, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_mul]
    have hterm : ∀ s ∈ indK,
        (Finset.univ.filter (fun ω : Ω => ∀ u ∈ s, ∀ w ∈ s, ¬ (Gof ω).Adj u w)).card * B ^ r =
        (B - 1) ^ r * Fintype.card Ω := by
      intro s hs
      have hsc : s.card = k := (Finset.mem_filter.mp hs).2
      let S : Finset E := Finset.univ.filter fun e => e.1.1 ∈ s ∧ e.1.2 ∈ s
      have hScard : S.card = r := by
        have h2 : 2 * S.card = s.card * (s.card - 1) := card_lt_pairs s
        rw [hsc] at h2
        omega
      have hfilt :
          Finset.univ.filter (fun ω : Ω => ∀ u ∈ s, ∀ w ∈ s, ¬ (Gof ω).Adj u w) =
          Finset.univ.filter (fun ω : Ω => ∀ e ∈ S, ω e ≠ ⟨0, hBpos⟩) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · intro hind e ⟨hu, hw⟩ h0
          have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
          have hEq : mkE e.1.1 e.1.2 hne = e := by
            apply Subtype.ext; simp [mkE, e.2]
          exact hind e.1.1 hu e.1.2 hw ((hAdj_iff ω hne).mpr (hEq.symm ▸ h0))
        · intro hne0 u hu w hw hadj
          have hne : u ≠ w := (Gof ω).ne_of_adj hadj
          have h0 : ω (mkE u w hne) = ⟨0, hBpos⟩ := (hAdj_iff ω hne).mp hadj
          have hmem : (mkE u w hne).1.1 ∈ s ∧ (mkE u w hne).1.2 ∈ s := by
            dsimp only [mkE]
            split_ifs
            · exact ⟨hu, hw⟩
            · exact ⟨hw, hu⟩
          exact hne0 (mkE u w hne) hmem h0
      rw [hfilt, ← hScard, card_pi_filter_ne_zero hBpos S]
      simp [Ω, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]
  -- Bound cardinalities of tri3, cyc5, indK
  have htri3_le : tri3.card ≤ n ^ 3 := by
    have hle : tri3.card ≤ Fintype.card (Fin n × Fin n × Fin n) := Finset.card_le_univ tri3
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    calc tri3.card ≤ n * (n * n) := hle
      _ = n ^ 3 := by ring
  have hcyc5_le : cyc5.card ≤ n ^ 5 := by
    have hle : cyc5.card ≤ Fintype.card (Fin n × Fin n × Fin n × Fin n × Fin n) :=
      Finset.card_le_univ cyc5
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    calc cyc5.card ≤ n * (n * (n * (n * n))) := hle
      _ = n ^ 5 := by ring
  have hindK_le : indK.card ≤ 2 ^ n := by
    have hle : indK.card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ indK
    simpa [Fintype.card_finset, Fintype.card_fin] using hle
  -- Bad set 1: too many short cycles
  let Bad1 : Finset Ω := Finset.univ.filter fun ω => n / 2 ≤ (tri3_in ω).card + (cyc5_in ω).card
  let Bad2 : Finset Ω := Finset.univ.filter fun ω => 1 ≤ (indK_in ω).card
  have hΩpos : 0 < Fintype.card Ω := by
    simp [Ω, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Nat.pow_pos hBpos]
  have hBad1 : 2 * Bad1.card < Fintype.card Ω := by
    have hmarkov : Bad1.card * (n / 2) ≤ ∑ ω : Ω, ((tri3_in ω).card + (cyc5_in ω).card) := by
      calc
        Bad1.card * (n / 2)
            = ∑ _ω ∈ Bad1, (n / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ ω ∈ Bad1, ((tri3_in ω).card + (cyc5_in ω).card) :=
            Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
        _ ≤ ∑ ω : Ω, ((tri3_in ω).card + (cyc5_in ω).card) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ Bad1)
    have hsum_bound : 4 * (∑ ω : Ω, ((tri3_in ω).card + (cyc5_in ω).card)) * B ^ 5 <
        n * B ^ 5 * Fintype.card Ω := by
      rw [Finset.sum_add_distrib, Nat.mul_add, Nat.add_mul]
      have ht1 : 4 * (∑ ω : Ω, (tri3_in ω).card) * B ^ 5 =
          4 * (tri3.card * B ^ 2) * Fintype.card Ω := by
        have hB5 : B ^ 5 = B ^ 3 * B ^ 2 := by ring
        calc
          4 * (∑ ω : Ω, (tri3_in ω).card) * B ^ 5
              = 4 * ((∑ ω : Ω, (tri3_in ω).card) * B ^ 3) * B ^ 2 := by rw [hB5]; ring
          _ = 4 * (tri3.card * Fintype.card Ω) * B ^ 2 := by rw [hsum_tri3]
          _ = 4 * (tri3.card * B ^ 2) * Fintype.card Ω := by ring
      have ht2 : 4 * (∑ ω : Ω, (cyc5_in ω).card) * B ^ 5 =
          4 * cyc5.card * Fintype.card Ω := by
        calc
          4 * (∑ ω : Ω, (cyc5_in ω).card) * B ^ 5
              = 4 * ((∑ ω : Ω, (cyc5_in ω).card) * B ^ 5) := by ring
          _ = 4 * (cyc5.card * Fintype.card Ω) := by rw [hsum_cyc5]
          _ = 4 * cyc5.card * Fintype.card Ω := by ring
      rw [ht1, ht2]
      have hle_sum : 4 * (tri3.card * B ^ 2) + 4 * cyc5.card ≤ 4 * (n ^ 3 * B ^ 2 + n ^ 5) := by
        have h1 : tri3.card * B ^ 2 ≤ n ^ 3 * B ^ 2 := Nat.mul_le_mul_right _ htri3_le
        omega
      calc
        4 * (tri3.card * B ^ 2) * Fintype.card Ω + 4 * cyc5.card * Fintype.card Ω
            = (4 * (tri3.card * B ^ 2) + 4 * cyc5.card) * Fintype.card Ω := by ring
        _ ≤ 4 * (n ^ 3 * B ^ 2 + n ^ 5) * Fintype.card Ω := Nat.mul_le_mul_right _ hle_sum
        _ < n * B ^ 5 * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hnum1 hΩpos
    have hB5pos : 0 < B ^ 5 := Nat.pow_pos hBpos
    have hsum_lt : 4 * (∑ ω : Ω, ((tri3_in ω).card + (cyc5_in ω).card)) < n * Fintype.card Ω := by
      have h1 : 4 * (∑ ω : Ω, ((tri3_in ω).card + (cyc5_in ω).card)) * B ^ 5 <
          (n * Fintype.card Ω) * B ^ 5 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hsum_bound
      exact Nat.lt_of_mul_lt_mul_right h1
    have hmul : 2 * Bad1.card * n < Fintype.card Ω * n := by
      calc
        2 * Bad1.card * n = 2 * Bad1.card * (2 * (n / 2)) := by rw [hn_even]
        _ = 4 * (Bad1.card * (n / 2)) := by ring
        _ ≤ 4 * (∑ ω : Ω, ((tri3_in ω).card + (cyc5_in ω).card)) := Nat.mul_le_mul_left 4 hmarkov
        _ < n * Fintype.card Ω := hsum_lt
        _ = Fintype.card Ω * n := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Bad set 2: has a k-independent set
  have hBad2 : 2 * Bad2.card < Fintype.card Ω := by
    have hmarkov : Bad2.card ≤ ∑ ω : Ω, (indK_in ω).card := by
      calc
        Bad2.card = ∑ _ω ∈ Bad2, 1 := by simp
        _ ≤ ∑ ω ∈ Bad2, (indK_in ω).card :=
            Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
        _ ≤ ∑ ω : Ω, (indK_in ω).card := Finset.sum_le_sum_of_subset (Finset.subset_univ Bad2)
    have hnum2' : (n + 2) * B ≤ r := by omega
    have hpow_lt : 2 ^ (n + 1) * (B - 1) ^ r < B ^ r := pow_two_mul_pred_pow_lt hB2 hnum2'
    have hlt_mul : 2 * (∑ ω : Ω, (indK_in ω).card) * B ^ r < Fintype.card Ω * B ^ r := by
      calc
        2 * (∑ ω : Ω, (indK_in ω).card) * B ^ r
            = 2 * ((∑ ω : Ω, (indK_in ω).card) * B ^ r) := by ring
        _ = 2 * (indK.card * (B - 1) ^ r * Fintype.card Ω) := by rw [hsum_indK]
        _ = (2 * indK.card * (B - 1) ^ r) * Fintype.card Ω := by ring
        _ ≤ (2 ^ (n + 1) * (B - 1) ^ r) * Fintype.card Ω := by
            have h1 : 2 * indK.card ≤ 2 ^ (n + 1) := by
              rw [pow_succ']
              exact Nat.mul_le_mul_left 2 hindK_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ < B ^ r * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hpow_lt hΩpos
        _ = Fintype.card Ω * B ^ r := mul_comm _ _
    have hsum_lt : 2 * (∑ ω : Ω, (indK_in ω).card) < Fintype.card Ω :=
      Nat.lt_of_mul_lt_mul_right hlt_mul
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmarkov) hsum_lt
  -- Pick good ω ∉ Bad1 ∪ Bad2
  have hex_ω : ∃ ω : Ω, ω ∉ Bad1 ∪ Bad2 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset Ω) ⊆ Bad1 ∪ Bad2 := fun ω _ => h ω
    have hc := Finset.card_le_card hsub
    have hu := Finset.card_union_le Bad1 Bad2
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨ω, hω⟩ := hex_ω
  simp only [Finset.mem_union, not_or, Bad1, Bad2, Finset.mem_filter, Finset.mem_univ,
    true_and, not_le] at hω
  rcases hω with ⟨hcyc_lt, hind_lt⟩
  -- Delete one vertex per 3-cycle and 5-cycle
  let D : Finset (Fin n) := (tri3_in ω).image (fun t => t.1) ∪ (cyc5_in ω).image (fun t => t.1)
  have hD_lt : D.card < n / 2 := by
    calc
      D.card ≤ ((tri3_in ω).image (fun t => t.1)).card + ((cyc5_in ω).image (fun t => t.1)).card :=
        Finset.card_union_le _ _
      _ ≤ (tri3_in ω).card + (cyc5_in ω).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ < n / 2 := hcyc_lt
  let V' : Type := {v : Fin n // v ∉ D}
  let G' : SimpleGraph V' := (Gof ω).induce {v : Fin n | v ∉ D}
  have hV'card : Fintype.card V' = n - D.card := by
    rw [Fintype.card_subtype]
    have hEq : Finset.univ.filter (fun v : Fin n => v ∉ D) = Finset.univ \ D := by ext v; simp
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hV'gt : n / 2 < Fintype.card V' := by omega
  refine ⟨V', inferInstance, inferInstance, G', ?_, ?_, ?_, ?_⟩
  · omega
  · -- No 3-cycles in G'
    rintro a b c ⟨hab, hbc, hca⟩
    have hne_ab : a.1 ≠ b.1 := (Gof ω).ne_of_adj hab
    have hne_bc : b.1 ≠ c.1 := (Gof ω).ne_of_adj hbc
    have hne_ca : c.1 ≠ a.1 := (Gof ω).ne_of_adj hca
    have htri_in : ∀ x y z : V', x.1 < y.1 → y.1 < z.1 →
        (Gof ω).Adj x.1 y.1 → (Gof ω).Adj y.1 z.1 → (Gof ω).Adj x.1 z.1 → False := by
      intro x y z hxy hyz h1 h2 h3
      have hmem : (x.1, y.1, z.1) ∈ tri3_in ω :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz⟩, h1, h2, h3⟩
      exact x.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x.1, y.1, z.1), hmem, rfl⟩))
    rcases lt_or_gt_of_ne hne_ab with hab' | hba'
    · rcases lt_or_gt_of_ne hne_bc with hbc' | hcb'
      · exact htri_in a b c hab' hbc' hab hbc hca.symm
      · rcases lt_or_gt_of_ne hne_ca with hca' | hac'
        · exact htri_in c a b hca' hab' hca hab hbc.symm
        · exact htri_in a c b hac' hcb' hca.symm hbc.symm hab
    · rcases lt_or_gt_of_ne hne_bc with hbc' | hcb'
      · rcases lt_or_gt_of_ne hne_ca with hca' | hac'
        · exact htri_in b c a hbc' hca' hbc hca hab.symm
        · exact htri_in b a c hba' hac' hab.symm hca.symm hbc
      · exact htri_in c b a hcb' hba' hbc.symm hab.symm hca
  · -- No 5-cycles in G'
    rintro a b c d e ⟨hab, hbc, hcd, hde, hea⟩
    have hno3 : ∀ x y z : V', ¬ ((Gof ω).Adj x.1 y.1 ∧ (Gof ω).Adj y.1 z.1 ∧ (Gof ω).Adj z.1 x.1) := by
      rintro x y z ⟨h1, h2, h3⟩
      have hne1 : x.1 ≠ y.1 := (Gof ω).ne_of_adj h1
      have hne2 : y.1 ≠ z.1 := (Gof ω).ne_of_adj h2
      have hne3 : z.1 ≠ x.1 := (Gof ω).ne_of_adj h3
      have htri_in : ∀ p q r' : V', p.1 < q.1 → q.1 < r'.1 →
          (Gof ω).Adj p.1 q.1 → (Gof ω).Adj q.1 r'.1 → (Gof ω).Adj p.1 r'.1 → False := by
        intro p q r' hpq hqr hpq' hqr' hpr'
        have hmem : (p.1, q.1, r'.1) ∈ tri3_in ω :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hqr⟩, hpq', hqr', hpr'⟩
        exact p.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p.1, q.1, r'.1), hmem, rfl⟩))
      rcases lt_or_gt_of_ne hne1 with h1' | h1'
      · rcases lt_or_gt_of_ne hne2 with h2' | h2'
        · exact htri_in x y z h1' h2' h1 h2 h3.symm
        · rcases lt_or_gt_of_ne hne3 with h3' | h3'
          · exact htri_in z x y h3' h1' h3 h1 h2.symm
          · exact htri_in x z y h3' h2' h3.symm h2.symm h1
      · rcases lt_or_gt_of_ne hne2 with h2' | h2'
        · rcases lt_or_gt_of_ne hne3 with h3' | h3'
          · exact htri_in y z x h2' h3' h2 h3 h1.symm
          · exact htri_in y x z h1' h3' h1.symm h3.symm h2
        · exact htri_in z y x h2' h1' h2.symm h1.symm h3
    have hne_ab : a.1 ≠ b.1 := (Gof ω).ne_of_adj hab
    have hne_bc : b.1 ≠ c.1 := (Gof ω).ne_of_adj hbc
    have hne_cd : c.1 ≠ d.1 := (Gof ω).ne_of_adj hcd
    have hne_de : d.1 ≠ e.1 := (Gof ω).ne_of_adj hde
    have hne_ea : e.1 ≠ a.1 := (Gof ω).ne_of_adj hea
    have hne_ac : a.1 ≠ c.1 := fun h => hno3 a d e ⟨(Subtype.ext h) ▸ hcd, hde, hea⟩
    have hne_ad : a.1 ≠ d.1 := fun h => hno3 a b c ⟨hab, hbc, (Subtype.ext h.symm) ▸ hcd⟩
    have hne_bd : b.1 ≠ d.1 := fun h => hno3 a b e ⟨hab, (Subtype.ext h) ▸ hde, hea⟩
    have hne_be : b.1 ≠ e.1 := fun h => hno3 b c d ⟨hbc, hcd, (Subtype.ext h.symm) ▸ hde⟩
    have hne_ce : c.1 ≠ e.1 := fun h => hno3 a b c ⟨hab, hbc, (Subtype.ext h) ▸ hea⟩
    have hmem : (a.1, b.1, c.1, d.1, e.1) ∈ cyc5_in ω := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hab, hbc, hcd, hde, hea⟩
      exact ⟨hne_ab, hne_ac, hne_ad, hne_ea.symm, hne_bc, hne_bd, hne_be, hne_cd, hne_ce, hne_de⟩
    exact a.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a.1, b.1, c.1, d.1, e.1), hmem, rfl⟩))
  · -- Independence number bound: 4 * I.card < Fintype.card V'
    intro I hI
    have hlt_k : I.card < k := by
      by_contra hge
      push Not at hge
      let I0 : Finset (Fin n) := I.map ⟨Subtype.val, Subtype.val_injective⟩
      have hI0card : k ≤ I0.card := by simpa [I0] using hge
      obtain ⟨s, hsI0, hscard⟩ := Finset.exists_subset_card_eq hI0card
      have hs_ind : ∀ u ∈ s, ∀ w ∈ s, ¬ (Gof ω).Adj u w := by
        intro u hu w hw
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (hsI0 hu)
        obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp (hsI0 hw)
        exact hI u' hu' w' hw'
      have hs_mem : s ∈ indK_in ω :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hscard⟩, hs_ind⟩
      have hpos : 1 ≤ (indK_in ω).card := Finset.card_pos.mpr ⟨s, hs_mem⟩
      omega
    omega

private lemma exists_erdos_graph :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      2 ≤ Fintype.card V ∧
      (∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) ∧
      (∀ a b c d e : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) ∧
      (∀ I : Finset V, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) → 4 * I.card < Fintype.card V) := by
  exact exists_erdos_graph_param (5000 ^ 6) (10 * 5000 ^ 5) (500 * 5000 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exists_robust_nat {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (hV2 : 2 ≤ Fintype.card V) (R : V → V → Prop) (hsymm : ∀ x y : V, R x y → R y x)
    {c : ℕ} (Ψ : (V → Fin c) → Fin c) (hprop : Audit.A2868.ExpProper R Ψ)
    (hsuit : Audit.A2868.Suited Ψ) :
    ∃ v : V, (c - Audit.A2868.robustCount R Ψ v) ^ Fintype.card V ≤
      (Fintype.card V) ^ 3 * c ^ (Fintype.card V - 1) := by
  classical
  let N := Fintype.card V
  let thresh := N ^ 2 * c ^ (N - 2)
  let L : V → Finset (Fin c) := fun v =>
    Finset.univ.filter fun b : Fin c => thresh < (Audit.A2868.ClassSet Ψ v b).card
  have hL_le : ∀ v : V, (L v).card ≤ Audit.A2868.robustCount R Ψ v := by
    intro v
    unfold Audit.A2868.robustCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card ?_
    intro b hb
    dsimp only [L, thresh, N] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact Audit.A2868.robust_of_large R hsymm Ψ hprop v b hb
  by_contra h
  push Not at h
  have hgt : ∀ v : V, N ^ 3 * c ^ (N - 1) < (c - (L v).card) ^ N := by
    intro v
    have h1 := h v
    have h2 : c - Audit.A2868.robustCount R Ψ v ≤ c - (L v).card :=
      Nat.sub_le_sub_left (hL_le v) c
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 N)
  have hprod : N ^ 3 * c ^ (N - 1) < ∏ v : V, (c - (L v).card) :=
    Audit.A2868.prove_claim_7 (fun v => c - (L v).card) (N ^ 3 * c ^ (N - 1)) hgt
  let S : Finset (V → Fin c) := Finset.univ.filter fun φ => ∀ v : V, φ v ∉ L v
  have hScard : S.card = ∏ v : V, (c - (L v).card) := by
    rw [← Audit.A2868.prove_claim_6 L, Fintype.card_subtype]
  have hcover : S.card ≤ N * c * thresh := by
    refine Audit.A2868.prove_claim_5 Ψ thresh S ?_
    intro φ hφ
    have hφS : ∀ v : V, φ v ∉ L v := (Finset.mem_filter.mp hφ).2
    obtain ⟨u, hu⟩ := Audit.A2868.prove_claim_1 R Ψ hprop hsuit φ
    refine ⟨u, hu, ?_⟩
    have hnotL := hφS u
    rw [hu] at hnotL
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotL
    exact hnotL
  have hEq : N * c * thresh = N ^ 3 * c ^ (N - 1) := by
    dsimp only [thresh]
    have hpow : c * c ^ (N - 2) = c ^ (N - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    calc
      N * c * (N ^ 2 * c ^ (N - 2)) = (N * N ^ 2) * (c * c ^ (N - 2)) := by ring
      _ = N ^ 3 * c ^ (N - 1) := by rw [hpow]; ring
  rw [hEq] at hcover
  omega

private lemma not_chiLeSimple_strong {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hα : ∀ I : Finset V, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) → 4 * I.card < Fintype.card V)
    {q c : ℕ} (hq : 10 ≤ q) (hc : c = Audit.A2868.cval31 q) :
    ¬ Audit.A2868.ChiLeSimple (Audit.A2868.strongGraph G q) c := by
  classical
  rintro ⟨Ψ, hΨ⟩
  have hcb := cval31_bounds hq
  rw [← hc] at hcb
  let F : Fin c → Finset (V × Fin q) := fun b => Finset.univ.filter fun p => Ψ p = b
  have hF_bound : ∀ b : Fin c, 4 * (F b).card < Fintype.card V := by
    intro b
    have hinj : Set.InjOn Prod.fst (F b : Set (V × Fin q)) := by
      intro p hp r hr hfst
      have hp' : Ψ p = b := (Finset.mem_filter.mp hp).2
      have hr' : Ψ r = b := (Finset.mem_filter.mp hr).2
      by_contra hne
      have hsnd : p.2 ≠ r.2 := fun hs => hne (Prod.ext hfst hs)
      exact hΨ p r (Or.inr ⟨hfst, hsnd⟩) (hp'.trans hr'.symm)
    have himg_card : ((F b).image Prod.fst).card = (F b).card :=
      Finset.card_image_of_injOn hinj
    have hind : ∀ u ∈ (F b).image Prod.fst, ∀ w ∈ (F b).image Prod.fst, ¬ G.Adj u w := by
      intro u hu w hw hadj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
      have hp' : Ψ p = b := (Finset.mem_filter.mp hp).2
      have hr' : Ψ r = b := (Finset.mem_filter.mp hr).2
      exact hΨ p r (Or.inl hadj) (hp'.trans hr'.symm)
    rw [← himg_card]
    exact hα ((F b).image Prod.fst) hind
  have hsum : ∑ b : Fin c, (F b).card = Fintype.card V * q := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (V × Fin q))) (t := (Finset.univ : Finset (Fin c)))
      (f := Ψ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    exact h1.symm
  have hne_c : (Finset.univ : Finset (Fin c)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hlt : ∑ b : Fin c, 4 * (F b).card < ∑ _b : Fin c, Fintype.card V :=
    Finset.sum_lt_sum_of_nonempty hne_c fun b _ => hF_bound b
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  have hle : c * Fintype.card V ≤ 4 * (Fintype.card V * q) := by
    calc
      c * Fintype.card V ≤ (4 * q) * Fintype.card V := Nat.mul_le_mul_right _ hcb.2
      _ = 4 * (Fintype.card V * q) := by ring
  omega

private lemma not_chiLeExp_strong {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hV2 : 2 ≤ Fintype.card V)
    (hno3 : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (hno5 : ∀ a b c d e : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a))
    (hα : ∀ I : Finset V, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) → 4 * I.card < Fintype.card V) :
    let q := (Fintype.card V) ^ 3 * 4 ^ (Fintype.card V) + 10
    ¬ Audit.A2868.ChiLeExp (Audit.A2868.strongGraph G q).Adj (Audit.A2868.cval31 q) := by
  classical
  intro q
  let c := Audit.A2868.cval31 q
  let N := Fintype.card V
  have hq10 : 10 ≤ q := by omega
  have hqpos : 0 < q := by omega
  have hcb := cval31_bounds hq10
  have hc3q : 3 * q + 1 ≤ c := hcb.1
  have hc4q : c ≤ 4 * q := hcb.2
  rintro ⟨Λ0, hΛ0⟩
  have : Nonempty (V × Fin q) := ⟨(Classical.arbitrary V, ⟨0, hqpos⟩)⟩
  obtain ⟨Λ, hΛprop, hΛsuit⟩ := Audit.A2868.prove_claim_4 (Audit.A2868.StrongAdj G q) Λ0 hΛ0
  let R : V → V → Prop := fun x y => G.Adj x y ∨ x = y
  have hRsymm : ∀ x y : V, R x y → R y x := by
    intro x y h
    rcases h with h | rfl
    · exact Or.inl h.symm
    · exact Or.inr rfl
  let Ψ : (V → Fin c) → Fin c := fun φ => Λ (fun p : V × Fin q => φ p.1)
  have hΨprop : Audit.A2868.ExpProper R Ψ :=
    Audit.A2868.prove_claim_8 G q c hqpos Λ hΛprop
  have hΨsuit : Audit.A2868.Suited Ψ := fun i => hΛsuit i
  obtain ⟨v, hv_rob⟩ := exists_robust_nat hV2 R hRsymm Ψ hΨprop hΨsuit
  have hrob_gt : 2 * q + 1 < Audit.A2868.robustCount R Ψ v := by
    by_contra hle
    push Not at hle
    have hq_le : q ≤ c - Audit.A2868.robustCount R Ψ v := by omega
    have hpow1 : q ^ N ≤ (c - Audit.A2868.robustCount R Ψ v) ^ N := Nat.pow_le_pow_left hq_le N
    have hpow2 : N ^ 3 * c ^ (N - 1) < q ^ N := by
      have h1 : c ^ (N - 1) ≤ (4 * q) ^ (N - 1) := Nat.pow_le_pow_left hc4q (N - 1)
      have h2 : N ^ 3 * (4 * q) ^ (N - 1) = (N ^ 3 * 4 ^ (N - 1)) * q ^ (N - 1) := by
        rw [mul_pow]; ring
      have h3 : N ^ 3 * 4 ^ (N - 1) < q := by
        have h4 : 4 ^ (N - 1) ≤ 4 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 : N ^ 3 * 4 ^ (N - 1) ≤ N ^ 3 * 4 ^ N := Nat.mul_le_mul_left _ h4
        have hqdef : q = N ^ 3 * 4 ^ N + 10 := rfl
        omega
      have hqN : q ^ N = q * q ^ (N - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      calc
        N ^ 3 * c ^ (N - 1) ≤ N ^ 3 * (4 * q) ^ (N - 1) := Nat.mul_le_mul_left _ h1
        _ = (N ^ 3 * 4 ^ (N - 1)) * q ^ (N - 1) := h2
        _ < q * q ^ (N - 1) := Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos hqpos)
        _ = q ^ N := hqN.symm
    change (c - Audit.A2868.robustCount R Ψ v) ^ N ≤ N ^ 3 * c ^ (N - 1) at hv_rob
    omega
  -- Partition V into N0, N1, N2, N3 around v
  let N1 : Finset V := Finset.univ.filter fun g => G.Adj v g
  let N2 : Finset V := Finset.univ.filter fun g => g ≠ v ∧ ¬ G.Adj v g ∧ ∃ u : V, G.Adj v u ∧ G.Adj u g
  let N012 : Finset V := insert v (N1 ∪ N2)
  have hN1_indep : ∀ x ∈ N1, ∀ y ∈ N1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hno3 v x y ⟨(Finset.mem_filter.mp hx).2, hxy, (Finset.mem_filter.mp hy).2.symm⟩
  have hN2_indep : ∀ x ∈ N2, ∀ y ∈ N2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨_, _, u, hvu, hux⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨_, _, w, hvw, hwy⟩ := (Finset.mem_filter.mp hy).2
    exact hno5 v u x y w ⟨hvu, hux, hxy, hwy.symm, hvw.symm⟩
  have hN3_nonempty : ∃ g₀ : V, g₀ ∉ N012 := by
    have h1 : 4 * N1.card < N := hα N1 hN1_indep
    have h2 : 4 * N2.card < N := hα N2 hN2_indep
    have h0 : 4 * 1 < N := by
      have := hα {v} (fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.irrefl)
      simpa using this
    have hc012 : N012.card < N := by
      have hc1 : N012.card ≤ 1 + (N1.card + N2.card) := by
        calc
          N012.card ≤ (N1 ∪ N2).card + 1 := Finset.card_insert_le _ _
          _ ≤ N1.card + N2.card + 1 := Nat.add_le_add_right (Finset.card_union_le N1 N2) 1
          _ = 1 + (N1.card + N2.card) := by omega
      omega
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset V) ⊆ N012 := fun g _ => h g
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨g₀, hg₀⟩ := hN3_nonempty
  -- Define μ_t for t : Fin c
  let μ : Fin c → (V × Fin q) → Fin c := fun t p =>
    if p.1 = v ∨ p.1 ∈ N2 then ⟨p.2.1, by omega⟩
    else if p.1 ∈ N1 then ⟨q + p.2.1, by omega⟩
    else t
  have hμ_clique : ∀ t s : Fin c, q ≤ t.1 → q ≤ s.1 → t ≠ s →
      Audit.A2868.ExpAdj (Audit.A2868.StrongAdj G q) (μ t) (μ s) := by
    intro t s ht hs hts
    refine ⟨?_, ?_⟩
    · intro hEq
      have h0 := congrFun hEq (g₀, ⟨0, hqpos⟩)
      have hg0_v : g₀ ≠ v := fun h => hg₀ (h ▸ Finset.mem_insert_self _ _)
      have hg0_1 : g₀ ∉ N1 := fun h => hg₀ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hg0_2 : g₀ ∉ N2 := fun h => hg₀ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      simp only [μ, hg0_v, hg0_1, hg0_2, or_self, ↓reduceIte] at h0
      exact hts h0
    · intro ⟨g1, i⟩ ⟨g2, j⟩ hadj hEq
      rcases hadj with hG | ⟨rfl, hij⟩
      · -- G.Adj g1 g2
        dsimp only [μ] at hEq
        by_cases h1_02 : g1 = v ∨ g1 ∈ N2
        · by_cases h2_02 : g2 = v ∨ g2 ∈ N2
          · rcases h1_02 with rfl | h12 <;> rcases h2_02 with rfl | h22
            · exact G.irrefl hG
            · exact (Finset.mem_filter.mp h22).2.2.1 hG
            · exact (Finset.mem_filter.mp h12).2.2.1 hG.symm
            · exact hN2_indep g1 h12 g2 h22 hG
          · by_cases h2_1 : g2 ∈ N1
            · simp only [h1_02, h2_02, h2_1, ↓reduceIte] at hEq
              have hv := congrArg Fin.val hEq
              dsimp only at hv
              omega
            · simp only [h1_02, h2_02, h2_1, ↓reduceIte] at hEq
              have hv := congrArg Fin.val hEq
              dsimp only at hv
              omega
        · by_cases h1_1 : g1 ∈ N1
          · by_cases h2_02 : g2 = v ∨ g2 ∈ N2
            · simp only [h1_02, h1_1, h2_02, ↓reduceIte] at hEq
              have hv := congrArg Fin.val hEq
              dsimp only at hv
              omega
            · by_cases h2_1 : g2 ∈ N1
              · exact hN1_indep g1 h1_1 g2 h2_1 hG
              · -- g1 ∈ N1 and G.Adj g1 g2 implies g2 = v ∨ g2 ∈ N1 ∨ g2 ∈ N2
                push Not at h2_02
                have h2_mem : g2 ∈ N2 := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, h2_02.1, fun h => h2_1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                    g1, (Finset.mem_filter.mp h1_1).2, hG⟩
                exact h2_02.2 h2_mem
          · -- g1 ∈ N3
            by_cases h2_02 : g2 = v ∨ g2 ∈ N2
            · simp only [h1_02, h1_1, h2_02, ↓reduceIte] at hEq
              have hv := congrArg Fin.val hEq
              dsimp only at hv
              omega
            · by_cases h2_1 : g2 ∈ N1
              · push Not at h1_02
                have h1_mem : g1 ∈ N2 := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, h1_02.1, fun h => h1_1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                    g2, (Finset.mem_filter.mp h2_1).2, hG.symm⟩
                exact h1_02.2 h1_mem
              · simp only [h1_02, h1_1, h2_02, h2_1, ↓reduceIte] at hEq
                exact hts hEq
      · -- g1 = g2 and i ≠ j
        dsimp only [μ] at hEq
        split_ifs at hEq
        · have hv : i.1 = j.1 := congrArg (fun x : Fin c => x.1) hEq
          exact hij (Fin.ext hv)
        · have hv : q + i.1 = q + j.1 := congrArg (fun x : Fin c => x.1) hEq
          exact hij (Fin.ext (Nat.add_left_cancel hv))
        · exact hts hEq
  -- Pigeonhole on T := {t : Fin c | q ≤ t.1} (card c - q ≥ 2q + 1 > 2q)
  let T : Finset (Fin c) := Finset.univ.filter fun t => q ≤ t.1
  let Low : Finset (Fin c) := Finset.univ.filter fun b => b.1 < 2 * q
  have hT_card : T.card = c - q := by
    have hcomp : (Finset.univ.filter fun t : Fin c => t.1 < q).card = q := by
      trans (Finset.univ : Finset (Fin q)).card
      · refine Finset.card_bij (fun (t : Fin c) ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin q)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin q => x.1) h)
        · intro a _; exact ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
      · simp
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
      (p := fun t : Fin c => t.1 < q)
    have hnot : (Finset.univ.filter fun t : Fin c => ¬ t.1 < q) = T := by
      ext t; simp [T]
    rw [hcomp, hnot, Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hLow_card : Low.card = 2 * q := by
    trans (Finset.univ : Finset (Fin (2 * q))).card
    · refine Finset.card_bij (fun (b : Fin c) hb => (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin (2 * q))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * q) => x.1) h)
      · intro a _; exact ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
    · simp
  have hT_inj : Set.InjOn (fun t => Λ (μ t)) (T : Set (Fin c)) := by
    intro t ht s hs hEq
    by_contra hne
    exact hΛprop (μ t) (μ s) (hμ_clique t s (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2 hne) hEq
  have hex_τ : ∃ τ ∈ T, 2 * q ≤ (Λ (μ τ)).1 := by
    by_contra h
    push Not at h
    have hsub : T.image (fun t => Λ (μ t)) ⊆ Low := by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h t ht⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hT_inj, hT_card, hLow_card] at hc
    omega
  obtain ⟨τ, hτT, hτ_hi⟩ := hex_τ
  have hΛμτ : Λ (μ τ) = τ := by
    obtain ⟨p, hp⟩ := Audit.A2868.prove_claim_1 (Audit.A2868.StrongAdj G q) Λ hΛprop hΛsuit (μ τ)
    have hp2 : p.2.1 < q := p.2.2
    dsimp only [μ] at hp
    split_ifs at hp
    · have hv : p.2.1 = (Λ (μ τ)).1 := congrArg Fin.val hp
      omega
    · have hv : q + p.2.1 = (Λ (μ τ)).1 := congrArg Fin.val hp
      omega
    · exact hp.symm
  have hτ_ge2q : 2 * q ≤ τ.1 := by rw [← hΛμτ]; exact hτ_hi
  -- Pick v-robust color σ with 2 * q ≤ σ.1 and σ ≠ τ
  let RobSet : Finset (Fin c) := Finset.univ.filter fun b => Audit.A2868.Robust R Ψ v b
  have hRob_card : 2 * q + 1 < RobSet.card := by
    have hEq : RobSet.card = Audit.A2868.robustCount R Ψ v := by
      unfold Audit.A2868.robustCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    omega
  have hex_σ : ∃ σ ∈ RobSet, 2 * q ≤ σ.1 ∧ σ ≠ τ := by
    by_contra h
    push Not at h
    have hsub : RobSet ⊆ insert τ Low := by
      intro b hb
      by_cases hbt : b = τ
      · exact hbt ▸ Finset.mem_insert_self _ _
      · have hlt : b.1 < 2 * q := by
          by_contra hge; exact hbt (h b hb (not_lt.mp hge))
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hc := Finset.card_le_card hsub
    have hle := Finset.card_insert_le τ Low
    rw [hLow_card] at hle
    omega
  obtain ⟨σ, hσ_mem, hσ_ge2q, hστ⟩ := hex_σ
  have hσ_rob : Audit.A2868.Robust R Ψ v σ := (Finset.mem_filter.mp hσ_mem).2
  -- Define ν and derive contradiction
  let νBase : V → Fin c := fun g => if g = v ∨ G.Adj v g then τ else σ
  let ν : (V × Fin q) → Fin c := fun p => νBase p.1
  have hν_adj : Audit.A2868.ExpAdj (Audit.A2868.StrongAdj G q) ν (μ τ) := by
    refine ⟨?_, ?_⟩
    · intro hEq
      have h0 := congrFun hEq (v, ⟨0, hqpos⟩)
      simp only [ν, νBase, μ, true_or, ↓reduceIte] at h0
      have hv := congrArg Fin.val h0
      dsimp only at hv
      omega
    · intro ⟨g1, i⟩ ⟨g2, j⟩ hadj hEq
      dsimp only [ν, νBase, μ] at hEq
      by_cases h1 : g1 = v ∨ G.Adj v g1
      · simp only [h1, ↓reduceIte] at hEq
        have hg2_012 : (g2 = v ∨ g2 ∈ N2) ∨ g2 ∈ N1 := by
          rcases hadj with hG | ⟨rfl, _⟩
          · rcases h1 with rfl | hv1
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)
            · by_cases h2v : g2 = v
              · exact Or.inl (Or.inl h2v)
              · by_cases h21 : G.Adj v g2
                · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21⟩)
                · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2v, h21, g1, hv1, hG⟩))
          · rcases h1 with rfl | hv1
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩)
        rcases hg2_012 with h202 | h21
        · simp only [h202, ↓reduceIte] at hEq
          have hv := congrArg Fin.val hEq; dsimp only at hv; omega
        · by_cases h202 : g2 = v ∨ g2 ∈ N2
          · simp only [h202, ↓reduceIte] at hEq
            have hv := congrArg Fin.val hEq; dsimp only at hv; omega
          · simp only [h202, h21, ↓reduceIte] at hEq
            have hv := congrArg Fin.val hEq; dsimp only at hv; omega
      · simp only [h1, ↓reduceIte] at hEq
        split_ifs at hEq
        · have hv := congrArg Fin.val hEq; dsimp only at hv; omega
        · have hv := congrArg Fin.val hEq; dsimp only at hv; omega
        · exact hστ hEq
  have hΛν : Λ ν = τ := by
    have hΨν : Ψ νBase = Λ ν := rfl
    obtain ⟨g, hg⟩ := Audit.A2868.prove_claim_1 R Ψ hΨprop hΨsuit νBase
    dsimp only [νBase] at hg
    split_ifs at hg with hgv
    · rw [← hΨν, ← hg]
    · exfalso
      have hΨσ : Ψ νBase = σ := hg.symm
      obtain ⟨w, hwR, hwσ⟩ := hσ_rob νBase hΨσ
      have hw_nbh : w = v ∨ G.Adj v w := by
        rcases hwR with rfl | hG | rfl
        · exact Or.inl rfl
        · exact Or.inr hG.symm
        · exact Or.inl rfl
      simp only [νBase, hw_nbh, ↓reduceIte] at hwσ
      exact hστ hwσ.symm
  exact hΛprop ν (μ τ) hν_adj (hΛν.trans hΛμτ.symm)

theorem solution : Audit.A2868.claim_11 := by
  obtain ⟨V, hFin, hDec, G, hV2, hno3, hno5, hα⟩ := exists_erdos_graph
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let q := (Fintype.card V) ^ 3 * 4 ^ (Fintype.card V) + 10
  let c := Audit.A2868.cval31 q
  refine ⟨V, hFin, hDec, hne, G, q, c, by omega, rfl, ?_, ?_, ?_⟩
  · exact not_chiLeSimple_strong G hα (by omega) rfl
  · exact not_chiLeExp_strong G hV2 hno3 hno5 hα
  · exact Audit.A2868.prove_claim_9 (Audit.A2868.strongGraph G q).Adj c

end Sub.S6237
