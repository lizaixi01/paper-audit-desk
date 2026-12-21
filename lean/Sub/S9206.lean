import Mathlib
import Audit.A8682

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9206

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

theorem w119_circ_zero : Audit.A8682.IsCirculation (0 : G.edgeSet → ℤ) := by
  intro v
  simp

theorem w119_circ_sub {f g : G.edgeSet → ℤ}
    (hf : Audit.A8682.IsCirculation f) (hg : Audit.A8682.IsCirculation g) :
    Audit.A8682.IsCirculation (f - g) := by
  intro v
  have h1 := hf v
  have h2 := hg v
  have ht : (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then (f - g) e else 0)
      = (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then f e else 0)
        - (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then g e else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : Audit.A8682.edgeTail e = v <;> simp [h, Pi.sub_apply]
  have hh : (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then (f - g) e else 0)
      = (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0)
        - (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then g e else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : Audit.A8682.edgeHead e = v <;> simp [h, Pi.sub_apply]
  rw [ht, hh, h1, h2]

theorem w119_circ_smul {f : G.edgeSet → ℤ} (lam : ℤ)
    (hf : Audit.A8682.IsCirculation f) :
    Audit.A8682.IsCirculation (lam • f) := by
  intro v
  have h1 := hf v
  have ht : (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then (lam • f) e else 0)
      = lam * (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then f e else 0) := by
    symm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : Audit.A8682.edgeTail e = v <;> simp [h, Pi.smul_apply]
  have hh : (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then (lam • f) e else 0)
      = lam * (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0) := by
    symm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : Audit.A8682.edgeHead e = v <;> simp [h, Pi.smul_apply]
  rw [ht, hh, h1]

theorem w119_out_ne {a b : V} (hab : a ≠ b) :
    (Sym2.mk a b : Sym2 V).out.1 ≠ (Sym2.mk a b : Sym2 V).out.2 := by
  intro h
  have hq := Quot.out_eq (Sym2.mk a b : Sym2 V)
  have hpair : Quot.out (Sym2.mk a b : Sym2 V)
      = ((Sym2.mk a b : Sym2 V).out.1, (Sym2.mk a b : Sym2 V).out.2) :=
    (Prod.mk.eta).symm
  rw [hpair, ← h] at hq
  have hax : a ∈ Sym2.mk (Sym2.mk a b : Sym2 V).out.1 (Sym2.mk a b : Sym2 V).out.1 := by
    have hm : a ∈ (Sym2.mk a b : Sym2 V) := Sym2.mem_iff.mpr (Or.inl rfl)
    rwa [← hq] at hm
  have hbx : b ∈ Sym2.mk (Sym2.mk a b : Sym2 V).out.1 (Sym2.mk a b : Sym2 V).out.1 := by
    have hm : b ∈ (Sym2.mk a b : Sym2 V) := Sym2.mem_iff.mpr (Or.inr rfl)
    rwa [← hq] at hm
  rw [Sym2.mem_iff] at hax hbx
  rcases hax with hax | hax <;> rcases hbx with hbx | hbx
  · exact hab (hax.trans hbx.symm)
  · exact hab (hax.trans hbx.symm)
  · exact hab (hax.trans hbx.symm)
  · exact hab (hax.trans hbx.symm)

theorem w119_out_swap (a b : V) :
    (Sym2.mk a b : Sym2 V).out = (a, b) ∨ (Sym2.mk a b : Sym2 V).out = (b, a) := by
  have h1 := Sym2.out_fst_mem (Sym2.mk a b : Sym2 V)
  have h2 := Sym2.out_snd_mem (Sym2.mk a b : Sym2 V)
  rw [Sym2.mem_iff] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · by_cases hab : a = b
    · subst hab; exact Or.inl (Prod.ext h1 h2)
    · exfalso; exact w119_out_ne hab (by rw [(Prod.ext h1 h2 : (Sym2.mk a b : Sym2 V).out = (a, a))])
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)
  · by_cases hab : a = b
    · subst hab; exact Or.inl (Prod.ext h1 h2)
    · exfalso; exact w119_out_ne hab (by rw [(Prod.ext h1 h2 : (Sym2.mk a b : Sym2 V).out = (b, b))])

theorem w119_tail_ne_head (e : G.edgeSet) :
    Audit.A8682.edgeTail e ≠ Audit.A8682.edgeHead e := by
  obtain ⟨q, hq⟩ := e
  have hq2 : q = Sym2.mk q.out.1 q.out.2 := (Quot.out_eq q).symm
  have hmem : q ∈ G.edgeSet := hq
  rw [hq2, SimpleGraph.mem_edgeSet] at hmem
  have hadj := hmem
  have hne : q.out.1 ≠ q.out.2 := hadj.ne
  show q.out.1 ≠ q.out.2
  exact hne

theorem w119_pos_outgoing {f : G.edgeSet → ℤ} (hf0 : ∀ e, 0 ≤ f e)
    (hfc : Audit.A8682.IsCirculation f) {v : V} {e0 : G.edgeSet}
    (hh : Audit.A8682.edgeHead e0 = v) (hpos : 0 < f e0) :
    ∃ e1 : G.edgeSet, Audit.A8682.edgeTail e1 = v ∧ 0 < f e1 := by
  by_contra hno
  push_neg at hno
  have hcirc := hfc v
  have hsum_in : 0 < ∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0 := by
    have hle : (if Audit.A8682.edgeHead e0 = v then f e0 else 0)
        ≤ ∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0 :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun e => if Audit.A8682.edgeHead e = v then f e else 0)
        (fun e _ => by by_cases h : Audit.A8682.edgeHead e = v <;> simp [h, hf0 e])
        (Finset.mem_univ e0)
    rw [if_pos hh] at hle
    exact lt_of_lt_of_le hpos hle
  have hsum_out : (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then f e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases h : Audit.A8682.edgeTail e = v
    · have h2 := hno e h
      rw [if_pos h]
      exact le_antisymm h2 (hf0 e)
    · rw [if_neg h]
  rw [hsum_out] at hcirc
  exact absurd hcirc.symm (ne_of_gt hsum_in)

theorem w119_exists_pos_edge {f : G.edgeSet → ℤ} (hf0 : ∀ e, 0 ≤ f e) (hne : f ≠ 0) :
    ∃ e : G.edgeSet, 0 < f e := by
  have h : ∃ e, f e ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hne (funext hc)
  obtain ⟨e, he⟩ := h
  exact ⟨e, lt_of_le_of_ne (hf0 e) (Ne.symm he)⟩

theorem w119_claim2_zero {r : ℕ} (f : G.edgeSet → ℤ) (hf : f = 0) :
    ∃ (lam : Fin r → ℤ) (C : Fin r → G.edgeSet → ℤ),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, lam i = 0 ∨ (Audit.A8682.IsCycleFlow (C i) ∧ ∀ e, 0 ≤ C i e)) ∧
      f = ∑ i : Fin r, lam i • C i := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => le_refl 0, fun i => Or.inl rfl, ?_⟩
  rw [hf]
  simp

theorem w119_peel {f C : G.edgeSet → ℤ} (hf0 : ∀ e, 0 ≤ f e)
    (hfc : Audit.A8682.IsCirculation f)
    (hC : Audit.A8682.IsCycleFlow C) (hC0 : ∀ e, 0 ≤ C e)
    (hC1 : ∀ e ∈ Audit.A8682.supp C, C e = 1)
    (hpos : ∀ e ∈ Audit.A8682.supp C, 0 < f e) :
    ∃ lam : ℤ, 0 < lam ∧ Audit.A8682.IsCirculation (f - lam • C) ∧
      (∀ e, 0 ≤ (f - lam • C) e) ∧
      Audit.A8682.supp (f - lam • C) ⊂ Audit.A8682.supp f := by
  obtain ⟨e0, he0S, he0min⟩ :=
    Finset.exists_min_image (Audit.A8682.supp C) f hC.2.1
  have hCzero : ∀ e : G.edgeSet, e ∉ Audit.A8682.supp C → C e = 0 := by
    intro e he
    by_cases h0 : C e = 0
    · exact h0
    · exfalso
      apply he
      simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h0
  have hnonneg : ∀ e, 0 ≤ (f - f e0 • C) e := by
    intro e
    by_cases he : e ∈ Audit.A8682.supp C
    · have hCe : C e = 1 := hC1 e he
      have hge : f e0 ≤ f e := he0min e he
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hCe, mul_one]
      exact sub_nonneg.mpr hge
    · have hCe : C e = 0 := hCzero e he
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hCe, mul_zero, sub_zero]
      exact hf0 e
  refine ⟨f e0, hpos e0 he0S, w119_circ_sub hfc (w119_circ_smul (f e0) hC.1), hnonneg, ?_⟩
  have hsub : Audit.A8682.supp (f - f e0 • C) ⊆ Audit.A8682.supp f := by
    intro e he
    have hne : (f - f e0 • C) e ≠ 0 := by
      have htmp := he
      simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and] at htmp
      exact htmp
    have hge : 0 ≤ (f - f e0 • C) e := hnonneg e
    simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hzero
    apply hne
    have hle : (f - f e0 • C) e ≤ 0 := by
      have h1 : (f - f e0 • C) e = -(f e0 * C e) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hzero]
        ring
      rw [h1]
      exact neg_nonpos.mpr (mul_nonneg (le_of_lt (hpos e0 he0S)) (hC0 e))
    exact le_antisymm hle hge
  rw [Finset.ssubset_iff]
  refine ⟨e0, ?_, ?_⟩
  · simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
    have hCe : C e0 = 1 := hC1 e0 he0S
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hCe, mul_one, sub_self]
    exact fun h => h rfl
  · rw [Finset.insert_subset_iff]
    refine ⟨?_, hsub⟩
    simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_of_gt (hpos e0 he0S)

theorem w119_indicator_cycle {S : Finset G.edgeSet}
    (hS : Audit.A8682.IsCycleEdgeSet S)
    (hbal : ∀ v : V, ((S.filter fun e => Audit.A8682.edgeTail e = v).card : ℤ)
      = ((S.filter fun e => Audit.A8682.edgeHead e = v).card : ℤ)) :
    ∃ C : G.edgeSet → ℤ, Audit.A8682.IsCycleFlow C ∧ (∀ e, 0 ≤ C e)
      ∧ (∀ e ∈ Audit.A8682.supp C, C e = 1) ∧ Audit.A8682.supp C = S := by
  have hsupp : Audit.A8682.supp (fun e => if e ∈ S then (1 : ℤ) else 0) = S := by
    ext e
    simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : e ∈ S <;> simp [h]
  have hsum : ∀ (g : G.edgeSet → V) (v : V),
      (∑ e : G.edgeSet, if g e = v then (if e ∈ S then (1 : ℤ) else 0) else 0)
        = ((S.filter fun e => g e = v).card : ℤ) := by
    intro g v
    have hpt : ∀ e : G.edgeSet,
        (if g e = v then (if e ∈ S then (1 : ℤ) else 0) else 0)
          = (if g e = v ∧ e ∈ S then (1 : ℤ) else 0) := by
      intro e
      by_cases h1 : g e = v <;> by_cases h2 : e ∈ S <;> simp [h1, h2]
    have h2 : (∑ e : G.edgeSet, if g e = v then (if e ∈ S then (1 : ℤ) else 0) else 0)
        = (∑ e : G.edgeSet, if g e = v ∧ e ∈ S then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl (fun e _ => hpt e)
    rw [h2, Finset.sum_boole]
    have hfeq : Finset.univ.filter (fun e => g e = v ∧ e ∈ S)
        = S.filter (fun e => g e = v) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [hfeq]
  refine ⟨fun e => if e ∈ S then (1 : ℤ) else 0, ⟨?_, ?_⟩, ?_, ?_, hsupp⟩
  · intro v
    rw [hsum Audit.A8682.edgeTail v, hsum Audit.A8682.edgeHead v, hbal v]
  · rw [hsupp]
    exact hS
  · intro e
    by_cases h : e ∈ S <;> simp [h]
  · intro e he
    rw [hsupp] at he
    simp [he]

theorem w119_exists_repeat {f : G.edgeSet → ℤ} (hf0 : ∀ e, 0 ≤ f e)
    (hfc : Audit.A8682.IsCirculation f) (hne : f ≠ 0) :
    ∃ (step : G.edgeSet → G.edgeSet) (u : ℕ → G.edgeSet) (i0 j0 : ℕ),
      (∀ n, u (n + 1) = step (u n)) ∧ (∀ n, 0 < f (u n)) ∧
      (∀ n, Audit.A8682.edgeTail (u (n + 1)) = Audit.A8682.edgeHead (u n)) ∧
      i0 < j0 ∧ Audit.A8682.edgeTail (u i0) = Audit.A8682.edgeTail (u j0) ∧
      ∀ a b : ℕ, i0 ≤ a → a < b → b < j0 →
        Audit.A8682.edgeTail (u a) ≠ Audit.A8682.edgeTail (u b) := by
  obtain ⟨e0, he0⟩ := w119_exists_pos_edge hf0 hne
  have hstep0 : ∀ e : G.edgeSet, ∃ e' : G.edgeSet,
      0 < f e → Audit.A8682.edgeTail e' = Audit.A8682.edgeHead e ∧ 0 < f e' := by
    intro e
    by_cases he : 0 < f e
    · obtain ⟨e', h1, h2⟩ := w119_pos_outgoing hf0 hfc rfl he
      exact ⟨e', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨e, fun h => absurd h he⟩
  choose step hstep using hstep0
  set u : ℕ → G.edgeSet := fun n => step^[n] e0 with hu
  have hsucc : ∀ n, u (n + 1) = step (u n) := by
    intro n
    simp only [hu]
    rw [Function.iterate_succ_apply']
  have hpos : ∀ n, 0 < f (u n) := by
    intro n
    induction n with
    | zero => simpa [hu] using he0
    | succ n ih =>
      rw [hsucc n]
      exact (hstep (u n) ih).2
  have htail : ∀ n, Audit.A8682.edgeTail (u (n + 1)) = Audit.A8682.edgeHead (u n) := by
    intro n
    rw [hsucc n]
    exact (hstep (u n) (hpos n)).1
  refine ⟨step, u, ?_⟩

  set x : ℕ → V := fun n => Audit.A8682.edgeTail (u n) with hx
  set N : ℕ := Fintype.card V with hN
  obtain ⟨i, j, hij, hrep⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) => x i.val) (by simp [hN])
  have hij2 : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hij (Fin.ext h))
  obtain ⟨a, b, hab, hle, hrepab⟩ : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ x a = x b := by
    rcases hij2 with hlt | hgt
    · exact ⟨i.val, j.val, hlt, by have := j.isLt; omega, hrep⟩
    · exact ⟨j.val, i.val, hgt, by have := i.isLt; omega, hrep.symm⟩
  have hPne : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ x p.1 = x p.2)).Nonempty := by
    refine ⟨(a, b), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hab, hrepab⟩
  obtain ⟨⟨i0, j0⟩, hmem, hmin⟩ :=
    Finset.exists_min_image ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ x p.1 = x p.2)) (fun p : ℕ × ℕ => p.2 - p.1) hPne
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨⟨hi0, hj0⟩, hi0j0, hrep0⟩ := hmem
  refine ⟨i0, j0, hsucc, hpos, htail, hi0j0, hrep0, ?_⟩
  intro a b ha hab hb
  intro hcontra
  have hmemab : (a, b) ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ x p.1 = x p.2) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hab, hcontra⟩
  have hle := hmin (a, b) hmemab
  simp only at hle
  omega

theorem w119_mem_tail (e : G.edgeSet) :
    Audit.A8682.edgeTail e ∈ (e : Sym2 V) := by
  have hq2 : (e : Sym2 V) = Sym2.mk (Audit.A8682.edgeTail e) (Audit.A8682.edgeHead e) := by
    have h := Quot.out_eq (e : Sym2 V)
    have hpair : Quot.out (e : Sym2 V)
        = ((e : Sym2 V).out.1, (e : Sym2 V).out.2) := (Prod.mk.eta).symm
    rw [hpair] at h
    exact h.symm
  rw [hq2, Sym2.mem_iff]
  exact Or.inl rfl

theorem w119_mem_head (e : G.edgeSet) :
    Audit.A8682.edgeHead e ∈ (e : Sym2 V) := by
  have hq2 : (e : Sym2 V) = Sym2.mk (Audit.A8682.edgeTail e) (Audit.A8682.edgeHead e) := by
    have h := Quot.out_eq (e : Sym2 V)
    have hpair : Quot.out (e : Sym2 V)
        = ((e : Sym2 V).out.1, (e : Sym2 V).out.2) := (Prod.mk.eta).symm
    rw [hpair] at h
    exact h.symm
  rw [hq2, Sym2.mem_iff]
  exact Or.inr rfl

theorem w119_mem_cases {e : G.edgeSet} {v : V} (hv : v ∈ (e : Sym2 V)) :
    v = Audit.A8682.edgeTail e ∨ v = Audit.A8682.edgeHead e := by
  have hq2 : (e : Sym2 V) = Sym2.mk (Audit.A8682.edgeTail e) (Audit.A8682.edgeHead e) := by
    have h := Quot.out_eq (e : Sym2 V)
    have hpair : Quot.out (e : Sym2 V)
        = ((e : Sym2 V).out.1, (e : Sym2 V).out.2) := (Prod.mk.eta).symm
    rw [hpair] at h
    exact h.symm
  rw [hq2, Sym2.mem_iff] at hv
  exact hv

theorem w119_cycle_from_repeat {f : G.edgeSet → ℤ}
    {u : ℕ → G.edgeSet} {i0 j0 : ℕ}
    (hpos : ∀ n, 0 < f (u n))
    (htail : ∀ n, Audit.A8682.edgeTail (u (n + 1)) = Audit.A8682.edgeHead (u n))
    (hi0j0 : i0 < j0)
    (hrep : Audit.A8682.edgeTail (u i0) = Audit.A8682.edgeTail (u j0))
    (hdist : ∀ a b : ℕ, i0 ≤ a → a < b → b < j0 →
      Audit.A8682.edgeTail (u a) ≠ Audit.A8682.edgeTail (u b)) :
    ∃ C : G.edgeSet → ℤ, Audit.A8682.IsCycleFlow C ∧ (∀ e, 0 ≤ C e)
      ∧ (∀ e ∈ Audit.A8682.supp C, C e = 1)
      ∧ (∀ e ∈ Audit.A8682.supp C, 0 < f e) := by
  set L : ℕ := j0 - i0 with hLdef
  have hL : 0 < L := by omega
  have hi0L : i0 + L = j0 := by omega
  have hxwrap : Audit.A8682.edgeTail (u (i0 + L)) = Audit.A8682.edgeTail (u i0) := by
    rw [hi0L]; exact hrep.symm
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have h1 : Audit.A8682.edgeTail (u (i0 + 1)) = Audit.A8682.edgeTail (u i0) := by
      have htmp : i0 + 1 = i0 + L := by omega
      rw [htmp]; exact hxwrap
    rw [htail i0] at h1
    exact w119_tail_ne_head (u i0) h1.symm
  set S : Finset G.edgeSet := Finset.image (fun k => u (i0 + k)) (Finset.range L) with hSdef
  have hmemS : ∀ k : ℕ, k < L → u (i0 + k) ∈ S := by
    intro k hk
    rw [hSdef]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  have hSeq : ∀ e : G.edgeSet, e ∈ S → ∃ k : ℕ, k < L ∧ u (i0 + k) = e := by
    intro e he
    rw [hSdef] at he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact ⟨k, Finset.mem_range.mp hk, rfl⟩
  have hxdist : ∀ a b : ℕ, a < L → b < L → a ≠ b →
      Audit.A8682.edgeTail (u (i0 + a)) ≠ Audit.A8682.edgeTail (u (i0 + b)) := by
    intro a b ha hb hne hcontra
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdist (i0 + a) (i0 + b) (by omega) (by omega) (by omega) hcontra
    · exact hdist (i0 + b) (i0 + a) (by omega) (by omega) (by omega) hcontra.symm
  have hedgedist : ∀ a b : ℕ, a < L → b < L → u (i0 + a) = u (i0 + b) → a = b := by
    intro a b ha hb heq
    by_contra hne
    have hcontra : Audit.A8682.edgeTail (u (i0 + a)) = Audit.A8682.edgeTail (u (i0 + b)) :=
      congrArg Audit.A8682.edgeTail heq
    exact hxdist a b ha hb hne hcontra
  set pred : ℕ → ℕ := fun k => if k = 0 then L - 1 else k - 1 with hpreddef
  have hpred_lt : ∀ k : ℕ, k < L → pred k < L := by
    intro k hk
    simp only [hpreddef]
    by_cases hk0 : k = 0 <;> simp [hk0] <;> omega
  have hprev : ∀ k : ℕ, k < L →
      Audit.A8682.edgeHead (u (i0 + pred k)) = Audit.A8682.edgeTail (u (i0 + k)) := by
    intro k hk
    by_cases hk0 : k = 0
    · have h1 : Audit.A8682.edgeHead (u (i0 + pred k))
          = Audit.A8682.edgeTail (u (i0 + pred k + 1)) := (htail (i0 + pred k)).symm
      have h2 : pred k = L - 1 := by simp [hpreddef, hk0]
      have h3 : i0 + pred k + 1 = i0 + L := by omega
      rw [h3, hxwrap] at h1
      have h4 : i0 + k = i0 := by omega
      rw [h4]
      exact h1
    · have h1 : Audit.A8682.edgeHead (u (i0 + pred k))
          = Audit.A8682.edgeTail (u (i0 + pred k + 1)) := (htail (i0 + pred k)).symm
      have h2 : pred k = k - 1 := by simp [hpreddef, hk0]
      have h3 : i0 + pred k + 1 = i0 + k := by omega
      rw [h3] at h1
      exact h1
  have hin_char : ∀ k k2 : ℕ, k < L → k2 < L →
      Audit.A8682.edgeHead (u (i0 + k2)) = Audit.A8682.edgeTail (u (i0 + k)) →
      k2 = pred k := by
    intro k k2 hk hk2 hhead
    have hhead2 : Audit.A8682.edgeHead (u (i0 + k2))
        = Audit.A8682.edgeTail (u (i0 + k2 + 1)) := (htail (i0 + k2)).symm
    rw [hhead2] at hhead
    by_cases hlt : k2 + 1 < L
    · have hkk : k2 + 1 = k := by
        by_contra hne
        exact hxdist (k2 + 1) k hlt hk hne hhead
      by_cases hk0 : k = 0
      · omega
      · have hpk : pred k = k - 1 := by simp [hpreddef, hk0]
        omega
    · have hEq : k2 + 1 = L := by omega
      have hhead3 : Audit.A8682.edgeTail (u (i0 + k2 + 1))
          = Audit.A8682.edgeTail (u i0) := by
        have htmp : i0 + k2 + 1 = i0 + L := by omega
        rw [htmp]; exact hxwrap
      rw [hhead3] at hhead
      by_cases hk0 : k = 0
      · have hpk : pred k = L - 1 := by simp [hpreddef, hk0]
        omega
      · exfalso
        exact hxdist 0 k hL hk (Ne.symm hk0) hhead
  have hout_char : ∀ k k2 : ℕ, k < L → k2 < L →
      Audit.A8682.edgeTail (u (i0 + k2)) = Audit.A8682.edgeTail (u (i0 + k)) →
      k2 = k := by
    intro k k2 hk hk2 htail2
    by_contra hne
    exact hxdist k2 k hk2 hk hne htail2
  have hheadW : ∀ (t : ℕ) (v : V), t < L →
      v = Audit.A8682.edgeHead (u (i0 + t)) →
      ∃ k : ℕ, k < L ∧ v = Audit.A8682.edgeTail (u (i0 + k)) := by
    intro t v ht hv
    by_cases hlt : t + 1 < L
    · refine ⟨t + 1, hlt, ?_⟩
      rw [hv]
      have h1 : Audit.A8682.edgeHead (u (i0 + t))
          = Audit.A8682.edgeTail (u (i0 + t + 1)) := (htail (i0 + t)).symm
      have h2 : i0 + (t + 1) = i0 + t + 1 := by omega
      rw [h2]
      exact h1
    · refine ⟨0, hL, ?_⟩
      rw [hv]
      have h1 : Audit.A8682.edgeHead (u (i0 + t))
          = Audit.A8682.edgeTail (u (i0 + t + 1)) := (htail (i0 + t)).symm
      have h2 : i0 + t + 1 = i0 + L := by omega
      rw [h2, hxwrap] at h1
      simpa using h1
  have hbal : ∀ v : V, ((S.filter fun e => Audit.A8682.edgeTail e = v).card : ℤ)
      = ((S.filter fun e => Audit.A8682.edgeHead e = v).card : ℤ) := by
    intro v
    by_cases hv : ∃ k : ℕ, k < L ∧ v = Audit.A8682.edgeTail (u (i0 + k))
    · obtain ⟨k, hk, rfl⟩ := hv
      have hout : S.filter (fun e => Audit.A8682.edgeTail e = Audit.A8682.edgeTail (u (i0 + k)))
          = {u (i0 + k)} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨hmemS k hk, rfl⟩
        · intro e he
          simp only [Finset.mem_filter] at he
          obtain ⟨k2, hk2, rfl⟩ := hSeq e he.1
          have hkk : k2 = k := hout_char k k2 hk hk2 he.2
          rw [hkk]
      have hin : S.filter (fun e => Audit.A8682.edgeHead e = Audit.A8682.edgeTail (u (i0 + k)))
          = {u (i0 + pred k)} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨hmemS (pred k) (hpred_lt k hk), hprev k hk⟩
        · intro e he
          simp only [Finset.mem_filter] at he
          obtain ⟨k2, hk2, rfl⟩ := hSeq e he.1
          have hkk : k2 = pred k := hin_char k k2 hk hk2 he.2
          rw [hkk]
      rw [hout, hin]
      simp
    · have hcon : ∀ k : ℕ, k < L → v ≠ Audit.A8682.edgeTail (u (i0 + k)) := by
        intro k hk hEq
        exact hv ⟨k, hk, hEq⟩
      have hout : S.filter (fun e => Audit.A8682.edgeTail e = v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [Finset.mem_filter] at he
        obtain ⟨k, hk, rfl⟩ := hSeq e he.1
        exact hcon k hk he.2.symm
      have hin : S.filter (fun e => Audit.A8682.edgeHead e = v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [Finset.mem_filter] at he
        obtain ⟨k, hk, rfl⟩ := hSeq e he.1
        obtain ⟨k2, hk2, hk2v⟩ := hheadW k v hk he.2.symm
        exact hcon k2 hk2 hk2v
      rw [hout, hin]
  have hcycle : Audit.A8682.IsCycleEdgeSet S := by
    refine ⟨⟨u i0, hmemS 0 hL⟩, ?_, ?_⟩
    · intro v
      by_cases hv : ∃ k : ℕ, k < L ∧ v = Audit.A8682.edgeTail (u (i0 + k))
      · obtain ⟨k, hk, rfl⟩ := hv
        right
        have hinc : Audit.A8682.incidentEdges S (Audit.A8682.edgeTail (u (i0 + k)))
            = {u (i0 + k), u (i0 + pred k)} := by
          ext e
          simp only [Audit.A8682.incidentEdges, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro he
            obtain ⟨k2, hk2, rfl⟩ := hSeq e he.1
            rcases w119_mem_cases he.2 with hcase | hcase
            · left
              have hkk : k2 = k := hout_char k k2 hk hk2 hcase.symm
              rw [hkk]
            · right
              have hkk : k2 = pred k := hin_char k k2 hk hk2 hcase.symm
              rw [hkk]
          · intro he
            rcases he with rfl | rfl
            · exact ⟨hmemS k hk, w119_mem_tail _⟩
            · exact ⟨hmemS (pred k) (hpred_lt k hk), by rw [← hprev k hk]; exact w119_mem_head _⟩
        rw [hinc]
        have hne : u (i0 + k) ≠ u (i0 + pred k) := by
          intro hEq
          have hkk : k = pred k := hedgedist k (pred k) hk (hpred_lt k hk) hEq
          by_cases hk0 : k = 0
          · have hpk : pred k = L - 1 := by simp [hpreddef, hk0]
            omega
          · have hpk : pred k = k - 1 := by simp [hpreddef, hk0]
            omega
        exact Finset.card_pair hne
      · have hcon : ∀ k : ℕ, k < L → v ≠ Audit.A8682.edgeTail (u (i0 + k)) := by
          intro k hk hEq
          exact hv ⟨k, hk, hEq⟩
        left
        have hinc : Audit.A8682.incidentEdges S v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [Audit.A8682.incidentEdges, Finset.mem_filter] at he
          obtain ⟨k, hk, rfl⟩ := hSeq e he.1
          rcases w119_mem_cases he.2 with hcase | hcase
          · exact hcon k hk hcase
          · obtain ⟨k2, hk2, hk2v⟩ := hheadW k v hk hcase
            exact hcon k2 hk2 hk2v
        rw [hinc]
        simp
    · intro u1 hu1 u2 hu2
      have hmemW : ∀ v : V, (Audit.A8682.incidentEdges S v).card ≠ 0 →
          ∃ k : ℕ, k < L ∧ v = Audit.A8682.edgeTail (u (i0 + k)) := by
        intro v hcard
        by_contra hcon
        have hcon2 : ∀ k : ℕ, k < L → v ≠ Audit.A8682.edgeTail (u (i0 + k)) := by
          intro k hk hEq
          exact hcon ⟨k, hk, hEq⟩
        apply hcard
        have hinc : Audit.A8682.incidentEdges S v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [Audit.A8682.incidentEdges, Finset.mem_filter] at he
          obtain ⟨k, hk, rfl⟩ := hSeq e he.1
          rcases w119_mem_cases he.2 with hcase | hcase
          · exact hcon2 k hk hcase
          · obtain ⟨k2, hk2, hk2v⟩ := hheadW k v hk hcase
            exact hcon2 k2 hk2 hk2v
        rw [hinc]
        simp
      obtain ⟨a, ha, rfl⟩ := hmemW u1 hu1
      obtain ⟨b, hb, rfl⟩ := hmemW u2 hu2
      have hstep : ∀ m : ℕ, m < L →
          (∃ e ∈ S, Audit.A8682.edgeTail (u (i0 + m)) ∈ (e : Sym2 V) ∧
            Audit.A8682.edgeTail (u (i0 + m + 1)) ∈ (e : Sym2 V)) := by
        intro m hm
        refine ⟨u (i0 + m), hmemS m hm, w119_mem_tail _, ?_⟩
        rw [htail (i0 + m)]
        exact w119_mem_head _
      have hchain : ∀ a d : ℕ, a + d ≤ L →
          Relation.ReflTransGen
            (fun x y : V => ∃ e ∈ S, x ∈ (e : Sym2 V) ∧ y ∈ (e : Sym2 V))
            (Audit.A8682.edgeTail (u (i0 + a))) (Audit.A8682.edgeTail (u (i0 + (a + d)))) := by
        intro a d
        induction d with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ d ih =>
          intro had
          have h1 := ih (by omega : a + d ≤ L)
          have h2 : Relation.ReflTransGen
              (fun x y : V => ∃ e ∈ S, x ∈ (e : Sym2 V) ∧ y ∈ (e : Sym2 V))
              (Audit.A8682.edgeTail (u (i0 + (a + d))))
              (Audit.A8682.edgeTail (u (i0 + (a + d) + 1))) :=
            Relation.ReflTransGen.single (hstep (a + d) (by omega))
          exact h1.trans h2
      by_cases hab : a ≤ b
      · have hEq : a + (b - a) = b := by omega
        have h := hchain a (b - a) (by omega)
        rw [hEq] at h
        exact h
      · have h1 := hchain a (L - a) (by omega)
        have hEq1 : a + (L - a) = L := by omega
        rw [hEq1] at h1
        have h2 := hchain 0 b (by omega)
        have hEq2 : (0 : ℕ) + b = b := by omega
        rw [hEq2] at h2
        have hwrap : Audit.A8682.edgeTail (u (i0 + L)) = Audit.A8682.edgeTail (u (i0 + 0)) := by
          rw [hxwrap]
          simp
        rw [hwrap] at h1
        exact h1.trans h2
  obtain ⟨C, hC, hC0, hC1, hsupp⟩ := w119_indicator_cycle hcycle hbal
  refine ⟨C, hC, hC0, hC1, ?_⟩
  intro e he
  rw [hsupp] at he
  obtain ⟨k, hk, rfl⟩ := hSeq e he
  exact hpos (i0 + k)

theorem w119_exists_cycle_flow {f : G.edgeSet → ℤ} (hf0 : ∀ e, 0 ≤ f e)
    (hfc : Audit.A8682.IsCirculation f) (hne : f ≠ 0) :
    ∃ C : G.edgeSet → ℤ, Audit.A8682.IsCycleFlow C ∧ (∀ e, 0 ≤ C e)
      ∧ (∀ e ∈ Audit.A8682.supp C, C e = 1)
      ∧ (∀ e ∈ Audit.A8682.supp C, 0 < f e) := by
  obtain ⟨step, u, i0, j0, hsucc, hpos, htail, hi0j0, hrep, hdist⟩ :=
    w119_exists_repeat hf0 hfc hne
  exact w119_cycle_from_repeat hpos htail hi0j0 hrep hdist

theorem w119_peel_step {f : G.edgeSet → ℤ} (hf0 : ∀ e, 0 ≤ f e)
    (hfc : Audit.A8682.IsCirculation f) (hne : f ≠ 0) :
    ∃ (C : G.edgeSet → ℤ) (lam : ℤ) (f' : G.edgeSet → ℤ),
      0 < lam ∧ Audit.A8682.IsCycleFlow C ∧ (∀ e, 0 ≤ C e) ∧
      (∀ e ∈ Audit.A8682.supp C, C e = 1) ∧
      Audit.A8682.IsCirculation f' ∧ (∀ e, 0 ≤ f' e) ∧
      Audit.A8682.supp f' ⊂ Audit.A8682.supp f ∧ f = lam • C + f' := by
  obtain ⟨C, hC, hC0, hC1, hpos⟩ := w119_exists_cycle_flow hf0 hfc hne
  obtain ⟨lam, hlam, hcirc, hnonneg, hsub⟩ := w119_peel hf0 hfc hC hC0 hC1 hpos
  refine ⟨C, lam, f - lam • C, hlam, hC, hC0, hC1, hcirc, hnonneg, hsub, ?_⟩
  rw [add_comm (lam • C) (f - lam • C), sub_add_cancel]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

def w126_IsCircReal (f : G.edgeSet → ℝ) : Prop :=
  ∀ v : V, (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then f e else 0)
    = (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0)

open scoped Classical in
noncomputable def w126_treeEdges (T : SimpleGraph V) : Finset G.edgeSet :=
  Finset.univ.filter (fun e => (e : Sym2 V) ∈ T.edgeSet)

theorem w126_treeEdges_card {T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G) :
    (w126_treeEdges (G := G) T).card = Fintype.card V - 1 := by
  classical
  have htree : T.edgeSet.ncard + 1 = Nat.card V := hT.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at htree
  have hcardT : Fintype.card T.edgeSet = Fintype.card V - 1 := by
    have hnc : Nat.card T.edgeSet = T.edgeSet.ncard := Nat.card_coe_set_eq _
    rw [Nat.card_eq_fintype_card] at hnc
    omega
  have hbij : Fintype.card {e : G.edgeSet // e ∈ w126_treeEdges (G := G) T}
      = Fintype.card T.edgeSet := by
    apply Fintype.card_congr
    refine ⟨fun e => ⟨e.1.1, ?_⟩, fun s => ⟨⟨s.1, ?_⟩, ?_⟩, ?_, ?_⟩
    · have hm := e.2
      simp only [w126_treeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    · have hq : s.1 = Sym2.mk s.1.out.1 s.1.out.2 := (Quot.out_eq s.1).symm
      have hs2 : Sym2.mk s.1.out.1 s.1.out.2 ∈ T.edgeSet := by
        rw [← hq]
        exact s.2
      have hadj : T.Adj s.1.out.1 s.1.out.2 := (SimpleGraph.mem_edgeSet T).mp hs2
      rw [hq]
      exact (SimpleGraph.mem_edgeSet G).mpr (hTG hadj)
    · simp only [w126_treeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact s.2
    · intro e
      apply Subtype.ext
      apply Subtype.ext
      rfl
    · intro s
      apply Subtype.ext
      rfl
  have hcoe : (w126_treeEdges (G := G) T).card
      = Fintype.card {e : G.edgeSet // e ∈ w126_treeEdges (G := G) T} := by
    rw [Fintype.card_coe]
  rw [hcoe, hbij, hcardT]

noncomputable def w126_cotree (T : SimpleGraph V) : Finset G.edgeSet :=
  Finset.univ \ w126_treeEdges (G := G) T

theorem w126_cotree_card {T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G)
    {r : ℕ} (hr : Audit.A8682.HasCycleRank (G := G) r) :
    (w126_cotree (G := G) T).card = r := by
  classical
  obtain ⟨hconn, hreq⟩ := hr
  have htree := w126_treeEdges_card (G := G) hT hTG
  have hpart : (w126_cotree (G := G) T).card
      = Fintype.card G.edgeSet - (w126_treeEdges (G := G) T).card := by
    rw [w126_cotree, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hV : 1 ≤ Fintype.card V := by
    exact Fintype.card_pos_iff.mpr hconn.nonempty
  have hE : Fintype.card V - 1 ≤ Fintype.card G.edgeSet := by
    rw [← htree]
    exact Finset.card_le_univ _
  have hco : (w126_cotree (G := G) T).card
      = Fintype.card G.edgeSet - (Fintype.card V - 1) := by omega
  rw [hco]
  have hsub1 : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by
    rw [Nat.cast_sub hV]
    simp
  have hcast : ((Fintype.card G.edgeSet - (Fintype.card V - 1) : ℕ) : ℤ)
      = (Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ) + 1 := by
    rw [Nat.cast_sub hE, hsub1]
    ring
  have hfin : Fintype.card G.edgeSet - (Fintype.card V - 1) = r := by
    have h := hcast
    rw [hreq] at h
    exact_mod_cast h
  exact hfin

theorem w126_li_triangular {m : ℕ} {C : Fin m → G.edgeSet → ℝ} {e : Fin m → G.edgeSet}
    (h1 : ∀ i, C i (e i) = 1) (h0 : ∀ i j, i < j → C j (e i) = 0) :
    LinearIndependent ℝ C := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  induction s using Finset.strongInduction with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have hi0 : s.min' hs ∈ s := Finset.min'_mem s hs
      have hmin : ∀ b ∈ s, s.min' hs ≤ b := fun b hb => Finset.min'_le s b hb
      set i0 := s.min' hs with hi0def
      have hval : g i0 * C i0 (e i0) = 0 := by
        have happly := congrFun hsum (e i0)
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at happly
        rw [Finset.sum_eq_single i0] at happly
        · exact happly
        · intro j hj hj0
          have hlt : i0 < j := by
            have hle := hmin j hj
            rcases lt_or_eq_of_le hle with h | h
            · exact h
            · exact absurd h.symm hj0
          rw [h0 i0 j hlt, mul_zero]
        · intro hni
          exact absurd hi0 hni
      rw [h1 i0, mul_one] at hval
      by_cases hi0i : i = i0
      · rw [hi0i]; exact hval
      · have hsum2 : ∑ j ∈ s.erase i0, g j • C j = 0 := by
          have hsplit := Finset.sum_erase_add (s := s) (f := fun j => g j • C j) hi0
          rw [← hsplit] at hsum
          have hterm : g i0 • C i0 = 0 := by
            simp [hval]
          rw [hterm, add_zero] at hsum
          exact hsum
        have hcard : (s.erase i0).card < s.card := Finset.card_erase_lt_of_mem hi0
        exact ih (s.erase i0) (Finset.erase_ssubset hi0) hsum2
          (Finset.mem_erase.mpr ⟨hi0i, hi⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      rw [hs] at hi
      exact absurd hi (Finset.notMem_empty i)

noncomputable def w126_inc (S : Finset G.edgeSet) (v : V) : ℕ :=
  (S.filter (fun e : G.edgeSet => v ∈ e.1)).card

theorem w126_deg_sum (S : Finset G.edgeSet) :
    ∑ v : V, w126_inc S v = 2 * S.card := by
  have h1 : ∀ v : V, w126_inc S v
      = ∑ e ∈ S, (if v ∈ (e : Sym2 V) then 1 else 0) := by
    intro v
    rw [w126_inc, Finset.card_filter]
  have h2 : ∀ e : G.edgeSet,
      (∑ v : V, if v ∈ (e : Sym2 V) then (1 : ℕ) else 0) = 2 := by
    intro e
    have hsupp : ∀ v : V, v ∉ ({Audit.A8682.edgeTail e, Audit.A8682.edgeHead e} : Finset V) →
        (if v ∈ (e : Sym2 V) then (1 : ℕ) else 0) = 0 := by
      intro v hv
      by_cases hmem : v ∈ (e : Sym2 V)
      · exfalso
        apply hv
        rcases w119_mem_cases hmem with h | h
        · rw [h]
          exact Finset.mem_insert_self _ _
        · rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [if_neg hmem]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hsupp v hv),
      Finset.sum_insert, Finset.sum_singleton]
    · simp [w119_mem_tail e, w119_mem_head e]
    · simp [w119_tail_ne_head e]
  calc ∑ v : V, w126_inc S v
      = ∑ v : V, ∑ e ∈ S, (if v ∈ (e : Sym2 V) then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun v _ => h1 v)
    _ = ∑ e ∈ S, ∑ v : V, (if v ∈ (e : Sym2 V) then (1 : ℕ) else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ S, 2 := Finset.sum_congr rfl (fun e _ => h2 e)
    _ = 2 * S.card := by simp [Finset.sum_const, mul_comm]

noncomputable def w126_sym2set (S : Finset G.edgeSet) : Set (Sym2 V) :=
  (fun e : G.edgeSet => (e : Sym2 V)) '' (S : Set G.edgeSet)

open scoped Classical in
noncomputable def w126_incVerts (S : Finset G.edgeSet) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ S, v ∈ e.1)

theorem w126_acyclic_bound {S : Finset G.edgeSet} {T : SimpleGraph V}
    (hTac : T.IsAcyclic) (hTG : T ≤ G)
    (hsub : ∀ e ∈ S, (e : Sym2 V) ∈ T.edgeSet)
    (hW : (w126_incVerts S).Nonempty) :
    S.card + 1 ≤ (w126_incVerts S).card := by
  classical
  set H : SimpleGraph ↥(w126_incVerts S : Set V) :=
    SimpleGraph.induce (w126_incVerts S : Set V) T with hHdef
  have hHac : H.IsAcyclic := hTac.induce (w126_incVerts S : Set V)
  obtain ⟨v0, hv0⟩ := hW
  haveI hWne : Nonempty ↥(w126_incVerts S : Set V) := ⟨⟨v0, hv0⟩⟩
  have hbound := hHac.ncard_edgeSet_add_one_le_card
  have hcardW : Nat.card ↥(w126_incVerts S : Set V) = (w126_incVerts S).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  have hsubimg : w126_sym2set S ⊆
      Sym2.map (fun x : ↥(w126_incVerts S : Set V) => (x : V)) '' H.edgeSet := by
    intro y hy
    rw [w126_sym2set, Set.mem_image] at hy
    obtain ⟨e, heS, hey⟩ := hy
    have heS' : e ∈ S := Finset.mem_coe.mp heS
    have hmem1 : (e : Sym2 V).out.1 ∈ w126_incVerts S := by
      rw [w126_incVerts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, e, heS', ?_⟩
      exact Sym2.out_fst_mem _
    have hmem2 : (e : Sym2 V).out.2 ∈ w126_incVerts S := by
      rw [w126_incVerts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, e, heS', ?_⟩
      exact Sym2.out_snd_mem _
    have hTadj : T.Adj ((e : Sym2 V).out.1) ((e : Sym2 V).out.2) := by
      have hmem : (e : Sym2 V) ∈ T.edgeSet := hsub e heS'
      have hq : (e : Sym2 V) = Sym2.mk ((e : Sym2 V).out.1) ((e : Sym2 V).out.2) :=
        (Quot.out_eq (e : Sym2 V)).symm
      rw [hq] at hmem
      exact (SimpleGraph.mem_edgeSet T).mp hmem
    refine ⟨Sym2.mk ⟨(e : Sym2 V).out.1, hmem1⟩ ⟨(e : Sym2 V).out.2, hmem2⟩, ?_, ?_⟩
    · apply (SimpleGraph.mem_edgeSet H).mpr
      rw [hHdef, SimpleGraph.induce_adj]
      exact hTadj
    · have hmap : Sym2.map (fun x : ↥(w126_incVerts S : Set V) => (x : V))
          (Sym2.mk ⟨(e : Sym2 V).out.1, hmem1⟩ ⟨(e : Sym2 V).out.2, hmem2⟩)
          = (e : Sym2 V) := by
        rw [Sym2.map_mk]
        exact Quot.out_eq (e : Sym2 V)
      rw [hmap]
      exact hey
  have hle : S.card ≤ H.edgeSet.ncard := by
    have hinj : Function.Injective
        (Sym2.map (fun x : ↥(w126_incVerts S : Set V) => (x : V))) :=
      Sym2.map.injective Subtype.val_injective
    have h1 : (Sym2.map (fun x : ↥(w126_incVerts S : Set V) => (x : V)) '' H.edgeSet).ncard
        = H.edgeSet.ncard :=
      Set.ncard_image_of_injective H.edgeSet hinj
    have h2 : (w126_sym2set S).ncard = S.card := by
      rw [w126_sym2set, Set.ncard_image_of_injective (S : Set G.edgeSet)
        Subtype.val_injective, Set.ncard_coe_finset]
    have h3 : (w126_sym2set S).ncard ≤
        (Sym2.map (fun x : ↥(w126_incVerts S : Set V) => (x : V)) '' H.edgeSet).ncard :=
      Set.ncard_le_ncard hsubimg (Set.toFinite _)
    omega
  rw [hcardW] at hbound
  omega

theorem w126_leaf {S : Finset G.edgeSet} {T : SimpleGraph V}
    (hTac : T.IsAcyclic) (hTG : T ≤ G) (hS : S.Nonempty)
    (hsub : ∀ e ∈ S, (e : Sym2 V) ∈ T.edgeSet) :
    ∃ v : V, w126_inc S v = 1 := by
  classical
  by_contra hne
  push_neg at hne
  have hW : (w126_incVerts S).Nonempty := by
    obtain ⟨e, heS⟩ := hS
    refine ⟨Audit.A8682.edgeTail e, ?_⟩
    rw [w126_incVerts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, e, heS, w119_mem_tail e⟩
  have hbound := w126_acyclic_bound hTac hTG hsub hW
  have hsumW : ∑ v ∈ w126_incVerts S, w126_inc S v = 2 * S.card := by
    have h1 := w126_deg_sum (G := G) S
    have h2 : ∑ v ∈ w126_incVerts S, w126_inc S v = ∑ v : V, w126_inc S v := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hvW
      have hne0 : (S.filter (fun e : G.edgeSet => v ∈ e.1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e heS
        by_contra hmem
        exact hvW (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, heS, hmem⟩)
      rw [w126_inc, hne0]
    rw [h2, h1]
  have hge : ∀ v ∈ w126_incVerts S, 2 ≤ w126_inc S v := by
    intro v hvW
    have hvW' : ∃ e ∈ S, v ∈ (e : Sym2 V) := by
      have hv := hvW
      rw [w126_incVerts, Finset.mem_filter] at hv
      exact hv.2
    obtain ⟨e, heS, hve⟩ := hvW'
    have h1 : 1 ≤ w126_inc S v := by
      rw [w126_inc, Finset.one_le_card]
      exact ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩⟩
    have hne1 := hne v
    omega
  have hle : 2 * (w126_incVerts S).card ≤ 2 * S.card := by
    calc 2 * (w126_incVerts S).card = ∑ v ∈ w126_incVerts S, 2 := by
          simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v ∈ w126_incVerts S, w126_inc S v := Finset.sum_le_sum hge
      _ = 2 * S.card := hsumW
  omega

theorem w126_circ_tree_zero {T : SimpleGraph V}
    (hTac : T.IsAcyclic) (hTG : T ≤ G)
    {f : G.edgeSet → ℝ} (hfc : w126_IsCircReal f)
    (hsupp : ∀ e : G.edgeSet, (e : Sym2 V) ∉ T.edgeSet → f e = 0) :
    f = 0 := by
  classical
  by_contra hne
  have hSne : (Finset.univ.filter (fun e => f e ≠ 0)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    apply hne
    funext e
    have hnot : e ∉ Finset.univ.filter (fun e => f e ≠ 0) := by
      rw [hcon]
      exact Finset.notMem_empty e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact not_not.mp hnot
  set S : Finset G.edgeSet := Finset.univ.filter (fun e => f e ≠ 0) with hSdef
  have hsub : ∀ e ∈ S, (e : Sym2 V) ∈ T.edgeSet := by
    intro e he
    by_contra hnot
    have hfe : f e = 0 := hsupp e hnot
    have he' : e ∈ S := he
    rw [hSdef, Finset.mem_filter] at he'
    exact he'.2 hfe
  obtain ⟨v, hv⟩ := w126_leaf hTac hTG hSne hsub
  have hcard1 : (S.filter (fun e : G.edgeSet => v ∈ e.1)).card = 1 := hv
  rw [Finset.card_eq_one] at hcard1
  obtain ⟨e0, he0⟩ := hcard1
  have he0S : e0 ∈ S := by
    have hm : e0 ∈ S.filter (fun e : G.edgeSet => v ∈ e.1) := by
      rw [he0]
      exact Finset.mem_singleton_self e0
    exact (Finset.mem_filter.mp hm).1
  have he0v : v ∈ (e0 : Sym2 V) := by
    have hm : e0 ∈ S.filter (fun e : G.edgeSet => v ∈ e.1) := by
      rw [he0]
      exact Finset.mem_singleton_self e0
    exact (Finset.mem_filter.mp hm).2
  have hfe0 : f e0 ≠ 0 := by
    have hm := he0S
    rw [hSdef, Finset.mem_filter] at hm
    exact hm.2
  have hmem_of_ne : ∀ e : G.edgeSet, e ≠ e0 → Audit.A8682.edgeHead e = v → f e = 0 := by
    intro e hne0 hh
    by_contra hfe
    have hmem : e ∈ S.filter (fun e : G.edgeSet => v ∈ e.1) := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · rw [hSdef, Finset.mem_filter]
        exact ⟨Finset.mem_univ e, hfe⟩
      · rw [← hh]
        exact w119_mem_head e
    rw [he0] at hmem
    exact hne0 (Finset.mem_singleton.mp hmem)
  have hmem_of_ne' : ∀ e : G.edgeSet, e ≠ e0 → Audit.A8682.edgeTail e = v → f e = 0 := by
    intro e hne0 ht
    by_contra hfe
    have hmem : e ∈ S.filter (fun e : G.edgeSet => v ∈ e.1) := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · rw [hSdef, Finset.mem_filter]
        exact ⟨Finset.mem_univ e, hfe⟩
      · rw [← ht]
        exact w119_mem_tail e
    rw [he0] at hmem
    exact hne0 (Finset.mem_singleton.mp hmem)
  have hsum_in : (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0)
      = (if Audit.A8682.edgeHead e0 = v then f e0 else 0) := by
    apply Finset.sum_eq_single e0
    · intro e _ hne0
      by_cases hh : Audit.A8682.edgeHead e = v
      · rw [if_pos hh, hmem_of_ne e hne0 hh]
      · rw [if_neg hh]
    · intro hni
      exact absurd (Finset.mem_univ e0) hni
  have hsum_out : (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then f e else 0)
      = (if Audit.A8682.edgeTail e0 = v then f e0 else 0) := by
    apply Finset.sum_eq_single e0
    · intro e _ hne0
      by_cases ht : Audit.A8682.edgeTail e = v
      · rw [if_pos ht, hmem_of_ne' e hne0 ht]
      · rw [if_neg ht]
    · intro hni
      exact absurd (Finset.mem_univ e0) hni
  have hcirc := hfc v
  rw [hsum_in, hsum_out] at hcirc
  rcases w119_mem_cases he0v with hcase | hcase
  · have hhead : Audit.A8682.edgeHead e0 ≠ v := by
      rw [hcase]
      exact Ne.symm (w119_tail_ne_head e0)
    rw [if_neg hhead, if_pos hcase.symm] at hcirc
    exact hfe0 hcirc
  · have htail : Audit.A8682.edgeTail e0 ≠ v := by
      rw [hcase]
      exact w119_tail_ne_head e0
    rw [if_pos hcase.symm, if_neg htail] at hcirc
    exact hfe0 hcirc.symm

theorem w126_circ_int_to_real {f : G.edgeSet → ℤ} (hf : Audit.A8682.IsCirculation f) :
    w126_IsCircReal (fun e => (f e : ℝ)) := by
  intro v
  have hcast : ∀ (g : G.edgeSet → V),
      (∑ e : G.edgeSet, if g e = v then ((f e : ℝ)) else 0)
        = ((∑ e : G.edgeSet, if g e = v then f e else 0 : ℤ) : ℝ) := by
    intro g
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : g e = v <;> simp [h]
  rw [hcast, hcast, hf v]

theorem w126_peel_decomp {f : G.edgeSet → ℤ} (hf0 : ∀ e, 0 ≤ f e)
    (hfc : Audit.A8682.IsCirculation f) :
    ∃ m : ℕ, ∃ (lam : Fin m → ℤ) (C : Fin m → G.edgeSet → ℤ) (e : Fin m → G.edgeSet),
      (∀ i, 0 < lam i) ∧
      (∀ i, Audit.A8682.IsCycleFlow (C i) ∧ ∀ e, 0 ≤ C i e) ∧
      (∀ i, C i (e i) = 1) ∧
      (∀ i j, i < j → C j (e i) = 0) ∧
      f = ∑ i : Fin m, lam i • C i := by
  have key : ∀ n : ℕ, ∀ f : G.edgeSet → ℤ, (∀ e, 0 ≤ f e) →
      Audit.A8682.IsCirculation f → (Audit.A8682.supp f).card = n →
      ∃ m : ℕ, ∃ (lam : Fin m → ℤ) (C : Fin m → G.edgeSet → ℤ) (e : Fin m → G.edgeSet),
        (∀ i, 0 < lam i) ∧
        (∀ i, Audit.A8682.IsCycleFlow (C i) ∧ ∀ e, 0 ≤ C i e) ∧
        (∀ i, C i (e i) = 1) ∧
        (∀ i j, i < j → C j (e i) = 0) ∧
        f = ∑ i : Fin m, lam i • C i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf0 hfc hcard
      by_cases hf : f = 0
      · refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i j => Fin.elim0 i, ?_⟩
        rw [hf]
        simp
      · obtain ⟨C0, lam0, f', hlam0, hC0, hC00, hC01, hcirc', hnonneg', hsub, hfeq⟩ :=
          w119_peel_step hf0 hfc hf
        have hcard' : (Audit.A8682.supp f').card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        obtain ⟨m', lam', C', e', hlam', hC', hCe', htri', hsum'⟩ :=
          ih (Audit.A8682.supp f').card hcard' f' hnonneg' hcirc' rfl
        obtain ⟨e0, he0f, he0f'⟩ := Finset.exists_of_ssubset hsub
        have he0C : e0 ∈ Audit.A8682.supp C0 := by
          by_contra hnot
          have hC0e : C0 e0 = 0 := by
            by_contra hne
            exact hnot (by
              simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hne)
          have hf'e : f' e0 ≠ 0 := by
            have hf0e : f e0 ≠ 0 := by
              have htmp := he0f
              simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and] at htmp
              exact htmp
            have hval := congrFun hfeq e0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hC0e, mul_zero] at hval
            have heq : f' e0 = f e0 := by omega
            rw [heq]
            exact hf0e
          exact he0f' (by
            simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hf'e)
        have hC0e1 : C0 e0 = 1 := hC01 e0 he0C
        have hsuppC : ∀ k : Fin m', ∀ e : G.edgeSet, C' k e ≠ 0 → e ∈ Audit.A8682.supp f' := by
          intro k e hne
          have hpos : 0 < C' k e := lt_of_le_of_ne ((hC' k).2 e) (Ne.symm hne)
          have hsum_ge : lam' k * C' k e ≤ f' e := by
            have h2 := congrFun hsum' e
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
            have hle := Finset.single_le_sum (s := Finset.univ)
              (f := fun i => lam' i * C' i e)
              (fun i _ => mul_nonneg (le_of_lt (hlam' i)) ((hC' i).2 e))
              (Finset.mem_univ k)
            rw [h2]
            exact hle
          have hposf : 0 < f' e := lt_of_lt_of_le (mul_pos (hlam' k) hpos) hsum_ge
          simp only [Audit.A8682.supp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_of_gt hposf
        refine ⟨m' + 1, Fin.cons lam0 lam', Fin.cons C0 C', Fin.cons e0 e', ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fin.forall_fin_succ]
          exact ⟨hlam0, hlam'⟩
        · rw [Fin.forall_fin_succ]
          exact ⟨⟨hC0, hC00⟩, hC'⟩
        · rw [Fin.forall_fin_succ]
          refine ⟨?_, ?_⟩
          · simp only [Fin.cons_zero]
            exact hC0e1
          · intro k
            simp only [Fin.cons_succ]
            exact hCe' k
        · intro i j hij
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
          · exact absurd hij (lt_irrefl _)
          · simp only [Fin.cons_succ, Fin.cons_zero]
            by_cases h : C' l e0 = 0
            · exact h
            · exact absurd (hsuppC l e0 h) he0f'
          · simp at hij
          · simp only [Fin.cons_succ]
            exact htri' k l (Fin.succ_lt_succ_iff.mp hij)
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hfeq, hsum']
  exact key (Audit.A8682.supp f).card f hf0 hfc rfl

noncomputable def w126_circSubmodule : Submodule ℝ (G.edgeSet → ℝ) where
  carrier := {f | w126_IsCircReal f}
  zero_mem' := by
    show w126_IsCircReal (0 : G.edgeSet → ℝ)
    intro v
    simp
  add_mem' := by
    intro f g hf hg
    show w126_IsCircReal (f + g)
    intro v
    have hft : (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then (f + g) e else 0)
        = (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then f e else 0)
          + (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then g e else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : Audit.A8682.edgeTail e = v <;> simp [h, Pi.add_apply]
    have hfh : (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then (f + g) e else 0)
        = (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0)
          + (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then g e else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : Audit.A8682.edgeHead e = v <;> simp [h, Pi.add_apply]
    rw [hft, hfh, hf v, hg v]
  smul_mem' := by
    intro c f hf
    show w126_IsCircReal (c • f)
    intro v
    have hft : (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then (c • f) e else 0)
        = c * (∑ e : G.edgeSet, if Audit.A8682.edgeTail e = v then f e else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : Audit.A8682.edgeTail e = v <;> simp [h, Pi.smul_apply, smul_eq_mul]
    have hfh : (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then (c • f) e else 0)
        = c * (∑ e : G.edgeSet, if Audit.A8682.edgeHead e = v then f e else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : Audit.A8682.edgeHead e = v <;> simp [h, Pi.smul_apply, smul_eq_mul]
    rw [hft, hfh, hf v]

noncomputable def w126_res (T : SimpleGraph V) :
    (G.edgeSet → ℝ) →ₗ[ℝ] (↥(w126_cotree (G := G) T) → ℝ) where
  toFun := fun f x => f x.1
  map_add' := by
    intro f g
    funext x
    rfl
  map_smul' := by
    intro c f
    funext x
    rfl

theorem w126_peel_bound {m : ℕ} {C : Fin m → G.edgeSet → ℝ} {e : Fin m → G.edgeSet}
    (hcirc : ∀ i, w126_IsCircReal (C i))
    (h1 : ∀ i, C i (e i) = 1) (h0 : ∀ i j, i < j → C j (e i) = 0)
    {T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G) {r : ℕ}
    (hr : Audit.A8682.HasCycleRank (G := G) r) :
    m ≤ r := by
  classical
  have hinj : Function.Injective
      ((w126_res (G := G) T).comp w126_circSubmodule.subtype) := by
    intro x y hxy
    have hsub : (x : G.edgeSet → ℝ) - (y : G.edgeSet → ℝ) = 0 := by
      apply w126_circ_tree_zero (T := T) hT.isAcyclic hTG
      · exact w126_circSubmodule.sub_mem x.2 y.2
      · intro e he
        have hem : e ∈ w126_cotree (G := G) T := by
          rw [w126_cotree, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ e, ?_⟩
          rw [w126_treeEdges, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          exact he
        have hres : ((w126_res (G := G) T).comp w126_circSubmodule.subtype) (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        have hval := congrFun hres ⟨e, hem⟩
        simp only [LinearMap.comp_apply, w126_res, Submodule.coe_sub, Pi.sub_apply] at hval
        rw [Pi.sub_apply]
        exact hval
    exact Subtype.ext (sub_eq_zero.mp hsub)
  have hli : LinearIndependent ℝ
      (fun i => (⟨C i, hcirc i⟩ : w126_circSubmodule)) := by
    apply LinearIndependent.of_comp w126_circSubmodule.subtype
    exact w126_li_triangular h1 h0
  have hcard : Fintype.card (Fin m) ≤ Module.finrank ℝ w126_circSubmodule :=
    LinearIndependent.fintype_card_le_finrank hli
  have hfr : Module.finrank ℝ w126_circSubmodule
      ≤ Module.finrank ℝ (↥(w126_cotree (G := G) T) → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hfin : Module.finrank ℝ (↥(w126_cotree (G := G) T) → ℝ) = r := by
    rw [Module.finrank_pi, Fintype.card_coe, w126_cotree_card hT hTG hr]
  rw [Fintype.card_fin] at hcard
  omega

theorem prove_claim_2 : Audit.A8682.claim_2 := by
  intro V' _ _ G' _ r hr f hf0 hfc
  obtain ⟨T, hTG, hT⟩ := hr.1.exists_isTree_le
  obtain ⟨m, lam, C, e, hlam, hC, hCe1, htri, hsum⟩ :=
    w126_peel_decomp (V := V') (G := G') hf0 hfc
  have hmr : m ≤ r := by
    apply w126_peel_bound (V := V') (G := G') (C := fun i => fun e => ((C i e : ℤ) : ℝ))
      (e := e) (T := T) (hT := hT) (hTG := hTG) (hr := hr)
    · intro i
      exact w126_circ_int_to_real ((hC i).1).1
    · intro i
      exact_mod_cast hCe1 i
    · intro i j hij
      exact_mod_cast htri i j hij
  refine ⟨fun i => if h : i.val < m then lam ⟨i.val, h⟩ else 0,
    fun i => if h : i.val < m then C ⟨i.val, h⟩ else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < m
    · show 0 ≤ (if h : i.val < m then lam ⟨i.val, h⟩ else 0)
      rw [dif_pos hi]
      exact le_of_lt (hlam ⟨i.val, hi⟩)
    · show 0 ≤ (if h : i.val < m then lam ⟨i.val, h⟩ else 0)
      rw [dif_neg hi]
  · intro i
    by_cases hi : i.val < m
    · right
      show (Audit.A8682.IsCycleFlow (if h : i.val < m then C ⟨i.val, h⟩ else 0) ∧
        ∀ e, 0 ≤ (if h : i.val < m then C ⟨i.val, h⟩ else 0) e)
      rw [dif_pos hi]
      exact hC ⟨i.val, hi⟩
    · left
      show (if h : i.val < m then lam ⟨i.val, h⟩ else 0) = 0
      rw [dif_neg hi]
  · have hsumr : (∑ i : Fin r,
        (fun j => if h : j.val < m then lam ⟨j.val, h⟩ else 0) i •
        (fun j => if h : j.val < m then C ⟨j.val, h⟩ else 0) i)
        = ∑ i : Fin m, lam i • C i := by
      have hsub : (∑ i : Fin r,
          (fun j => if h : j.val < m then lam ⟨j.val, h⟩ else 0) i •
          (fun j => if h : j.val < m then C ⟨j.val, h⟩ else 0) i)
          = ∑ i ∈ Finset.univ.image (Fin.castLE hmr),
            (fun j => if h : j.val < m then lam ⟨j.val, h⟩ else 0) i •
            (fun j => if h : j.val < m then C ⟨j.val, h⟩ else 0) i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_cases hlt : i.val < m
        · exfalso
          exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _,
            Fin.ext rfl⟩)
        · simp only [dif_neg hlt, zero_smul]
      rw [hsub, Finset.sum_image (fun x _ y _ h => (Fin.castLE_inj).mp h)]
      apply Finset.sum_congr rfl
      intro i _
      show (if h : (Fin.castLE hmr i).val < m then lam ⟨(Fin.castLE hmr i).val, h⟩ else 0) •
          (if h : (Fin.castLE hmr i).val < m then C ⟨(Fin.castLE hmr i).val, h⟩ else 0)
          = lam i • C i
      have hcast : (Fin.castLE hmr i).val = i.val := rfl
      rw [hcast, dif_pos i.isLt, dif_pos i.isLt]
    rw [hsumr]
    exact hsum

end Sub.S9206
