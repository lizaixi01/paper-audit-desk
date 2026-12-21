import Audit.A7504

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9173

open Audit.A7504
theorem pat35 {n : ℕ} (p : Equiv.Perm (Fin n)) {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (h1 : p i < p k) (h2 : p k < p j) : ContainsPattern p pat132 := by
  refine ⟨![i,j,k], ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [pat132] <;> omega

open Audit.A7504

theorem swap35 {n : ℕ} (p : Equiv.Perm (Fin n)) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (h1 : p i < p k) (h2 : p k < p j) :
    SameClass p ((Equiv.swap j k).trans p) := by
  let q : Equiv.Perm (Fin n) := (Equiv.swap j k).trans p
  have hik := hij.trans hjk
  have fixed (x : Fin n) (hx : x ≠ j) (hy : x ≠ k) : q x = p x :=
    congrArg p (Equiv.swap_apply_of_ne_of_ne hx hy)
  have qi := fixed i hij.ne hik.ne
  have qj : q j = p k := congrArg p (Equiv.swap_apply_left j k)
  have qk : q k = p j := congrArg p (Equiv.swap_apply_right j k)
  have transport (a b : Equiv.Perm (Fin n))
      (eq : ∀ x, x ≠ j → x ≠ k → a x = b x)
      (aj : a i < a j) (ak : a i < a k)
      (bj : b i < b j) (bk : b i < b k)
      (x : Fin n) (hx : IsLRMin a x) : IsLRMin b x ∧ a x = b x := by
    have hneJ : x ≠ j := by
      rintro rfl
      exact (lt_asymm aj (hx i hij))
    have hneK : x ≠ k := by
      rintro rfl
      exact (lt_asymm ak (hx i hik))
    refine ⟨?_, eq x hneJ hneK⟩
    intro y hy
    rw [← eq x hneJ hneK]
    by_cases yj : y = j
    · subst y
      exact (hx i (hij.trans hy)).trans ((eq i hij.ne hik.ne).trans_lt bj)
    by_cases yk : y = k
    · subst y
      exact (hx i (hik.trans hy)).trans ((eq i hij.ne hik.ne).trans_lt bk)
    rw [← eq y yj yk]
    exact hx y hy
  have a := h1.trans h2
  have b : q i < q j := by rw [qi, qj]; exact h1
  have c : q i < q k := by rw [qi, qk]; exact a
  intro x
  have f := transport p q (fun y u v => (fixed y u v).symm) a h1 b c x
  have g := transport q p fixed b c a h1 x
  exact ⟨⟨fun h => (f h).1, fun h => (g h).1⟩, fun h => (f h).2⟩

open Audit.A7504

theorem exist35 {n : ℕ} (p : Equiv.Perm (Fin n)) : ∃ q, Normalization p q := by
  classical
  let S := Finset.univ.filter (SameClass p)
  let key : Equiv.Perm (Fin n) → Lex (Fin n → Fin n) := fun q => toLex (fun i => q i)
  have hp : p ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun _ => ⟨Iff.rfl, fun _ => rfl⟩⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image S key ⟨p, hp⟩
  have hpq : SameClass p q := (Finset.mem_filter.mp hq).2
  refine ⟨q, ?_, hpq⟩
  rintro ⟨e, he, hpat⟩
  have hij : e 0 < e 1 := he (by decide)
  have hjk : e 1 < e 2 := he (by decide)
  have h1 : q (e 0) < q (e 2) := (hpat 0 2).mpr (by decide)
  have h2 : q (e 2) < q (e 1) := (hpat 2 1).mpr (by decide)
  let r := (Equiv.swap (e 1) (e 2)).trans q
  have hqr : SameClass q r := swap35 q hij hjk h1 h2
  have hr : r ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i
    exact ⟨(hpq i).1.trans (hqr i).1, fun hi =>
      ((hpq i).2 hi).trans ((hqr i).2 ((hpq i).1.mp hi))⟩
  apply (not_lt_of_ge (hmin r hr))
  refine ⟨e 1, ?_, ?_⟩
  · intro t ht
    change q (Equiv.swap (e 1) (e 2) t) = q t
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt ht) (ne_of_lt (lt_trans ht hjk))]
  · change q (Equiv.swap (e 1) (e 2) (e 1)) < q (e 1)
    rw [Equiv.swap_apply_left]
    exact h2

open Audit.A7504

theorem uniqLt35 {n : ℕ} (p q r : Equiv.Perm (Fin n))
    (hq : Normalization p q) (hr : Normalization p r) (j : Fin n)
    (hpref : ∀ i, i < j → q i = r i) (hlt : q j < r j) : False := by
  have hmin : ¬ IsLRMin q j := by
    intro hj
    have hp := (hq.2 j).1.mpr hj
    exact hlt.ne (((hq.2 j).2 hp).symm.trans ((hr.2 j).2 hp))
  unfold IsLRMin at hmin
  obtain ⟨i, hi⟩ := not_forall.mp hmin
  have hij : i < j := by
    by_contra h
    exact hi (fun h' => (h h').elim)
  have hsmall : q i < q j :=
    lt_of_le_of_ne (le_of_not_gt (fun h => hi (fun _ => h))) (q.injective.ne hij.ne)
  obtain ⟨k, hk⟩ := r.surjective (q j)
  have hjk : j < k := by
    rcases lt_trichotomy k j with h | h | h
    · exact (h.ne (q.injective ((hpref k h).trans hk))).elim
    · subst k
      exact (hlt.ne hk.symm).elim
    · exact h
  exact hr.1 (pat35 r hij hjk (by rw [hk, ← hpref i hij]; exact hsmall)
    (by rw [hk]; exact hlt))

theorem uniq35 {n : ℕ} (p q r : Equiv.Perm (Fin n))
    (hq : Normalization p q) (hr : Normalization p r) : q = r := by
  classical
  by_contra h
  let s := Finset.univ.filter (fun j => q j ≠ r j)
  have hs : s.Nonempty := by
    by_contra hempty
    apply h
    apply Equiv.ext
    intro i
    by_contra hne
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  let j := s.min' hs
  have hj : q j ≠ r j := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hpref : ∀ i, i < j → q i = r i := by
    intro i hij
    by_contra hne
    exact (not_le_of_gt hij) (s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · exact uniqLt35 p q r hq hr j hpref hlt
  · exact uniqLt35 p r q hr hq j (fun i hi => (hpref i hi).symm) hlt

theorem prove_claim_1 : Audit.A7504.claim_1 := by
  intro n p
  obtain ⟨q,h⟩ := exist35 p
  exact ⟨q, h, fun r hr => uniq35 p r q hr h⟩

open Audit.A7504

theorem cutTransfer35 {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : SameClass p q)
    (k : ℕ) (hk : 0 < k) (hn : k < n)
    (cut : ∀ i j : Fin n, i.val < k → k ≤ j.val → p i > p j) :
    ∀ i j : Fin n, i.val < k → k ≤ j.val → q i > q j := by
  let S := Finset.univ.filter (fun i : Fin n => i.val < k)
  have mem (i : Fin n) : i ∈ S ↔ i.val < k := by simp [S]
  have hs : S.Nonempty := ⟨⟨0, hk.trans hn⟩, (mem _).mpr hk⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image S q hs
  have ht' := (mem t).mp ht
  have lr : IsLRMin q t := by
    intro j hj
    have hj' : j.val < t.val := hj
    exact lt_of_le_of_ne (hmin j ((mem j).mpr (hj'.trans ht')))
      (fun e => hj.ne (q.injective e).symm)
  have eqt : p t = q t := (h t).2 ((h t).1.mpr lr)
  have sub : S.image q ⊆ S.image p := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := p.surjective (q i)
    refine Finset.mem_image.mpr ⟨j, (mem j).mpr ?_, hj⟩
    apply lt_of_not_ge
    intro bad
    have lt := cut t j ht' bad
    rw [eqt, hj] at lt
    exact (not_lt_of_ge (hmin i hi)) lt
  have eq : S.image q = S.image p := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective S p.injective,
        Finset.card_image_of_injective S q.injective]
  intro i j hi hj
  obtain ⟨b, hb⟩ := p.surjective (q j)
  have hb' : k ≤ b.val := by
    apply le_of_not_gt
    intro bad
    have hm : q j ∈ S.image p := Finset.mem_image.mpr ⟨b, (mem b).mpr bad, hb⟩
    rw [← eq] at hm
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
    have ec := q.injective he
    exact (not_lt_of_ge hj) ((mem j).mp (ec ▸ hc))
  have lt := cut t b ht' hb'
  rw [eqt, hb] at lt
  exact lt_of_lt_of_le lt (hmin i ((mem i).mpr hi))

theorem prove_claim_2 : Audit.A7504.claim_2 := by
  intro n p
  have h : SameClass p (N p) := by
    unfold N
    split
    · rename_i h
      exact (Classical.choose_spec h).2
    · exact fun _ => ⟨Iff.rfl, fun _ => rfl⟩
  have hs : SameClass (N p) p :=
    fun i => ⟨(h i).1.symm, fun hi => ((h i).2 ((h i).1.mpr hi)).symm⟩
  constructor
  · rintro hp ⟨k, hk, hn, hc⟩
    exact hp ⟨k, hk, hn, cutTransfer35 (N p) p hs k hk hn hc⟩
  · rintro hp ⟨k, hk, hn, hc⟩
    exact hp ⟨k, hk, hn, cutTransfer35 p (N p) h k hk hn hc⟩

open Audit.A7504

theorem prove_claim_3 : Audit.A7504.claim_3 := by
  intro n hn p hp
  let z : Fin n := ⟨n - 1, by omega⟩
  have hz : z.val = n - 1 := rfl
  let q := N p
  have hq : Avoids q pat132 := by
    change Avoids (N p) pat132
    unfold N
    rw [dite_eq_left (exist35 p)]
    exact (Classical.choose_spec (exist35 p)).1
  have hind : Indecomposable q := (prove_claim_2 n p).mp hp
  change q z = z
  by_contra he
  have hl : q z < z := by omega
  obtain ⟨x, hx⟩ := q.surjective z
  let s := Finset.univ.filter (fun i => q z < q i)
  have hs : s.Nonempty := by
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact lt_of_lt_of_eq hl hx.symm
  let j := s.max' hs
  have hj : q z < q j := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hjz : j < z := by
    have hne : j ≠ z := fun h => (ne_of_gt hj) (congrArg q h)
    omega
  apply hind
  refine ⟨j.val + 1, by omega, by omega, ?_⟩
  intro a b ha hb
  have hB : q b ≤ q z := by
    by_contra ht
    have hb' : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge ht⟩
    have hm : b ≤ j := s.le_max' b hb'
    omega
  suffices hA : q z < q a from lt_of_le_of_lt hB hA
  by_cases haj : a = j
  · rw [haj]
    exact hj
  have haj' : a < j := by omega
  have hne : q a ≠ q z := fun h => (show a ≠ z by omega) (q.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hq (pat35 q haj' hjz h hj)).elim
  · exact h

end Sub.S9173
