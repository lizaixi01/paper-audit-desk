import Mathlib
import Audit.A8661

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9300

open Audit.A8661

noncomputable def w63_pairFinset {V : Type} [Fintype V]
    (G : SimpleGraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p => G.Adj p.1 p.2) (Classical.decPred _)
    Finset.univ
lemma w63_mem_pairFinset {V : Type} [Fintype V] (G : SimpleGraph V)
    (p : V × V) : p ∈ w63_pairFinset G ↔ G.Adj p.1 p.2 := by
  simp [w63_pairFinset]
noncomputable def w63_term (a b : ℕ) : ℝ :=
  Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
lemma w63_sombor_eq {V : Type} [Fintype V] (G : SimpleGraph V) :
    somborIndex G = (1 / 2) * ∑ p ∈ w63_pairFinset G,
      w63_term (graphDegree G p.1) (graphDegree G p.2) := rfl
lemma w63_term_self (a : ℕ) : w63_term a a = (a : ℝ) * Real.sqrt 2 := by
  unfold w63_term
  have h : (a : ℝ) ^ 2 + (a : ℝ) ^ 2 = ((a : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [h, Real.sqrt_sq (by positivity)]
lemma w63_degree_eq_card_filter {V : Type} [Fintype V]
    (G : SimpleGraph V) (a : V) :
    graphDegree G a =
      (@Finset.filter V (G.Adj a) (Classical.decPred _) Finset.univ).card :=
  rfl
lemma w63_sum_degree_eq_card_pairs {V : Type} [Fintype V]
    (G : SimpleGraph V) :
    ∑ a, graphDegree G a = (w63_pairFinset G).card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (w63_pairFinset G) (Finset.univ : Finset V) (fun p => p.1)
  rw [Finset.filter_true_of_mem (fun p _ => Finset.mem_univ p.1)] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  rw [w63_degree_eq_card_filter]
  apply Finset.card_bij (fun b _ => (a, b))
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp [w63_mem_pairFinset, hb]
  · intro b₁ _ b₂ _ hb
    exact Prod.ext_iff.mp hb |>.2
  · intro p hp
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp
    obtain ⟨hadj, rfl⟩ := hp
    exact ⟨p.2, by simp [hadj], rfl⟩
lemma w63_push_degree {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (f : V → W)
    (hloop : ∀ a b, G.Adj a b → f a ≠ f b)
    (hinj : ∀ a b a' b', G.Adj a b → G.Adj a' b' →
      f a = f a' → f b = f b' → a = a' ∧ b = b')
    (x : W) :
    graphDegree (pushGraph G f) x =
      ∑ a ∈ Finset.univ.filter (fun a => f a = x), graphDegree G a := by
  classical
  simp_rw [w63_degree_eq_card_filter]
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun p _ => f p.2)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨ha, hb⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, p.1, p.2, ha, rfl, hb⟩
    intro hh
    exact hloop p.1 p.2 hb (by rw [ha, hh])
  · intro p hp p' hp' hh
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hp'
    obtain ⟨ha, hb⟩ := hp
    obtain ⟨ha', hb'⟩ := hp'
    obtain ⟨h1, h2⟩ := hinj p.1 p.2 p'.1 p'.2 hb hb' (by rw [ha, ha']) hh
    exact Sigma.ext h1 (by simp [h2])
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨-, a, b, ha, hb, hab⟩ := hy
    exact ⟨⟨a, b⟩, by simp [ha, hab], hb⟩
lemma w63_push_sombor {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (f : V → W)
    (hloop : ∀ a b, G.Adj a b → f a ≠ f b)
    (hinj : ∀ a b a' b', G.Adj a b → G.Adj a' b' →
      f a = f a' → f b = f b' → a = a' ∧ b = b') :
    somborIndex (pushGraph G f) =
      (1 / 2) * ∑ p ∈ w63_pairFinset G,
        w63_term
          (∑ a ∈ Finset.univ.filter (fun a => f a = f p.1),
            graphDegree G a)
          (∑ a ∈ Finset.univ.filter (fun a => f a = f p.2),
            graphDegree G a) := by
  classical
  rw [w63_sombor_eq]
  congr 1
  have hpairs : w63_pairFinset (pushGraph G f) =
      (w63_pairFinset G).image (fun p => (f p.1, f p.2)) := by
    ext q
    obtain ⟨x, y⟩ := q
    simp only [w63_mem_pairFinset, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hne, a, b, ha, hb, hab⟩ := h
      exact ⟨(a, b), hab, ha, hb⟩
    · intro h
      obtain ⟨p, hp, h1, h2⟩ := h
      refine ⟨?_, p.1, p.2, h1, h2, hp⟩
      rw [← h1, ← h2]
      exact hloop p.1 p.2 hp
  rw [hpairs, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p _
    rw [w63_push_degree G f hloop hinj (f p.1),
      w63_push_degree G f hloop hinj (f p.2)]
  · intro p hp p' hp' hh
    simp only [Finset.mem_coe, w63_mem_pairFinset] at hp hp'
    have h1 : f p.1 = f p'.1 := (Prod.ext_iff.mp hh).1
    have h2 : f p.2 = f p'.2 := (Prod.ext_iff.mp hh).2
    obtain ⟨ha, hb⟩ := hinj p.1 p.2 p'.1 p'.2 hp hp' h1 h2
    exact Prod.ext ha hb
lemma w63_card_pairs_swap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) (r s : ℕ) :
    ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s)).card =
      ((w63_pairFinset G).filter (fun p => D p.1 = s ∧ D p.2 = r)).card := by
  classical
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp ⊢
    exact ⟨G.adj_symm hp.1, hp.2.2, hp.2.1⟩
  · intro p _ p' _ hh
    exact Prod.ext (Prod.ext_iff.mp hh).2 (Prod.ext_iff.mp hh).1
  · intro q hq
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hq
    exact ⟨(q.2, q.1),
      by simp [w63_mem_pairFinset, G.adj_symm hq.1, hq.2.2, hq.2.1], rfl⟩
lemma w63_card_pairs_fst_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) (r : ℕ) :
    ((w63_pairFinset G).filter (fun p => D p.1 = r)).card =
      ∑ a ∈ Finset.univ.filter (fun a => D a = r), graphDegree G a := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (w63_pairFinset G) (Finset.univ.filter (fun a => D a = r))
    (fun p => p.1)
  have hR : {p ∈ w63_pairFinset G | p.1 ∈
        Finset.univ.filter (fun a => D a = r)} =
      (w63_pairFinset G).filter (fun p => D p.1 = r) := by
    ext p
    simp
  rw [hR] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  rw [w63_degree_eq_card_filter]
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp
    simp [hp.2 ▸ hp.1]
  · intro p hp p' hp' hh
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp hp'
    exact Prod.ext (hp.2.trans hp'.2.symm) hh
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [w63_mem_pairFinset, hb], rfl⟩
lemma w63_card_fst_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) {r s : ℕ} (hrs : r ≠ s)
    (hD : ∀ a, D a = r ∨ D a = s) :
    ((w63_pairFinset G).filter (fun p => D p.1 = r)).card =
      ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = r)).card +
      ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s)).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (w63_pairFinset G).filter (fun p => D p.1 = r))
    (p := fun p => D p.2 = r)
  have e1 : ((w63_pairFinset G).filter (fun p => D p.1 = r)).filter
        (fun p => D p.2 = r) =
      (w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = r) := by
    ext p
    simp [and_assoc]
  have e2 : ((w63_pairFinset G).filter (fun p => D p.1 = r)).filter
        (fun p => ¬ D p.2 = r) =
      (w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro hp
      obtain ⟨⟨hmem, h1⟩, h2⟩ := hp
      refine ⟨hmem, h1, ?_⟩
      rcases hD p.2 with hh | hh
      · exact absurd hh h2
      · exact hh
    · intro hp
      obtain ⟨hmem, h1, h2⟩ := hp
      refine ⟨⟨hmem, h1⟩, fun hh => hrs (hh.symm.trans h2)⟩
  rw [e1, e2] at h
  exact h.symm
lemma w63_weighted_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) {r s : ℕ} (hrs : r ≠ s)
    (hD : ∀ a, D a = r ∨ D a = s) :
    ∑ p ∈ w63_pairFinset G, w63_term (D p.1) (D p.2) =
      ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = r)).card *
          w63_term r r +
        ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s)).card *
          w63_term r s +
        ((w63_pairFinset G).filter (fun p => D p.1 = s ∧ D p.2 = r)).card *
          w63_term s r +
        ((w63_pairFinset G).filter (fun p => D p.1 = s ∧ D p.2 = s)).card *
          w63_term s s := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to
    (s := w63_pairFinset G)
    (t := ({(r, r), (r, s), (s, r), (s, s)} : Finset (ℕ × ℕ)))
    (g := fun p => (D p.1, D p.2))
    (by
      intro p _
      rcases hD p.1 with h1 | h1 <;> rcases hD p.2 with h2 | h2 <;>
        simp [h1, h2])
    (fun p => w63_term (D p.1) (D p.2))
  rw [← h]
  rw [Finset.sum_insert (by simp [hrs, Ne.symm hrs]),
    Finset.sum_insert (by simp [hrs, Ne.symm hrs]),
    Finset.sum_insert (by simp [hrs, Ne.symm hrs]),
    Finset.sum_singleton]
  have hfiber : ∀ a b : ℕ,
      (∑ p ∈ (w63_pairFinset G).filter (fun p => (D p.1, D p.2) = (a, b)),
        w63_term (D p.1) (D p.2)) =
      ((w63_pairFinset G).filter (fun p => D p.1 = a ∧ D p.2 = b)).card *
        w63_term a b := by
    intro a b
    have e : (w63_pairFinset G).filter (fun p => (D p.1, D p.2) = (a, b)) =
        (w63_pairFinset G).filter (fun p => D p.1 = a ∧ D p.2 = b) := by
      ext p
      simp [Prod.ext_iff]
    rw [e, Finset.sum_congr rfl (g := fun _ => w63_term a b)
      (by intro p hp
          simp only [Finset.mem_filter] at hp
          rw [hp.2.1, hp.2.2]), Finset.sum_const, nsmul_eq_mul]
  rw [hfiber r r, hfiber r s, hfiber s r, hfiber s s]
  ring
lemma w63_term_comm (a b : ℕ) : w63_term a b = w63_term b a := by
  unfold w63_term
  rw [add_comm]
lemma w63_q_degree_inl {m n : ℕ} (i : Fin m) :
    graphDegree (qOriginalGraph m n) (Sum.inl i) = m - 1 := by
  classical
  rw [w63_degree_eq_card_filter]
  have hneigh : @Finset.filter (Fin m ⊕ (Fin m × Fin n))
        ((qOriginalGraph m n).Adj (Sum.inl i)) (Classical.decPred _)
        Finset.univ =
      (Finset.univ \ {i}).image Sum.inl := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with ⟨i₁, j, ha, hb, hij⟩ | ⟨i₁, u, v, ha, hb, huv⟩
      · have hi : i₁ = i := Sum.inl.inj ha.symm
        subst hi
        exact ⟨j, fun hh => hij hh.symm, hb.symm⟩
      · cases ha
    · intro h
      obtain ⟨j, hj, rfl⟩ := h
      exact Or.inl ⟨i, j, rfl, rfl, fun hh => hj hh.symm⟩
  rw [hneigh, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset
    (by simp), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  intro a _ b _ hab
  exact Sum.inl.inj hab
lemma w63_q_degree_inr {m n : ℕ} (i : Fin m) (u : Fin n) :
    graphDegree (qOriginalGraph m n) (Sum.inr (i, u)) = n - 1 := by
  classical
  rw [w63_degree_eq_card_filter]
  have hneigh : @Finset.filter (Fin m ⊕ (Fin m × Fin n))
        ((qOriginalGraph m n).Adj (Sum.inr (i, u))) (Classical.decPred _)
        Finset.univ =
      (Finset.univ \ {u}).image (fun v => Sum.inr (i, v)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with ⟨i₁, j, ha, hb, hij⟩ | ⟨i₁, u₁, v, ha, hb, huv⟩
      · cases ha
      · have h1 : i₁ = i ∧ u₁ = u := by
          have := Sum.inr.inj ha.symm
          exact Prod.ext_iff.mp this
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨v, fun hh => huv hh.symm, hb.symm⟩
    · intro h
      obtain ⟨v, hv, rfl⟩ := h
      exact Or.inr ⟨i, u, v, rfl, rfl, fun hh => hv hh.symm⟩
  rw [hneigh, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset
    (by simp), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  intro a _ b _ hab
  have := Sum.inr.inj hab
  exact (Prod.ext_iff.mp this).2
lemma w63_qMap_inl {m n : ℕ} (i : Fin m) :
    qMap m n (Sum.inl i) = Sum.inl i := rfl
lemma w63_qMap_inr_zero {m n : ℕ} (i : Fin m) (u : Fin n)
    (hu : u.val = 0) :
    qMap m n (Sum.inr (i, u)) = Sum.inl i := by
  unfold qMap
  simp [hu]
lemma w63_qMap_inr_ne_zero {m n : ℕ} (i : Fin m) (u : Fin n)
    (hu : u.val ≠ 0) :
    qMap m n (Sum.inr (i, u)) =
      Sum.inr (i, ⟨u.val - 1, by have hlt := u.isLt; omega⟩) := by
  unfold qMap
  simp [hu]
lemma w63_q_push_conditions {m n : ℕ} :
    (∀ a b, (qOriginalGraph m n).Adj a b → qMap m n a ≠ qMap m n b) ∧
    (∀ a b a' b', (qOriginalGraph m n).Adj a b →
      (qOriginalGraph m n).Adj a' b' →
      qMap m n a = qMap m n a' → qMap m n b = qMap m n b' →
      a = a' ∧ b = b') := by
  have hmap_inj_inr : ∀ {i : Fin m} {u v : Fin n},
      qMap m n (Sum.inr (i, u)) = qMap m n (Sum.inr (i, v)) → u = v := by
    intro i u v h
    by_cases hu : u.val = 0
    · by_cases hv : v.val = 0
      · apply Fin.ext
        omega
      · rw [w63_qMap_inr_zero i u hu, w63_qMap_inr_ne_zero i v hv] at h
        cases h
    · by_cases hv : v.val = 0
      · rw [w63_qMap_inr_ne_zero i u hu, w63_qMap_inr_zero i v hv] at h
        cases h
      · rw [w63_qMap_inr_ne_zero i u hu, w63_qMap_inr_ne_zero i v hv] at h
        have h2 := Sum.inr.inj h
        have h3 := (Prod.ext_iff.mp h2).2
        apply Fin.ext
        have := congrArg Fin.val h3
        simp at this
        omega
  constructor
  · intro a b hadj hmap
    rcases hadj with ⟨i, j, rfl, rfl, hij⟩ | ⟨i, u, v, rfl, rfl, huv⟩
    · rw [w63_qMap_inl, w63_qMap_inl] at hmap
      exact hij (Sum.inl.inj hmap)
    · exact huv (hmap_inj_inr hmap)
  · intro a b a' b' hadj hadj' hmap_a hmap_b
    rcases hadj with ⟨i, j, rfl, rfl, hij⟩ | ⟨i, u, v, rfl, rfl, huv⟩ <;>
      rcases hadj' with ⟨i', j', rfl, rfl, hij'⟩ |
        ⟨i', u', v', rfl, rfl, huv'⟩
    · rw [w63_qMap_inl, w63_qMap_inl] at hmap_a hmap_b
      have hi : i = i' := Sum.inl.inj hmap_a
      have hj : j = j' := Sum.inl.inj hmap_b
      subst hi
      subst hj
      exact ⟨rfl, rfl⟩
    · exfalso
      by_cases hu' : u'.val = 0
      · rw [w63_qMap_inl, w63_qMap_inr_zero i' u' hu'] at hmap_a
        have hi : i = i' := Sum.inl.inj hmap_a
        subst hi
        by_cases hv' : v'.val = 0
        · apply huv'
          apply Fin.ext
          omega
        · rw [w63_qMap_inl, w63_qMap_inr_ne_zero i v' hv'] at hmap_b
          cases hmap_b
      · rw [w63_qMap_inl, w63_qMap_inr_ne_zero i' u' hu'] at hmap_a
        cases hmap_a
    · exfalso
      by_cases hu : u.val = 0
      · rw [w63_qMap_inr_zero i u hu, w63_qMap_inl] at hmap_a
        have hi : i = i' := Sum.inl.inj hmap_a
        subst hi
        by_cases hv : v.val = 0
        · apply huv
          apply Fin.ext
          omega
        · rw [w63_qMap_inr_ne_zero i v hv, w63_qMap_inl] at hmap_b
          cases hmap_b
      · rw [w63_qMap_inr_ne_zero i u hu, w63_qMap_inl] at hmap_a
        cases hmap_a
    · have hi : i = i' := by
        by_cases hu : u.val = 0
        · by_cases hu' : u'.val = 0
          · rw [w63_qMap_inr_zero i u hu,
              w63_qMap_inr_zero i' u' hu'] at hmap_a
            exact Sum.inl.inj hmap_a
          · rw [w63_qMap_inr_zero i u hu,
              w63_qMap_inr_ne_zero i' u' hu'] at hmap_a
            cases hmap_a
        · by_cases hu' : u'.val = 0
          · rw [w63_qMap_inr_ne_zero i u hu,
              w63_qMap_inr_zero i' u' hu'] at hmap_a
            cases hmap_a
          · rw [w63_qMap_inr_ne_zero i u hu,
              w63_qMap_inr_ne_zero i' u' hu'] at hmap_a
            have h2 := Sum.inr.inj hmap_a
            exact (Prod.ext_iff.mp h2).1
      subst hi
      have hu_eq : u = u' := hmap_inj_inr hmap_a
      have hv_eq : v = v' := hmap_inj_inr hmap_b
      subst hu_eq
      subst hv_eq
      exact ⟨rfl, rfl⟩
noncomputable def w63_qWeight (m n : ℕ)
    (a : Fin m ⊕ (Fin m × Fin n)) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b => qMap m n b = qMap m n a),
    graphDegree (qOriginalGraph m n) b
lemma w63_qWeight_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (a : Fin m ⊕ (Fin m × Fin n)) :
    w63_qWeight m n a =
      if (∃ i, a = Sum.inl i) ∨
          (∃ i u, a = Sum.inr (i, u) ∧ u.val = 0)
        then m + n - 2 else n - 1 := by
  classical
  have hfiber_inl : ∀ i : Fin m,
      Finset.univ.filter (fun b => qMap m n b = qMap m n (Sum.inl i)) =
        {Sum.inl i, Sum.inr (i, ⟨0, by omega⟩)} := by
    intro i
    ext b
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    cases b with
    | inl j =>
        simp only [w63_qMap_inl]
        constructor
        · intro h
          left
          congr 1
          exact Sum.inl.inj h
        · intro h
          rcases h with h | h
          · congr 1
            exact Sum.inl.inj h
          · cases h
    | inr p =>
        obtain ⟨j, v⟩ := p
        by_cases hv : v.val = 0
        · rw [w63_qMap_inr_zero j v hv]
          constructor
          · intro h
            right
            have hj : j = i := Sum.inl.inj h
            subst hj
            congr 1
            congr 1
            apply Fin.ext
            simp [hv]
          · intro h
            rcases h with h | h
            · cases h
            · have hj : j = i := by
                have := Sum.inr.inj h
                exact (Prod.ext_iff.mp this).1
              subst hj
              rw [w63_qMap_inl]
        · rw [w63_qMap_inr_ne_zero j v hv]
          constructor
          · intro h
            cases h
          · intro h
            rcases h with h | h
            · cases h
            · exfalso
              apply hv
              have h2 := Sum.inr.inj h
              have h3 := (Prod.ext_iff.mp h2).2
              exact congrArg Fin.val h3
  cases a with
  | inl i =>
      rw [if_pos (Or.inl ⟨i, rfl⟩)]
      unfold w63_qWeight
      rw [hfiber_inl i, Finset.sum_pair]
      · rw [w63_q_degree_inl, w63_q_degree_inr]
        omega
      · intro hcontra
        cases hcontra
  | inr p =>
      obtain ⟨i, u⟩ := p
      by_cases hu : u.val = 0
      · rw [if_pos (Or.inr ⟨i, u, rfl, hu⟩)]
        have hmap : qMap m n (Sum.inr (i, u)) =
            qMap m n (Sum.inl i) := by
          rw [w63_qMap_inr_zero i u hu, w63_qMap_inl]
        unfold w63_qWeight
        have hfiber : Finset.univ.filter
              (fun b => qMap m n b = qMap m n (Sum.inr (i, u))) =
            {Sum.inl i, Sum.inr (i, ⟨0, by omega⟩)} := by
          rw [hmap]
          exact hfiber_inl i
        rw [hfiber, Finset.sum_pair]
        · rw [w63_q_degree_inl, w63_q_degree_inr]
          omega
        · intro hcontra
          cases hcontra
      · rw [if_neg]
        · have hfiber : Finset.univ.filter
                (fun b => qMap m n b = qMap m n (Sum.inr (i, u))) =
              {Sum.inr (i, u)} := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            cases b with
            | inl j =>
                rw [w63_qMap_inl, w63_qMap_inr_ne_zero i u hu]
                constructor
                · intro h
                  cases h
                · intro h
                  cases h
            | inr p =>
                obtain ⟨j, v⟩ := p
                constructor
                · intro h
                  by_cases hv : v.val = 0
                  · rw [w63_qMap_inr_zero j v hv,
                      w63_qMap_inr_ne_zero i u hu] at h
                    cases h
                  · rw [w63_qMap_inr_ne_zero j v hv,
                      w63_qMap_inr_ne_zero i u hu] at h
                    have h2 := Sum.inr.inj h
                    obtain ⟨hj, hv2⟩ := Prod.ext_iff.mp h2
                    subst hj
                    congr 1
                    congr 1
                    apply Fin.ext
                    have := congrArg Fin.val hv2
                    simp at this
                    omega
                · intro h
                  rw [h]
          unfold w63_qWeight
          rw [hfiber, Finset.sum_singleton, w63_q_degree_inr]
        · intro hc
          rcases hc with ⟨j, hj⟩ | ⟨j, v, hj, hv⟩
          · cases hj
          · have h2 := Sum.inr.inj hj
            have h3 := (Prod.ext_iff.mp h2).2
            apply hu
            rw [← hv]
            congr 1
lemma w63_q_total_pairs {m n : ℕ} :
    (w63_pairFinset (qOriginalGraph m n)).card =
      m * (m - 1) + m * n * (n - 1) := by
  classical
  rw [← w63_sum_degree_eq_card_pairs, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin m,
        graphDegree (qOriginalGraph m n) (Sum.inl i) = m * (m - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => m - 1)
      (by intro i _
          exact w63_q_degree_inl i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : ∑ p : Fin m × Fin n,
        graphDegree (qOriginalGraph m n) (Sum.inr p) =
      m * n * (n - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => n - 1)
      (by intro p _
          obtain ⟨i, u⟩ := p
          exact w63_q_degree_inr i u),
      Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

  rw [h1, h2]
lemma w63_q_so_of_m_ge_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    somborIndex (qGraph m n) =
      (1 / 2) * ((m * (m - 1) : ℕ) *
          ((m + n - 2 : ℕ) * Real.sqrt 2) +
        (m * (n - 1) : ℕ) *
          Real.sqrt (((m : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2) +
        (m * (n - 1) : ℕ) *
          Real.sqrt (((m : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2) +
        (m * (n - 1) * (n - 2) : ℕ) *
          ((n - 1 : ℕ) * Real.sqrt 2)) := by
  classical
  set D := w63_qWeight m n with hDdef
  set A := m + n - 2 with hAdef
  set B := n - 1 with hBdef
  have hAB : A ≠ B := by omega
  have hD : ∀ a, D a = A ∨ D a = B := by
    intro a
    rw [hDdef, w63_qWeight_eq (by omega) hn]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcontact_iff : ∀ a, D a = A ↔
      (∃ i, a = Sum.inl i) ∨
      (∃ i u, a = Sum.inr (i, u) ∧ u.val = 0) := by
    intro a
    rw [hDdef, w63_qWeight_eq (by omega) hn]
    split_ifs with hc
    · exact iff_of_true rfl hc
    · constructor
      · intro h
        exfalso
        apply hAB
        rw [← h]

      · intro h
        exact absurd h hc
  have hcontact_set : Finset.univ.filter (fun a => D a = A) =
      (Finset.univ.image Sum.inl) ∪
      (Finset.univ.image (fun i : Fin m =>
        Sum.inr (i, ⟨0, by omega⟩))) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    rw [hcontact_iff]
    constructor
    · intro h
      rcases h with ⟨i, rfl⟩ | ⟨i, u, rfl, hu⟩
      · exact Or.inl ⟨i, rfl⟩
      · right
        refine ⟨i, ?_⟩
        congr 1
        congr 1
        apply Fin.ext
        simp [hu]
    · intro h
      rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, ⟨0, by omega⟩, rfl, rfl⟩
  have hcontact_card : (Finset.univ.filter (fun a => D a = A)).card =
      2 * m := by
    rw [hcontact_set, Finset.card_union_of_disjoint,
      Finset.card_image_of_injOn, Finset.card_image_of_injOn,
      Finset.card_univ, Fintype.card_fin]
    · omega
    · intro i _ j _ hij
      have h2 := Sum.inr.inj hij
      exact (Prod.ext_iff.mp h2).1
    · intro i _ j _ hij
      exact Sum.inl.inj hij
    · rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hj⟩ := ha'
      cases hj
  have hrowA : ((w63_pairFinset (qOriginalGraph m n)).filter
        (fun p => D p.1 = A)).card =
      m * (m - 1) + m * (n - 1) := by
    rw [w63_card_pairs_fst_eq, hcontact_set,
      Finset.sum_union]
    · rw [Finset.sum_image, Finset.sum_image]
      · have e1 : ∑ i : Fin m,
            graphDegree (qOriginalGraph m n) (Sum.inl i) =
              m * (m - 1) := by
          rw [Finset.sum_congr rfl (g := fun _ => m - 1)
            (by intro i _
                exact w63_q_degree_inl i),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        have e2 : ∑ i : Fin m,
            graphDegree (qOriginalGraph m n)
              (Sum.inr (i, (⟨0, by omega⟩ : Fin n))) =
                m * (n - 1) := by
          rw [Finset.sum_congr rfl (g := fun _ => n - 1)
            (by intro i _
                exact w63_q_degree_inr i _),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        rw [e1, e2]
      · intro i _ j _ hij
        have h2 := Sum.inr.inj hij
        exact (Prod.ext_iff.mp h2).1
      · intro i _ j _ hij
        exact Sum.inl.inj hij
    · rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hj⟩ := ha'
      cases hj
  have hNAA : ((w63_pairFinset (qOriginalGraph m n)).filter
        (fun p => D p.1 = A ∧ D p.2 = A)).card =
      m * (m - 1) := by
    have hset : (w63_pairFinset (qOriginalGraph m n)).filter
          (fun p => D p.1 = A ∧ D p.2 = A) =
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).image
          (fun p => (Sum.inl p.1, Sum.inl p.2)) := by
      ext p
      obtain ⟨a, b⟩ := p
      simp only [Finset.mem_filter, w63_mem_pairFinset, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hp
        obtain ⟨hadj, haA, hbA⟩ := hp
        rw [hcontact_iff] at haA hbA
        rcases hadj with ⟨i, j, rfl, rfl, hij⟩ |
          ⟨i, u, v, rfl, rfl, huv⟩
        · exact ⟨(i, j), hij, rfl⟩
        · exfalso
          rcases haA with ⟨j, hj⟩ | ⟨j, u₁, hj, hu₁⟩
          · cases hj
          · rcases hbA with ⟨j₂, hj₂⟩ | ⟨j₂, v₁, hj₂, hv₁⟩
            · cases hj₂
            · have hu : u = u₁ := by
                have h2 := Sum.inr.inj hj
                exact (Prod.ext_iff.mp h2).2
              have hv : v = v₁ := by
                have h2 := Sum.inr.inj hj₂
                exact (Prod.ext_iff.mp h2).2
              apply huv
              apply Fin.ext
              omega
      · intro hp
        obtain ⟨⟨i, j⟩, hij, hp⟩ := hp
        have ha : a = Sum.inl i := congrArg Prod.fst hp.symm
        have hb : b = Sum.inl j := congrArg Prod.snd hp.symm
        subst ha
        subst hb
        refine ⟨Or.inl ⟨i, j, rfl, rfl, hij⟩, ?_, ?_⟩
        · rw [hcontact_iff]
          exact Or.inl ⟨i, rfl⟩
        · rw [hcontact_iff]
          exact Or.inl ⟨j, rfl⟩
    rw [hset, Finset.card_image_of_injOn]
    · have hcard : (Finset.univ.filter
          (fun p : Fin m × Fin m => p.1 ≠ p.2)).card =
          m * (m - 1) := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2))
          (t := (Finset.univ : Finset (Fin m)))
          (f := fun p => p.1)
          (by intro p _
              exact Finset.mem_univ p.1)
        rw [h]
        rw [Finset.sum_congr rfl (g := fun _ => m - 1)
          (by
            intro i _
            have hfiber : (Finset.univ.filter
                  (fun p : Fin m × Fin m => p.1 ≠ p.2)).filter
                  (fun p => p.1 = i) =
                (Finset.univ \ {i}).image (fun j => (i, j)) := by
              ext p
              obtain ⟨a, b⟩ := p
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton,
                Prod.mk.injEq]
              constructor
              · intro hp
                obtain ⟨hne, rfl⟩ := hp
                exact ⟨b, fun hh => hne hh.symm, rfl, rfl⟩
              · intro hp
                obtain ⟨j, hj, rfl, rfl⟩ := hp
                exact ⟨fun hh => hj hh.symm, rfl⟩
            rw [hfiber, Finset.card_image_of_injOn,
              Finset.card_sdiff_of_subset (by simp), Finset.card_univ,
              Fintype.card_fin, Finset.card_singleton]
            intro a _ b _ hab
            exact (Prod.ext_iff.mp hab).2),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      exact hcard
    · intro p _ p' _ hp
      have h1 : p.1 = p'.1 := by
        have := congrArg Prod.fst hp
        simpa using Sum.inl.inj this
      have h2 : p.2 = p'.2 := by
        have := congrArg Prod.snd hp
        simpa using Sum.inl.inj this
      exact Prod.ext h1 h2
  have hsplitA := w63_card_fst_split (qOriginalGraph m n) D
    (r := A) (s := B) hAB hD
  rw [hrowA, hNAA] at hsplitA
  have hNAB : ((w63_pairFinset (qOriginalGraph m n)).filter
        (fun p => D p.1 = A ∧ D p.2 = B)).card =
      m * (n - 1) := by omega
  have hNBA : ((w63_pairFinset (qOriginalGraph m n)).filter
        (fun p => D p.1 = B ∧ D p.2 = A)).card =
      m * (n - 1) := by
    rw [← w63_card_pairs_swap _ D A B]
    exact hNAB
  have hsplitB := w63_card_fst_split (qOriginalGraph m n) D
    (r := B) (s := A) (Ne.symm hAB) (fun a => (hD a).symm)
  have hrowB : ((w63_pairFinset (qOriginalGraph m n)).filter
        (fun p => D p.1 = B)).card =
      m * n * (n - 1) - m * (n - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := w63_pairFinset (qOriginalGraph m n))
      (p := fun p => D p.1 = A)
    have e : (w63_pairFinset (qOriginalGraph m n)).filter
          (fun p => ¬ D p.1 = A) =
        (w63_pairFinset (qOriginalGraph m n)).filter
          (fun p => D p.1 = B) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro hp
        refine ⟨hp.1, ?_⟩
        rcases hD p.1 with hA | hB
        · exact absurd hA hp.2
        · exact hB
      · intro hp
        refine ⟨hp.1, fun hA => by
          rw [hA] at hp
          exact hAB hp.2⟩
    rw [e, hrowA, w63_q_total_pairs] at hpart
    have hle : m * (m - 1) + m * (n - 1) ≤
        m * (m - 1) + m * n * (n - 1) := by
      apply Nat.add_le_add_left
      calc m * (n - 1) = m * 1 * (n - 1) := by ring
        _ ≤ m * n * (n - 1) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_left
            omega
    omega
  rw [hrowB, hNBA] at hsplitB
  have hNBB : ((w63_pairFinset (qOriginalGraph m n)).filter
        (fun p => D p.1 = B ∧ D p.2 = B)).card =
      m * (n - 1) * (n - 2) := by
    have h1 : m * n * (n - 1) - m * (n - 1) =
        m * (n - 1) + m * (n - 1) * (n - 2) := by
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero => omega
          | succ n =>
              show m * (n + 1 + 1) * (n + 1) - m * (n + 1) =
                m * (n + 1) + m * (n + 1) * n
              have e1 : m * (n + 1 + 1) * (n + 1) =
                  m * (n + 1) * n + 2 * (m * (n + 1)) := by ring
              rw [e1, show 2 * (m * (n + 1)) =
                  m * (n + 1) + m * (n + 1) from by ring]
              omega
    omega
  have hpush := w63_q_push_conditions (m := m) (n := n)
  unfold qGraph
  rw [w63_push_sombor _ _ hpush.1 hpush.2]
  have hweighted : ∑ p ∈ w63_pairFinset (qOriginalGraph m n),
        w63_term (D p.1) (D p.2) =
      (m * (m - 1) : ℕ) * ((m + n - 2 : ℕ) * Real.sqrt 2) +
        (m * (n - 1) : ℕ) *
          Real.sqrt (((m : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2) +
        (m * (n - 1) : ℕ) *
          Real.sqrt (((m : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2) +
        (m * (n - 1) * (n - 2) : ℕ) *
          ((n - 1 : ℕ) * Real.sqrt 2) := by
    rw [w63_weighted_two _ D hAB hD, hNAA, hNAB, hNBA, hNBB]
    have htermAA : w63_term A A = (m + n - 2 : ℕ) * Real.sqrt 2 := by
      rw [w63_term_self]
    have htermBB : w63_term B B = (n - 1 : ℕ) * Real.sqrt 2 := by
      rw [w63_term_self]
    have htermAB : w63_term A B =
        Real.sqrt (((m : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2) := by
      unfold w63_term
      congr 1
      have hAcast : ((A : ℕ) : ℝ) = (m : ℝ) + n - 2 := by
        rw [hAdef, Nat.cast_sub (by omega)]
        push_cast
        ring
      have hBcast : ((B : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [hBdef, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hAcast, hBcast]
    have htermBA : w63_term B A =
        Real.sqrt (((m : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2) := by
      rw [w63_term_comm]
      exact htermAB
    rw [htermAA, htermAB, htermBA, htermBB]
  rw [← hweighted]
  congr 1
theorem prove_claim_2 : claim_2 := by
  intro m n hm hn
  by_cases hm2 : 2 ≤ m
  · rw [w63_q_so_of_m_ge_two hm2 hn]
    have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm]
      norm_num
    have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hn2' : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]
      norm_num
    have hmn' : ((m + n - 2 : ℕ) : ℝ) = (m : ℝ) + n - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast [hm', hn', hn2', hmn']
    ring
  · have hm1 : m = 1 := by omega
    subst hm1
    have hpush := w63_q_push_conditions (m := 1) (n := n)
    unfold qGraph
    rw [w63_push_sombor _ _ hpush.1 hpush.2]
    have hD : ∀ a, w63_qWeight 1 n a = n - 1 := by
      intro a
      rw [w63_qWeight_eq (by norm_num) hn]
      split_ifs <;> omega
    have hsum : ∑ p ∈ w63_pairFinset (qOriginalGraph 1 n),
          w63_term
            (∑ a ∈ Finset.univ.filter
                (fun a => qMap 1 n a = qMap 1 n p.1),
              graphDegree (qOriginalGraph 1 n) a)
            (∑ a ∈ Finset.univ.filter
                (fun a => qMap 1 n a = qMap 1 n p.2),
              graphDegree (qOriginalGraph 1 n) a) =
        (n * (n - 1) : ℕ) * ((n - 1 : ℕ) * Real.sqrt 2) := by
      rw [Finset.sum_congr rfl
        (g := fun _ => w63_term (n - 1) (n - 1))
        (by
          intro p _
          have e1 : (∑ a ∈ Finset.univ.filter
                (fun a => qMap 1 n a = qMap 1 n p.1),
              graphDegree (qOriginalGraph 1 n) a) = n - 1 := hD p.1
          have e2 : (∑ a ∈ Finset.univ.filter
                (fun a => qMap 1 n a = qMap 1 n p.2),
              graphDegree (qOriginalGraph 1 n) a) = n - 1 := hD p.2
          rw [e1, e2]),
        Finset.sum_const, w63_q_total_pairs]
      simp [w63_term_self, smul_eq_mul]
    rw [hsum]
    have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hsqrt : Real.sqrt (((1 : ℝ) + n - 2) ^ 2 +
        ((n : ℝ) - 1) ^ 2) = ((n : ℝ) - 1) * Real.sqrt 2 := by
      have e : ((1 : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2 =
          (((n : ℝ) - 1) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      rw [e, Real.sqrt_sq]
      have hnn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have h2 : (1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 1 ≤ n by omega)
        linarith
      positivity
    push_cast [hn']
    rw [hsqrt]
    ring

end Sub.S9300
