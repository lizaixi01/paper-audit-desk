import Mathlib
import Audit.A8661

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9299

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
lemma w63_eq_contact_of_heq {V : ℕ → Type} (x : ∀ i, V i)
    {i j : ℕ} (h : i = j) {v : V i} (hh : HEq v (x j)) : v = x i := by
  subst h
  exact eq_of_heq hh
lemma w63_disjoint_degree {k : ℕ} {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (i : Fin k) (u : V i.val) :
    graphDegree (disjointUnionGraph k V G) ⟨i, u⟩ =
      graphDegree (G i.val) u := by
  classical
  rw [w63_degree_eq_card_filter, w63_degree_eq_card_filter]
  symm
  apply Finset.card_bij (fun v _ => (⟨i, v⟩ :
    Sigma fun i : Fin k => V i.val))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨i, u, v, rfl, rfl, hv⟩
  · intro v _ v' _ hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨i', u', v', ha, hb, huv⟩ := hw
    have hi : i' = i := congrArg Sigma.fst ha.symm
    subst hi
    have hu : u' = u :=
      (eq_of_heq (Sigma.mk.inj_iff.mp ha).2).symm
    subst hu
    exact ⟨v', by simp [huv], hb.symm⟩
lemma w63_zmod_natCast_eq_zero_iff {q n : ℕ} :
    (n : ZMod q) = 0 ↔ q ∣ n := by
  have h := ZMod.natCast_eq_natCast_iff n 0 q
  simp only [Nat.cast_zero] at h
  rw [h]
  constructor
  · intro hm
    exact Nat.dvd_of_mod_eq_zero hm
  · intro hd
    exact Nat.mod_eq_zero_of_dvd hd
lemma w63_cycle_degree {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (a : ZMod q) : graphDegree (cycleGraph q) a = 2 := by
  classical
  have h1 : (1 : ZMod q) ≠ 0 := by
    intro hh
    have hd : q ∣ 1 := by
      have : ((1 : ℕ) : ZMod q) = 0 := by exact_mod_cast hh
      exact w63_zmod_natCast_eq_zero_iff.mp this
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hh
    have hd : q ∣ 2 := by
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hh
      exact w63_zmod_natCast_eq_zero_iff.mp this
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [w63_degree_eq_card_filter]
  have hneigh : @Finset.filter (ZMod q) ((cycleGraph q).Adj a)
        (Classical.decPred _) Finset.univ = {a + 1, a - 1} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      exact h.2
    · intro h
      refine ⟨?_, h⟩
      rcases h with rfl | rfl
      · intro hh
        apply h1
        have : a + 1 - a = 0 := by rw [← hh]; ring
        simpa using this
      · intro hh
        apply h1
        have e1 : a - (a - 1) = 1 := by ring
        rw [← hh] at e1
        simpa using e1.symm
  rw [hneigh, Finset.card_pair]
  intro hh
  apply h2
  have : (a + 1) - (a - 1) = 0 := by rw [hh]; ring
  have e : (a + 1) - (a - 1) = 2 := by ring
  rw [e] at this
  exact this
lemma w63_contact_card {q k h : ℕ} [NeZero q]
    (hh : (h : ZMod q) ≠ 0) :
    (Finset.univ.filter (fun a : Sigma fun _i : Fin k => ZMod q =>
      (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
      (a.2 = 0 ∧ 0 < a.1.val))).card = 2 * (k - 1) := by
  classical
  have hset : Finset.univ.filter
        (fun a : Sigma fun _i : Fin k => ZMod q =>
          (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
          (a.2 = 0 ∧ 0 < a.1.val)) =
      (Finset.univ.image (fun i : Fin (k - 1) =>
        (⟨⟨i.val + 1, by have hlt := i.isLt; omega⟩, (0 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q))) ∪
      (Finset.univ.image (fun i : Fin (k - 1) =>
        (⟨⟨i.val, by have hlt := i.isLt; omega⟩, (h : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q))) := by
    ext a
    obtain ⟨i, u⟩ := a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · intro hcase
      rcases hcase with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
      · refine Or.inl ⟨⟨i.val - 1, by have hlt := i.isLt; omega⟩, ?_⟩
        congr 1
        apply Fin.ext
        simp
        omega
    · intro hcase
      rcases hcase with ⟨j, hj⟩ | ⟨j, hj⟩
      · have h1 : i.val = j.val + 1 := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hj.symm
          simpa using this
        have h2 : u = 0 := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.2) hj.symm
          simpa using this
        exact Or.inr ⟨h2, by omega⟩
      · have h1 : i.val = j.val := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hj.symm
          simpa using this
        have h2 : u = (h : ZMod q) := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.2) hj.symm
          simpa using this
        exact Or.inl ⟨h2, by have := j.isLt; omega⟩
  rw [hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn,
      Finset.card_univ, Fintype.card_fin]
    omega
    · intro i _ j _ hij
      have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
        a.1.val) hij
      simp at this
      exact Fin.ext this
    · intro i _ j _ hij
      have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
        a.1.val) hij
      simp at this
      exact Fin.ext (by omega)
  · rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ha'
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := ha'
    have h2 := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
      a.2) hj
    simp at h2
    exact hh h2
lemma w63_term_two_two : w63_term 2 2 = 2 * Real.sqrt 2 := by
  rw [w63_term_self]
  norm_num
lemma w63_h_cast_ne_zero {q h : ℕ} (hh1 : 1 ≤ h) (hhq : h < q) :
    (h : ZMod q) ≠ 0 := by
  intro hh
  have hd : q ∣ h := w63_zmod_natCast_eq_zero_iff.mp hh
  have := Nat.le_of_dvd (by omega) hd
  omega
lemma w63_h_cast_ne_one {q h : ℕ} (hh2 : 2 ≤ h) (h2h : 2 * h ≤ q) :
    (h : ZMod q) ≠ 1 := by
  intro hh
  have hlt : h < q := by omega
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt hlt] at hv
  have h1v : (1 : ZMod q).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  rw [h1v] at hv
  omega
lemma w63_h_cast_add_one_ne_zero {q h : ℕ} (hh2 : 2 ≤ h)
    (h2h : 2 * h ≤ q) : (h : ZMod q) + 1 ≠ 0 := by
  intro hh
  have e : ((h + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    exact hh
  have hd : q ∣ h + 1 := w63_zmod_natCast_eq_zero_iff.mp e
  have := Nat.le_of_dvd (by omega) hd
  omega
lemma w63_chainMap_of_cond1 {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (i : Fin k) (u : V i.val)
    (h1 : u = y i.val ∧ i.val + 1 < k) :
    chainMap k V x y ⟨i, u⟩ =
      Sum.inl ⟨i.val, by omega⟩ := by
  unfold chainMap
  dsimp only
  simp [h1]
  rfl
lemma w63_chainMap_of_cond2 {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (i : Fin k) (u : V i.val)
    (h1 : ¬ (u = y i.val ∧ i.val + 1 < k))
    (h2 : u = x i.val ∧ 0 < i.val) :
    chainMap k V x y ⟨i, u⟩ =
      Sum.inl ⟨i.val - 1, by have hlt := i.isLt; omega⟩ := by
  unfold chainMap
  dsimp only
  simp [h2]
  simp [h1]
  rfl
lemma w63_chainMap_of_neither {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (i : Fin k) (u : V i.val)
    (h1 : ¬ (u = y i.val ∧ i.val + 1 < k))
    (h2 : ¬ (u = x i.val ∧ 0 < i.val)) :
    chainMap k V x y ⟨i, u⟩ =
      Sum.inr ⟨i, ⟨u, by
        constructor
        · by_cases hi : i.val = 0
          · exact Or.inl hi
          · exact Or.inr (fun hv => h2 ⟨hv, by omega⟩)
        · by_cases hi : i.val + 1 = k
          · exact Or.inl hi
          · refine Or.inr (fun hv => h1 ⟨hv, ?_⟩)
            have hlt := i.isLt
            omega⟩⟩ := by
  unfold chainMap
  dsimp only
  simp [h1, h2]
  rfl
lemma w63_chainMap_eq_inl_iff {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (hxy : ∀ i, x i ≠ y i)
    (a : Sigma fun i : Fin k => V i.val) (j : Fin (k - 1)) :
    chainMap k V x y a = Sum.inl j ↔
      a = ⟨⟨j.val, by have hlt := j.isLt; omega⟩, y j.val⟩ ∨
      a = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, x (j.val + 1)⟩ := by
  obtain ⟨i, u⟩ := a
  constructor
  · intro h
    by_cases h1 : u = y i.val ∧ i.val + 1 < k
    · rw [w63_chainMap_of_cond1 x y i u h1] at h
      have hij : i.val = j.val := by
        injection h with h'
        exact congrArg Fin.val h'
      left
      obtain ⟨rfl, hi⟩ := h1
      congr 1
      · apply Fin.ext
        exact hij
      · rw [hij]
    · by_cases h2 : u = x i.val ∧ 0 < i.val
      · rw [w63_chainMap_of_cond2 x y i u h1 h2] at h
        have hij : i.val - 1 = j.val := by
          injection h with h'
          exact congrArg Fin.val h'
        right
        obtain ⟨rfl, hi⟩ := h2
        congr 1
        · apply Fin.ext
          show i.val = j.val + 1
          omega
        · have e : i.val = j.val + 1 := by
            have hlt := i.isLt
            omega
          rw [e]
      · rw [w63_chainMap_of_neither x y i u h1 h2] at h
        cases h
  · intro h
    rcases h with h | h
    · have hij : i.val = j.val := by
        have hcomp := congrArg
          (fun a : Sigma fun i : Fin k => V i.val => a.1.val) h
        simpa using hcomp
      have hu : u = y i.val :=
        w63_eq_contact_of_heq y hij (Sigma.mk.inj_iff.mp h).2
      have hlt : i.val + 1 < k := by
        have := j.isLt
        omega
      rw [w63_chainMap_of_cond1 x y i u ⟨hu, hlt⟩]
      congr 1
      apply Fin.ext
      exact hij
    · have hij : i.val = j.val + 1 := by
        have hcomp := congrArg
          (fun a : Sigma fun i : Fin k => V i.val => a.1.val) h
        simpa using hcomp
      have hu : u = x i.val :=
        w63_eq_contact_of_heq x hij (Sigma.mk.inj_iff.mp h).2
      have h1 : ¬ (u = y i.val ∧ i.val + 1 < k) := by
        intro hc
        rw [hu] at hc
        exact hxy i.val hc.1
      rw [w63_chainMap_of_cond2 x y i u h1 ⟨hu, by omega⟩]
      congr 1
      apply Fin.ext
      show i.val - 1 = j.val
      omega
lemma w63_chainMap_eq_inr {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (a : Sigma fun i : Fin k => V i.val)
    (w : Sigma fun i : Fin k =>
      {v : V i.val // (i.val = 0 ∨ v ≠ x i.val) ∧
        (i.val + 1 = k ∨ v ≠ y i.val)})
    (h : chainMap k V x y a = Sum.inr w) :
    a = ⟨w.1, w.2.1⟩ := by
  obtain ⟨i, u⟩ := a
  by_cases h1 : u = y i.val ∧ i.val + 1 < k
  · rw [w63_chainMap_of_cond1 x y i u h1] at h
    cases h
  · by_cases h2 : u = x i.val ∧ 0 < i.val
    · rw [w63_chainMap_of_cond2 x y i u h1 h2] at h
      cases h
    · rw [w63_chainMap_of_neither x y i u h1 h2] at h
      have hw : w = ⟨i, ⟨u, by
          constructor
          · by_cases hi : i.val = 0
            · exact Or.inl hi
            · exact Or.inr (fun hv => h2 ⟨hv, by omega⟩)
          · by_cases hi : i.val + 1 = k
            · exact Or.inl hi
            · refine Or.inr (fun hv => h1 ⟨hv, ?_⟩)
              have hlt := i.isLt
              omega⟩⟩ :=
        Sum.inr.inj h.symm
      rw [hw]
lemma w63_chainMap_injective_or_identified {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (hxy : ∀ i, x i ≠ y i)
    (a a' : Sigma fun i : Fin k => V i.val)
    (h : chainMap k V x y a = chainMap k V x y a') :
    a = a' ∨ ∃ j : Fin (k - 1),
      (a = ⟨⟨j.val, by have hlt := j.isLt; omega⟩, y j.val⟩ ∧
        a' = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
          x (j.val + 1)⟩) ∨
      (a = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
          x (j.val + 1)⟩ ∧
        a' = ⟨⟨j.val, by have hlt := j.isLt; omega⟩, y j.val⟩) := by
  cases hca : chainMap k V x y a with
  | inl j =>
      rw [hca] at h
      have ha := (w63_chainMap_eq_inl_iff x y hxy a j).mp hca
      have ha' := (w63_chainMap_eq_inl_iff x y hxy a' j).mp h.symm
      rcases ha with ha | ha <;> rcases ha' with ha' | ha'
      · exact Or.inl (ha.trans ha'.symm)
      · exact Or.inr ⟨j, Or.inl ⟨ha, ha'⟩⟩
      · exact Or.inr ⟨j, Or.inr ⟨ha, ha'⟩⟩
      · exact Or.inl (ha.trans ha'.symm)
  | inr w =>
      rw [hca] at h
      have ha := w63_chainMap_eq_inr x y a w hca
      have ha' := w63_chainMap_eq_inr x y a' w h.symm
      exact Or.inl (ha.trans ha'.symm)
noncomputable def w63_spiroWeight (q h k : ℕ) [NeZero q]
    (a : Sigma fun _i : Fin k => ZMod q) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b =>
      chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) b =
        chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) a),
    graphDegree (disjointUnionGraph k (fun _ => ZMod q)
      (fun _ => cycleGraph q)) b
lemma w63_spiro_degree_disjoint {q k : ℕ} [NeZero q] (hq : 3 ≤ q)
    (a : Sigma fun _i : Fin k => ZMod q) :
    graphDegree (disjointUnionGraph k (fun _ => ZMod q)
      (fun _ => cycleGraph q)) a = 2 := by
  obtain ⟨i, u⟩ := a
  rw [w63_disjoint_degree (fun _ => cycleGraph q) i u]
  exact w63_cycle_degree hq u
lemma w63_spiroWeight_eq {q h k : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hh : (h : ZMod q) ≠ 0)
    (a : Sigma fun _i : Fin k => ZMod q) :
    w63_spiroWeight q h k a =
      if (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
          (a.2 = 0 ∧ 0 < a.1.val) then 4 else 2 := by
  classical
  have hxy : ∀ i : ℕ, (0 : ZMod q) ≠ (h : ZMod q) :=
    fun _ => Ne.symm hh
  obtain ⟨i, u⟩ := a
  by_cases hc : (u = (h : ZMod q) ∧ i.val + 1 < k) ∨
      (u = 0 ∧ 0 < i.val)
  · rw [if_pos hc]
    rcases hc with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
    · have hmap : chainMap k (fun _ => ZMod q) (fun _ => 0)
            (fun _ => (h : ZMod q)) ⟨i, (h : ZMod q)⟩ =
          Sum.inl ⟨i.val, by omega⟩ :=
        w63_chainMap_of_cond1 _ _ i _ ⟨rfl, hi⟩
      have hfiber : Finset.univ.filter (fun b =>
            chainMap k (fun _ => ZMod q) (fun _ => 0)
                (fun _ => (h : ZMod q)) b =
              chainMap k (fun _ => ZMod q) (fun _ => 0)
                (fun _ => (h : ZMod q)) ⟨i, (h : ZMod q)⟩) =
          {⟨i, (h : ZMod q)⟩,
            ⟨⟨i.val + 1, hi⟩, (0 : ZMod q)⟩} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rw [hmap, w63_chainMap_eq_inl_iff _ _ hxy b ⟨i.val, by omega⟩]
      unfold w63_spiroWeight
      rw [hfiber, Finset.sum_pair]
      · simp [w63_spiro_degree_disjoint hq]
      · intro hcontra
        have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
          a.1.val) hcontra
        simp at this
    · have hmap : chainMap k (fun _ => ZMod q) (fun _ => 0)
            (fun _ => (h : ZMod q)) ⟨i, (0 : ZMod q)⟩ =
          Sum.inl ⟨i.val - 1, by have hlt := i.isLt; omega⟩ := by
        apply w63_chainMap_of_cond2
        · intro hc1
          exact hh hc1.1.symm
        · exact ⟨rfl, hi⟩
      have hfiber : Finset.univ.filter (fun b =>
            chainMap k (fun _ => ZMod q) (fun _ => 0)
                (fun _ => (h : ZMod q)) b =
              chainMap k (fun _ => ZMod q) (fun _ => 0)
                (fun _ => (h : ZMod q)) ⟨i, (0 : ZMod q)⟩) =
          {⟨⟨i.val - 1, by have hlt := i.isLt; omega⟩, (h : ZMod q)⟩,
            ⟨i, (0 : ZMod q)⟩} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rw [hmap, w63_chainMap_eq_inl_iff _ _ hxy b
          ⟨i.val - 1, by have hlt := i.isLt; omega⟩]
        constructor
        · intro hb
          rcases hb with hb | hb
          · left
            exact hb
          · right
            rw [hb]
            congr 1
            · apply Fin.ext
              simp
              omega
        · intro hb
          rcases hb with rfl | rfl
          · left
            rfl
          · right
            congr 1
            · apply Fin.ext
              simp
              omega
      unfold w63_spiroWeight
      rw [hfiber, Finset.sum_pair]
      · simp [w63_spiro_degree_disjoint hq]
      · intro hcontra
        have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
          a.1.val) hcontra
        simp at this
        omega
  · rw [if_neg hc]
    have hfiber : Finset.univ.filter (fun b =>
          chainMap k (fun _ => ZMod q) (fun _ => 0)
              (fun _ => (h : ZMod q)) b =
            chainMap k (fun _ => ZMod q) (fun _ => 0)
              (fun _ => (h : ZMod q)) ⟨i, u⟩) =
        {⟨i, u⟩} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hb
        rcases w63_chainMap_injective_or_identified _ _ hxy b ⟨i, u⟩ hb
          with hba | ⟨j, hcase | hcase⟩
        · exact hba
        · exfalso
          apply hc
          right
          have hcomp := congrArg
            (fun a : Sigma fun _i : Fin k => ZMod q => a.1.val) hcase.2
          have hu : u = 0 :=
            w63_eq_contact_of_heq (fun _ => (0 : ZMod q))
              (by simpa using hcomp)
              (Sigma.mk.inj_iff.mp hcase.2).2
          refine ⟨hu, ?_⟩
          have : i.val = j.val + 1 := by simpa using hcomp
          omega
        · exfalso
          apply hc
          left
          have hcomp := congrArg
            (fun a : Sigma fun _i : Fin k => ZMod q => a.1.val) hcase.2
          have hu : u = (h : ZMod q) :=
            w63_eq_contact_of_heq (fun _ => (h : ZMod q))
              (by simpa using hcomp)
              (Sigma.mk.inj_iff.mp hcase.2).2
          refine ⟨hu, ?_⟩
          have : i.val = j.val := by simpa using hcomp
          have := j.isLt
          omega
      · intro hb
        rw [hb]
    unfold w63_spiroWeight
    rw [hfiber, Finset.sum_singleton, w63_spiro_degree_disjoint hq]
lemma w63_spiro_push_conditions {q h k : ℕ} [NeZero q]
    (hh : (h : ZMod q) ≠ 0) :
    (∀ a b, (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q)).Adj a b →
      chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) a ≠
        chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) b) ∧
    (∀ a b a' b', (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q)).Adj a b →
      (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q)).Adj a' b' →
      chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) a =
        chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) a' →
      chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) b =
        chainMap k (fun _ => ZMod q) (fun _ => 0)
          (fun _ => (h : ZMod q)) b' →
      a = a' ∧ b = b') := by
  have hxy : ∀ i : ℕ, (0 : ZMod q) ≠ (h : ZMod q) :=
    fun _ => Ne.symm hh
  have hcomp_of_adj : ∀ {a b : Sigma fun _i : Fin k => ZMod q},
      (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q)).Adj a b → a.1.val = b.1.val := by
    intro a b hadj
    obtain ⟨i, u, v, ha, hb, -⟩ := hadj
    rw [ha, hb]
  have hne_of_adj : ∀ {a b : Sigma fun _i : Fin k => ZMod q},
      (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q)).Adj a b → a ≠ b := by
    intro a b hadj hab
    subst hab
    exact (disjointUnionGraph k (fun _ => ZMod q)
      (fun _ => cycleGraph q)).irrefl hadj
  constructor
  · intro a b hadj hmap
    rcases w63_chainMap_injective_or_identified _ _ hxy a b hmap
      with hab | ⟨j, hcase | hcase⟩
    · exact hne_of_adj hadj hab
    · have h1 : a.1.val = j.val := by rw [hcase.1]
      have h2 : b.1.val = j.val + 1 := by rw [hcase.2]
      have hcomp := hcomp_of_adj hadj
      omega
    · have h1 : a.1.val = j.val + 1 := by rw [hcase.1]
      have h2 : b.1.val = j.val := by rw [hcase.2]
      have hcomp := hcomp_of_adj hadj
      omega
  · intro a b a' b' hadj hadj' hmap_a hmap_b
    have hcomp_ab := hcomp_of_adj hadj
    have hcomp_a'b' := hcomp_of_adj hadj'
    rcases w63_chainMap_injective_or_identified _ _ hxy a a' hmap_a
      with haa | ⟨j, hcase_a | hcase_a⟩ <;>
      rcases w63_chainMap_injective_or_identified _ _ hxy b b' hmap_b
        with hbb | ⟨t, hcase_b | hcase_b⟩
    · exact ⟨haa, hbb⟩
    · exfalso
      have h1 : b.1.val = t.val := by rw [hcase_b.1]
      have h2 : b'.1.val = t.val + 1 := by rw [hcase_b.2]
      have h3 : a.1.val = a'.1.val := by rw [haa]
      omega
    · exfalso
      have h1 : b.1.val = t.val + 1 := by rw [hcase_b.1]
      have h2 : b'.1.val = t.val := by rw [hcase_b.2]
      have h3 : a.1.val = a'.1.val := by rw [haa]
      omega
    · exfalso
      have h1 : a.1.val = j.val := by rw [hcase_a.1]
      have h2 : a'.1.val = j.val + 1 := by rw [hcase_a.2]
      have h3 : b.1.val = b'.1.val := by rw [hbb]
      omega
    · exfalso
      have h1 : a.1.val = j.val := by rw [hcase_a.1]
      have h2 : a'.1.val = j.val + 1 := by rw [hcase_a.2]
      have h3 : b.1.val = t.val := by rw [hcase_b.1]
      have h4 : b'.1.val = t.val + 1 := by rw [hcase_b.2]
      have hjt : j.val = t.val := by omega
      apply hne_of_adj hadj
      rw [hcase_a.1, hcase_b.1]
      congr 1
      · apply Fin.ext
        exact hjt
    · exfalso
      have h1 : a.1.val = j.val := by rw [hcase_a.1]
      have h2 : a'.1.val = j.val + 1 := by rw [hcase_a.2]
      have h3 : b.1.val = t.val + 1 := by rw [hcase_b.1]
      have h4 : b'.1.val = t.val := by rw [hcase_b.2]
      omega
    · exfalso
      have h1 : a.1.val = j.val + 1 := by rw [hcase_a.1]
      have h2 : a'.1.val = j.val := by rw [hcase_a.2]
      have h3 : b.1.val = b'.1.val := by rw [hbb]
      omega
    · exfalso
      have h1 : a.1.val = j.val + 1 := by rw [hcase_a.1]
      have h2 : a'.1.val = j.val := by rw [hcase_a.2]
      have h3 : b.1.val = t.val := by rw [hcase_b.1]
      have h4 : b'.1.val = t.val + 1 := by rw [hcase_b.2]
      omega
    · exfalso
      have h1 : a.1.val = j.val + 1 := by rw [hcase_a.1]
      have h2 : a'.1.val = j.val := by rw [hcase_a.2]
      have h3 : b.1.val = t.val + 1 := by rw [hcase_b.1]
      have h4 : b'.1.val = t.val := by rw [hcase_b.2]
      have hjt : j.val = t.val := by omega
      apply hne_of_adj hadj
      rw [hcase_a.1, hcase_b.1]
      congr 1
      · apply Fin.ext
        simp [hjt]
lemma w63_term_four_four : w63_term 4 4 = 4 * Real.sqrt 2 := by
  rw [w63_term_self]
  norm_num
lemma w63_term_four_two : w63_term 4 2 = 2 * Real.sqrt 5 := by
  unfold w63_term
  have e : ((4 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 =
      (2 * Real.sqrt 5) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [e, Real.sqrt_sq (by positivity)]
lemma w63_spiro_so_of_n44 {q h k : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hh : (h : ZMod q) ≠ 0) (hk : 1 ≤ k) (N44 : ℕ)
    (hN44 : ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
      (fun p => w63_spiroWeight q h k p.1 = 4 ∧
        w63_spiroWeight q h k p.2 = 4)).card = N44) :
    somborIndex (spiroGraph q h k) =
      (1 / 2) * ((N44 : ℝ) * (4 * Real.sqrt 2) +
        (4 * (k : ℝ) - 4 - N44) * (2 * Real.sqrt 5) +
        (4 * (k : ℝ) - 4 - N44) * (2 * Real.sqrt 5) +
        (2 * (q : ℝ) * k - 8 * (k : ℝ) + 8 + N44) *
          (2 * Real.sqrt 2)) := by
  classical
  set D := w63_spiroWeight q h k with hDdef
  have hD : ∀ a, D a = 4 ∨ D a = 2 := by
    intro a
    rw [hDdef, w63_spiroWeight_eq hq hh]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcontact_card : (Finset.univ.filter (fun a => D a = 4)).card =
      2 * (k - 1) := by
    have e : Finset.univ.filter (fun a => D a = 4) =
        Finset.univ.filter (fun a : Sigma fun _i : Fin k => ZMod q =>
          (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
          (a.2 = 0 ∧ 0 < a.1.val)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hDdef, w63_spiroWeight_eq hq hh]
      split_ifs with hc
      · simp [hc]
      · simp [hc]
    rw [e]
    exact w63_contact_card hh
  have hrow4 : ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
        (fun p => D p.1 = 4)).card = 4 * (k - 1) := by
    rw [w63_card_pairs_fst_eq]
    rw [Finset.sum_congr rfl (g := fun _ => 2)
      (by intro a _
          exact w63_spiro_degree_disjoint hq a),
      Finset.sum_const, hcontact_card, smul_eq_mul]
    ring
  have htotal : (w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).card = 2 * q * k := by
    rw [← w63_sum_degree_eq_card_pairs]
    rw [Finset.sum_congr rfl (g := fun _ => 2)
      (by intro a _
          exact w63_spiro_degree_disjoint hq a),
      Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
    simp [ZMod.card q, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hsplit4 := w63_card_fst_split
    (disjointUnionGraph k (fun _ => ZMod q) (fun _ => cycleGraph q)) D
    (r := 4) (s := 2) (by norm_num) hD
  rw [hrow4, hN44] at hsplit4
  have hN42 : ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
        (fun p => D p.1 = 4 ∧ D p.2 = 2)).card =
      4 * (k - 1) - N44 := by omega
  have hN24 : ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
        (fun p => D p.1 = 2 ∧ D p.2 = 4)).card =
      4 * (k - 1) - N44 := by
    rw [← w63_card_pairs_swap _ D 4 2]
    exact hN42
  have hsplit2 := w63_card_fst_split
    (disjointUnionGraph k (fun _ => ZMod q) (fun _ => cycleGraph q)) D
    (r := 2) (s := 4) (by norm_num) (fun a => (hD a).symm)
  have hrow2 : ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
        (fun p => D p.1 = 2)).card =
      2 * q * k - 4 * (k - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q)))
      (p := fun p => D p.1 = 4)
    have e : (w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
          (fun _ => cycleGraph q))).filter (fun p => ¬ D p.1 = 4) =
        (w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
          (fun _ => cycleGraph q))).filter (fun p => D p.1 = 2) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro hp
        refine ⟨hp.1, ?_⟩
        rcases hD p.1 with h4 | h2
        · exact absurd h4 hp.2
        · exact h2
      · intro hp
        refine ⟨hp.1, fun h4 => by omega⟩
    rw [e, hrow4, htotal] at hpart
    omega
  rw [hrow2, hN24] at hsplit2
  have hN22 : ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
        (fun p => D p.1 = 2 ∧ D p.2 = 2)).card =
      2 * q * k - 4 * (k - 1) - (4 * (k - 1) - N44) := by omega
  have hpush := w63_spiro_push_conditions (q := q) (h := h) (k := k) hh
  unfold spiroGraph
  show somborIndex (pushGraph
      (disjointUnionGraph k (fun _ => ZMod q) (fun _ => cycleGraph q))
      (chainMap k (fun _ => ZMod q) (fun _ => 0)
        (fun _ => (h : ZMod q)))) = _
  rw [w63_push_sombor _ _ hpush.1 hpush.2]
  have hweighted : ∑ p ∈ w63_pairFinset
        (disjointUnionGraph k (fun _ => ZMod q) (fun _ => cycleGraph q)),
      w63_term (D p.1) (D p.2) =
      (N44 : ℝ) * (4 * Real.sqrt 2) +
        (4 * (k : ℝ) - 4 - N44) * (2 * Real.sqrt 5) +
        (4 * (k : ℝ) - 4 - N44) * (2 * Real.sqrt 5) +
        (2 * (q : ℝ) * k - 8 * (k : ℝ) + 8 + N44) *
          (2 * Real.sqrt 2) := by
    rw [w63_weighted_two _ D (by norm_num) hD, hN44, hN42, hN24, hN22,
      w63_term_four_four, w63_term_four_two, w63_term_two_two]
    have hterm24 : w63_term 2 4 = 2 * Real.sqrt 5 := by
      rw [w63_term_comm]
      exact w63_term_four_two
    rw [hterm24]
    have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_num
    have hN44_le : N44 ≤ 4 * (k - 1) := by omega
    have hle1 : 4 * (k - 1) ≤ 2 * q * k := by
      have hqk : 2 * k ≤ q * k := by
        apply Nat.mul_le_mul_right
        omega
      have h2qk : 2 * q * k = 2 * (q * k) := by ring
      omega
    have hle2 : 4 * (k - 1) - N44 ≤ 2 * q * k - 4 * (k - 1) := by
      omega
    have hcast : ((2 * q * k - 4 * (k - 1) -
          (4 * (k - 1) - N44) : ℕ) : ℝ) =
        2 * (q : ℝ) * k - 4 * ((k - 1 : ℕ) : ℝ) -
          (4 * ((k - 1 : ℕ) : ℝ) - N44) := by
      rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_sub hN44_le]
      push_cast
      ring
    rw [hcast, hk']
    push_cast [Nat.cast_sub hN44_le, hk']
    ring
  rw [← hweighted]
  congr 1
lemma w63_spiro_n44_of_h_ge_two {q h k : ℕ} [NeZero q]
    (hh2 : 2 ≤ h) (h2h : 2 * h ≤ q) :
    ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
      (fun p => w63_spiroWeight q h k p.1 = 4 ∧
        w63_spiroWeight q h k p.2 = 4)).card = 0 := by
  classical
  have hq : 3 ≤ q := by omega
  have hh0 : (h : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by omega) (by omega)
  have hcontact : ∀ a : Sigma fun _i : Fin k => ZMod q,
      w63_spiroWeight q h k a = 4 ↔
        (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
        (a.2 = 0 ∧ 0 < a.1.val) := by
    intro a
    rw [w63_spiroWeight_eq hq hh0]
    split_ifs with hc
    · simp [hc]
    · simp [hc]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨a, b⟩ := p
  simp only [Finset.mem_filter, w63_mem_pairFinset] at hp
  obtain ⟨hadj, ha4, hb4⟩ := hp
  rw [hcontact] at ha4 hb4
  obtain ⟨i, u, v, ha, hb, huv⟩ := hadj
  subst ha
  subst hb
  simp only [] at ha4 hb4
  have hu : u = (h : ZMod q) ∨ u = 0 := by
    rcases ha4 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hv : v = (h : ZMod q) ∨ v = 0 := by
    rcases hb4 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨hne_uv, hadj_uv⟩ := huv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hne_uv rfl
  · rcases hadj_uv with hcase | hcase
    · exact w63_h_cast_add_one_ne_zero hh2 h2h hcase.symm
    · have hone : (h : ZMod q) = 1 := by
        have e : (h : ZMod q) = ((h : ZMod q) - 1) + 1 := by ring
        rw [← hcase] at e
        simpa using e
      exact w63_h_cast_ne_one hh2 h2h hone
  · rcases hadj_uv with hcase | hcase
    · have hone : (h : ZMod q) = 1 := by
        simpa using hcase
      exact w63_h_cast_ne_one hh2 h2h hone
    · have hzero : (h : ZMod q) + 1 = 0 := by
        rw [hcase]
        ring
      exact w63_h_cast_add_one_ne_zero hh2 h2h hzero
  · exact hne_uv rfl
theorem prove_claim_9 : claim_9 := by
  intro q h k hne hh2 h2h hk
  haveI := hne
  have hq : 3 ≤ q := by omega
  have hh0 : (h : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by omega) (by omega)
  rw [w63_spiro_so_of_n44 hq hh0 hk 0
    (w63_spiro_n44_of_h_ge_two hh2 h2h)]
  push_cast
  ring
lemma w63_spiro_n44_of_h_eq_one {q k : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hk : 2 ≤ k) :
    ((w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
      (fun p => w63_spiroWeight q 1 k p.1 = 4 ∧
        w63_spiroWeight q 1 k p.2 = 4)).card =
      2 * (k - 2) := by
  classical
  have hh0 : ((1 : ℕ) : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by norm_num) (by omega)
  have h1cast : ((1 : ℕ) : ZMod q) = 1 := by norm_num
  have hcontact : ∀ a : Sigma fun _i : Fin k => ZMod q,
      w63_spiroWeight q 1 k a = 4 ↔
        (a.2 = 1 ∧ a.1.val + 1 < k) ∨
        (a.2 = 0 ∧ 0 < a.1.val) := by
    intro a
    rw [w63_spiroWeight_eq hq hh0]
    split_ifs with hc
    · simp only [h1cast] at hc
      simp [hc]
    · simp only [h1cast] at hc
      simp [hc]
  set interior : Finset ((Sigma fun _i : Fin k => ZMod q) ×
      (Sigma fun _i : Fin k => ZMod q)) :=
    (Finset.univ.image (fun j : Fin (k - 2) =>
      ((⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (0 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q),
        (⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (1 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q)))) ∪
    (Finset.univ.image (fun j : Fin (k - 2) =>
      ((⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (1 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q),
        (⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (0 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q)))) with hinterior
  have hcard_interior : interior.card = 2 * (k - 2) := by
    rw [hinterior, Finset.card_union_of_disjoint,
      Finset.card_image_of_injOn, Finset.card_image_of_injOn,
      Finset.card_univ, Fintype.card_fin]
    · omega
    · intro i _ j _ hij
      have h1 := congrArg (fun p => p.1.1.val) hij
      simp at h1
      exact Fin.ext (by omega)
    · intro i _ j _ hij
      have h1 := congrArg (fun p => p.1.1.val) hij
      simp at h1
      exact Fin.ext (by omega)
    · refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hp'
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hp'
      have h2 := congrArg (fun p => p.1.2) (hi.trans hj.symm)
      simp at h2
      have h10 : (1 : ZMod q) ≠ 0 := by
        have := hh0
        rwa [h1cast] at this
      exact h10 h2.symm
  have hset : (w63_pairFinset (disjointUnionGraph k (fun _ => ZMod q)
        (fun _ => cycleGraph q))).filter
        (fun p => w63_spiroWeight q 1 k p.1 = 4 ∧
          w63_spiroWeight q 1 k p.2 = 4) = interior := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, w63_mem_pairFinset, hinterior,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hp
      obtain ⟨hadj, ha4, hb4⟩ := hp
      rw [hcontact] at ha4 hb4
      obtain ⟨i, u, v, ha, hb, huv⟩ := hadj
      subst ha
      subst hb
      simp only [] at ha4 hb4
      have hu : u = 1 ∨ u = 0 := by
        rcases ha4 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hv : v = 1 ∨ v = 0 := by
        rcases hb4 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hi_pos : 0 < i.val := by
        rcases ha4 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · rcases hb4 with ⟨h3, -⟩ | ⟨h3, h4⟩
          · exfalso
            exact huv.1 (by rw [h1, h3])
          · exact h4
        · exact h2
      have hi_lt : i.val + 1 < k := by
        rcases ha4 with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact h2
        · rcases hb4 with ⟨h3, h4⟩ | ⟨h3, -⟩
          · exact h4
          · exfalso
            exact huv.1 (by rw [h1, h3])
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv.1
      · right
        refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega
      · left
        refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega
      · exact absurd rfl huv.1
    · intro hp
      rcases hp with ⟨j, hj⟩ | ⟨j, hj⟩
      · have ha : a = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (0 : ZMod q)⟩ := congrArg Prod.fst hj.symm
        have hb : b = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (1 : ZMod q)⟩ := congrArg Prod.snd hj.symm
        subst ha
        subst hb
        have h10 : (1 : ZMod q) ≠ 0 := by
          have := hh0
          rwa [h1cast] at this
        refine ⟨⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
          (0 : ZMod q), (1 : ZMod q), rfl, rfl, ?_⟩, ?_, ?_⟩
        · refine ⟨fun hh => h10 hh.symm, Or.inl ?_⟩
          simp
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos _⟩
        · rw [hcontact]
          refine Or.inl ⟨rfl, ?_⟩
          show j.val + 1 + 1 < k
          have := j.isLt
          omega
      · have ha : a = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (1 : ZMod q)⟩ := congrArg Prod.fst hj.symm
        have hb : b = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (0 : ZMod q)⟩ := congrArg Prod.snd hj.symm
        subst ha
        subst hb
        have h10 : (1 : ZMod q) ≠ 0 := by
          have := hh0
          rwa [h1cast] at this
        refine ⟨⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
          (1 : ZMod q), (0 : ZMod q), rfl, rfl, ?_⟩, ?_, ?_⟩
        · refine ⟨h10, Or.inr ?_⟩
          simp
        · rw [hcontact]
          refine Or.inl ⟨rfl, ?_⟩
          show j.val + 1 + 1 < k
          have := j.isLt
          omega
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos _⟩
  rw [hset, hcard_interior]
theorem prove_claim_10 : claim_10 := by
  intro q k hne hq hk
  haveI := hne
  have hh0 : ((1 : ℕ) : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by norm_num) (by omega)
  rw [w63_spiro_so_of_n44 hq hh0 (by omega) (2 * (k - 2))
    (w63_spiro_n44_of_h_eq_one hq hk)]
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk]
    norm_num
  push_cast [hk2]
  ring

end Sub.S9299
