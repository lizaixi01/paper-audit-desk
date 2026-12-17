import Audit.A4037
import Audit.A4037s105

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6410

private def c105_symEquiv : Audit.A4037s105.GF4 ≃+ Audit.A4037.gbSym where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by rcases x with ⟨a, b⟩; rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl
  map_add' x y := by rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rfl

private lemma c105_sym_trace (x y : Audit.A4037s105.GF4) :
    x * y ^ 2 + x ^ 2 * y =
      algebraMap (ZMod 2) Audit.A4037s105.GF4
        (Audit.A4037.gbTracePair (c105_symEquiv x) (c105_symEquiv y)) := by
  revert x y
  decide

private def c105_wordEquiv (n : ℕ) : (Fin n → Audit.A4037s105.GF4) ≃+ Audit.A4037.gbWord n where
  toFun u i := c105_symEquiv (u i)
  invFun w i := c105_symEquiv.symm (w i)
  left_inv u := by funext i; exact c105_symEquiv.left_inv (u i)
  right_inv w := by funext i; exact c105_symEquiv.right_inv (w i)
  map_add' u v := by funext i; exact c105_symEquiv.map_add (u i) (v i)

private lemma c105_word_weight {n : ℕ} (u : Fin n → Audit.A4037s105.GF4) :
    Audit.A4037s105.hammingWeight u = Audit.A4037.gbWeight (c105_wordEquiv n u) := by
  unfold Audit.A4037s105.hammingWeight Audit.A4037.gbWeight
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, c105_wordEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  exact (map_eq_zero_iff c105_symEquiv c105_symEquiv.injective).not.symm

private lemma c105_trace_eq_zero_iff {n : ℕ} (u v : Fin n → Audit.A4037s105.GF4) :
    Audit.A4037s105.traceInner u v = 0 ↔
      Audit.A4037.gbDot (c105_wordEquiv n u) (c105_wordEquiv n v) = 0 := by
  have hsum :
      Audit.A4037s105.traceInner u v =
        algebraMap (ZMod 2) Audit.A4037s105.GF4
          (Audit.A4037.gbDot (c105_wordEquiv n u) (c105_wordEquiv n v)) := by
    unfold Audit.A4037s105.traceInner Audit.A4037.gbDot
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact c105_sym_trace (u i) (v i)
  rw [hsum]
  exact map_eq_zero_iff (algebraMap (ZMod 2) Audit.A4037s105.GF4) (RingHom.injective _)

private lemma c105_dual_card {n k : ℕ} (hk : k ≤ n) {C : Audit.A4037.gbWords n}
    (hadd : Audit.A4037.gbAdditive C) (hcard : C.card = 2 ^ (n - k)) :
    (Audit.A4037.gbDual C).card = 2 ^ (n + k) := by
  have hmul := Audit.A4037.gbDualCardAll C hadd
  rw [hcard] at hmul
  have h4 : (4 : ℕ) ^ n = 2 ^ (n - k) * 2 ^ (n + k) := by
    rw [← pow_add, show (n - k) + (n + k) = 2 * n by omega, pow_mul]
    norm_num
  rw [h4] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma c105_selfDual_of_k0 {n : ℕ} {C : Audit.A4037.gbWords n}
    (hadd : Audit.A4037.gbAdditive C) (horth : Audit.A4037.gbSelfOrthogonal C)
    (hcard : C.card = 2 ^ n) : Audit.A4037.gbDual C = C := by
  have hdcard : (Audit.A4037.gbDual C).card = 2 ^ n := by
    simpa using c105_dual_card (Nat.zero_le n) hadd (by simpa using hcard)
  exact (Finset.eq_of_subset_of_card_le horth (by rw [hdcard, hcard])).symm

private noncomputable def c105_toFinset {n : ℕ}
    (C : AddSubgroup (Fin n → Audit.A4037s105.GF4)) : Audit.A4037.gbWords n := by
  classical
  exact Finset.univ.filter (fun w => (c105_wordEquiv n).symm w ∈ C)

private lemma c105_mem_toFinset {n : ℕ} (C : AddSubgroup (Fin n → Audit.A4037s105.GF4))
    (w : Audit.A4037.gbWord n) :
    w ∈ c105_toFinset C ↔ (c105_wordEquiv n).symm w ∈ C := by
  classical
  simp [c105_toFinset]

private lemma c105_toFinset_card {n : ℕ} (C : AddSubgroup (Fin n → Audit.A4037s105.GF4)) :
    (c105_toFinset C).card = Nat.card C := by
  classical
  rw [Nat.card_eq_fintype_card]
  have e : C ≃ c105_toFinset C :=
    { toFun := fun x => ⟨c105_wordEquiv n x.1, (c105_mem_toFinset C _).mpr (by simp [x.2])⟩
      invFun := fun y => ⟨(c105_wordEquiv n).symm y.1, (c105_mem_toFinset C _).mp y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  simpa using (Fintype.card_congr e).symm

private lemma c105_toFinset_mem_dual {n : ℕ} (C : AddSubgroup (Fin n → Audit.A4037s105.GF4))
    (w : Audit.A4037.gbWord n) :
    w ∈ Audit.A4037.gbDual (c105_toFinset C) ↔
      (c105_wordEquiv n).symm w ∈ Audit.A4037s105.traceDual C := by
  rw [Audit.A4037.gbMemDual]
  constructor
  · intro hw v hv
    have h1 := hw (c105_wordEquiv n v) ((c105_mem_toFinset C _).mpr (by simp [hv]))
    exact (c105_trace_eq_zero_iff ((c105_wordEquiv n).symm w) v).mpr (by simpa using h1)
  · intro hw v hv
    have hv' := (c105_mem_toFinset C v).mp hv
    have h1 := hw ((c105_wordEquiv n).symm v) hv'
    have h2 := (c105_trace_eq_zero_iff ((c105_wordEquiv n).symm w) ((c105_wordEquiv n).symm v)).mp h1
    simpa using h2

private lemma c105_gbAdd_neg {n : ℕ} (w : Audit.A4037.gbWord n) : -w = w := by
  funext i
  ext
  · change -(w i).1 = (w i).1
    have h : ∀ a : ZMod 2, -a = a := by decide
    exact h (w i).1
  · change -(w i).2 = (w i).2
    have h : ∀ a : ZMod 2, -a = a := by decide
    exact h (w i).2

private def c105_toSubgroup {n : ℕ} (C : Audit.A4037.gbWords n)
    (hadd : Audit.A4037.gbAdditive C) : AddSubgroup (Fin n → Audit.A4037s105.GF4) where
  carrier := {u | c105_wordEquiv n u ∈ C}
  zero_mem' := by simpa using hadd.1
  add_mem' := by
    intro u v hu hv
    simpa [map_add] using hadd.2 _ hu _ hv
  neg_mem' := by
    intro u hu
    have hneg : c105_wordEquiv n (-u) = c105_wordEquiv n u := by
      rw [map_neg, c105_gbAdd_neg]
    simpa [hneg] using hu

private lemma c105_toSubgroup_card {n : ℕ} (C : Audit.A4037.gbWords n)
    (hadd : Audit.A4037.gbAdditive C) :
    Nat.card (c105_toSubgroup C hadd) = C.card := by
  classical
  rw [Nat.card_eq_fintype_card]
  have e : c105_toSubgroup C hadd ≃ C :=
    { toFun := fun x => ⟨c105_wordEquiv n x.1, x.2⟩
      invFun := fun y =>
        ⟨(c105_wordEquiv n).symm y.1, by change c105_wordEquiv n _ ∈ C; simp [y.2]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  simpa using Fintype.card_congr e

private lemma c105_toSubgroup_mem_dual {n : ℕ} (C : Audit.A4037.gbWords n)
    (hadd : Audit.A4037.gbAdditive C) (u : Fin n → Audit.A4037s105.GF4) :
    u ∈ Audit.A4037s105.traceDual (c105_toSubgroup C hadd) ↔
      c105_wordEquiv n u ∈ Audit.A4037.gbDual C := by
  rw [Audit.A4037.gbMemDual]
  constructor
  · intro hu v hv
    have hv' : (c105_wordEquiv n).symm v ∈ c105_toSubgroup C hadd := by
      change c105_wordEquiv n ((c105_wordEquiv n).symm v) ∈ C
      simp [hv]
    have h1 := hu _ hv'
    have h2 := (c105_trace_eq_zero_iff u ((c105_wordEquiv n).symm v)).mp h1
    simpa using h2
  · intro hu v hv
    exact (c105_trace_eq_zero_iff u v).mpr (hu (c105_wordEquiv n v) hv)

private lemma c105_gbQCode_to_hasQuantumCode {n k d : ℕ}
    (h : ∃ C : Audit.A4037.gbWords n, Audit.A4037.gbQCode n k d C) :
    Audit.A4037s105.hasQuantumCode n k d := by
  obtain ⟨C, _, _, hadd, horth, hcard, _, hmin⟩ := h
  refine ⟨c105_toSubgroup C hadd, ?_, ?_, ?_⟩
  · rw [c105_toSubgroup_card C hadd, hcard]
  · intro u hu v hv
    exact (c105_trace_eq_zero_iff u v).mpr (Audit.A4037.gbMemDual.mp (horth hu) _ hv)
  · split_ifs at hmin ⊢ with hk0
    · intro u hu hne
      rw [c105_word_weight u]
      have hne' : c105_wordEquiv n u ≠ 0 := by
        intro hz
        exact hne ((c105_wordEquiv n).injective (hz.trans (map_zero _).symm))
      exact hmin.2.1 (c105_wordEquiv n u) hu hne'
    · intro u hu hnot
      rw [c105_word_weight u]
      have hu' : c105_wordEquiv n u ∈ Audit.A4037.gbDual C :=
        (c105_toSubgroup_mem_dual C hadd u).mp hu
      exact hmin (c105_wordEquiv n u) hu' hnot

private lemma c105_hasQuantumCode_to_gbQCode_pos {n k d : ℕ}
    (hk0 : k ≠ 0) (hkn : k ≤ n) (hd : 0 < d)
    (h : Audit.A4037s105.hasQuantumCode n k d) :
    ∃ C : Audit.A4037.gbWords n, Audit.A4037.gbQCode n k d C := by
  obtain ⟨C, hcard, horth, hmin⟩ := h
  simp only [hk0, ↓reduceIte] at hmin
  let D := c105_toFinset C
  have hadd : Audit.A4037.gbAdditive D := by
    refine ⟨(c105_mem_toFinset C 0).mpr (by simp), ?_⟩
    intro u hu v hv
    exact (c105_mem_toFinset C (u + v)).mpr (by
      rw [map_add]
      exact C.add_mem ((c105_mem_toFinset C u).mp hu) ((c105_mem_toFinset C v).mp hv))
  have horthD : Audit.A4037.gbSelfOrthogonal D := by
    intro w hw
    rw [c105_toFinset_mem_dual]
    intro v hv
    exact horth _ ((c105_mem_toFinset C w).mp hw) v hv
  have hcardD : D.card = 2 ^ (n - k) := by
    rw [c105_toFinset_card C, hcard]
  have hdcard : (Audit.A4037.gbDual D).card = 2 ^ (n + k) :=
    c105_dual_card hkn hadd hcardD
  refine ⟨D, hkn, hd, hadd, horthD, hcardD, hdcard, ?_⟩
  simp only [hk0, ↓reduceIte]
  intro w hw hnot
  have hw' := (c105_toFinset_mem_dual C w).mp hw
  have hnot' : (c105_wordEquiv n).symm w ∉ C := fun hm => hnot ((c105_mem_toFinset C w).mpr hm)
  have hle := hmin _ hw' hnot'
  have hwt : Audit.A4037s105.hammingWeight ((c105_wordEquiv n).symm w) = Audit.A4037.gbWeight w := by
    simpa using c105_word_weight ((c105_wordEquiv n).symm w)
  rwa [hwt] at hle

private lemma c105_hasQuantumCode_k0_to_gb {n d : ℕ}
    (h : Audit.A4037s105.hasQuantumCode n 0 d) :
    ∃ D : Audit.A4037.gbWords n,
      Audit.A4037.gbAdditive D ∧ Audit.A4037.gbSelfOrthogonal D ∧
      D.card = 2 ^ n ∧ (Audit.A4037.gbDual D).card = 2 ^ n ∧
      Audit.A4037.gbDual D = D ∧ Audit.A4037.gbDistanceAtLeast D d := by
  obtain ⟨C, hcard, horth, hmin⟩ := h
  simp only [↓reduceIte] at hmin
  let D := c105_toFinset C
  have hadd : Audit.A4037.gbAdditive D := by
    refine ⟨(c105_mem_toFinset C 0).mpr (by simp), ?_⟩
    intro u hu v hv
    exact (c105_mem_toFinset C (u + v)).mpr (by
      rw [map_add]
      exact C.add_mem ((c105_mem_toFinset C u).mp hu) ((c105_mem_toFinset C v).mp hv))
  have horthD : Audit.A4037.gbSelfOrthogonal D := by
    intro w hw
    rw [c105_toFinset_mem_dual]
    intro v hv
    exact horth _ ((c105_mem_toFinset C w).mp hw) v hv
  have hcardD : D.card = 2 ^ n := by
    rw [c105_toFinset_card C, hcard, Nat.sub_zero]
  have hdcard : (Audit.A4037.gbDual D).card = 2 ^ n := by
    simpa using c105_dual_card (Nat.zero_le n) hadd (by simpa using hcardD)
  have hsd : Audit.A4037.gbDual D = D := c105_selfDual_of_k0 hadd horthD hcardD
  have hdist : Audit.A4037.gbDistanceAtLeast D d := by
    intro w hw hne
    have hw' := (c105_mem_toFinset C w).mp hw
    have hne' : (c105_wordEquiv n).symm w ≠ 0 := by
      intro hz
      exact hne ((c105_wordEquiv n).symm.injective (hz.trans (map_zero _).symm))
    have hle := hmin _ hw' hne'
    have hwt : Audit.A4037s105.hammingWeight ((c105_wordEquiv n).symm w) =
        Audit.A4037.gbWeight w := by
      simpa using c105_word_weight ((c105_wordEquiv n).symm w)
    rwa [hwt] at hle
  exact ⟨D, hadd, horthD, hcardD, hdcard, hsd, hdist⟩

private lemma c105_len7_exists_le4 {C : Audit.A4037.gbWords 7}
    (hadd : Audit.A4037.gbAdditive C) (hcard : C.card = 2 ^ 7) :
    ∃ w ∈ C, w ≠ 0 ∧ Audit.A4037.gbWeight w ≤ 4 := by
  let proj : Audit.A4037.gbWord 7 → (Fin 3 → Audit.A4037.gbSym) :=
    fun w i => w ⟨i.val, by omega⟩
  have hlt : (Finset.univ : Finset (Fin 3 → Audit.A4037.gbSym)).card < C.card := by
    have h1 : (Finset.univ : Finset (Fin 3 → Audit.A4037.gbSym)).card = 64 := by decide
    rw [h1, hcard]
    norm_num
  obtain ⟨u, hu, v, hv, huv, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := proj) hlt (fun _ _ => Finset.mem_univ _)
  refine ⟨u + v, hadd.2 u hu v hv, ?_, ?_⟩
  · intro hz
    apply huv
    have hneg : u = -v := eq_neg_of_add_eq_zero_left hz
    rw [hneg, c105_gbAdd_neg]
  · unfold Audit.A4037.gbWeight
    have hsub :
        (Finset.univ.filter (fun i : Fin 7 => (u + v) i ≠ 0)) ⊆
          (Finset.univ.filter (fun i : Fin 7 => 3 ≤ i.val)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt3
      have hi3 : i.val < 3 := by omega
      have hcoord : u i = v i := congrFun heq ⟨i.val, hi3⟩
      apply hi
      change u i + v i = 0
      rw [hcoord]
      have hself : v i + v i = 0 := by
        have h2 : ∀ a : Audit.A4037.gbSym, a + a = 0 := by decide
        exact h2 (v i)
      exact hself
    have hle := Finset.card_le_card hsub
    have hcard4 : (Finset.univ.filter (fun i : Fin 7 => 3 ≤ i.val)).card = 4 := by decide
    omega

private lemma c105_hasQuantumCode_7_0_4 :
    Audit.A4037s105.hasQuantumCode 7 0 4 ↔
      ∃ C : Audit.A4037.gbWords 7, Audit.A4037.gbQCode 7 0 4 C := by
  constructor
  · intro h
    obtain ⟨D, hadd, horthD, hcardD, hdcard, hsd, hdist⟩ := c105_hasQuantumCode_k0_to_gb h
    obtain ⟨w0, hw0, hne0, hle4⟩ := c105_len7_exists_le4 hadd hcardD
    have hge4 := hdist w0 hw0 hne0
    refine ⟨D, by omega, by omega, hadd, horthD, hcardD, hdcard, ?_⟩
    simp only [↓reduceIte]
    exact ⟨hsd, hdist, ⟨w0, hw0, hne0, by omega⟩⟩
  · exact c105_gbQCode_to_hasQuantumCode

private def c105_chooseFast (n k : ℕ) : ℕ :=
  Nat.descFactorial n k / Nat.factorial k

private lemma c105_chooseFast_eq (n k : ℕ) : c105_chooseFast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

private def c105_krawZ (j r n : ℕ) : ℤ :=
  ((List.range (j + 1)).map (fun s =>
    (-1 : ℤ) ^ s * (3 : ℤ) ^ (j - s) *
      (c105_chooseFast r s : ℤ) * (c105_chooseFast (n - r) (j - s) : ℤ))).sum

private lemma c105_krawZ_cast (j r n : ℕ) :
    (c105_krawZ j r n : ℚ) = Audit.A4037.gbKrawtchouk j r n := by
  unfold c105_krawZ Audit.A4037.gbKrawtchouk
  have hsum : ∀ (m : ℕ) (f : ℕ → ℤ),
      (((List.range m).map f).sum : ℚ) = ∑ s ∈ Finset.range m, (f s : ℚ) := by
    intro m f
    induction m with
    | zero => simp
    | succ t iht =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Int.cast_add, iht, Finset.sum_range_succ]
  rw [hsum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp [c105_chooseFast_eq]

private def c105_u25Z : List (ℕ × ℤ) :=
  [(0, -346121), (1, 1198410), (2, 622912), (3, -25287), (4, -23314),
   (5, -71169), (6, -32989), (7, -16774), (8, -5667), (9, -1000)]

private def c105_v25Z : List (ℕ × ℤ) :=
  [(0, 20144540), (1, 9906743), (2, 4986245), (3, 2193046), (4, 940019),
   (5, 347165), (6, 114345), (7, 29559), (8, 5667)]

private def c105_cert25Z (r : ℕ) : ℤ :=
  (c105_u25Z.map (fun p =>
    p.2 * (c105_krawZ p.1 r 25 - if p.1 = r then (33554432 : ℤ) else 0))).sum +
  (c105_v25Z.map (fun p =>
    p.2 * ((-1 : ℤ) ^ r * c105_krawZ p.1 r 25))).sum

private def c105_cert25 (r : ℕ) : ℚ :=
  (c105_cert25Z r : ℚ)

private lemma c105_cert25Z_zero : c105_cert25Z 0 < 0 := by
  decide

private lemma c105_cert25Z_tail : ∀ r : Fin 15, c105_cert25Z (r.val + 11) ≤ 0 := by
  decide

private lemma c105_cert25_zero : c105_cert25 0 < 0 := by
  unfold c105_cert25
  exact_mod_cast c105_cert25Z_zero

private lemma c105_cert25_tail : ∀ r : Fin 15, c105_cert25 (r.val + 11) ≤ 0 := by
  intro r
  unfold c105_cert25
  exact_mod_cast c105_cert25Z_tail r

private lemma c105_cert25_eq (r : ℕ) :
    c105_cert25 r =
      (c105_u25Z.map (fun p =>
        (p.2 : ℚ) * (Audit.A4037.gbKrawtchouk p.1 r 25 -
          if p.1 = r then (2 : ℚ) ^ 25 else 0))).sum +
      (c105_v25Z.map (fun p =>
        (p.2 : ℚ) * ((-1 : ℚ) ^ r * Audit.A4037.gbKrawtchouk p.1 r 25))).sum := by
  unfold c105_cert25 c105_cert25Z
  have hcast : ∀ (L : List (ℕ × ℤ)) (f : ℕ × ℤ → ℤ),
      ((L.map f).sum : ℚ) = (L.map (fun p => (f p : ℚ))).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons hd tl ih => simp [ih]
  rw [Int.cast_add, hcast, hcast]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro p _
    rw [Int.cast_mul, Int.cast_sub, c105_krawZ_cast]
    split_ifs <;> norm_num
  · congr 1
    apply List.map_congr_left
    intro p _
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, c105_krawZ_cast]

private lemma c105_len25_not_ge11 {C : Audit.A4037.gbWords 25}
    (hadd : Audit.A4037.gbAdditive C) (horth : Audit.A4037.gbSelfOrthogonal C)
    (hcard : C.card = 2 ^ 25) (hdist : Audit.A4037.gbDistanceAtLeast C 11) : False := by
  have hsd : Audit.A4037.gbDual C = C := c105_selfDual_of_k0 hadd horth hcard
  have hM : (C.card : ℚ) = (2 : ℚ) ^ 25 := by exact_mod_cast hcard
  have hdual_zero : ∀ j : ℕ, j ≤ 25 →
      ∑ r ∈ Finset.range 26,
        (Audit.A4037.gbCountWeight C r : ℚ) *
          (Audit.A4037.gbKrawtchouk j r 25 - if j = r then (2 : ℚ) ^ 25 else 0) = 0 := by
    intro j hj
    have hmw := Audit.A4037.gbMacWilliamsKraw C hadd j
    rw [hsd, hM] at hmw
    have hsc := Audit.A4037.gbSumCount C (fun r => Audit.A4037.gbKrawtchouk j r 25)
    have hsplit :
        ∑ r ∈ Finset.range 26,
          (Audit.A4037.gbCountWeight C r : ℚ) *
            (Audit.A4037.gbKrawtchouk j r 25 - if j = r then (2 : ℚ) ^ 25 else 0) =
        (∑ r ∈ Finset.range 26,
          (Audit.A4037.gbCountWeight C r : ℚ) * Audit.A4037.gbKrawtchouk j r 25) -
        (∑ r ∈ Finset.range 26,
          if j = r then (Audit.A4037.gbCountWeight C r : ℚ) * (2 : ℚ) ^ 25 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      split_ifs <;> ring
    rw [hsplit, hsc, ← hmw]
    have hmem : j ∈ Finset.range 26 := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq (Finset.range 26) j]
    simp [hmem, mul_comm]
  have hshad_nonneg : ∀ j : ℕ,
      0 ≤ ∑ r ∈ Finset.range 26,
        (Audit.A4037.gbCountWeight C r : ℚ) *
          ((-1 : ℚ) ^ r * Audit.A4037.gbKrawtchouk j r 25) := by
    intro j
    have hsh := Audit.A4037.gbShadowKraw C hadd horth j
    have hsc := Audit.A4037.gbSumCount C
      (fun r => (-1 : ℚ) ^ r * Audit.A4037.gbKrawtchouk j r 25)
    rw [hsc]
    have heq :
        ∑ w ∈ C, (-1 : ℚ) ^ Audit.A4037.gbWeight w *
            Audit.A4037.gbKrawtchouk j (Audit.A4037.gbWeight w) 25 =
          (C.card : ℚ) * (Audit.A4037.gbCountWeight (Audit.A4037.gbShadow C) j : ℚ) := by
      rw [hsh]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Audit.A4037.gbSignParity w]
    rw [heq]
    positivity
  have hsum_nonneg :
      0 ≤ ∑ r ∈ Finset.range 26, (Audit.A4037.gbCountWeight C r : ℚ) * c105_cert25 r := by
    have hdecomp :
        ∀ (L : List (ℕ × ℤ)) (f : ℕ → ℕ → ℚ),
          ∑ r ∈ Finset.range 26,
              (Audit.A4037.gbCountWeight C r : ℚ) * (L.map (fun p => (p.2 : ℚ) * f p.1 r)).sum =
            (L.map (fun p =>
              (p.2 : ℚ) * ∑ r ∈ Finset.range 26,
                (Audit.A4037.gbCountWeight C r : ℚ) * f p.1 r)).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
    have hsplit :
        ∑ r ∈ Finset.range 26, (Audit.A4037.gbCountWeight C r : ℚ) * c105_cert25 r =
          (c105_u25Z.map (fun p =>
            (p.2 : ℚ) * ∑ r ∈ Finset.range 26,
              (Audit.A4037.gbCountWeight C r : ℚ) *
                (Audit.A4037.gbKrawtchouk p.1 r 25 -
                  if p.1 = r then (2 : ℚ) ^ 25 else 0))).sum +
          (c105_v25Z.map (fun p =>
            (p.2 : ℚ) * ∑ r ∈ Finset.range 26,
              (Audit.A4037.gbCountWeight C r : ℚ) *
                ((-1 : ℚ) ^ r * Audit.A4037.gbKrawtchouk p.1 r 25))).sum := by
      simp_rw [c105_cert25_eq, mul_add, Finset.sum_add_distrib]
      rw [hdecomp c105_u25Z
          (fun j r => Audit.A4037.gbKrawtchouk j r 25 - if j = r then (2 : ℚ) ^ 25 else 0),
        hdecomp c105_v25Z (fun j r => (-1 : ℚ) ^ r * Audit.A4037.gbKrawtchouk j r 25)]
    rw [hsplit]
    have hu0 :
        (c105_u25Z.map (fun p =>
          (p.2 : ℚ) * ∑ r ∈ Finset.range 26,
            (Audit.A4037.gbCountWeight C r : ℚ) *
              (Audit.A4037.gbKrawtchouk p.1 r 25 -
                if p.1 = r then (2 : ℚ) ^ 25 else 0))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hp25 : p.1 ≤ 25 := by
        simp only [c105_u25Z, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      rw [hdual_zero p.1 hp25, mul_zero]
    have hv0 :
        0 ≤ (c105_v25Z.map (fun p =>
          (p.2 : ℚ) * ∑ r ∈ Finset.range 26,
            (Audit.A4037.gbCountWeight C r : ℚ) *
              ((-1 : ℚ) ^ r * Audit.A4037.gbKrawtchouk p.1 r 25))).sum := by
      apply List.sum_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hpnn : (0 : ℚ) ≤ (p.2 : ℚ) := by
        simp only [c105_v25Z, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact mul_nonneg hpnn (hshad_nonneg p.1)
    linarith
  have hA0 : (Audit.A4037.gbCountWeight C 0 : ℚ) = 1 := by
    have hset : C.filter (fun w => Audit.A4037.gbWeight w = 0) = {0} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hw⟩
        funext i
        by_contra hne
        have hpos : 0 < Audit.A4037.gbWeight w := by
          unfold Audit.A4037.gbWeight
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
        omega
      · rintro rfl
        refine ⟨hadd.1, ?_⟩
        unfold Audit.A4037.gbWeight
        simp
    simp [Audit.A4037.gbCountWeight, hset]
  have hAmid : ∀ r : ℕ, 1 ≤ r → r ≤ 10 → (Audit.A4037.gbCountWeight C r : ℚ) = 0 := by
    intro r hr1 hr10
    have hemp : C.filter (fun w => Audit.A4037.gbWeight w = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw hwt
      have hne : w ≠ 0 := by
        intro hz
        subst hz
        have h0 : Audit.A4037.gbWeight (0 : Audit.A4037.gbWord 25) = 0 := by
          unfold Audit.A4037.gbWeight
          simp
        omega
      have hge := hdist w hw hne
      omega
    simp [Audit.A4037.gbCountWeight, hemp]
  have hsum_neg :
      ∑ r ∈ Finset.range 26, (Audit.A4037.gbCountWeight C r : ℚ) * c105_cert25 r < 0 := by
    rw [Finset.sum_range_succ']
    have htail_le :
        ∑ k ∈ Finset.range 25,
          (Audit.A4037.gbCountWeight C (k + 1) : ℚ) * c105_cert25 (k + 1) ≤ 0 := by
      refine Finset.sum_nonpos (fun k hk => ?_)
      have hk25 : k < 25 := Finset.mem_range.mp hk
      by_cases hk10 : k + 1 ≤ 10
      · rw [hAmid (k + 1) (by omega) hk10, zero_mul]
      · have hle := c105_cert25_tail ⟨k - 10, by omega⟩
        have heq : (k - 10) + 11 = k + 1 := by omega
        rw [heq] at hle
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    rw [hA0, one_mul]
    linarith [c105_cert25_zero]
  linarith

private lemma c105_hasQuantumCode_25_0_10 :
    Audit.A4037s105.hasQuantumCode 25 0 10 ↔
      ∃ C : Audit.A4037.gbWords 25, Audit.A4037.gbQCode 25 0 10 C := by
  constructor
  · intro h
    obtain ⟨D, hadd, horthD, hcardD, hdcard, hsd, hdist10⟩ := c105_hasQuantumCode_k0_to_gb h
    have hex10 : ∃ w ∈ D, w ≠ 0 ∧ Audit.A4037.gbWeight w = 10 := by
      by_contra hno
      push Not at hno
      have hdist11 : Audit.A4037.gbDistanceAtLeast D 11 := by
        intro w hw hne
        have h10 := hdist10 w hw hne
        have hne10 := hno w hw hne
        omega
      exact c105_len25_not_ge11 hadd horthD hcardD hdist11
    refine ⟨D, by omega, by omega, hadd, horthD, hcardD, hdcard, ?_⟩
    simp only [↓reduceIte]
    exact ⟨hsd, hdist10, hex10⟩
  · exact c105_gbQCode_to_hasQuantumCode

theorem solution : Audit.A4037.claim_105 ↔ Audit.A4037s105.claim_1 := by
  have h1 : Audit.A4037s105.hasQuantumCode 7 0 4 ↔
      ∃ C : Audit.A4037.gbWords 7, Audit.A4037.gbQCode 7 0 4 C := c105_hasQuantumCode_7_0_4
  have h2 : Audit.A4037s105.hasQuantumCode 15 4 5 ↔
      ∃ C : Audit.A4037.gbWords 15, Audit.A4037.gbQCode 15 4 5 C :=
    ⟨c105_hasQuantumCode_to_gbQCode_pos (by decide) (by decide) (by decide),
      c105_gbQCode_to_hasQuantumCode⟩
  have h3 : Audit.A4037s105.hasQuantumCode 15 7 4 ↔
      ∃ C : Audit.A4037.gbWords 15, Audit.A4037.gbQCode 15 7 4 C :=
    ⟨c105_hasQuantumCode_to_gbQCode_pos (by decide) (by decide) (by decide),
      c105_gbQCode_to_hasQuantumCode⟩
  have h4 : Audit.A4037s105.hasQuantumCode 16 8 4 ↔
      ∃ C : Audit.A4037.gbWords 16, Audit.A4037.gbQCode 16 8 4 C :=
    ⟨c105_hasQuantumCode_to_gbQCode_pos (by decide) (by decide) (by decide),
      c105_gbQCode_to_hasQuantumCode⟩
  have h5 : Audit.A4037s105.hasQuantumCode 19 3 3 ↔
      ∃ C : Audit.A4037.gbWords 19, Audit.A4037.gbQCode 19 3 3 C :=
    ⟨c105_hasQuantumCode_to_gbQCode_pos (by decide) (by decide) (by decide),
      c105_gbQCode_to_hasQuantumCode⟩
  have h6 : Audit.A4037s105.hasQuantumCode 22 14 4 ↔
      ∃ C : Audit.A4037.gbWords 22, Audit.A4037.gbQCode 22 14 4 C :=
    ⟨c105_hasQuantumCode_to_gbQCode_pos (by decide) (by decide) (by decide),
      c105_gbQCode_to_hasQuantumCode⟩
  have h7 : Audit.A4037s105.hasQuantumCode 25 0 10 ↔
      ∃ C : Audit.A4037.gbWords 25, Audit.A4037.gbQCode 25 0 10 C := c105_hasQuantumCode_25_0_10
  unfold Audit.A4037.claim_105 Audit.A4037.qfrSevenImpossible Audit.A4037s105.claim_1
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mt h1.mp (h 7 0 4 (by decide))
    · exact mt h2.mp (h 15 4 5 (by decide))
    · exact mt h3.mp (h 15 7 4 (by decide))
    · exact mt h4.mp (h 16 8 4 (by decide))
    · exact mt h5.mp (h 19 3 3 (by decide))
    · exact mt h6.mp (h 22 14 4 (by decide))
    · exact mt h7.mp (h 25 0 10 (by decide))
  · rintro ⟨p1, p2, p3, p4, p5, p6, p7⟩ n k d hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact mt h1.mpr p1
    · exact mt h2.mpr p2
    · exact mt h3.mpr p3
    · exact mt h4.mpr p4
    · exact mt h5.mpr p5
    · exact mt h6.mpr p6
    · exact mt h7.mpr p7

end Sub.S6410
