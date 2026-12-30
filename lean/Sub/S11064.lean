import Mathlib
import Audit.A9010

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11064

open Audit.A9010 Finset
open scoped Classical

abbrev KhH (m : ℕ) := Fin (2*m)

noncomputable def khN {n m : ℕ} (o : KhH m → Fin n) (p : KhH m → KhH m) (v : Fin n) :=
  (univ.filter fun a => o a = v).image (fun a => o (p a))

noncomputable def khBad {n m : ℕ} (o : KhH m → Fin n) (p : KhH m → KhH m) (v : Fin n) :=
  univ.filter (fun a => o a ∈ insert v (khN o p v))

noncomputable def khFree {m : ℕ} (np : KhH m → KhH m) :=
  univ.filter (fun a => np a = a)

noncomputable def khChoices {n m : ℕ} (o : KhH m → Fin n) (np p : KhH m → KhH m)
    (v w : Fin n) :=
  (khFree np).filter (fun x => x ∉ khBad o p v ∧ p x ∉ khBad o p w)

def khSwap {m : ℕ} (p : KhH m → KhH m) (b x : KhH m) :=
  fun i => Equiv.swap b x (p (Equiv.swap b x i))

theorem khInj {n m : ℕ} {o : KhH m → Fin n} {p : KhH m → KhH m}
    (hp : isSimpleMatching o p) :
    Function.Injective (fun a => (o a, o (p a))) := by
  intro a b he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact card_le_one.mp (hp.2.2.2 (o b) (o (p b)))
    a (mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩) b (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)

theorem khSNonadj {n m : ℕ} {o : KhH m → Fin n} {p : KhH m → KhH m}
    {v : Fin n} {i : KhH m} (hp : isSimpleMatching o p) (hi : i ∉ khBad o p v) :
    o i ≠ v ∧ ∀ j, (o j = v → o (p j) ≠ o i) ∧ (o j = o i → o (p j) ≠ v) := by
  have hn : o i ∉ insert v (khN o p v) :=
    fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hf : ∀ j, o j = v → o (p j) ≠ o i := fun j hj he =>
    hn (mem_insert.mpr (.inr (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, he⟩)))
  refine ⟨fun h => hn (mem_insert.mpr (.inl h)), fun j => ⟨hf j, fun hj he => hf (p j) he ?_⟩⟩
  rw [hp.1 j, hj]

theorem khSEq {n m : ℕ} {o : KhH m → Fin n} {a b x y i j : KhH m}
    (hab : o a ≠ o b) (hxa : o x ≠ o a) (hxb : o x ≠ o b)
    (hya : o y ≠ o a) (hyb : o y ≠ o b) (hyx : o y ≠ o x)
    (hi : i = a ∨ i = b ∨ i = x ∨ i = y) (hj : j = a ∨ j = b ∨ j = x ∨ j = y)
    (ho : o i = o j) : i = j := by
  grind only

theorem khSwitch {n m : ℕ} {o : KhH m → Fin n} {np p : KhH m → KhH m}
    {v w : Fin n} {a b x : KhH m}
    (hp : isSimpleMatching o p) (he : containsSubmatching np p)
    (ha : o a = v) (hb : o b = w) (hvw : v ≠ w) (hab : p a = b)
    (hfa : np a = a) (hfb : np b = b) (hnp : ∀ i, np (np i) = i)
    (hx : x ∈ khChoices o np p v w) :
    isSimpleMatching o (khSwap p b x) ∧ containsSubmatching np (khSwap p b x) ∧
    khSwap p b x a = x := by
  obtain ⟨hxf, h₁, h₂⟩ := mem_filter.mp hx
  have hfx : np x = x := (mem_filter.mp hxf).2
  let y := p x
  have hy : p y = x := hp.1 x
  have hba : p b = a := by rw [← hab, hp.1]
  change y ∉ khBad o p w at h₂
  obtain ⟨hxv, hxN⟩ := khSNonadj hp h₁
  obtain ⟨hyw, hyN⟩ := khSNonadj hp h₂
  have hxw : o x ≠ w := by
    have := (hxN a).1 ha
    grind only
  have hyv : o y ≠ v := by
    have := (hyN b).1 hb
    grind only
  have hyx : o y ≠ o x := hp.2.2.1 x
  let q := khSwap p b x
  have hq : ∀ i, q (q i) = i := by
    have hs : ∀ i, Equiv.swap b x (Equiv.swap b x i) = i :=
      fun i => (Equiv.swap b x).symm_apply_apply i
    intro i
    simp only [q, khSwap, hs, hp.1]
  have hqa : q a = x := by
    unfold q khSwap
    rw [Equiv.swap_apply_of_ne_of_ne (by grind only : a ≠ b) (by grind only : a ≠ x),
      hab, Equiv.swap_apply_left]
  have hqb : q b = y := by
    unfold q khSwap
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (by grind only : y ≠ b) (by grind only : y ≠ x)
  have hqx : q x = a := by rw [← hqa, hq]
  have hqy : q y = b := by rw [← hqb, hq]
  have hc : ∀ i, i = a ∨ i = b ∨ i = x ∨ i = y ∨ q i = p i := by
    intro i
    simp only [or_iff_not_imp_left]
    intro hia hib hix hiy
    have := hp.1 i
    unfold q khSwap
    rw [Equiv.swap_apply_of_ne_of_ne hib hix,
      Equiv.swap_apply_of_ne_of_ne (by grind only : p i ≠ b) (by grind only : p i ≠ x)]
  have hloop : ∀ i, o (q i) ≠ o i := by
    intro i
    rcases hc i with rfl | rfl | rfl | rfl | hi
    · rwa [hqa, ha]
    · rwa [hqb, hb]
    · rw [hqx, ha]
      exact hxv.symm
    · rw [hqy, hb]
      exact hyw.symm
    · rw [hi]
      exact hp.2.2.1 i
  have hold : ∀ i j, o i = o j → o (q i) = o (p j) → q i = p i := by
    intro i j ho heq
    rcases hc i with h | h | h | h | h
    · rw [h, ha] at ho
      rw [h, hqa] at heq
      exact ((hxN j).1 ho.symm heq.symm).elim
    · rw [h, hb] at ho
      rw [h, hqb] at heq
      exact ((hyN j).1 ho.symm heq.symm).elim
    · rw [h] at ho
      rw [h, hqx, ha] at heq
      exact ((hxN j).2 ho.symm heq.symm).elim
    · rw [h] at ho
      rw [h, hqy, hb] at heq
      exact ((hyN j).2 ho.symm heq.symm).elim
    · exact h
  have hchg : ∀ i, q i ≠ p i → i = a ∨ i = b ∨ i = x ∨ i = y := by
    intro i hi
    rcases hc i with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact (hi h).elim
  refine ⟨⟨hq, fun i h => hloop i (congrArg o h), hloop, ?_⟩, ?_, hqa⟩
  · intro u t
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hoi, hqi⟩ := (mem_filter.mp hi).2
    obtain ⟨hoj, hqj⟩ := (mem_filter.mp hj).2
    have ho := hoi.trans hoj.symm
    have ht : o (q i) = o (q j) := hqi.trans hqj.symm
    by_cases hi' : q i = p i
    · rw [hi'] at ht
      rw [hold j i ho.symm ht.symm] at ht
      exact khInj hp (Prod.ext ho ht)
    · have hj' : q j ≠ p j := fun h => hi' (hold i j ho (ht.trans (congrArg o h)))
      exact khSEq (by rwa [ha, hb]) (by rwa [ha]) (by rwa [hb])
        (by rwa [ha]) (by rwa [hb]) hyx (hchg i hi') (hchg j hj') ho
  · intro i hi
    have hfy : np y = y := by
      by_contra hn
      have hny : np y = x := (he y hn).symm.trans hy
      have hxy := hnp y
      rw [hny, hfx] at hxy
      exact hn (hny.trans hxy)
    rcases hc i with h | h | h | h | h
    · exact (hi (by rwa [h])).elim
    · exact (hi (by rwa [h])).elim
    · exact (hi (by rwa [h])).elim
    · exact (hi (by rwa [h])).elim
    · exact h.trans (he i hi)

theorem khLayer {n : ℕ} (D : Fin n → ℕ) (S : Finset (Fin n)) (hs : S.card ≤ maxDegree D) :
    ∑ i ∈ S, D i ≤ Dstar D := by
  have he (i : Fin n) : D i = ∑ t ∈ range (maxDegree D), if t + 1 ≤ D i then 1 else 0 := by
    have hi : D i ≤ maxDegree D := le_sup (f := D) (mem_univ i)
    have hf : (range (maxDegree D)).filter (fun t => t + 1 ≤ D i) = range (D i) := by
      ext t
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, hf]
    simp
  conv_lhs =>
    enter [2, i]
    rw [he i]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  exact le_min ((card_filter_le _ _).trans hs) (card_le_card (filter_subset_filter _ (subset_univ _)))

theorem khBCard {n m : ℕ} {D : Fin n → ℕ} {o : KhH m → Fin n} {p : KhH m → KhH m}
    (hD : ∀ u, halfEdgeDegree o u = D u) (hp : isSimpleMatching o p) (v : Fin n) :
    (khBad o p v).card = D v + ∑ u ∈ khN o p v, D u := by
  have hn : v ∉ khN o p v := by
    intro h
    obtain ⟨x, hx, hpx⟩ := mem_image.mp h
    exact hp.2.2.1 x (hpx.trans (mem_filter.mp hx).2.symm)
  unfold khBad
  rw [← sum_card_fiberwise_eq_card_filter univ (insert v (khN o p v)) o]
  change (∑ u ∈ insert v (khN o p v), halfEdgeDegree o u) = _
  simp_rw [hD]
  rw [sum_insert hn]

theorem khBNb {n m : ℕ} {D : Fin n → ℕ} {o : KhH m → Fin n} {p : KhH m → KhH m}
    (hD : ∀ u, halfEdgeDegree o u = D u) (hp : isSimpleMatching o p) (v : Fin n) :
    ∑ u ∈ khN o p v, D u = nbDegreeSum o p v := by
  unfold khN nbDegreeSum
  rw [sum_image]
  · simp_rw [hD]
  · intro a ha b hb he
    exact khInj hp (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)

theorem khBSquare {n m : ℕ} {D : Fin n → ℕ} {o : KhH m → Fin n} {p : KhH m → KhH m}
    (hD : ∀ u, halfEdgeDegree o u = D u) (hp : isSimpleMatching o p) (w : Fin n) :
    ((khBad o p w).filter (fun i => p i ∈ khBad o p w)).card ≤ (D w + 1) ^ 2 := by
  let S := insert w (khN o p w)
  have hs : S.card ≤ D w + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (hD w).le) _)
  calc
    _ ≤ (S ×ˢ S).card := by
      apply card_le_card_of_injOn (fun x => (o x, o (p x))) _ (khInj hp).injOn
      intro i hi
      obtain ⟨hi', hpi⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨(mem_filter.mp hi').2, (mem_filter.mp hpi).2⟩
    _ ≤ _ := by rw [card_product, sq]; exact Nat.mul_le_mul hs hs

theorem khBounds {n m : ℕ} {D : Fin n → ℕ} {o : KhH m → Fin n} {p : KhH m → KhH m}
    {v w : Fin n} {a b : KhH m}
    (hd : ∀ u, 0 < D u) (hD : ∀ u, halfEdgeDegree o u = D u)
    (hp : isSimpleMatching o p) (ha : o a = v) (hb : o b = w) (hab : p a = b)
    (hv : (nbDegreeSum o p v : ℝ) < (m : ℝ)/100)
    (hw : (D w : ℝ) ≤ Real.sqrt m / 10 ∨ (Dstar D : ℝ) ≤ (m : ℝ) / 100) :
    100 * (khBad o p v).card ≤ 2*m ∧
    100 * ((khBad o p w).filter (fun i => p i ∈ khBad o p w)).card ≤ 4*m := by
  have hv' : 100 * nbDegreeSum o p v < m := by
    exact_mod_cast (show 100 * (nbDegreeSum o p v : ℝ) < m by linarith)
  constructor
  · have hdv : D v ≤ nbDegreeSum o p v := by
      rw [← hD v]
      unfold halfEdgeDegree
      rw [card_eq_sum_ones]
      apply sum_le_sum
      intro x _
      rw [hD]
      exact hd _
    rw [khBCard hD hp, khBNb hD hp]
    omega
  rcases hw with h | h
  · refine le_trans (Nat.mul_le_mul_left 100 (khBSquare hD hp w)) ?_
    have h1 : (1:ℝ) ≤ D w := by exact_mod_cast hd w
    have hbnd : 100 * ((D w : ℝ) + 1) ^ 2 ≤ 4 * m := by
      have h2 : (D w : ℝ) + 1 ≤ Real.sqrt m / 5 := by linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]
    exact_mod_cast hbnd
  · have hw' : 100 * Dstar D ≤ m := by
      exact_mod_cast (show 100 * (Dstar D : ℝ) ≤ m by linarith)
    have hnb : D w ≤ nbDegreeSum o p v := by
      have hm : a ∈ univ.filter (fun x => o x = v) := mem_filter.mpr ⟨mem_univ _, ha⟩
      have he := single_le_sum (f := fun x => halfEdgeDegree o (o (p x)))
        (fun x _ => Nat.zero_le _) hm
      rw [hab, hb, hD] at he
      exact he
    have hc : (khN o p w).card ≤ maxDegree D :=
      card_image_le.trans ((hD w).le.trans (le_sup (f := D) (mem_univ w)))
    have hs := khLayer D (khN o p w) hc
    refine le_trans (Nat.mul_le_mul_left 100 (card_filter_le _ _)) ?_
    rw [khBCard hD hp]
    omega

theorem khCount {n m : ℕ} {o : KhH m → Fin n} {np p : KhH m → KhH m}
    {v w : Fin n} (hp : isSimpleMatching o p) (he : containsSubmatching np p)
    (hnp : ∀ i, np (np i) = i)
    (hsize : (univ.filter (fun i => np i ≠ i)).card / 2 ≤ m / 8)
    (hm : 100 < m)
    (hv : 100 * (khBad o p v).card ≤ 2*m)
    (hw : 100 * ((khBad o p w).filter (fun i => p i ∈ khBad o p w)).card ≤ 4*m) :
    3*m ≤ 4*(khChoices o np p v w).card := by
  let U := khFree np
  let W := khBad o p w
  let A := U.filter fun x => x ∈ W
  let B := U.filter fun x => p x ∈ W
  have hU : (khFree np).card + (univ.filter (fun i => np i ≠ i)).card = 2*m := by
    simpa only [khFree, card_univ, KhH, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => np i = i))
  have hmaps (x : KhH m) (hx : x ∈ U) : p x ∈ U := by
    have hfix := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    have hx' : np (p x) = x := (he (p x) h).symm.trans (hp.1 x)
    have hh := hnp (p x)
    rw [hx', hfix] at hh
    exact hp.2.1 x hh.symm
  have hBA : B.card ≤ A.card := by
    apply card_le_card_of_injOn p
    · intro x hx
      obtain ⟨hu, hw'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hmaps x hu, hw'⟩
    · intro x _ y _ h
      exact (hp.1 x).symm.trans ((congrArg p h).trans (hp.1 y))
  have hun : (A ∪ B).card ≤ U.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hint : (A ∩ B).card ≤ (W.filter fun i => p i ∈ W).card := by
    apply card_le_card
    intro x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
  have hAB := card_union_add_card_inter A B
  have hcover : U ⊆ khChoices o np p v w ∪ B ∪ khBad o p v := by
    intro x hx
    by_cases h : x ∈ khBad o p v
    · exact mem_union_right _ h
    apply mem_union_left
    by_cases h' : p x ∈ W
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h'⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx, h, h'⟩)
  have hfinal : U.card ≤ (khChoices o np p v w).card + B.card + (khBad o p v).card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  change U.card + _ = _ at hU
  change 100 * (W.filter fun i => p i ∈ W).card ≤ _ at hw
  omega

theorem khUndo {m : ℕ} (p : KhH m → KhH m) (b x : KhH m) :
    khSwap (khSwap p b x) b x = p := by
  funext i
  simp [khSwap]

-- [REPAIR] L343-348 presuppose m positive since 4/(3m) is used. Nonempty conditioning is witnessed by an extension, so the cardinality ratio is ordinary conditional probability.
-- [REPAIR] L303 uses sorted degrees. Dstar counts the top maxDegree entries by horizontal layers and needs no ordering of vertex labels. khLayer proves the bound for every subset of that size.
-- [REPAIR] L348 counts both orientations. We count feasible ordered choices separately and recover each one from the output. This avoids assuming both orientations are feasible and includes equality in the Dstar case.
theorem prove_claim_1 : claim_1 := by
  intro n m D o hm hd hD np hnp hsize hex a b v w ha hb hvw hfa hfb hw
  let T := (simpleMatchingFamily o).filter (containsSubmatching np)
  let E := fun p : KhH m → KhH m => p a = b ∧ (nbDegreeSum o p v : ℝ) < (m : ℝ) / 100
  let S := (simpleMatchingFamily o).filter (fun p => containsSubmatching np p ∧ E p)
  let C := fun p => khChoices o np p v w
  have ht : 0 < T.card := by
    obtain ⟨p, hp, he⟩ := hex
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  have hs (p) (h : p ∈ S) : isSimpleMatching o p ∧ containsSubmatching np p ∧
      p a = b ∧ (nbDegreeSum o p v : ℝ) < (m : ℝ) / 100 := by
    obtain ⟨hp, hr⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp hp).2, hr⟩
  have hc (p) (h : p ∈ S) : 3*m ≤ 4*(C p).card := by
    obtain ⟨hp, he, hab, hv⟩ := hs p h
    obtain ⟨h₁, h₂⟩ := khBounds hd hD hp ha hb hab hv hw
    have hn : 0 < nbDegreeSum o p v := by
      apply sum_pos
      · intro i _
        rw [hD]
        apply hd
      · exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    have hlarge : 100 < (m : ℝ) := by
      have h1 : 1 ≤ (nbDegreeSum o p v : ℝ) := by exact_mod_cast hn
      linarith
    exact khCount hp he hnp hsize (by exact_mod_cast hlarge) h₁ h₂
  let F : ((p : KhH m → KhH m) × KhH m) → (KhH m → KhH m) :=
    fun z => khSwap z.1 b z.2
  have hF (z) (hz : z ∈ S.sigma C) : F z ∈ T ∧ F z a = z.2 := by
    obtain ⟨hzp, hzx⟩ := mem_sigma.mp hz
    obtain ⟨hp, he, hab, _⟩ := hs z.1 hzp
    obtain ⟨hp', he', hax⟩ := khSwitch hp he ha hb hvw hab hfa hfb hnp hzx
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp'⟩, he'⟩, hax⟩
  have hi : (S.sigma C).card ≤ T.card := by
    refine card_le_card_of_injOn F (fun z hz => (hF z hz).1) ?_
    rintro ⟨p,x⟩ hx ⟨q,y⟩ hy heq
    have he : x = y := (hF _ hx).2.symm.trans ((congrFun heq a).trans (hF _ hy).2)
    subst y
    have he' := congrArg (fun r => khSwap r b x) heq
    change khSwap (khSwap p b x) b x = khSwap (khSwap q b x) b x at he'
    rw [khUndo, khUndo] at he'
    rw [he']
  have hc' : S.card * (3*m) ≤ 4 * T.card := calc
    _ = ∑ _p ∈ S, 3*m := by simp
    _ ≤ ∑ p ∈ S, 4 * (C p).card := sum_le_sum hc
    _ = 4 * (S.sigma C).card := by rw [card_sigma, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hi
  have hres : (S.card : ℚ) / T.card ≤ 4 / (3 * (m : ℚ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hc'
  unfold conditionalMatchingProbability
  convert hres using 6

noncomputable def kiArcs {n : ℕ} (G : SimpleGraph (Fin n)) :=
  (univ : Finset (Fin n × Fin n)).filter (fun e => G.Adj e.1 e.2)

noncomputable def kiEdges {n : ℕ} (G H : SimpleGraph (Fin n)) (i j a b : Fin n) :=
  (kiArcs G).filter (fun e =>
    e.1 ∉ ({i,j,a,b} : Finset _) ∧ e.2 ∉ ({i,j,a,b} : Finset _) ∧
    ¬G.Adj a e.1 ∧ ¬G.Adj b e.2 ∧ ¬H.Adj e.1 e.2)

noncomputable def kiP {n : ℕ} (i j u v : Fin n) : ℕ :=
  if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 1 else 0

noncomputable def kiA {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
  if G.Adj u v then 1 else 0

def kiRel {n : ℕ} (G R : SimpleGraph (Fin n)) (i j a b x y : Fin n) : Prop :=
  ∀ u v, kiA G u v + kiP i j u v + kiP a x u v + kiP b y u v =
    kiA R u v + kiP i a u v + kiP j b u v + kiP x y u v

def kiME {n : ℕ} (i j u v : Fin n) : Prop :=
  (u = i ∧ v = j) ∨ (u = j ∧ v = i)

theorem kiMSum {n : ℕ} {a b c d e f : Fin n}
    (hac : ¬kiME a b c d) (hae : ¬kiME a b e f) (hce : ¬kiME c d e f)
    (u v : Fin n) :
    kiP a b u v + kiP c d u v + kiP e f u v =
      if kiME a b u v ∨ kiME c d u v ∨ kiME e f u v then 1 else 0 := by
  unfold kiP
  unfold kiME at *
  grind

theorem kiMAdj {n : ℕ} {G : SimpleGraph (Fin n)} {a b u v : Fin n}
    (h : kiME a b u v) : G.Adj u v ↔ G.Adj a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact SimpleGraph.adj_comm _ _ _

theorem kiMSymm {n : ℕ} {a b u v : Fin n} (h : kiME a b u v) : kiME a b v u := by
  unfold kiME at *
  tauto

theorem kiChange {n : ℕ} {G H : SimpleGraph (Fin n)} {i j a b x y : Fin n}
    (hle : H ≤ G) (hij : i ≠ j) (hne : ¬G.Adj i j)
    (hia : G.Adj i a) (hjb : G.Adj j b) (hha : ¬H.Adj i a) (hhb : ¬H.Adj j b)
    (hxy : (x,y) ∈ kiEdges G H i j a b) :
    ∃ R : SimpleGraph (Fin n), H ≤ R ∧ R.Adj i j ∧ R.Adj a x ∧ R.Adj b y ∧
      kiRel G R i j a b x y := by
  obtain ⟨hGxy, hx, hy, hax, hby, hHxy⟩ := mem_filter.mp hxy
  have hg : G.Adj x y := (mem_filter.mp hGxy).2
  change ¬G.Adj a x at hax
  change ¬G.Adj b y at hby
  change ¬H.Adj x y at hHxy
  change x ∉ ({i,j,a,b} : Finset (Fin n)) at hx
  change y ∉ ({i,j,a,b} : Finset (Fin n)) at hy
  simp only [mem_insert, mem_singleton, not_or] at hx hy
  have hxy' : x ≠ y := hg.ne
  have hja : j ≠ a := fun h => hne (h.symm ▸ hia)
  let add := fun u v => kiME i j u v ∨ kiME a x u v ∨ kiME b y u v
  let del := fun u v => kiME i a u v ∨ kiME j b u v ∨ kiME x y u v
  have hAdd {u v} : add u v → ¬G.Adj u v := by
    rintro (h|h|h) hh
    · exact hne ((kiMAdj h).mp hh)
    · exact hax ((kiMAdj h).mp hh)
    · exact hby ((kiMAdj h).mp hh)
  have hDel {u v} : del u v → G.Adj u v ∧ ¬H.Adj u v := by
    rintro (h|h|h)
    · exact ⟨(kiMAdj h).mpr hia, fun hh => hha ((kiMAdj h).mp hh)⟩
    · exact ⟨(kiMAdj h).mpr hjb, fun hh => hhb ((kiMAdj h).mp hh)⟩
    · exact ⟨(kiMAdj h).mpr hg, fun hh => hHxy ((kiMAdj h).mp hh)⟩
  have hflip {a b c d e f u v : Fin n}
      (h : kiME a b u v ∨ kiME c d u v ∨ kiME e f u v) :
      kiME a b v u ∨ kiME c d v u ∨ kiME e f v u := by
    exact h.imp kiMSymm (Or.imp kiMSymm kiMSymm)
  let R : SimpleGraph (Fin n) := {
    Adj := fun u v => add u v ∨ (G.Adj u v ∧ ¬del u v)
    symm := by
      constructor
      rintro u v (h|⟨h,hn⟩)
      · exact Or.inl (hflip h)
      · exact Or.inr ⟨h.symm, fun hd => hn (hflip hd)⟩
    loopless := by
      constructor
      rintro u (h|⟨h,_⟩)
      · unfold add kiME at h
        grind
      · exact h.ne rfl }
  refine ⟨R, ?_, Or.inl (Or.inl (Or.inl ⟨rfl,rfl⟩)),
    Or.inl (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))),
    Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))), ?_⟩
  · intro u v h
    exact Or.inr ⟨hle h, fun hd => (hDel hd).2 h⟩
  intro u v
  have hsum : kiP i j u v + kiP a x u v + kiP b y u v = if add u v then 1 else 0 :=
    kiMSum (by unfold kiME; grind) (by unfold kiME; grind) (by unfold kiME; grind) u v
  have hsum' : kiP i a u v + kiP j b u v + kiP x y u v = if del u v then 1 else 0 :=
    kiMSum (by unfold kiME; grind) (by unfold kiME; grind) (by unfold kiME; grind) u v
  rw [add_assoc (kiA G u v), add_assoc (kiA G u v), add_assoc (kiA R u v), add_assoc (kiA R u v),
    hsum, hsum']
  have hiff : R.Adj u v ↔ add u v ∨ (G.Adj u v ∧ ¬del u v) := Iff.rfl
  have h1 := @hAdd u v
  have h2 := @hDel u v
  unfold kiA
  grind only

theorem kiArcCard {n : ℕ} {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hg : ∀ v, vertexDegree G v = D v) :
    (kiArcs G).card = 2 * edgeCount D := by
  have hD : ∑ v, D v = 2 * G.edgeFinset.card := by
    simp_rw [← hg]
    exact G.sum_degrees_eq_twice_card_edges
  rw [edgeCount, hD, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact G.two_mul_card_edgeFinset.symm

theorem kiBOut {n : ℕ} {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hg : ∀ v, vertexDegree G v = D v) (S : Finset (Fin n)) :
    ((kiArcs G).filter (fun e => e.1 ∈ S)).card = ∑ v ∈ S, D v := by
  rw [← sum_card_fiberwise_eq_card_filter (kiArcs G) S Prod.fst]
  apply sum_congr rfl
  intro v _
  rw [← hg]
  change _ = (G.neighborFinset v).card
  refine card_bij' (fun e _ => e.2) (fun u _ => (v,u)) ?_ ?_ ?_ ?_
  · rintro ⟨u, w⟩ h
    obtain ⟨huw, rfl⟩ := mem_filter.mp h
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp huw).2
  · intro u hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset _ _).mp hu⟩, rfl⟩
  · intro e he
    exact Prod.ext (mem_filter.mp he).2.symm rfl
  · intro u _
    rfl

theorem kiBIn {n : ℕ} {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hg : ∀ v, vertexDegree G v = D v) (S : Finset (Fin n)) :
    ((kiArcs G).filter (fun e => e.2 ∈ S)).card ≤ ∑ v ∈ S, D v := by
  rw [← kiBOut hg S]
  refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
  intro e he
  obtain ⟨he, hs⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.symm⟩, hs⟩

theorem kiBUnion {n : ℕ} (D : Fin n → ℕ) (S T : Finset (Fin n)) :
    ∑ v ∈ S ∪ T, D v ≤ (∑ v ∈ S, D v) + ∑ v ∈ T, D v := by
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

theorem kiBPair {n : ℕ} (D : Fin n → ℕ) (a b : Fin n) :
    ∑ v ∈ ({a,b} : Finset (Fin n)), D v ≤ Dstar D + 2 := by
  by_cases h : 2 ≤ maxDegree D
  · exact (khLayer D _ (card_le_two.trans h)).trans (Nat.le_add_right _ _)
  calc
    _ ≤ ∑ _ ∈ ({a,b} : Finset (Fin n)), 1 := by
      apply sum_le_sum
      intro v _
      have hv : D v ≤ maxDegree D := le_sup (f := D) (mem_univ v)
      omega
    _ ≤ _ := by
      rw [← card_eq_sum_ones]
      exact card_le_two.trans (Nat.le_add_left _ _)

noncomputable def kiBSet {n : ℕ} (G H : SimpleGraph (Fin n)) (i j a b x : Fin n) :=
  (({i,j,a,b} : Finset (Fin n)) ∪ hSupport H) ∪ G.neighborFinset x

theorem kiBCost {n : ℕ} {D : Fin n → ℕ} {G H : SimpleGraph (Fin n)} (i j a b x : Fin n)
    (hg : ∀ v, vertexDegree G v = D v) (hh : hSubgraphCond G H)
    (hi : D i < 10) (hj : D j < 10) :
    ∑ v ∈ kiBSet G H i j a b x, D v ≤ 2 * Dstar D + 44 := by
  have hm : (G.neighborFinset x).card ≤ maxDegree D :=
    (hg x).le.trans (le_sup (f := D) (mem_univ x))
  have hn := khLayer D _ hm
  have hs : ∑ v ∈ hSupport H, D v ≤ 24 := by
    calc
      _ ≤ ∑ _ ∈ hSupport H, 3 := sum_le_sum (fun v hv =>
        (hg v).symm.le.trans (hh.2.2 v (mem_filter.mp hv).2))
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        have := hh.2.1
        omega
  have hp : ∑ v ∈ ({i,j,a,b} : Finset (Fin n)), D v ≤ Dstar D + 20 := by
    have hij := kiBUnion D {i,j} {a,b}
    have hi' := kiBUnion D {i} {j}
    simp only [insert_union, singleton_union, sum_singleton] at hij hi'
    have hab := kiBPair D a b
    omega
  unfold kiBSet
  refine (kiBUnion D _ _).trans ((Nat.add_le_add (kiBUnion D _ _) le_rfl).trans ?_)
  omega

theorem kiCount {n : ℕ} {D : Fin n → ℕ} {G H : SimpleGraph (Fin n)} (i j a b : Fin n)
    (hg : ∀ v, vertexDegree G v = D v) (hh : hSubgraphCond G H)
    (hi : D i < 10) (hj : D j < 10) (hm : 1200 ≤ edgeCount D)
    (hd : 3 * Dstar D ≤ edgeCount D) :
    edgeCount D ≤ 2 * (kiEdges G H i j a b).card := by
  let X := kiBSet G H i j a b a
  let Y := kiBSet G H i j a b b
  let U := (kiArcs G).filter (fun e => e.1 ∈ X)
  let V := (kiArcs G).filter (fun e => e.2 ∈ Y)
  have hU : U.card ≤ 2 * Dstar D + 44 :=
    (kiBOut hg X).le.trans (kiBCost i j a b a hg hh hi hj)
  have hV : V.card ≤ 2 * Dstar D + 44 :=
    (kiBIn hg Y).trans (kiBCost i j a b b hg hh hi hj)
  have hs : kiArcs G ⊆ kiEdges G H i j a b ∪ (U ∪ V) := by
    intro e he
    by_cases hx : e.1 ∈ X
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he,hx⟩))
    by_cases hy : e.2 ∈ Y
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he,hy⟩))
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => hx (mem_union_left _ (mem_union_left _ h))
    · exact fun h => hy (mem_union_left _ (mem_union_left _ h))
    · exact fun h => hx (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h))
    · exact fun h => hy (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h))
    · exact fun h => hx (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _, e.2, h⟩)))
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le U V) _))
  rw [kiArcCard hg] at hc
  omega

theorem kiDAdj {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    ∑ v, kiA G u v = vertexDegree G u := by
  unfold kiA vertexDegree
  rw [sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp

theorem kiDPair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (u : Fin n) :
    ∑ v, kiP i j u v = (if u = i then 1 else 0) + (if u = j then 1 else 0) := by
  by_cases hi : u = i
  · subst u
    simp [kiP, hij]
  by_cases hj : u = j
  · subst u
    simp [kiP, hi]
  simp [kiP, hi, hj]

theorem kiDeg {n : ℕ} {G R : SimpleGraph (Fin n)} {i j a b x y : Fin n}
    (hij : i ≠ j) (hia : G.Adj i a) (hjb : G.Adj j b) (hxy : G.Adj x y)
    (hax : R.Adj a x) (hby : R.Adj b y) (h : kiRel G R i j a b x y) :
    ∀ u, vertexDegree R u = vertexDegree G u := by
  intro u
  have hh := sum_congr (s₁ := univ) rfl (fun v _ => h u v)
  simp only [sum_add_distrib, kiDAdj, kiDPair hij, kiDPair hia.ne, kiDPair hjb.ne,
    kiDPair hxy.ne, kiDPair hax.ne, kiDPair hby.ne] at hh
  omega

theorem kiPick {n : ℕ} {G H : SimpleGraph (Fin n)} {i : Fin n}
    (hd : vertexDegree H i < vertexDegree G i) : ∃ a, G.Adj i a ∧ ¬H.Adj i a := by
  by_contra! h
  apply (not_le_of_gt hd)
  unfold vertexDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro a ha
  exact (H.mem_neighborFinset i a).mpr (h a ((G.mem_neighborFinset i a).mp ha))

theorem kiUndo {n : ℕ} {G G' R : SimpleGraph (Fin n)} {i j a b x y : Fin n}
    (h : kiRel G R i j a b x y) (h' : kiRel G' R i j a b x y) : G = G' := by
  ext u v
  have he := (h u v).trans (h' u v).symm
  have he' : kiA G u v = kiA G' u v := by omega
  unfold kiA at he'
  split_ifs at he' <;> simp_all

noncomputable def kiFamily {n : ℕ} (D : Fin n → ℕ) (H : SimpleGraph (Fin n)) :=
  (graphFamily D).filter (fun G => hSubgraphCond G H)

noncomputable def kiHit {n : ℕ} (D : Fin n → ℕ) (H : SimpleGraph (Fin n)) (i j : Fin n) :=
  (graphFamily D).filter (fun G => hSubgraphCond G H ∧ G.Adj i j)

noncomputable def kiMiss {n : ℕ} (D : Fin n → ℕ) (H : SimpleGraph (Fin n)) (i j : Fin n) :=
  (kiFamily D H).filter (fun G => ¬ G.Adj i j)

theorem kiMissProp {n : ℕ} {D : Fin n → ℕ} {G H : SimpleGraph (Fin n)} {i j : Fin n}
    (hG : G ∈ kiMiss D H i j) :
    (∀ v, vertexDegree G v = D v) ∧ hSubgraphCond G H ∧ ¬ G.Adj i j := by
  obtain ⟨ht, hg⟩ := mem_filter.mp hG
  obtain ⟨hp, hh⟩ := mem_filter.mp ht
  exact ⟨(mem_filter.mp hp).2, hh, hg⟩

theorem kiStep {n : ℕ} {D : Fin n → ℕ} {G H : SimpleGraph (Fin n)} {i j a b x y : Fin n}
    (hG : G ∈ kiMiss D H i j) (hij : i ≠ j)
    (hia : G.Adj i a ∧ ¬H.Adj i a) (hjb : G.Adj j b ∧ ¬H.Adj j b)
    (hxy : (x,y) ∈ kiEdges G H i j a b) :
    ∃ R ∈ kiHit D H i j, (a,x) ∈ kiArcs R ∧ (b,y) ∈ kiArcs R ∧ kiRel G R i j a b x y := by
  obtain ⟨hd, hh, hne⟩ := kiMissProp hG
  obtain ⟨R, hr, hij', hax, hby, h⟩ := kiChange hh.1 hij hne hia.1 hjb.1 hia.2 hjb.2 hxy
  have hxy' : G.Adj x y := (mem_filter.mp (mem_filter.mp hxy).1).2
  have he := kiDeg hij hia.1 hjb.1 hxy' hax hby h
  have hd' : R ∈ graphFamily D :=
    mem_filter.mpr ⟨mem_univ _, fun u => (he u).trans (hd u)⟩
  have hr' : hSubgraphCond R H :=
    ⟨hr, hh.2.1, fun v hv => (he v).trans_le (hh.2.2 v hv)⟩
  exact ⟨R, mem_filter.mpr ⟨hd', hr', hij'⟩, mem_filter.mpr ⟨mem_univ _, hax⟩,
    mem_filter.mpr ⟨mem_univ _, hby⟩, h⟩

theorem kiPacking {n : ℕ} {D : Fin n → ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (hi : vertexDegree H i < D i) (hj : vertexDegree H j < D j)
    (h1 : D i < 10) (h2 : D j < 10) (hm : 1200 ≤ edgeCount D)
    (hd : 3 * Dstar D ≤ edgeCount D) :
    (kiMiss D H i j).card ≤ (kiHit D H i j).card * (8 * edgeCount D) := by
  let S := kiMiss D H i j
  let T := kiHit D H i j
  have hi' : ∀ G ∈ S, ∃ a, G.Adj i a ∧ ¬H.Adj i a := by
    intro G hG
    exact kiPick (hi.trans_eq ((kiMissProp hG).1 i).symm)
  have hj' : ∀ G ∈ S, ∃ b, G.Adj j b ∧ ¬H.Adj j b := by
    intro G hG
    exact kiPick (hj.trans_eq ((kiMissProp hG).1 j).symm)
  have : Nonempty (Fin n) := ⟨i⟩
  choose! a ha using hi'
  choose! b hb using hj'
  let Z := fun G => kiEdges G H i j (a G) (b G)
  have ex : ∀ G ∈ S, ∀ e ∈ Z G, ∃ R ∈ T, (a G,e.1) ∈ kiArcs R ∧
      (b G,e.2) ∈ kiArcs R ∧ kiRel G R i j (a G) (b G) e.1 e.2 :=
    fun G hG _ he => kiStep hG hij (ha G hG) (hb G hG) he
  choose! f hf using ex
  let Y := fun R : SimpleGraph (Fin n) => (kiArcs R) ×ˢ (kiArcs R)
  let F : ((G : SimpleGraph (Fin n)) × (Fin n × Fin n)) →
      ((R : SimpleGraph (Fin n)) × ((Fin n × Fin n) × (Fin n × Fin n))) :=
    fun z => ⟨f z.1 z.2, (a z.1,z.2.1), (b z.1,z.2.2)⟩
  have hl : (S.sigma Z).card ≤ (T.sigma Y).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨G,e⟩ hz
      obtain ⟨hg, he⟩ := mem_sigma.mp hz
      obtain ⟨hr, hax, hby, _⟩ := hf G hg e he
      exact mem_sigma.mpr ⟨hr, mem_product.mpr ⟨hax, hby⟩⟩
    · rintro ⟨G, x,y⟩ hz ⟨G', x',y'⟩ hz' he
      obtain ⟨hg, he₁⟩ := mem_sigma.mp hz
      obtain ⟨hg', he₂⟩ := mem_sigma.mp hz'
      have h := (hf G hg (x,y) he₁).2.2.2
      have h' := (hf G' hg' (x',y') he₂).2.2.2
      simp only [F, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
      obtain ⟨hf', ⟨ha', rfl⟩, hb', rfl⟩ := he
      rw [hf', ha', hb'] at h
      have := kiUndo h h'
      subst G'
      rfl
  have hz (G) (hg : G ∈ S) : edgeCount D ≤ 2 * (Z G).card :=
    kiCount i j _ _ (kiMissProp hg).1 (kiMissProp hg).2.1 h1 h2 hm hd
  have hy (R) (hr : R ∈ T) : (Y R).card = (2 * edgeCount D) * (2 * edgeCount D) := by
    have hg : ∀ u, vertexDegree R u = D u := (mem_filter.mp (mem_filter.mp hr).1).2
    unfold Y
    rw [card_product, kiArcCard hg]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < edgeCount D by omega)
  calc
    S.card * edgeCount D = ∑ _G ∈ S, edgeCount D := by simp
    _ ≤ ∑ G ∈ S, 2 * (Z G).card := sum_le_sum hz
    _ = 2 * (S.sigma Z).card := by rw [card_sigma, mul_sum]
    _ ≤ 2 * (T.sigma Y).card := Nat.mul_le_mul_left _ hl
    _ = T.card * (8 * edgeCount D) * edgeCount D := by
      rw [card_sigma, sum_const_nat hy]
      ring

-- [REPAIR] L1283 considers the possible edge ij in a simple graph, so i and j are distinct. Explicit feasibility of conditioning ensures a nonzero denominator. Isolated labels outside the support of H carry no constraints.
-- [REPAIR] L1287 uses Dstar ≥ 2Δ, which need not hold for Δ=1. The direct three-edge count allows this case and proves the printed Omega bound uniformly with c=1/9 for m ≥ 1200.
theorem prove_claim_4 : claim_4 := by
  refine ⟨1/9, by norm_num, 1200, by norm_num, ?_⟩
  intro n D _ _ hm hd H i j hij _ _ hex hi h1 hj h2
  have hd' : 3 * Dstar D ≤ edgeCount D := by
    have hq : 3 * (Dstar D : ℚ) ≤ edgeCount D := by linarith
    exact_mod_cast hq
  have hmiss := kiPacking hij hi hj h1 h2 hm hd'
  have hf : 0 < (kiFamily D H).card := by
    obtain ⟨G,hg,hh⟩ := hex
    exact card_pos.mpr ⟨G, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg⟩, hh⟩⟩
  have he : (kiFamily D H).card = (kiHit D H i j).card + (kiMiss D H i j).card := by
    have hs : kiHit D H i j = (kiFamily D H).filter (fun G => G.Adj i j) := by
      ext G
      simp [kiHit, kiFamily, and_assoc]
    rw [hs, kiMiss, card_filter_add_card_filter_not]
  have hnat : (kiFamily D H).card ≤ (kiHit D H i j).card * (9 * edgeCount D) := calc
    _ ≤ (kiHit D H i j).card + (kiHit D H i j).card * (8 * edgeCount D) := by omega
    _ = (kiHit D H i j).card * (1 + 8 * edgeCount D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hpos : 0 < edgeCount D := by omega
  have hrat : (1/9 : ℚ) / edgeCount D ≤ ((kiHit D H i j).card : ℚ) / (kiFamily D H).card := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    exact_mod_cast hnat
  unfold condEdgeProbability
  convert hrat using 6 <;> ext G <;> simp [kiFamily, kiHit]

end Sub.S11064
