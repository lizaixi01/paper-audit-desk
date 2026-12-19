import Mathlib
import Audit.A7118

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7746

open Audit.A7118

-- Strict supporting line for t ↦ t^p on the entire nonnegative ray.
theorem tangent_strict {x y p : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hne : x ≠ y) : y ^ p + p * y ^ (p-1) * (x-y) < x ^ p := by
  have pp := zero_lt_one.trans hp
  rcases hy.eq_or_lt with e|h
  · subst y
    have t := Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne)) p
    simpa [Real.zero_rpow pp.ne',Real.zero_rpow (sub_pos.mpr hp).ne'] using t
  have a : -1 ≤ x/y - 1 := by linarith [div_nonneg hx h.le]
  have b : x/y - 1 ≠ 0 := by
    intro e
    exact hne ((div_eq_one_iff_eq h.ne').mp (sub_eq_zero.mp e))
  calc
    _ = (1+p*(x/y-1)) * y^p := by
      rw [Real.rpow_sub_one h.ne']
      field_simp
    _ < (1+(x/y-1)) ^ p * y^p :=
      mul_lt_mul_of_pos_right (one_add_mul_self_lt_rpow_one_add a b hp)
        (Real.rpow_pos_of_pos h p)
    _ = _ := by
      rw [show 1+(x/y-1) = x/y by ring,Real.div_rpow hx h.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos h p).ne']

-- Summation by parts: nonnegative prefixes stay nonnegative against decreasing weights.
theorem weighted_prefix (n : ℕ) (w z : ℕ → ℝ) (nw : NonnegUpTo n w)
    (jw : NonIncreasingUpTo n w)
    (pr : ∀ m, m ≤ n → 0 ≤ ∑ i ∈ Finset.range m, z i) :
    0 ≤ ∑ i ∈ Finset.range n, w i * z i := by
  have bound (m : ℕ) (hm : m+1 ≤ n) :
      w m * ∑ i ∈ Finset.range (m+1), z i ≤
        ∑ i ∈ Finset.range (m+1), w i * z i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have v := (mul_le_mul_of_nonneg_right (jw m hm) (pr (m+1) (by omega))).trans
        (ih (by omega))
      rw [Finset.sum_range_succ _ (m+1),Finset.sum_range_succ _ (m+1),mul_add]
      exact add_le_add_left v _
  cases n with
  | zero => simp
  | succ m => exact (mul_nonneg (nw m (by omega)) (pr _ le_rfl)).trans (bound m le_rfl)

-- Theorem 2.6. The support-line error vanishes only when every coordinate agrees.
theorem prove_claim_6 : Audit.A7118.claim_6 := by
  intro n p hp x y nx ny _ jy major
  let w := fun i => p * y i ^ (p-1)
  let z := fun i => x i - y i
  have pp := zero_lt_one.trans hp
  have nw : NonnegUpTo n w := fun i hi =>
    mul_nonneg pp.le (Real.rpow_nonneg (ny i hi) _)
  have jw : NonIncreasingUpTo n w := fun i hi =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ny _ hi) (jy i hi)
      (sub_nonneg.mpr hp.le)) pp.le
  have ws := weighted_prefix n w z nw jw (by
    intro m hm
    rw [show z = fun i => x i - y i from rfl, Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (major m hm))
  have le (i : ℕ) (hi : i ∈ Finset.range n) :
      |y i| ^ p + w i * z i ≤ |x i| ^ p := by
    have m := Finset.mem_range.mp hi
    rw [abs_of_nonneg (nx i m),abs_of_nonneg (ny i m)]
    by_cases h : x i = y i
    · simp [z,h]
    exact (tangent_strict hp (nx i m) (ny i m) h).le
  have le_sum := Finset.sum_le_sum le
  rw [Finset.sum_add_distrib] at le_sum
  have nonneg (v : ℕ → ℝ) : 0 ≤ ∑ i ∈ Finset.range n, |v i| ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨Real.rpow_le_rpow (nonneg y) ((le_add_of_nonneg_right ws).trans le_sum)
    (one_div_pos.mpr pp).le,?_⟩
  constructor
  · intro eq
    have e := (Real.rpow_left_inj (nonneg x) (nonneg y) (one_div_pos.mpr pp).ne').mp eq
    have t := (Finset.sum_eq_sum_iff_of_le le).mp (by rw [Finset.sum_add_distrib]; linarith)
    intro i hi
    have a := t i (Finset.mem_range.mpr hi)
    rw [abs_of_nonneg (nx i hi),abs_of_nonneg (ny i hi)] at a
    exact by_contra fun h => (tangent_strict hp (nx i hi) (ny i hi) h).ne a
  intro eq
  unfold lpNormOn
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [eq i (Finset.mem_range.mp hi)]



open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {v : V}

theorem shortest_odd (nb : ¬ G.IsBipartite) :
    ∃ v, ∃ w : G.Walk v v, Odd w.length ∧ OddGirthAtLeast G w.length := by
  classical
  have e : ∃ m : ℕ, ∃ i, ∃ t : G.Walk i i, Odd t.length ∧ t.length = m := by
    rw [isBipartite_iff_forall_walk_even_length] at nb
    push Not at nb
    obtain ⟨i,t,ht⟩ := nb
    exact ⟨t.length,i,t,ht,rfl⟩
  obtain ⟨i,t,ht,he⟩ := Nat.find_spec e
  refine ⟨i,t,ht,?_⟩
  rw [he]
  exact fun j u hu => Nat.find_min' e ⟨j,u,hu,rfl⟩

-- The two arcs between positions i,j close up along the same shortcut.
theorem arc_bounds {w : G.Walk v v} (short : OddGirthAtLeast G w.length)
    {i j : ℕ} (ij : i < j) (hj : j < w.length)
    (s : G.Walk (w.getVert j) (w.getVert i)) :
    (Odd (j-i+s.length) → w.length ≤ j-i+s.length) ∧
    (Odd (w.length-j+i+s.length) → w.length ≤ w.length-j+i+s.length) := by
  let a := ((w.drop i).take (j-i)).copy rfl
    (show (w.drop i).getVert (j-i) = w.getVert j by
      rw [Walk.drop_getVert,Nat.add_sub_of_le ij.le])
  have h₁ := short _ (a.append s)
  have h₂ := short _ (((w.drop j).append (w.take i)).append s.reverse)
  simp only [a,Walk.length_append,Walk.length_copy,Walk.take_length,Walk.drop_length,
    Walk.length_reverse,min_eq_left (show j-i ≤ w.length-i by omega),
    min_eq_left (show i ≤ w.length by omega)] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem distinct_on_odd {w : G.Walk v v} (odd : Odd w.length)
    (short : OddGirthAtLeast G w.length) {i j : ℕ} (ij : i < j) (hj : j < w.length) :
    w.getVert i ≠ w.getVert j := by
  intro e
  have h := arc_bounds short ij hj ((Walk.nil (G := G) (u := w.getVert j)).copy rfl e.symm)
  simp only [Walk.length_copy,Walk.length_nil,Nat.odd_iff] at h odd
  omega

theorem neighbor_gap {w : G.Walk v v} (odd : Odd w.length) (long : 5 ≤ w.length)
    (short : OddGirthAtLeast G w.length) {i j : ℕ} (ij : i < j) (hj : j < w.length)
    {u : V} (a : G.Adj u (w.getVert i)) (b : G.Adj u (w.getVert j)) :
    i + 2 = j ∨ j + 2 = w.length + i := by
  have h := arc_bounds short ij hj (Walk.cons b.symm (Walk.cons a Walk.nil))
  simp only [Walk.length_cons,Walk.length_nil,Nat.odd_iff] at h odd
  omega

-- Even vertices outside the cycle can meet at most two of its vertices.
theorem shortest_vertices [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {w : G.Walk v v}
    (odd : Odd w.length) (long : 5 ≤ w.length) (short : OddGirthAtLeast G w.length) :
    ∃ C : Finset V, C.card = w.length ∧ ∀ u, (G.neighborFinset u ∩ C).card ≤ 2 := by
  let C := (Finset.range w.length).image w.getVert
  have inj : Set.InjOn w.getVert ↑(Finset.range w.length) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with l|r|g
    · exact (distinct_on_odd odd short l (Finset.mem_range.mp hj) eq).elim
    · exact r
    exact (distinct_on_odd odd short g (Finset.mem_range.mp hi) eq.symm).elim
  refine ⟨C,(Finset.card_image_of_injOn inj).trans (Finset.card_range _),?_⟩
  intro u
  by_contra! big
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp big
  have index (x : V) (h : x ∈ G.neighborFinset u ∩ C) :
      ∃ i, i < w.length ∧ G.Adj u (w.getVert i) ∧ w.getVert i = x := by
    obtain ⟨m,e⟩ := Finset.mem_inter.mp h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp e
    exact ⟨i,Finset.mem_range.mp hi,(G.mem_neighborFinset _ _).mp m,rfl⟩
  obtain ⟨i,hi,ai,rfl⟩ := index a ha
  obtain ⟨j,hj,aj,rfl⟩ := index b hb
  obtain ⟨k,hk,ak,rfl⟩ := index c hc
  have pair {p q : ℕ} (hp : p < w.length) (hq : q < w.length)
      (ap : G.Adj u (w.getVert p)) (aq : G.Adj u (w.getVert q))
      (ne : w.getVert p ≠ w.getVert q) :
      (p+2=q ∨ q+2=w.length+p) ∨ (q+2=p ∨ p+2=w.length+q) := by
    rcases lt_or_gt_of_ne (mt (congrArg w.getVert) ne) with e|e
    · exact Or.inl (neighbor_gap odd long short e hq ap aq)
    exact Or.inr (neighbor_gap odd long short e hp aq ap)
  have ij := pair hi hj ai aj ab
  have ik := pair hi hk ai ak ac
  have jk := pair hj hk aj ak bc
  rw [Nat.odd_iff] at odd
  omega

theorem outside_triangle_free (U : Set V) {l : ℕ} (long : 5 ≤ l)
    (girth : OddGirthAtLeast G l) : (G.induce U).CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < s.card by rw [hs.card_eq]; decide)
  have p : G.Adj a.val b.val := hs.isClique ha hb ab
  have q : G.Adj b.val c.val := hs.isClique hb hc bc
  have r : G.Adj c.val a.val := hs.isClique hc ha ac.symm
  have t := girth _ (Walk.cons p (Walk.cons q (Walk.cons r Walk.nil)))
  have f : l ≤ 3 := t (by simp [Nat.odd_iff])
  omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem degree_swap (C : Finset V) :
    ∑ i ∈ C, G.degree i = ∑ j, (G.neighborFinset j ∩ C).card := by
  simp only [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.filter_inter,
    Finset.univ_inter,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G.Adj i j
  · simp [h,h.symm]
  simp [h,mt SimpleGraph.Adj.symm h]

theorem internal_bound (S : Finset V) (free : (G.induce (↑S : Set V)).CliqueFree 3) :
    2 * (∑ i ∈ S, (G.neighborFinset i ∩ S).card) ≤ S.card ^ 2 := by
  let H := G.induce (↑S : Set V)
  have degree (i : S) : (G.neighborFinset i.val ∩ S).card = H.degree i := by
    have e := SimpleGraph.map_neighborFinset_induce (G := G) (s := (↑S : Set V)) i
    have m := congrArg Finset.card e
    rw [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree] at m
    convert m.symm using 1
    · congr 2
      ext; simp
    congr 1
    exact Subsingleton.elim _ _
  have eq : ∑ i ∈ S, (G.neighborFinset i ∩ S).card = 2 * H.edgeFinset.card := by
    rw [← Finset.sum_attach,← Finset.univ_eq_attach,← H.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun i _ => degree i
  have turan := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) free
  rw [SimpleGraph.turanNumber_two] at turan
  change H.edgeFinset.card ≤ (Fintype.card S)^2 / 4 at turan
  rw [Fintype.card_coe] at turan
  rw [eq]
  omega

theorem shortest_count (C : Finset V)
    (few : ∀ u, (G.neighborFinset u ∩ C).card ≤ 2)
    (free : (G.induce (↑(Cᶜ) : Set V)).CliqueFree 3) :
    4 * G.edgeFinset.card ≤ 4 * Fintype.card V + 4 * Cᶜ.card + Cᶜ.card ^ 2 := by
  have small (S : Finset V) : ∑ u ∈ S, (G.neighborFinset u ∩ C).card ≤ S.card * 2 :=
    Finset.sum_le_card_nsmul _ _ _ (fun i _ => few i)
  have c : ∑ i ∈ C, G.degree i ≤ Fintype.card V * 2 := by
    rw [degree_swap]
    simpa using small Finset.univ
  have s := internal_bound Cᶜ free
  have d : (∑ i ∈ Cᶜ, G.degree i) =
      (∑ i ∈ Cᶜ, (G.neighborFinset i ∩ C).card) +
      (∑ i ∈ Cᶜ, (G.neighborFinset i ∩ Cᶜ).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sdiff_eq_inter_compl,Finset.card_inter_add_card_sdiff,
        G.card_neighborFinset_eq_degree]
  have sum := C.sum_add_sum_compl (fun i => G.degree i)
  rw [G.sum_degrees_eq_twice_card_edges,d] at sum
  have o := small Cᶜ
  omega

-- Theorem 5.2. Count incidences with a shortest odd cycle and apply Mantel
-- to its complement. No assumption on the connectivity of the ambient graph is needed.
theorem prove_claim_8 : Audit.A7118.claim_8 := by
  classical
  intro V f G k hk girth nb
  obtain ⟨v,w,odd,short⟩ := shortest_odd nb
  have length := girth v w odd
  have long : 5 ≤ w.length := by omega
  obtain ⟨C,card,few⟩ := shortest_vertices odd long short
  have free := outside_triangle_free (↑(Cᶜ) : Set V) long short
  have count := shortest_count C few free
  have gap : Cᶜ.card + (2*k+3) ≤ Fintype.card V := by
    have := Finset.card_compl_add_card C
    omega
  have a : (Cᶜ.card : ℝ) + (2*k+3 : ℝ) ≤ Fintype.card V := by exact_mod_cast gap
  have b : 4 * (edgeCount G : ℝ) ≤
      4 * (Fintype.card V : ℝ) + 4 * (Cᶜ.card : ℝ) + (Cᶜ.card : ℝ)^2 := by
    unfold edgeCount
    exact_mod_cast count
  have c : (Cᶜ.card : ℝ) ≤ (Fintype.card V : ℝ) - (2*k+3 : ℝ) := by linarith
  have q := pow_le_pow_left₀ (Nat.cast_nonneg _) c 2
  linarith

end Sub.S7746
