import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10758

open Finset
open scoped Classical
variable {V : Type} (G : SimpleGraph V)

def bipart (A B : Finset V) : Prop :=
  Disjoint A B ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
    (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)

variable [Fintype V]

noncomputable def layer (w : V) (k : ℕ) : Finset V :=
  univ.filter fun u => G.dist w u = k

noncomputable def neighbors (v : V) : Finset V := univ.filter (G.Adj v)
noncomputable def degree (v : V) : ℕ := (neighbors G v).card
def greatestDegree (w : V) : Prop := ∀ v, degree G v ≤ degree G w

-- The edges of E₂ are indexed by v ∈ V₁, u ∈ second G w v.
-- The ordered pair in the paper is (u,v), with u in A and v in B.
noncomputable def second (w v : V) : Finset V := (layer G w 2).filter (G.Adj v)
noncomputable def leaves [DecidableEq V] (w : V) : Finset V :=
  (layer G w 1).filter fun v => neighbors G v ⊆ layer G w 0

lemma in_layer {w u : V} {k : ℕ} : u ∈ layer G w k ↔ G.dist w u = k := by
  simp [layer]

lemma adjacent {u v : V} : u ∈ neighbors G v ↔ G.Adj v u := by
  simp [neighbors]

lemma neighbor_pos {u v : V} (h : G.Adj v u) : 0 < degree G u :=
  Finset.card_pos.mpr ⟨v, (adjacent G).mpr h.symm⟩

variable [DecidableEq V] {A B : Finset V} {w v : V}

lemma layer_facts (hc : G.Connected) (hb : bipart G A B) (hp : A ∪ B = univ)
    (hw : w ∈ A) (hv : v ∈ layer G w 1) :
    (second G w v).card + 1 = degree G v ∧
    (v ∈ leaves G w ↔ second G w v = ∅) ∧ v ∈ B ∧
    ∀ u ∈ second G w v, u ∈ A ∧ G.Adj u v ∧ 0 < degree G u := by
  have part (u : V) : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (hp.symm ▸ mem_univ u)
  have h1 := (in_layer G).mp hv
  have e := SimpleGraph.dist_eq_one_iff_adj.mp h1
  have vb := (part v).resolve_left fun ha => hb.2.1 w hw v ha e
  have ua (u : V) (hu : G.Adj v u) : u ∈ A :=
    (part u).resolve_right fun hy => hb.2.2 v vb u hy hu
  have hn : w ∉ second G w v := by simp [second,in_layer]
  have hd : neighbors G v = insert w (second G w v) := by
    ext u
    rw [adjacent,mem_insert]
    constructor
    · intro he
      by_cases huw : u = w
      · exact .inl huw
      have hu₀ : G.dist w u ≠ 0 := fun h => huw (hc.dist_eq_zero_iff.mp h).symm
      have hu₁ : G.dist w u ≠ 1 := fun h =>
        hb.2.1 w hw u (ua u he) (SimpleGraph.dist_eq_one_iff_adj.mp h)
      have le := hc.dist_triangle (u := w) (v := v) (w := u)
      rw [h1,SimpleGraph.dist_eq_one_iff_adj.mpr he] at le
      exact .inr (mem_filter.mpr ⟨(in_layer G).mpr (by omega),he⟩)
    · rintro (rfl|h)
      · exact e.symm
      exact (mem_filter.mp h).2
  refine ⟨by rw [degree,hd,card_insert_of_notMem hn],?_,vb,?_⟩
  · simp only [leaves,mem_filter,hv,true_and,hd]
    constructor
    · intro hs
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have ha := (in_layer G).mp (hs (mem_insert_of_mem hu))
      have hz := (in_layer G).mp (mem_filter.mp hu).1
      omega
    · rintro hz u hu
      rw [hz,insert_empty_eq,mem_singleton] at hu
      subst u
      exact (in_layer G).mpr (hc.dist_eq_zero_iff.mpr rfl)
  intro u hu
  have he := (mem_filter.mp hu).2
  exact ⟨ua u he,he.symm,neighbor_pos G he⟩

-- Each denominator is checked only at an actual summation index.
omit [Fintype V] in
lemma allocation (S : Finset V) (D d : ℕ) (hD : 0 < D) (hs : S.card + 1 = d) :
    0 < (D:ℝ)*d ∧ (∀ _u ∈ S, 0 < (D:ℝ)*d*((d:ℝ)-1)) ∧
    (1/((D:ℝ)*d) = (∑ _u ∈ S, 1/((D:ℝ)*d*((d:ℝ)-1))) ↔ S ≠ ∅) ∧
    1/((D:ℝ)*d) = (if S = ∅ then 1/(D:ℝ) else 0) +
      ∑ _u ∈ S, 1/((D:ℝ)*d*((d:ℝ)-1)) := by
  subst d
  have hp : 0 < (D:ℝ)*((S.card+1:ℕ):ℝ) := by positivity
  refine ⟨hp,?_,?_⟩
  · intro u h
    have hs : 0 < S.card := card_pos.mpr ⟨u,h⟩
    apply mul_pos hp
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    positivity
  by_cases h : S = ∅
  · subst S
    simp [ne_of_gt (show (0:ℝ) < D by positivity)]
  have hx : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h)).ne'
  have eq : 1/((D:ℝ)*((S.card+1:ℕ):ℝ)) =
      ∑ _u ∈ S, 1/((D:ℝ)*((S.card+1:ℕ):ℝ)*(((S.card+1:ℕ):ℝ)-1)) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp
  exact ⟨iff_of_true eq h,by rw [ite_eq_right h,zero_add,eq]⟩

-- Use the actual ordered pairs (u,v) from L420 and L426. Their second
-- projection maps E₂ to V₁. No pair in E₂ ends at a leaf.
noncomputable def edges₂ (w : V) : Finset (V × V) :=
  ((layer G w 2) ×ˢ (layer G w 1)).filter fun e => G.Adj e.1 e.2

noncomputable def row (w v : V) : Finset (V × V) :=
  (edges₂ G w).filter fun e => e.2 = v

omit [DecidableEq V] in
lemma end_in_first (w : V) (e : V × V) (he : e ∈ edges₂ G w) :
    e.2 ∈ layer G w 1 :=
  (mem_product.mp (mem_filter.mp he).1).2

lemma row_count (hv : v ∈ layer G w 1) :
    (row G w v).card = (second G w v).card := by
  symm
  refine card_bij (fun u _ => (u,v)) ?_ ?_ ?_
  · intro u hu
    have ht := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht.1,hv⟩,ht.2.symm⟩,rfl⟩
  · intro x hx y hy h
    exact congrArg Prod.fst h
  rintro ⟨u,v'⟩ hu
  obtain ⟨he,hv'⟩ := mem_filter.mp hu
  change v' = v at hv'
  subst v'
  obtain ⟨hp,ha⟩ := mem_filter.mp he
  exact ⟨u,mem_filter.mpr ⟨(mem_product.mp hp).1,ha.symm⟩,rfl⟩

-- The left side of L529, the E₂ share (used inside a row only), and
-- the amount contributed by the leading factor of L527.
noncomputable def owed (w v : V) : ℝ :=
  1 / ((degree G w : ℝ) * degree G v)

noncomputable def denom (w v : V) : ℝ :=
  (degree G w : ℝ) * degree G v * ((degree G v : ℝ) - 1)

noncomputable def leafTerm (w v : V) : ℝ :=
  if v ∈ leaves G w then 1 / (degree G w : ℝ) else 0

noncomputable def edgeTotal (w v : V) : ℝ :=
  ∑ _e ∈ row G w v, 1 / denom G w v

lemma row_facts (hc : G.Connected) (hb : bipart G A B) (hp : A ∪ B = univ)
    (hw : w ∈ A) (hD : 2 ≤ degree G w) (hv : v ∈ layer G w 1) :
    (row G w v).card + 1 = degree G v ∧
    (v ∈ leaves G w ↔ degree G v = 1) ∧
    0 < (degree G w:ℝ) * degree G v ∧
    (∀ _e ∈ row G w v, 0 < denom G w v) ∧
    (owed G w v = edgeTotal G w v ↔ 2 ≤ degree G v) ∧
    owed G w v = leafTerm G w v + edgeTotal G w v := by
  obtain ⟨hs,hl,_⟩ := layer_facts G hc hb hp hw hv
  have cnt : (row G w v).card + 1 = degree G v := by rwa [row_count G hv]
  have hr : v ∈ leaves G w ↔ row G w v = ∅ := by
    rw [hl,← card_eq_zero,← card_eq_zero,row_count G hv]
  have hl1 : v ∈ leaves G w ↔ degree G v = 1 := by
    rw [hr,← card_eq_zero,← cnt]
    omega
  obtain ⟨hpos,hedges,hiff,hfull⟩ := allocation _ _ _ (by omega : 0 < degree G w) cnt
  refine ⟨cnt,hl1,hpos,hedges,?_,?_⟩
  · change 1/((degree G w:ℝ)*degree G v) =
      (∑ _e ∈ row G w v, 1/((degree G w:ℝ)*degree G v*((degree G v:ℝ)-1))) ↔ _
    rw [hiff,← nonempty_iff_ne_empty,← card_pos]
    omega
  unfold owed leafTerm edgeTotal denom
  simp only [hr]
  exact hfull

-- [REPAIR] L529 is written for every v in V₁, including leaves. Identify
-- the whole failure set of the printed equality and restore the exact
-- missing term from L527. No degree restriction is imposed on v.
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (w : V),
    G.Connected → bipart G A B → A ∪ B = univ → w ∈ A → greatestDegree G w →
    2 ≤ degree G w →
    (∀ v ∈ layer G w 1,
       (row G w v).card + 1 = degree G v ∧
       (v ∈ leaves G w ↔ degree G v = 1) ∧
       0 < (degree G w:ℝ) * degree G v ∧
       (∀ _e ∈ row G w v, 0 < denom G w v) ∧
       (owed G w v = edgeTotal G w v ↔ 2 ≤ degree G v) ∧
       owed G w v = leafTerm G w v + edgeTotal G w v) ∧
    ((layer G w 1).filter fun v => owed G w v ≠ edgeTotal G w v) = leaves G w ∧
    ((∀ v ∈ layer G w 1, owed G w v = edgeTotal G w v) ↔ leaves G w = ∅)

theorem prove_claim_1 : claim_1 := by
  intro V _ _ G A B w hc hb hp hw _ hD
  have facts := fun v (hv : v ∈ layer G w 1) => row_facts G hc hb hp hw hD hv
  have bad : ((layer G w 1).filter fun v => owed G w v ≠ edgeTotal G w v) = leaves G w := by
    ext v
    rw [mem_filter]
    by_cases hv : v ∈ layer G w 1
    · obtain ⟨cnt,hl,_,_,he,_⟩ := facts v hv
      rw [hl,and_iff_right hv,ne_eq,he]
      omega
    exact ⟨fun h => False.elim (hv h.1),fun h => False.elim (hv (mem_filter.mp h).1)⟩
  refine ⟨facts,bad,?_⟩
  rw [← bad,eq_empty_iff_forall_notMem]
  simp only [mem_filter,not_and,not_not]

-- Equality of the shares concerns only actual incidences. A row with no
-- edges carries exactly one function from the empty type.
def evenSplit (w v : V) (f : ↥(row G w v) → ℝ) : Prop :=
  (∀ i j, f i = f j) ∧ owed G w v = leafTerm G w v + ∑ i, f i

omit [Fintype V] [DecidableEq V] in
lemma constant_split {X : Type} (S : Finset X) (c l t : ℝ)
    (h : c = l + ∑ _i ∈ S, t) (f : ↥S → ℝ) :
    ((∀ i j, f i = f j) ∧ c = l + ∑ i, f i) ↔ ∀ i, f i = t := by
  rw [sum_const,nsmul_eq_mul] at h
  constructor
  · rintro ⟨hf,he⟩ i
    have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i.val,i.property⟩).ne'
    have hs : (∑ j, f j) = (S.card:ℝ) * f i := by
      calc
        _ = ∑ _j : ↥S, f i := sum_congr rfl fun j _ => hf j i
        _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [hs] at he
    exact mul_left_cancel₀ hp (add_left_cancel (he.symm.trans h))
  intro hf
  refine ⟨fun i j => (hf i).trans (hf j).symm,?_⟩
  simp only [hf,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact h

-- [REPAIR] Make evenly over all edges (L529) precise by proving uniqueness.
-- With the separate I₁ contribution from L527, the same assertion covers
-- empty rows. Every evaluation of the printed share has a positive divisor.
def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (w : V),
    G.Connected → bipart G A B → A ∪ B = univ → w ∈ A → greatestDegree G w →
    2 ≤ degree G w → ∀ v ∈ layer G w 1,
    (∃! f : ↥(row G w v) → ℝ, evenSplit G w v f) ∧
    ∀ f : ↥(row G w v) → ℝ, evenSplit G w v f ↔
      ∀ i, 0 < denom G w v ∧ f i = 1 / denom G w v

theorem prove_claim_2 : claim_2 := by
  intro V _ _ G A B w hc hb hp hw _ hD v hv
  obtain ⟨_,_,_,hp',_,he⟩ := row_facts G hc hb hp hw hD hv
  have hu (f : ↥(row G w v) → ℝ) :
      evenSplit G w v f ↔ ∀ i, f i = 1 / denom G w v :=
    constant_split (row G w v) _ _ _ he f
  constructor
  · refine ⟨fun _ => 1 / denom G w v,(hu _).mpr fun _ => rfl,?_⟩
    intro f hf
    exact funext ((hu f).mp hf)
  intro f
  rw [hu]
  exact ⟨fun h i => ⟨hp' i.val i.property,h i⟩,fun h i => (h i).2⟩

lemma test_allocation (hc : G.Connected) (hb : bipart G A B) (hp : A ∪ B = univ)
    (hw : w ∈ A) (hD : 2 ≤ degree G w) (g : V → ℝ) :
    (∑ v ∈ layer G w 1, g v / ((degree G w:ℝ) * degree G v)) =
      (∑ v ∈ leaves G w, g v / (degree G w:ℝ)) +
      ∑ e ∈ edges₂ G w, g e.2 / denom G w e.2 := by
  have hi : ((layer G w 1).filter (fun v => v ∈ leaves G w)) = leaves G w := by
    ext v
    rw [mem_filter]
    exact ⟨And.right,fun hv => ⟨(mem_filter.mp hv).1,hv⟩⟩
  calc
    _ = ∑ v ∈ layer G w 1,
          ((if v ∈ leaves G w then g v / (degree G w:ℝ) else 0) +
            ∑ _e ∈ row G w v, g v / denom G w v) := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨_,_,_,_,_,he⟩ := row_facts G hc hb hp hw hD hv
      have hm := congrArg (g v * ·) he
      simpa only [owed,leafTerm,edgeTotal,mul_add,mul_ite,mul_zero,mul_sum,mul_one_div] using hm
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,hi]
      congr 1
      exact sum_fiberwise_of_maps_to' (g := Prod.snd) (end_in_first G w) (fun v => g v / denom G w v)

-- [REPAIR] Sum the corrected L529 against any real coefficient at each
-- first-layer vertex. Taking that coefficient to be dᵥ gives exactly
-- the Hölder normalization in L510 without dropping the leaves.
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (w : V),
    G.Connected → bipart G A B → A ∪ B = univ → w ∈ A → greatestDegree G w →
    2 ≤ degree G w →
    let D := (degree G w:ℝ)
    (∀ g : V → ℝ, (∑ v ∈ layer G w 1, g v / (D * degree G v)) =
      (∑ v ∈ leaves G w, g v / D) + ∑ e ∈ edges₂ G w, g e.2 / denom G w e.2) ∧
    (∀ e ∈ edges₂ G w, e.1 ∈ A ∧ e.2 ∈ B ∧ 2 ≤ degree G e.2 ∧
      0 < D * ((degree G e.2:ℝ) - 1)) ∧
    (leaves G w).card / D + (∑ e ∈ edges₂ G w, 1 / (D * ((degree G e.2:ℝ) - 1))) = 1

theorem prove_claim_3 : claim_3 := by
  intro V _ _ G A B w hc hb hp hw _ hD D
  have allg := test_allocation G hc hb hp hw hD
  have hD' : 0 < D := by unfold D; exact_mod_cast (by omega : 0 < degree G w)
  have ordered (e : V × V) (he : e ∈ edges₂ G w) :
      e.1 ∈ A ∧ e.2 ∈ B ∧ 2 ≤ degree G e.2 ∧ 0 < D * ((degree G e.2:ℝ) - 1) := by
    obtain ⟨hp',ha⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp hp'
    obtain ⟨_,_,hvB,huA⟩ := layer_facts G hc hb hp hw hv
    have h1 := (huA e.1 (mem_filter.mpr ⟨hu,ha.symm⟩)).1
    have hc' := (row_facts G hc hb hp hw hD hv).1
    have hr : 0 < (row G w e.2).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    have hd : (1:ℝ) < degree G e.2 := by exact_mod_cast (by omega : 1 < degree G e.2)
    exact ⟨h1,hvB,by omega,mul_pos hD' (sub_pos.mpr hd)⟩
  refine ⟨allg,ordered,?_⟩
  have first_eq : layer G w 1 = neighbors G w := by
    ext v
    rw [in_layer,adjacent,SimpleGraph.dist_eq_one_iff_adj]
  have lhs : (∑ v ∈ layer G w 1, (degree G v:ℝ) / (D * degree G v)) = 1 := by
    calc
      _ = ∑ _v ∈ layer G w 1, 1 / D := by
        apply sum_congr rfl
        intro v hv
        have hpos := neighbor_pos G (SimpleGraph.dist_eq_one_iff_adj.mp ((in_layer G).mp hv))
        field_simp
      _ = 1 := by
        rw [sum_const,nsmul_eq_mul,first_eq]
        change D * (1 / D) = 1
        field_simp
  have leaf : (∑ v ∈ leaves G w, (degree G v:ℝ) / D) = (leaves G w).card / D := by
    calc
      _ = ∑ _v ∈ leaves G w, 1 / D := by
        apply sum_congr rfl
        intro v hv
        have h1 := ((row_facts G hc hb hp hw hD (mem_filter.mp hv).1).2.1).mp hv
        rw [h1,Nat.cast_one]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  have es : (∑ e ∈ edges₂ G w, (degree G e.2:ℝ) / denom G w e.2) =
      ∑ e ∈ edges₂ G w, 1 / (D * ((degree G e.2:ℝ) - 1)) := by
    apply sum_congr rfl
    intro e he
    have h := (ordered e he).2.2.1
    have hd : (0:ℝ) < degree G e.2 := by exact_mod_cast (by omega : 0 < degree G e.2)
    change (degree G e.2:ℝ) / (D * degree G e.2 * ((degree G e.2:ℝ)-1)) = _
    rw [mul_comm D (degree G e.2:ℝ),mul_assoc]
    simpa only [mul_one] using
      (mul_div_mul_left (1:ℝ) (D * ((degree G e.2:ℝ)-1)) hd.ne')
  have he := allg (fun v => (degree G v:ℝ))
  rw [← leaf,← es,← he]
  exact lhs

end Audit.A10758
