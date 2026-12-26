import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9818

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

-- [REPAIR] L529 omits the I₁ term present in (15). For all v, characterize L529 and restore that term separately.
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (w : V),
    G.Connected → bipart G A B → A ∪ B = univ → w ∈ A → greatestDegree G w →
    2 ≤ degree G w → ∀ v ∈ layer G w 1,
    let D := (degree G w:ℝ)
    let d := (degree G v:ℝ)
    let S := second G w v
    0 < D*d ∧ (∀ _u ∈ S, 0 < D*d*(d-1)) ∧
    (1/(D*d) = (∑ _u ∈ S, 1/(D*d*(d-1))) ↔ v ∉ leaves G w) ∧
    1/(D*d) = (if v ∈ leaves G w then 1/D else 0) + ∑ _u ∈ S, 1/(D*d*(d-1))

theorem prove_claim_1 : claim_1 := by
  intro V _ _ G A B w hc hb hp hw _ hD v hv
  obtain ⟨hs,hl,_⟩ := layer_facts G hc hb hp hw hv
  dsimp only
  simp only [hl]
  exact allocation _ _ _ (by omega) hs

noncomputable def baseFactor (l m : ℝ) (D d : ℕ) : ℝ :=
  (1+m)^D + (1+l)^d - 1

noncomputable def rootFactor (l m : ℝ) (D : ℕ) : ℝ := (1+m)^D + l

lemma base_pos {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (D d : ℕ) :
    0 < baseFactor l m D d := by
  have h1 : 1 ≤ (1+l)^d := one_le_pow₀ (by linarith)
  have h2 : 0 < (1+m)^D := by positivity
  unfold baseFactor
  linarith

noncomputable def firstTerm (l m : ℝ) (w v : V) : ℝ :=
  baseFactor l m (degree G w) (degree G v) ^
    (1/((degree G w:ℝ)*degree G v))

noncomputable def share (l m : ℝ) (w v : V) : ℝ :=
  baseFactor l m (degree G w) (degree G v) ^
    (1/((degree G w:ℝ)*degree G v*((degree G v:ℝ)-1)))

noncomputable def edgeTerm (l m : ℝ) (u v : V) : ℝ :=
  baseFactor l m (degree G u) (degree G v) ^
    (1/((degree G u:ℝ)*degree G v))

lemma distribute_one (hc : G.Connected) (hb : bipart G A B) (hp : A ∪ B = univ)
    (hw : w ∈ A) (hmax : greatestDegree G w) (hD : 2 ≤ degree G w)
    (hv : v ∈ layer G w 1) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    firstTerm G l m w v =
      (if v ∈ leaves G w then rootFactor l m (degree G w) ^ (1/(degree G w:ℝ)) else 1) *
      ∏ _u ∈ second G w v, share G l m w v := by
  have hs := (prove_claim_1 V G A B w hc hb hp hw hmax hD v hv).2.2.2
  have hpos := base_pos hl hm (degree G w) (degree G v)
  unfold firstTerm share
  rw [hs,Real.rpow_add hpos,Real.rpow_sum_of_pos hpos]
  congr 1
  split
  next h =>
    obtain ⟨hd,hI,_⟩ := layer_facts G hc hb hp hw hv
    rw [hI.mp h,Finset.card_empty,zero_add] at hd
    rw [← hd]
    simp [baseFactor,rootFactor]
    ring_nf
  next => exact Real.rpow_zero _

lemma leaf_product (w : V) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    (∏ v ∈ layer G w 1, if v ∈ leaves G w
      then rootFactor l m (degree G w) ^ (1/(degree G w:ℝ)) else 1) =
    rootFactor l m (degree G w) ^ ((leaves G w).card / (degree G w:ℝ)) := by
  have hpos : 0 ≤ rootFactor l m (degree G w) := by unfold rootFactor; positivity
  have h : ((layer G w 1).filter (fun v => v ∈ leaves G w)) = leaves G w := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun hv => ⟨(mem_filter.mp hv).1,hv⟩⟩
  rw [← prod_filter,h,prod_const,← Real.rpow_mul_natCast hpos]
  congr 1
  ring

-- Formula (15), with every actual denominator positive. Each E₂ factor
-- occurs once by grouping the ordered edges (u,v) by their second vertex.
def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (w : V),
    G.Connected → bipart G A B → A ∪ B = univ → w ∈ A → greatestDegree G w →
    2 ≤ degree G w → ∀ l m : ℝ, 0 < l → 0 < m →
    let D := degree G w
    (∀ v ∈ layer G w 1,
       0 < (D:ℝ)*degree G v ∧
       ∀ u ∈ second G w v, u ∈ A ∧ v ∈ B ∧ G.Adj u v ∧
         0 < (degree G u:ℝ)*degree G v ∧ 0 < (D:ℝ)*degree G v*((degree G v:ℝ)-1)) ∧
    (∏ v ∈ layer G w 1, firstTerm G l m w v) *
      (∏ v ∈ layer G w 1, ∏ u ∈ second G w v, edgeTerm G l m u v) =
    rootFactor l m D ^ ((leaves G w).card / (D:ℝ)) *
      ∏ v ∈ layer G w 1, ∏ u ∈ second G w v, share G l m w v * edgeTerm G l m u v

theorem prove_claim_2 : claim_2 := by
  intro V _ _ G A B w hc hb hp hw hmax hD l m hl hm
  constructor
  · intro v hv
    obtain ⟨hd,hS,_⟩ := prove_claim_1 V G A B w hc hb hp hw hmax hD v hv
    refine ⟨hd,?_⟩
    intro u hu
    obtain ⟨_,_,hvB,he⟩ := layer_facts G hc hb hp hw hv
    obtain ⟨huA,he',hdu⟩ := he u hu
    have hdv := neighbor_pos G he'
    exact ⟨huA,hvB,he',by positivity,hS u hu⟩
  have step := fun v (hv : v ∈ layer G w 1) =>
    distribute_one G hc hb hp hw hmax hD hv hl hm
  rw [Finset.prod_congr rfl step]
  simp only [Finset.prod_mul_distrib,leaf_product G w hl hm,mul_assoc]

end Audit.A9818
