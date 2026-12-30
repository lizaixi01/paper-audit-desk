import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11121

open Finset
open scoped Classical

def upwardProper {X : Type} [Fintype X] (F : Finset (Finset X)) : Prop :=
  F.Nonempty ∧ F ≠ univ ∧ ∀ A ∈ F, ∀ B : Finset X, A ⊆ B → B ∈ F

noncomputable def widthBound {X : Type} [DecidableEq X] (F : Finset (Finset X)) : ℕ :=
  max 2 ((F.filter (fun A => ∀ T ∈ F, T ⊆ A → T = A)).sup card)

def critical {X : Type} [Fintype X] (F : Finset (Finset X)) (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧
    (∑ S ∈ F, p ^ S.card * (1 - p) ^ (Fintype.card X - S.card)) = 1 / 2

def cheap {X : Type} (F : Finset (Finset X)) (q : ℝ) : Prop :=
  q ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C : Finset (Finset X),
    (∀ S ∈ F, ∃ A ∈ C, A ⊆ S) ∧ (∑ A ∈ C, q ^ A.card) ≤ 1 / 2

def claim_1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (F : Finset (Finset X)),
    upwardProper F → ∃ pc q : ℝ, critical F pc ∧ IsGreatest {r | cheap F r} q ∧
      pc ≤ K * q * Real.logb 2 (widthBound F : ℝ)

def kkHit {X : Type} (H : Finset (Finset X)) (W : Finset X) : Prop :=
  ∃ S ∈ H, S ⊆ W

-- [REPAIR] L344,L357,L363: round the sample size up and saturate at the full ground set when it exceeds the available size.
noncomputable def sampleSize (n : ℕ) (rate : ℝ) : ℕ := min n ⌈rate * (n:ℝ)⌉₊

def claim_2 : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℝ, ∀ l : ℝ, 2 ≤ l → l₀ ≤ l →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Finset (Finset X)) (p : ℝ),
      H.Nonempty → (∀ S ∈ H, (S.card:ℝ) ≤ l) → p ∈ Set.Icc (0:ℝ) 1 → ¬ cheap H p →
      let m := sampleSize (Fintype.card X) (L * p * Real.logb 2 l)
      let A := powersetCard m (univ : Finset X)
      (1-ε) * (A.card:ℝ) ≤ ((A.filter (kkHit H)).card:ℝ)


open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def kkMass (p : ℝ) (W : Finset X) : ℝ :=
  p ^ W.card * (1-p) ^ (Fintype.card X - W.card)

noncomputable def kkProb (p : ℝ) (H : Finset (Finset X)) : ℝ :=
  ∑ W : Finset X, if kkHit H W then kkMass p W else 0

noncomputable def kkCoverings (H : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  Finset.univ.filter (fun G => ∀ S ∈ H, kkHit G S)

theorem kk_coverings_ne (H : Finset (Finset X)) : (kkCoverings H).Nonempty :=
  ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun S h => ⟨S,h,Finset.Subset.refl _⟩⟩⟩

noncomputable def kkCost (a : ℝ) (H : Finset (Finset X)) : ℝ :=
  (kkCoverings H).inf' (kk_coverings_ne H) (fun G => ∑ S ∈ G, a ^ S.card)

theorem kk_cost_witness (a : ℝ) (H : Finset (Finset X)) :
    ∃ G : Finset (Finset X), (∀ S ∈ H, kkHit G S) ∧ kkCost a H = ∑ S ∈ G, a ^ S.card := by
  obtain ⟨G,hG,e⟩ := Finset.exists_mem_eq_inf' (kk_coverings_ne H)
    (fun G => ∑ S ∈ G, a ^ S.card)
  exact ⟨G,(Finset.mem_filter.mp hG).2,e⟩

theorem kk_cost_le (a : ℝ) (H G : Finset (Finset X)) (h : ∀ S ∈ H, kkHit G S) :
    kkCost a H ≤ ∑ S ∈ G, a ^ S.card := by
  exact Finset.inf'_le (fun G : Finset (Finset X) => ∑ S ∈ G, a ^ S.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

noncomputable def kkFrag (H : Finset (Finset X)) (W : Finset X) : Finset (Finset X) :=
  (H.image (fun S => S \ W)).filter (fun T => ∀ S ∈ H, S \ W ⊆ T → T ⊆ S \ W)

noncomputable def kkNext (H : Finset (Finset X)) (W : Finset X) (L : ℕ) : Finset (Finset X) :=
  (kkFrag H W).filter fun T => T.card ≤ L/2

theorem kk_next_size (H : Finset (Finset X)) (W : Finset X) (L : ℕ) :
    ∀ S ∈ kkNext H W L, S.card ≤ L/2 :=
  fun _ h => (mem_filter.mp h).2

theorem kk_next_hit (H : Finset (Finset X)) (W : Finset X) (L : ℕ) (U : Finset X) :
    kkHit (kkNext H W L) U → kkHit H (W ∪ U) := by
  rintro ⟨T,hT,sub⟩
  obtain ⟨E,hE,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hT).1).1
  refine ⟨E,hE,?_⟩
  intro x hx
  by_cases hw : x ∈ W
  · exact mem_union_left _ hw
  exact mem_union_right _ (sub (mem_sdiff.mpr ⟨hx,hw⟩))

theorem kk_frag_cover (H : Finset (Finset X)) (W : Finset X) (S : Finset X) (hS : S ∈ H) :
    kkHit (kkFrag H W) S := by
  let B := (H.image (fun E => E \ W)).filter (fun T => T ⊆ S \ W)
  have ne : B.Nonempty := ⟨S \ W, mem_filter.mpr ⟨mem_image_of_mem _ hS,Subset.refl _⟩⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image B Finset.card ne
  obtain ⟨i,u⟩ := mem_filter.mp hT
  refine ⟨T,mem_filter.mpr ⟨i,?_⟩, u.trans sdiff_subset⟩
  intro E hE he
  have h : E \ W ∈ B := mem_filter.mpr ⟨mem_image_of_mem _ hE,he.trans u⟩
  exact (Finset.eq_of_subset_of_card_le he (hmin _ h)).symm.subset

noncomputable def kkExpensive (H : Finset (Finset X)) (W : Finset X) (L : ℕ) :=
  (kkFrag H W).filter fun T => L/2 < T.card

theorem kk_cost_step (H : Finset (Finset X)) (W : Finset X) (a : ℝ) (L : ℕ) (ha : 0 ≤ a) :
    kkCost a H ≤ kkCost a (kkNext H W L) + ∑ T ∈ kkExpensive H W L, a ^ T.card := by
  obtain ⟨G,hG,e⟩ := kk_cost_witness a (kkNext H W L)
  rw [e]
  have h : ∀ S ∈ H, kkHit (G ∪ kkExpensive H W L) S := by
    intro S hS
    obtain ⟨T,hT,t⟩ := kk_frag_cover H W S hS
    rcases le_or_gt T.card (L/2) with p|p
    · obtain ⟨E,hE,h⟩ := hG T (mem_filter.mpr ⟨hT,p⟩)
      exact ⟨E,mem_union_left _ hE,h.trans t⟩
    exact ⟨T,mem_union_right _ (mem_filter.mpr ⟨hT,p⟩),t⟩
  refine (kk_cost_le a _ _ h).trans ?_
  have d : 0 ≤ ∑ T ∈ G ∩ kkExpensive H W L, a ^ T.card :=
    sum_nonneg (fun _ _ => by positivity)
  exact le_trans (le_add_of_nonneg_right d) (le_of_eq sum_union_inter)

theorem kk_frag_disjoint (H : Finset (Finset X)) (W T : Finset X) (h : T ∈ kkFrag H W) :
    Disjoint W T := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  exact Finset.disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u

-- T is a subset of every edge contained in W ∪ T. Thus the same edge
-- can encode all fragments with a common union.
theorem kk_encode (H : Finset (Finset X)) (W T S : Finset X) (h : T ∈ kkFrag H W)
    (hS : S ∈ H) (hs : S ⊆ W ∪ T) : T ⊆ S := by
  have u : S \ W ⊆ T := by
    intro x hx
    obtain ⟨e,b⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hs e)).resolve_left b
  exact ((mem_filter.mp h).2 S hS u).trans sdiff_subset

theorem kk_edge_pick (H : Finset (Finset X)) (L : ℕ) (hb : ∀ S ∈ H, S.card ≤ L) (Z : Finset X) :
    ∃ E : Finset X, E.card ≤ L ∧ ∀ W T, T ∈ kkFrag H W → W ∪ T = Z → T ⊆ E := by
  by_cases h : kkHit H Z
  · obtain ⟨E,hE,s⟩ := h
    exact ⟨E,hb E hE,fun W T t z => kk_encode H W T E t hE (z.symm ▸ s)⟩
  refine ⟨∅,by simp,?_⟩
  intro W T t z
  obtain ⟨S,hS,rfl⟩ := mem_image.mp (mem_filter.mp t).1
  apply (h _).elim
  refine ⟨S,hS,?_⟩
  rw [← z]
  intro x hx
  by_cases q : x ∈ W
  · exact mem_union_left _ q
  exact mem_union_right _ (mem_sdiff.mpr ⟨hx,q⟩)

theorem kk_frag_weight (W T : Finset X) (a : ℝ) (L : ℕ)
    (ha : 0 ≤ a) (hp : 64*a < 1) (dis : Disjoint W T) (large : L/2 < T.card) :
    kkMass (64*a) W * a ^ T.card ≤ kkMass (64*a) (W ∪ T) * (1/8) ^ L := by
  have q : 0 ≤ 1-64*a := by linarith
  have u : 1-64*a ≤ 1 := by linarith
  have e : a ^ T.card = (64*a) ^ T.card * (1/64 : ℝ) ^ T.card := by
    rw [← mul_pow]; ring_nf
  have b : (1/64:ℝ) ^ T.card ≤ (1/8:ℝ) ^ L := by
    rw [show (1/64:ℝ) = (1/8)^2 by norm_num, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have i : Fintype.card X - (W ∪ T).card ≤ Fintype.card X - W.card :=
    Nat.sub_le_sub_left (card_le_card subset_union_left) _
  have v := pow_le_pow_of_le_one q u i
  unfold kkMass
  rw [e,card_union_of_disjoint dis,pow_add]
  calc
    _ = ((64*a)^W.card * (64*a)^T.card) * (1-64*a)^(Fintype.card X - W.card)
         * (1/64:ℝ)^T.card := by ring
    _ ≤ _ := by rw [card_union_of_disjoint dis] at v; gcongr

theorem kk_frag_expense (H : Finset (Finset X)) (a : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (hp : 64*a < 1) (hb : ∀ S ∈ H, S.card ≤ L)
    (mass : (∑ W : Finset X, kkMass (64*a) W) = 1) :
    (∑ W : Finset X, ∑ T ∈ kkExpensive H W L, kkMass (64*a) W * a ^ T.card) ≤
      (1/4:ℝ)^L := by
  choose edge small code using kk_edge_pick H L hb
  let P := univ.sigma (fun W : Finset X => kkExpensive H W L)
  let Q := univ.sigma (fun Z : Finset X => (edge Z).powerset)
  let enc : (Σ _ : Finset X, Finset X) → (Σ _ : Finset X, Finset X) :=
    fun p => ⟨p.1 ∪ p.2,p.2⟩
  let dec : (Σ _ : Finset X, Finset X) → (Σ _ : Finset X, Finset X) :=
    fun p => ⟨p.1 \ p.2,p.2⟩
  have inv (p) (h : p ∈ P) : dec (enc p) = p := by
    rcases p with ⟨W,T⟩
    have hx := (mem_filter.mp (mem_sigma.mp h).2).1
    have ds := kk_frag_disjoint H W T hx
    have u : (W ∪ T) \ T = W := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨v,w⟩ => v.resolve_right w,fun v => ⟨Or.inl v,Finset.disjoint_left.mp ds v⟩⟩
    change (⟨(W ∪ T) \ T,T⟩ : Σ _ : Finset X, Finset X) = ⟨W,T⟩
    rw [u]
  have inj : Set.InjOn enc P := by
    intro x hx y hy e
    rw [← inv x hx,← inv y hy,e]
  have sub : P.image enc ⊆ Q := by
    intro p hp
    obtain ⟨⟨W,T⟩,h,rfl⟩ := mem_image.mp hp
    have t := (mem_filter.mp (mem_sigma.mp h).2).1
    exact mem_sigma.mpr ⟨mem_univ _,mem_powerset.mpr (code _ W T t rfl)⟩
  have wt (W : Finset X) : 0 ≤ kkMass (64*a) W := by
    have q : 0 ≤ 1-64*a := by linarith
    unfold kkMass
    positivity
  calc
    _ = ∑ p ∈ P, kkMass (64*a) p.1 * a ^ p.2.card := by rw [sum_sigma]
    _ ≤ ∑ p ∈ Q, kkMass (64*a) p.1 * (1/8)^L := by
      refine sum_le_sum_of_injOn enc inj sub ?_ ?_
      · rintro ⟨W,T⟩ h
        obtain ⟨u,v⟩ := mem_filter.mp (mem_sigma.mp h).2
        exact kk_frag_weight W T a L ha hp (kk_frag_disjoint H W T u) v
      intro p _ _
      exact mul_nonneg (wt _) (by positivity)
    _ ≤ ∑ Z : Finset X, kkMass (64*a) Z * (1/4)^L := by
      rw [sum_sigma]
      apply sum_le_sum
      intro Z _
      dsimp only
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      calc
        _ ≤ (2:ℝ)^L * (kkMass (64*a) Z * (1/8)^L) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (small _))
            (mul_nonneg (wt _) (by positivity))
        _ = _ := by rw [mul_left_comm, ← mul_pow]; norm_num
    _ = _ := by rw [← Finset.sum_mul,mass,one_mul]

theorem kk_step (H : Finset (Finset X)) (a : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (hp : 64*a < 1) (_hL : 1 ≤ L) (hb : ∀ S ∈ H, S.card ≤ L)
    (mass : (∑ W : Finset X, kkMass (64*a) W) = 1) :
    kkCost a H ≤ (∑ W : Finset X, kkMass (64*a) W * kkCost a (kkNext H W L)) + (1/4:ℝ)^L := by
  have wt (W : Finset X) : 0 ≤ kkMass (64*a) W := by
    have q : 0 ≤ 1-64*a := by linarith
    unfold kkMass
    positivity
  calc
    _ = ∑ W : Finset X, kkMass (64*a) W * kkCost a H := by rw [← sum_mul,mass,one_mul]
    _ ≤ ∑ W : Finset X, kkMass (64*a) W *
          (kkCost a (kkNext H W L) + ∑ T ∈ kkExpensive H W L, a ^ T.card) :=
      sum_le_sum (fun W _ => mul_le_mul_of_nonneg_left (kk_cost_step H W a L ha) (wt W))
    _ ≤ _ := by
      simp_rw [mul_add,Finset.mul_sum]
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl (kk_frag_expense H a L ha hp hb mass)

theorem kk_expensive (H : Finset (Finset X)) (h : upwardProper H) (q p : ℝ)
    (hq : IsGreatest {r | cheap H r} q) (hqp : q < p) (hp : p ≤ 1) :
    ∃ G : Finset (Finset X), (∀ S ∈ G, S.card ≤ widthBound H) ∧
      (∀ W, kkHit G W ↔ W ∈ H) ∧ 1 ≤ kkCost (4*p) G := by
  let G := H.filter (fun S => ∀ T ∈ H, T ⊆ S → T = S)
  have hit (W : Finset X) : kkHit G W ↔ W ∈ H := by
    constructor
    · rintro ⟨S,hS,sub⟩
      exact h.2.2 S (mem_filter.mp hS).1 W sub
    intro hW
    let B := H.filter fun S => S ⊆ W
    have ne : B.Nonempty := ⟨W,mem_filter.mpr ⟨hW,Finset.Subset.refl W⟩⟩
    obtain ⟨S,hS,least⟩ := Finset.exists_min_image B Finset.card ne
    obtain ⟨i,s⟩ := mem_filter.mp hS
    refine ⟨S,mem_filter.mpr ⟨i,?_⟩,s⟩
    intro T j t
    exact eq_of_subset_of_card_le t (least T (mem_filter.mpr ⟨j,t.trans s⟩))
  refine ⟨G,?_,hit,?_⟩
  · intro S hS
    unfold widthBound
    refine le_trans ?_ (le_max_right _ _)
    apply Finset.le_sup (f := Finset.card)
    simpa only [G,Finset.mem_filter] using hS
  have qp : 0 ≤ q := hq.1.1.1
  have pp : 0 ≤ p := qp.trans hqp.le
  by_contra! cheap
  obtain ⟨C,covers,price⟩ := kk_cost_witness (4*p) G
  rw [price] at cheap
  have missing : ∅ ∉ C := by
    intro hem
    have e := Finset.single_le_sum (f := fun S : Finset X => (4*p)^S.card)
      (fun _ _ => by positivity) hem
    simpa using (e.trans_lt cheap)
  apply hqp.not_ge
  apply hq.2
  refine ⟨⟨pp,hp⟩,C,?_,?_⟩
  · intro A hA
    obtain ⟨S,hS,s⟩ := (hit A).mpr hA
    obtain ⟨T,hT,t⟩ := covers S hS
    exact ⟨T,hT,t.trans s⟩
  have g : (4:ℝ) * (∑ S ∈ C, p ^ S.card) ≤ ∑ S ∈ C, (4*p)^S.card := by
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    have pos := card_pos.mpr (show S.Nonempty from nonempty_iff_ne_empty.mpr
      (fun e => missing (e ▸ hS)))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) pos.ne') (by positivity)
  linarith

open Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X]

-- For a principal ideal, the only requirement is avoiding the complement.
theorem kk_mass_subsets (p : ℝ) (A : Finset X) :
    (∑ W ∈ A.powerset, kkMass p W) = (1-p) ^ (Fintype.card X - A.card) := by
  have h := Finset.prod_add (fun _ : X => p) (fun _ : X => 1-p) A
  simp only [show p + (1-p) = 1 by ring,prod_const_one,prod_const] at h
  calc
    _ = (∑ W ∈ A.powerset, p ^ W.card * (1-p) ^ (A \ W).card) *
        (1-p) ^ (Fintype.card X - A.card) := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro W hw
      have hW := mem_powerset.mp hw
      have hw' := card_le_card hW
      have hn := card_le_univ A
      rw [kkMass, card_sdiff_of_subset hW, mul_assoc, ← pow_add,
        show A.card-W.card + (Fintype.card X - A.card) = Fintype.card X-W.card by omega]
    _ = _ := by rw [← h,one_mul]

theorem kk_mass_sum (p : ℝ) : (∑ W : Finset X, kkMass p W) = 1 := by
  simpa using kk_mass_subsets p (univ : Finset X)

noncomputable def kkUnionMass (p r : ℝ) (A : Finset X) : ℝ :=
  ∑ W : Finset X, ∑ U : Finset X,
    if W ∪ U = A then kkMass p W * kkMass r U else 0

theorem kk_sum_union (p r : ℝ) (D : Finset (Finset X)) :
    (∑ A ∈ D, kkUnionMass p r A) =
    ∑ W : Finset X, ∑ U : Finset X,
      if W ∪ U ∈ D then kkMass p W * kkMass r U else 0 := by
  unfold kkUnionMass
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro W _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro U _
  rw [sum_ite_eq]

theorem kk_mass_union_subsets (p r : ℝ) (A : Finset X) :
    (∑ B ∈ A.powerset, kkUnionMass p r B) = ∑ B ∈ A.powerset, kkMass (p+r-p*r) B := by
  have filt : univ.filter (fun B : Finset X => B ⊆ A) = A.powerset := by
    ext; simp
  rw [kk_sum_union]
  calc
    _ = (∑ W ∈ A.powerset, kkMass p W) * (∑ U ∈ A.powerset, kkMass r U) := by
      conv_rhs => rw [← filt, sum_filter, sum_filter, sum_mul_sum]
      refine sum_congr rfl ?_
      intro W _
      refine sum_congr rfl ?_
      intro U _
      by_cases hw : W ⊆ A <;> by_cases hu : U ⊆ A <;>
        simp [union_subset_iff,hw,hu]
    _ = _ := by
      rw [kk_mass_subsets,kk_mass_subsets,kk_mass_subsets,← mul_pow,
        show (1-p)*(1-r) = 1-(p+r-p*r) by ring]

-- Recover each individual point mass from the principal-ideal sums.
theorem kk_union_mass (p r : ℝ) (A : Finset X) :
    kkUnionMass p r A = kkMass (p+r-p*r) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have h := kk_mass_union_subsets p r A
    have self : A ∈ A.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ self, ← sum_erase_add _ (kkMass (p+r-p*r)) self] at h
    have smaller : (∑ B ∈ A.powerset.erase A, kkUnionMass p r B) =
        ∑ B ∈ A.powerset.erase A, kkMass (p+r-p*r) B := by
      refine sum_congr rfl ?_
      intro B hb
      obtain ⟨ne,sub⟩ := mem_erase.mp hb
      exact ih B (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub,ne⟩)
    rw [smaller] at h
    exact add_left_cancel h

theorem kk_combine (p r : ℝ) (H : Finset (Finset X)) :
    (∑ W : Finset X, kkMass p W * ∑ U : Finset X,
      if kkHit H (W ∪ U) then kkMass r U else 0) = kkProb (p+r-p*r) H := by
  unfold kkProb
  rw [← sum_filter]
  simp_rw [← kk_union_mass p r]
  rw [kk_sum_union]
  simp only [Finset.mul_sum,mul_ite,mul_zero,mem_filter,mem_univ,true_and]


-- The family covers itself, and all its members are nonempty.
theorem kk_initial {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (h : upwardProper H) :
    ∃ p : ℝ, 0 < p ∧ cheap H p := by
  let p : ℝ := 1 / (2 * H.card)
  have hm : 1 ≤ (H.card : ℝ) := by
    exact_mod_cast (card_pos.mpr h.1 : 0 < H.card)
  have hp : 0 < p := by unfold p; positivity
  have h1 : p ≤ 1 := by
    unfold p
    apply (div_le_iff₀ (by linarith : 0 < 2*(H.card:ℝ))).mpr
    linarith
  refine ⟨p,hp,⟨hp.le,h1⟩,H,fun A ha => ⟨A,ha,Subset.refl _⟩,?_⟩
  calc
    _ ≤ ∑ _ ∈ H, p := by
      apply sum_le_sum
      intro S hs
      have ne : S ≠ ∅ := by
        rintro rfl
        exact h.2.1 (eq_univ_of_forall fun A => h.2.2 ∅ hs A (empty_subset _))
      exact pow_le_of_le_one hp.le h1 (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ne))
    _ = 1 / 2 := by
      rw [sum_const,nsmul_eq_mul]
      have nz : (H.card:ℝ) ≠ 0 := by linarith
      unfold p
      field_simp

-- Each cover gives a closed sublevel set, and there are finitely many covers.
theorem kk_greatest {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (h : upwardProper H) :
    ∃ q : ℝ, 0 < q ∧ IsGreatest {p | cheap H p} q := by
  let I := {G : Finset (Finset X) // ∀ A ∈ H, ∃ S ∈ G, S ⊆ A}
  let U : I → Set ℝ := fun G => {p | ∑ S ∈ G.val, p ^ S.card ≤ 1 / 2}
  have eq : {p | cheap H p} = Set.Icc (0:ℝ) 1 ∩ ⋃ G : I, U G := by
    ext p
    constructor
    · rintro ⟨hp,G,hG,le⟩
      exact ⟨hp,Set.mem_iUnion.mpr ⟨⟨G,hG⟩,le⟩⟩
    rintro ⟨hp,hU⟩
    obtain ⟨G,le⟩ := Set.mem_iUnion.mp hU
    exact ⟨hp,G.val,G.property,le⟩
  have hc : IsCompact {p | cheap H p} := by
    rw [eq]
    apply isCompact_Icc.inter_right
    apply isClosed_iUnion_of_finite
    intro G
    exact isClosed_le (continuous_finsetSum _ fun S _ => continuous_id.pow S.card)
      continuous_const
  obtain ⟨p,hp,hp'⟩ := kk_initial H h
  obtain ⟨q,hq⟩ := hc.exists_isGreatest ⟨p,hp'⟩
  exact ⟨q,hp.trans_le (hq.2 hp'),hq⟩

-- The probability of H is a polynomial vanishing at zero.
theorem kk_segment {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (h : upwardProper H)
    (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : 1/2 ≤ ∑ W ∈ H, kkMass p W) :
    ∃ pc, critical H pc ∧ pc ≤ p := by
  let f := fun r => ∑ W ∈ H, kkMass r W
  have fc : Continuous f := by
    unfold f kkMass
    exact continuous_finsetSum _ fun W _ =>
      (continuous_id.pow W.card).mul ((continuous_const.sub continuous_id).pow _)
  have fz : f 0 = 0 := by
    apply sum_eq_zero
    intro W hW
    have ne : W ≠ ∅ := by
      rintro rfl
      exact h.2.1 (eq_univ_of_forall fun S => h.2.2 ∅ hW S (empty_subset _))
    simp [kkMass,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ne))]
  have mem : 1/2 ∈ Set.Icc (f 0) (f p) := ⟨by rw [fz]; norm_num,hi⟩
  obtain ⟨pc,hc,eq⟩ := intermediate_value_Icc hp.1 fc.continuousOn mem
  exact ⟨pc,⟨⟨hc.1,hc.2.trans hp.2⟩,eq⟩,hc.2⟩

theorem kk_exists {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (h : upwardProper H) (G : Finset (Finset X))
    (sub : ∀ W, kkHit G W ↔ W ∈ H) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hi : 1/2 ≤ kkProb p G) : ∃ pc, critical H pc ∧ pc ≤ p := by
  have e : (univ.filter (kkHit G)) = H := by
    ext W
    simp [sub W]
  unfold kkProb at hi
  rw [← sum_filter,e] at hi
  exact kk_segment H h p hp hi

theorem kk_plain {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (h : upwardProper H) : ∃ pc, critical H pc := by
  obtain ⟨A,ha⟩ := h.1
  have hu : (univ : Finset X) ∈ H := h.2.2 A ha _ (subset_univ _)
  have hi : 1/2 ≤ ∑ W ∈ H, kkMass 1 W := by
    calc
      1/2 ≤ kkMass 1 (univ : Finset X) := by norm_num [kkMass]
      _ ≤ _ := single_le_sum (fun W _ => by
        unfold kkMass
        exact mul_nonneg (pow_nonneg zero_le_one _) (pow_nonneg (by norm_num) _)) hu
  obtain ⟨pc,hpc,_⟩ := kk_segment H h 1 ⟨zero_le_one,le_rfl⟩ hi
  exact ⟨pc,hpc⟩

theorem kk_rounds (l : ℕ) (hl : 2 ≤ l) :
    ∃ t : ℕ, l ≤ 2^t ∧ (t:ℝ)+1 ≤ 4 * Real.logb 2 (l:ℝ) ∧ 1 ≤ Real.logb 2 (l:ℝ) := by
  have gt : (1:ℝ) < 2 := by norm_num
  have e : Real.logb 2 2 = 1 := div_self (Real.log_pos gt).ne'
  have r : (2:ℝ) ≤ l := by exact_mod_cast hl
  have b := Real.logb_le_logb_of_le gt (by norm_num) r
  rw [e] at b
  have u : (2:ℝ) ^ (Nat.log 2 l) ≤ l := by
    exact_mod_cast Nat.pow_log_le_self 2 (show l ≠ 0 by omega)
  have t := Real.logb_le_logb_of_le gt (by positivity) u
  rw [Real.logb_pow,e,mul_one] at t
  refine ⟨(Nat.log 2 l).succ,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).le,?_,b⟩
  rw [Nat.cast_succ]
  linarith


omit [DecidableEq X] in
theorem kk_weight_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (W : Finset X) :
    0 ≤ kkMass r W := mul_nonneg (pow_nonneg hr.1 _) (pow_nonneg (sub_nonneg.mpr hr.2) _)

theorem kk_zero_edge (a : ℝ) (H : Finset (Finset X))
    (h : ∀ S ∈ H, S.card < 1) : kkCost a H ≤ kkProb 0 H := by
  have sub : H ⊆ {∅} := by
    intro S hs
    exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h S hs))))
  have b := kk_cost_le a H H (fun S hs => ⟨S,hs,Subset.refl _⟩)
  by_cases t : ∅ ∈ H
  · have e : H = {∅} := Subset.antisymm sub (singleton_subset_iff.mpr t)
    have hit (W : Finset X) : kkHit H W := ⟨∅,t,empty_subset _⟩
    have p : kkProb 0 H = 1 := by
      simp only [kkProb,hit,ite_true,kk_mass_sum]
    rw [p]
    simpa [e] using b
  have e : H = ∅ := eq_empty_iff_forall_notMem.mpr (fun S hs =>
    t ((mem_singleton.mp (sub hs)) ▸ hs))
  refine b.trans ?_
  rw [e,sum_empty]
  apply sum_nonneg
  intro W _
  split
  · exact kk_weight_nonneg ⟨le_rfl,zero_le_one⟩ _
  exact le_rfl

-- After b rounds, fragments with fewer than 2^b vertices are exhausted.
-- Sum the geometric losses, charging at most 4^(-b) for this round.
theorem kk_round_bound (a : ℝ) (ha : 0 ≤ a) (hp : 64*a < 1) (b : ℕ) :
    ∃ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 ∧ r ≤ b * (64*a) ∧
      ∀ H : Finset (Finset X), (∀ S ∈ H, S.card < 2^b) →
        kkCost a H ≤ kkProb r H + (1-(1/4:ℝ)^b)/3 := by
  induction b with
  | zero =>
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp,fun H e => by
      simpa using kk_zero_edge a H (by simpa using e)⟩
  | succ b ih =>
    obtain ⟨r,hr,size,ind⟩ := ih
    let p := 64*a
    have pn : 0 ≤ p := by unfold p; positivity
    have pm : p ∈ Set.Icc (0:ℝ) 1 := ⟨pn,hp.le⟩
    have pr : p+r-p*r ∈ Set.Icc (0:ℝ) 1 := by
      have u := mul_nonneg (sub_nonneg.mpr pm.2) hr.1
      have v := mul_nonneg (sub_nonneg.mpr pm.2) (sub_nonneg.mpr hr.2)
      constructor <;> nlinarith
    refine ⟨p+r-p*r,pr,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
      change p+r-p*r ≤ b*p+p
      change r ≤ b*p at size
      linarith [mul_nonneg pn hr.1]
    intro H bound
    let L := 2^(b+1)-1
    have pos : b+1 ≤ L := by unfold L; have := Nat.lt_two_pow_self (n:=b+1); omega
    have hb : ∀ S ∈ H, S.card ≤ L := fun S hs => Nat.le_sub_one_of_lt (bound S hs)
    have step := kk_step H a L ha hp (by omega) hb (kk_mass_sum _)
    let e := (1-(1/4:ℝ)^b)/3
    have point (W : Finset X) : kkCost a (kkNext H W L) ≤
        (∑ U : Finset X, if kkHit H (W ∪ U) then kkMass r U else 0) + e := by
      refine (ind _ ?_).trans (add_le_add ?_ le_rfl)
      · intro S hs
        have j := kk_next_size H W L S hs
        unfold L at j
        rw [pow_succ] at j
        omega
      · apply sum_le_sum
        intro U _
        by_cases w : kkHit (kkNext H W L) U
        · simp [w,kk_next_hit H W L U w]
        simp only [ite_eq_right w]
        split
        · exact kk_weight_nonneg hr _
        exact le_rfl
    have sum := sum_le_sum (s:=univ) (fun W _ => mul_le_mul_of_nonneg_left (point W)
      (kk_weight_nonneg pm W))
    simp_rw [mul_add] at sum
    rw [sum_add_distrib,←sum_mul,kk_mass_sum,one_mul,kk_combine] at sum
    have decay := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) pos
    refine step.trans ((add_le_add sum le_rfl).trans ?_)
    change kkProb (p+r-p*r) H + e + _ ≤ _
    unfold e
    rw [pow_succ] at decay ⊢
    linarith


-- Use the maximum fractional threshold and run the cover argument
-- at a larger parameter. No assumption on the size of the ground set.
theorem prove_claim_1 : claim_1 := by
  refine ⟨4096,by norm_num,?_⟩
  intro Y fy de H h
  obtain ⟨q,hq,great⟩ := kk_greatest H h
  obtain ⟨t,bound,sz,lg⟩ := kk_rounds (widthBound H) (le_max_left _ _)
  let B := Real.logb 2 (widthBound H : ℝ)
  have qb : q ≤ q*B := le_mul_of_one_le_right hq.le lg
  by_cases large : 1 ≤ 64*(4*(2*q))
  · obtain ⟨pc,hpc⟩ := kk_plain H h
    refine ⟨pc,q,hpc,great,?_⟩
    change pc ≤ 4096*q*B
    linarith [hpc.1.2]
  obtain ⟨G,hg,sub,price⟩ := kk_expensive H h q (2*q) great (by linarith) (by linarith)
  have a : 0 ≤ 4*(2*q) := by positivity
  obtain ⟨r,hr,small,run⟩ := kk_round_bound (X:=Y) _ a (lt_of_not_ge large) (t+1)
  have success := run G (fun S hs => by
    have le := (hg S hs).trans bound
    have pos : 0 < (2:ℕ)^t := by positivity
    rw [pow_succ]
    omega)
  have hit : 1/2 ≤ kkProb r G := by
    linarith [show 0 ≤ (1/4:ℝ)^(t+1) by positivity]
  obtain ⟨pc,hpc,hi⟩ := kk_exists H h G sub r hr hit
  refine ⟨pc,q,hpc,great,?_⟩
  rw [Nat.cast_succ] at small
  change (t:ℝ)+1 ≤ 4*B at sz
  change pc ≤ 4096*q*B
  linarith [mul_le_mul_of_nonneg_right sz hq.le]

-- With a larger sampling rate in the last rounds, every expensive
-- fragment saves at least one factor of the multiplier d.
theorem kk_fast_step (H : Finset (Finset X)) (a d : ℝ) (L : ℕ)
    (ha : 0 ≤ a) (hd : 1 ≤ d) (hp : 64*(d*a) < 1) (hb : ∀ S ∈ H, S.card ≤ L) :
    kkCost a H ≤ (∑ W : Finset X, kkMass (64*(d*a)) W * kkCost a (kkNext H W L)) +
      (1/4:ℝ)^L/d := by
  have dp : 0 < d := by linarith
  have wt (W : Finset X) : 0 ≤ kkMass (64*(d*a)) W :=
    kk_weight_nonneg ⟨by positivity,hp.le⟩ W
  have debt : (∑ W : Finset X, ∑ T ∈ kkExpensive H W L, kkMass (64*(d*a)) W * a ^ T.card)
      ≤ (1/4:ℝ)^L/d := by
    apply (le_div_iff₀ dp).mpr
    refine le_trans ?_ (kk_frag_expense H (d*a) L (by positivity) hp hb (kk_mass_sum _))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro W _
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro T hT
    have ne : T.card ≠ 0 := by have := (mem_filter.mp hT).2; omega
    rw [mul_assoc,mul_pow,mul_comm (a ^ T.card)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hd ne) (by positivity)) (wt W)
  calc
    _ = ∑ W : Finset X, kkMass (64*(d*a)) W * kkCost a H :=
      by rw [← sum_mul,kk_mass_sum,one_mul]
    _ ≤ ∑ W : Finset X, kkMass (64*(d*a)) W *
          (kkCost a (kkNext H W L) + ∑ T ∈ kkExpensive H W L, a ^ T.card) :=
      sum_le_sum (fun W _ => mul_le_mul_of_nonneg_left (kk_cost_step H W a L ha) (wt W))
    _ ≤ _ := by
      simp_rw [mul_add,Finset.mul_sum]
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl debt

noncomputable def kkLoss (d : ℝ) (m b : ℕ) : ℝ :=
  ((1-(1/4:ℝ)^(min b m))/3)/d + ((1/4:ℝ)^m-(1/4:ℝ)^(max b m))/3

theorem kk_loss_change (d : ℝ) (m b : ℕ) :
    kkLoss d m (b+1) = kkLoss d m b + (1/4:ℝ)^(b+1) / (if b < m then d else 1) := by
  unfold kkLoss
  by_cases c : b < m
  · rw [min_eq_left c, min_eq_left c.le, max_eq_right c, max_eq_right c.le, ite_eq_left c, pow_succ]
    ring
  have e : m ≤ b := le_of_not_gt c
  rw [min_eq_right (by omega : m ≤ b+1), min_eq_right e, max_eq_left (by omega : m ≤ b+1),
    max_eq_left e, ite_eq_right c, pow_succ]
  ring

theorem kk_mixed (d : ℝ) (hd : 1 ≤ d) (m b : ℕ) (a : ℝ) (ha : 0 ≤ a) (hp : 64*(d*a) < 1) :
    ∃ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 ∧ r ≤ ((b:ℝ)+(min b m:ℕ)*d)*(64*a) ∧
      ∀ H : Finset (Finset X), (∀ S ∈ H, S.card < 2^b) →
        kkCost a H ≤ kkProb r H + kkLoss d m b := by
  induction b with
  | zero =>
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp,fun H e => by
      simpa [kkLoss] using kk_zero_edge a H (by simpa using e)⟩
  | succ b ih =>
    obtain ⟨r,hr,size,ind⟩ := ih
    let c : ℝ := if b < m then d else 1
    have clo : 1 ≤ c := by unfold c; split <;> first | exact hd | exact le_rfl
    have cup : c ≤ d := by unfold c; split <;> first | exact hd | exact le_rfl
    have cp : 0 < c := by linarith
    let p := 64*(c*a)
    have pn : 0 ≤ p := by unfold p; positivity
    have pt : p < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cup ha) (by norm_num)) hp
    have pm : p ∈ Set.Icc (0:ℝ) 1 := ⟨pn,pt.le⟩
    have pr : p+r-p*r ∈ Set.Icc (0:ℝ) 1 := by
      have u := mul_nonneg (sub_nonneg.mpr pm.2) hr.1
      have v := mul_nonneg (sub_nonneg.mpr pm.2) (sub_nonneg.mpr hr.2)
      constructor <;> nlinarith
    refine ⟨p+r-p*r,pr,?_,?_⟩
    · have h := mul_nonneg pn hr.1
      unfold p c at *
      by_cases t : b < m
      · rw [min_eq_left t.le] at size
        rw [min_eq_left (by omega : b+1 ≤ m), Nat.cast_succ, ite_eq_left t]
        rw [ite_eq_left t] at h
        linarith
      have u := le_of_not_gt t
      rw [min_eq_right u] at size
      rw [min_eq_right (by omega : m ≤ b+1), Nat.cast_succ, ite_eq_right t]
      rw [ite_eq_right t] at h
      linarith
    intro H bound
    let L := 2^(b+1)-1
    have pos : b+1 ≤ L := by unfold L; have := Nat.lt_two_pow_self (n:=b+1); omega
    have hb : ∀ S ∈ H, S.card ≤ L := fun S hs => Nat.le_sub_one_of_lt (bound S hs)
    have step := kk_fast_step H a c L ha clo pt hb
    have point (W : Finset X) : kkCost a (kkNext H W L) ≤
        (∑ U : Finset X, if kkHit H (W ∪ U) then kkMass r U else 0) + kkLoss d m b := by
      refine (ind _ ?_).trans (add_le_add ?_ le_rfl)
      · intro S hs
        have j := kk_next_size H W L S hs
        unfold L at j
        rw [pow_succ] at j
        omega
      · apply sum_le_sum
        intro U _
        by_cases w : kkHit (kkNext H W L) U
        · simp [w,kk_next_hit H W L U w]
        simp only [ite_eq_right w]
        split
        · exact kk_weight_nonneg hr _
        exact le_rfl
    have sum := sum_le_sum (s:=univ) (fun W _ => mul_le_mul_of_nonneg_left (point W)
      (kk_weight_nonneg pm W))
    simp_rw [mul_add] at sum
    rw [sum_add_distrib,←sum_mul,kk_mass_sum,one_mul,kk_combine] at sum
    have decay := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) pos
    refine step.trans ((add_le_add sum le_rfl).trans ?_)
    rw [kk_loss_change,add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right decay cp.le))

theorem kk_many (d : ℝ) (hd : 1 ≤ d) (m b : ℕ) (a : ℝ) (ha : 0 ≤ a) (hp : 64*(d*a) < 1) :
    ∃ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 ∧ r ≤ ((b:ℝ)+(m:ℝ)*d)*(64*a) ∧
      ∀ H : Finset (Finset X), (∀ S ∈ H, S.card < 2^b) →
        kkCost a H ≤ kkProb r H + 1/d + (1/4:ℝ)^m := by
  obtain ⟨r,hr,size,run⟩ := kk_mixed (X:=X) d hd m b a ha hp
  have dp : 0 < d := by linarith
  refine ⟨r,hr,size.trans ?_,?_⟩
  · gcongr
    exact min_le_right _ _
  intro H hb
  refine (run H hb).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ dp.le
    linarith [show 0 ≤ (1/4:ℝ)^(min b m) by positivity]
  linarith [show 0 ≤ (1/4:ℝ)^m by positivity,show 0 ≤ (1/4:ℝ)^(max b m) by positivity]

-- Double count incidences between successful samples in two fixed layers.
theorem kk_layer_hit (H : Finset (Finset X)) {k w : ℕ} (hkw : k ≤ w) :
    let K := powersetCard k (univ : Finset X)
    let A := powersetCard w (univ : Finset X)
    A.card * (K.filter (kkHit H)).card ≤ (A.filter (kkHit H)).card * K.card := by
  intro K A
  let B := A.filter (kkHit H)
  let V := K.filter (kkHit H)
  let f := (Fintype.card X - k).choose (w-k)
  have up (S : Finset X) (hs : S ∈ V) :
      (∑ T ∈ B, if S ⊆ T then 1 else 0) = f := by
    obtain ⟨hS,hit⟩ := mem_filter.mp hs
    have eq : B.filter (fun T => S ⊆ T) = A.filter (fun T => S ⊆ T) := by
      ext T
      simp only [B,mem_filter]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      rintro ⟨a,t⟩
      obtain ⟨U,u,v⟩ := hit
      exact ⟨⟨a,⟨U,u,v.trans t⟩⟩,t⟩
    have card := (mem_powersetCard.mp hS).2
    rw [← card_filter,eq]
    unfold A
    rw [card_filter_powersetCard_subset S univ w (subset_univ S) (by omega),card,card_univ]
  have dn (T : Finset X) (ht : T ∈ B) :
      (∑ S ∈ V, if S ⊆ T then 1 else 0) ≤ w.choose k := by
    have h := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    rw [← card_filter,← h,← card_powersetCard]
    apply card_le_card
    intro S hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨b,(mem_powersetCard.mp (mem_filter.mp a).1).2⟩
  have cnt : V.card * f ≤ B.card * w.choose k := by
    calc
      _ = ∑ S ∈ V, ∑ T ∈ B, if S ⊆ T then 1 else 0 := by
        rw [sum_congr rfl up,sum_const,smul_eq_mul]
      _ = ∑ T ∈ B, ∑ S ∈ V, if S ⊆ T then 1 else 0 := sum_comm
      _ ≤ ∑ _T ∈ B, w.choose k := sum_le_sum dn
      _ = _ := by rw [sum_const,smul_eq_mul]
  have ratio : A.card * w.choose k = K.card * f := by
    unfold A K f
    rw [card_powersetCard,card_powersetCard,card_univ,Nat.choose_mul hkw]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hkw)
  change A.card * V.card * _ ≤ B.card * _ * _
  calc
    _ = V.card * (A.card * w.choose k) := by ring
    _ = V.card * f * K.card := by rw [ratio]; ring
    _ ≤ B.card * w.choose k * K.card := Nat.mul_le_mul_right _ cnt
    _ = _ := by ring

theorem kk_coordinate_mass (r : ℝ) (x : X) :
    (∑ S : Finset X, if x ∈ S then kkMass r S else 0) = r := by
  have h := kk_mass_subsets r (univ.erase x)
  have hn : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  have eq : (univ.erase x).powerset = univ.filter (fun S : Finset X => x ∉ S) := by
    ext S; simp [subset_erase]
  rw [eq,card_erase_of_mem (mem_univ _),card_univ,
      show Fintype.card X - (Fintype.card X - 1) = 1 by omega,pow_one] at h
  have split := sum_filter_add_sum_filter_not (univ : Finset (Finset X))
    (fun S => x ∈ S) (kkMass r)
  rw [kk_mass_sum,h,sum_filter] at split
  linarith

theorem kk_sample_mean (r : ℝ) :
    (∑ S : Finset X, (S.card : ℝ) * kkMass r S) = r * Fintype.card X := by
  calc
    _ = ∑ S : Finset X, ∑ x : X, if x ∈ S then kkMass r S else 0 := by
      refine sum_congr rfl ?_
      intro S _
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    _ = ∑ x : X, ∑ S : Finset X, if x ∈ S then kkMass r S else 0 := sum_comm
    _ = _ := by simp [kk_coordinate_mass,mul_comm]

-- Use w+1 rather than w in the tail estimate to cover w=0 too.
theorem kk_upper_tail (r : ℝ) (w : ℕ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hmean : 2 * r * Fintype.card X ≤ w) :
    (∑ S : Finset X, if w < S.card then kkMass r S else 0) ≤ 1/2 := by
  have b := hr.1
  have c := sub_nonneg.mpr hr.2
  apply le_of_mul_le_mul_left _ (show 0 < (w:ℝ) + 1 by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ S : Finset X, (S.card : ℝ) * kkMass r S := by
      refine sum_le_sum fun S _ => ?_
      have pos : 0 ≤ kkMass r S := by unfold kkMass; positivity
      split
      · next h =>
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show w+1 ≤ S.card by omega)) pos
      rw [mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) pos
    _ = _ := kk_sample_mean r
    _ ≤ _ := by linarith

theorem kk_transfer_layer (H : Finset (Finset X)) (r : ℝ) (w k : ℕ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    let A := powersetCard w (univ : Finset X)
    let D := (A.card:ℝ)
    let B := ((A.filter (kkHit H)).card:ℝ)
    let K := powersetCard k (univ : Finset X)
    (∑ S ∈ K, D * (if kkHit H S then kkMass r S else 0)) ≤
      ∑ S ∈ K, (B * kkMass r S + (D-B) * (if w < S.card then kkMass r S else 0)) := by
  intro A D B K
  let m := r^k * (1-r)^(Fintype.card X - k)
  have b := hr.1
  have c := sub_nonneg.mpr hr.2
  have mp : 0 ≤ m := by unfold m; positivity
  by_cases h : k ≤ w
  · have g : D * ((K.filter (kkHit H)).card:ℝ) ≤ B * K.card := by
      unfold D B K
      exact_mod_cast kk_layer_hit H h
    have red (S : Finset X) (s : S ∈ K) : B * kkMass r S +
        (D-B) * (if w < S.card then kkMass r S else 0) = B * m := by
      rw [kkMass,(mem_powersetCard.mp s).2,ite_eq_right (not_lt.mpr h),mul_zero,add_zero]
    have eq : (∑ S ∈ K.filter (kkHit H), kkMass r S) = ((K.filter (kkHit H)).card:ℝ) * m := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro S s
      rw [kkMass,(mem_powersetCard.mp (mem_filter.mp s).1).2]
    rw [← Finset.mul_sum,← sum_filter,eq,sum_congr rfl red,sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right g mp]
  refine sum_le_sum fun S s => ?_
  have eq : w < S.card := by rw [(mem_powersetCard.mp s).2]; omega
  rw [ite_eq_left eq]
  have dp : 0 ≤ D := Nat.cast_nonneg _
  have sp : 0 ≤ kkMass r S := by unfold kkMass; positivity
  split
  · exact le_of_eq (by ring)
  rw [mul_zero]
  linarith [mul_nonneg dp sp]

theorem kk_transfer (H : Finset (Finset X)) (r : ℝ) (w : ℕ) (hw : w ≤ Fintype.card X)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hmean : 2 * r * Fintype.card X ≤ w)
    (ε : ℝ) (he : 0 < ε) (hi : 1-ε/2 ≤ kkProb r H) :
    let A := Finset.powersetCard w (Finset.univ : Finset X)
    (1-ε) * (A.card:ℝ) ≤ ((A.filter (kkHit H)).card:ℝ) := by
  intro A
  let D := (A.card:ℝ)
  let B := ((A.filter (kkHit H)).card:ℝ)
  have bound : D * kkProb r H ≤ B + (D-B) *
      ∑ S : Finset X, if w < S.card then kkMass r S else 0 := by
    have all : (∑ S : Finset X, D * (if kkHit H S then kkMass r S else 0)) ≤
        ∑ S : Finset X, (B * kkMass r S + (D-B) * (if w < S.card then kkMass r S else 0)) := by
      rw [← powerset_univ, sum_powerset, sum_powerset]
      exact sum_le_sum (fun k _ => kk_transfer_layer H r w k hr)
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      kk_mass_sum,mul_one] at all
    exact all
  have p : 0 < D := by
    unfold D A
    rw [card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_pos hw
  have le : B ≤ D := Nat.cast_le.mpr (card_filter_le _ _)
  have tail := mul_le_mul_of_nonneg_left (kk_upper_tail r w hr hmean) (sub_nonneg.mpr le)
  change (1-ε) * D ≤ B
  linarith [he,mul_le_mul_of_nonneg_left hi p.le]



theorem full_cost (H : Finset (Finset X)) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (notCheap : ¬ cheap H p) : 1 ≤ kkCost (4*p) H := by
  by_contra! w
  obtain ⟨C,cov,price⟩ := kk_cost_witness (4*p) H
  rw [price] at w
  have pp := hp.1
  have missing : ∅ ∉ C := by
    intro hem
    have e := Finset.single_le_sum (f := fun S : Finset X => (4*p)^S.card)
      (fun _ _ => by positivity) hem
    simpa using (e.trans_lt w)
  apply notCheap
  refine ⟨hp,C,cov,?_⟩
  have g : (4:ℝ) * (∑ S ∈ C, p ^ S.card) ≤ ∑ S ∈ C, (4*p)^S.card := by
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    have pos := card_pos.mpr (show S.Nonempty from nonempty_iff_ne_empty.mpr
      (fun e => missing (e ▸ hS)))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) pos.ne') (by positivity)
  linarith

-- Two sampling rates suffice. Use the larger one in only m rounds, where
-- m depends on the target error. Its contribution fits inside the logarithmic
-- budget once the rank bound is large enough.
theorem prove_claim_2 : claim_2 := by
  refine ⟨4096,by norm_num,?_⟩
  intro ε he
  let d := 1+4/ε
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have dp : 0 < d := by linarith
  have dsmall : 1/d ≤ ε/4 := by
    rw [div_le_iff₀ dp]
    unfold d
    field_simp
    linarith
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε/4 by positivity)
    (show (1/4:ℝ) < 1 by norm_num)
  refine ⟨(2:ℝ)^(((m:ℝ)+1)*d),?_⟩
  intro l hl hlg Y fy dy H p ne bd hp notCheap
  let B := Real.logb 2 l
  have lb : ((m:ℝ)+1)*d ≤ B := by
    have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hlg
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at a
  have md : 0 ≤ (m:ℝ)*d := by positivity
  have db : d ≤ B := by linarith
  have pp := hp.1
  let n := Fintype.card Y
  let rate := 4096*p*B
  by_cases large : 1 ≤ rate
  · have size : sampleSize n rate = n := by
      apply min_eq_left
      have e : (n:ℝ) ≤ ⌈rate*(n:ℝ)⌉₊ :=
        (le_mul_of_one_le_left (by positivity) large).trans (Nat.le_ceil _)
      exact_mod_cast e
    have hit : kkHit H univ := by
      obtain ⟨S,hs⟩ := ne
      exact ⟨S,hs,subset_univ _⟩
    have full : powersetCard n (univ : Finset Y) = {univ} := by
      simpa [n] using powersetCard_self (univ : Finset Y)
    dsimp only
    change (1-ε) * ((powersetCard (sampleSize n rate) (univ : Finset Y)).card:ℝ)
      ≤ (((powersetCard (sampleSize n rate) (univ : Finset Y)).filter (kkHit H)).card:ℝ)
    rw [size,full]
    have f : ({univ} : Finset (Finset Y)).filter (kkHit H) = {univ} :=
      filter_true_of_mem (by intro W hw; rw [mem_singleton.mp hw]; exact hit)
    rw [f,card_singleton]
    norm_num
    linarith
  have limit : 64 * (d*(4*p)) < 1 := by
    have e := mul_le_mul_of_nonneg_right db pp
    unfold rate at large
    nlinarith [mul_nonneg dp.le pp]
  obtain ⟨t,ht,len,_⟩ := kk_rounds ⌊l⌋₊ (Nat.le_floor (by norm_num; linarith))
  have plen : (t:ℝ)+1 ≤ 4*B := by
    have p2 : 2 ≤ ⌊l⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact len.trans (mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < ⌊l⌋₊))
        (Nat.floor_le (by linarith))) (by norm_num))
  obtain ⟨r,hr,cap,good⟩ := kk_many (X:=Y) d hd m (t+1) (4*p) (by positivity) limit
  have prob := good H (by
    intro S hS
    have q := (Nat.le_floor (bd S hS)).trans ht
    have pos : 0 < (2:ℕ)^t := by positivity
    rw [pow_succ]
    omega)
  have ok : 1-ε/2 ≤ kkProb r H := by linarith [full_cost H p hp notCheap]
  have tight : 2*r ≤ rate := by
    rw [Nat.cast_succ] at cap
    have bcap : (t:ℝ)+1 + m*d ≤ 5*B := by linarith
    have bp : 0 ≤ B := by linarith
    unfold rate
    linarith [mul_le_mul_of_nonneg_right bcap pp,mul_nonneg bp pp]
  have mean : 2*r*n ≤ (sampleSize n rate:ℝ) := by
    have e : rate*(n:ℝ) ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) (le_of_not_ge large)
    rw [sampleSize,Nat.cast_min]
    exact (mul_le_mul_of_nonneg_right tight (Nat.cast_nonneg _)).trans
      (le_min e (Nat.le_ceil _))
  exact kk_transfer H r (sampleSize n rate) (min_le_left _ _) hr mean ε he ok

end Audit.A11121
