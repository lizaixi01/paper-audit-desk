import Mathlib
import Audit.A7928

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11124

-- Encode permutations by their graphs. Complementary random subsets
-- force agreement of the selected cores. Derangements eliminate the
-- residual family. This argument does not use the quoted Theorem 27.
open Finset
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def kkMass (p : ℝ) (W : Finset X) : ℝ :=
  p ^ W.card * (1-p) ^ (Fintype.card X - W.card)

def kkHit (H : Finset (Finset X)) (W : Finset X) : Prop :=
  ∃ S ∈ H, S ⊆ W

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
      simp only [Finset.mem_sdiff,Finset.mem_union]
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



-- Choose a subset maximizing the size of its link times r to its size.
-- The residual sets are counted with multiplicity using their original indices.
def lvWitness {X ι : Type} [DecidableEq X]
    (F : ι → Finset X) (J : Finset ι) (k : ℕ) (r : ℝ)
    (S : Finset X) (A : Finset ι) : Prop :=
  S.card ≤ k ∧ A.Nonempty ∧ (∀ i ∈ A, i ∈ J ∧ S ⊆ F i) ∧
    ∀ U : Finset X, ((A.filter fun i => U ⊆ F i \ S).card : ℝ) ≤
      A.card * (1/r)^U.card

theorem lvMaximum {X ι : Type} [Fintype X] [DecidableEq X]
    (F : ι → Finset X) (J : Finset ι) (k : ℕ) (r : ℝ)
    (hr : 0 < r) (hj : 0 < J.card)
    (small : ∀ S : Finset X, (J.card:ℝ) ≤ ((J.filter fun i => S ⊆ F i).card:ℝ)*r^S.card →
      S.card ≤ k) :
    ∃ S A, lvWitness F J k r S A := by
  let link := fun S : Finset X => J.filter (fun i => S ⊆ F i)
  obtain ⟨S,_,mx⟩ := Finset.exists_max_image (univ : Finset (Finset X))
    (fun T => ((link T).card : ℝ) * r ^ T.card) univ_nonempty
  have base : (J.card:ℝ) ≤ (link S).card * r^S.card := by
    simpa [link] using mx ∅ (mem_univ _)
  have ne : (link S).Nonempty := by
    apply card_pos.mp
    by_contra! bad
    rw [show (link S).card = 0 by omega, Nat.cast_zero,zero_mul] at base
    exact (show (0:ℝ) < J.card by exact_mod_cast hj).not_ge base
  refine ⟨S,link S,small S base,ne,fun i hi => mem_filter.mp hi,?_⟩
  intro U
  let B := (link S).filter fun i => U ⊆ F i \ S
  by_cases b : B.Nonempty
  · obtain ⟨i,hi⟩ := b
    have su := (mem_filter.mp hi).2
    have dis : Disjoint S U :=
      disjoint_left.mpr fun _ hs hu => (mem_sdiff.mp (su hu)).2 hs
    have sub : B ⊆ link (S ∪ U) := by
      intro j hj'
      obtain ⟨jS,jU⟩ := mem_filter.mp hj'
      obtain ⟨a,d⟩ := mem_filter.mp jS
      exact mem_filter.mpr ⟨a,union_subset d (jU.trans sdiff_subset)⟩
    have h := mx (S ∪ U) (mem_univ _)
    rw [card_union_of_disjoint dis,pow_add,mul_comm (r^S.card),← mul_assoc] at h
    have z := (mul_le_mul_iff_of_pos_right (show 0 < r^S.card from pow_pos hr _)).mp h
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    apply (le_div_iff₀ (pow_pos hr _)).mpr
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
      (pow_pos hr _).le) z
  change (B.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp b,card_empty,Nat.cast_zero]
  positivity

def lvRemain {X ι : Type} [DecidableEq X]
    (F : ι → Finset X) (A : Finset ι) (S T : Finset X) : Finset (Finset X) :=
  (A.filter (fun i => Disjoint (F i \ S) T)).image (fun i => F i \ S)

-- Adding the singleton sets of T to a cover accounts for every discarded index.
theorem lvReserve {X ι : Type} [Fintype X] [DecidableEq X]
    {F : ι → Finset X} {J A : Finset ι} {S : Finset X} {k : ℕ} {r : ℝ}
    (w : lvWitness F J k r S A) (hr : 0 < r) (kr : 8*(k:ℝ) ≤ r)
    (T : Finset X) (t : T.card ≤ k) :
    7/8 ≤ kkCost (1/r) (lvRemain F A S T) := by
  obtain ⟨C,cov,price⟩ := kk_cost_witness (1/r) (lvRemain F A S T)
  let D := T.image (fun x => ({x} : Finset X))
  let links := fun U : Finset X => A.filter (fun i => U ⊆ F i \ S)
  have sub : A ⊆ (C ∪ D).biUnion links := by
    intro i hi
    by_cases d : Disjoint (F i \ S) T
    · have h : F i \ S ∈ lvRemain F A S T :=
        mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,d⟩,rfl⟩
      obtain ⟨U,hu,e⟩ := cov (F i \ S) h
      exact mem_biUnion.mpr ⟨U,mem_union_left _ hu,mem_filter.mpr ⟨hi,e⟩⟩
    · obtain ⟨x,hx,xt⟩ := Finset.not_disjoint_iff.mp d
      have xd : ({x} : Finset X) ∈ D := mem_image.mpr ⟨x,xt,rfl⟩
      exact mem_biUnion.mpr ⟨{x},mem_union_right _ xd,mem_filter.mpr ⟨hi,singleton_subset_iff.mpr hx⟩⟩
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr w.2.1
  have unit : (1:ℝ) ≤ ∑ U ∈ C ∪ D, (1/r)^U.card := by
    apply (mul_le_mul_iff_of_pos_left ap).mp
    rw [mul_one, mul_sum]
    have cnt : A.card ≤ ∑ U ∈ C ∪ D, (links U).card :=
      (card_le_card sub).trans Finset.card_biUnion_le
    have cnt' : (A.card:ℝ) ≤ ∑ U ∈ C ∪ D, ((links U).card:ℝ) := by exact_mod_cast cnt
    exact cnt'.trans (sum_le_sum fun U _ => w.2.2.2 U)
  have bd : (∑ U ∈ D, (1/r)^U.card) ≤ 1/8 := by
    unfold D
    rw [Finset.sum_image (Finset.singleton_injective.injOn)]
    simp only [card_singleton,pow_one,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    apply (div_le_iff₀ hr).mpr
    have p : (T.card:ℝ) ≤ k := by exact_mod_cast t
    linarith
  have e : (∑ U ∈ C ∪ D, (1/r)^U.card) ≤
      (∑ U ∈ C, (1/r)^U.card) + ∑ U ∈ D, (1/r)^U.card := by
    have q : 0 ≤ ∑ U ∈ C ∩ D, (1/r)^U.card := sum_nonneg (fun _ _ => by positivity)
    exact le_trans (le_add_of_nonneg_right q) (le_of_eq sum_union_inter)
  rw [price]
  linarith

theorem lvCore {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι]
    (F : ι → Finset X) (I : Finset ι) {k n : ℕ} {r : ℝ}
    (hr : 1 ≤ r) (kr : 8*(k:ℝ) ≤ r)
    (bounded : ∀ i ∈ I, (F i).card ≤ n)
    (meet : ∀ i ∈ I, ∀ j ∈ I, k ≤ (F i ∩ F j).card)
    (small : ∀ J : Finset ι, J ⊆ I → (n-k).factorial ≤ 4*J.card →
       ∀ S : Finset X, (J.card:ℝ) ≤ ((J.filter fun i => S ⊆ F i).card:ℝ)*r^S.card → S.card ≤ k)
    (large : (n-k).factorial ≤ I.card)
    (find : ∀ G H : Finset (Finset X), (∀ E ∈ G, E.card ≤ n) → (∀ E ∈ H, E.card ≤ n) →
      7/8 ≤ kkCost (1/r) G → 7/8 ≤ kkCost (1/r) H →
      ∃ A ∈ G, ∃ B ∈ H, Disjoint A B) :
    ∃ S : Finset X, S.card = k ∧ (∃ i ∈ I, S ⊆ F i) ∧
      4 * (I.filter fun i => ¬ S ⊆ F i).card < (n-k).factorial := by
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have bound (J : Finset ι) (j : J ⊆ I) (S T : Finset X) (A : Finset ι)
      (u : lvWitness F J k r S A) : ∀ E ∈ lvRemain F A S T, E.card ≤ n := by
    intro E hE
    obtain ⟨i,h,rfl⟩ := mem_image.mp hE
    exact (card_le_card sdiff_subset).trans (bounded i (j (u.2.2.1 i (mem_filter.mp h).1).1))
  -- Trim both families away from the other core. Disjoint residual edges then
  -- force all their common points into the intersection of the two cores.
  have cross (J K : Finset ι) (j : J ⊆ I) (l : K ⊆ I) (S T : Finset X) (A B : Finset ι)
      (u : lvWitness F J k r S A) (v : lvWitness F K k r T B) :
      k ≤ (S ∩ T).card := by
    obtain ⟨a,ha,b,hb,d⟩ := find (lvRemain F A S T) (lvRemain F B T S)
      (bound J j S T A u) (bound K l T S B v) (lvReserve u rp kr T v.1) (lvReserve v rp kr S u.1)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨ai,di⟩ := mem_filter.mp hi
    obtain ⟨bz,dz⟩ := mem_filter.mp hz
    apply (meet i (j (u.2.2.1 i ai).1) z (l (v.2.2.1 z bz).1)).trans
    apply card_le_card
    intro x hx
    obtain ⟨xi,xz⟩ := mem_inter.mp hx
    by_cases hs : x ∈ S
    · by_cases ht : x ∈ T
      · exact mem_inter.mpr ⟨hs,ht⟩
      exact (disjoint_left.mp dz (mem_sdiff.mpr ⟨xz,ht⟩) hs).elim
    by_cases ht : x ∈ T
    · exact (disjoint_left.mp di (mem_sdiff.mpr ⟨xi,hs⟩) ht).elim
    exact (disjoint_left.mp d (mem_sdiff.mpr ⟨xi,hs⟩) (mem_sdiff.mpr ⟨xz,ht⟩)).elim
  have reflI : I ⊆ I := Finset.Subset.refl _
  have pos := Nat.factorial_pos (n-k)
  obtain ⟨S,A,u⟩ := lvMaximum F I k r rp (pos.trans_le large) (small I reflI (by omega))
  have eq : S.card = k := le_antisymm u.1 (by simpa using cross I I reflI reflI S S A A u u)
  obtain ⟨i,hi⟩ := u.2.1
  refine ⟨S,eq,⟨i,u.2.2.1 i hi⟩,?_⟩
  -- A large exceptional subfamily would have a core containing S.
  let J := I.filter (fun i => ¬ S ⊆ F i)
  change 4 * J.card < (n-k).factorial
  by_contra! big
  have sub : J ⊆ I := filter_subset _ _
  obtain ⟨T,B,v⟩ := lvMaximum F J k r rp (by omega) (small J sub big)
  have cap := cross I J reflI sub S T A B u v
  have se : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (eq.le.trans cap)
  have st : S ⊆ T := by
    calc
      S = S ∩ T := se.symm
      _ ⊆ T := inter_subset_right
  obtain ⟨z,hz⟩ := v.2.1
  obtain ⟨zj,zt⟩ := v.2.2.1 z hz
  exact (mem_filter.mp zj).2 (st.trans zt)

open Audit.A7928 Finset Filter
open scoped Classical

def permGraph {n : ℕ} (π : PermN n) : Finset (Fin n × Fin n) :=
  univ.image (fun i => (i,π i))

def containsS {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (PermN n) :=
  univ.filter (fun π => S ⊆ permGraph π)

-- Each prescribed point is determined by its first coordinate.
theorem lvPairMem {n : ℕ} (τ : PermN n) (i j : Fin n) :
    (i,j) ∈ permGraph τ ↔ τ i = j := by
  simp [permGraph]

theorem lvFirstCard {n : ℕ} {S : Finset (Fin n × Fin n)} {τ : PermN n}
    (sub : S ⊆ permGraph τ) : (S.image Prod.fst).card = S.card := by
  apply card_image_iff.mpr
  rintro ⟨i,j⟩ h ⟨a,b⟩ h' e
  change i = a at e
  subst a
  rw [← (lvPairMem τ i j).mp (sub h),← (lvPairMem τ i b).mp (sub h')]

theorem lvPrescribed {n : ℕ} {S : Finset (Fin n × Fin n)} {τ : PermN n}
    (sub : S ⊆ permGraph τ) (π : PermN n) :
    S ⊆ permGraph π ↔ ∀ i ∈ S.image Prod.fst, π i = τ i := by
  constructor
  · intro h i hi
    obtain ⟨⟨j,k⟩,hs,e⟩ := mem_image.mp hi
    change j = i at e
    subst j
    exact ((lvPairMem π i k).mp (h hs)).trans ((lvPairMem τ i k).mp (sub hs)).symm
  rintro h ⟨i,j⟩ hs
  exact (lvPairMem π i j).mpr ((h i (mem_image_of_mem Prod.fst hs)).trans
    ((lvPairMem τ i j).mp (sub hs)))

-- Compose a permutation of the unprescribed positions with one completion.
def lvFill {n : ℕ} (U : Finset (Fin n)) (τ : PermN n)
    (f : Equiv.Perm ↥(Uᶜ)) : PermN n :=
  τ * Equiv.Perm.ofSubtype (p := (· ∈ Uᶜ)) f

theorem lvFillInj {n : ℕ} (U : Finset (Fin n)) (τ : PermN n) :
    Function.Injective (lvFill U τ) := by
  intro f g eq
  unfold lvFill at eq
  exact Equiv.Perm.ofSubtype_injective (mul_left_cancel eq)

theorem lvFillFix {n : ℕ} (U : Finset (Fin n)) (τ : PermN n)
    (f : Equiv.Perm ↥(Uᶜ)) (i : Fin n) (hi : i ∈ U) :
    lvFill U τ f i = τ i := by
  rw [lvFill,Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_not_mem f (by simpa using hi)]

theorem lvAllFill {n : ℕ} {S : Finset (Fin n × Fin n)} {τ : PermN n}
    (sub : S ⊆ permGraph τ) :
    containsS S = univ.image (lvFill (S.image Prod.fst) τ) := by
  let U := S.image Prod.fst
  ext π
  simp only [containsS,mem_filter,mem_univ,true_and,mem_image]
  rw [lvPrescribed sub π]
  constructor
  · intro h
    have e : τ⁻¹ * π ∈ (Equiv.Perm.ofSubtype (p := (· ∈ Uᶜ))).range := by
      apply Equiv.Perm.mem_range_ofSubtype_iff.mpr
      intro i hi
      apply mem_compl.mpr
      intro hU
      apply Equiv.Perm.mem_support.mp hi
      simp [Equiv.Perm.mul_apply,h i hU]
    obtain ⟨f,hf⟩ := e
    exact ⟨f,by unfold lvFill; rw [hf,mul_inv_cancel_left]⟩
  rintro ⟨f,rfl⟩
  exact lvFillFix _ _ _

theorem lvContains {n : ℕ} {S : Finset (Fin n × Fin n)} {τ : PermN n}
    (sub : S ⊆ permGraph τ) : (containsS S).card = (n-S.card).factorial := by
  rw [lvAllFill sub,card_image_of_injective _ (lvFillInj _ _),card_univ,
    Fintype.card_perm,Fintype.card_coe,card_compl,Fintype.card_fin,lvFirstCard sub]

theorem lvDerangeBound (r : ℕ) (h : 2 ≤ r) :
    r.factorial ≤ 3 * numDerangements r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h₂ : r = 2
    · subst r; decide
    by_cases h₃ : r = 3
    · subst r; decide
    obtain ⟨m,rfl⟩ : ∃ m, r = m+2 := ⟨r-2,by omega⟩
    have a := ih m (by omega) (by omega)
    have b := ih (m+1) (by omega) (by omega)
    rw [numDerangements_add_two]
    calc
      (m+2).factorial = (m+1)*(m.factorial+(m+1).factorial) := by
        rw [Nat.factorial_succ,Nat.factorial_succ]
        ring
      _ ≤ (m+1)*(3*numDerangements m + 3*numDerangements (m+1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add a b)
      _ = _ := by ring

-- Complete the restriction of an arbitrary permutation to the positions
-- whose images are also unprescribed.
theorem lvPartial {n : ℕ} (U : Finset (Fin n)) (g : PermN n) :
    ∃ ρ : Equiv.Perm ↥(Uᶜ), ∀ i : ↥(Uᶜ), g i ∈ Uᶜ → (ρ i).val = g i := by
  let T := {i : ↥(Uᶜ) // g i ∈ Uᶜ}
  let a : T → ↥(Uᶜ) := fun i => i.val
  let b : T → ↥(Uᶜ) := fun i => ⟨g i.val,i.property⟩
  have inj : Function.Injective b := by
    intro i j e
    exact Subtype.ext (Subtype.ext (g.injective (congrArg Subtype.val e)))
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair a b Subtype.val_injective inj
  exact ⟨ρ,fun i hi => congrArg Subtype.val (hρ ⟨i,hi⟩)⟩

theorem lvAvoid {n : ℕ} {S : Finset (Fin n × Fin n)} {τ : PermN n}
    (sub : S ⊆ permGraph τ) (size : 2 ≤ n-S.card) (σ : PermN n)
    (miss : ¬ S ⊆ permGraph σ) :
    (n-S.card).factorial ≤ 3 * ((containsS S).filter (fun π =>
      (univ.filter (fun i => π i = σ i)).card < S.card)).card := by
  let U := S.image Prod.fst
  let V := ↥(Uᶜ)
  let g := τ⁻¹ * σ
  obtain ⟨ρ,hρ⟩ := lvPartial U g
  let f : derangements V → PermN n := fun δ => lvFill U τ (ρ * δ.val)
  have inj : Function.Injective f := by
    intro δ δ' h
    exact Subtype.ext (mul_left_cancel (lvFillInj U τ h))
  have avoid (δ : derangements V) (i : ↥(Uᶜ)) : f δ i ≠ σ i := by
    intro e
    have eq : (ρ (δ.val i)).val = g i := by
      apply τ.injective
      unfold g
      simp [Equiv.Perm.mul_apply]
      simpa only [f,lvFill,Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_coe] using e
    have mem : g i ∈ Uᶜ := eq ▸ (ρ (δ.val i)).property
    exact δ.property i (ρ.injective (Subtype.ext (eq.trans (hρ i mem).symm)))
  have meet (δ : derangements V) :
      (univ.filter (fun i => f δ i = σ i)).card < S.card := by
    rw [← lvFirstCard sub]
    apply card_lt_card
    apply ssubset_def.mpr
    constructor
    · intro i hi
      by_contra hn
      exact avoid δ ⟨i,mem_compl.mpr hn⟩ (mem_filter.mp hi).2
    intro h
    apply miss
    apply (lvPrescribed sub σ).mpr
    intro i hi
    exact (mem_filter.mp (h hi)).2.symm.trans (lvFillFix U τ _ i hi)
  have cv : Fintype.card V = n-S.card := by
    unfold V U
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,lvFirstCard sub]
  apply le_trans (lvDerangeBound _ size)
  apply Nat.mul_le_mul_left
  rw [← cv,← card_derangements_eq_numDerangements,← card_univ]
  apply card_le_card_of_injOn f _ inj.injOn
  intro δ _
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (lvPrescribed sub _).mpr (lvFillFix U τ _ )⟩,meet δ⟩

open Filter Finset
open scoped Classical

-- The first ceil((s-k)/2) factors in the descending product each exceed
-- four times r^(k+2). These factors already cover the whole exponent s.
theorem lvFactorialBound {n k s : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (small : 8 * r^(k+2) < ((n-k : ℕ):ℝ)) (ks : k < s) (sn : s ≤ n) :
    4 * ((n-s).factorial:ℝ) * r^s < ((n-k).factorial:ℝ) := by
  let a := (s-k+1)/2
  have ap : 1 ≤ a := by unfold a; omega
  have an : a ≤ n-k := by unfold a; omega
  have ex : s ≤ (k+2)*a := by
    have k₁ : k ≤ k*a := by simpa using Nat.mul_le_mul_left k ap
    have k₂ : s ≤ k + 2*a := by unfold a; omega
    rw [add_mul]
    omega
  have twice : n-k ≤ 2 * ((n-k)+1-a) := by unfold a; omega
  have lower : 4 * r^(k+2) < (((n-k)+1-a : ℕ):ℝ) := by
    have h : ((n-k:ℕ):ℝ) ≤ 2 * (((n-k)+1-a:ℕ):ℝ) := by exact_mod_cast twice
    linarith
  have pos : 0 < r := by linarith
  have big : 4 * r^s < ((n-k).descFactorial a:ℝ) := by
    calc
      _ ≤ (4:ℝ)^a * r^((k+2)*a) := by
        have e : (4:ℝ) ≤ 4^a := by
          simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ap
        exact mul_le_mul e (pow_le_pow_right₀ hr ex) (by positivity) (by positivity)
      _ = (4 * r^(k+2))^a := by rw [mul_pow,pow_mul]
      _ < (((n-k)+1-a:ℕ):ℝ)^a := pow_lt_pow_left₀ lower (by positivity) (by omega)
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial (n-k) a
  have mp : 0 < ((n-s).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc
    _ = ((n-s).factorial:ℝ) * (4 * r^s) := by ring
    _ < ((n-s).factorial:ℝ) * ((n-k).descFactorial a:ℝ) :=
      mul_lt_mul_of_pos_left big mp
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((n-k).descFactorial a)
        (Nat.factorial_le (show n-s ≤ n-k-a by unfold a; omega))
      rw [Nat.factorial_mul_descFactorial an] at h
      exact_mod_cast h

theorem lvAsymp (k : ℕ) : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ k+2 ≤ n ∧
    ∃ r : ℝ, 1 ≤ r ∧ 8*(k:ℝ) ≤ r ∧ 1024 * Real.logb 2 (n:ℝ) ≤ r ∧
      ∀ s : ℕ, k < s → s ≤ n →
        4 * ((n-s).factorial:ℝ) * r^s < ((n-k).factorial:ℝ) := by
  have grow : Tendsto (fun n : ℕ => 1024 * Real.logb 2 (n:ℝ)) atTop atTop :=
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have small := ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := k+2)).const_mul_left
      (1024^(k+2))).def (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [eventually_ge_atTop (2*k+2), grow.eventually_ge_atTop 1,
    grow.eventually_ge_atTop (8*k), tendsto_natCast_atTop_atTop.eventually small]
    with n hn hp h8 h
  refine ⟨by omega,by omega,_,hp,h8,le_rfl,fun s ks sn => lvFactorialBound hp ?_ ks sn⟩
  simp only [Real.norm_eq_abs,id_eq, Nat.abs_cast] at h
  have ub := (le_abs_self _).trans h
  have hk : 2*(k:ℝ) < n := by exact_mod_cast (show 2*k < n by omega)
  rw [mul_pow,Nat.cast_sub (by omega : k ≤ n)]
  linarith



theorem lvMono {Y : Type} [Fintype Y] [DecidableEq Y] (H : Finset (Finset Y))
    (p : ℝ) (hn : 0 ≤ p) (hb : p ≤ 1/2) : kkProb p H ≤ kkProb (1/2) H := by
  let r := (1/2-p)/(1-p)
  have pos : 0 < 1-p := by linarith
  have rr : r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) pos.le, (div_le_iff₀ pos).mpr (by linarith)⟩
  have eq : p+r-p*r = 1/2 := by unfold r; field_simp; ring
  conv_rhs => rw [← eq,← kk_combine]
  unfold kkProb
  apply sum_le_sum
  intro W _
  have nonneg := kk_weight_nonneg (X:=Y) (r:=p) ⟨hn,by linarith⟩ W
  by_cases h : kkHit H W
  · have hit (U : Finset Y) : kkHit H (W ∪ U) := by
      obtain ⟨A,ha,sub⟩ := h
      exact ⟨A,ha,sub.trans subset_union_left⟩
    simp only [h,hit,ite_true,kk_mass_sum,mul_one,le_refl]
  rw [ite_eq_right h]
  apply mul_nonneg nonneg
  apply sum_nonneg
  intro U _
  split
  · exact kk_weight_nonneg rr _
  exact le_rfl

theorem lvHit {Y : Type} [Fintype Y] [DecidableEq Y] (H : Finset (Finset Y))
    {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 1 ≤ r)
    (hl : 1024 * Real.logb 2 (n:ℝ) ≤ r)
    (width : ∀ S ∈ H, S.card ≤ n) (cost : 7/8 ≤ kkCost (1/r) H) :
    1/2 < kkProb (1/2) H := by
  obtain ⟨t,ht,ts,lg⟩ := kk_rounds n hn
  have pos : 0 < r := by linarith
  have hp : 64*(1/r) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ pos]; linarith
  obtain ⟨p,np,cap,run⟩ :=
    kk_round_bound (X:=Y) (1/r) (by positivity) hp (t+1)
  have h := run H (by
    intro S hs
    have m := (width _ hs).trans ht
    rw [pow_succ]
    omega)
  have le : p ≤ 1/2 := by
    apply cap.trans
    rw [Nat.cast_succ,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ pos]
    linarith
  refine lt_of_lt_of_le ?_ (lvMono H p np.1 le)
  linarith [show 0 ≤ (1/4:ℝ)^(t+1) by positivity]

theorem lvDisjoint {Y : Type} [Fintype Y] [DecidableEq Y]
    (G H : Finset (Finset Y))
    (a : 1/2 < kkProb (1/2) G) (b : 1/2 < kkProb (1/2) H) :
    ∃ A ∈ G, ∃ B ∈ H, Disjoint A B := by
  by_contra! bad
  let f := fun W : Finset Y => if kkHit H W then kkMass (1/2) W else 0
  let e : Equiv.Perm (Finset Y) := ⟨compl,compl,compl_compl,compl_compl⟩
  have rev : kkProb (1/2) H = ∑ W : Finset Y, f (Wᶜ) := (Equiv.sum_comp e f).symm
  have weight (W : Finset Y) : kkMass (1/2) Wᶜ = kkMass (1/2) W := by
    simp only [kkMass,show (1:ℝ)-1/2=1/2 by norm_num, ← pow_add,
      Nat.add_sub_of_le (card_le_univ _)]
  have joint : kkProb (1/2) G + kkProb (1/2) H ≤ 1 := by
    rw [rev,kkProb,← sum_add_distrib]
    conv_rhs => rw [← kk_mass_sum (X:=Y) (1/2)]
    apply sum_le_sum
    intro W _
    have nn := kk_weight_nonneg (r:=1/2) (by constructor <;> norm_num) W
    unfold f
    rw [weight]
    split
    · next hit =>
      have nh : ¬ kkHit H Wᶜ := by
        rintro ⟨B,hB,sub⟩
        obtain ⟨A,hA,s⟩ := hit
        exact bad A hA B hB (Disjoint.mono s sub disjoint_compl_right)
      simp [nh]
    split <;> rw [zero_add]
    exact nn
  linarith


theorem lvCoset {n k : ℕ} (S : Finset (Fin n × Fin n)) (τ : PermN n)
    (sub : S ⊆ permGraph τ) (sz : S.card = k) : isCoset k (containsS S) := by
  let U := S.image Prod.fst
  let e : Fin k ≃ ↥U := (Finset.equivFinOfCardEq ((lvFirstCard sub).trans sz)).symm
  let f : TupleN n k := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  refine ⟨(f,f.trans τ.toEmbedding),?_⟩
  intro π
  simp only [containsS,mem_filter,mem_univ,true_and,lvPrescribed sub]
  constructor
  · intro fixed i
    exact fixed (e i).val (e i).property
  intro fixed i hi
  obtain ⟨j,hj⟩ := e.surjective (⟨i,hi⟩ : ↥U)
  have w : π (e j).val = τ (e j).val := fixed j
  rwa [hj] at w

theorem lvExact {n k : ℕ} (I : Finset (PermN n)) (h : isCoset k I) :
    I.card = (n-k).factorial := by
  obtain ⟨⟨f,g⟩,eq⟩ := h
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  let S := univ.image fun i => (f i,g i)
  have sub : S ⊆ permGraph τ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (lvPairMem _ _ _).mpr (hτ i)
  have sz : S.card = k := by
    unfold S
    rw [card_image_of_injective _ (show Function.Injective
      (fun i => (f i,g i)) from fun _ _ e => f.injective (congrArg Prod.fst e)),
      card_univ,Fintype.card_fin]
  have idn : I = containsS S := by
    ext π
    rw [eq,containsS,mem_filter]
    simp only [mem_univ,true_and]
    constructor
    · intro fixed x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (lvPairMem _ _ _).mpr (fixed i)
    intro hs i
    exact (lvPairMem _ _ _).mp (hs (mem_image_of_mem _ (mem_univ i)))
  rw [idn,lvContains sub,sz]

theorem lvCard {n : ℕ} (π : PermN n) : (permGraph π).card = n := by
  rw [permGraph,card_image_of_injective _ (show Function.Injective
    (fun i => (i,π i)) from fun _ _ e => congrArg Prod.fst e),card_univ,Fintype.card_fin]

theorem lvMeet {n : ℕ} (π σ : PermN n) :
    (permGraph π ∩ permGraph σ).card = (univ.filter fun i => π i = σ i).card := by
  rw [← lvFirstCard (τ:=π) (inter_subset_left : permGraph π ∩ permGraph σ ⊆ _)]
  congr 1
  ext i
  simp [Prod.exists,lvPairMem]
  exact eq_comm


theorem lvBounds {k n : ℕ} (hn : 2 ≤ n) (kn : k+2 ≤ n) (r : ℝ)
    (hr : 1 ≤ r) (kr : 8*(k:ℝ) ≤ r) (lr : 1024 * Real.logb 2 (n:ℝ) ≤ r)
    (fac : ∀ s : ℕ, k < s → s ≤ n →
      4 * ((n-s).factorial:ℝ) * r^s < ((n-k).factorial:ℝ))
    (I : Finset (PermN n)) (meet : agrees k I) (big : (n-k).factorial ≤ I.card) :
    isCoset k I := by
  have small (J : Finset (PermN n)) (_ : J ⊆ I) (large : (n-k).factorial ≤ 4*J.card)
      (S : Finset (Fin n × Fin n))
      (e : (J.card:ℝ) ≤ ((J.filter fun i => S ⊆ permGraph i).card:ℝ)*r^S.card) :
      S.card ≤ k := by
    by_contra! gt
    let A := J.filter fun i => S ⊆ permGraph i
    have ne : 0 < A.card := by
      by_contra! no
      change (J.card:ℝ) ≤ (A.card:ℝ)*r^S.card at e
      rw [show A.card = 0 by omega,Nat.cast_zero,zero_mul] at e
      have j : J.card ≤ 0 := by exact_mod_cast e
      have := Nat.factorial_pos (n-k)
      omega
    obtain ⟨τ,mem⟩ := card_pos.mp ne
    have sub := (mem_filter.mp mem).2
    have ub : A ⊆ containsS S := by
      intro π h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have v := card_le_card ub
    rw [lvContains sub] at v
    have sn := card_le_card sub
    rw [lvCard] at sn
    have p : 0 ≤ r := by linarith
    have w : (J.card:ℝ) ≤ ((n-S.card).factorial:ℝ)*r^S.card :=
      e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast v) (by positivity))
    have y : ((n-k).factorial:ℝ) ≤ 4*J.card := by exact_mod_cast large
    linarith [fac S.card gt sn]
  have ov (π) (a : π ∈ I) (σ) (b : σ ∈ I) :
      k ≤ (permGraph π ∩ permGraph σ).card := by
    rw [lvMeet]
    exact meet _ a _ b
  obtain ⟨S,sz,⟨τ,_,sub⟩,few⟩ := lvCore permGraph I hr kr
    (fun π _ => (lvCard π).le) ov small big
    (fun G H g h u v => lvDisjoint G H (lvHit G hn hr lr g u) (lvHit H hn hr lr h v))
  have count := lvContains sub
  rw [sz] at count
  let J := I.filter fun π => S ⊆ permGraph π
  have j : J ⊆ containsS S := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have all : I ⊆ containsS S := by
    intro σ mem
    rw [containsS,mem_filter]
    refine ⟨mem_univ _,?_⟩
    by_contra miss
    have less := lvAvoid sub (by omega) σ miss
    let D := (containsS S).filter fun π => (univ.filter (fun i => π i = σ i)).card < S.card
    have dis : Disjoint J D := by
      apply Finset.disjoint_left.mpr
      intro π jp dp
      have h := meet π (mem_filter.mp jp).1 σ mem
      exact (mem_filter.mp dp).2.not_ge (sz ▸ h)
    have top := card_le_card (union_subset j (filter_subset _ _ : D ⊆ containsS S))
    rw [card_union_of_disjoint dis,count] at top
    have total := card_filter_add_card_filter_not (s:=I) (fun π => S ⊆ permGraph π)
    change J.card + _ = _ at total
    change (n-S.card).factorial ≤ 3 * D.card at less
    rw [sz] at less
    omega
  rw [eq_of_subset_of_card_le all (count.le.trans big)]
  exact lvCoset S τ sub sz

theorem prove_claim_1 : Audit.A7928.claim_1 := by
  intro k
  filter_upwards [lvAsymp k] with n hn
  obtain ⟨two,kn,r,hr,kr,lr,fac⟩ := hn
  intro I meet
  have full := lvBounds two kn r hr kr lr fac I meet
  refine ⟨?_,fun eq => full eq.ge,lvExact I⟩
  by_cases big : (n-k).factorial ≤ I.card
  · exact (lvExact I (full big)).le
  exact le_of_not_ge big

theorem prove_claim_2 : Audit.A7928.claim_2 := by
  intro k
  filter_upwards [prove_claim_1 k] with n hn
  intro I meet
  refine ⟨(hn I meet).1,?_⟩
  intro h
  obtain ⟨a,e⟩ := (hn I meet).2.mp h
  have eq : indFamily I = indCoset a := by
    funext π
    simp [indFamily,indCoset,e]
  rw [eq]
  exact Submodule.subset_span (Set.mem_range_self a)

end Sub.S11124
