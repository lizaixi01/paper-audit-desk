import Mathlib
import Audit.A7464

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11136

-- [REPAIR] Safe extension and proof detail for claims 2, 3 and 4. Include k=0 even if naturals start at one. Use complementary random sets to avoid both invalid auxiliary results in the v2 erratum at L1606.
-- This argument works directly for both the bound and the extremal case.
-- It avoids the two representation-theoretic statements withdrawn in the v2 erratum.
open Audit.A7464
abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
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
    ∃ S A, lvWitness F J k r S A ∧ (J.card : ℝ) ≤ A.card * r^S.card := by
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
  refine ⟨S,link S,⟨small S base,ne,fun i hi => mem_filter.mp hi,?_⟩,base⟩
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
    (sub : S ⊆ permGraph τ) (sz : S.card = k) : piIsKCoset n k (containsS S) := by
  let U := S.image Prod.fst
  let e : Fin k ≃ ↥U := (Finset.equivFinOfCardEq ((lvFirstCard sub).trans sz)).symm
  let f : Fin k ↪ Fin n := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  refine ⟨f,τ ∘ f,f.injective,τ.injective.comp f.injective,?_⟩
  ext π
  simp only [containsS, mem_filter, mem_univ, true_and, lvPrescribed sub]
  constructor
  · intro fixed i
    exact fixed (e i).val (e i).property
  intro fixed i hi
  obtain ⟨j,hj⟩ := e.surjective (⟨i,hi⟩ : ↥U)
  have w : π (e j).val = τ (e j).val := fixed j
  rwa [hj] at w

theorem lvExact {n k : ℕ} (I : Finset (PermN n)) (h : piIsKCoset n k I) :
    I.card = (n-k).factorial := by
  obtain ⟨f,g,hf,hg,eq⟩ := h
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let S := univ.image fun i => (f i,g i)
  have sub : S ⊆ permGraph τ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (lvPairMem _ _ _).mpr (hτ i)
  have sz : S.card = k := by
    unfold S
    rw [card_image_of_injective _ (show Function.Injective
      (fun i => (f i,g i)) from fun _ _ e => hf (congrArg Prod.fst e)),
      card_univ,Fintype.card_fin]
  have idn : I = containsS S := by
    ext π
    rw [eq,containsS,mem_filter,mem_filter]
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



-- The first ceil((s-k)/2) factors in the descending product each exceed
-- eight times r^(k+j+2). These factors already cover the whole exponent s+j.
theorem lvFactorialBound {n k s j : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (small : 16 * r^(k+j+2) < ((n-k : ℕ):ℝ)) (ks : k < s) (sn : s ≤ n) :
    8 * ((n-s).factorial:ℝ) * r^(s+j) < ((n-k).factorial:ℝ) := by
  let a := (s-k+1)/2
  have ap : 1 ≤ a := by unfold a; omega
  have an : a ≤ n-k := by unfold a; omega
  have ex : s+j ≤ (k+j+2)*a := by
    have k₁ : k+j ≤ (k+j)*a := by simpa using Nat.mul_le_mul_left (k+j) ap
    have k₂ : s ≤ k + 2*a := by unfold a; omega
    rw [add_mul]
    omega
  have twice : n-k ≤ 2 * ((n-k)+1-a) := by unfold a; omega
  have lower : 8 * r^(k+j+2) < (((n-k)+1-a : ℕ):ℝ) := by
    have h : ((n-k:ℕ):ℝ) ≤ 2 * (((n-k)+1-a:ℕ):ℝ) := by exact_mod_cast twice
    linarith
  have pos : 0 < r := by linarith
  have big : 8 * r^(s+j) < ((n-k).descFactorial a:ℝ) := by
    calc
      _ ≤ (8:ℝ)^a * r^((k+j+2)*a) := by
        have e : (8:ℝ) ≤ 8^a := by
          simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) ap
        exact mul_le_mul e (pow_le_pow_right₀ hr ex) (by positivity) (by positivity)
      _ = (8 * r^(k+j+2))^a := by rw [mul_pow,pow_mul]
      _ < (((n-k)+1-a:ℕ):ℝ)^a := pow_lt_pow_left₀ lower (by positivity) (by omega)
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial (n-k) a
  have mp : 0 < ((n-s).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc
    _ = ((n-s).factorial:ℝ) * (8 * r^(s+j)) := by ring
    _ < ((n-s).factorial:ℝ) * ((n-k).descFactorial a:ℝ) :=
      mul_lt_mul_of_pos_left big mp
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((n-k).descFactorial a)
        (Nat.factorial_le (show n-s ≤ n-k-a by unfold a; omega))
      rw [Nat.factorial_mul_descFactorial an] at h
      exact_mod_cast h


-- The same logarithmic r works for the two factorial estimates needed below.
def miScale (n k : ℕ) (r : ℝ) : Prop :=
  6*k+4 ≤ n ∧ 1 ≤ r ∧ 8*((3*k : ℕ):ℝ) ≤ r ∧ 1024 * Real.logb 2 (n:ℝ) ≤ r ∧
    16 * r^(4*k+2) < ((n-3*k : ℕ):ℝ)

theorem miAsymp (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ r : ℝ, miScale n k r := by
  have grow : Tendsto (fun n : ℕ => 1024 * Real.logb 2 (n:ℝ)) atTop atTop :=
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have small := ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := 4*k+2)).const_mul_left
      (1024^(4*k+2))).def (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [eventually_ge_atTop (6*k+4), grow.eventually_ge_atTop 1,
    grow.eventually_ge_atTop (8*((3*k:ℕ):ℝ)), tendsto_natCast_atTop_atTop.eventually small]
    with n hn hp h8 h
  refine ⟨_,by omega,hp,h8,le_rfl,?_⟩
  simp only [Real.norm_eq_abs,id_eq, Nat.abs_cast] at h
  have ub := (le_abs_self _).trans h
  have hk : 6*(k:ℝ) < n := by exact_mod_cast (show 6*k < n by omega)
  rw [mul_pow,Nat.cast_sub (by omega : 3*k ≤ n)]
  push_cast
  linarith

theorem miFac {n k s d j : ℕ} {r : ℝ} (sc : miScale n k r)
    (hd : d ≤ 3*k) (hj : d+j ≤ 4*k) (hs : d < s) (sn : s ≤ n) :
    8 * ((n-s).factorial:ℝ) * r^(s+j) < ((n-d).factorial:ℝ) := by
  obtain ⟨_,hr,_,_,h⟩ := sc
  apply lvFactorialBound hr _ hs sn
  have hx : r^(d+j+2) ≤ r^(4*k+2) := pow_le_pow_right₀ hr (by omega)
  have hy : ((n-3*k:ℕ):ℝ) ≤ ((n-d:ℕ):ℝ) := by exact_mod_cast (show n-3*k ≤ n-d by omega)
  linarith

-- Comparing two falling factorials ensures that a pair with large product cannot have a tiny side.
theorem miLower {n k : ℕ} (hn : 6*k+4 ≤ n) (I J : Finset (PermN n))
    (big : ((n-k).factorial)^2 ≤ I.card * J.card) : (n-3*k).factorial ≤ I.card := by
  have dc : n.descFactorial k ≤ (n-k).descFactorial (2*k) := by
    have bd : n ≤ (n-k+1-2*k)^2 := by
      have lo : 2 ≤ n-k+1-2*k := by omega
      have h := Nat.mul_le_mul_right (n-k+1-2*k) lo
      rw [sq]
      omega
    calc
      _ ≤ n^k := Nat.descFactorial_le_pow _ _
      _ ≤ ((n-k+1-2*k)^2)^k := Nat.pow_le_pow_left bd k
      _ = (n-k+1-2*k)^(2*k) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_sub_le_descFactorial (n-k) (2*k)
  have top := card_le_univ J
  rw [Fintype.card_perm,Fintype.card_fin] at top
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  calc
    _ = (n-3*k).factorial * ((n-k).factorial * n.descFactorial k) := by
      rw [Nat.factorial_mul_descFactorial (by omega : k ≤ n)]
    _ ≤ (n-3*k).factorial * ((n-k).factorial * (n-k).descFactorial (2*k)) := by
      gcongr
    _ = ((n-k).factorial)^2 := by
      rw [show n-3*k = n-k-2*k by omega, mul_left_comm,
        Nat.factorial_mul_descFactorial (by omega : 2*k ≤ n-k),sq]
    _ ≤ _ := big.trans (Nat.mul_le_mul_left _ top)

variable {n k : ℕ} {r : ℝ} {I J : Finset (PermN n)}

theorem miMaximum (sc : miScale n k r) (big : (n-3*k).factorial ≤ 8*I.card) :
    ∃ S A, lvWitness permGraph I (3*k) r S A ∧
      (I.card:ℝ) ≤ ((n-S.card).factorial:ℝ)*r^S.card := by
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one sc.2.1
  have pos := Nat.factorial_pos (n-3*k)
  have small (S : Finset (Fin n × Fin n))
      (e : (I.card:ℝ) ≤ ((I.filter fun π => S ⊆ permGraph π).card:ℝ)*r^S.card) :
      S.card ≤ 3*k := by
    by_contra! gt
    let A := I.filter fun π => S ⊆ permGraph π
    have ne : 0 < A.card := by
      by_contra! no
      change (I.card:ℝ) ≤ (A.card:ℝ)*r^S.card at e
      rw [show A.card = 0 by omega,Nat.cast_zero,zero_mul] at e
      have iz : I.card ≤ 0 := by exact_mod_cast e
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
    have w : (I.card:ℝ) ≤ ((n-S.card).factorial:ℝ)*r^S.card :=
      e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast v) (by positivity))
    have y : ((n-3*k).factorial:ℝ) ≤ 8*I.card := by exact_mod_cast big
    have fac := miFac (j:=0) sc le_rfl (by omega) gt sn
    simp only [Nat.add_zero] at fac
    linarith
  obtain ⟨S,A,w,e⟩ := lvMaximum permGraph I (3*k) r rp (by omega) small
  obtain ⟨τ,mem⟩ := w.2.1
  have ub : A ⊆ containsS S :=
    fun π h => mem_filter.mpr ⟨mem_univ _,(w.2.2.1 π h).2⟩
  have v := card_le_card ub
  rw [lvContains (w.2.2.1 τ mem).2] at v
  exact ⟨S,A,w,e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast v) (by positivity))⟩

def miCross (k : ℕ) (I J : Finset (PermN n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, k ≤ (permGraph i ∩ permGraph j).card

theorem miSym (h : miCross k I J) : miCross k J I :=
  fun j hj i hi => by rw [inter_comm]; exact h i hi j hj

-- Complementary random sets find two permutations whose only common entries
-- occur in both cores, even when the two families have very different sizes.
theorem miOverlap (sc : miScale n k r) (meet : miCross k I J)
    {S T : Finset (Fin n × Fin n)} {A B : Finset (PermN n)}
    (u : lvWitness permGraph I (3*k) r S A) (v : lvWitness permGraph J (3*k) r T B) :
    k ≤ (S ∩ T).card := by
  obtain ⟨hn,hr,kr,lr,_⟩ := sc
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hit (C : Finset (PermN n)) (P Q : Finset (Fin n × Fin n))
      (cost : 7/8 ≤ kkCost (1/r) (lvRemain permGraph C P Q)) :
      1/2 < kkProb (1/2) (lvRemain permGraph C P Q) := by
    refine lvHit _ (by omega : 2 ≤ n) hr lr ?_ cost
    intro E hE
    obtain ⟨i,_,rfl⟩ := mem_image.mp hE
    exact (card_le_card sdiff_subset).trans (lvCard i).le
  obtain ⟨a,ha,b,hb,d⟩ := lvDisjoint _ _
    (hit A S T (lvReserve u rp kr T v.1)) (hit B T S (lvReserve v rp kr S u.1))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  obtain ⟨ai,di⟩ := mem_filter.mp hi
  obtain ⟨bz,dz⟩ := mem_filter.mp hz
  apply (meet i (u.2.2.1 i ai).1 z (v.2.2.1 z bz).1).trans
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

-- A core larger than k would lose a factorial factor that cannot be
-- compensated by the logarithmic weights on either side.
theorem miExactSize (sc : miScale n k r) {s t : ℕ}
    (hs : k ≤ s) (ht : k ≤ t) (hs' : s ≤ 3*k) (ht' : t ≤ 3*k)
    (fi : (I.card:ℝ) ≤ ((n-s).factorial:ℝ)*r^s)
    (fj : (J.card:ℝ) ≤ ((n-t).factorial:ℝ)*r^t)
    (big : ((n-k).factorial)^2 ≤ I.card * J.card) : s = k := by
  by_contra h
  have hn := sc.1
  have fac := miFac (j:=t) sc (by omega) (by omega) (by omega : k < s) (by omega)
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one sc.2.1
  have mp : 0 < ((n-k).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have a : ((n-s).factorial:ℝ)*r^(s+t) < ((n-k).factorial:ℝ) := by
    linarith [show 0 ≤ ((n-s).factorial:ℝ)*r^(s+t) by positivity]
  have b : ((n-t).factorial:ℝ) ≤ ((n-k).factorial:ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have H : (I.card:ℝ) * J.card < ((n-k).factorial:ℝ)^2 := by
    calc
      _ ≤ (((n-s).factorial:ℝ)*r^s) * (((n-t).factorial:ℝ)*r^t) :=
        mul_le_mul fi fj (by positivity) (by positivity)
      _ = ((n-s).factorial:ℝ)*r^(s+t) * ((n-t).factorial:ℝ) := by rw [pow_add]; ring
      _ ≤ ((n-s).factorial:ℝ)*r^(s+t) * ((n-k).factorial:ℝ) :=
        mul_le_mul_of_nonneg_left b (by positivity)
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_right a mp
  exact H.not_ge (by exact_mod_cast big)

-- All but a small fraction of either family lie in the other side's core.
theorem miFew (sc : miScale n k r) (meet : miCross k I J)
    {S : Finset (Fin n × Fin n)} {B : Finset (PermN n)}
    (sz : S.card = k) (v : lvWitness permGraph J (3*k) r S B) :
    8 * (I.filter fun π => ¬ S ⊆ permGraph π).card < (n-k).factorial := by
  let L := I.filter fun π => ¬ S ⊆ permGraph π
  change 8*L.card < (n-k).factorial
  by_contra! e
  obtain ⟨T,A,u,_⟩ := miMaximum (I:=L) sc ((Nat.factorial_le (by omega)).trans e)
  have sub : L ⊆ I := filter_subset _ _
  have cross : miCross k L J := fun i hi => meet i (sub hi)
  have cap := miOverlap sc cross u v
  have se : T ∩ S = S := eq_of_subset_of_card_le inter_subset_right (sz.le.trans cap)
  have st : S ⊆ T := by
    calc
      S = T ∩ S := se.symm
      _ ⊆ T := inter_subset_left
  obtain ⟨z,hz⟩ := u.2.1
  obtain ⟨zj,zt⟩ := u.2.2.1 z hz
  exact (mem_filter.mp zj).2 (st.trans zt)

-- An outsider forces at least one third of the common coset to be absent
-- from the opposite family. Even the product bound then fails.
theorem miSub (meet : miCross k I J) (kn : k+2 ≤ n)
    {S : Finset (Fin n × Fin n)} {τ : PermN n} (sub : S ⊆ permGraph τ) (sz : S.card = k)
    (fi : 8 * (I.filter fun π => ¬ S ⊆ permGraph π).card < (n-k).factorial)
    (fj : 8 * (J.filter fun π => ¬ S ⊆ permGraph π).card < (n-k).factorial)
    (big : ((n-k).factorial)^2 ≤ I.card * J.card) : I ⊆ containsS S := by
  have count := lvContains sub
  rw [sz] at count
  have inside (K : Finset (PermN n)) :
      (K.filter fun π => S ⊆ permGraph π) ⊆ containsS S :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have total (K : Finset (PermN n)) :=
    card_filter_add_card_filter_not (s:=K) (fun π => S ⊆ permGraph π)
  have imax : 8*I.card ≤ 9*(n-k).factorial := by
    have h := card_le_card (inside I)
    have h' := total I
    omega
  intro σ mem
  rw [containsS,mem_filter]
  refine ⟨mem_univ _,?_⟩
  by_contra miss
  have less := lvAvoid sub (by omega) σ miss
  let D := (containsS S).filter fun π => (univ.filter (fun i => π i = σ i)).card < S.card
  let U := J.filter fun π => S ⊆ permGraph π
  have dis : Disjoint U D := by
    apply Finset.disjoint_left.mpr
    intro π jp dp
    have h := miSym meet π (mem_filter.mp jp).1 σ mem
    rw [lvMeet] at h
    exact (mem_filter.mp dp).2.not_ge (sz ▸ h)
  have top := card_le_card (union_subset (inside J) (filter_subset _ _ : D ⊆ containsS S))
  rw [card_union_of_disjoint dis,count] at top
  change (n-S.card).factorial ≤ 3 * D.card at less
  rw [sz] at less
  have jmax : 24*J.card ≤ 19*(n-k).factorial := by
    have h := total J
    unfold U at *
    omega
  have prod := Nat.mul_le_mul imax jmax
  have mp := Nat.factorial_pos (n-k)
  nlinarith only [prod,big,show 0 < ((n-k).factorial)^2 by positivity]

theorem miExtremal (sc : miScale n k r) (meet : miCross k I J)
    (big : ((n-k).factorial)^2 ≤ I.card * J.card) : I = J ∧ piIsKCoset n k I := by
  have rev : ((n-k).factorial)^2 ≤ J.card * I.card := by rw [mul_comm J.card]; exact big
  have hn := sc.1
  obtain ⟨S,A,u,fi⟩ := miMaximum (I:=I) sc (by have := miLower hn I J big; omega)
  obtain ⟨T,B,v,fj⟩ := miMaximum (I:=J) sc (by have := miLower hn J I rev; omega)
  have cap := miOverlap sc meet u v
  have si : k ≤ S.card := cap.trans (card_le_card inter_subset_left)
  have tj : k ≤ T.card := cap.trans (card_le_card inter_subset_right)
  have sz := miExactSize sc si tj u.1 v.1 fi fj big
  have tz := miExactSize sc tj si v.1 u.1 fj fi rev
  have eq : S = T :=
    (eq_of_subset_of_card_le inter_subset_left (sz.le.trans cap)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (tz.le.trans cap))
  subst T
  have fewI := miFew sc meet sz v
  have fewJ := miFew sc (miSym meet) sz u
  obtain ⟨τ,hτ⟩ := u.2.1
  have sub := (u.2.2.1 τ hτ).2
  have inI := miSub meet (by omega) sub sz fewI fewJ big
  have inJ := miSub (miSym meet) (by omega) sub sz fewJ fewI rev
  have count := lvContains sub
  rw [sz] at count
  have cp := Nat.factorial_pos (n-k)
  have il := (card_le_card inI).trans count.le
  have jl := (card_le_card inJ).trans count.le
  have sameI : I = containsS S := by
    refine eq_of_subset_of_card_le inI (count.le.trans ?_)
    apply Nat.le_of_mul_le_mul_right _ cp
    rw [← sq]
    exact big.trans (Nat.mul_le_mul_left _ jl)
  have sameJ : J = containsS S := by
    refine eq_of_subset_of_card_le inJ (count.le.trans ?_)
    apply Nat.le_of_mul_le_mul_right _ cp
    rw [← sq]
    exact rev.trans (Nat.mul_le_mul_left _ il)
  exact ⟨sameI.trans sameJ.symm,sameI.symm ▸ lvCoset S τ sub sz⟩

theorem prove_claim_3 : Audit.A7464.claim_3 := by
  intro k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (miAsymp k)
  refine ⟨N,?_⟩
  intro n hn I J h
  obtain ⟨r,sc⟩ := hN n hn
  have cross : miCross k I J := by
    intro π hp σ hs
    obtain ⟨s,sz,hf⟩ := h π hp σ hs
    rw [lvMeet]
    exact sz.ge.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hf i hi⟩)
  have full := miExtremal sc cross
  have exactSize : I = J ∧ piIsKCoset n k I →
      I.card * J.card = ((n-k).factorial)^2 := by
    rintro ⟨rfl,hI⟩
    rw [lvExact _ hI,sq]
  refine ⟨?_,fun eq => full eq.ge,exactSize⟩
  by_cases big : ((n-k).factorial)^2 ≤ I.card * J.card
  · exact (exactSize (full big)).le
  exact le_of_not_ge big

-- The diagonal specialization gives the single-family statement with equality.
theorem prove_claim_2 : Audit.A7464.claim_2 := by
  intro k
  obtain ⟨N,hN⟩ := prove_claim_3 k
  refine ⟨N,?_⟩
  intro n hn I h
  obtain ⟨le,eq⟩ := hN n hn I I h
  rw [sq] at le
  refine ⟨Nat.mul_self_le_mul_self_iff.mp le,?_,lvExact I⟩
  intro e
  exact (eq.mp (by rw [e,sq])).2

theorem prove_claim_4 : Audit.A7464.claim_4 := by
  intro k
  obtain ⟨N,hN⟩ := prove_claim_3 k
  refine ⟨N,fun n hn => ⟨?_,fun I J h => (hN n hn I J h).1⟩⟩
  intro I h
  have le := (hN n hn I I h).1
  rw [sq] at le
  exact Nat.mul_self_le_mul_self_iff.mp le

end Sub.S11136
