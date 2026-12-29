import Mathlib
import Audit.A2924
import Audit.A2924s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s8

open Finset Audit.A2924s8
variable {N n i x : ℕ}

private theorem sizeBudget (N t : ℕ) :
    3 * ((∑ i ∈ Icc 1 t, xVal N i : ℕ) : ℝ) ≤ 2 * Real.sqrt N * Real.sqrt t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 < Real.sqrt ((t:ℝ)+1) := by positivity
    have step : 1 / Real.sqrt ((t:ℝ)+1) ≤
        2 * (Real.sqrt ((t:ℝ)+1) - Real.sqrt t) := by
      rw [div_le_iff₀ hp]
      nlinarith [sq_nonneg (Real.sqrt ((t:ℝ)+1) - Real.sqrt t),
        Real.sq_sqrt (show (0:ℝ) ≤ t by positivity),
        Real.sq_sqrt (show (0:ℝ) ≤ t+1 by positivity)]
    have hx : (xVal N (t+1) : ℝ) ≤ (1/3) * Real.sqrt ((N:ℝ)/((t:ℝ)+1)) := by
      rw [xVal, Nat.cast_add, Nat.cast_one]
      exact Nat.floor_le (by positivity)
    rw [Real.sqrt_div (by positivity)] at hx
    have e := mul_le_mul_of_nonneg_left step (Real.sqrt_nonneg (N:ℝ))
    rw [← mul_one_div (Real.sqrt (N:ℝ)) (Real.sqrt ((t:ℝ)+1))] at hx
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_succ]
    linarith

private theorem room (N : ℕ) :
    3 * (∑ i ∈ Icc 1 (nZero N), xVal N i) ≤ 2 * N := by
  have l : nZero N ≤ N := Nat.div_le_self _ _
  have h := Real.sqrt_le_sqrt (show (nZero N:ℝ) ≤ N by exact_mod_cast l)
  have u := (sizeBudget N (nZero N)).trans
    (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 * Real.sqrt N by positivity))
  rw [mul_assoc, ← sq,Real.sq_sqrt (by positivity)] at u
  exact_mod_cast u

private theorem blockSize (n : ℕ) (hx : 0 < x) :
    ∃ N i : ℕ, 10^60 ≤ N ∧ 3*n ≤ N ∧ i ∈ Icc 1 (nZero N) ∧ xVal N i = x := by
  let i := 10^60 + n
  let N := (3*x)^2 * i
  have hpos : 0 < i := by unfold i; positivity
  have hN : 9*i ≤ N := by
    exact Nat.mul_le_mul_right _ (by nlinarith : 9 ≤ (3*x)^2)
  refine ⟨N,i,by unfold i at hN; omega,by unfold i at hN; omega,?_,?_⟩
  · rw [mem_Icc,nZero];omega
  · have hs : (N : ℝ) / i = ((3:ℝ)*x)^2 := by
      unfold N
      push_cast
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [xVal,hs,Real.sqrt_sq (by positivity),show (1/3:ℝ) * (3 * x) = x by ring,
      Nat.floor_natCast]

private theorem place (f : ℕ → ℕ) (s : Finset ℕ) (U : Finset (Fin N))
    (h : ∑ j ∈ s, f j ≤ U.card) :
    ∃ A : ℕ → Finset (Fin N),
      (∀ j ∈ s, A j ⊆ U ∧ (A j).card = f j) ∧
      (s : Set ℕ).PairwiseDisjoint A := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨V,hV,hc⟩ := exists_subset_card_eq (show f i ≤ U.card by omega)
    obtain ⟨A,hs,hp⟩ := ih (U \ V) (by rw [card_sdiff_of_subset hV];omega)
    let B := Function.update A i V
    have hv : B i = V := Function.update_self _ _ _
    have ha (j) (hj : j ∈ s) : B j = A j := by
      exact Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have hvj (j) (hj : j ∈ s) : Disjoint V (A j) := by
      exact disjoint_left.mpr fun _ hvv hw => (mem_sdiff.mp ((hs j hj).1 hw)).2 hvv
    refine ⟨B,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [hv]; exact ⟨hV,hc⟩
      · rw [ha j hj]
        exact ⟨(hs j hj).1.trans sdiff_subset,(hs j hj).2⟩
    · intro j hj' k hk' hjk
      change Disjoint (B j) (B k)
      rcases mem_insert.mp hj' with rfl|hj <;> rcases mem_insert.mp hk' with rfl|hk
      · exact (hjk rfl).elim
      · rw [hv,ha k hk]; exact hvj k hk
      · rw [ha j hj,hv]; exact (hvj j hj).symm
      · rw [ha j hj,ha k hk]; exact hp hj hk hjk

private theorem withBlock (F D : Finset (Fin N)) (hi : i ∈ Icc 1 (nZero N))
    (cardF : F.card = xVal N i) (small : 3*D.card ≤ N) (dis : Disjoint F D) :
    ∃ A U, IsPartitionWithSizes N A U ∧ A i = F ∧ D ⊆ U := by
  classical
  let s := Icc 1 (nZero N)
  let B := univ \ (F ∪ D)
  have enough : ∑ j ∈ s.erase i, xVal N j ≤ B.card := by
    have eqn := sum_erase_add s (xVal N) hi
    have h : 3 * (∑ j ∈ s, xVal N j) ≤ 2 * N := room N
    rw [show B = univ \ (F ∪ D) from rfl,card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint dis,card_univ,Fintype.card_fin]
    omega
  obtain ⟨A,ha,hdis⟩ := place (xVal N) _ _ enough
  let R := Function.update A i F
  have atI : R i = F := Function.update_self _ _ _
  have off (j) (hj : j ≠ i) : R j = A j := Function.update_of_ne hj _ _
  have sub (j) (hj : j ∈ s) (hne : j ≠ i) : R j ⊆ B := by
    rw [off j hne]
    exact (ha j (mem_erase.mpr ⟨hne,hj⟩)).1
  have sep (j) (hj : j ∈ s) (hne : j ≠ i) : Disjoint F (R j) := by
    exact disjoint_left.mpr fun _ hF hx => (mem_sdiff.mp (sub j hj hne hx)).2
      (mem_union_left _ hF)
  have pair : (s : Set ℕ).PairwiseDisjoint R := by
    intro j hj k hk jk
    change Disjoint (R j) (R k)
    by_cases ej : j = i
    · subst j; rw [atI];exact sep k hk (Ne.symm jk)
    by_cases ek : k = i
    · subst k; rw [atI];exact (sep j hj ej).symm
    rw [off j ej,off k ek]
    exact hdis (mem_erase.mpr ⟨ej,hj⟩) (mem_erase.mpr ⟨ek,hk⟩) jk
  have size (j) (hj : j ∈ s) : (R j).card = xVal N j := by
    by_cases e : j = i
    · subst j; rw [atI,cardF]
    rw [off j e]
    exact (ha j (mem_erase.mpr ⟨e,hj⟩)).2
  let U := univ \ s.biUnion R
  have left (j) (hj : j ∈ s) : Disjoint (R j) U := by
    exact disjoint_left.mpr fun _ hx hu => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨j,hj,hx⟩)
  refine ⟨R,U,⟨⟨fun j hj => disjoint_iff_inter_eq_empty.mp (left j hj),
    fun j hj k hk ne => disjoint_iff_inter_eq_empty.mp (pair hj hk ne),?_⟩,size,?_⟩,atI,?_⟩
  · exact (sdiff_union_of_subset (subset_univ (s.biUnion R))).symm
  · unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_biUnion pair,card_univ,Fintype.card_fin]
    rw [sum_congr rfl size]
  · intro t ht
    refine mem_sdiff.mpr ⟨mem_univ t,?_⟩
    intro hx
    obtain ⟨j,hj,hmem⟩ := mem_biUnion.mp hx
    by_cases e : j = i
    · rw [e,atI] at hmem; exact disjoint_left.mp dis hmem ht
    exact (mem_sdiff.mp (sub j hj e hmem)).2 (mem_union_right _ ht)

private theorem completePermutation (e : Fin n ↪ Fin N)
    (T : Finset (Fin n × Fin n))
    (hr : Set.InjOn Prod.fst (T : Set (Fin n × Fin n)))
    (hc : Set.InjOn Prod.snd (T : Set (Fin n × Fin n))) :
    ∃ σ : Equiv.Perm (Fin N), ∀ p ∈ T, σ (e p.1) = e p.2 := by
  classical
  let l : T → Fin N := fun p => e p.val.1
  let r : T → Fin N := fun p => e p.val.2
  have il : Function.Injective l := fun a b h => Subtype.ext (hr a.2 b.2 (e.injective h))
  have ir : Function.Injective r := fun a b h => Subtype.ext (hc a.2 b.2 (e.injective h))
  let f : Set.range l ≃ Set.range r := (Equiv.ofInjective l il).symm.trans (Equiv.ofInjective r ir)
  refine ⟨f.extendSubtype,?_⟩
  intro p hp
  let t : T := ⟨p,hp⟩
  change f.extendSubtype (l t) = r t
  rw [Equiv.extendSubtype_apply_of_mem f _ (Set.mem_range_self t)]
  exact congrArg (fun a : Set.range r => a.val)
    (show f (Equiv.ofInjective l il t) = Equiv.ofInjective r ir t by simp [f])

private def fill (p : Fin N × Fin N) := p.1.val + 1
private def full (σ : Equiv.Perm (Fin N)) : Finset (Fin N × Fin N) :=
  univ.image fun j => (j,σ j)

private theorem filled (N : ℕ) : IsFilledArray N fill := by
  constructor
  · intro p
    unfold fill
    omega
  intro k hk hk'
  let i : Fin N := ⟨k-1,by omega⟩
  have eqn : (univ.filter fun p : Fin N × Fin N => fill p = k) =
      univ.image (fun j : Fin N => (i,j)) := by
    ext ⟨a,b⟩
    rw [Finset.mem_filter,Finset.mem_image]
    simp only [mem_univ,true_and,fill,Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨b,Fin.ext (by change k-1 = a.val; exact (Nat.sub_eq_of_eq_add h.symm)),rfl⟩
    · rintro ⟨_,rfl,rfl⟩
      change k - 1 + 1 = k
      exact Nat.sub_add_cancel hk
  rw [eqn,card_image_of_injective _ (by exact fun a b h => congrArg Prod.snd h),card_univ,Fintype.card_fin]

private theorem memFull (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) :
    p ∈ full σ ↔ σ p.1 = p.2 := by
  obtain ⟨a,b⟩ := p
  simp [full]

private theorem transFull (σ : Equiv.Perm (Fin N)) : IsTransversal N fill (full σ) := by
  have inj : ∀ p ∈ full σ, ∀ q ∈ full σ, p.1 = q.1 → p = q := by
    intro p hp q hq h
    exact Prod.ext h (by rw [← (memFull σ p).mp hp,← (memFull σ q).mp hq,h])
  refine ⟨inj,?_,?_⟩
  · intro p hp q hq h
    exact inj p hp q hq (σ.injective (by rw [(memFull σ p).mp hp,(memFull σ q).mp hq,h]))
  · intro p hp q hq h
    exact inj p hp q hq (Fin.ext (Nat.succ.inj h))

private theorem apart {A : ℕ → Finset (Fin N)} {U : Finset (Fin N)}
    (h : IsPartitionWithSizes N A U) (hi : i ∈ Icc 1 (nZero N)) :
    Disjoint (A i) (U ∪ (Icc (i+1) (nZero N)).biUnion A) := by
  refine disjoint_left.mpr ?_
  intro x hx hU
  rcases mem_union.mp hU with hxU | ha
  · exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr (h.1.1 _ hi)) hx hxU
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp ha
  rw [mem_Icc] at hj
  exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr
    (h.1.2.1 i hi j (mem_Icc.mpr (by omega)) (by omega))) hx he

private theorem carry (T : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin N)) (e : Fin n ↪ Fin N)
    (extn : ∀ p ∈ T, σ (e p.1) = e p.2)
    (s : Finset (Fin n × Fin n)) (t : Finset (Fin N × Fin N))
    (he : ∀ p ∈ s, (e p.1,e p.2) ∈ t) :
    (T ∩ s).card ≤ (full σ ∩ t).card := by
  refine card_le_card_of_injOn (fun p => (e p.1,e p.2)) ?_ ?_
  · intro p hp
    have hs := mem_inter.mp hp
    exact mem_inter.mpr ⟨(memFull _ _).mpr (extn p hs.1),he _ hs.2⟩
  · intro p _ q _ heq
    exact Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq))

private theorem crosses {A B : ℕ → Finset (Fin N)} {U V : Finset (Fin N)}
    {R C R' C' : Finset (Fin n)} (e : Fin n ↪ Fin N)
    (hA : A i = R.map e) (hB : B i = C.map e) (hu : R'.map e ⊆ U) (hv : C'.map e ⊆ V)
    (p : Fin n × Fin n) (hp : p ∈ (R ×ˢ C') ∪ (R' ×ˢ C)) :
    (e p.1,e p.2) ∈ Hset N i A B V ∪ Jset N i A B U := by
  unfold Hset Jset
  rw [hA,hB]
  rcases mem_union.mp hp with a | a
  · obtain ⟨h₁,h₂⟩ := mem_product.mp a
    exact mem_union_left _ (mem_product.mpr
      ⟨mem_map_of_mem e h₁,mem_union_left _ (hv (mem_map_of_mem e h₂))⟩)
  · obtain ⟨h₁,h₂⟩ := mem_product.mp a
    exact mem_union_right _ (mem_product.mpr
      ⟨mem_union_left _ (hu (mem_map_of_mem e h₁)),mem_map_of_mem e h₂⟩)

theorem solution : Audit.A2924.claim_8 ↔ Audit.A2924s8.claim_1 := by
  classical
  constructor
  · intro h N _ R C U V hR hC S _ T ht _ i hi s hs
    have e := h N (xVal N i) s Prod.fst T (R i) (C i)
      (U ∪ (Icc (i+1) (nZero N)).biUnion R) (V ∪ (Icc (i+1) (nZero N)).biUnion C)
      (fun _ hp _ hq => ht.1 _ hp _ hq) (fun _ hp _ hq => ht.2.1 _ hp _ hq)
      (fun _ hp _ hq => ht.1 _ hp _ hq)
      (hR.2.1 _ hi) (hC.2.1 _ hi) (apart hR hi) (apart hC hi) hs
    exact Nat.le_sub_of_add_le e
  · intro h n x s f T R C R' C' hr hc _ hR hC dr dc hs
    have hsub : s ≤ x := by
      rw [← hs,← hR]
      exact card_le_card_of_injOn Prod.fst
        (fun _ hp => (mem_product.mp (mem_inter.mp hp).2).1)
        (fun _ hp _ hq => hr (mem_inter.mp hp).1 (mem_inter.mp hq).1)
    by_cases hz : x = 0
    · have hzR := card_eq_zero.mp (hR.trans hz)
      have hzC := card_eq_zero.mp (hC.trans hz)
      have hsz : s = 0 := by omega
      simp [hzR,hzC,hz,hsz]
    obtain ⟨N,i,huge,large,hi,width⟩ := blockSize n (x:=x) (by omega)
    let e : Fin n ↪ Fin N := Fin.castLEEmb (by omega)
    have aux (L : Finset (Fin n)) : 3 * (L.map e).card ≤ N := by
      have hl := card_le_univ L
      rw [Fintype.card_fin] at hl
      rw [card_map];omega
    obtain ⟨A,U,ha,ra,ru⟩ := withBlock (R.map e) (R'.map e) hi
      (by rw [card_map,hR,width]) (aux _) ((disjoint_map _).mpr dr)
    obtain ⟨B,V,hb,cb,cv⟩ := withBlock (C.map e) (C'.map e) hi
      (by rw [card_map,hC,width]) (aux _) ((disjoint_map _).mpr dc)
    obtain ⟨σ,he⟩ := completePermutation e T hr hc
    have count : (full σ).card = N := by
      unfold full
      rw [card_image_of_injective _ (by exact fun _ _ v => congrArg Prod.fst v),card_univ,
        Fintype.card_fin]
    have long : ((full σ).card : ℝ) > (N:ℝ) - (1:ℝ)/42 * Real.log N := by
      rw [count]
      have hn : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
      linarith [Real.log_pos hn]
    have maxBound := h N huge A B U V ha hb fill (filled N) (full σ) (transFull σ)
      long i hi _ rfl
    have middle := carry T σ e he (R ×ˢ C) (Fset N i A B) (by
      intro p hp
      obtain ⟨hrp,hcp⟩ := mem_product.mp hp
      unfold Fset
      rw [ra,cb]
      exact mem_product.mpr ⟨mem_map_of_mem _ hrp,mem_map_of_mem _ hcp⟩)
    have outer := carry T σ e he _ _ (crosses e ra cb ru cv)
    rw [width] at maxBound
    omega

end Sub.S2924s8
