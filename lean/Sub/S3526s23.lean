import Mathlib
import Audit.A3526
import Audit.A3526s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s23

open Audit.A3526 Audit.A3526s23 Finset
open scoped Classical Topology

private def shift (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' := by intro i j e; exact Fin.ext (Nat.succ.inj e)

private theorem ground (n : ℕ) : Icc 1 n = (univ.map (shift n)) := by
  ext i
  rw [mem_Icc,mem_map]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨⟨i-1,by omega⟩,mem_univ _,Nat.sub_add_cancel l⟩
  · rintro ⟨v,_,rfl⟩
    exact ⟨Nat.succ_pos _,v.isLt⟩

private def part (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  (mapEmbedding (shift n)).toEmbedding

private def fam (n : ℕ) : Finset (Finset (Fin n)) ↪ Finset (Finset ℕ) :=
  (mapEmbedding (part n)).toEmbedding

private theorem pieces (n k : ℕ) :
    kSubsets n k = (univ.powersetCard k).map (part n) := by
  rw [kSubsets,ground,powersetCard_map]
  rfl

private theorem inside {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    shift n i ∈ part n A ↔ i ∈ A :=
  mem_map' _

private theorem inc {n : ℕ} (A B : Finset (Fin n)) :
    part n A ⊆ part n B ↔ A ⊆ B :=
  map_subset_map

private theorem choose {n : ℕ} (T : Finset (Finset (Fin n))) (i : Fin n) :
    (fam n T).filter (fun A => shift n i ∈ A) = (T.filter (fun A => i ∈ A)).map (part n) := by
  change (T.map (part n)).filter _ = _
  rw [filter_map]
  congr 1
  ext x
  simp only [mem_filter,Function.comp_apply,inside]

private noncomputable def optimum {n : ℕ} (T : Family n) : ℝ :=
  sSup {t : ℝ | ∃ w, fractionalFeasible n T w ∧ t = ∑ A ∈ T, w A}

private theorem value {n : ℕ} (T : Finset (Finset (Fin n))) :
    fracMatchNum n (fam n T) = optimum T := by
  unfold fracMatchNum optimum
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨w,⟨box,_,lim⟩,eq⟩
    refine ⟨fun A => w (part n A), ⟨?_, ?_⟩, ?_⟩
    · exact fun A h => box _ (mem_map.mpr ⟨A,h,rfl⟩)
    · intro i
      have l := lim (shift n i) (by rw [ground]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      rwa [choose,sum_map] at l
    · change z = ∑ A ∈ T.map (part n), w A at eq
      rwa [sum_map] at eq
  · rintro ⟨w,⟨box,lim⟩,eq⟩
    let W : Finset ℕ → ℝ := Function.extend (part n)
      (fun A => if A ∈ T then w A else 0) (fun _ => 0)
    have same (A) (h : A ∈ T) : W (part n A) = w A := by
      simp [W,(part n).injective.extend_apply,h]
    refine ⟨W,⟨?_,?_,?_⟩,?_⟩
    · intro B h
      obtain ⟨A,m,rfl⟩ := mem_map.mp (show B ∈ T.map (part n) from h)
      rw [same A m]
      exact box A m
    · intro B h
      by_cases pre : ∃ A, part n A = B
      · obtain ⟨A,rfl⟩ := pre
        have m : A ∉ T := fun t => h (mem_map.mpr ⟨A,t,rfl⟩)
        simp [W,(part n).injective.extend_apply,m]
      · simp [W,Function.extend,pre]
    · rw [ground]
      intro i h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h
      rw [choose,sum_map]
      refine le_trans (le_of_eq ?_) (lim j)
      exact sum_congr rfl fun A ha => same A (mem_filter.mp ha).1
    · change z = ∑ A ∈ T.map (part n), W A
      rw [sum_map,eq]
      exact sum_congr rfl fun A ha => (same A ha).symm

private theorem threshold {n : ℕ} (T : Family n) (s : ℕ) :
    optimum T < (s:ℝ) + 1 ↔ nuStarLess n s T := by
  let K := Set.Icc (0 : Finset (Fin n) → ℝ) (fun _ => 1) ∩
    ⋂ i : Fin n, {w : Finset (Fin n) → ℝ | ∑ A ∈ T.filter (fun A => i ∈ A), w A ≤ 1}
  have kc : IsCompact K := by
    apply isCompact_Icc.inter_right
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun A _ => continuous_apply A
  have ke : (0 : Finset (Fin n) → ℝ) ∈ K :=
    ⟨⟨le_rfl,fun _ => zero_le_one⟩, Set.mem_iInter.mpr (fun i => by simp)⟩
  obtain ⟨u,hu,hm⟩ := kc.exists_isMaxOn ⟨_,ke⟩
    (f:=fun w => ∑ A ∈ T, w A)
    (continuous_finsetSum _ fun A _ => continuous_apply A).continuousOn
  have ok : fractionalFeasible n T u :=
    ⟨fun A _ => ⟨hu.1.1 A,hu.1.2 A⟩,Set.mem_iInter.mp hu.2⟩
  have bound (w) (hw : fractionalFeasible n T w) : ∑ A ∈ T, w A ≤ ∑ A ∈ T, u A := by
    let v := fun A => if A ∈ T then w A else (0:ℝ)
    have same A (ha : A ∈ T) : v A = w A := if_pos ha
    have hv : v ∈ K := by
      refine ⟨⟨?_,?_⟩,Set.mem_iInter.mpr ?_⟩
      · intro A
        by_cases h : A ∈ T
        · exact (same _ h).symm ▸ (hw.1 A h).1
        · simp [v,h]
      · intro A
        by_cases h : A ∈ T
        · exact (same _ h).symm ▸ (hw.1 A h).2
        · simp [v,h]
      · intro i
        refine le_trans (le_of_eq ?_) (hw.2 i)
        exact sum_congr rfl fun A h => same _ (mem_filter.mp h).1
    refine le_trans (le_of_eq ?_) (hm hv)
    exact sum_congr rfl fun A h => (same A h).symm
  have eq : optimum T = ∑ A ∈ T, u A := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨u,ok,rfl⟩,?_⟩
    rintro _ ⟨w,h,rfl⟩
    exact bound w h
  rw [eq]
  exact ⟨fun h w hw => lt_of_le_of_lt (bound w hw) h, fun h => h u ok⟩

private theorem degree {n d : ℕ} (hn : d ≤ n) (T : Family n) :
    minDeg n d (fam n T) = deltaD d n T := by
  have ne : ((univ : Finset (Fin n)).powersetCard d).Nonempty :=
    powersetCard_nonempty.mpr (by simpa)
  unfold minDeg deltaD
  rw [pieces,dif_pos (map_nonempty.mpr ne),inf'_map]
  symm
  apply IsGreatest.csSup_eq
  have same (S : Finset (Fin n)) :
      ((fam n T).filter (fun A => part n S ⊆ A)).card =
      (T.filter (fun A => S ⊆ A)).card := by
    change ((T.map (part n)).filter _).card = _
    rw [filter_map,card_map]
    apply congrArg Finset.card
    ext y
    simp only [mem_filter,Function.comp_apply,inc]
  constructor
  · intro S hd
    rw [← same S]
    exact inf'_le _ (mem_powersetCard.mpr ⟨subset_univ _,hd⟩)
  · intro t h
    refine (le_inf'_iff _ _).mpr ?_
    intro S hS
    exact (h S (mem_powersetCard.mp hS).2).trans_eq (same S).symm

private theorem families (n k s : ℕ) :
    (@Finset.filter _ (fun F => fracMatchNum n F < (s:ℝ) + 1) (Classical.decPred _)
      (kSubsets n k).powerset) =
    (univ.filter (fun T : Finset (Finset (Fin n)) =>
        validFamily n k T ∧ nuStarLess n s T)).map (fam n) := by
  ext F
  rw [mem_filter,mem_powerset,pieces,subset_map_iff,mem_map]
  constructor
  · rintro ⟨⟨T,sub,rfl⟩,lt⟩
    refine ⟨T,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
    · exact fun A m => (mem_powersetCard.mp (sub m)).2
    · rw [← threshold, ← value T]
      exact lt
  · rintro ⟨T,h,rfl⟩
    obtain ⟨_,ok,lt⟩ := mem_filter.mp h
    refine ⟨⟨T,?_,rfl⟩,by rwa [value,threshold]⟩
    exact fun A m => mem_powersetCard.mpr ⟨subset_univ _,ok A m⟩

private theorem sizeD {n d : ℕ} (hn : d ≤ n) (k s : ℕ) :
    diracFracMaxR n k d s = mStar d n k s := by
  let P := univ.filter (fun T : Family n => validFamily n k T ∧ nuStarLess n s T)
  have ne : P.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · simp [validFamily]
    · intro w _
      simp
      positivity
  unfold diracFracMaxR mStar
  rw [families,sup_map]
  change P.sup (fun T => minDeg n d (fam n T)) = _
  rw [show (fun T : Family n => minDeg n d (fam n T)) = deltaD d n from funext (degree hn)]
  symm
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨T,hT,e⟩ := exists_mem_eq_sup P ne (deltaD d n)
    exact ⟨T,(mem_filter.mp hT).2.1,(mem_filter.mp hT).2.2,e⟩
  · rintro _ ⟨T,hT,h,rfl⟩
    exact le_sup (f:=deltaD d n) (show T ∈ P from mem_filter.mpr ⟨mem_univ _,hT,h⟩)

private noncomputable def ratio (k d : ℕ) (r : ℕ → ℝ) (n : ℕ) :=
  (diracFracMaxR n k d (r n) : ℝ) / ((n-d).choose (k-d) : ℝ)

private theorem ratio_le (n k d : ℕ) (r : ℕ → ℝ) (hd : d ≤ n) :
    ratio k d r n ≤ 1 := by
  have upper : diracFracMaxR n k d (r n) ≤ (n-d).choose (k-d) := by
    unfold diracFracMaxR
    rw [Finset.sup_le_iff]
    intro F hF
    have incl := mem_powerset.mp (mem_filter.mp hF).1
    let S := Icc 1 d
    let U := Icc 1 n
    have sub : S ⊆ U := fun i h => mem_Icc.mpr
      ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hd⟩
    have sz : S.card = d := by simp [S]
    have mem : S ∈ kSubsets n d := mem_powersetCard.mpr ⟨sub,sz⟩
    let P := F.filter (fun A => S ⊆ A)
    have one : minDeg n d F ≤ P.card := by
      rw [minDeg,dif_pos (show (kSubsets n d).Nonempty from ⟨_,mem⟩)]
      exact inf'_le _ mem
    have inj : Set.InjOn (fun A => A \ S) (P : Set (Finset ℕ)) := by
      intro A hA B hB e
      have a := (mem_filter.mp (show A ∈ P from hA)).2
      have b := (mem_filter.mp (show B ∈ P from hB)).2
      exact (sdiff_union_of_subset a).symm.trans
        ((congrArg (fun D => D ∪ S) e).trans (sdiff_union_of_subset b))
    refine one.trans ?_
    rw [← card_image_of_injOn inj]
    have nr : (U \ S).card = n - d := by rw [card_sdiff_of_subset sub,sz]; simp [U]
    rw [← nr,← card_powersetCard]
    apply card_le_card
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    obtain ⟨origin,super⟩ := mem_filter.mp hA
    obtain ⟨within,szA⟩ := mem_powersetCard.mp (incl origin)
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff within Subset.rfl,
      by rw [card_sdiff_of_subset super,sz,szA]⟩
  unfold ratio
  by_cases z : (n-d).choose (k-d) = 0
  · simp [z]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero z : (0:ℝ) < ((n-d).choose (k-d) : ℝ))]
    exact_mod_cast upper

open Filter

private theorem compareLimit (k d : ℕ) {r t : ℕ → ℝ}
    (event : ∀ᶠ n in atTop, r n ≤ t n) :
    limsup (ratio k d r) atTop ≤ limsup (ratio k d t) atTop := by
  have low : IsBoundedUnder (· ≥ ·) atTop (ratio k d r) :=
    isBoundedUnder_of_eventually_ge (a:=(0:ℝ)) (Eventually.of_forall fun n =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have high : IsBoundedUnder (· ≤ ·) atTop (ratio k d t) :=
    isBoundedUnder_of_eventually_le ((eventually_ge_atTop d).mono fun n hn => ratio_le n k d t hn)
  refine limsup_le_limsup ?_ low.isCoboundedUnder_le high
  filter_upwards [event] with n h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold diracFracMaxR
  refine Finset.sup_mono ?_
  intro F hF
  obtain ⟨sub,lt⟩ := mem_filter.mp hF
  exact mem_filter.mpr ⟨sub,lt.trans_le (add_le_add_left h 1)⟩

private noncomputable def down (x : ℝ) (n : ℕ) : ℝ := ⌊x * (n : ℝ)⌋₊

private theorem rounded (k d : ℕ) (x : ℝ) :
    Audit.A3526s23.cStar k d x = limsup (ratio k d (down x)) atTop := by
  unfold Audit.A3526s23.cStar
  apply limsup_congr
  filter_upwards [eventually_ge_atTop d] with n hn
  unfold ratio down
  rw [sizeD hn]

private theorem lower (k d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Audit.A3526s23.cStar k d x ≤ Audit.A3526.cStar k d x := by
  rw [rounded]
  exact compareLimit k d (r:=down x) (t:=fun n => x * (n : ℝ))
    (Eventually.of_forall fun _ => Nat.floor_le (by positivity))

private theorem shifted (k d : ℕ) {x y : ℝ} (h : x < y) :
    Audit.A3526.cStar k d x ≤ Audit.A3526s23.cStar k d y := by
  rw [rounded]
  apply compareLimit k d (r:=fun n => x * (n : ℝ)) (t:=down y)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (y - x))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 := (div_lt_iff₀ (sub_pos.mpr h)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have h2 := Nat.lt_floor_add_one (y * (n:ℝ))
  dsimp [down]
  linarith

private theorem agreeZero (k d : ℕ) :
    Audit.A3526.cStar k d 0 = Audit.A3526s23.cStar k d 0 := by
  rw [rounded]
  change limsup (ratio k d (fun n : ℕ => 0 * (n:ℝ))) atTop = _
  have h : down 0 = (fun n : ℕ => 0 * (n:ℝ)) := by funext n; simp [down]
  rw [h]

theorem solution : Audit.A3526.claim_23 ↔ Audit.A3526s23.claim_1 := by
  constructor
  · intro H k d hd
    by_cases hk : k = 0
    · subst k
      simp only [Nat.cast_zero,div_zero,Set.Ico_self]
      exact ⟨fun _ h => h.elim, continuousOn_empty _⟩
    obtain ⟨mono,cont⟩ := H k d (by omega) (by omega)
    have eq : Set.EqOn (Audit.A3526.cStar k d) (Audit.A3526s23.cStar k d)
        (Set.Ico 0 (1 / (k:ℝ))) := by
      intro x hx
      rcases hx.1.eq_or_lt with z|pos
      · exact z ▸ agreeZero k d
      refine le_antisymm ?_ (lower k d hx.1)
      have nh : Set.Ico 0 (1 / (k:ℝ)) ∈ 𝓝[<] x :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT pos)
          (fun _ h => ⟨h.1.le,h.2.trans hx.2⟩)
      apply le_of_tendsto ((cont x hx).mono_of_mem_nhdsWithin nh)
      exact (eventually_mem_nhdsWithin).mono fun _ hy => shifted k d hy
    exact ⟨mono.congr eq,cont.congr eq.symm⟩
  · intro H k d _ hd
    obtain ⟨mono,cont⟩ := H k d (by omega)
    have eq : Set.EqOn (Audit.A3526.cStar k d) (Audit.A3526s23.cStar k d)
        (Set.Ico 0 (1 / (k:ℝ))) := by
      intro x hx
      refine le_antisymm ?_ (lower k d hx.1)
      have nh : Set.Ico 0 (1 / (k:ℝ)) ∈ 𝓝[>] x :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2)
          (fun _ h => ⟨hx.1.trans h.1.le,h.2⟩)
      apply ge_of_tendsto ((cont x hx).mono_of_mem_nhdsWithin nh)
      exact (eventually_mem_nhdsWithin).mono fun _ hy => shifted k d hy
    exact ⟨mono.congr eq.symm,cont.congr eq⟩

end Sub.S3526s23
