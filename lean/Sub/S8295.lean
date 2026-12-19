import Mathlib
import Audit.A3526

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8295

open Audit.A3526

open Finset Function Matrix
open scoped Classical

private abbrev Block := Finset ℕ
private abbrev Family := Finset Block
variable {k n s : ℕ} {U X Y : Block}

-- A neighbouring pair differs by the replacement of a single element.
private def oneApart (X Y : Block) :=
  ∃ A : Block, ∃ x y : ℕ, x ≠ y ∧ x ∉ A ∧ y ∉ A ∧ X = insert x A ∧ Y = insert y A

private lemma variation {X Y : Block} (f : Block → ℝ) (hx : X ∈ U.powersetCard k)
    (hy : Y ∈ U.powersetCard k) (hne : f X ≠ f Y) :
    ∃ S ∈ U.powersetCard k, ∃ T ∈ U.powersetCard k, oneApart S T ∧ f S ≠ f T := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
  obtain ⟨ht,hd⟩ := mem_powersetCard.mp hy
  have hxy : X ≠ Y := fun e => hne (congrArg f e)
  obtain ⟨x,hx'⟩ := sdiff_nonempty.mpr (show ¬X ⊆ Y from
    fun h => hxy (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,hy'⟩ := sdiff_nonempty.mpr (show ¬Y ⊆ X from
    fun h => hxy (eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx'
  obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy'
  let Z := insert y (X.erase x)
  have hZ : Z ∈ U.powersetCard k := by
    rw [mem_powersetCard]
    refine ⟨insert_subset (ht hy1) ((erase_subset _ _).trans hs),?_⟩
    rw [show Z = insert y (X.erase x) from rfl,
      card_insert_of_notMem (fun h => hy2 (mem_erase.mp h).2),card_erase_add_one hx1,hc]
  by_cases he : f X = f Z
  · have less : (Z \ Y).card < (X \ Y).card := by
      apply card_lt_card
      constructor
      · intro a ha
        obtain ⟨ha1,ha2⟩ := mem_sdiff.mp ha
        rcases mem_insert.mp ha1 with rfl | hm
        · exact (ha2 hy1).elim
        exact mem_sdiff.mpr ⟨(mem_erase.mp hm).2,ha2⟩
      intro hsub
      have hmem := (mem_sdiff.mp (hsub hx')).1
      rcases mem_insert.mp hmem with rfl | hm
      · contradiction
      exact (mem_erase.mp hm).1 rfl
    exact variation f hZ hy (fun h => hne (he.trans h))
  exact ⟨X,hx,Z,hZ,⟨X.erase x,x,y,fun h => hx2 (h.symm ▸ hy1),notMem_erase _ _,
    fun h => hy2 (mem_erase.mp h).2,(insert_erase hx1).symm,rfl⟩,he⟩
termination_by (X \ Y).card

private lemma split_sum (f : Block → ℝ) (U : Block) {x : ℕ} (hx : x ∉ U) (hk : 0 < k) :
    (∑ A ∈ (insert x U).powersetCard k, f A) =
    (∑ A ∈ U.powersetCard k, f A) + ∑ A ∈ U.powersetCard (k-1), f (insert x A) := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  rw [powersetCard_succ_insert hx]
  have hd : Disjoint (U.powersetCard (l+1)) ((U.powersetCard l).image (insert x)) := by
    apply disjoint_left.mpr
    intro a ha h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact hx ((mem_powersetCard.mp ha).1 (mem_insert_self _ _))
  rw [sum_union hd]
  congr 1
  apply sum_image
  intro S hs T ht he
  have h1 : x ∉ S := fun h => hx ((mem_powersetCard.mp hs).1 h)
  have h2 : x ∉ T := fun h => hx ((mem_powersetCard.mp ht).1 h)
  have := congrArg (fun s => s.erase x) he
  simpa only [erase_insert h1,erase_insert h2] using this

private def neighbourSum (U : Block) (k : ℕ) (f : Block → ℝ) (A : Block) :=
  ∑ T ∈ (U \ A).powersetCard k, f T

-- The common terms cancel. Only the choices using the exchanged
-- element survive, and they are paired by the same exchange.
private lemma contract (hk : 1 ≤ k) (f : Block → ℝ) (hx : X ∈ U.powersetCard k)
    (hy : Y ∈ U.powersetCard k) (hxy : oneApart X Y) {L : ℝ}
    (hl : ∀ S ∈ U.powersetCard k, ∀ T ∈ U.powersetCard k,
      oneApart S T → |f S-f T| ≤ L) :
    |neighbourSum U k f X-neighbourSum U k f Y| ≤
      ((U.card-k-1).choose (k-1):ℝ)*L := by
  obtain ⟨A,x,y,hne,hxA,hyA,rfl,rfl⟩ := hxy
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
  obtain ⟨ht,_⟩ := mem_powersetCard.mp hy
  have hxU := hs (mem_insert_self _ _)
  have hyU := ht (mem_insert_self _ _)
  let W := (U \ insert x A).erase y
  have hym : y ∈ U \ insert x A := by simp [hyU,hne.symm,hyA]
  have hyW : y ∉ W := notMem_erase _ _
  have hxW : x ∉ W := by simp [W]
  have hw : W ⊆ U := (erase_subset _ _).trans sdiff_subset
  have hw1 : insert y W = U \ insert x A := insert_erase hym
  have hw2 : insert x W = U \ insert y A := by
    ext i
    simp only [W,mem_insert,mem_erase,mem_sdiff]
    grind
  have hcard : W.card = U.card-k-1 := by
    unfold W
    rw [card_erase_of_mem hym,card_sdiff_of_subset hs,hc]
  have hpoint (T : Block) (hT : T ∈ W.powersetCard (k-1)) :
      |f (insert y T)-f (insert x T)| ≤ L := by
    obtain ⟨hT,hcT⟩ := mem_powersetCard.mp hT
    have h1 : x ∉ T := fun h => hxW (hT h)
    have h2 : y ∉ T := fun h => hyW (hT h)
    refine hl _ (mem_powersetCard.mpr ⟨insert_subset hyU (hT.trans hw),?_⟩)
      _ (mem_powersetCard.mpr ⟨insert_subset hxU (hT.trans hw),?_⟩) ⟨T,y,x,hne.symm,h2,h1,rfl,rfl⟩
    · rw [card_insert_of_notMem h2,hcT,Nat.sub_add_cancel hk]
    rw [card_insert_of_notMem h1,hcT,Nat.sub_add_cancel hk]
  rw [neighbourSum,neighbourSum,←hw1,←hw2,split_sum f W hyW hk,split_sum f W hxW hk,
    add_sub_add_left_eq_sub,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  exact (sum_le_sum hpoint).trans (by rw [sum_const,nsmul_eq_mul,card_powersetCard,hcard])

private lemma spectral_gap (hk : 1 ≤ k) (f : Block → ℝ) (μ : ℝ)
    (he : ∀ X ∈ U.powersetCard k, neighbourSum U k f X = μ * f X)
    (hne : ∃ X ∈ U.powersetCard k, f X ≠ 0) :
    -((U.card-k-1).choose (k-1):ℝ) ≤ μ := by
  let K := U.powersetCard k
  obtain ⟨A,hA,h0⟩ := hne
  by_contra! hneg
  have hm : μ < 0 := lt_of_lt_of_le hneg (neg_nonpos.mpr (by positivity))
  have hdiff : ∃ B ∈ K, f A ≠ f B := by
    by_contra! hc
    have heq : neighbourSum U k f A = ((U \ A).powersetCard k).card * f A := by
      unfold neighbourSum
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl fun T ht => (hc T (powersetCard_mono sdiff_subset ht)).symm
    have hmu := mul_right_cancel₀ h0 (heq.symm.trans (he A hA))
    exact hm.not_ge (hmu ▸ Nat.cast_nonneg _)
  obtain ⟨B,hB,hne⟩ := hdiff
  obtain ⟨X,hx,Y,hy,ha,hd⟩ := variation f hA hB hne
  let I := (K ×ˢ K).filter (fun p => oneApart p.1 p.2)
  let D (p : Block × Block) := |f p.1-f p.2|
  have hxy : (X,Y) ∈ I := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ha⟩
  obtain ⟨⟨S,T⟩,hp,hmax⟩ := exists_max_image I D ⟨_,hxy⟩
  obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
  obtain ⟨hs,ht⟩ := mem_product.mp hp1
  have hp' : 0 < |f S-f T| :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hd)) (hmax _ hxy)
  have hw := contract hk f hs ht hp2 (L := |f S-f T|) (fun X hx Y hy h =>
    hmax (X,Y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩))
  rw [he S hs,he T ht,←mul_sub,abs_mul,abs_of_neg hm] at hw
  have := le_of_mul_le_mul_right hw hp'
  linarith

private abbrev Idx (U : Block) (k : ℕ) := ↥(U.powersetCard k)

private noncomputable def Dmat (U : Block) (k : ℕ) : Matrix (Idx U k) (Idx U k) ℝ :=
  Matrix.of fun a b => if Disjoint a.val b.val then 1 else 0

private noncomputable def penalty (U : Block) (k : ℕ) : ℝ :=
  (U.card-k-1).choose (k-1)

private noncomputable def Mmat (U : Block) (k : ℕ) :=
  Dmat U k + penalty U k • (1 : Matrix (Idx U k) (Idx U k) ℝ)

private lemma domain {X : Block} :
    (U.powersetCard k).filter (fun A => Disjoint X A) = (U \ X).powersetCard k := by
  ext A
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨hu,ha⟩,hd⟩
    exact ⟨fun i hi => mem_sdiff.mpr ⟨hu hi,disjoint_left.mp hd.symm hi⟩,ha⟩
  rintro ⟨hu,ha⟩
  exact ⟨⟨hu.trans sdiff_subset,ha⟩,disjoint_left.mpr fun _ he hi => (mem_sdiff.mp (hu hi)).2 he⟩

private lemma row_formula (f : Block → ℝ) (A : Idx U k) :
    (Mmat U k).mulVec (fun B => f B.val) A =
      neighbourSum U k f A.val + penalty U k * f A.val := by
  rw [Mmat,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  rw [mulVec_apply,dotProduct,neighbourSum,←domain,sum_filter,←sum_attach (U.powersetCard k)]
  change (∑ B : Idx U k, _ * f B.val) = (∑ B : Idx U k, if Disjoint A.val B.val then f B.val else 0)
  exact sum_congr rfl fun B _ => by simp [Dmat,row,ite_mul]

private lemma semidef (U : Block) (hk : 1 ≤ k) : (Mmat U k).PosSemidef := by
  have hh : (Dmat U k).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro A B
    simp [Dmat,disjoint_comm]
  have hs : (Mmat U k).IsHermitian :=
    hh.add (Matrix.isHermitian_one.smul (show IsSelfAdjoint (penalty U k) by simp [IsSelfAdjoint]))
  rw [hs.posSemidef_iff_eigenvalues_nonneg]
  intro i
  let v := hs.eigenvectorBasis i
  let f (A : Block) := if h : A ∈ U.powersetCard k then v.ofLp ⟨A,h⟩ else 0
  have hf : (fun A : Idx U k => f A.val) = v.ofLp := by
    funext A
    simp only [f,dite_eq_left A.property]
  have he : ∀ A ∈ U.powersetCard k, neighbourSum U k f A =
      (hs.eigenvalues i - penalty U k) * f A := by
    intro A hA
    have hm := row_formula f (⟨A,hA⟩ : Idx U k)
    rw [hf] at hm
    change (Mmat U k).mulVec (hs.eigenvectorBasis i).ofLp ⟨A,hA⟩ =
      neighbourSum U k f A + penalty U k * f A at hm
    rw [hs.mulVec_eigenvectorBasis,Pi.smul_apply,smul_eq_mul] at hm
    have hA' : f A = (hs.eigenvectorBasis i).ofLp ⟨A,hA⟩ := congrFun hf ⟨A,hA⟩
    rw [←hA'] at hm
    linarith
  have hne : ∃ X ∈ U.powersetCard k, f X ≠ 0 := by
    by_contra! hzero
    have hv : v.ofLp = 0 := by rw [←hf]; exact funext fun A => hzero _ A.property
    exact hs.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero _).mp hv)
  have hg := spectral_gap hk f _ he hne
  change -penalty U k ≤ hs.eigenvalues i - penalty U k at hg
  exact show (0:ℝ) ≤ hs.eigenvalues i by linarith

private noncomputable def ind (F : Family) (B : Block) : ℝ := if B ∈ F then 1 else 0

private def rest (F : Family) (A : Block) := F.filter (fun B => Disjoint A B)

private noncomputable def density (n k : ℕ) (F : Family) : ℝ :=
  (F.card : ℝ) / n.choose k

private lemma ind_sum {F : Family} (hf : F ⊆ U.powersetCard k) :
    (∑ A ∈ U.powersetCard k, ind F A) = F.card := by
  unfold ind
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hf]

private lemma rest_count {F : Family} (hf : F ⊆ U.powersetCard k) (A : Block) :
    neighbourSum U k (ind F) A = (rest F A).card := by
  unfold neighbourSum ind
  rw [sum_boole,←domain,filter_filter]
  have he : ((U.powersetCard k).filter (fun i => Disjoint A i ∧ i ∈ F)) = rest F A := by
    ext i
    simp only [rest,mem_filter]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨hf h.1,h.2,h.1⟩⟩
  rw [he]

private lemma total_count {F : Family} (hf : F ⊆ U.powersetCard k) :
    (∑ A ∈ U.powersetCard k, (↑(rest F A).card:ℝ)) =
      ((U.card-k).choose k:ℝ)*F.card := by
  simp only [rest,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ F, ((U.card-k).choose k:ℝ) := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨h1,h2⟩ := mem_powersetCard.mp (hf ha)
      have he : (U.powersetCard k).filter (fun i => Disjoint i A) = (U \ A).powersetCard k := by
        simpa only [disjoint_comm] using (domain (U := U) (X := A) (k := k))
      rw [sum_boole,he,card_powersetCard,card_sdiff_of_subset h1,h2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

private lemma centred_row {F : Family} (hf : F ⊆ U.powersetCard k) (β : ℝ) (A : Idx U k) :
    (Mmat U k).mulVec (fun B => ind F B.val - β) A =
      (rest F A.val).card + penalty U k*ind F A.val -
      β*(((U.card-k).choose k:ℝ)+penalty U k) := by
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp A.property
  rw [row_formula (fun S => ind F S - β),neighbourSum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset h1,h2,
    ←rest_count hf A.val,neighbourSum]
  ring

private lemma mean_rest (hk : 1 ≤ k) (hu : k ≤ U.card)
    {F : Family} (hf : F ⊆ U.powersetCard k) (hn : F.Nonempty) :
    ∃ A ∈ F, density U.card k F * (((U.card-k).choose k:ℝ)+penalty U k) ≤
      (rest F A).card + penalty U k := by
  let K := U.powersetCard k
  let β := density U.card k F
  let D : ℝ := (U.card-k).choose k
  let L := penalty U k
  let R (A : Block) := (rest F A).card + L*ind F A - β*(D+L)
  have he : β * (K.card:ℝ) = F.card := by
    have hc : 0 < (U.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hu
    unfold K β density
    rw [card_powersetCard,div_mul_cancel₀ _ hc.ne']
  have hsum : ∑ A ∈ K, R A = 0 := by
    unfold R K
    rw [sum_sub_distrib,sum_add_distrib,total_count hf,←mul_sum,ind_sum hf,
      sum_const,nsmul_eq_mul]
    change D * F.card + L * F.card - K.card * (β * (D + L)) = 0
    linear_combination -(D+L) * he
  have hpos : 0 ≤ ∑ A ∈ K, (ind F A - β) * R A := by
    rw [←sum_attach K]
    have h := (semidef U hk).dotProduct_mulVec_nonneg
      (fun i : Idx U k => ind F i.val - β)
    rw [dotProduct] at h
    simp only [star_trivial,centred_row hf] at h
    exact h
  simp only [sub_mul,sum_sub_distrib,←mul_sum,hsum,mul_zero,sub_zero] at hpos
  have hpos' : 0 ≤ ∑ A ∈ F, R A := by
    simp only [ind,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (show F ⊆ K from hf)] at hpos
    exact hpos
  by_contra! hneg
  have hl : (∑ A ∈ F, R A) < 0 := by
    apply sum_neg
    · intro A hA
      have ht : ↑(rest F A).card + L < β*(D+L) := hneg A hA
      simpa [R,ind,hA] using sub_neg.mpr ht
    exact hn
  exact hpos'.not_gt hl

variable {F : Family}

private lemma one_less (hk : 1 ≤ k) (hu : U.card = n) (hn : 2*k ≤ n)
    (hf : F ⊆ U.powersetCard k) (hf' : F.Nonempty) :
    ∃ A ∈ F, (↑(n-k:ℕ):ℝ)*(1-density (n-k) k (rest F A)) ≤
      n*(1-density n k F) := by
  obtain ⟨A,ha,hr⟩ := mean_rest hk (by omega) hf hf'
  let D : ℝ := (n-k).choose k
  let L := penalty U k
  have hp : 0 < D := by unfold D; exact_mod_cast Nat.choose_pos (by omega : k ≤ n-k)
  have hlo : (↑(n-k:ℕ):ℝ) * L = D*k := by
    unfold L D penalty
    rw [hu]
    have h := Nat.add_one_mul_choose_eq (n-k-1) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n-k),Nat.sub_add_cancel hk] at h
    exact_mod_cast h
  rw [hu] at hr
  have hrd : density n k F * (D+L) ≤ (rest F A).card + L := hr
  have ha' : (↑(n-k:ℕ):ℝ) + k = n := by exact_mod_cast Nat.sub_add_cancel (by omega : k ≤ n)
  have he : (↑(n-k:ℕ):ℝ) * (D+L) = n*D := by
    linear_combination hlo + D*ha'
  let β := density n k F
  have hh : β*(n*D) ≤ (↑(n-k:ℕ):ℝ)*(rest F A).card + D*k := by
    rw [←he,←hlo,mul_left_comm,←mul_add]
    exact mul_le_mul_of_nonneg_left hrd (by positivity)
  refine ⟨A,ha,?_⟩
  change (↑(n-k:ℕ):ℝ)*(1-(rest F A).card/D) ≤ n*(1-β)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  linear_combination hh + D*ha'

private lemma bounded_match (J : Family) (s : ℕ) :
    matchNum J ≤ s ↔ ∀ M ⊆ J, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ s := by
  simp [matchNum]

private lemma fewer_matches (hk : 1 ≤ k) (hf : F ⊆ U.powersetCard k)
    (hx : X ∈ F) (h : matchNum F ≤ s+1) : matchNum (rest F X) ≤ s := by
  rw [bounded_match]
  intro M hm hd
  have hx' : X ∉ M := by
    intro h'
    have hz : X = ∅ := disjoint_self.mp (mem_filter.mp (hm h')).2
    have hc := (mem_powersetCard.mp (hf hx)).2
    rw [hz,card_empty] at hc
    omega
  have hb : (insert X M).card ≤ s+1 := by
    refine (bounded_match F _).mp h _ (insert_subset hx (hm.trans (filter_subset _ _))) ?_
    intro A ha B hb hne
    rcases mem_insert.mp ha with rfl | hA <;> rcases mem_insert.mp hb with rfl | hB
    · contradiction
    · exact (mem_filter.mp (hm hB)).2
    · exact (mem_filter.mp (hm hA)).2.symm
    exact hd A hA B hB hne
  rw [card_insert_of_notMem hx'] at hb
  omega

private lemma reindex (hu : U.card = n) (hf : F ⊆ U.powersetCard k) :
    ∃ J ⊆ kSubsets n k, J.card = F.card ∧ matchNum J ≤ matchNum F := by
  let e : ↥U ≃ ↥(Icc 1 n) := Fintype.equivOfCardEq (by simp [hu])
  let p := e.extendSubtype
  have hmap (i : ℕ) (hi : i ∈ U) : p i ∈ Icc 1 n := by
    rw [show p i = (e ⟨i,hi⟩).val from Equiv.extendSubtype_apply_of_mem _ _ hi]
    exact (e ⟨i,hi⟩).property
  let f := Finset.image p
  let g := Finset.image p.symm
  have hp : Injective f := image_injective p.injective
  have hq : Injective g := image_injective p.symm.injective
  have hgf (A : Block) : g (f A) = A := by
    simp [g,f,image_image,comp_def]
  refine ⟨F.image f,?_,card_image_of_injective _ hp,?_⟩
  · intro T ht
    obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hf ha)
    apply mem_powersetCard.mpr
    refine ⟨?_,(card_image_of_injective _ p.injective).trans hc⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hmap _ (hs hi)
  rw [bounded_match]
  intro M hM hd
  rw [←card_image_of_injective _ hq]
  apply (bounded_match F _).mp le_rfl
  · intro T ht
    obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp (hM ha)
    rwa [hgf]
  intro S hS T hT hne
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hS
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hT
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hy
  exact disjoint_left.mp (hd _ ha _ hb (fun e => hne (congrArg g e))) hi
    (p.symm.injective he ▸ hj)

private lemma permitted {x : ℝ} (hu : U.card = n) (hf : F ⊆ U.powersetCard k)
    (hm : (matchNum F : ℝ) < x+1) :
    F.card ≤ emcMaxR n k x := by
  obtain ⟨J,hj,hc,hle⟩ := reindex hu hf
  rw [←hc,emcMaxR]
  exact le_sup (f := Finset.card) (b := J)
    (mem_filter.mpr ⟨mem_powerset.mpr hj,(Nat.cast_le.mpr hle).trans_lt hm⟩)

private lemma maximizer (n k s : ℕ) :
    ∃ J ⊆ kSubsets n k, matchNum J ≤ s ∧ emcMaxR n k s = J.card := by
  let W := @Finset.filter _ (fun F => (matchNum F : ℝ) < (s:ℝ)+1) (Classical.decPred _)
    (kSubsets n k).powerset
  have hn : W.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    have h0 : matchNum ∅ = 0 := by simp [matchNum]
    rw [h0,Nat.cast_zero]
    positivity
  obtain ⟨J,hj,he⟩ := exists_mem_eq_sup W hn Finset.card
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  have h : matchNum J < s+1 := by exact_mod_cast h2
  exact ⟨J,mem_powerset.mp h1,by omega,he⟩

-- Keep n-k*s unchanged as a member is removed. The stopping strip
-- x*n ≤ s < x*n+1 is exactly covered by the real threshold in emcMaxR.
private lemma deficit {α x : ℝ} {n₀ : ℕ} (ha : 0 < α) (ha' : α < 1) (hk : 1 ≤ k)
    (hx : 0 < x) (hx' : x < 1/(k:ℝ))
    (bound : ∀ r : ℕ, n₀ ≤ r → (emcMaxR r k (x*r) : ℝ) / r.choose k ≤ α)
    (s n : ℕ) (hn : k*s+max n₀ (2*k) ≤ n) (hs : x*n ≤ (s:ℝ))
    {U : Block} (hu : U.card = n) {F : Family} (hf : F ⊆ U.powersetCard k)
    (hm : matchNum F ≤ s) :
    ((n:ℝ)-k*s)*(1-α) ≤ (1-k*x)*(n*(1-density n k F)) := by
  have hkn : 2*k ≤ n := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hxs : 0 < 1-(k:ℝ)*x := sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hk0).mp hx')
  have base (hle : density n k F ≤ α) :
      ((n:ℝ)-k*s)*(1-α) ≤ (1-k*x)*(n*(1-density n k F)) := by
    calc
      _ ≤ ((n:ℝ)-k*(x*n))*(1-α) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hk0.le) _)
          (by linarith)
      _ = (1-k*x)*(n*(1-α)) := by ring
      _ ≤ _ := by gcongr
  by_cases hstop : (s:ℝ) < x*n+1
  · apply base
    have hl := permitted hu hf ((Nat.cast_le.mpr hm).trans_lt hstop)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans (bound n (by omega))
  by_cases hempty : F = ∅
  · apply base
    simp [hempty,density,ha.le]
  obtain ⟨A,hA,hstep⟩ := one_less hk hu hkn hf (nonempty_iff_ne_empty.mpr hempty)
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (hf hA)
  have hs0 : 1 ≤ s := by
    by_contra! hh
    have : s = 0 := by omega
    rw [this,Nat.cast_zero] at hstop
    exact hstop (by positivity)
  have hn' : k*(s-1)+max n₀ (2*k) ≤ n-k := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right k hs0
    omega
  have hs' : x*(↑(n-k:ℕ):ℝ) ≤ (↑(s-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n),Nat.cast_sub hs0,Nat.cast_one]
    nlinarith
  have hu' : (U \ A).card = n-k := by rw [card_sdiff_of_subset hsub,hu,hcard]
  have hf' : rest F A ⊆ (U \ A).powersetCard k := by
    rw [←domain]
    intro B hb
    exact mem_filter.mpr ⟨hf (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  have hm' := fewer_matches (s := s-1) hk hf hA (by rw [Nat.sub_add_cancel hs0]; exact hm)
  have ih := deficit ha ha' hk hx hx' bound (s-1) (n-k) hn' hs' hu' hf' hm'
  have hl : (↑(n-k:ℕ):ℝ)-k*(↑(s-1:ℕ):ℝ) = n-k*(s:ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n),Nat.cast_sub hs0,Nat.cast_one]
    ring
  rw [hl] at ih
  exact ih.trans (mul_le_mul_of_nonneg_left hstep hxs.le)
termination_by s

theorem prove_claim_36 : Audit.A3526.claim_36 := by
  intro α n₀ k x ha ha' hk hx hx' h y hxy hy
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hd : 0 < 1-(k:ℝ)*x := sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hk0).mp hx')
  rcases hy.eq_or_lt with rfl | hy'
  · refine ⟨k,?_⟩
    rintro n hn ⟨s,hs⟩
    rw [hs,div_self (sub_pos.mpr hx').ne',one_mul,add_sub_cancel]
    obtain ⟨F,hf,_,he⟩ := maximizer n k s
    rw [he]
    have hnk : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hc : F.card ≤ n.choose k := by simpa [kSubsets] using card_le_card hf
    exact (div_le_iff₀ hnk).mpr (by rw [one_mul]; exact_mod_cast hc)
  have hd' : 0 < 1-(k:ℝ)*y := sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hk0).mp hy')
  let N := max n₀ (2*k)
  refine ⟨⌈(N:ℝ)/(1-k*y)⌉₊,?_⟩
  rintro n hn ⟨s,hs⟩
  have hN := (div_le_iff₀ hd').mp (Nat.ceil_le.mp hn)
  have hn' : k*s+N ≤ n := by
    have h' : (k:ℝ)*s+N ≤ n := by rw [←hs]; linarith
    exact_mod_cast h'
  have hn0 : 0 < (n:ℝ) := by
    unfold N at hn'
    exact_mod_cast (by omega : 0 < n)
  have hu : (Icc 1 n).card = n := by simp
  obtain ⟨F,hf,hm,hf'⟩ := maximizer n k s
  have hs' : x*n ≤ (s:ℝ) := hs ▸ mul_le_mul_of_nonneg_right hxy hn0.le
  have hb := deficit ha ha' hk hx hx' h s n hn' hs' hu hf hm
  rw [hs,hf']
  have ht : α + (y-x)/(1/(k:ℝ)-x)*(1-α) = 1 - (1-k*y)*(1-α)/(1-k*x) := by
    have he := sub_pos.mpr hx'
    have hd'' : 0 < 1-x*k := by linarith
    field_simp
    ring
  rw [ht]
  change density n k F ≤ _
  rw [le_sub_comm,div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ hn0
  rw [←hs] at hb
  linear_combination hb

open Finset
open scoped Classical

private abbrev WeightedFamily := Finset (Finset ℕ)
variable {s m l t : ℕ}

private lemma last_cap {F : Fin (s+1) → WeightedFamily} (hc : isCrossDependent F)
    (hn : isNested F) (B : WeightedFamily) (hd : ∀ A ∈ B, ∀ D ∈ B, A ≠ D → Disjoint A D) :
    (B ∩ F (Fin.last s)).card ≤ s := by
  by_contra! h
  have he : Fintype.card (Fin (s+1)) ≤ Fintype.card ↥(B ∩ F (Fin.last s)) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le he
  apply hc
  exact ⟨fun i => (g i).val,
    fun i => hn i _ (Fin.le_last i) (mem_inter.mp (g i).property).2,
    fun i j hij => hd _ (mem_inter.mp (g i).property).1 _ (mem_inter.mp (g j).property).1
      (fun e => hij (g.injective (Subtype.ext e)))⟩

private lemma weighted_reindex (Y : Finset ℕ) {F : Fin (s+1) → WeightedFamily}
    (hs : ∀ i, F i ⊆ Y.powersetCard l) (hc : isCrossDependent F) (hn : isNested F) :
    ∃ J : Fin (s+1) → WeightedFamily, (∀ i, J i ⊆ kSubsets Y.card l) ∧ isCrossDependent J ∧
      isNested J ∧ ∀ i, (J i).card = (F i).card := by
  let e : ↥Y ≃ ↥(Icc 1 Y.card) := Fintype.equivOfCardEq (by simp)
  let p := e.extendSubtype
  let f := Finset.image p
  refine ⟨fun i => (F i).image f,?_,?_,?_,fun i => card_image_of_injective _
    (Finset.image_injective p.injective)⟩
  · intro i A hA
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
    obtain ⟨hu,hsize⟩ := mem_powersetCard.mp (hs i hT)
    refine mem_powersetCard.mpr ⟨?_,(card_image_of_injective _ p.injective).trans hsize⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [show p x = (e ⟨x,hu hx⟩).val from Equiv.extendSubtype_apply_of_mem _ _ (hu hx)]
    exact (e ⟨x,hu hx⟩).property
  · rintro ⟨g,hg,hd⟩
    choose T hT hf using fun i => mem_image.mp (hg i)
    apply hc
    refine ⟨T,hT,?_⟩
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (hd i j hij)
      (show p x ∈ g i by rw [←hf]; exact mem_image_of_mem _ hx)
      (show p x ∈ g j by rw [←hf]; exact mem_image_of_mem _ hy)
  · exact fun i j h => image_mono f (hn i j h)

private def firstSum (F : Fin (s+1) → WeightedFamily) (B : Fin t → Finset ℕ) :=
  ∑ i : Fin s, etaRV (F i.castSucc) B

private lemma local_limits (pointwise : claim_16) {F : Fin (s+1) → WeightedFamily}
    (hl : 1 ≤ l) (ht : t*l ≤ m) (hs : ∀ i, F i ⊆ kSubsets m l)
    (hc : isCrossDependent F) (hn : isNested F)
    {x : ℝ} (hx : 1 ≤ x) (hxs : x ≤ (s:ℝ)+1) (hxt : (s:ℝ)+x+1 ≤ t)
    (B : Fin t → Finset ℕ) (hb : B ∈ tMatchingSpace m l t) :
    let r := etaRV (F (Fin.last s)) B
    r ≤ s ∧ (x ≤ r → firstSum F B + s*x ≤ (s:ℝ)*t) ∧
      (r ≤ x → firstSum F B + r*((s:ℝ)+1+x-r) ≤ (s:ℝ)*t) := by
  let W := univ.image B
  obtain ⟨hb',hd⟩ := mem_filter.mp hb
  have hmem (i) : B i ∈ kSubsets m l := Fintype.mem_piFinset.mp hb' i
  have hi : Function.Injective B := by
    intro i j he
    by_contra hn'
    have hem : B j = ∅ := disjoint_self.mp (he ▸ hd i j hn')
    have hcard := (mem_powersetCard.mp (hmem j)).2
    rw [hem,card_empty] at hcard
    omega
  have hw : W ⊆ kSubsets m l := by
    intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hmem i
  have hsize : W.card = t := by rw [show W = univ.image B from rfl,card_image_of_injective _ hi,
    card_univ,Fintype.card_fin]
  have hd' : ∀ A ∈ W, ∀ D ∈ W, A ≠ D → Disjoint A D := by
    intro A hA D hD hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    exact hd i j (fun e => hne (congrArg B e))
  have hh := pointwise s l t x (s+1) (Icc 1 m) F W hx hxs (by simp) le_rfl hxt
    (by simpa using ht) hs hc hn hw hsize hd'
  let r := ((W ∩ F (Fin.last s)).card:ℝ)
  have hr : etaRV (F (Fin.last s)) B = r := by unfold etaRV r W; rw [inter_comm]
  have hsum : firstSum F B = ∑ i : Fin s, ((W ∩ F i.castSucc).card:ℝ) := by
    exact sum_congr rfl fun _ _ => by unfold etaRV W; rw [inter_comm]
  dsimp only
  rw [hr,hsum]
  refine ⟨by unfold r; exact_mod_cast last_cap hc hn W hd',?_,?_⟩
  · intro h
    unfold r at *
    linarith [hh.1 h]
  intro h
  have h' := hh.2 h
  rw [mul_div_cancel_left₀ _ (by positivity : (s:ℝ)+1 ≠ 0)] at h'
  unfold r
  linarith

-- We use the factor alpha in the variance estimate even for very
-- small families. Hence a quadratic tail bound suffices in all cases.
private lemma local_gain {s t x q α δ u r : ℝ}
    (_hs : 0 ≤ s) (ht : s+x+1 ≤ t) (hx : 1 ≤ x)
    (hq : x ≤ q) (hqs : q ≤ s+1) (hδ : 0 < δ)
    (hα : (α+2*δ)*t ≤ s*x/q)
    (hr : 0 ≤ r) (hrs : r ≤ s)
    (h1 : x ≤ r → u + s*x ≤ s*t)
    (h2 : r ≤ x → u + r*(s+1+x-r) ≤ s*t)
    (hh : |r-α*t| < δ*t) :
    u + ((1+δ)*q)*r ≤ s*t := by
  have hq0 : 0 < q := by linarith
  have hq1 := (le_div_iff₀ hq0).mp hα
  have hh1 := (abs_lt.mp hh).2
  have h3 : (r+δ*t)*q ≤ s*x := by
    apply le_trans _ hq1
    exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
  rcases le_total x r with h | h
  · have h4 : r ≤ t := by linarith
    linarith [h1 h,mul_le_mul_of_nonneg_left h4 (mul_pos hδ hq0).le]
  have h5 : s*x ≤ q*(s+1+x-q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hqs)]
  have h6 : r+δ*t ≤ s+1+x-q := by
    apply le_of_mul_le_mul_right _ hq0
    linarith
  have h7 : (1+δ)*q ≤ s+1+x-r := by
    linarith [mul_le_mul_of_nonneg_left (show q ≤ t by linarith) hδ.le]
  linarith [h2 h,mul_le_mul_of_nonneg_right h7 hr]

private lemma sum_events {Ω : Type} (S : Finset Ω)
    (f : Fin s → Ω → ℝ) (g : Ω → ℝ) (P : Ω → Prop)
    (a b c : ℝ) (ha : 0 ≤ a)
    (h : ∀ w ∈ S, (∑ i, f i w)+b*g w ≤ a + if P w then c else 0) :
    (∑ i, unifExp S (f i)) + b*unifExp S g ≤ a + c*unifProb S P := by
  by_cases hs : S.card = 0
  · simp [unifExp,unifProb,hs,ha]
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  let T := @filter _ P (Classical.decPred P) S
  have he (w : Ω) : (if P w then c else 0) = @ite ℝ (P w) (Classical.decPred P w) c 0 := by
    by_cases hp : P w <;> simp [hp]
  have hc := sum_le_sum (s := S) h
  rw [sum_add_distrib,sum_comm,←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_congr rfl (fun w _ => he w)] at hc
  have hsum : (∑ w ∈ S, @ite ℝ (P w) (Classical.decPred P w) c 0) = T.card*c := by
    rw [← @sum_filter _ _ _ _ P (Classical.decPred P) (fun _ => c)]
    rw [sum_const,nsmul_eq_mul]
  rw [hsum] at hc
  unfold unifExp unifProb
  rw [←sum_div,←mul_div_assoc,←add_div,←mul_div_assoc,div_le_iff₀ hn]
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  linarith

private lemma weighted_mean {Ω : Type} (S : Finset Ω)
    (f : Fin s → Ω → ℝ) (g : Ω → ℝ)
    {x q α δ : ℝ} (ht : s+x+1 ≤ (t:ℝ)) (hx : 1 ≤ x)
    (hq0 : 0 < q) (hqs : q ≤ s+1) (hδ : 0 < δ) (hα : (α+2*δ)*t ≤ s*x/q)
    (ha : 0 ≤ α) (hbig : 2*(1+δ) ≤ δ^3*t)
    (hg : unifExp S g = α*t)
    (htail : unifProb S (fun w => δ*t ≤ |g w - α*t|) ≤ 2*α*(1-α)/(δ^2*t))
    (hpoint : ∀ w ∈ S, let r := g w; let u := ∑ i, f i w
      0 ≤ r ∧ r ≤ s ∧ (x ≤ r → u + s*x ≤ (s:ℝ)*t) ∧
      (r ≤ x → u + r*((s:ℝ)+1+x-r) ≤ (s:ℝ)*t)) :
    (∑ i, unifExp S (f i)) + q*unifExp S g ≤ (s:ℝ)*t := by
  have hs : 0 ≤ (s:ℝ) := by positivity
  have ht0 : 0 < (t:ℝ) := by linarith
  by_cases hq : q < x
  · have h := sum_events S f g (fun _ => False) ((s:ℝ)*t) q 0 (by positivity) (by
      intro w hw
      obtain ⟨hr,hr',h1,h2⟩ := hpoint w hw
      rw [ite_eq_right (by simp : ¬False),add_zero]
      rcases le_total x (g w) with h | h
      · linarith [h1 h,mul_le_mul hr' hq.le hq0.le hs]
      have h' : q ≤ (s:ℝ)+1+x-g w := by linarith
      linarith [h2 h,mul_le_mul_of_nonneg_left h' hr])
    simpa using h
  let P (w : Ω) := δ*t ≤ |g w - α*t|
  have h := sum_events S f g P ((s:ℝ)*t) ((1+δ)*q) ((1+δ)*q*t) (by positivity) (by
    intro w hw
    obtain ⟨hr,hr',h1,h2⟩ := hpoint w hw
    split
    next =>
      have hu : (∑ i, f i w) ≤ (s:ℝ)*t := by
        rcases le_total x (g w) with h | h
        · exact le_trans (le_add_of_nonneg_right (by positivity)) (h1 h)
        exact le_trans (le_add_of_nonneg_right
          (mul_nonneg hr (show 0 ≤ (s:ℝ)+1+x-g w by linarith))) (h2 h)
      exact add_le_add hu (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    next hbad =>
      rw [add_zero]
      exact local_gain hs ht hx (le_of_not_gt hq) hqs hδ hα hr hr' h1 h2 (lt_of_not_ge hbad))
  have hsmall : (1+δ)*q*t * unifProb S P ≤ δ*q*(α*t) := by
    refine le_trans (mul_le_mul_of_nonneg_left htail (by positivity)) ?_
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have ha' : 2*α*(1-α) ≤ 2*α := by nlinarith
    apply le_trans (mul_le_mul_of_nonneg_left ha' (by positivity))
    linarith [mul_le_mul_of_nonneg_right hbig (show 0 ≤ q*(α*t) by positivity)]
  rw [hg] at h ⊢
  linarith

private lemma nested_bound (mean : claim_10) (pointwise : claim_16) : claim_15 := by
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨⌈2*(1+δ)/δ^3⌉₊,?_⟩
  intro s l t hs hl Y F hF hc hn ht x q α hx hxs hq hqs ha _ hlast hα hxt
  let y := max 1 x
  have hy : 1 ≤ y := le_max_left _ _
  have hys : y ≤ (s:ℝ)+1 := max_le (by simp) hxs
  have hyt : (s:ℝ)+y+1 ≤ t := by
    have ht' : (s:ℝ)+1 < t := by linarith
    have ht'' : s+1 < t := by exact_mod_cast ht'
    have ht2 : (s:ℝ)+2 ≤ t := by exact_mod_cast (show s+2 ≤ t by omega)
    unfold y
    rcases le_total 1 x with h | h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    linarith
  have hα' : (α+2*δ)*t ≤ s*y/q := by
    rw [show 2*δ = ε by unfold δ; ring]
    exact hα.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_max_right 1 x) (Nat.cast_nonneg _)) hq.le)
  have ht0 : 0 < (t:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have ht1 : 1 ≤ t := by exact_mod_cast ht0
  have hbig : 2*(1+δ) ≤ δ^3*t := by
    have hg := (div_le_iff₀ (show 0 < δ^3 by positivity)).mp (Nat.ceil_le.mp hs)
    have ht' : (s:ℝ) ≤ t := by linarith
    linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ δ^3 by positivity)]
  have hly : l ≤ Y.card := le_trans (by simpa using Nat.mul_le_mul_right l ht1) ht
  have hc0 : 0 < (Y.card.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hly
  obtain ⟨J,hJ,hcJ,hnJ,hsize⟩ := weighted_reindex Y hF hc hn
  let Ω := tMatchingSpace Y.card l t
  let X (i : Fin s) := etaRV (J i.castSucc) (t := t)
  let Z := etaRV (J (Fin.last s)) (t := t)
  have hmean (i : Fin (s+1)) :
      unifExp Ω (etaRV (J i)) = ((F i).card:ℝ)/Y.card.choose l * t := by
    have h := (mean Y.card l t hl ht1 ht _ (hJ i)).1
    rwa [hsize] at h
  have hlast' : ((F (Fin.last s)).card:ℝ)/Y.card.choose l = α := (div_eq_iff hc0.ne').mpr hlast
  have hg : unifExp Ω Z = α*t := (hmean _).trans (by rw [hlast'])
  have htail := (mean Y.card l t hl ht1 ht _ (hJ (Fin.last s))).2 δ hδ
  rw [hsize,hlast'] at htail
  have hw := weighted_mean Ω X Z hyt hy hq hqs hδ hα' ha hbig hg htail (by
    intro B hb
    exact ⟨Nat.cast_nonneg _,
      local_limits pointwise hl ht hJ hcJ hnJ hy hys hyt B hb⟩)
  have hxmean (i : Fin s) : unifExp Ω (X i) = ((F i.castSucc).card:ℝ)/Y.card.choose l * t :=
    hmean _
  rw [sum_congr rfl (fun i _ => hxmean i),←sum_mul,←sum_div,hg] at hw
  have he : (↑(F (Fin.last s)).card:ℝ) = α * Y.card.choose l := hlast
  rw [he]
  have hh := mul_le_mul_of_nonneg_right hw hc0.le
  field_simp at hh
  linarith

theorem prove_claim_15 : Audit.A3526.claim_15 :=
  nested_bound Audit.A3526.prove_claim_10 Audit.A3526.prove_claim_16

open Finset
open scoped Classical

private lemma replace_one {k r : ℕ} (hk : 1 ≤ k) {A C : Finset ℕ}
    (hA : A.card = k) (hC : C.card = k-1) (hs : C ⊆ A)
    (hr : ∀ i ∈ A, r < i) : shiftLt (insert r C) A := by
  have hn : r ∉ A := fun h => lt_irrefl _ (hr _ h)
  have hn' : r ∉ C := fun h => hn (hs h)
  let B := insert r C
  have hb : B.card = k := (card_insert_of_notMem hn').trans (by omega)
  refine ⟨k,hb,hA,fun h => hn (h ▸ mem_insert_self _ _),?_⟩
  intro i
  let t := A.orderEmbOfFin hA i
  have ht : r < t := hr _ (A.orderEmbOfFin_mem hA i)
  let f := fun j => j ≤ t
  have h1 : i.val+1 ≤ (A.filter f).card := by
    rw [←Fin.card_Iic]
    apply card_le_card_of_injOn (A.orderEmbOfFin hA) _ (A.orderEmbOfFin hA).injective.injOn
    exact fun j hj => mem_filter.mpr ⟨A.orderEmbOfFin_mem hA j,
      (A.orderEmbOfFin hA).monotone (mem_Iic.mp hj)⟩
  have h2 : (A.filter f).card ≤ (B.filter f).card := by
    have hu : A.filter f ⊆ C.filter f ∪ (A \ C) := by
      intro v hv
      obtain ⟨h1,h2⟩ := mem_filter.mp hv
      by_cases hv' : v ∈ C
      · exact mem_union_left _ (mem_filter.mpr ⟨hv',h2⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨h1,hv'⟩)
    have h := (card_le_card hu).trans (card_union_le _ _)
    rw [card_sdiff_of_subset hs,hA,hC] at h
    unfold B
    rw [filter_insert,ite_eq_left (show f r from ht.le),
      card_insert_of_notMem (fun hm => hn' (mem_filter.mp hm).1)]
    omega
  by_contra! h
  have h3 : B.filter f ⊆ (Iio i).image (B.orderEmbOfFin hb) := by
    intro v hv
    obtain ⟨hm,hle⟩ := mem_filter.mp hv
    obtain ⟨j,rfl⟩ := show v ∈ Set.range (B.orderEmbOfFin hb) by
      rw [range_orderEmbOfFin]; exact hm
    have hji : j < i := (B.orderEmbOfFin hb).lt_iff_lt.mp ((show _ ≤ t from hle).trans_lt h)
    exact mem_image.mpr ⟨j,mem_Iio.mpr hji,rfl⟩
  have h4 := (card_le_card h3).trans card_image_le
  rw [Fin.card_Iio] at h4
  omega

private lemma shadow_to_last {n k s : ℕ} (hk : 1 ≤ k) (hn : s+1 ≤ n)
    {F : Finset (Finset ℕ)} (hf : isInitial n k F) :
    shadow k (slice s F ∅) ⊆ slice s F {s+1} := by
  intro C hC
  obtain ⟨A,hA,hc⟩ := mem_biUnion.mp hC
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hA
  obtain ⟨hm,he⟩ := mem_filter.mp hv
  rw [sdiff_empty] at hc
  obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hc
  obtain ⟨hsub,hk'⟩ := mem_powersetCard.mp (hf.1 hm)
  have hlarge (i : ℕ) (hi : i ∈ V) : s+1 < i := by
    have h1 := (mem_Icc.mp (hsub hi)).1
    by_contra! hl
    have h2 : i ∈ V ∩ Icc 1 (s+1) := mem_inter.mpr ⟨hi,mem_Icc.mpr ⟨h1,hl⟩⟩
    rw [he] at h2
    exact notMem_empty _ h2
  have hmem : insert (s+1) C ∈ F :=
    hf.2 _ _ hm (insert_subset (mem_Icc.mpr ⟨by omega,hn⟩) (hs.trans hsub))
      (replace_one hk hk' hcard hs hlarge)
  refine mem_image.mpr ⟨insert (s+1) C,mem_filter.mpr ⟨hmem,?_⟩,?_⟩
  · ext i
    simp only [mem_inter,mem_insert,mem_Icc,mem_singleton]
    by_cases hi : i ∈ C
    · have := hlarge i (hs hi)
      omega
    simp [hi]; omega
  · rw [sdiff_singleton_eq_erase,erase_insert (fun h => lt_irrefl _ (hlarge _ (hs h)))]

private lemma slice_ground {n k s i : ℕ}
    {F : Finset (Finset ℕ)} (hf : F ⊆ kSubsets n k) :
    slice s F {i} ⊆ (Icc (s+2) n).powersetCard (k-1) := by
  intro C hC
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hC
  obtain ⟨hm,he⟩ := mem_filter.mp hA
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp (hf hm)
  have hi' : i ∈ A := (mem_inter.mp (he.symm ▸ mem_singleton_self i : i ∈ A ∩ Icc 1 (s+1))).1
  rw [mem_powersetCard,sdiff_singleton_eq_erase,card_erase_of_mem hi',hk]
  refine ⟨?_,rfl⟩
  intro v hv
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hv)
  have h3 : s+1 < v := by
    by_contra! h
    have hh : v ∈ A ∩ Icc 1 (s+1) := mem_inter.mpr ⟨hv,mem_Icc.mpr ⟨h1,h⟩⟩
    exact hne (mem_singleton.mp (he ▸ hh))
  exact mem_Icc.mpr ⟨h3,h2⟩

-- Use a smaller slack than epsilon to make all sizes integral without
-- disturbing the constant in the sufficient condition.
private lemma window {s k n : ℕ} {ε p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/12)
    (he : 4*p ≤ ε) (hs : 20 ≤ p*s) (hk : 2 ≤ k)
    (hf : n = ⌊(s:ℝ)+(1666/1000+ε)*s*(k-1:ℝ)⌋₊) :
    ∃ t : ℕ, t*(k-1) ≤ n-s-1 ∧ (1666/1000+p)*s-1 ≤ (t:ℝ) ∧
      (t:ℝ) ≤ 2*s ∧ (s:ℝ)+1 < t := by
  let u := ((1666:ℝ)/1000+p)*s
  let t := ⌊u⌋₊
  have hl : u-1 ≤ (t:ℝ) := by unfold t; linarith [Nat.lt_floor_add_one u]
  have hu : (t:ℝ) ≤ u := Nat.floor_le (show 0 ≤ u by unfold u; positivity)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs' : 0 ≤ (s:ℝ) := by positivity
  have h₁ : (t:ℝ) ≤ 2*s := by unfold u at hu; nlinarith
  have h₂ : (s:ℝ)+1 < t := by unfold u at hl; linarith
  refine ⟨t,?_,hl,h₁,h₂⟩
  have hc : (t:ℝ)+1 ≤ (1666/1000+ε)*s := by
    unfold u at hu
    linarith [mul_le_mul_of_nonneg_right he hs']
  have hle : t*(k-1)+s+1 ≤ n := by
    rw [hf]
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (by linarith : (1:ℝ) ≤ k))]
  omega

private lemma weight_ok {s t p q α : ℝ}
    (hp : 0 < p) (hs : 1 ≤ s) (hbig : 20 ≤ p*s)
    (ht : (1666/1000+p)*s-1 ≤ t) (hu : t ≤ 2*s) (_ht' : s+1 < t)
    (hq : 0 < q) (hq' : q ≤ s+1)
    (hα : q*α ≤ 1 + s*((1666:ℝ)/1000-1)/(1666/1000)) :
    (α+p/16)*t ≤ s*(t-s-1)/q := by
  have hs' : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : p/16*q*t ≤ p/16*(2*s)*(2*s) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : q ≤ 2*s) (by positivity))
      hu ht0.le (by positivity)
  apply (le_div_iff₀ hq).mpr
  linarith [mul_le_mul_of_nonneg_right hα ht0.le,mul_le_mul_of_nonneg_left ht hs'.le,
    mul_le_mul_of_nonneg_left hbig hs'.le]

private lemma sum_slices (s : ℕ) (F : Finset (Finset ℕ)) :
    (∑ i ∈ Icc 1 (s+1), (slice s F {i}).card) =
      (∑ i : Fin s, (slice s F {i.val+1}).card) + (slice s F {s+1}).card := by
  have he : (∑ i : Fin (s+1), (slice s F {i.val+1}).card) =
      ∑ i ∈ Icc 1 (s+1), (slice s F {i}).card := by
    apply sum_bij (fun i _ => i.val+1)
    · intro i _; rw [mem_Icc]; omega
    · intro i _ j _ h; exact Fin.ext (by omega)
    · intro i hi
      rw [mem_Icc] at hi
      exact ⟨⟨i-1,by omega⟩,mem_univ _,by simp only; omega⟩
    exact fun _ _ => rfl
  rw [←he,Fin.sum_univ_castSucc]
  rfl

private lemma translate (frankl : claim_5) (sizes : claim_25) (reduce : claim_41)
    (nested : claim_42) (ratios : claim_43) (weighted : claim_15) : claim_34 := by
  intro ε hε
  let p := min (ε/4) (1/12)
  have hp : 0 < p := lt_min (by positivity) (by norm_num)
  obtain ⟨s₁,h₁⟩ := weighted (p/16) (by positivity)
  obtain ⟨s₂,h₂⟩ := ratios ε hε
  refine ⟨max (max s₁ s₂) ⌈20/p⌉₊,?_⟩
  intro n k s hn hk hs hnk hs0 hfloor F hF hm q' lam β hlam hβ hq' hsh hfl hc
  have hk2 : 2 ≤ k := by
    by_contra! h
    have : k = 1 := by omega
    subst k
    have hns : n = s := by simpa using hfloor
    omega
  have hns : k ≤ n-s-1 := by
    have : k+s+1 ≤ n := by nlinarith
    omega
  have hs1 : s+1 ≤ n := by omega
  have hbig : 20 ≤ p*s := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (Nat.ceil_le.mp (by omega : ⌈20/p⌉₊ ≤ s))
  obtain ⟨t,ht,hlt,hut,hst⟩ := window hp (min_le_right _ _)
    (by linarith [show p ≤ ε/4 from min_le_left _ _]) hbig hk2 hfloor
  let c := (1666:ℝ)/1000
  have hc' : lam ≤ (s:ℝ)*(c-1)/(q'*c) := hc.elim id
    (h₂ n k s hn hk hs hnk (by omega) hfloor F hF hm q' lam β hlam hβ hq' hsh hfl)
  let N : ℝ := (n-s-1).choose (k-1)
  let A : ℝ := (slice s F {s+1}).card
  let D : ℝ := (slice s F ∅).card
  let H : ℝ := (shadow k (slice s F ∅)).card
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ n-s-1)
  have hH : 0 < H := by unfold H; rw [hsh]; exact mul_pos hlam hN
  have hD : 0 < D := by
    unfold D
    rw [hfl]
    exact mul_pos hβ (Nat.cast_pos.mpr (Nat.choose_pos hns))
  have hHA : H ≤ A := Nat.cast_le.mpr (card_le_card (shadow_to_last hk hs1 hF))
  have hA := hH.trans_le hHA
  have hq0 : 0 < q' := pos_of_mul_pos_left (show 0 < q'*H by rw [show q'*H = D from hq']; exact hD)
    hH.le
  have hDA : D ≤ s*A := by
    have hD' : D ≤ s*H := by unfold D H; exact_mod_cast frankl n k s hk hs F hF hm
    exact hD'.trans (mul_le_mul_of_nonneg_left hHA (Nat.cast_nonneg _))
  let Y := Icc (s+2) n
  let J (i : Fin (s+1)) := slice s F {i.val+1}
  have hJ (i : Fin (s+1)) : J i ⊆ Y.powersetCard (k-1) := slice_ground hF.1
  have hy : Y.card = n-s-1 := by unfold Y; rw [Nat.card_Icc]; omega
  have hAN : A ≤ N := by
    have hh := card_le_card (hJ (Fin.last s))
    rw [card_powersetCard,hy] at hh
    exact Nat.cast_le.mpr hh
  let α := A/N
  let q := 1+D/A
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ s+1 := by
    have := (div_le_iff₀ hA).mpr hDA
    unfold q
    linarith
  have hα : q*α ≤ 1 + s*(c-1)/c := by
    have hc0 : 0 < c := by unfold c; norm_num
    have hl : q'*lam ≤ s*(c-1)/c := by
      apply (le_div_iff₀ hc0).mpr
      linarith [(le_div_iff₀ (mul_pos hq0 hc0)).mp hc']
    have hd : D/N = q'*lam := by
      apply (div_eq_iff hN.ne').mpr
      rw [mul_assoc,←show H = lam*N from hsh]
      exact hq'.symm
    have he : q*α = A/N + D/N := by unfold q α; field_simp
    rw [he,hd]
    exact add_le_add ((div_le_one hN).mpr hAN) hl
  have hweight := weight_ok hp (show (1:ℝ) ≤ s by exact_mod_cast hs) hbig hlt hut hst hq hq1 hα
  obtain ⟨hnest,hcross⟩ := nested n k s hk hs F hF hm
  have heq : ((J (Fin.last s)).card:ℝ) = α*(Y.card.choose (k-1):ℝ) := by
    rw [hy]
    exact (div_mul_cancel₀ _ hN.ne').symm
  have hall := h₁ s (k-1) t (by omega) (by omega) Y J hJ hcross hnest
    (by rwa [hy]) ((t:ℝ)-s-1) q α (by linarith) (by linarith) hq hq1
    (div_nonneg hA.le hN.le) ((div_le_one hN).mpr hAN) heq hweight (by linarith)
  rw [hy] at hall
  have hqA : q*A = A+D := by unfold q; rw [add_mul,one_mul,div_mul_cancel₀ _ hA.ne']
  change (∑ i : Fin s, ((slice s F {i.val+1}).card:ℝ)) + q*A ≤ s*N at hall
  rw [hqA,←add_assoc] at hall
  rw [← (sizes n k s hk hs hnk).2.1]
  apply reduce n k s hk hs hnk F hF.1
  rw [sum_slices]
  unfold A D N at hall
  exact_mod_cast hall

theorem prove_claim_34 : Audit.A3526.claim_34 :=
  translate Audit.A3526.prove_claim_5 Audit.A3526.prove_claim_25
    Audit.A3526.prove_claim_41 Audit.A3526.prove_claim_42 Audit.A3526.prove_claim_43
    prove_claim_15

end Sub.S8295
