import Mathlib
import Audit.A3375

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8342

open Audit.A3375

open Finset Real
open scoped Classical

-- Give each edge the same auxiliary label. Simplicity ensures the
-- projection forgets no edge and preserves the intersection counts.
private def tag (A : EFV) : RE := (A,0)
private def tagged (H : EFH) : RH := H.image tag

variable {V : EFV} {H : EFH} {k n t : ℕ}

private lemma tag_inj : Function.Injective tag := fun _ _ h => congrArg Prod.fst h

private lemma tag_size (H : EFH) : (tagged H).card = H.card :=
  card_image_of_injective _ tag_inj

private lemma tagged_at {e : RE} (h : e ∈ tagged H) : e.1 ∈ H ∧ e = tag e.1 := by
  obtain ⟨E,hE,rfl⟩ := mem_image.mp h
  exact ⟨hE,rfl⟩

private lemma tag_base (hv : onV V H) (hl : linearH H) : rbase V.card V (tagged H) := by
  have hi : Set.InjOn Prod.fst (tagged H : Set RE) := by
    intro e he f hf h
    exact (tagged_at he).2.trans ((congrArg tag h).trans (tagged_at hf).2.symm)
  refine ⟨rfl,⟨fun e he => hv _ (tagged_at he).1,?_⟩,hi⟩
  exact fun e he f hf hne => hl _ (tagged_at he).1 _ (tagged_at hf).1
    (fun h => hne (hi he hf h))

private lemma tag_filter (H : EFH) (p : EFV → Prop) [DecidablePred p] :
    ((tagged H).filter (fun e => p e.1)).card = (H.filter p).card := by
  unfold tagged
  rw [filter_image,card_image_of_injective _ tag_inj]
  rfl

private lemma tag_use {e f : EFV} (h : ruse V.card (tagged H) (tag e) (tag f)) :
    useEF V H e f := by
  have hs (g : EFV) (u : EFV) (hu : u ∈ nbrE H g) : tag u ∈ redges (tagged H) (tag g) := by
    obtain ⟨hm,hne,hd⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_image_of_mem _ hm,tag_inj.ne hne,
      not_disjoint_iff_nonempty_inter.mp (fun h' => hd h'.symm)⟩
  have sub : (nbrE H e ∩ nbrE H f).image tag ⊆
      redges (tagged H) (tag e) ∩ redges (tagged H) (tag f) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mem_inter.mpr ⟨hs _ _ (mem_inter.mp hv).1,hs _ _ (mem_inter.mp hv).2⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ tag_inj] at hc
  exact ⟨fun he => h.1 (congrArg tag he),not_disjoint_iff_nonempty_inter.mpr h.2.1,
    (Nat.add_le_add_right hc 2).trans h.2.2⟩

private lemma via_split (partition : claim_14) (hv : onV V H) (hl : linearH H)
    {A : EFH} (ha : A ⊆ H) (hsize : 4*(H.card-V.card) ≤ A.card)
    (hgood : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬Disjoint e f → useEF V H e f) :
    doubleH H V.card := by
  refine partition V H hv hl A (H \ A) disjoint_sdiff (union_sdiff_of_subset ha) ?_ hgood
  have := card_sdiff_add_card_eq_card ha
  omega

private def packing (H : RH) (M : Finset RH) :=
  (∀ B ∈ M, B ⊆ H ∧ B.card = 2 ∧ rmatch B) ∧
    ∀ B ∈ M, ∀ A ∈ M, B ≠ A → Disjoint B A

private lemma maximal_matching (H : RH) : ∃ M, rmaximal H M := by
  let S := H.powerset.powerset.filter (packing H)
  obtain ⟨M,hM,hmax⟩ := exists_max_image S Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [packing]⟩⟩
  obtain ⟨hm,hb,hd⟩ := mem_filter.mp hM
  refine ⟨M,hb,hd,?_⟩
  intro B he hc hr
  by_contra! h
  have hn : B ∉ M := by
    intro hg
    have := disjoint_self.mp (h _ hg)
    have hp : B = ∅ := this
    rw [hp,card_empty] at hc
    omega
  have hi : insert B M ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
      (mem_powerset.mpr he) (mem_powerset.mp hm)),?_,?_⟩
    · intro A ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨he,hc,hr⟩
      exact hb _ ha
    intro A ha C hC hne
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hC with rfl | hC'
    · contradiction
    · exact (h _ hC').symm
    · exact h _ ha'
    exact hd _ ha' _ hC' hne
  have := hmax _ hi
  rw [card_insert_of_notMem hn] at this
  omega

private lemma enough_pairs (obs : claim_12) (hv : onV V H) (hl : linearH H)
    {M : Finset RH} (hm : rmaximal (tagged H) M) (ht : t+V.card = H.card)
    (hs : t ≤ M.card) : doubleH H V.card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card M by simpa using hs)
  have h2 (i : Fin t) : ∃ a b : RE, a ≠ b ∧ (e i).val = {a,b} :=
    card_eq_two.mp (hm.1 _ (e i).property).2.1
  choose a b hne he using h2
  have ha (i) : a i ∈ (e i).val := by rw [he]; simp
  have hb (i) : b i ∈ (e i).val := by rw [he]; simp
  have hmem {i : Fin t} {u : RE} (hu : u ∈ (e i).val) := (hm.1 _ (e i).property).1 hu
  have unique {i j : Fin t} {u v : RE} (hu : u ∈ (e i).val) (hv : v ∈ (e j).val)
      (eq : u.1 = v.1) : i=j ∧ u=v := by
    have hEq := (tagged_at (hmem hu)).2.trans ((congrArg tag eq).trans
      (tagged_at (hmem hv)).2.symm)
    refine ⟨?_,hEq⟩
    by_contra hn
    exact disjoint_left.mp (hm.2.1 _ (e i).property _ (e j).property
      (fun h => hn (e.injective (Subtype.ext h)))) hu (hEq.symm ▸ hv)
  apply obs V H hv hl
  refine ⟨t,ht,fun i => (a i).1,fun i => (b i).1,
    fun i j h => (unique (ha i) (ha j) h).1,fun i j h => (unique (hb i) (hb j) h).1,?_,?_⟩
  · intro i j h
    obtain ⟨rfl,h'⟩ := unique (ha i) (hb j) h
    exact hne _ h'
  exact fun i => ⟨(tagged_at (hmem (ha i))).1,(tagged_at (hmem (hb i))).1,
    (hm.1 _ (e i).property).2.2 _ (ha i) _ (hb i) (hne i)⟩

private lemma useful_pairs (prop : claim_13) (hv : onV V H) (hl : linearH H)
    {P : RH} (hp : P ⊆ tagged H) (ht : t = H.card-V.card)
    (h : rpairs V.card (tagged H) P t) : doubleH H V.card := by
  obtain ⟨x,hx,hdis,huse⟩ := h
  let pos (i : Fin t) (b : Bool) := 2*i.val + b.toNat
  have hi (i b) : pos i b < 2*t := by cases b <;> simp [pos]; omega
  have hh (i b) := tagged_at (hp (hx _ (hi i b)))
  let f (i : Fin t) (b : Bool) := (x (pos i b)).1
  have neq (i j : Fin t) (b d : Bool) (hne : (i,b) ≠ (j,d)) :
      pos i b ≠ pos j d := by
    simp only [Ne,Prod.mk.injEq] at hne
    cases b <;> cases d <;> simp [pos] at * <;> omega
  refine prop V H hv hl t ht f (fun i b => (hh i b).1) ?_ ?_ ?_
  · rintro ⟨i,b⟩ ⟨j,d⟩ h
    by_contra hn
    exact (hdis _ (hi i b) _ (hi j d) (neq _ _ _ _ hn)).1
      ((hh i b).2.trans ((congrArg tag h).trans (hh j d).2.symm))
  · intro i j b d hn
    exact not_disjoint_iff_nonempty_inter.mpr (hdis _ (hi i b) _ (hi j d) (neq _ _ _ _ hn)).2
  intro i
  apply tag_use
  unfold f
  rw [←(hh i false).2,←(hh i true).2]
  exact huse i.val i.isLt

private def below (H : EFH) (k : ℕ) := H.filter (fun e => e.card < k)
private def level (H : EFH) (k : ℕ) := H.filter (fun e => e.card = k)
private def upto (H : EFH) (k : ℕ) := H.filter (fun e => e.card ≤ k)

private lemma minimum_index (hn : 1000000 ≤ n) : ∃ k, rminK n k ∧ rk n k := by
  have he : ∃ i : ℕ, 0 < i ∧ n ≤ i^2+i+1 := ⟨n,by omega,by nlinarith⟩
  let k := Nat.find he
  have hk : 0 < k ∧ n ≤ k^2+k+1 := Nat.find_spec he
  have hmin (i : ℕ) (hi : 0 < i) (hlt : i < k) : i^2+i+1 < n :=
    lt_of_not_ge fun h => Nat.find_min he hlt ⟨hi,h⟩
  have hk' : 2 ≤ k := by
    by_contra! h
    have : k=1 := by omega
    rw [this] at hk
    omega
  refine ⟨k,⟨hk.1,hk.2,hmin⟩,?_,hk.2⟩
  have hm := hmin (k-1) (by omega) (by omega)
  have hi : (↑(k-1:ℕ):ℤ)^2+(↑(k-1:ℕ):ℤ)+1 < n := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hi
  exact_mod_cast (show (k:ℤ)^2+2 ≤ (n:ℤ)+k by nlinarith)

private lemma window_bound (hn : 1000000 ≤ n) (hr : rk n k) :
    1000 ≤ Real.sqrt n ∧ (k:ℝ) ≤ Real.sqrt n+1 ∧
    (n:ℝ)-1 ≤ (k:ℝ)^2+k := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have hs := Real.sqrt_nonneg (n:ℝ)
  have hk : (k:ℝ)^2+2 ≤ (n:ℝ)+k := by exact_mod_cast hr.1
  have hk' : (n:ℝ) ≤ (k:ℝ)^2+k+1 := by exact_mod_cast hr.2
  refine ⟨by nlinarith,?_,by linarith⟩
  by_contra! he
  nlinarith [mul_lt_mul_of_pos_right he (show 0 < (k:ℝ) by linarith)]

-- Charge each short edge a deficit of at most one percent, and each
-- edge of size exactly k a deficit of at most 2k in ordered pairs.
private lemma volume (hv : onV V H) (hl : linearH H) (hn : 1000000 ≤ V.card)
    (hr : rk V.card k) {δ : ℝ} (hd : δ ≤ 1/1000)
    (hbig : ∀ e ∈ H, (1-δ)*Real.sqrt V.card ≤ e.card) :
    ((H.card:ℝ)-V.card)*(V.card-1:ℝ) ≤
      (below H k).card * ((V.card-1:ℝ)/100) + (level H k).card * (2*(k:ℝ)) := by
  let x := Real.sqrt V.card
  let L := (V.card:ℝ)-1
  obtain ⟨hx,hk,hk'⟩ := window_bound hn hr
  have hx2 : x^2 = V.card := Real.sq_sqrt (by positivity)
  have hx' : 1000 ≤ x := hx
  have step (e : EFV) (he : e ∈ H) :
      L ≤ 2*realPairsEF e.card + (if e.card < k then L/100 else 0) +
        (if e.card = k then 2*(k:ℝ) else 0) := by
    have he' : (1-δ)*x ≤ e.card := hbig _ he
    unfold realPairsEF
    rcases lt_trichotomy e.card k with h | h | h
    · have hb : (999/1000:ℝ)*x ≤ e.card := by
        linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ x by linarith)]
      rw [ite_eq_left h,ite_eq_right h.ne]
      unfold L
      nlinarith [mul_self_le_mul_self (show 0 ≤ 999/1000*x by positivity) hb,
        mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (e.card:ℝ)-1 by linarith),
        mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x by linarith)]
    · rw [h,ite_eq_right (lt_irrefl k),ite_eq_left rfl]
      unfold L
      nlinarith
    · rw [ite_eq_right h.not_gt,ite_eq_right h.ne.symm]
      have hm : (k:ℝ)+1 ≤ e.card := by exact_mod_cast h
      unfold L
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have total := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at total
  have hvol := volBoundEF hv hl
  unfold realPairsEF at hvol total
  unfold L at total
  unfold below level
  linarith

private lemma volume_cases (hv : onV V H) (hl : linearH H) (hn : 1000000 ≤ V.card)
    (hr : rk V.card k) {δ : ℝ} (hd : δ ≤ 1/1000)
    (hbig : ∀ e ∈ H, (1-δ)*Real.sqrt V.card ≤ e.card) :
    4*(H.card-V.card) ≤ (upto H k).card ∧
      (4*(H.card-V.card) ≤ (below H k).card ∨
        Real.sqrt V.card*(below H k).card/15 < (level H k).card) := by
  have h := volume hv hl hn hr hd hbig
  obtain ⟨hx,hk,_⟩ := window_bound hn hr
  let x := Real.sqrt V.card
  let L := (V.card:ℝ)-1
  let A := ((below H k).card:ℝ)
  let B := ((level H k).card:ℝ)
  have hu : (upto H k).card = (below H k).card + (level H k).card := by
    have he : upto H k = below H k ∪ level H k := by
      ext e
      simp only [upto,below,level,mem_filter,mem_union]
      grind
    rw [he]
    exact card_union_of_disjoint (disjoint_left.mpr fun e he he' =>
      (mem_filter.mp he).2.ne (mem_filter.mp he').2)
  rw [hu]
  by_cases hle : H.card ≤ V.card
  · exact ⟨by omega,.inl (by omega)⟩
  have hx' : 1000 ≤ x := hx
  have hk' : (k:ℝ) ≤ x+1 := hk
  have hs : x^2 = V.card := Real.sq_sqrt (by positivity)
  have hp : 0 < L := by unfold L; nlinarith
  have ha : 0 ≤ A := Nat.cast_nonneg _
  have hb : 0 ≤ B := Nat.cast_nonneg _
  have hsmall : 8*(k:ℝ) ≤ L := by unfold L; nlinarith
  have hlarge : 2*k*x ≤ 3*L := by unfold L; nlinarith
  let t := ((↑(H.card-V.card:ℕ)):ℝ)
  have he : t*L ≤ A*(L/100) + B*(2*(k:ℝ)) := by
    unfold t
    rw [Nat.cast_sub (by omega : V.card ≤ H.card)]
    exact h
  constructor
  · have hle : 4*t ≤ A+B := by
      apply le_of_mul_le_mul_right _ hp
      linarith [mul_le_mul_of_nonneg_left hsmall hb,mul_nonneg ha hp.le]
    unfold t A B at hle
    exact_mod_cast hle
  by_cases hlt : 4*(H.card-V.card) ≤ (below H k).card
  · exact .inl hlt
  right
  have ht : A < 4*t := by unfold A t; exact_mod_cast lt_of_not_ge hlt
  have hin : A*L/5 < B*(2*(k:ℝ)) := by
    linarith [mul_lt_mul_of_pos_right ht hp,mul_nonneg ha hp.le]
  change x*A/15 < B
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith [mul_lt_mul_of_pos_right hin (show 0 < x by linarith),
    mul_le_mul_of_nonneg_left hlarge hb]

private noncomputable def commonScale (f g : ℝ → ℝ) (x : ℝ) :=
  min (1/1000000) (min (f x) (g x))

private lemma common_ok {f g : ℝ → ℝ} (hf : rvalid f) (hg : rvalid g) :
    tierE (commonScale f g) := by
  constructor
  · intro x hx
    obtain ⟨h1,h2⟩ := hx
    exact ⟨lt_min (by norm_num) (lt_min (hf.1 x h1 h2).1 (hg.1 x h1 h2).1),
      (min_le_left _ _).trans (by norm_num)⟩
  intro x y hx hy h
  exact min_le_min le_rfl (min_le_min (hf.2 x y hx.1 h hy.2) (hg.2 x y hx.1 h hy.2))

private lemma join_scales {f g : ℝ → ℝ} {N : ℕ} {δ : ℝ}
    (h1 : lessE (commonScale f g) (1/N) δ)
    (h2 : lessE (commonScale f g) δ 1) :
    rtiers f [[ri N],[δ],[1]] ∧ rtiers g [[ri N],[δ],[1]] ∧
    1000000 ≤ N ∧ 0 < δ ∧ δ ≤ 1/1000 := by
  obtain ⟨⟨hN,hN'⟩,⟨hd,hd'⟩,hu⟩ := h1
  have hl := h2.2.2
  simp only [commonScale,le_min_iff] at hu hl
  have hp : 0 < (N:ℝ) := lt_of_not_ge (fun h => by
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    simp [this] at hN)
  have hb : 1000000 ≤ (N:ℝ) := by
    have hh := (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<1000000)).mp hu.1
    linarith
  have htf : rtiers f [[ri N],[δ],[1]] := by
    simp [rtiers,ri,hd,hd',hl.2.1]
    exact ⟨⟨Nat.cast_pos.mp hp,by simpa using hN'⟩,by simpa using hu.2.1⟩
  have htg : rtiers g [[ri N],[δ],[1]] := by
    simp [rtiers,ri,hd,hd',hl.2.2]
    exact ⟨⟨Nat.cast_pos.mp hp,by simpa using hN'⟩,by simpa using hu.2.2⟩
  exact ⟨htf,htg,by exact_mod_cast hb,hd,by linarith [hl.1]⟩

private lemma large_edges (obs : claim_12) (pairs : claim_13) (part : claim_14)
    (useful : claim_15) (greedy : claim_45) : claim_11 := by
  obtain ⟨f,hf,huse⟩ := useful
  obtain ⟨g,hg,hgreedy⟩ := greedy
  refine ⟨commonScale f g,common_ok hf hg,?_⟩
  intro N δ h1 h2 V hn H hv hl hbig
  obtain ⟨htf,htg,hN,hd,hδ⟩ := join_scales h1 h2
  have hn' := hN.trans hn
  obtain ⟨k,hmin,hr⟩ := minimum_index hn'
  have hb := tag_base hv hl
  have hh : rbig (tagged H) V.card δ := fun e he => hbig _ (tagged_at he).1
  have hless : (rless (tagged H) k).card = (below H k).card :=
    tag_filter H (fun e => e.card < k)
  have main (e : EFV) (he : e ∈ H) (hke : e.card ≤ k)
      (u : EFV) (hu : u ∈ H) (hku : u.card ≤ k)
      (hne : e ≠ u) (hi : ¬ Disjoint e u)
      (hcase : e.card < k ∨ (below H k).card ≤ 300) : useEF V H e u := by
    obtain ⟨w,hw⟩ := not_disjoint_iff_nonempty_inter.mp hi
    apply tag_use
    refine huse N V.card k δ htf hn hmin.1 hr V (tagged H) hb hh (tag e)
      (mem_image_of_mem _ he) (tag u) (mem_image_of_mem _ hu) (tag_inj.ne hne)
      hke hku w hw ?_
    rcases hcase with h | h
    · exact .inl h
    right; right
    have hc : rdeg (rless (tagged H) k) w ≤ 300 :=
      (card_filter_le _ _).trans (hless.le.trans h)
    have hc' : (rdeg (rless (tagged H) k) w:ℝ) ≤ 300 := by exact_mod_cast hc
    exact hc'.trans ((le_div_iff₀ (by positivity : 0 < 3*δ)).mpr (by linarith))
  obtain ⟨hall,hcases⟩ := volume_cases hv hl hn' hr hδ hbig
  by_cases hsmall : (below H k).card ≤ 300
  · apply via_split part hv hl (filter_subset _ _) hall
    intro e he u hu hne hdis
    exact main e (mem_filter.mp he).1 (mem_filter.mp he).2 u (mem_filter.mp hu).1
      (mem_filter.mp hu).2 hne hdis (.inr hsmall)
  rcases hcases with hs | hs
  · apply via_split part hv hl (filter_subset _ _) hs
    intro e he u hu hne hdis
    exact main e (mem_filter.mp he).1 (mem_filter.mp he).2.le u (mem_filter.mp hu).1
      (mem_filter.mp hu).2.le hne hdis (.inl (mem_filter.mp he).2)
  by_cases hex : H.card ≤ V.card
  · apply via_split part hv hl (A := ∅) (empty_subset _) (by omega)
    simp
  obtain ⟨M,hm⟩ := maximal_matching (tagged H)
  by_cases hlong : H.card-V.card ≤ M.card
  · exact enough_pairs obs hv hl hm (by omega) hlong
  have he : V.card < (tagged H).card := by rw [tag_size]; omega
  have hpop : Real.sqrt V.card * (rless (tagged H) k).card / 15 <
      ((tagged H).filter (fun e => e.1.card=k)).card := by
    rw [hless,tag_filter H (fun e => e.card=k)]
    exact hs
  have hshort : M.card < (tagged H).card - V.card := by rw [tag_size]; omega
  have hpair := hgreedy N V.card k δ htg hn V (tagged H) hb hh he hmin
    (by rw [hless]; omega) hpop M hm hshort
  exact useful_pairs pairs hv hl (filter_subset _ _) (by rw [tag_size]) hpair

theorem prove_claim_11 : Audit.A3375.claim_11 :=
  large_edges Audit.A3375.prove_claim_12 Audit.A3375.prove_claim_13
    Audit.A3375.prove_claim_14 Audit.A3375.prove_claim_15 Audit.A3375.prove_claim_45

open Finset

-- A cut edge through w outside S has its other endpoint in S.
private lemma crossing_degree {V S : RV} {G : RH} {w : ℕ}
    (hg : rgraph V G) (hw : w ∉ S)
    (hc : ∀ e ∈ G, (e.1 ∩ S).Nonempty) : rdeg G w ≤ S.card := by
  rw [← rnbr_graph hg]
  apply card_le_card
  intro y hy
  obtain ⟨hne,e,he,hew,hey⟩ := rnbr_mem.mp hy
  obtain ⟨x,hx⟩ := hc e he
  obtain ⟨hx,hS⟩ := mem_inter.mp hx
  rw [rtwo_mem (hg.2 e he) hew hey hne.symm, mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact (hw hS).elim
  · exact hS

private lemma cover_cut (G : RH) (S T : RV) :
    ((rcut G S T).card : ℤ) ≤ ∑ t ∈ T, (rdeg (rcut G S T) t : ℤ) := by
  have h : rcut G S T ⊆ T.biUnion (rstarAt (rcut G S T)) := by
    intro e he
    obtain ⟨x,hx⟩ := (mem_filter.mp he).2.2
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).2,mem_filter.mpr ⟨he,(mem_inter.mp hx).1⟩⟩
  have hh : (rcut G S T).card ≤ ∑ t ∈ T, rdeg (rcut G S T) t :=
    (card_le_card h).trans card_biUnion_le
  exact_mod_cast hh

private lemma large_side {n ρ s t : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1/100)
    (hn : 0 ≤ n) (hs : (1-5*ρ)*n < s) (hst : s + t ≤ n) :
    t * (2*ρ*n) ≤ s * (ρ*n/4) := by
  have h : 8*t ≤ s := by linarith [mul_le_mul_of_nonneg_right hr' hn]
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ρ*n)]

-- The two cut estimates in the proof of Lemma 10.4, Claim 1.
private lemma dense_factor (factor : claim_10) {W : RV} {K : RH}
    {h : ℕ → ℤ} {n ρ : ℝ} (hg : rgraph W K)
    (hn : (W.card : ℝ) ≤ n) (hr : 0 < ρ) (hr' : ρ ≤ 1/100)
    (hd : ∀ w ∈ W, (1-3*ρ)*n ≤ rdeg K w ∧
      ρ*n/4 ≤ (h w : ℝ)-1 ∧ (h w : ℝ) ≤ 2*ρ*n) :
    ∃ B ⊆ K, ∀ w ∈ W, h w - 1 ≤ (rdeg B w : ℤ) ∧ (rdeg B w : ℤ) ≤ h w := by
  have h0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have bounds (w : ℕ) (hw : w ∈ W) :
      0 ≤ h w - 1 ∧ h w - 1 < h w ∧ h w ≤ rdeg K w := by
    obtain ⟨hd',hl,hu⟩ := hd w hw
    have hb : (1:ℝ) ≤ h w := by linarith [mul_nonneg hr.le h0]
    have hu' : (h w : ℝ) ≤ rdeg K w := by
      linarith [mul_le_mul_of_nonneg_right hr' h0]
    have hb' : (1:ℤ) ≤ h w := by exact_mod_cast hb
    exact ⟨by omega,by omega,by exact_mod_cast hu'⟩
  apply (factor W K hg h (fun w => h w - 1) bounds).mpr
  intro S hs T ht hst
  have he := cover_cut K S T
  have hk : rcut K S T ⊆ K := filter_subset _ _
  by_cases hc : (S.card : ℝ) ≤ (1-5*ρ)*n
  · have hp : 0 ≤ ∑ s ∈ S, h s :=
      sum_nonneg fun s hS => by have := (bounds s (hs hS)).1; omega
    apply he.trans
    apply le_add_of_nonneg_of_le hp
    apply sum_le_sum
    intro t hT
    have hc' := crossing_degree (S := S) (rgraph_sub hg hk)
      (show t ∉ S from fun h => disjoint_left.mp hst h hT)
      (fun _ h => (mem_filter.mp h).2.1)
    obtain ⟨hd',_,hu⟩ := hd t (ht hT)
    have hreal : (S.card : ℝ) + (h t : ℝ) ≤ rdeg K t := by linarith
    have hint : (S.card : ℤ) + h t ≤ rdeg K t := by exact_mod_cast hreal
    omega
  have hcard := card_le_card (union_subset hs ht)
  rw [card_union_of_disjoint hst] at hcard
  have hd' : (S.card:ℝ) + T.card ≤ n :=
    le_trans (by exact_mod_cast hcard : (S.card:ℝ) + T.card ≤ W.card) hn
  have hsum : (∑ t ∈ T, (h t-1)) ≤ ∑ s ∈ S, h s := by
    have hmul := large_side hr hr' h0 (lt_of_not_ge hc) hd'
    have hl : (∑ t ∈ T, ((h t:ℝ)-1)) ≤ ∑ _t ∈ T, 2*ρ*n :=
      sum_le_sum fun t hT => by linarith [(hd t (ht hT)).2.2]
    have hu : (∑ _s ∈ S, ρ*n/4) ≤ ∑ s ∈ S, (h s:ℝ) :=
      sum_le_sum fun s hS => by linarith [(hd s (hs hS)).2.1]
    simp only [sum_const,nsmul_eq_mul] at hl hu
    exact_mod_cast (hl.trans (hmul.trans hu))
  have htot : ((rcut K S T).card:ℤ) ≤ ∑ t ∈ T, (rdeg K t:ℤ) := by
    apply he.trans
    exact sum_le_sum (fun t _ => by exact_mod_cast rdeg_mono hk t)
  rw [sum_sub_distrib]
  linarith

private lemma reserve_scale {N n : ℕ} {ξ ε ρ : ℝ}
    (ht : rtiers rTiny [[ri N],[ξ],[ε],[ρ],[1]]) (hn : N ≤ n) :
    0 < ξ ∧ ξ ≤ ε ∧ 100*ε ≤ ρ ∧ 20*ε ≤ ρ^2 ∧ ρ ≤ 1/100 ∧ 100 ≤ ξ*n := by
  have hN := (ht.1 [ri N] (by simp) (ri N) (by simp)).1
  have hξ := ht.1 [ξ] (by simp) ξ (by simp)
  have hε := ht.1 [ε] (by simp) ε (by simp)
  have hρ := ht.1 [ρ] (by simp) ρ (by simp)
  have hchain := ht.2
  simp [rTiny] at hchain
  obtain ⟨h1,h2,h3,h4⟩ := hchain
  have hp : 0 < (N:ℝ) := by simpa [ri] using hN
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h1' : 1/(N:ℝ) ≤ ξ/100 := by
    unfold ri at h1
    nlinarith [hξ.1,hξ.2]
  refine ⟨hξ.1, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hε.1,hε.2]
  · nlinarith [hρ.1,hρ.2]
  · linarith [hε.1]
  · linarith
  · linarith [(div_le_iff₀ hp).mp h1',mul_le_mul_of_nonneg_left hn' hξ.1.le]

private noncomputable def inside (V : RV) (G : RH) (ε ρ : ℝ) :=
  rU V G ε ∪ ((V \ rU V G ε).filter fun w => (1-20*ε/ρ)*V.card ≤ rdeg G w)

private lemma inside_sub (V : RV) (G : RH) (ε ρ : ℝ) : inside V G ε ρ ⊆ V :=
  union_subset (filter_subset _ V) (Subset.trans (filter_subset _ _) sdiff_subset)

private lemma near_complete {V : RV} {G : RH} {ε ρ : ℝ} (he : 0 < ε) (hr : 0 < ρ)
    (hb : 100*ε ≤ ρ) (hc : 20*ε ≤ ρ^2) {w : ℕ} (hw : w ∈ inside V G ε ρ) :
    (1-ρ)*V.card ≤ rdeg G w := by
  rcases mem_union.mp hw with h|h
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 1-ρ ≤ 1-ε)
      (Nat.cast_nonneg _)) (mem_filter.mp h).2
  have hd : 20*ε/ρ ≤ ρ := (div_le_iff₀ hr).mpr (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 1-ρ ≤ 1-20*ε/ρ)
    (Nat.cast_nonneg _)) (mem_filter.mp h).2

private lemma few_outside {V : RV} {G : RH} {ε ρ : ℝ} (hf : rfull V G ρ ε)
    (hb : 100*ε ≤ ρ) : ((V \ inside V G ε ρ).card : ℝ) ≤ ρ*V.card/10 := by
  have hU : (rU V G ε).card ≤ (inside V G ε ρ).card := card_le_card subset_union_left
  have hc : ((V \ inside V G ε ρ).card:ℝ) + (inside V G ε ρ).card = V.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (inside_sub V G ε ρ)
  have hu : ((rU V G ε).card:ℝ) ≤ (inside V G ε ρ).card := by exact_mod_cast hU
  linarith [hf.1,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg V.card : (0:ℝ) ≤ V.card)]

private lemma absorb_bound {V : RV} {G A : RH} {F : RF} {ρ ξ ε : ℝ}
    (hg : rgraph V G) (hv : V ∈ F) (ha : rabs V G A F (ρ/2) ξ ξ ε)
    (hr : 0 < ρ) {w : ℕ} (hw : w ∈ V) :
    (rdeg A w : ℝ) ≤ ρ*V.card/2 + ξ*V.card := by
  have hj := rgraph_sub hg (show rstar V G ε ⊆ G from filter_subset _ _)
  have hA := rgraph_sub hj ha.1
  have hrw := (ha.2.1 V hv w hw).1.2
  rw [inter_eq_left.mpr ((rnbr_sub hA.1.1 w).trans (erase_subset _ _)),
    inter_eq_left.mpr ((rnbr_sub hj.1.1 w).trans (erase_subset _ _)),
    rnbr_graph hA,rnbr_graph hj] at hrw
  have hjw : (rdeg (rstar V G ε) w : ℝ) ≤ V.card := by
    exact_mod_cast Nat.le_of_succ_le (rgraph_deg hj hw)
  linarith [mul_le_mul_of_nonneg_left hjw hr.le]

private lemma delete_bound (G A : RH) (w : ℕ) :
    rdeg G w ≤ rdeg (G \ A) w + rdeg A w := by
  have h := rdeg_sdiff (inter_subset_left (s₁ := G) (s₂ := A)) w
  have he : G \ (G ∩ A) = G \ A := by ext; simp
  rw [he] at h
  exact h.ge.trans (Nat.add_le_add_left (rdeg_mono inter_subset_right w) _)

private lemma induce_bound {V W : RV} {G : RH} (hg : rgraph V G) {w : ℕ} (hw : w ∈ W) :
    rdeg G w ≤ rdeg (rind G W) w + (V \ W).card := by
  have hs : rnbr G w ⊆ rnbr (rind G W) w ∪ (V \ W) := by
    intro v hv
    by_cases h : v ∈ W
    · obtain ⟨hne,e,he,hew,hev⟩ := rnbr_mem.mp hv
      refine mem_union.mpr (.inl (rnbr_mem.mpr ⟨hne,e,mem_filter.mpr ⟨he,?_⟩,hew,hev⟩))
      rw [rtwo_mem (hg.2 e he) hev hew hne]
      exact insert_subset h (singleton_subset_iff.mpr hw)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨(mem_erase.mp (rnbr_sub hg.1.1 w hv)).2,h⟩))
  rw [← rnbr_graph hg,← rnbr_graph (rgraph_sub hg (show rind G W ⊆ G from filter_subset _ _))]
  exact (card_le_card hs).trans (card_union_le _ _)

-- Keeping the floor in the target costs at most two units including the g,f interval.
private lemma rounded_target {ρ ξ n d a r k z : ℝ}
    (hr : 0 < ρ) (hr' : ρ ≤ 1/100) (hξ : ξ ≤ ρ) (hx : 100 ≤ ξ*n) (hn : 0 ≤ n)
    (hd : (1-ρ)*n ≤ d) (hd' : d ≤ n) (ha : a ≤ ρ*n/2 + ξ*n)
    (ha' : 0 ≤ a) (hr0 : 0 ≤ r) (hrt : r ≤ ρ*n/10)
    (hk : d ≤ k+a+ρ*n/10) (hz : z ≤ ρ*d + ξ*n - a - r)
    (hz' : ρ*d + ξ*n - a - r < z+1) :
    (1-3*ρ)*n ≤ k ∧ ρ*n/4 ≤ z-1 ∧ z ≤ 2*ρ*n := by
  have hl := mul_le_mul_of_nonneg_right hξ hn
  have hu := mul_le_mul_of_nonneg_left hd hr.le
  have hv := mul_le_mul_of_nonneg_left hr' (mul_nonneg hr.le hn)
  refine ⟨by linarith,by linarith,?_⟩
  linarith [mul_le_mul_of_nonneg_left hd' hr.le]

private lemma cut_endpoint {J : RH} {S : RV} {w : ℕ} {e : RE} (he : e ∈ rcut J S {w}) :
    w ∈ e.1 := by
  obtain ⟨x,hx⟩ := (mem_filter.mp he).2.2
  obtain ⟨hx,h⟩ := mem_inter.mp hx
  rwa [← mem_singleton.mp h]

private lemma regular_factor (factor : claim_10) {N : ℕ} {ξ ε ρ : ℝ}
    (ht : rtiers rTiny [[ri N],[ξ],[ε],[ρ],[1]]) {V : RV} {H A : RH} {F : RF}
    (hyp : r43hyp V H A F ρ ξ ε) (hn : N ≤ V.card)
    {S : RV} {T : ℕ → RH}
    (hc : ∀ w ∈ V \ inside V (rtwo H) ε ρ, T w ⊆ rcut (rstar V (rtwo H) ε) S {w} \ A) :
    let W := inside V (rtwo H) ε ρ
    let R := (V \ W).biUnion T
    let h := fun w => ⌊ρ*rdeg (rtwo H) w + ξ*V.card - rdeg A w - rdeg R w⌋
    let K := rind (rtwo H) W \ A
    K = K \ R ∧ ∃ B ⊆ K, ∀ w ∈ W, h w - 1 ≤ (rdeg B w : ℤ) ∧ (rdeg B w : ℤ) ≤ h w := by
  let G := rtwo H
  intro W R h K
  obtain ⟨hx,hxe,he,he',hr',hx'⟩ := reserve_scale ht hn
  have hr : 0 < ρ := by linarith
  have hg : rgraph V G := rtwo_graph hyp.1.1
  have hs : W ⊆ V := inside_sub _ _ _ _
  have hR (e : RE) (he : e ∈ R) : e ∈ G ∧ (e.1 ∩ (V \ W)).Nonempty := by
    obtain ⟨w,hw,hew⟩ := mem_biUnion.mp he
    have hc' := (mem_sdiff.mp (hc w hw hew)).1
    exact ⟨(mem_filter.mp (mem_filter.mp hc').1).1, w,
      mem_inter.mpr ⟨cut_endpoint hc',hw⟩⟩
  have hK (e : RE) (he : e ∈ K) : e ∈ G ∧ e.1 ⊆ W :=
    mem_filter.mp (mem_sdiff.mp he).1
  have hk := rgraph_sub hg (show K ⊆ G from fun e he => (hK e he).1)
  have hk' : rgraph W K := ⟨⟨⟨fun e he => (hK e he).2,hk.1.1.2⟩,hk.1.2⟩,hk.2⟩
  constructor
  · symm
    apply sdiff_eq_self_of_disjoint
    apply disjoint_left.mpr
    intro e hek her
    obtain ⟨w,hw⟩ := (hR e her).2
    exact (mem_sdiff.mp (mem_inter.mp hw).2).2 ((hK e hek).2 (mem_inter.mp hw).1)
  apply dense_factor factor hk' (by exact_mod_cast card_le_card hs : (W.card:ℝ) ≤ V.card) hr hr'
  intro w hw
  have hV := hs hw
  have ha := absorb_bound hg hyp.2.2.2.1 hyp.2.2.2.2.2 hr hV
  have hO : ((V \ W).card:ℝ) ≤ ρ*V.card/10 := few_outside hyp.2.2.2.2.1 he
  have hR' : rgraph V R := rgraph_sub hg fun e hh => (hR e hh).1
  have hrw : (rdeg R w:ℝ) ≤ (V \ W).card := by
    exact_mod_cast crossing_degree hR' (show w ∉ V \ W from fun ht => (mem_sdiff.mp ht).2 hw)
      (fun e hh => (hR e hh).2)
  have hk0 : rdeg G w ≤ rdeg K w + rdeg A w + (V \ W).card :=
    (induce_bound hg hw).trans (Nat.add_le_add_right (delete_bound _ _ _) _)
  have hk1 : (rdeg G w:ℝ) ≤ rdeg K w + (rdeg A w:ℝ) + (V \ W).card := by exact_mod_cast hk0
  refine rounded_target hr hr' (by linarith : ξ ≤ ρ) hx' (Nat.cast_nonneg _)
    (near_complete (by linarith : 0 < ε) hr he he' hw)
    (by exact_mod_cast Nat.le_of_succ_le (rgraph_deg hg hV)) ha (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (hrw.trans hO) (hk1.trans (add_le_add_right hO _))
    (Int.floor_le _) (Int.lt_floor_add_one _)

private lemma factor_part (factor : claim_10) : claim_53 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N ξ ε ρ ht V H A F hyp hn n G J U U' W S _ _ T hT
  exact regular_factor factor ht hyp hn (S := S) (T := T) (fun w hw => (hT w hw).1)

-- We can use the entire set of vertices of degree n-1 as possible other endpoints.
private lemma available_cut {V : RV} {G : RH} {ε ρ : ℝ} (hg : rgraph V G)
    (he : 1 ≤ ε*V.card) :
    let S := rdegset V G (V.card-1)
    S ⊆ rU V G ε ∧ ∀ w ∈ V \ inside V G ε ρ,
      S.card ≤ rdeg (rcut (rstar V G ε) S {w}) w := by
  intro S
  have hU : S ⊆ rU V G ε := by
    intro x hx
    obtain ⟨hV,hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hV,?_⟩
    have ha : V.card ≤ rdeg G x + 1 := by omega
    have hb : (V.card:ℝ) ≤ rdeg G x + 1 := by exact_mod_cast ha
    linarith
  refine ⟨hU,?_⟩
  intro w hw
  have hs : rcut (rstar V G ε) S {w} ⊆ G :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  rw [← rnbr_graph (rgraph_sub hg hs)]
  apply card_le_card
  intro x hx
  obtain ⟨hv,hd⟩ := mem_filter.mp hx
  have hn : x ≠ w := by
    rintro rfl
    exact (mem_sdiff.mp hw).2 (mem_union.mpr (.inl (hU hx)))
  have hall : rnbr G x = V.erase x := eq_of_subset_of_card_le (rnbr_sub hg.1.1 x)
    (by rw [rnbr_graph hg,card_erase_of_mem hv,hd])
  have hh : w ∈ rnbr G x := by
    rw [hall]
    exact mem_erase.mpr ⟨hn.symm,(mem_sdiff.mp hw).1⟩
  obtain ⟨_,e,he,hex,hew⟩ := rnbr_mem.mp hh
  apply rnbr_mem.mpr
  refine ⟨hn,e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,?_⟩,?_,?_⟩,hew,hex⟩
  · exact ⟨x,mem_inter.mpr ⟨hex,hU hx⟩⟩
  · exact ⟨x,mem_inter.mpr ⟨hex,hx⟩⟩
  · exact ⟨w,mem_inter.mpr ⟨hew,mem_singleton_self w⟩⟩

private lemma choose_outer {V S : RV} {G A : RH} {ε ρ : ℝ} {w : ℕ}
    (hS : ⌈(ρ-20*ε)*V.card⌉ ≤ (S.card:ℤ))
    (hc : S.card ≤ rdeg (rcut (rstar V G ε) S {w}) w)
    (ha : (rdeg A w:ℝ) ≤ (ρ-20*ε)*V.card) :
    ∃ Q ⊆ rcut (rstar V G ε) S {w} \ A,
       (rdeg A w:ℤ) + Q.card = ⌈(ρ-20*ε)*V.card⌉ := by
  let J := rcut (rstar V G ε) S {w}
  let z := ⌈(ρ-20*ε)*V.card⌉
  have hle : (rdeg A w:ℤ) ≤ z := by exact_mod_cast ha.trans (Int.le_ceil _)
  have h0 := delete_bound J A w
  have h1 : rdeg (J \ A) w ≤ (J \ A).card := card_filter_le _ _
  have h2 : (z - rdeg A w).toNat ≤ (J \ A).card := by
    change S.card ≤ rdeg J w at hc
    change z ≤ (S.card:ℤ) at hS
    omega
  obtain ⟨Q,hQ,hcQ⟩ := exists_subset_card_eq h2
  exact ⟨Q,hQ,by change _ = z; omega⟩

private lemma edges_outside {V W S : RV} {G J A : RH} {T : ℕ → RH}
    (hg : rgraph V G) (hj : J ⊆ G) (hs : S ⊆ W)
    (ht : ∀ w ∈ V \ W, T w ⊆ rcut J S {w} \ A) :
    let R := (V \ W).biUnion T
    R ⊆ G \ A ∧ ∀ w ∈ V \ W, rdeg R w = (T w).card := by
  intro R
  constructor
  · intro e he
    obtain ⟨w,hw,hew⟩ := mem_biUnion.mp he
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (ht w hw hew)
    exact mem_sdiff.mpr ⟨hj (mem_filter.mp h1).1,h2⟩
  intro w hw
  suffices R.filter (fun e => w ∈ e.1) = T w by unfold rdeg; rw [this]
  ext e
  constructor
  · intro he
    obtain ⟨hR,hew⟩ := mem_filter.mp he
    obtain ⟨v,hv,hev⟩ := mem_biUnion.mp hR
    have hcut := (mem_sdiff.mp (ht v hv hev)).1
    obtain ⟨x,hx⟩ := (mem_filter.mp hcut).2.1
    obtain ⟨hex,hS⟩ := mem_inter.mp hx
    have hne : v ≠ x := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hs hS)
    rw [rtwo_mem (hg.2 e (hj (mem_filter.mp hcut).1)) (cut_endpoint hcut) hex hne,
      mem_insert,mem_singleton] at hew
    rcases hew with rfl|rfl
    · exact hev
    · exact ((mem_sdiff.mp hw).2 (hs hS)).elim
  · intro he
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨w,hw,he⟩,cut_endpoint (mem_sdiff.mp (ht w hw he)).1⟩

private lemma rdeg_union_eq {A B : RH} (h : Disjoint A B) (w : ℕ) :
    rdeg (A ∪ B) w = rdeg A w + rdeg B w := by
  unfold rdeg
  rw [filter_union]
  exact card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h)

private lemma to_threshold (ε : ℝ) {ρ : ℝ} (h : 0 < ρ) (n : ℝ) :
    ρ*((1-20*ε/ρ)*n) = (ρ-20*ε)*n := by
  field_simp

private lemma regular_reservoir (factor : claim_10) : claim_43 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N ξ ε ρ ht V H A F hyp hn
  let G := rtwo H
  let W := inside V G ε ρ
  let S := rdegset V G (V.card-1)
  let J := rstar V G ε
  let l := (ρ-20*ε)*V.card
  obtain ⟨hx,hxe,he,_,hr',hx'⟩ := reserve_scale ht hn
  have hr : 0 < ρ := by linarith
  have he0 : 0 < ε := hx.trans_le hxe
  have hn' : (0:ℝ) ≤ V.card := Nat.cast_nonneg _
  have hξ := mul_le_mul_of_nonneg_right hxe hn'
  have hε : 1 ≤ ε*V.card := by linarith
  have hg : rgraph V G := rtwo_graph hyp.1.1
  obtain ⟨hU,hC⟩ := available_cut (ρ := ρ) hg hε
  have hW : S ⊆ W := hU.trans subset_union_left
  have hS : ⌈l⌉ ≤ (S.card:ℤ) := by
    apply Int.ceil_le.mpr
    push_cast
    have hb : (ρ-15*ε)*V.card ≤ S.card := hyp.2.2.2.2.1.2
    unfold l
    linarith
  have ht' (w : ℕ) (hw : w ∈ V \ W) :
      ∃ Q ⊆ rcut J S {w} \ A, (rdeg A w:ℤ) + Q.card = ⌈l⌉ := by
    apply choose_outer hS (hC w hw)
    have ha := absorb_bound hg hyp.2.2.2.1 hyp.2.2.2.2.2 hr (mem_sdiff.mp hw).1
    linarith [mul_le_mul_of_nonneg_right he hn']
  choose! T hT hdT using ht'
  let R := (V \ W).biUnion T
  let K := rind G W \ A
  obtain ⟨hR,hR'⟩ := edges_outside hg (show J ⊆ G from filter_subset _ _) hW hT
  obtain ⟨hdK,B,hB,hdB⟩ := regular_factor factor ht hyp hn hT
  have hb : B ⊆ G \ A := by
    intro e he
    obtain ⟨he',ha⟩ := mem_sdiff.mp (hB he)
    exact mem_sdiff.mpr ⟨(mem_filter.mp he').1,ha⟩
  have hd : Disjoint R B := by
    apply disjoint_left.mpr
    intro e her heb
    have hek : e ∈ K := hB heb
    have hdk : K = K \ R := hdK
    exact (mem_sdiff.mp (show e ∈ K \ R from hdk ▸ hek)).2 her
  have hsub : R ∪ B ⊆ G \ A := union_subset hR hb
  have hdis : Disjoint A (R ∪ B) :=
    disjoint_left.mpr fun _ ha h => (mem_sdiff.mp (hsub h)).2 ha
  have hsum (w : ℕ) :
      (rdeg (A ∪ (R ∪ B)) w:ℝ) = rdeg A w + ((rdeg R w:ℝ) + rdeg B w) := by
    rw [rdeg_union_eq hdis,rdeg_union_eq hd]
    push_cast
    rfl
  have high (w : ℕ) (hw : w ∈ W) :
      ρ*rdeg G w ≤ (rdeg (A ∪ (R ∪ B)) w:ℝ) ∧
      (rdeg (A ∪ (R ∪ B)) w:ℝ) ≤ ρ*rdeg G w + ξ*V.card := by
    let x := ρ*rdeg G w + ξ*V.card - rdeg A w - rdeg R w
    have hh : ⌊x⌋ - 1 ≤ (rdeg B w:ℤ) ∧ (rdeg B w:ℤ) ≤ ⌊x⌋ := hdB w hw
    have hl : (⌊x⌋:ℝ) - 1 ≤ rdeg B w := by exact_mod_cast hh.1
    have hu : (rdeg B w:ℝ) ≤ (⌊x⌋:ℝ) := by exact_mod_cast hh.2
    have hu' := hu.trans (Int.floor_le _)
    have hl' : x - 2 ≤ rdeg B w := by linarith [Int.lt_floor_add_one x]
    dsimp [x] at hl' hu'
    rw [hsum]
    constructor <;> linarith
  refine ⟨R ∪ B,hsub,?_,?_⟩
  · intro w hw
    obtain ⟨hl,hu⟩ := high w (mem_union.mpr (.inl hw))
    exact ⟨by linarith,hu⟩
  intro w hw
  obtain ⟨hV,hU'⟩ := mem_sdiff.mp hw
  have hd' : (rdeg G w:ℝ) < (1-ε)*V.card :=
    lt_of_not_ge fun h => hU' (mem_filter.mpr ⟨hV,h⟩)
  by_cases h : w ∈ W
  · obtain ⟨hl,hu⟩ := high w h
    have hdw := (mem_filter.mp ((mem_union.mp h).resolve_left hU')).2
    have hdw' := mul_le_mul_of_nonneg_left hdw hr.le
    rw [to_threshold ε hr] at hdw'
    refine ⟨max_le hl (hdw'.trans hl),hu.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left hd'.le hr.le]
  have hw' : w ∈ V \ W := mem_sdiff.mpr ⟨hV,h⟩
  have hdw : (rdeg G w:ℝ) < (1-20*ε/ρ)*V.card :=
    lt_of_not_ge fun h' => h (mem_union.mpr (.inr (mem_filter.mpr ⟨hw,h'⟩)))
  have hdw' := mul_le_mul_of_nonneg_left hdw.le hr.le
  rw [to_threshold ε hr] at hdw'
  have hzero : rdeg B w = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heb,hew⟩ := mem_filter.mp he
    exact h ((mem_filter.mp (mem_sdiff.mp (hB heb)).1).2 hew)
  have hxeq : (rdeg (A ∪ (R ∪ B)) w:ℝ) = (⌈l⌉:ℝ) := by
    rw [hsum,hzero,Nat.cast_zero,add_zero,show rdeg R w = (T w).card from hR' w hw']
    exact_mod_cast hdT w hw'
  rw [hxeq]
  refine ⟨max_le (hdw'.trans (Int.le_ceil l)) (Int.le_ceil l),?_⟩
  have hε' := mul_le_mul_of_nonneg_right hr' (mul_nonneg he0.le hn')
  have hc := Int.ceil_lt_add_one l
  unfold l at *
  linarith

theorem prove_claim_53 : Audit.A3375.claim_53 :=
  factor_part Audit.A3375.prove_claim_10

theorem prove_claim_43 : Audit.A3375.claim_43 :=
  regular_reservoir Audit.A3375.prove_claim_10

end Sub.S8342
