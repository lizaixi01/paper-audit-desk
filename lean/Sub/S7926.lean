import Mathlib
import Audit.A7194

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7926

open Audit.A7194

open Set
universe us vs

theorem sigmaPositive {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A : Set X}
    (h : Sigma0 a A) : 1 ≤ a := by
  cases h with
  | basic _ => exact le_rfl
  | union ha _ _ _ _ _ _ => exact ha.le

theorem sigmaOne {X : Type us} [TopologicalSpace X] {A : Set X}
    (h : Sigma0 1 A) : IsOpen A := by
  cases h with
  | basic hh => exact hh
  | union ha _ _ _ _ _ _ => exact (lt_irrefl _ ha).elim

theorem sigmaDecompose {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A : Set X}
    (ha : 1 < a) (h : Sigma0 a A) :
    ∃ (B D : ℕ → Set X) (b : ℕ → Ordinal.{0}), (∀ i, b i < a) ∧
      (∀ i, Sigma0 (b i) (B i)) ∧ (∀ i, Sigma0 (b i) (D i)) ∧ A = ⋃ i, B i \ D i := by
  cases h with
  | basic _ => exact (lt_irrefl _ ha).elim
  | union _ B D b hb hB hD => exact ⟨B,D,b,hb,hB,hD,rfl⟩

theorem sigmaDiff {X : Type us} [TopologicalSpace X] {a b : Ordinal.{0}} (hb : b < a)
    {A B : Set X} (hA : Sigma0 b A) (hB : Sigma0 b B) : Sigma0 a (A \ B) := by
  simpa only [iUnion_const] using Sigma0.union ((sigmaPositive hA).trans_lt hb)
    (fun _ => A) (fun _ => B) (fun _ => b) (fun _ => hb) (fun _ => hA) (fun _ => hB)

theorem openSigma {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}}
    (ha : 1 ≤ a) {U : Set X} (hu : IsOpen U) : Sigma0 a U := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]; exact Sigma0.basic hu
  · simpa using sigmaDiff h (Sigma0.basic hu) (Sigma0.basic isOpen_empty)

theorem sigmaLift {X : Type us} [TopologicalSpace X] {a b : Ordinal.{0}} (hb : b ≤ a)
    {A : Set X} (hA : Sigma0 b A) : Sigma0 a A := by
  rcases hb.eq_or_lt with h|h
  · rwa [← h]
  · simpa using sigmaDiff h hA (openSigma (sigmaPositive hA) isOpen_empty)

theorem sigmaToPi {X : Type us} [TopologicalSpace X] {a b : Ordinal.{0}} (hb : b < a)
    {A : Set X} (hA : Sigma0 b A) : Pi0 a A := by
  simpa [Pi0, Set.sdiff_eq] using sigmaDiff hb (openSigma (sigmaPositive hA) isOpen_univ) hA

theorem prove_claim_2 : Audit.A7194.claim_2 := by
  intro X _ a b hb A h
  rcases h with h|h
  · exact ⟨sigmaLift hb.le h, sigmaToPi hb h⟩
  · exact ⟨by simpa [Pi0] using sigmaToPi hb (show Sigma0 b Aᶜ from h),
      sigmaLift hb.le h⟩

theorem flattenUnion {X : Type us} (B : ℕ → ℕ → Set X) :
    (⋃ i, ⋃ j, B i j) = ⋃ n : ℕ, B n.unpair.1 n.unpair.2 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨Nat.pair i j, by simpa using h⟩
  · rintro ⟨n,h⟩
    exact ⟨_,_,h⟩

theorem sigmaUnion {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A : ℕ → Set X}
    (hA : ∀ i, Sigma0 a (A i)) : Sigma0 a (⋃ i, A i) := by
  rcases (sigmaPositive (hA 0)).eq_or_lt with he|ha
  · subst a
    exact Sigma0.basic (isOpen_iUnion fun i => sigmaOne (hA i))
  choose B D b hb hB hD he using (fun i => sigmaDecompose ha (hA i))
  rw [show A = (fun i => ⋃ j, B i j \ D i j) from funext he, flattenUnion]
  exact Sigma0.union ha (fun n => B n.unpair.1 n.unpair.2) (fun n => D n.unpair.1 n.unpair.2)
    (fun n => b n.unpair.1 n.unpair.2) (fun _ => hb _ _) (fun _ => hB _ _) (fun _ => hD _ _)

theorem sigmaBinary {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A B : Set X}
    (hA : Sigma0 a A) (hB : Sigma0 a B) : Sigma0 a (A ∪ B) := by
  let U (i : ℕ) := if i = 0 then A else B
  have he : A ∪ B = ⋃ i, U i := by
    ext x
    rw [mem_union, mem_iUnion]
    constructor
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rintro ⟨i,h⟩
      unfold U at h
      split at h
      · exact Or.inl h
      · exact Or.inr h
  rw [he]
  apply sigmaUnion
  intro i
  unfold U
  split <;> assumption

theorem sigmaInter {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A B : Set X}
    (hA : Sigma0 a A) (hB : Sigma0 a B) : Sigma0 a (A ∩ B) := by
  induction a using WellFoundedLT.induction generalizing A B with
  | ind a ih =>
    rcases (sigmaPositive hA).eq_or_lt with he|ha
    · subst a
      exact Sigma0.basic ((sigmaOne hA).inter (sigmaOne hB))
    obtain ⟨U,V,b,hb,hu,hv,rfl⟩ := sigmaDecompose ha hA
    obtain ⟨W,Z,c,hc,hw,hz,rfl⟩ := sigmaDecompose ha hB
    rw [iUnion_inter]
    apply sigmaUnion
    intro i
    rw [inter_iUnion]
    apply sigmaUnion
    intro j
    rw [show (U i \ V i) ∩ (W j \ Z j) = (U i ∩ W j) \ (V i ∪ Z j) by ext; simp; tauto]
    have ht := max_lt (hb i) (hc j)
    exact sigmaDiff ht
      (ih _ ht (sigmaLift (le_max_left _ _) (hu i)) (sigmaLift (le_max_right _ _) (hw j)))
      (sigmaBinary (sigmaLift (le_max_left _ _) (hv i)) (sigmaLift (le_max_right _ _) (hz j)))

theorem piInter {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A : ℕ → Set X}
    (hA : ∀ i, Pi0 a (A i)) : Pi0 a (⋂ i, A i) := by
  rw [Pi0, compl_iInter]
  exact sigmaUnion hA

theorem piBinary {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A B : Set X}
    (hA : Pi0 a A) (hB : Pi0 a B) : Pi0 a (A ∪ B) := by
  rw [Pi0, compl_union]
  exact sigmaInter hA hB

theorem piMeet {X : Type us} [TopologicalSpace X] {a : Ordinal.{0}} {A B : Set X}
    (hA : Pi0 a A) (hB : Pi0 a B) : Pi0 a (A ∩ B) := by
  rw [Pi0, compl_inter]
  exact sigmaBinary hA hB

theorem prove_claim_1 : Audit.A7194.claim_1 := by
  intro X _ a _ _
  refine ⟨fun _ => sigmaUnion, fun _ _ => sigmaInter, fun _ => piInter, fun _ _ => piBinary,
    fun _ _ h g => ⟨sigmaBinary h.1 g.1, piBinary h.2 g.2⟩,
    fun _ _ h g => ⟨sigmaInter h.1 g.1, piMeet h.2 g.2⟩, ?_⟩
  exact fun _ h => ⟨h.2, by simpa [Pi0] using h.1⟩

theorem sigmaPreimage {X : Type us} {Y : Type vs} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {a : Ordinal.{0}} {A : Set Y}
    (h : Sigma0 a A) : Sigma0 a (f ⁻¹' A) := by
  induction h with
  | basic hu => exact Sigma0.basic (hu.preimage hf)
  | union ha B D b hb _ _ ih ig =>
    rw [preimage_iUnion]
    simp only [preimage_sdiff]
    exact Sigma0.union ha _ _ b hb ih ig

theorem prove_claim_4 : Audit.A7194.claim_4 := by
  intro X Y _ _ f hf a _ _ A h
  exact sigmaPreimage hf h

theorem sigmaExtend {Y : Type us} [TopologicalSpace Y] {X : Set Y}
    {a : Ordinal.{0}} {A : Set X} (h : Sigma0 a A) :
    ∃ B : Set Y, Sigma0 a B ∧ A = Subtype.val ⁻¹' B := by
  induction h with
  | basic hu =>
    obtain ⟨B,hB,he⟩ := isOpen_induced_iff.mp hu
    exact ⟨B,Sigma0.basic hB,he.symm⟩
  | union ha B D b hb _ _ ih ig =>
    choose U hu heu using ih
    choose V hv hev using ig
    refine ⟨_,Sigma0.union ha U V b hb hu hv,?_⟩
    rw [preimage_iUnion]
    simp only [preimage_sdiff, ← heu, ← hev]

theorem prove_claim_3 : Audit.A7194.claim_3 := by
  intro Y _ X a
  constructor
  · intro A
    refine ⟨sigmaExtend, ?_⟩
    rintro ⟨_,h,rfl⟩
    exact sigmaPreimage continuous_subtype_val h
  · intro A
    constructor
    · intro h
      obtain ⟨B,hb,he⟩ := sigmaExtend (show Sigma0 a Aᶜ from h)
      refine ⟨Bᶜ,by simpa [Pi0] using hb,?_⟩
      rw [preimage_compl, ← he, compl_compl]
    · rintro ⟨_,h,rfl⟩
      exact sigmaPreimage continuous_subtype_val (show Sigma0 _ _ from h)

theorem prove_claim_5 : Audit.A7194.claim_5 := by
  intro X _ a ha A hA
  obtain ⟨B,D,b,hb,hB,hD,rfl⟩ := sigmaDecompose (one_lt_two.trans ha) hA
  let c (i : ℕ) := max (b i) 2
  have hc (i : ℕ) : 1 < c i := one_lt_two.trans_le (le_max_right _ _)
  have hbc (i : ℕ) : b i ≤ c i := le_max_left _ _
  choose U V g hg hu hv he using (fun i => sigmaDecompose (hc i) (sigmaLift (hbc i) (hB i)))
  let F (i j : ℕ) := (U i j \ V i j) \ D i
  have hp (i j : ℕ) : Pi0 (c i) (F i j) := by
    unfold F
    rw [Pi0, compl_sdiff, compl_sdiff]
    exact sigmaBinary (sigmaLift (hbc i) (hD i))
      (sigmaBinary (sigmaLift (hg i j).le (hv i j)) (sigmaToPi (hg i j) (hu i j)))
  refine ⟨fun n => F n.unpair.1 n.unpair.2, fun n => c n.unpair.1,
    fun _ => max_lt (hb _) ha, fun _ => hp _ _, ?_⟩
  rw [← flattenUnion F]
  simp only [he, iUnion_sdiff, F]

theorem sigmaTwoCover {X : Type us} [TopologicalSpace X] {A : Set X} (h : Sigma0 2 A) :
    ∃ U V : ℕ → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, IsOpen (V i)) ∧ A = ⋃ i, U i \ V i := by
  obtain ⟨U,V,b,hb,hu,hv,he⟩ := sigmaDecompose one_lt_two h
  have hone (i : ℕ) : b i = 1 := by
    apply le_antisymm _ (sigmaPositive (hu i))
    rw [← Order.lt_succ_iff, Order.succ_eq_add_one, one_add_one_eq_two]
    exact hb i
  exact ⟨U,V, fun i => sigmaOne (hone i ▸ hu i), fun i => sigmaOne (hone i ▸ hv i), he⟩

theorem prove_claim_6 : Audit.A7194.claim_6 := by
  intro X _ hm A h
  obtain ⟨U,V,hu,hv,rfl⟩ := sigmaTwoCover h
  have hg : IsGδ (⋃ i, U i \ V i)ᶜ := by
    rw [compl_iUnion]
    apply IsGδ.iInter
    intro i
    rw [compl_sdiff]
    exact (hv i).isGδ.union (hu i).isClosed_compl.isGδ
  obtain ⟨W,hw,he⟩ := isGδ_iff_eq_iInter_nat.mp hg
  refine ⟨fun i => (W i)ᶜ, fun i => (hw i).isClosed_compl, ?_⟩
  simpa only [compl_compl, compl_iInter] using congrArg (fun s : Set X => sᶜ) he

theorem basisSequence (X : Type us) [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ B : ℕ → Set X, (∀ i, IsOpen (B i)) ∧
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ i, x ∈ B i ∧ B i ⊆ U := by
  obtain ⟨b,hc,_,hb⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨B,he⟩ := (hc.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨B,?_,?_⟩
  · intro i
    have hm : B i ∈ insert (∅ : Set X) b := he.symm ▸ mem_range_self i
    rcases hm with h|h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  · intro x U hu hx
    obtain ⟨V,hv,hxv,hvu⟩ := hb.exists_subset_of_mem_open hx hu
    have hm : V ∈ Set.range B := he ▸ (Set.mem_insert_of_mem ∅ hv)
    obtain ⟨i,rfl⟩ := hm
    exact ⟨i,hxv,hvu⟩

theorem equalizerPi2 {X : Type us} {Y : Type vs} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [T0Space Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    Pi0 2 {x : X | f x = g x} := by
  obtain ⟨B,hb,hl⟩ := basisSequence Y
  let D (i : ℕ) := (f ⁻¹' B i \ g ⁻¹' B i) ∪ (g ⁻¹' B i \ f ⁻¹' B i)
  have he : {x : X | f x = g x}ᶜ = ⋃ i, D i := by
    ext x
    simp only [D, mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_union, mem_sdiff, mem_preimage]
    constructor
    · intro hne
      obtain ⟨U,hu,hs⟩ := exists_isOpen_xor_mem hne
      rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · obtain ⟨i,hi,his⟩ := hl _ _ hu h1
        exact ⟨i,Or.inl ⟨hi,fun h => h2 (his h)⟩⟩
      · obtain ⟨i,hi,his⟩ := hl _ _ hu h1
        exact ⟨i,Or.inr ⟨hi,fun h => h2 (his h)⟩⟩
    · rintro ⟨i,h⟩ hfg
      rw [hfg] at h
      tauto
  rw [Pi0, he]
  apply sigmaUnion
  intro i
  have h1 := Sigma0.basic ((hb i).preimage hf)
  have h2 := Sigma0.basic ((hb i).preimage hg)
  exact sigmaBinary (sigmaDiff one_lt_two h1 h2) (sigmaDiff one_lt_two h2 h1)

theorem prove_claim_7 : Audit.A7194.claim_7 := by
  intro X _ _ _ x
  exact equalizerPi2 (f := id) (g := fun _ => x) continuous_id continuous_const

theorem prove_claim_8 : Audit.A7194.claim_8 := by
  intro X _ _ _
  exact equalizerPi2 (X := X × X) continuous_fst continuous_snd

theorem prove_claim_9 : Audit.A7194.claim_9 := by
  intro X Y _ _ _ _ _ _ f g hf hg
  exact equalizerPi2 hf hg

theorem zeroSelf {X : Type us} (d : QuasiMetric X) (x : X) : d.d x x = 0 :=
  ((d.eq_iff x x).mp rfl).1

theorem forwardOpen {X : Type us} (d : QuasiMetric X) (x : X) {r : ℝ} (hr : 0 < r) :
    @IsOpen X d.toTopologicalSpace (d.ball x r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x,r,hr,rfl⟩

theorem forwardSelf {X : Type us} (d : QuasiMetric X) (x : X) {r : ℝ} (hr : 0 < r) :
    x ∈ d.ball x r := (zeroSelf d x).trans_lt hr

theorem innerBall {X : Type us} (d : QuasiMetric X) (U : Set X)
    (hu : @IsOpen X d.toTopologicalSpace U) :
    ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ d.ball x r ⊆ U := by
  change TopologicalSpace.GenerateOpen {V : Set X | ∃ x r, 0 < r ∧ V = d.ball x r} U at hu
  induction hu with
  | basic U h =>
    obtain ⟨x,r,_,rfl⟩ := h
    intro y hy
    change d.d x y < r at hy
    refine ⟨r-d.d x y, sub_pos.mpr hy, ?_⟩
    intro z hz
    change d.d y z < r-d.d x y at hz
    exact (d.triangle x y z).trans_lt (by linarith)
  | univ => exact fun x _ => ⟨1,one_pos,subset_univ _⟩
  | inter U V _ _ ih ig =>
    rintro x ⟨hx,hy⟩
    obtain ⟨r,hr,hu⟩ := ih x hx
    obtain ⟨s,hs,hv⟩ := ig x hy
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro y h
    change d.d x y < min r s at h
    exact ⟨hu (lt_min_iff.mp h).1, hv (lt_min_iff.mp h).2⟩
  | sUnion S _ ih =>
    rintro x ⟨V,hv,hx⟩
    obtain ⟨r,hr,he⟩ := ih V hv x hx
    exact ⟨r,hr,he.trans (subset_sUnion_of_mem hv)⟩

def symmetricQ {X : Type us} (d : QuasiMetric X) : QuasiMetric X where
  d := d.hat
  nonneg x y := (d.nonneg x y).trans (le_max_left _ _)
  eq_iff x y := by
    constructor
    · rintro rfl
      simp [QuasiMetric.hat, zeroSelf]
    · rintro ⟨h,_⟩
      exact (d.eq_iff x y).mpr ⟨le_antisymm ((le_max_left _ _).trans h.le) (d.nonneg _ _),
        le_antisymm ((le_max_right _ _).trans h.le) (d.nonneg _ _)⟩
  triangle x y z := by
    unfold QuasiMetric.hat
    apply max_le
    · exact (d.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · rw [add_comm]
      exact (d.triangle z y x).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem reverseOpen {X : Type us} (d : QuasiMetric X) (x : X) (r : ℝ) :
    @IsOpen X d.toTopologicalSpace {y : X | r < d.d y x} := by
  let _ := d.toTopologicalSpace
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  have hp := sub_pos.mpr (show r < d.d y x from hy)
  refine ⟨d.ball y (d.d y x-r), ?_, forwardOpen d y hp, forwardSelf d y hp⟩
  intro z hz
  change d.d y z < d.d y x-r at hz
  change r < d.d z x
  linarith [d.triangle y z x]

theorem prove_claim_10 : Audit.A7194.claim_10 := by
  intro X d x ε he
  let _ := d.toTopologicalSpace
  let U (n : ℕ) := {y : X | ε-1/((n:ℝ)+1) < d.d y x}
  have h : d.hatBall x ε = ⋃ n, d.ball x ε \ U n := by
    ext y
    simp only [QuasiMetric.hatBall, QuasiMetric.hat, QuasiMetric.ball, U, mem_ofPred_eq,
      mem_iUnion, mem_sdiff, max_lt_iff, not_lt]
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
      exact ⟨n,h1,by linarith⟩
    · rintro ⟨n,h1,h2⟩
      exact ⟨h1, h2.trans_lt (sub_lt_self ε (by positivity))⟩
  rw [h]
  exact sigmaUnion fun _ => sigmaDiff one_lt_two (Sigma0.basic (forwardOpen d x he))
    (Sigma0.basic (reverseOpen d x _))

theorem prove_claim_11 : Audit.A7194.claim_11 := by
  intro X d
  let radius (n : ℕ) := 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < radius n := by unfold radius; positivity
  constructor
  · intro h
    obtain ⟨U,_,hu⟩ := @basisSequence X d.toTopologicalSpace h
    let S (ij : ℕ × ℕ) := {x : X | x ∈ U ij.1 ∧ U ij.1 ⊆ d.ball x (radius ij.2)}
    let T := {ij : ℕ × ℕ // (S ij).Nonempty}
    let pick (t : T) : X := t.property.choose
    have hpick (t : T) : pick t ∈ S t.val := t.property.choose_spec
    let _ := d.hatTopology
    refine ⟨⟨range pick,countable_range pick,dense_iff_inter_open.mpr ?_⟩⟩
    rintro V hv ⟨x,hx⟩
    obtain ⟨ε,he,heV⟩ := innerBall (symmetricQ d) V hv x hx
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    obtain ⟨i,hi,hb⟩ := hu x _ (forwardOpen d x (hp n)) (forwardSelf d x (hp n))
    let t : T := ⟨(i,n),x,hi,hb⟩
    have ht : pick t ∈ U i ∧ U i ⊆ d.ball (pick t) (radius n) := hpick t
    refine ⟨pick t,heV ?_,mem_range_self _⟩
    change max (d.d x (pick t)) (d.d (pick t) x) < ε
    exact (max_lt (show d.d x (pick t) < radius n from hb ht.1)
      (show d.d (pick t) x < radius n from ht.2 hi)).trans hn
  · intro h
    obtain ⟨D,hc,hd⟩ := @TopologicalSpace.exists_countable_dense X d.hatTopology h
    let _ := d.toTopologicalSpace
    let B (p : X × ℕ) := d.ball p.1 (radius p.2)
    let C := B '' (D ×ˢ (univ : Set ℕ))
    have hb : C.Countable := (hc.prod countable_univ).image B
    apply TopologicalSpace.IsTopologicalBasis.secondCountableTopology _ hb
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨p,_,rfl⟩
      exact forwardOpen d _ (hp _)
    · intro x V hx hv
      obtain ⟨ε,he,heV⟩ := innerBall d V hv x hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos he)
      have hd' := @Dense.inter_open_nonempty X d.hatTopology D hd
      obtain ⟨y,hy,hyd⟩ := hd' _ (forwardOpen (symmetricQ d) x (hp n))
        ⟨x,forwardSelf (symmetricQ d) x (hp n)⟩
      change max (d.d x y) (d.d y x) < radius n at hy
      refine ⟨B (y,n),⟨(y,n),⟨hyd,mem_univ _⟩,rfl⟩,(max_lt_iff.mp hy).2,?_⟩
      intro z hz
      apply heV
      change d.d x z < ε
      change d.d y z < radius n at hz
      have hr : radius n < ε/2 := hn
      linarith [d.triangle x y z, (max_lt_iff.mp hy).1]

-- For a fixed basis open U, take the union of all witnessing neighborhoods
-- contained in U. The bad part of U is a difference of open sets.
theorem qScale {X : Type us} {Y : Type vs} (d : QuasiMetric X) (e : QuasiMetric Y)
    (h : @SecondCountableTopology X d.toTopologicalSpace) (f : PartialMap X Y) (r : ℝ) :
    @Pi0 X d.toTopologicalSpace 2 (Qfun d e f r) := by
  let _ := d.toTopologicalSpace
  obtain ⟨B,hb,hl⟩ := basisSequence X
  let W (i : ℕ) := {V : Set X | IsOpen V ∧ V ⊆ B i ∧ ∃ y ∈ f.image V,
    ∀ z : X, ∀ hz : z ∈ f.dom, z ∈ V → e.d y (f.toFun ⟨z,hz⟩) < r}
  have he : (Qfun d e f r)ᶜ = ⋃ i, B i \ ⋃₀ W i := by
    ext x
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · intro hbad
      by_contra! hmiss
      apply hbad
      intro U hu hx
      obtain ⟨i,hxi,hsub⟩ := hl x U hu hx
      have hw : x ∈ ⋃₀ W i := by
        by_contra hn
        exact hmiss i ⟨hxi,hn⟩
      obtain ⟨V,⟨hv,hvi,hy⟩,hxv⟩ := hw
      exact ⟨V,hv,hxv,hvi.trans hsub,hy⟩
    · rintro ⟨i,hx,hn⟩ hq
      obtain ⟨V,hv,hxv,hsub,hy⟩ := hq (B i) (hb i) hx
      exact hn ⟨V,⟨hv,hsub,hy⟩,hxv⟩
  rw [Pi0,he]
  exact sigmaUnion fun i => sigmaDiff one_lt_two (Sigma0.basic (hb i))
    (Sigma0.basic (isOpen_sUnion fun _ hv => hv.1))

theorem prove_claim_16 : Audit.A7194.claim_16 := by
  intro X Y tx ty d e hx _ _ h f _
  subst tx
  let _ := d.toTopologicalSpace
  exact piInter fun _ => qScale d e h f _

noncomputable def stepRadius (n : ℕ) := (2:ℝ) ^ (-(n:ℤ))

theorem stepPositive (n : ℕ) : 0 < stepRadius n := by unfold stepRadius; positivity

theorem stepSmall {ε : ℝ} (he : 0 < ε) : ∃ N, ∀ n ≥ N, stepRadius n < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  simpa only [stepRadius, zpow_neg, zpow_natCast, inv_pow] using
    Filter.eventually_atTop.mp (h.eventually_lt_const he)

def imageCenter {X : Type us} {Y : Type vs} (d : QuasiMetric X) (e : QuasiMetric Y)
    (f : PartialMap X Y) (x : X) (y : Y) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ U : Set X, @IsOpen X d.toTopologicalSpace U ∧ x ∈ U ∧
    ∀ z : f.dom, z.val ∈ U → e.d y (f.toFun z) < ε) ∧
  (∀ U : Set X, @IsOpen X d.toTopologicalSpace U → x ∈ U →
    ∀ ε : ℝ, 0 < ε → ∃ z : f.dom, z.val ∈ U ∧ e.d (f.toFun z) y < ε)

theorem existsCenter {X : Type us} {Y : Type vs} (d : QuasiMetric X) (e : QuasiMetric Y)
    (he : e.Complete) (f : PartialMap X Y) {x : X} (hx : x ∈ QfunAll d e f) :
    ∃ y : Y, imageCenter d e f x y := by
  let _ := d.toTopologicalSpace
  let P (n : ℕ) (w : Set X × f.dom) := IsOpen w.1 ∧ x ∈ w.1 ∧
    w.1 ⊆ d.ball x (stepRadius n) ∧ w.2.val ∈ w.1 ∧
    ∀ z : f.dom, z.val ∈ w.1 → e.d (f.toFun w.2) (f.toFun z) < stepRadius n
  let T (n : ℕ) := {w : Set X × f.dom // P n w}
  have hw (n : ℕ) (U : Set X) (hu : IsOpen U) (hxu : x ∈ U) :
      ∃ t : T n, t.val.1 ⊆ U := by
    have hq : x ∈ Qfun d e f (stepRadius n) := mem_iInter.mp hx n
    obtain ⟨V,hv,hxv,hvu,y,⟨z,hz,hzv,rfl⟩,hy⟩ := hq (U ∩ d.ball x (stepRadius n))
      (hu.inter (forwardOpen d x (stepPositive n))) ⟨hxu,forwardSelf d x (stepPositive n)⟩
    refine ⟨⟨(V,⟨z,hz⟩),hv,hxv,fun _ h => (hvu h).2,hzv,?_⟩,fun _ h => (hvu h).1⟩
    exact fun z h => hy z.val z.property h
  obtain ⟨t₀,_⟩ := hw 0 univ isOpen_univ (mem_univ x)
  have hs (n : ℕ) (t : T n) : ∃ s : T (n+1), s.val.1 ⊆ t.val.1 :=
    hw (n+1) _ t.property.1 t.property.2.1
  choose next hnext using hs
  let seq : (n : ℕ) → T n := Nat.rec (motive := T) t₀ next
  let U (n : ℕ) := (seq n).val.1
  let z (n : ℕ) := (seq n).val.2
  let y (n : ℕ) := f.toFun (z n)
  have ha : Antitone U := antitone_nat_of_succ_le fun n => hnext n (seq n)
  have hm (n : ℕ) : (z n).val ∈ U n := (seq n).property.2.2.2.1
  have hcy : e.Cauchy y := by
    intro ε hε
    obtain ⟨N,hN⟩ := stepSmall hε
    refine ⟨N,?_⟩
    intro m n hn hnm
    exact ((seq n).property.2.2.2.2 (z m) (ha hnm (hm m))).trans (hN n hn)
  obtain ⟨b,hb⟩ := he y hcy
  refine ⟨b,?_,?_⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := stepSmall (half_pos hε)
    obtain ⟨M,hM⟩ := hb _ (half_pos hε)
    let n := max N M
    refine ⟨U n,(seq n).property.1,(seq n).property.2.1,?_⟩
    intro w hw
    have h1 : e.d b (y n) < ε/2 :=
      (max_lt_iff.mp (hM n (le_max_right _ _))).2
    have h2 : e.d (y n) (f.toFun w) < ε/2 :=
      ((seq n).property.2.2.2.2 w hw).trans (hN n (le_max_left _ _))
    linarith [e.triangle b (y n) (f.toFun w)]
  · intro V hv hxv ε hε
    obtain ⟨δ,hδ,hsub⟩ := innerBall d V hv x hxv
    obtain ⟨N,hN⟩ := stepSmall hδ
    obtain ⟨M,hM⟩ := hb _ hε
    let n := max N M
    have h1 : d.d x (z n).val < stepRadius n := (seq n).property.2.2.1 (hm n)
    exact ⟨z n,hsub (h1.trans (hN n (le_max_left _ _))),
      (max_lt_iff.mp (hM n (le_max_right _ _))).1⟩

theorem centersClose {X : Type us} {Y : Type vs} {d : QuasiMetric X} {e : QuasiMetric Y}
    {f : PartialMap X Y} {x' : X} {y y' : Y} {U : Set X}
    (hu : @IsOpen X d.toTopologicalSpace U) (hx : x' ∈ U) (hy : imageCenter d e f x' y')
    {ε : ℝ} (hε : 0 < ε) (h : ∀ z : f.dom, z.val ∈ U → e.d y (f.toFun z) < ε/2) :
    e.d y y' < ε := by
  obtain ⟨z,hz,ht⟩ := hy.2 U hu hx _ (half_pos hε)
  linarith [e.triangle y (f.toFun z) y', h z hz]

theorem centerUnique {X : Type us} {Y : Type vs} {d : QuasiMetric X} {e : QuasiMetric Y}
    {f : PartialMap X Y} {x : X} {y y' : Y}
    (h : imageCenter d e f x y) (h' : imageCenter d e f x y') : y = y' := by
  have hd (a b : Y) (ha : imageCenter d e f x a) (hb : imageCenter d e f x b) :
      e.d a b = 0 := by
    by_contra he
    have hp := (e.nonneg a b).lt_of_ne (Ne.symm he)
    obtain ⟨U,hu,hx,ht⟩ := ha.1 _ (half_pos hp)
    exact (lt_irrefl _) (centersClose hu hx hb hp ht)
  exact (e.eq_iff _ _).mpr ⟨hd _ _ h h',hd _ _ h' h⟩

theorem inDomainCenter {X : Type us} {Y : Type vs} [TopologicalSpace X] [TopologicalSpace Y]
    (d : QuasiMetric X) (e : QuasiMetric Y) (hd : d.toTopologicalSpace = ‹TopologicalSpace X›)
    (he : e.toTopologicalSpace = ‹TopologicalSpace Y›)
    (f : PartialMap X Y) (hf : Continuous f.toFun) (x : f.dom) :
    imageCenter d e f x.val (f.toFun x) := by
  constructor
  · intro ε hε
    have ho : IsOpen (e.ball (f.toFun x) ε) := he ▸ forwardOpen e _ hε
    obtain ⟨U,hu,hU⟩ := isOpen_induced_iff.mp (ho.preimage hf)
    refine ⟨U,?_,?_,?_⟩
    · rwa [hd]
    · change x ∈ (Subtype.val : f.dom → X) ⁻¹' U
      rw [hU]
      exact forwardSelf e _ hε
    · intro z hz
      change z ∈ (Subtype.val : f.dom → X) ⁻¹' U at hz
      rw [hU] at hz
      exact hz
  · intro U _ hx ε hε
    exact ⟨x,hx,(zeroSelf e _).trans_lt hε⟩

theorem prove_claim_15 : Audit.A7194.claim_15 := by
  intro X Y tx ty d e hd he hc f hf
  have hdom := inDomainCenter d e hd he f hf
  have hq : f.dom ⊆ QfunAll d e f := by
    intro x hx
    apply mem_iInter.mpr
    intro n U hu hxu
    obtain ⟨V,hv,hxv,ht⟩ := (hdom ⟨x,hx⟩).1 _ (stepPositive n)
    refine ⟨U ∩ V, ?_, ⟨hxu,hxv⟩, inter_subset_left, f.toFun ⟨x,hx⟩,
      ⟨x,hx,⟨hxu,hxv⟩,rfl⟩, fun z hz h => ht ⟨z,hz⟩ h.2⟩
    exact @IsOpen.inter X d.toTopologicalSpace U V hu hv
  choose g hg using (fun x : QfunAll d e f => existsCenter d e hc f x.property)
  refine ⟨hq,g,?_, fun x hx ht => centerUnique (hg ⟨x,ht⟩) (hdom ⟨x,hx⟩)⟩
  rw [continuous_def]
  intro V hv
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨ε,hε,hsub⟩ := innerBall e V (by rwa [he]) (g x) hx
  obtain ⟨U,hu,hxu,hU⟩ := (hg x).1 _ (half_pos hε)
  refine ⟨Subtype.val ⁻¹' U,?_,IsOpen.preimage continuous_subtype_val (by rwa [hd] at hu),hxu⟩
  intro z hz
  exact hsub (centersClose hu hz (hg z) hε hU)

theorem quasiTzero {X : Type us} [TopologicalSpace X] (d : QuasiMetric X)
    (hd : d.toTopologicalSpace = ‹TopologicalSpace X›) : T0Space X := by
  have hz (x y : X) (h : Inseparable x y) : d.d x y = 0 := by
    by_contra hne
    have hp := (d.nonneg x y).lt_of_ne (Ne.symm hne)
    have ho : IsOpen (d.ball x (d.d x y)) := hd ▸ forwardOpen d x hp
    exact (lt_irrefl (d.d x y)) ((h.mem_open_iff ho).mp (forwardSelf d x hp))
  exact ⟨fun {x y} h => (d.eq_iff x y).mpr ⟨hz x y h, hz y x h.symm⟩⟩

theorem prove_claim_17 : Audit.A7194.claim_17 := by
  intro X tx d hd hcount Y hy
  obtain ⟨_,e,hc,he⟩ := hy
  let f : PartialMap X Y := ⟨Y,id⟩
  have hf : Continuous f.toFun := continuous_id
  obtain ⟨hdom,g,hg,hge⟩ := prove_claim_15 X Y d e hd he hc f hf
  have hq := prove_claim_16 X Y d e hd he hc hcount f hf
  let Q := QfunAll d e f
  have _ : T0Space X := quasiTzero d hd
  have hpi : Pi0 2 {x : Q | (g x).val = x.val} :=
    equalizerPi2 (continuous_subtype_val.comp hg) continuous_subtype_val
  obtain ⟨A,hA,hset⟩ := ((prove_claim_3 X Q 2).2 _).mp hpi
  have heq : Y = Q ∩ A := by
    ext x
    constructor
    · intro hx
      have hxx : x ∈ Q := hdom hx
      refine ⟨hxx,?_⟩
      change (⟨x,hxx⟩ : Q) ∈ (Subtype.val : Q → X) ⁻¹' A
      rw [← hset]
      exact congrArg (fun y : Y => y.val) (hge x hx hxx)
    · rintro ⟨hx,ha⟩
      have ht : (⟨x,hx⟩ : Q) ∈ (Subtype.val : Q → X) ⁻¹' A := ha
      rw [← hset] at ht
      change (g ⟨x,hx⟩).val = x at ht
      exact ht ▸ (g ⟨x,hx⟩).property
  exact heq.symm ▸ piMeet hq hA

-- Distance to the complement, bounded above by one even for the full space.
noncomputable def openDepth {X : Type us} (d : QuasiMetric X) (U : Set X) (x : X) :=
  sInf (insert 1 (d.d x '' Uᶜ))

theorem depthBounded {X : Type us} (d : QuasiMetric X) (U : Set X) (x : X) :
    ∀ r ∈ insert 1 (d.d x '' Uᶜ), 0 ≤ r := by
  rintro _ (rfl | ⟨z,_,rfl⟩)
  · exact zero_le_one
  · exact d.nonneg _ _

theorem depthNonneg {X : Type us} (d : QuasiMetric X) (U : Set X) (x : X) :
    0 ≤ openDepth d U x := le_csInf (insert_nonempty _ _) (depthBounded d U x)

theorem depthLe {X : Type us} (d : QuasiMetric X) (U : Set X) (x : X) {r : ℝ}
    (hr : r ∈ insert 1 (d.d x '' Uᶜ)) : openDepth d U x ≤ r :=
  csInf_le ⟨0,depthBounded d U x⟩ hr

theorem depthZero {X : Type us} (d : QuasiMetric X) {U : Set X} {x : X} (hx : x ∉ U) :
    openDepth d U x = 0 := by
  refine le_antisymm (depthLe _ _ _ ?_) (depthNonneg d U x)
  exact Or.inr ⟨x,hx,zeroSelf d x⟩

theorem depthPositive {X : Type us} (d : QuasiMetric X) {U : Set X}
    (hu : @IsOpen X d.toTopologicalSpace U) {x : X} (hx : x ∈ U) : 0 < openDepth d U x := by
  obtain ⟨r,hr,hsub⟩ := innerBall d U hu x hx
  refine (lt_min one_pos hr).trans_le (le_csInf (insert_nonempty _ _) ?_)
  rintro _ (rfl | ⟨y,hy,rfl⟩)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (le_of_not_gt fun h => hy (hsub h))

theorem depthDiff {X : Type us} (d : QuasiMetric X) (U : Set X) (x y : X) :
    openDepth d U x - openDepth d U y ≤ d.d x y := by
  rw [sub_le_comm]
  apply le_csInf (insert_nonempty _ _)
  rintro _ (rfl | ⟨z,hz,rfl⟩)
  · exact (sub_le_self _ (d.nonneg x y)).trans (depthLe _ _ _ (Or.inl rfl))
  · have ht := (depthLe d U x (Or.inr ⟨z,hz,rfl⟩)).trans (d.triangle x y z)
    linarith

-- A relative drop of depth. It costs one to move from positive depth to zero.
noncomputable def dropCost (a b : ℝ) := if a = 0 then 0 else max 0 ((a-b)/a)

theorem costNonneg (a b : ℝ) : 0 ≤ dropCost a b := by
  unfold dropCost
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem costLe {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    dropCost a b ≤ t ↔ a-b ≤ t*a := by
  by_cases h : a = 0
  · simp [dropCost, h, hb, ht]
  · rw [dropCost, ite_eq_right h, max_le_iff, div_le_iff₀ (ha.lt_of_ne (Ne.symm h))]
    exact and_iff_right ht

theorem costTriangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    dropCost a c ≤ dropCost a b + dropCost b c := by
  have h1 := (costLe ha hb (costNonneg a b)).mp le_rfl
  have h2 := (costLe hb hc (costNonneg b c)).mp le_rfl
  apply (costLe ha hc (add_nonneg (costNonneg _ _) (costNonneg _ _))).mpr
  rcases le_total b a with h|h
  · nlinarith [mul_le_mul_of_nonneg_left h (costNonneg b c)]
  · have h3 : dropCost b c ≤ 1 := (costLe hb hc zero_le_one).mpr (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h3), mul_nonneg (costNonneg a b) ha]

noncomputable def fee {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (x y : X) (i : ℕ) :=
  min (stepRadius i) (dropCost (openDepth d (U i) x) (openDepth d (U i) y))

noncomputable def augmented {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (x y : X) :=
  sSup (insert (d.d x y) (range (fee d U x y)))

theorem augLower {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (x y : X) :
    d.d x y ≤ augmented d U x y ∧ ∀ i, fee d U x y i ≤ augmented d U x y := by
  have hb : BddAbove (insert (d.d x y) (range (fee d U x y))) := by
    refine ⟨max (d.d x y) 1, ?_⟩
    rintro _ (rfl | ⟨i,rfl⟩)
    · exact le_max_left _ _
    · apply (min_le_right _ _).trans
      apply le_trans _ (le_max_right _ _)
      exact (costLe (depthNonneg _ _ _) (depthNonneg _ _ _) zero_le_one).mpr
        (by linarith [depthNonneg d (U i) y])
  exact ⟨le_csSup hb (Or.inl rfl), fun i => le_csSup hb (Or.inr ⟨i,rfl⟩)⟩

theorem augUpper {X : Type us} {d : QuasiMetric X} {U : ℕ → Set X} {x y : X} {t : ℝ}
    (h : d.d x y ≤ t) (hf : ∀ i, fee d U x y i ≤ t) : augmented d U x y ≤ t := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨i,rfl⟩)
  · exact h
  · exact hf i

theorem augNonneg {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (x y : X) :
    0 ≤ augmented d U x y := (d.nonneg x y).trans (augLower d U x y).1

theorem augTriangle {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (x y z : X) :
    augmented d U x z ≤ augmented d U x y + augmented d U y z := by
  obtain ⟨h1,f1⟩ := augLower d U x y
  obtain ⟨h2,f2⟩ := augLower d U y z
  apply augUpper ((d.triangle x y z).trans (add_le_add h1 h2))
  intro i
  by_cases h : stepRadius i ≤ augmented d U x y + augmented d U y z
  · exact (min_le_left _ _).trans h
  have hx := augNonneg d U x y
  have hy := augNonneg d U y z
  have h3 := (min_le_iff.mp (f1 i)).resolve_left (by linarith)
  have h4 := (min_le_iff.mp (f2 i)).resolve_left (by linarith)
  exact (min_le_right _ _).trans
    ((costTriangle (depthNonneg _ _ _) (depthNonneg _ _ _) (depthNonneg _ _ _)).trans (add_le_add h3 h4))

theorem augSelf {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (x : X) :
    augmented d U x x = 0 := by
  apply le_antisymm _ (augNonneg _ _ _ _)
  apply augUpper (zeroSelf d x).le
  intro i
  apply (min_le_right _ _).trans
  rw [costLe (depthNonneg _ _ _) (depthNonneg _ _ _) le_rfl, sub_self, zero_mul]

noncomputable def guardedMetric {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (Y : Set X) :
    QuasiMetric Y where
  d x y := augmented d U x.val y.val
  nonneg _ _ := augNonneg _ _ _ _
  triangle _ _ _ := augTriangle _ _ _ _ _
  eq_iff x y := by
    constructor
    · rintro rfl
      exact ⟨augSelf _ _ _, augSelf _ _ _⟩
    · rintro ⟨h1,h2⟩
      apply Subtype.ext
      apply (d.eq_iff _ _).mpr
      exact ⟨le_antisymm ((augLower _ _ _ _).1.trans h1.le) (d.nonneg _ _),
        le_antisymm ((augLower _ _ _ _).1.trans h2.le) (d.nonneg _ _)⟩

-- Only finitely many penalties matter at a fixed scale. Around a fixed
-- point every one of those penalties can be made small.
theorem augLocal {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X) (x : X)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, d.d x y < δ → augmented d U x y < ε := by
  obtain ⟨N,hN⟩ := stepSmall (half_pos he)
  let r (i : ℕ) := if openDepth d (U i) x = 0 then ε/2 else ε/2 * openDepth d (U i) x
  have hp (i : ℕ) : 0 < r i := by
    unfold r
    split
    · exact half_pos he
    · next h => exact mul_pos (half_pos he) ((depthNonneg d (U i) x).lt_of_ne (Ne.symm h))
  let s := Finset.range (N+1)
  have hs : s.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hi : 0 < s.inf' hs r := (Finset.lt_inf'_iff hs).mpr (fun i _ => hp i)
  refine ⟨min (ε/2) (s.inf' hs r), lt_min (half_pos he) hi, ?_⟩
  intro y hy
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply augUpper (lt_min_iff.mp hy).1.le
  intro i
  by_cases hi : i ∈ s
  · apply (min_le_right _ _).trans
    by_cases hz : openDepth d (U i) x = 0
    · rw [dropCost, ite_eq_left hz]
      exact (half_pos he).le
    rw [costLe (depthNonneg _ _ _) (depthNonneg _ _ _) (half_pos he).le]
    have hle := (lt_min_iff.mp hy).2.trans_le (Finset.inf'_le r hi)
    rw [show r i = _ from ite_eq_right hz] at hle
    exact (depthDiff d (U i) x y).trans hle.le
  · have hge : N ≤ i := by
      rw [show s = Finset.range (N+1) from rfl, Finset.mem_range] at hi
      omega
    exact (min_le_left _ _).trans (hN i hge).le

theorem guardTopology {X : Type us} [tx : TopologicalSpace X] (d : QuasiMetric X)
    (hd : d.toTopologicalSpace = tx) (U : ℕ → Set X) (Y : Set X) :
    (guardedMetric d U Y).toTopologicalSpace = (inferInstance : TopologicalSpace Y) := by
  subst tx
  let _ := d.toTopologicalSpace
  let e := guardedMetric d U Y
  apply TopologicalSpace.ext
  funext V
  apply propext
  constructor
  · intro hv
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨ε,he,hs⟩ := innerBall e V hv x hx
    obtain ⟨δ,hδ,ht⟩ := augLocal d U x.val he
    refine ⟨Subtype.val ⁻¹' d.ball x.val δ, ?_,
      (forwardOpen d x.val hδ).preimage continuous_subtype_val, forwardSelf d x.val hδ⟩
    exact fun y hy => hs (ht y.val hy)
  · intro hv
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hv
    apply (@isOpen_iff_forall_mem_open Y e.toTopologicalSpace _).mpr
    intro x hx
    obtain ⟨δ,hδ,ht⟩ := innerBall d W hw x.val hx
    refine ⟨e.ball x δ,?_,forwardOpen e x hδ,forwardSelf e x hδ⟩
    exact fun y hy => ht (lt_of_le_of_lt (augLower d U x.val y.val).1 hy)

theorem augClosedRight {X : Type us} (d : QuasiMetric X) (U : ℕ → Set X)
    (x z : X) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ δ : ℝ, 0 < δ → ∃ y, d.d y z < δ ∧ augmented d U x y ≤ t) :
    augmented d U x z ≤ t := by
  apply augUpper
  · apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨y,hy,hy'⟩ := h δ hδ
    exact (d.triangle _ _ _).trans (add_le_add ((augLower d U x y).1.trans hy') hy.le)
  · intro i
    by_cases hi : stepRadius i ≤ t
    · exact (min_le_left _ _).trans hi
    apply (min_le_right _ _).trans
    rw [costLe (depthNonneg _ _ _) (depthNonneg _ _ _) ht]
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨y,hy,hy'⟩ := h δ hδ
    have hc := (min_le_iff.mp (((augLower d U x y).2 i).trans hy')).resolve_left hi
    rw [costLe (depthNonneg _ _ _) (depthNonneg _ _ _) ht] at hc
    linarith [depthDiff d (U i) y z]

theorem guardedComplete {X : Type us} (d : QuasiMetric X) (hd : d.Complete)
    (U V : ℕ → Set X) (hu : ∀ i, @IsOpen X d.toTopologicalSpace (U i))
    (hv : ∀ i, @IsOpen X d.toTopologicalSpace (V i)) (Y : Set X)
    (he : Yᶜ = ⋃ i, V i \ U i) : (guardedMetric d U Y).Complete := by
  intro x hc
  let u (n : ℕ) := (x n).val
  have hc' : d.Cauchy u := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun m n hn hnm => lt_of_le_of_lt (augLower d U (u n) (u m)).1 (hN m n hn hnm)⟩
  obtain ⟨z,hz⟩ := hd u hc'
  have hr (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, augmented d U (u n) z < ε := by
    obtain ⟨N,hN⟩ := hc _ (half_pos hε)
    refine ⟨N,?_⟩
    intro n hn
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply augClosedRight d U (u n) z (half_pos hε).le
    intro δ hδ
    obtain ⟨M,hM⟩ := hz δ hδ
    let m := max n M
    exact ⟨u m, (max_lt_iff.mp (hM m (le_max_right _ _))).1,
      (show augmented d U (u n) (u m) < ε/2 from hN m n hn (le_max_left _ _)).le⟩
  have hy : z ∈ Y := by
    by_contra hbad
    have hout : z ∈ Yᶜ := hbad
    rw [he,mem_iUnion] at hout
    obtain ⟨i,hzi,hzu⟩ := hout
    obtain ⟨δ,hδ,hsub⟩ := innerBall d (V i) (hv i) z hzi
    obtain ⟨M,hM⟩ := hz δ hδ
    obtain ⟨N,hN⟩ := hr _ (lt_min (stepPositive i) one_pos)
    let n := max N M
    have hn : u n ∈ V i := hsub (max_lt_iff.mp (hM n (le_max_right _ _))).2
    have hi : u n ∈ U i := by
      by_contra hi
      have ho : u n ∈ ⋃ j, V j \ U j := mem_iUnion.mpr ⟨i,hn,hi⟩
      rw [← he] at ho
      exact ho (x n).property
    have hd0 := depthPositive d (hu i) hi
    have hb := lt_of_le_of_lt ((augLower d U (u n) z).2 i) (hN n (le_max_left _ _))
    rw [fee,dropCost, depthZero d hzu, ite_eq_right hd0.ne', sub_zero, div_self hd0.ne',
      max_eq_right zero_le_one] at hb
    exact lt_irrefl _ hb
  refine ⟨⟨z,hy⟩,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hlocal⟩ := augLocal d U z hε
  obtain ⟨M,hM⟩ := hz δ hδ
  obtain ⟨N,hN⟩ := hr ε hε
  refine ⟨max M N,?_⟩
  intro n hn
  obtain ⟨hm,hN'⟩ := max_le_iff.mp hn
  exact max_lt (hN n hN') (hlocal (u n) (max_lt_iff.mp (hM n hm)).2)

theorem prove_claim_18 : Audit.A7194.claim_18 := by
  intro X tx d hd hc Y hy
  obtain ⟨V,U,hv,hu,he⟩ := sigmaTwoCover (show Sigma0 2 Yᶜ from hy)
  refine ⟨guardedMetric d U Y, guardedComplete d hc U V ?_ ?_ Y he, guardTopology d hd U Y⟩
  · rwa [hd]
  · rwa [hd]

theorem prove_claim_19 : Audit.A7194.claim_19 := by
  rintro X tx ⟨hx,d,hc,hd⟩ Y
  exact ⟨prove_claim_17 X d hd hx Y, fun h => ⟨inferInstance,prove_claim_18 X d hd hc Y h⟩⟩

theorem cardinalByHat {X : Type us} (d : QuasiMetric X) (hd : d.Complete)
    (hs : @TopologicalSpace.SeparableSpace X d.hatTopology) (hx : ¬ Countable X) :
    Cardinal.mk X = Cardinal.continuum := by
  let _ := d.hatTopology
  have htop (s : Set X) : IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d.hat x y < ε → y ∈ s := by
    constructor
    · intro h x hx
      obtain ⟨r,hr,ht⟩ := innerBall (symmetricQ d) s h x hx
      exact ⟨r,hr,fun _ hy => ht hy⟩
    · intro h
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨r,hr,ht⟩ := h x hx
      exact ⟨(symmetricQ d).ball x r,fun _ hy => ht _ hy,forwardOpen _ _ hr,forwardSelf _ _ hr⟩
  have hsym (x y : X) : d.hat x y = d.hat y x := max_comm _ _
  let _ : MetricSpace X := MetricSpace.ofDistTopology d.hat (zeroSelf (symmetricQ d))
    hsym (symmetricQ d).triangle htop (fun x y h =>
      ((symmetricQ d).eq_iff x y).mpr ⟨h,(hsym y x).trans h⟩)
  have _ : CompleteSpace X := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    have hcy : d.Cauchy u := by
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N,?_⟩
      intro m n hn hnm
      have h : d.hat (u n) (u m) < ε := hN n hn m (hn.trans hnm)
      exact (max_lt_iff.mp h).1
    obtain ⟨x,hx⟩ := hd u hcy
    exact ⟨x,Metric.tendsto_nhds.mpr fun ε hε => Filter.eventually_atTop.mpr (hx ε hε)⟩
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let e := PolishSpace.measurableEquivOfNotCountable (α := X) (β := ℝ) hx not_countable
  simpa only [Cardinal.lift_id', Cardinal.mk_real, Cardinal.lift_continuum] using
    Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩

theorem prove_claim_13 : Audit.A7194.claim_13 := by
  rintro X tx ⟨hs,d,hc,hd⟩ hx
  apply cardinalByHat d hc _ hx
  exact (prove_claim_11 X d).mp (by rwa [hd])

open Topology WithScott

abbrev ScottSet := WithScott (Set ℕ)

def containsBit (i : ℕ) : Set ScottSet := {x | i ∈ ofScott x}

theorem bitOpen (i : ℕ) : IsOpen (containsBit i) := by
  apply (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mpr
  constructor
  · intro x y hxy hx
    exact (show ofScott x ⊆ ofScott y from hxy) hx
  · intro D _ _ _ x hsup hx
    by_contra h
    have ht : x ≤ toScott ({i}ᶜ : Set ℕ) := by
      apply hsup.2
      intro y hy
      change ofScott y ⊆ ({i}ᶜ : Set ℕ)
      intro j hj he
      have hji : j = i := he
      subst j
      exact h ⟨y,hy,hj⟩
    exact (show ofScott x ⊆ ({i}ᶜ : Set ℕ) from ht) hx rfl

def bitCone (F : Finset ℕ) : Set ScottSet := {x | ↑F ⊆ ofScott x}

theorem coneOpen (F : Finset ℕ) : IsOpen (bitCone F) := by
  have h : bitCone F = ⋂ i ∈ F, containsBit i := by
    ext x
    simp only [bitCone, containsBit, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i hi => h hi,fun h _ hi => h _ hi⟩
  rw [h]
  exact isOpen_biInter_finset fun i _ => bitOpen i

noncomputable def initialBits (x : ScottSet) (n : ℕ) : Finset ℕ :=
  open Classical in (Finset.range n).filter (fun i => i ∈ ofScott x)

theorem initialSpec {x : ScottSet} {n i : ℕ} :
    i ∈ initialBits x n ↔ i < n ∧ i ∈ ofScott x := by
  classical
  simp [initialBits]

theorem coneBasis (U : Set ScottSet) (hu : IsOpen U) (x : ScottSet) (hx : x ∈ U) :
    ∃ n, bitCone (initialBits x n) ⊆ U := by
  let F (n : ℕ) := toScott (↑(initialBits x n) : Set ℕ)
  have hm : Monotone F := by
    intro m n h
    change (initialBits x m : Set ℕ) ⊆ (initialBits x n : Set ℕ)
    intro i hi
    obtain ⟨hi,hix⟩ := initialSpec.mp hi
    exact initialSpec.mpr ⟨hi.trans_le h,hix⟩
  have hd : DirectedOn (· ≤ ·) (range F) := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    exact ⟨F (max m n),mem_range_self _,hm (le_max_left _ _),hm (le_max_right _ _)⟩
  have hs : IsLUB (range F) x := by
    constructor
    · rintro _ ⟨n,rfl⟩
      change (initialBits x n : Set ℕ) ⊆ ofScott x
      exact fun _ hi => (initialSpec.mp hi).2
    · intro y hy
      change ofScott x ⊆ ofScott y
      intro i hi
      have ht : (initialBits x (i+1) : Set ℕ) ⊆ ofScott y := hy (mem_range_self (i+1))
      exact ht (initialSpec.mpr ⟨Nat.lt_succ_self i,hi⟩)
  obtain ⟨hup,hin⟩ := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hu
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := hin (mem_univ _) (range_nonempty F) hd hs hx
  exact ⟨n,fun y hy => hup (show F n ≤ y from hy) hn⟩

theorem scottCountable : SecondCountableTopology ScottSet := by
  apply TopologicalSpace.IsTopologicalBasis.secondCountableTopology _ (countable_range bitCone)
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨F,rfl⟩
    exact coneOpen F
  · intro x U hx hu
    obtain ⟨n,hn⟩ := coneBasis U hu x hx
    exact ⟨_,mem_range_self _, fun _ hi => (initialSpec.mp hi).2,hn⟩

noncomputable def bitDist (x y : ScottSet) : ℝ :=
  sSup (insert 0 (stepRadius '' (ofScott x \ ofScott y)))

theorem bitLower (x y : ScottSet) :
    0 ≤ bitDist x y ∧ ∀ i ∈ ofScott x, i ∉ ofScott y → stepRadius i ≤ bitDist x y := by
  have hb : BddAbove (insert 0 (stepRadius '' (ofScott x \ ofScott y))) := by
    refine ⟨1,?_⟩
    rintro _ (rfl | ⟨i,_,rfl⟩)
    · exact zero_le_one
    rw [stepRadius, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨le_csSup hb (Or.inl rfl), fun i h g => le_csSup hb (Or.inr ⟨i,⟨h,g⟩,rfl⟩)⟩

theorem bitUpper {x y : ScottSet} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ ofScott x, i ∉ ofScott y → stepRadius i ≤ r) : bitDist x y ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨i,⟨hi,hn⟩,rfl⟩)
  · exact hr
  · exact h i hi hn

theorem bitZero (x y : ScottSet) : bitDist x y = 0 ↔ ofScott x ⊆ ofScott y := by
  constructor
  · intro h i hi
    by_contra hn
    exact (stepPositive i).not_ge (((bitLower _ _).2 i hi hn).trans h.le)
  · intro h
    exact le_antisymm (bitUpper le_rfl fun _ hi hn => (hn (h hi)).elim) (bitLower _ _).1

noncomputable def bitMetric : QuasiMetric ScottSet where
  d := bitDist
  nonneg x y := (bitLower x y).1
  eq_iff x y := by
    rw [bitZero, bitZero, ← Set.Subset.antisymm_iff, WithScott.ofScott_inj]
  triangle x y z := by
    apply bitUpper (add_nonneg (bitLower _ _).1 (bitLower _ _).1)
    intro i h g
    by_cases hy : i ∈ ofScott y
    · exact ((bitLower y z).2 i hy g).trans (le_add_of_nonneg_left (bitLower _ _).1)
    · exact ((bitLower x y).2 i h hy).trans (le_add_of_nonneg_right (bitLower _ _).1)

theorem bitSmall {N : ℕ} {ε : ℝ} (he : 0 < ε) (hs : ∀ n ≥ N, stepRadius n < ε/2)
    {x y : ScottSet} (h : ∀ i < N, i ∈ ofScott x → i ∈ ofScott y) :
    bitDist x y < ε := by
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply bitUpper (half_pos he).le
  intro i hi hn
  exact (hs i (le_of_not_gt fun hlt => hn (h i hlt hi))).le

theorem bitTopology : bitMetric.toTopologicalSpace = (inferInstance : TopologicalSpace ScottSet) := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro h
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨ε,he,hsub⟩ := innerBall bitMetric U h x hx
    obtain ⟨N,hN⟩ := stepSmall (half_pos he)
    refine ⟨bitCone (initialBits x N),?_,coneOpen _,fun _ hi => (initialSpec.mp hi).2⟩
    intro y hy
    apply hsub
    exact bitSmall he hN (fun _ hi hx' => hy (initialSpec.mpr ⟨hi,hx'⟩))
  · intro h
    apply (@isOpen_iff_forall_mem_open _ bitMetric.toTopologicalSpace _).mpr
    intro x hx
    obtain ⟨n,hn⟩ := coneBasis U h x hx
    let s := Finset.range (n+1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hp : 0 < s.inf' hs stepRadius := (Finset.lt_inf'_iff hs).mpr fun i _ => stepPositive i
    refine ⟨_,?_,forwardOpen bitMetric x hp,forwardSelf bitMetric x hp⟩
    intro y hy
    apply hn
    intro i hi
    obtain ⟨hi,hi'⟩ := initialSpec.mp hi
    by_contra hbad
    have his : i ∈ s := Finset.mem_range.mpr (by omega)
    exact (lt_irrefl _) (((Finset.inf'_le stepRadius his).trans
      ((bitLower x y).2 i hi' hbad)).trans_lt hy)

theorem bitComplete : bitMetric.Complete := by
  intro x hc
  let z : ScottSet := toScott {i : ℕ | ∃ N, ∀ n ≥ N, i ∈ ofScott (x n)}
  have hstab (i : ℕ) : ∃ N, ∀ n ≥ N, (i ∈ ofScott (x n) ↔ i ∈ ofScott z) := by
    by_cases hi : i ∈ ofScott z
    · obtain ⟨N,hN⟩ := (show ∃ N, ∀ n ≥ N, i ∈ ofScott (x n) from hi)
      exact ⟨N,fun n hn => iff_of_true (hN n hn) hi⟩
    · obtain ⟨N,hN⟩ := hc _ (stepPositive i)
      refine ⟨N,fun n hn => iff_of_false ?_ hi⟩
      intro h
      apply hi
      refine ⟨n,?_⟩
      intro m hm
      by_contra hbad
      exact (lt_irrefl _) (((bitLower _ _).2 i h hbad).trans_lt (hN m n hn hm))
  choose N hN using hstab
  refine ⟨z,?_⟩
  intro ε he
  obtain ⟨r,hr⟩ := stepSmall (half_pos he)
  refine ⟨(Finset.range r).sup N,?_⟩
  intro n hn
  have hbit (i : ℕ) (hi : i < r) : i ∈ ofScott (x n) ↔ i ∈ ofScott z :=
    hN i n ((Finset.le_sup (f := N) (Finset.mem_range.mpr hi)).trans hn)
  exact max_lt (bitSmall he hr (fun i hi => (hbit i hi).mp))
    (bitSmall he hr (fun i hi => (hbit i hi).mpr))

theorem scottQuasi : IsQuasiPolish ScottSet :=
  ⟨scottCountable,bitMetric,bitComplete,bitTopology⟩

def pullMetric {X : Type us} {Y : Type vs} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (d : QuasiMetric Y) : QuasiMetric X where
  d x y := d.d (e x) (e y)
  nonneg _ _ := d.nonneg _ _
  triangle _ _ _ := d.triangle _ _ _
  eq_iff x y := by rw [← d.eq_iff]; exact e.injective.eq_iff.symm

theorem quasiTransfer {X : Type us} {Y : Type vs} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : IsQuasiPolish Y) : IsQuasiPolish X := by
  obtain ⟨hs,d,hc,hd⟩ := h
  let D := pullMetric e d
  refine ⟨e.isEmbedding.secondCountableTopology,D,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hc (fun n => e (x n)) hx
    refine ⟨e.symm y,?_⟩
    intro ε he
    obtain ⟨N,hN⟩ := hy _ he
    refine ⟨N,?_⟩
    intro n hn
    change d.hat (e (x n)) (e (e.symm y)) < ε
    rw [e.apply_symm_apply]
    exact hN n hn
  · apply TopologicalSpace.ext
    funext U
    apply propext
    constructor
    · intro hU
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨r,hr,ht⟩ := innerBall D U hU x hx
      have ho := forwardOpen d (e x) hr
      rw [hd] at ho
      exact ⟨_,ht,ho.preimage e.continuous,forwardSelf d (e x) hr⟩
    · intro hU
      apply (@isOpen_iff_forall_mem_open _ D.toTopologicalSpace _).mpr
      intro x hx
      have hV := e.isOpenMap U hU
      obtain ⟨r,hr,ht⟩ := innerBall d (e '' U) (by rwa [hd]) (e x) (mem_image_of_mem _ hx)
      refine ⟨_,?_,forwardOpen D x hr,forwardSelf D x hr⟩
      intro y hy
      exact (e.injective.mem_set_image).mp (ht (show e y ∈ d.ball (e x) r from hy))

theorem existsScottEmbedding (X : Type us) [TopologicalSpace X] [SecondCountableTopology X]
    [T0Space X] : ∃ f : X → ScottSet, IsEmbedding f := by
  obtain ⟨B,hb,hl⟩ := basisSequence X
  let f (x : X) : ScottSet := toScott {i : ℕ | x ∈ B i}
  have hi : IsInducing f := by
    apply IsInducing.mk
    apply TopologicalSpace.ext
    funext U
    apply propext
    rw [isOpen_induced_iff]
    constructor
    · intro h
      refine ⟨⋃ i, ⋃ (_ : B i ⊆ U), containsBit i, isOpen_iUnion
        (fun i => isOpen_iUnion fun _ => bitOpen i), ?_⟩
      ext x
      simp only [mem_preimage, mem_iUnion, containsBit, mem_ofPred_eq]
      constructor
      · rintro ⟨i,hi,hx⟩
        exact hi hx
      · intro hx
        obtain ⟨i,hi,hs⟩ := hl x U h hx
        exact ⟨i,hs,hi⟩
    · rintro ⟨V,hv,rfl⟩
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨n,hn⟩ := coneBasis V hv (f x) hx
      let F := initialBits (f x) n
      refine ⟨⋂ i ∈ F, B i,?_,isOpen_biInter_finset (fun i _ => hb i),?_⟩
      · intro y hy
        exact hn (show f y ∈ bitCone F from fun i hi => mem_iInter.mp (mem_iInter.mp hy i) hi)
      · apply mem_iInter.mpr
        intro i
        exact mem_iInter.mpr fun hi => (initialSpec.mp hi).2
  exact ⟨f,hi,hi.injective⟩

theorem prove_claim_20 : Audit.A7194.claim_20 := by
  intro X tx
  constructor
  · intro h
    have hs := h.1
    obtain ⟨d,_,hd⟩ := h.2
    have _ := quasiTzero d hd
    obtain ⟨f,hf⟩ := existsScottEmbedding X
    let e := hf.toHomeomorph
    have hr : IsQuasiPolish (range f) := quasiTransfer e.symm h
    exact ⟨range f,(prove_claim_19 ScottSet scottQuasi _).mp hr,⟨e⟩⟩
  · rintro ⟨A,hA,⟨e⟩⟩
    exact quasiTransfer e ((prove_claim_19 ScottSet scottQuasi A).mpr hA)

end Sub.S7926
