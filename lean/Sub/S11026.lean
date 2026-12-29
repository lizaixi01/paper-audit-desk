import Mathlib
import Audit.A8006

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11026

open Audit.A8006 Set TopologicalSpace MeasureTheory
open scoped Classical
universe u
private theorem hatFindRadius {X : Type u} (D : X → X → ℝ)
    (tri : ∀ a b c, D a c ≤ D a b + D b c) (x : X) (S : Set X)
    (ho : GenerateOpen {U : Set X | ∃ a ε, 0 < ε ∧ U = {b | D a b < ε}} S)
    (hx : x ∈ S) : ∃ ε : ℝ, 0 < ε ∧ ∀ y, D x y < ε → y ∈ S := by
  induction ho with
  | basic U hU =>
    obtain ⟨a, r, _, rfl⟩ := hU
    change D a x < r at hx
    refine ⟨r - D a x, sub_pos.mpr hx, ?_⟩
    intro y hy
    change D a y < r
    linarith [tri a x y]
  | univ => exact ⟨1, one_pos, fun _ _ => trivial⟩
  | inter S T _ _ ihS ihT =>
    obtain ⟨r, hr, hS⟩ := ihS hx.1
    obtain ⟨s, hs, hT⟩ := ihT hx.2
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro y hy
    exact ⟨hS y (lt_min_iff.mp hy).1, hT y (lt_min_iff.mp hy).2⟩
  | sUnion A _ ih =>
    obtain ⟨U, hU, hUx⟩ := hx
    obtain ⟨r, hr, hS⟩ := ih U hU hUx
    exact ⟨r, hr, fun y hy => mem_sUnion.mpr ⟨U, hU, hS y hy⟩⟩

private theorem hatTriangular {X : Type u} (d : QuasiMetric X) (a b c : X) :
    d.hat a c ≤ d.hat a b + d.hat b c := by
  unfold QuasiMetric.hat
  refine max_le ((d.triangle a b c).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  rw [add_comm]
  exact (d.triangle c b a).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

private theorem hatClosed {X : Type u} (d : QuasiMetric X) (U : Set X) (r : ℝ) :
    @IsClosed X d.toTopologicalSpace {x | ∀ y ∈ U, d.d x y ≤ r} := by
  let : TopologicalSpace X := d.toTopologicalSpace
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬ ∀ y ∈ U, d.d x y ≤ r at hx
  push Not at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hp : 0 < d.d x y - r := sub_pos.mpr hxy
  refine ⟨d.ball x (d.d x y - r), ?_, ?_, ?_⟩
  · intro z hz hz'
    change d.d x z < d.d x y - r at hz
    change ∀ y ∈ U, d.d z y ≤ r at hz'
    linarith [hz' y hy, d.triangle x z y]
  · exact GenerateOpen.basic _ ⟨x, _, hp, rfl⟩
  · change d.d x x < _
    rwa [((d.eq_iff x x).mp rfl).1]

theorem hatSec {X : Type u} (d : QuasiMetric X)
    (h : @SecondCountableTopology X d.toTopologicalSpace) :
    @SecondCountableTopology X d.hatTopology ∧
      @borel X d.hatTopology ≤ @borel X d.toTopologicalSpace := by
  obtain ⟨B, hc, _, hb⟩ := @exists_countable_basis X d.toTopologicalSpace h
  -- The network sets are intersections of forward-open and forward-closed sets.
  let cell (U : Set X) (q : ℚ) := U ∩ {z | ∀ y ∈ U, d.d z y ≤ (q : ℝ)}
  let N := image2 cell B univ
  have hcN : N.Countable := hc.image2 countable_univ cell
  have hmN (V : Set X) (hV : V ∈ N) :
      @MeasurableSet X (@borel X d.toTopologicalSpace) V := by
    let : TopologicalSpace X := d.toTopologicalSpace
    let : MeasurableSpace X := borel X
    let : BorelSpace X := ⟨rfl⟩
    obtain ⟨U, hU, q, _, rfl⟩ := mem_image2.mp hV
    exact (hb.isOpen hU).measurableSet.inter (hatClosed d U q).measurableSet
  let : TopologicalSpace X := d.hatTopology
  have refineN (x : X) (S : Set X) (hx : x ∈ S) (ho : IsOpen S) :
      ∃ V ∈ N, x ∈ interior V ∧ V ⊆ S := by
    obtain ⟨ε, hε, hS⟩ := hatFindRadius d.hat (hatTriangular d) x S ho hx
    obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
    have hp : 0 < (q : ℝ) / 2 := half_pos hq
    have hxx := ((d.eq_iff x x).mp rfl).1
    have hBall : @IsOpen X d.toTopologicalSpace (d.ball x (q / 2)) :=
      GenerateOpen.basic _ ⟨x, _, hp, rfl⟩
    have hcenter : x ∈ d.ball x ((q : ℝ) / 2) := by
      change d.d x x < _
      rwa [hxx]
    obtain ⟨U, hU, hxu, hsub⟩ := @IsTopologicalBasis.exists_subset_of_mem_open
      X d.toTopologicalSpace B hb x _ hcenter hBall
    obtain ⟨δ, hδ, hD⟩ := hatFindRadius d.d d.triangle x U (@IsTopologicalBasis.isOpen
      X d.toTopologicalSpace U B hb hU) hxu
    refine ⟨cell U q, mem_image2.mpr ⟨U, hU, q, mem_univ _, rfl⟩, ?_, ?_⟩
    · -- Half the radius leaves room for a whole symmetric ball about x.
      have hmin := lt_min hδ hp
      refine mem_interior.mpr ⟨d.hatBall x (min δ (q / 2)), ?_, ?_, ?_⟩
      · intro z hz
        change max (d.d x z) (d.d z x) < min δ ((q : ℝ) / 2) at hz
        obtain ⟨hz₁, hz₂⟩ := lt_min_iff.mp hz
        refine ⟨hD z (max_lt_iff.mp hz₁).1, ?_⟩
        intro y hy
        have hxy : d.d x y < (q : ℝ) / 2 := hsub hy
        linarith [d.triangle z x y, (max_lt_iff.mp hz₂).2]
      · exact GenerateOpen.basic _ ⟨x, _, hmin, rfl⟩
      · change max (d.d x x) (d.d x x) < _
        rwa [hxx, max_self]
    · intro y hy
      have hxy : d.d x y < (q : ℝ) / 2 := hsub hy.1
      exact hS y (max_lt (by linarith) (lt_of_le_of_lt (hy.2 x hxu) hqε))
  constructor
  · have hbN : IsTopologicalBasis (interior '' N) := by
      apply isTopologicalBasis_of_isOpen_of_nhds
      · rintro _ ⟨V, _, rfl⟩
        exact isOpen_interior
      · intro x S hx ho
        obtain ⟨V, hV, hxi, hVS⟩ := refineN x S hx ho
        exact ⟨interior V, mem_image_of_mem _ hV, hxi, interior_subset.trans hVS⟩
    exact hbN.secondCountableTopology (hcN.image _)
  · apply MeasurableSpace.generateFrom_le
    intro S ho
    -- Use the network sets themselves, since their interiors need not be forward-open.
    have hS : S = ⋃₀ {V ∈ N | V ⊆ S} := by
      ext x
      constructor
      · intro hx
        obtain ⟨V, hV, hxi, hVS⟩ := refineN x S hx ho
        exact mem_sUnion.mpr ⟨V, ⟨hV, hVS⟩, interior_subset hxi⟩
      · rintro ⟨V, ⟨_, hVS⟩, hx⟩
        exact hVS hx
    rw [hS]
    exact MeasurableSet.sUnion (hcN.mono fun _ hV => hV.1) (fun V hV => hmN V hV.1)

theorem hatPol {X : Type u} (d : QuasiMetric X) (hc : d.Complete)
    (hs : @SecondCountableTopology X d.hatTopology) (h : ¬ Countable X) :
    ∃ g : X → (ℕ → Bool), @Measurable X (ℕ → Bool) (@borel X d.hatTopology) _ g ∧
      Function.Surjective g := by
  let : MetricSpace X := {
    dist := d.hat
    dist_self := fun x => by
      exact (max_self _).trans (((d.eq_iff x x).mp rfl).1)
    dist_comm := fun x y => max_comm _ _
    dist_triangle := fun x y z => by
      apply max_le
      · exact (d.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      · rw [add_comm]
        exact (d.triangle z y x).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    eq_of_dist_eq_zero := by
      intro x y hxy
      apply (d.eq_iff x y).mpr
      exact ⟨le_antisymm ((le_max_left _ _).trans hxy.le) (d.nonneg x y),
        le_antisymm ((le_max_right _ _).trans hxy.le) (d.nonneg y x)⟩
  }
  have ball_eq (x : X) (ε : ℝ) : d.hatBall x ε = Metric.ball x ε := by
    ext y
    change dist x y < ε ↔ dist y x < ε
    rw [dist_comm]
  have hb : IsTopologicalBasis {U : Set X | ∃ x ε, 0 < ε ∧ U = d.hatBall x ε} := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro U ⟨x, ε, _, rfl⟩
      rw [ball_eq]
      exact Metric.isOpen_ball
    · intro x U hx hU
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨Metric.ball x ε, ⟨x, ε, hε, (ball_eq x ε).symm⟩, Metric.mem_ball_self hε, hsub⟩
  have ht : d.hatTopology = (inferInstance : TopologicalSpace X) := hb.eq_generateFrom.symm
  rw [ht] at hs ⊢
  let : CompleteSpace X := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro x hx
    -- A two-sided metric Cauchy bound also controls the forward quasi-metric.
    have hq : d.Cauchy x := by
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
      exact ⟨N, fun m n hn hnm =>
        lt_of_le_of_lt (le_max_left _ _) (hN n hn m (hn.trans hnm))⟩
    obtain ⟨z, hz⟩ := hc x hq
    exact ⟨z, Metric.tendsto_atTop.mpr hz⟩
  borelize X
  let e := PolishSpace.measurableEquivNatBoolOfNotCountable h
  exact ⟨e, e.measurable, e.surjective⟩

theorem jlSigmaUnion {X : Type u} [TopologicalSpace X] {α : Ordinal.{0}} (hα : 1 ≤ α)
    (U : ℕ → Set X) (hU : ∀ i, Sigma0 α (U i)) : Sigma0 α (⋃ i, U i) := by
  rcases hα.eq_or_lt with he | ht
  · subst α
    have hopen (V : Set X) (hV : Sigma0 1 V) : IsOpen V := by
      cases hV with
      | basic h => exact h
      | union h => exact (lt_irrefl _ h).elim
    exact .basic (isOpen_iUnion fun i => hopen _ (hU i))
  have split (V : Set X) (hV : Sigma0 α V) :
      ∃ (B C : ℕ → Set X) (β : ℕ → Ordinal.{0}), (∀ i, β i < α) ∧
        (∀ i, Sigma0 (β i) (B i)) ∧ (∀ i, Sigma0 (β i) (C i)) ∧ V = ⋃ i, B i \ C i := by
    cases hV with
    | basic => exact (lt_irrefl _ ht).elim
    | union _ B C β hβ hB hC => exact ⟨B, C, β, hβ, hB, hC, rfl⟩
  choose B C β hβ hB hC he using fun i => split _ (hU i)
  let flatten {Z : Type u} (f : ℕ → ℕ → Z) := fun n : ℕ => f n.unpair.1 n.unpair.2
  have heq : (⋃ i, U i) = ⋃ n, flatten B n \ flatten C n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [he] at hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨Nat.pair i j, by simpa only [flatten, Nat.unpair_pair] using hj⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨n.unpair.1, ?_⟩
      rw [he]
      exact mem_iUnion.mpr ⟨n.unpair.2, hn⟩
  rw [heq]
  exact .union ht (flatten B) (flatten C) (fun n => β n.unpair.1 n.unpair.2)
    (fun _ => hβ _ _) (fun _ => hB _ _) (fun _ => hC _ _)

theorem collapse {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {α : Ordinal.{0}} (hα : 1 ≤ α)
    (heq : {A : Set X | Sigma0 α A} = {A : Set X | Pi0 α A})
    (A : Set X) (hA : MeasurableSet A) : Sigma0 α A := by
  have hopen (V : Set X) (hV : IsOpen V) : Sigma0 α V := by
    rcases hα.eq_or_lt with he | ht
    · subst α
      exact .basic hV
    · simpa only [sdiff_empty, iUnion_const] using
        Sigma0.union ht (fun _ => V) (fun _ => ∅) (fun _ => 1)
          (fun _ => ht) (fun _ => .basic hV) (fun _ => .basic isOpen_empty)
  rw [BorelSpace.measurable_eq (α := X)] at hA
  refine MeasurableSpace.generateFrom_induction {V : Set X | IsOpen V}
    (fun V _ => Sigma0 α V) (fun V ho _ => hopen V ho) (hopen _ isOpen_empty) ?_
    (fun U _ hU => jlSigmaUnion hα U hU) A hA
  intro V _ hV
  change V ∈ {A : Set X | Pi0 α A}
  rw [← heq]
  exact hV

abbrev Bits := ℕ → Bool

def readable {X : Type u} [MeasurableSpace X] (U : Bits → Set X) : Prop :=
  ∀ g : X → Bits, Measurable g → MeasurableSet {x | x ∈ U (g x)}

theorem openBook (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ U : Bits → Set X, readable U ∧ ∀ A : Set X, IsOpen A → ∃ b, U b = A := by
  obtain ⟨B,hB,_,h⟩ := exists_countable_basis X
  have : Countable B := hB.to_subtype
  obtain ⟨e,he⟩ := Countable.exists_injective_nat B
  let U := fun (b : Bits) => {x : X | ∃ i : B, b (e i) = true ∧ x ∈ i.val}
  refine ⟨U, ?_, ?_⟩
  · intro g hg
    have eq : {x | x ∈ U (g x)} =
        ⋃ i : B, ((fun x => g x (e i)) ⁻¹' {true}) ∩ i.val := by
      ext
      simp [U]
    rw [eq]
    exact MeasurableSet.iUnion fun i =>
      ((measurableSet_singleton true).preimage (measurable_pi_iff.mp hg (e i))).inter
        (h.isOpen i.property).measurableSet
  intro A hA
  let t := fun i : B => decide (i.val ⊆ A)
  refine ⟨Function.extend e t (fun _ => false), ?_⟩
  ext x
  change (∃ i : B, Function.extend e t (fun _ => false) (e i) = true ∧ x ∈ i.val) ↔ x ∈ A
  simp only [he.extend_apply, t, decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact hi hx
  intro hx
  obtain ⟨V,hV,hx,hVA⟩ := h.isOpen_iff.mp hA x hx
  exact ⟨⟨V,hV⟩,hVA,hx⟩

theorem bookCode {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (α : Ordinal.{0}) (hα : α < Ordinal.omega 1) :
    ∃ U : Bits → Set X, readable U ∧ (∃ b, U b = ∅) ∧
      ∀ A, Sigma0 α A → ∃ b, U b = A := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h1 : 1 < α
    case neg =>
      obtain ⟨O,ho,hO⟩ := openBook X
      refine ⟨O,ho,hO _ isOpen_empty,fun A hA => hO A ?_⟩
      cases hA with
      | basic h => exact h
      | union h => exact (h1 h).elim
    have : Countable (Iio α) := (Cardinal.countable_Iio_of_lt_omega_one hα).to_subtype
    choose U hr hz hu using fun i : Iio α => ih i.val i.property (lt_trans i.property hα)
    choose zero _hzero using hz
    obtain ⟨e,he⟩ := Countable.exists_injective_nat (ℕ × Iio α × Bool × ℕ)
    let part := fun (b : Bits) (n : ℕ) (i : Iio α) (v : Bool) (k : ℕ) => b (e (n,i,v,k))
    let V := fun (b : Bits) => ⋃ n : ℕ, ⋃ i : Iio α,
      U i (part b n i false) \ U i (part b n i true)
    have hV : readable V := by
      intro g hg
      have eq : {x | x ∈ V (g x)} = ⋃ n : ℕ, ⋃ i : Iio α,
          {x | x ∈ U i (part (g x) n i false)} \ {x | x ∈ U i (part (g x) n i true)} := by
        ext
        simp [V]
      rw [eq]
      have aux (n) (i) (v) := hr i (fun x => part (g x) n i v)
        (measurable_pi_iff.mpr (fun k => measurable_pi_iff.mp hg (e (n,i,v,k))))
      exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i =>
        (aux n i false).diff (aux n i true)
    refine ⟨V,hV,⟨fun _ => false,?_⟩,?_⟩
    · simp [V, part]
    intro A hA
    cases hA with
    | basic => exact (lt_irrefl _ h1).elim
    | union h B C β hβ hB hC =>
      let j : ℕ → Iio α := fun n => ⟨β n,hβ n⟩
      choose b hb using fun n => hu (j n) (B n) (hB n)
      choose c hc using fun n => hu (j n) (C n) (hC n)
      let t := fun p : ℕ × Iio α × Bool × ℕ =>
        if p.2.1 = j p.1 then
          if p.2.2.1 then c p.1 p.2.2.2 else b p.1 p.2.2.2
        else zero p.2.1 p.2.2.2
      let a := Function.extend e t (fun _ => false)
      refine ⟨a, ?_⟩
      apply iUnion_congr
      intro n
      apply Subset.antisymm
      · apply iUnion_subset
        intro i
        by_cases hi : i = j n
        · subst i
          simp [part, a, he.extend_apply, t, hb, hc]
        simp [part, a, he.extend_apply, t, hi]
      apply subset_iUnion_of_subset (j n)
      simp [part, a, he.extend_apply, t, hb, hc]


theorem prove_claim_14 : claim_14.{u} := by
  intro X t h hX
  obtain ⟨ht,d,hc,rfl⟩ := h
  rintro ⟨α,hα,hcα,heq⟩
  obtain ⟨hs,hle⟩ := hatSec d ht
  obtain ⟨g,hg,honto⟩ := hatPol d hc hs hX
  letI : TopologicalSpace X := d.toTopologicalSpace
  borelize X
  have hg' : Measurable g := hg.mono hle le_rfl
  obtain ⟨U,hu,_,hall⟩ := bookCode (X := X) α hcα
  -- If the hierarchy collapsed, even the complementary diagonal would have a code.
  obtain ⟨b,hb⟩ := hall _ (collapse hα heq _ (hu g hg').compl)
  obtain ⟨x,hx⟩ := honto b
  have hh : x ∈ U b ↔ x ∉ U (g x) := Set.ext_iff.mp hb x
  rw [hx] at hh
  exact not_iff_self hh.symm

end Sub.S11026
