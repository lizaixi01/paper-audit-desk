import Mathlib
import Audit.A8006

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8893

open Audit.A8006

open Set

universe u

theorem w48_sigmaPositive {X : Type u} [TopologicalSpace X] {a : Ordinal.{0}} {A : Set X}
    (h : Sigma0 a A) : 1 ≤ a := by
  cases h with
  | basic _ => exact le_rfl
  | union ha _ _ _ _ _ _ => exact ha.le

theorem w48_sigmaOne {X : Type u} [TopologicalSpace X] {A : Set X}
    (h : Sigma0 1 A) : IsOpen A := by
  cases h with
  | basic hh => exact hh
  | union ha _ _ _ _ _ _ => exact (lt_irrefl _ ha).elim

theorem w48_sigmaDecompose {X : Type u} [TopologicalSpace X] {a : Ordinal.{0}} {A : Set X}
    (ha : 1 < a) (h : Sigma0 a A) :
    ∃ (B D : ℕ → Set X) (b : ℕ → Ordinal.{0}), (∀ i, b i < a) ∧
      (∀ i, Sigma0 (b i) (B i)) ∧ (∀ i, Sigma0 (b i) (D i)) ∧ A = ⋃ i, B i \ D i := by
  cases h with
  | basic _ => exact (lt_irrefl _ ha).elim
  | union _ B D b hb hB hD => exact ⟨B, D, b, hb, hB, hD, rfl⟩

theorem w48_sigmaDiff {X : Type u} [TopologicalSpace X] {a b : Ordinal.{0}} (hb : b < a)
    {A B : Set X} (hA : Sigma0 b A) (hB : Sigma0 b B) : Sigma0 a (A \ B) := by
  simpa only [Set.iUnion_const] using Sigma0.union ((w48_sigmaPositive hA).trans_lt hb)
    (fun _ => A) (fun _ => B) (fun _ => b) (fun _ => hb) (fun _ => hA) (fun _ => hB)

theorem w48_openSigma {X : Type u} [TopologicalSpace X] {a : Ordinal.{0}}
    (ha : 1 ≤ a) {U : Set X} (hu : IsOpen U) : Sigma0 a U := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; exact Sigma0.basic hu
  · simpa using w48_sigmaDiff h (Sigma0.basic hu) (Sigma0.basic isOpen_empty)

theorem w48_sigmaLift {X : Type u} [TopologicalSpace X] {a b : Ordinal.{0}} (hb : b ≤ a)
    {A : Set X} (hA : Sigma0 b A) : Sigma0 a A := by
  rcases hb.eq_or_lt with h | h
  · rwa [← h]
  · simpa using w48_sigmaDiff h hA (w48_openSigma (w48_sigmaPositive hA) isOpen_empty)

theorem w48_flattenUnion {X : Type u} (B : ℕ → ℕ → Set X) :
    (⋃ i, ⋃ j, B i j) = ⋃ n : ℕ, B n.unpair.1 n.unpair.2 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨Nat.pair i j, by simpa using h⟩
  · rintro ⟨n, h⟩
    exact ⟨_, _, h⟩

theorem w48_sigmaUnion {X : Type u} [TopologicalSpace X] {a : Ordinal.{0}} {A : ℕ → Set X}
    (hA : ∀ i, Sigma0 a (A i)) : Sigma0 a (⋃ i, A i) := by
  rcases (w48_sigmaPositive (hA 0)).eq_or_lt with he | ha
  · subst a
    exact Sigma0.basic (isOpen_iUnion fun i => w48_sigmaOne (hA i))
  choose B D b hb hB hD he using (fun i => w48_sigmaDecompose ha (hA i))
  rw [show A = (fun i => ⋃ j, B i j \ D i j) from funext he, w48_flattenUnion]
  exact Sigma0.union ha (fun n => B n.unpair.1 n.unpair.2) (fun n => D n.unpair.1 n.unpair.2)
    (fun n => b n.unpair.1 n.unpair.2) (fun _ => hb _ _) (fun _ => hB _ _) (fun _ => hD _ _)

theorem w48_zeroSelf {X : Type u} (d : QuasiMetric X) (x : X) : d.d x x = 0 :=
  ((d.eq_iff x x).mp rfl).1

theorem w48_forwardOpen {X : Type u} (d : QuasiMetric X) (x : X) {r : ℝ} (hr : 0 < r) :
    @IsOpen X d.toTopologicalSpace (d.ball x r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, r, hr, rfl⟩

theorem w48_forwardSelf {X : Type u} (d : QuasiMetric X) (x : X) {r : ℝ} (hr : 0 < r) :
    x ∈ d.ball x r := (w48_zeroSelf d x).trans_lt hr

theorem w48_innerBall {X : Type u} (d : QuasiMetric X) (U : Set X)
    (hu : @IsOpen X d.toTopologicalSpace U) :
    ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ d.ball x r ⊆ U := by
  change TopologicalSpace.GenerateOpen {V : Set X | ∃ x r, 0 < r ∧ V = d.ball x r} U at hu
  induction hu with
  | basic U h =>
    obtain ⟨x, r, _, rfl⟩ := h
    intro y hy
    change d.d x y < r at hy
    refine ⟨r - d.d x y, sub_pos.mpr hy, ?_⟩
    intro z hz
    change d.d y z < r - d.d x y at hz
    exact (d.triangle x y z).trans_lt (by linarith)
  | univ => exact fun x _ => ⟨1, one_pos, Set.subset_univ _⟩
  | inter U V _ _ ih ig =>
    rintro x ⟨hx, hy⟩
    obtain ⟨r, hr, hu⟩ := ih x hx
    obtain ⟨s, hs, hv⟩ := ig x hy
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro y h
    change d.d x y < min r s at h
    exact ⟨hu (lt_min_iff.mp h).1, hv (lt_min_iff.mp h).2⟩
  | sUnion S _ ih =>
    rintro x ⟨V, hv, hx⟩
    obtain ⟨r, hr, he⟩ := ih V hv x hx
    exact ⟨r, hr, he.trans (Set.subset_sUnion_of_mem hv)⟩

noncomputable def w48_symmetricQ {X : Type u} (d : QuasiMetric X) : QuasiMetric X where
  d := d.hat
  nonneg x y := (d.nonneg x y).trans (le_max_left _ _)
  eq_iff x y := by
    constructor
    · rintro rfl
      simp [QuasiMetric.hat, w48_zeroSelf]
    · rintro ⟨h, _⟩
      exact (d.eq_iff x y).mpr ⟨le_antisymm ((le_max_left _ _).trans h.le) (d.nonneg _ _),
        le_antisymm ((le_max_right _ _).trans h.le) (d.nonneg _ _)⟩
  triangle x y z := by
    unfold QuasiMetric.hat
    apply max_le
    · exact (d.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · rw [add_comm]
      exact (d.triangle z y x).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem w48_reverseOpen {X : Type u} (d : QuasiMetric X) (x : X) (r : ℝ) :
    @IsOpen X d.toTopologicalSpace {y : X | r < d.d y x} := by
  let _ := d.toTopologicalSpace
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  have hp := sub_pos.mpr (show r < d.d y x from hy)
  refine ⟨d.ball y (d.d y x - r), ?_, w48_forwardOpen d y hp, w48_forwardSelf d y hp⟩
  intro z hz
  change d.d y z < d.d y x - r at hz
  change r < d.d z x
  linarith [d.triangle y z x]

theorem w48_basisSequence (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ B : ℕ → Set X, (∀ i, IsOpen (B i)) ∧
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ i, x ∈ B i ∧ B i ⊆ U := by
  obtain ⟨b, hc, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨B, he⟩ := (hc.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨B, ?_, ?_⟩
  · intro i
    have hm : B i ∈ insert (∅ : Set X) b := he.symm ▸ Set.mem_range_self i
    rcases hm with h | h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  · intro x U hu hx
    obtain ⟨V, hv, hxv, hvu⟩ := hb.exists_subset_of_mem_open hx hu
    have hm : V ∈ Set.range B := he ▸ (Set.mem_insert_of_mem ∅ hv)
    obtain ⟨i, rfl⟩ := hm
    exact ⟨i, hxv, hvu⟩

theorem w48_hatBallSigma2 {X : Type u} (d : QuasiMetric X) (x : X) (ε : ℝ) (he : 0 < ε) :
    @Sigma0 X d.toTopologicalSpace (2 : Ordinal) (d.hatBall x ε) := by
  let _ := d.toTopologicalSpace
  let U (n : ℕ) := {y : X | ε - 1 / ((n : ℝ) + 1) < d.d y x}
  have h : d.hatBall x ε = ⋃ n, d.ball x ε \ U n := by
    ext y
    simp only [QuasiMetric.hatBall, QuasiMetric.hat, QuasiMetric.ball, U, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_sdiff, max_lt_iff, not_lt]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
      exact ⟨n, h1, by linarith⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, h2.trans_lt (sub_lt_self ε (by positivity))⟩
  rw [h]
  exact w48_sigmaUnion fun _ => w48_sigmaDiff one_lt_two (Sigma0.basic (w48_forwardOpen d x he))
    (Sigma0.basic (w48_reverseOpen d x _))

theorem w48_denseH {X : Type u} (d : QuasiMetric X)
    (hsc : @SecondCountableTopology X d.toTopologicalSpace) :
    ∃ D : Set X, D.Countable ∧ @Dense X d.hatTopology D := by
  let _ := d.hatTopology
  let radius (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < radius n := by unfold radius; positivity
  obtain ⟨U, _, hu⟩ := @w48_basisSequence X d.toTopologicalSpace hsc
  let S (ij : ℕ × ℕ) := {x : X | x ∈ U ij.1 ∧ U ij.1 ⊆ d.ball x (radius ij.2)}
  let T := {ij : ℕ × ℕ // (S ij).Nonempty}
  let pick (t : T) : X := t.property.choose
  have hpick (t : T) : pick t ∈ S t.val := t.property.choose_spec
  refine ⟨Set.range pick, Set.countable_range pick, ?_⟩
  refine dense_iff_inter_open.mpr ?_
  rintro V hv ⟨x, hx⟩
  obtain ⟨ε, he, heV⟩ := w48_innerBall (w48_symmetricQ d) V hv x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨i, hi, hb⟩ := hu x _ (w48_forwardOpen d x (hp n)) (w48_forwardSelf d x (hp n))
  let t : T := ⟨(i, n), x, hi, hb⟩
  have ht : pick t ∈ U i ∧ U i ⊆ d.ball (pick t) (radius n) := hpick t
  refine ⟨pick t, heV ?_, Set.mem_range_self _⟩
  change max (d.d x (pick t)) (d.d (pick t) x) < ε
  exact (max_lt (show d.d x (pick t) < radius n from hb ht.1)
    (show d.d (pick t) x < radius n from ht.2 hi)).trans hn

theorem w48_hatBallOpenH {X : Type u} (d : QuasiMetric X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen X d.hatTopology (d.hatBall x ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, ε, hε, rfl⟩

theorem w48_ballOpenH {X : Type u} (d : QuasiMetric X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen X d.hatTopology (d.ball x ε) := by
  let _ := d.hatTopology
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  refine ⟨d.hatBall y (ε - d.d x y), ?_, w48_hatBallOpenH d y (sub_pos.mpr hy), ?_⟩
  · intro z hz
    show d.d x z < ε
    have htri := d.triangle x y z
    have hle : d.d y z ≤ d.hat y z := le_max_left _ _
    change d.hat y z < ε - d.d x y at hz
    linarith
  · show d.hat y y < ε - d.d x y
    have hz : d.hat y y = 0 := by
      show max (d.d y y) (d.d y y) = 0
      rw [w48_zeroSelf d y]
      exact max_self 0
    rw [hz]
    exact sub_pos.mpr hy

theorem w48_openMono {X : Type u} (d : QuasiMetric X) {U : Set X}
    (hu : @IsOpen X d.toTopologicalSpace U) : @IsOpen X d.hatTopology U := by
  let _ := d.hatTopology
  change TopologicalSpace.GenerateOpen {V : Set X | ∃ x r, 0 < r ∧ V = d.ball x r} U at hu
  induction hu with
  | basic U h =>
    obtain ⟨x, r, hr, rfl⟩ := h
    exact w48_ballOpenH d x hr
  | univ => exact isOpen_univ
  | inter U V _ _ ih1 ih2 => exact ih1.inter ih2
  | sUnion S _ ih => exact isOpen_sUnion (fun U hU => ih U hU)

theorem w48_openHtoSigma2 {X : Type u} (d : QuasiMetric X)
    (hsc : @SecondCountableTopology X d.toTopologicalSpace)
    {U : Set X} (hu : @IsOpen X d.hatTopology U) :
    @Sigma0 X d.toTopologicalSpace (2 : Ordinal) U := by
  classical
  let _ := d.toTopologicalSpace
  by_cases hU0 : U = ∅
  · rw [hU0]
    simpa using w48_sigmaDiff one_lt_two (Sigma0.basic isOpen_empty)
      (Sigma0.basic isOpen_empty)
  · obtain ⟨D, hDc, hDd⟩ := w48_denseH d hsc
    have hcover : ∀ x ∈ U, ∃ d₀ ∈ D, ∃ n : ℕ,
        x ∈ d.hatBall d₀ (1 / ((n : ℝ) + 1)) ∧
          d.hatBall d₀ (1 / ((n : ℝ) + 1)) ⊆ U := by
      intro x hx
      obtain ⟨ε, hε, hsub⟩ := w48_innerBall (w48_symmetricQ d) U hu x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      have hopen : @IsOpen X d.hatTopology (d.hatBall x (1 / ((n : ℝ) + 1))) :=
        w48_hatBallOpenH d x (by positivity)
      have hne : (d.hatBall x (1 / ((n : ℝ) + 1))).Nonempty := by
        refine ⟨x, ?_⟩
        show d.hat x x < 1 / ((n : ℝ) + 1)
        have hz : d.hat x x = 0 := by
          show max (d.d x x) (d.d x x) = 0
          rw [w48_zeroSelf d x]
          exact max_self 0
        rw [hz]; positivity
      obtain ⟨y, hyB, hyD⟩ := @Dense.inter_open_nonempty X d.hatTopology D hDd _ hopen hne
      refine ⟨y, hyD, n, ?_, ?_⟩
      · show max (d.d y x) (d.d x y) < 1 / ((n : ℝ) + 1)
        have hy' : max (d.d x y) (d.d y x) < 1 / ((n : ℝ) + 1) := hyB
        rw [max_comm]; exact hy'
      · intro z hz
        apply hsub
        show max (d.d x z) (d.d z x) < ε
        have hz' : max (d.d y z) (d.d z y) < 1 / ((n : ℝ) + 1) := hz
        have hy' : max (d.d x y) (d.d y x) < 1 / ((n : ℝ) + 1) := hyB
        have htri : max (d.d x z) (d.d z x) ≤
            max (d.d x y) (d.d y x) + max (d.d y z) (d.d z y) :=
          (w48_symmetricQ d).triangle x y z
        linarith
    have hUeq : U = ⋃₀ {K : Set X | (∃ d₀ ∈ D, ∃ n : ℕ,
        K = d.hatBall d₀ (1 / ((n : ℝ) + 1))) ∧ K ⊆ U} := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨d₀, hd₀, n, hxK, hKU⟩ := hcover x hx
        exact Set.mem_sUnion_of_mem hxK ⟨⟨d₀, hd₀, n, rfl⟩, hKU⟩
      · intro x hx
        obtain ⟨K, ⟨-, hKU⟩, hxK⟩ := Set.mem_sUnion.mp hx
        exact hKU hxK
    have hcnt : {K : Set X | (∃ d₀ ∈ D, ∃ n : ℕ,
        K = d.hatBall d₀ (1 / ((n : ℝ) + 1))) ∧ K ⊆ U}.Countable := by
      have himg : ((fun p : X × ℕ => d.hatBall p.1 (1 / ((p.2 : ℝ) + 1))) ''
          (D ×ˢ Set.univ)).Countable :=
        (hDc.prod Set.countable_univ).image _
      apply himg.mono
      rintro K ⟨⟨d₀, hd₀, n, rfl⟩, -⟩
      exact ⟨(d₀, n), ⟨hd₀, Set.mem_univ n⟩, rfl⟩
    obtain ⟨x0, hx0⟩ : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU0
    obtain ⟨d₀, hd₀, n, -, hKU⟩ := hcover x0 hx0
    have hne : {K : Set X | (∃ d₀ ∈ D, ∃ n : ℕ,
        K = d.hatBall d₀ (1 / ((n : ℝ) + 1))) ∧ K ⊆ U}.Nonempty :=
      ⟨d.hatBall d₀ (1 / ((n : ℝ) + 1)), ⟨d₀, hd₀, n, rfl⟩, hKU⟩
    obtain ⟨f, hf⟩ := hcnt.exists_eq_range hne
    rw [hUeq, hf, Set.sUnion_range]
    apply w48_sigmaUnion
    intro i
    have hfi : f i ∈ {K : Set X | (∃ d₀ ∈ D, ∃ n : ℕ,
        K = d.hatBall d₀ (1 / ((n : ℝ) + 1))) ∧ K ⊆ U} := by
      rw [hf]; exact Set.mem_range_self i
    obtain ⟨⟨d₀, -, n, hK⟩, -⟩ := hfi
    rw [hK]
    exact w48_hatBallSigma2 d d₀ _ (by positivity)

theorem w48_finite {X : Type u} (d : QuasiMetric X)
    (hsc : @SecondCountableTopology X d.toTopologicalSpace)
    (α : Ordinal.{0}) (hα : α < Ordinal.omega0) {A : Set X}
    (h : @Sigma0 X d.hatTopology α A) :
    @Sigma0 X d.toTopologicalSpace (α + 2) A := by
  let _ := d.toTopologicalSpace
  induction α using WellFoundedLT.induction generalizing A with
  | ind α ih =>
    cases h with
    | basic hu =>
      have h2 := w48_openHtoSigma2 d hsc hu
      exact w48_sigmaLift (show (2 : Ordinal) ≤ 1 + 2 by norm_num) h2
    | union h1 B B' β hβ hB hB' =>
      apply Sigma0.union (h1.trans_le (by simp : α ≤ α + 2)) B B' (fun i => β i + 2)
      · intro i
        have hle : β i + 1 ≤ α := SuccOrder.succ_le_of_lt (hβ i)
        have h2 : (β i + 1) + 2 ≤ α + 2 := add_le_add_left hle 2
        have h3 : β i + 2 < β i + 3 := add_lt_add_right (by norm_num) (β i)
        have h4 : (β i + 1) + 2 = β i + 3 := by
          rw [add_assoc, show (1 : Ordinal) + 2 = 3 by norm_num]
        exact lt_of_lt_of_le (h4.symm ▸ h3) h2
      · intro i
        exact ih (β i) (hβ i) (lt_trans (hβ i) hα) (hB i)
      · intro i
        exact ih (β i) (hβ i) (lt_trans (hβ i) hα) (hB' i)

theorem w48_sigma0UnionHat {X : Type u} (d : QuasiMetric X) {α : Ordinal.{0}} (hα : 1 < α)
    {B B' : ℕ → Set X} {β : ℕ → Ordinal.{0}} (hβ : ∀ i, β i < α)
    (hB : ∀ i, @Sigma0 X d.hatTopology (β i) (B i))
    (hB' : ∀ i, @Sigma0 X d.hatTopology (β i) (B' i)) :
    @Sigma0 X d.hatTopology α (⋃ i, B i \ B' i) :=
  @Sigma0.union X d.hatTopology _ hα B B' β hβ hB hB'

theorem w48_easy {X : Type u} (d : QuasiMetric X) {α : Ordinal.{0}} {A : Set X}
    (h : @Sigma0 X d.toTopologicalSpace α A) :
    @Sigma0 X d.hatTopology α A := by
  induction h with
  | basic hu => exact @Sigma0.basic X d.hatTopology _ (w48_openMono d hu)
  | union h1 B B' β hβ _hB _hB' ihB ihB' =>
    exact w48_sigma0UnionHat d h1 hβ ihB ihB'

theorem w48_hard {X : Type u} (d : QuasiMetric X)
    (hsc : @SecondCountableTopology X d.toTopologicalSpace)
    {α : Ordinal.{0}} (hα : Ordinal.omega0 ≤ α) {A : Set X}
    (h : @Sigma0 X d.hatTopology α A) :
    @Sigma0 X d.toTopologicalSpace α A := by
  classical
  revert hα
  induction h with
  | basic hu =>
    intro hα
    exact absurd hα (not_le.mpr Ordinal.one_lt_omega0)
  | union h1 B B' β hβ hB hB' ihB ihB' =>
    intro hα
    refine @Sigma0.union X d.toTopologicalSpace _ h1 B B'
      (fun i => if Ordinal.omega0 ≤ β i then β i else β i + 2) ?_ ?_ ?_
    · intro i
      by_cases hω : Ordinal.omega0 ≤ β i
      · simp only [hω, ite_true]; exact hβ i
      · simp only [hω, ite_false]
        have hlt : β i < Ordinal.omega0 := lt_of_not_ge hω
        have h2 : β i + 2 < Ordinal.omega0 := by
          obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hlt
          rw [hm, show ((m : Ordinal) + 2) = ((m + 2 : ℕ) : Ordinal) by norm_num]
          exact Ordinal.natCast_lt_omega0 _
        exact lt_of_lt_of_le h2 hα
    · intro i
      by_cases hω : Ordinal.omega0 ≤ β i
      · simp only [hω, ite_true]; exact ihB i hω
      · simp only [hω, ite_false]
        exact w48_finite d hsc (β i) (lt_of_not_ge hω) (hB i)
    · intro i
      by_cases hω : Ordinal.omega0 ≤ β i
      · simp only [hω, ite_true]; exact ihB' i hω
      · simp only [hω, ite_false]
        exact w48_finite d hsc (β i) (lt_of_not_ge hω) (hB' i)

theorem prove_claim_12 : Audit.A8006.claim_12 := by
  intro X d hsc
  refine ⟨?_, ?_, ?_⟩
  · intro U hu
    exact w48_openHtoSigma2 d hsc hu
  · intro α hα1 hα2
    ext A
    exact ⟨fun h => w48_easy d h, fun h => w48_hard d hsc hα1 h⟩
  · intro A
    constructor
    · intro h
      obtain ⟨α, hα1, hA⟩ :
        ∃ α : Ordinal.{0}, α < Ordinal.omega 1 ∧
          @Sigma0 X d.toTopologicalSpace α A := h
      exact ⟨α, hα1, w48_easy d hA⟩
    · intro h
      obtain ⟨α, hα1, hA⟩ :
        ∃ α : Ordinal.{0}, α < Ordinal.omega 1 ∧
          @Sigma0 X d.hatTopology α A := h
      by_cases hω : Ordinal.omega0 ≤ α
      · exact ⟨α, hα1, w48_hard d hsc hω hA⟩
      · have hlt : α < Ordinal.omega0 := lt_of_not_ge hω
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
        refine ⟨α + 2, ?_, w48_finite d hsc α hlt hA⟩
        rw [hn, show ((n : Ordinal) + 2) = ((n + 2 : ℕ) : Ordinal) by norm_num]
        exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 _)
          (Ordinal.omega0_le_omega 1)

end Sub.S8893
