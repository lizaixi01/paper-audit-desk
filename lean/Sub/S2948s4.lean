import Mathlib
import Audit.A2948
import Audit.A2948s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2948s4

open Audit.A2948s4
open Audit.A2948 (wordBallNat IsSymmetricGenSet)
universe u v

private theorem layers {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (n : ℕ) (x : G) :
    x ∈ wordBallNat S n ↔
    ∃ l : List G, (∀ g ∈ l, g ∈ S) ∧ l.length ≤ n ∧ l.prod = x := by
  induction n generalizing x with
  | zero =>
    simp [wordBallNat, eq_comm]
  | succ n ih =>
    rw [wordBallNat, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z,hz,h⟩)
      · obtain ⟨l,hl,le,rfl⟩ := (ih x).mp h
        exact ⟨l,hl,Nat.le_succ_of_le le,rfl⟩
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨l,hl,le,rfl⟩ := (ih z).mp hz
        refine ⟨l ++ [a], ?_, by simpa using le, by simp⟩
        intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hl g hg
        · exact ha
    · rintro ⟨l,hl,le,rfl⟩
      induction l using List.reverseRecOn with
      | nil => exact .inl ((ih _).mpr ⟨[], by simp⟩)
      | append_singleton l a _ =>
        right
        have p : l.prod ∈ wordBallNat S n :=
          (ih _).mpr ⟨l,fun g hg => hl g (List.mem_append_left _ hg),by simpa using le,rfl⟩
        exact ⟨l.prod, p, Finset.mem_image.mpr ⟨a,hl a (by simp),by simp⟩⟩

private theorem ball {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (R : ℝ) (hR : 0 ≤ R) :
    (Audit.A2948.wordBall S R : Set G) = wordBall (S : Set G) ⌊R⌋₊ := by
  ext x
  simp only [Audit.A2948.wordBall, if_pos hR, Finset.mem_coe, layers, wordBall,
    Set.mem_setOf_eq, and_left_comm, and_assoc, and_comm]

private theorem expand {G : Type*} [Group G] {S T : Set G} {n m : ℕ}
    (h : S ⊆ T) (le : n ≤ m) : wordBall S n ⊆ wordBall T m := by
  rintro _ ⟨l,hl,hs,rfl⟩
  exact ⟨l, hl.trans le, fun a ha => h (hs a ha), rfl⟩

private theorem invmem {G : Type*} [Group G] {S : Set G} {n : ℕ}
    (h : ∀ x ∈ S, x⁻¹ ∈ S) {x : G} (hx : x ∈ wordBall S n) :
    x⁻¹ ∈ wordBall S n := by
  have prod : ∀ l : List G, (l.reverse.map (·⁻¹)).prod = l.prod⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [ih, -List.map_reverse]
  obtain ⟨l,hl,hs,rfl⟩ := hx
  refine ⟨l.reverse.map (·⁻¹), by simpa using hl,?_,prod l⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b (hs b (List.mem_reverse.mp hb))

private theorem widen {G : Type*} [Group G] {S T U : Set G} {n m : ℕ}
    (cover : wordBall S (n+1) ⊆ setProduct (wordBall S n) (wordBall T n))
    (sub : T ⊆ U) (le : n ≤ m) :
    wordBall S (m+1) ⊆ setProduct (wordBall S m) (wordBall U m) := by
  induction m, le using Nat.le_induction with
  | base =>
    intro g hg
    obtain ⟨a,ha,b,hb,e⟩ := cover hg
    exact ⟨a,ha,b,expand sub le_rfl hb,e⟩
  | succ k _ ih =>
    rintro _ ⟨l,len,mem,rfl⟩
    cases l with
    | nil =>
      exact ⟨1,⟨[],by simp⟩,1,⟨[],by simp⟩,by simp⟩
    | cons a l =>
      obtain ⟨x,⟨v,hv,hx,rfl⟩,y,hy,e⟩ := ih (show l.prod ∈ wordBall S (k+1) from
        ⟨l,by simpa using len,fun s hs => mem s (by simp [hs]),rfl⟩)
      refine ⟨a * v.prod, ⟨a :: v,by simpa using hv,?_,rfl⟩,y,
        expand (Set.Subset.rfl) (Nat.le_succ _) hy, by simp [e,mul_assoc]⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | ht
      · exact mem _ (by simp)
      · exact hx s ht

private theorem forward {G : Type u} {K : Type v} [Group G] [Group K]
    (e : G ≃* K) {S : Set G} {T : Set K} {n : ℕ}
    (h : ∀ x ∈ S, e x ∈ T) {x : G} (p : x ∈ wordBall S n) : e x ∈ wordBall T n := by
  obtain ⟨l,le,mem,rfl⟩ := p
  refine ⟨l.map e,by simpa using le, ?_, List.prod_hom l e⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  exact h a (mem a ha)

private theorem move {G : Type u} {K : Type v} [Group G] [Group K]
    (S : Set G) (H : Subgroup G) (e : G ≃* K) (n : ℕ)
    (T : Set K) (sm : T ⊆ wordBall (e '' S) n)
    (cl : Subgroup.closure T = H.map e.toMonoidHom)
    (h : wordBall (e '' S) (n+1) ⊆ setProduct (wordBall (e '' S) n) (wordBall T n)) :
    ∃ U : Set G, U ⊆ wordBall S n ∧ Subgroup.closure U = H ∧
      wordBall S (n+1) ⊆ setProduct (wordBall S n) (wordBall U n) := by
  have back : ∀ x ∈ e '' S, e.symm x ∈ S := by
    rintro _ ⟨x,hx,rfl⟩
    simpa
  refine ⟨e.symm '' T, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact forward e.symm back (sm hx)
  · change Subgroup.closure (e.symm.toMonoidHom '' T) = H
    rw [← MonoidHom.map_closure,cl]
    ext x
    rw [Subgroup.mem_map_equiv,Subgroup.mem_map_equiv]
    simp
  · intro x hx
    obtain ⟨a,ha,b,hb,he⟩ := h (forward e (fun y hy => Set.mem_image_of_mem e hy) hx)
    refine ⟨e.symm a,forward e.symm back ha,e.symm b,
      forward e.symm (fun y hy => Set.mem_image_of_mem e.symm hy) hb, ?_⟩
    rw [← map_mul,← he,e.symm_apply_apply]

private theorem changeUniverse (p : Audit.A2948s4.claim_1.{v}) :
    Audit.A2948s4.claim_1.{u} := by
  intro d I hd hi G _ S fin ne inv gen H fi le
  let f : FreeGroup S →* G := FreeGroup.lift (fun a : S => a.1)
  have full : f.range = ⊤ := by
    apply top_unique
    rw [← gen, Subgroup.closure_le]
    exact fun a ha => ⟨FreeGroup.of ⟨a,ha⟩, FreeGroup.lift_apply_of⟩
  haveI : Finite S := fin
  haveI : Countable G := (MonoidHom.range_eq_top.mp full).countable
  let e : G ≃* Shrink.{v} G := Shrink.mulEquiv.symm
  have ii : (H.map e.toMonoidHom).index = H.index := H.index_map_equiv e
  have tr : Subgroup.closure (e '' S) = ⊤ := by
    change Subgroup.closure (e.toMonoidHom '' S) = ⊤
    rw [← MonoidHom.map_closure,gen]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  have ti : ∀ y ∈ e '' S, y⁻¹ ∈ e '' S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,inv x hx,map_inv e x⟩
  have k : (H.map e.toMonoidHom).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,ii]
    exact Subgroup.finiteIndex_iff.mp fi
  have b : ((H.map e.toMonoidHom).index : ℝ) ≤ I := by rw [ii]; exact le
  obtain ⟨T,sm,cl,_,h⟩ := p d I hd hi _ (e '' S) (fin.image e) (ne.image e) ti tr _ k b
  obtain ⟨U,su,cu,hu⟩ := move S H e _ T sm cl h
  exact ⟨U,su,cu,su,hu⟩

-- The two radii round in opposite directions. Specialize each assertion
-- at the actual subgroup index first, an integer, then enlarge the radius.
private theorem atBase : Audit.A2948.claim_4 ↔ Audit.A2948s4.claim_1.{0} := by
  classical
  constructor
  · intro p d I hd hi G _ S fin ne inv gen H fi le
    let R : ℝ := 2 * (H.index : ℝ) + 1
    have ip : (1 : ℝ) ≤ H.index := by exact_mod_cast @Subgroup.index_pos _ _ H fi
    have b : 0 ≤ R := by dsimp [R]; linarith
    have r : ⌊R⌋₊ ≤ ⌈2 * I + 1⌉₊ := by
      change (H.index : ℝ) ≤ I at le
      have e : R ≤ 2 * I + 1 := by dsimp [R]; linarith
      exact_mod_cast (Nat.floor_le b).trans (e.trans (Nat.le_ceil _))
    let F := fin.toFinset
    have ef : (F : Set G) = S := fin.coe_toFinset
    have good : IsSymmetricGenSet F := by
      refine ⟨⟨?_,?_⟩,by rw [ef,gen]⟩
      · simpa [F] using ne
      · simpa [F] using inv
    obtain ⟨T,cl,sm,_,_,_,_,h⟩ := p d H.index hd ip G F H good fi le_rfl
    have bb : (Audit.A2948.wordBall F R : Set G) = wordBall S ⌊R⌋₊ :=
      (ball F R b).trans (by rw [ef])
    have sb : (T : Set G) ⊆ wordBall S ⌈2 * I + 1⌉₊ := by
      refine Set.Subset.trans (show (T : Set G) ⊆ wordBall S ⌊R⌋₊ by rw [← bb]; exact sm) ?_
      exact expand Set.Subset.rfl r
    have cov : wordBall S (⌊R⌋₊+1) ⊆ setProduct (wordBall S ⌊R⌋₊)
        (wordBall (T : Set G) ⌊R⌋₊) := by
      rw [← Nat.floor_add_one b,← ef,← ball F (R+1) (by linarith),
        ← ball F R b,← ball T R b]
      exact h
    exact ⟨T,sb,cl,sb,widen cov Set.Subset.rfl r⟩
  · intro p d I hd hi G _ _ S H gs fi le
    obtain ⟨⟨ne,inv⟩,gen⟩ := gs
    let R : ℝ := 2 * I + 1
    have ip : (1 : ℝ) ≤ H.index := by exact_mod_cast @Subgroup.index_pos _ _ H fi
    have b : 0 < R := by dsimp [R]; linarith
    let n : ℕ := ⌈2 * (H.index : ℝ) + 1⌉₊
    have le' : n ≤ ⌊R⌋₊ := by
      have u : n = 2 * H.index + 1 := by
        dsimp [n]
        rw [← Nat.ceil_natCast (R := ℝ) (2 * H.index + 1)]
        push_cast
        rfl
      rw [u]
      apply Nat.le_floor
      push_cast
      dsimp [R]
      linarith
    obtain ⟨T,sub,cl,_,cov⟩ := p d H.index hd ip G (S : Set G) S.finite_toSet
      ne inv gen H fi le_rfl
    let U := (Audit.A2948.wordBall S R).filter (· ∈ H)
    have um : ∀ x, x ∈ U ↔ x ∈ wordBall (S : Set G) ⌊R⌋₊ ∧ x ∈ H := by
      intro x
      rw [← ball S R b.le]
      exact Finset.mem_filter
    have sm : ∀ x ∈ U, x ∈ Audit.A2948.wordBall S R :=
      fun _ hx => (Finset.mem_filter.mp hx).1
    have inc : T ⊆ (U : Set G) := by
      intro x hx
      exact (um _).mpr ⟨expand Set.Subset.rfl le' (sub hx),
        show x ∈ H by rw [← cl]; exact Subgroup.subset_closure hx⟩
    have genU : Subgroup.closure (U : Set G) = H := by
      refine le_antisymm ?_ ?_
      · rw [Subgroup.closure_le]
        exact fun x hx => ((um x).mp hx).2
      exact le_trans (ge_of_eq cl) (Subgroup.closure_mono inc)
    have symmU : Audit.A2948.IsFinGenSubgroup U := by
      refine ⟨⟨1,(um _).mpr ⟨⟨[],by simp⟩,H.one_mem⟩⟩,?_⟩
      intro x hx
      obtain ⟨hx,h⟩ := (um x).mp hx
      exact (um _).mpr ⟨invmem (S := (S : Set G)) inv hx,H.inv_mem h⟩
    refine ⟨U,genU,sm,b,b,symmU,sm,?_⟩
    have a := widen cov inc le'
    rw [← Nat.floor_add_one b.le,← ball S (R+1) (by linarith),
      ← ball S R b.le,← ball U R b.le] at a
    exact a

theorem solution : Audit.A2948.claim_4 ↔ Audit.A2948s4.claim_1.{u} := by
  constructor
  · intro h
    exact changeUniverse (atBase.mp h)
  · intro h
    exact atBase.mpr (changeUniverse h)

end Sub.S2948s4
