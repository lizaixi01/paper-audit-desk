import Mathlib
import Audit.A3307
import Audit.A3307s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s52

theorem solution : Audit.A3307.claim_52 ↔ Audit.A3307s52.claim_1 := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun x => x.val - 1
      left_inv := fun n => Nat.add_sub_cancel n 1
      right_inv := fun x => Subtype.ext (Nat.sub_add_cancel x.pos) }
  let eU : Ultrafilter ℕ ≃ Ultrafilter ℕ+ :=
    { toFun := Ultrafilter.map e
      invFun := Ultrafilter.map e.symm
      left_inv := fun p => by
        ext s
        change e ⁻¹' (e.symm ⁻¹' s) ∈ p ↔ s ∈ p
        have hs : e ⁻¹' (e.symm ⁻¹' s) = s := Set.ext fun n => by
          change e.symm (e n) ∈ s ↔ n ∈ s
          rw [e.symm_apply_apply]
        rw [hs]
      right_inv := fun q => by
        ext s
        change e.symm ⁻¹' (e ⁻¹' s) ∈ q ↔ s ∈ q
        have hs : e.symm ⁻¹' (e ⁻¹' s) = s := Set.ext fun x => by
          change e (e.symm x) ∈ s ↔ x ∈ s
          rw [e.apply_symm_apply]
        rw [hs] }
  have heU_pure : ∀ n : ℕ, eU (pure n) = pure (e n) := fun n => by
    ext s
    change e ⁻¹' s ∈ (pure n : Ultrafilter ℕ) ↔ s ∈ (pure (e n) : Ultrafilter ℕ+)
    rw [Ultrafilter.mem_pure, Ultrafilter.mem_pure]
    rfl
  have heUs_pure : ∀ x : ℕ+, eU.symm (pure x) = pure (e.symm x) := fun x =>
    eU.injective (by rw [eU.apply_symm_apply, heU_pure, e.apply_symm_apply])
  have hrange_pre :
      (fun s => eU ⁻¹' s) '' Set.range (Audit.A3307.coneU (α := ℕ+)) =
      Set.range (fun B : Set ℕ => {p : Ultrafilter ℕ | B ∈ p}) := by
    ext U
    constructor
    · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
      exact ⟨e ⁻¹' A, rfl⟩
    · rintro ⟨B, rfl⟩
      refine ⟨Audit.A3307.coneU (e.symm ⁻¹' B), ⟨e.symm ⁻¹' B, rfl⟩, ?_⟩
      ext p
      change e ⁻¹' (e.symm ⁻¹' B) ∈ p ↔ B ∈ p
      have hB : e ⁻¹' (e.symm ⁻¹' B) = B := Set.ext fun n => by
        change e.symm (e n) ∈ B ↔ n ∈ B
        rw [e.symm_apply_apply]
      rw [hB]
  have hrange_pre_symm :
      (fun s => eU.symm ⁻¹' s) '' Set.range (fun B : Set ℕ => {p : Ultrafilter ℕ | B ∈ p}) =
      Set.range (Audit.A3307.coneU (α := ℕ+)) := by
    ext U
    constructor
    · rintro ⟨_, ⟨B, rfl⟩, rfl⟩
      exact ⟨e.symm ⁻¹' B, rfl⟩
    · rintro ⟨A, rfl⟩
      refine ⟨{p : Ultrafilter ℕ | e ⁻¹' A ∈ p}, ⟨e ⁻¹' A, rfl⟩, ?_⟩
      ext q
      change e.symm ⁻¹' (e ⁻¹' A) ∈ q ↔ A ∈ q
      have hA : e.symm ⁻¹' (e ⁻¹' A) = A := Set.ext fun x => by
        change e (e.symm x) ∈ A ↔ x ∈ A
        rw [e.apply_symm_apply]
      rw [hA]
  have hTopExt : ∀ {X : Type} {t₁ t₂ : TopologicalSpace X},
      (∀ s : Set X, t₁.IsOpen s ↔ t₂.IsOpen s) → t₁ = t₂ := by
    intro X t₁ t₂ h
    ext s
    first | exact h s | exact propext (h s)
  have hBasis_ind : ∀ {X Y : Type} (τY : TopologicalSpace Y) (f : X ≃ Y)
      (B : Set (Set Y)),
      @TopologicalSpace.IsTopologicalBasis Y τY B →
      @TopologicalSpace.IsTopologicalBasis X (TopologicalSpace.induced f τY)
        ((fun s => f ⁻¹' s) '' B) := by
    intro X Y τY f B hB
    letI : TopologicalSpace Y := τY
    letI : TopologicalSpace X := TopologicalSpace.induced f τY
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ x ⟨hx₁, hx₂⟩
      obtain ⟨t₃, ht₃, hxt₃, ht₃sub⟩ := hB.exists_subset_inter t₁ ht₁ t₂ ht₂ (f x) ⟨hx₁, hx₂⟩
      exact ⟨f ⁻¹' t₃, ⟨t₃, ht₃, rfl⟩, hxt₃, fun y hy => ht₃sub hy⟩
    · ext x
      constructor
      · intro _; trivial
      · intro _
        have hfx : f x ∈ ⋃₀ B := by rw [hB.sUnion_eq]; trivial
        obtain ⟨t, ht, hft⟩ := hfx
        exact ⟨f ⁻¹' t, ⟨t, ht, rfl⟩, hft⟩
    · let τG := TopologicalSpace.generateFrom ((fun s => f ⁻¹' s) '' B)
      apply hTopExt
      intro U
      constructor
      · rintro ⟨V, hV, rfl⟩
        rw [hB.eq_generateFrom] at hV
        change TopologicalSpace.GenerateOpen B V at hV
        induction hV with
        | basic t ht =>
          exact TopologicalSpace.GenerateOpen.basic _ ⟨t, ht, rfl⟩
        | univ =>
          exact τG.isOpen_univ
        | inter _ _ _ _ ih₁ ih₂ =>
          exact τG.isOpen_inter _ _ ih₁ ih₂
        | sUnion S _ ih =>
          have hpre : f ⁻¹' (⋃₀ S) = ⋃₀ ((fun t => f ⁻¹' t) '' S) := by
            ext x
            constructor
            · rintro ⟨t, ht, hft⟩; exact ⟨f ⁻¹' t, ⟨t, ht, rfl⟩, hft⟩
            · rintro ⟨_, ⟨t, ht, rfl⟩, hft⟩; exact ⟨t, ht, hft⟩
          rw [hpre]
          refine τG.isOpen_sUnion _ ?_
          rintro _ ⟨t, ht, rfl⟩
          exact ih t ht
      · intro hU
        change TopologicalSpace.GenerateOpen ((fun s => f ⁻¹' s) '' B) U at hU
        induction hU with
        | basic _ hs =>
          obtain ⟨t, ht, rfl⟩ := hs
          exact ⟨t, hB.isOpen ht, rfl⟩
        | univ =>
          exact (TopologicalSpace.induced f τY).isOpen_univ
        | inter _ _ _ _ ih₁ ih₂ =>
          exact (TopologicalSpace.induced f τY).isOpen_inter _ _ ih₁ ih₂
        | sUnion S _ ih =>
          exact (TopologicalSpace.induced f τY).isOpen_sUnion S ih
  have hCompact_ind : ∀ {X Y : Type} (τY : TopologicalSpace Y) (f : X ≃ Y),
      @CompactSpace Y τY → @CompactSpace X (TopologicalSpace.induced f τY) := by
    intro X Y τY f hC
    letI : TopologicalSpace Y := τY
    letI : TopologicalSpace X := TopologicalSpace.induced f τY
    haveI : CompactSpace Y := hC
    have hfs : Continuous f.symm := continuous_def.mpr fun U hU => by
      obtain ⟨V, hV, rfl⟩ := hU
      have hEq : f.symm ⁻¹' (f ⁻¹' V) = V := Set.ext fun y => by
        change f (f.symm y) ∈ V ↔ y ∈ V
        rw [f.apply_symm_apply]
      rwa [hEq]
    refine ⟨?_⟩
    rw [← f.symm.surjective.range_eq]
    exact isCompact_range hfs
  have hT2_ind : ∀ {X Y : Type} (τY : TopologicalSpace Y) (f : X ≃ Y),
      @T2Space Y τY → @T2Space X (TopologicalSpace.induced f τY) := by
    intro X Y τY f hT
    letI : TopologicalSpace Y := τY
    letI : TopologicalSpace X := TopologicalSpace.induced f τY
    haveI : T2Space Y := hT
    exact ⟨fun x₁ x₂ hne => by
      obtain ⟨u, v, hu, hv, h1, h2, hdisj⟩ := t2_separation (fun h => hne (f.injective h))
      exact ⟨f ⁻¹' u, f ⁻¹' v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, h1, h2, hdisj.preimage f⟩⟩
  have hDense_ind : ∀ {X Y Z₁ Z₂ : Type} (τY : TopologicalSpace Y) (f : X ≃ Y)
      (k : Z₂ ≃ Z₁) (g : Z₁ → Y) (g' : Z₂ → X), (∀ z, f (g' z) = g (k z)) →
      @DenseRange Y τY Z₁ g →
      @DenseRange X (TopologicalSpace.induced f τY) Z₂ g' := by
    intro X Y Z₁ Z₂ τY f k g g' hcomm hD x
    letI : TopologicalSpace Y := τY
    letI : TopologicalSpace X := TopologicalSpace.induced f τY
    rw [mem_closure_iff]
    rintro _ ⟨V, hV, rfl⟩ hxV
    obtain ⟨_, hyV, z₁, rfl⟩ := mem_closure_iff.mp (hD (f x)) V hV hxV
    refine ⟨g' (k.symm z₁), ?_, k.symm z₁, rfl⟩
    change f (g' (k.symm z₁)) ∈ V
    rw [hcomm (k.symm z₁), k.apply_symm_apply]
    exact hyV
  constructor
  · rintro ⟨⟨hB0, hC0, hT0⟩, hD0, hI0, hP0, hInt0⟩
    have hInt1 : ∀ A B : Set ℕ,
        {p : Ultrafilter ℕ | A ∈ p} ∩ {p : Ultrafilter ℕ | B ∈ p} =
        {p : Ultrafilter ℕ | A ∩ B ∈ p} := by
      intro A B
      have h := hInt0 (e.symm ⁻¹' A) (e.symm ⁻¹' B)
      have hpre := congrArg (fun S => eU ⁻¹' S) h
      have hEq : ∀ C : Set ℕ, eU ⁻¹' Audit.A3307.coneU (e.symm ⁻¹' C) =
          {p : Ultrafilter ℕ | C ∈ p} := fun C => Set.ext fun p => by
        change e ⁻¹' (e.symm ⁻¹' C) ∈ p ↔ C ∈ p
        have hC : e ⁻¹' (e.symm ⁻¹' C) = C := Set.ext fun n => by
          change e.symm (e n) ∈ C ↔ n ∈ C
          rw [e.symm_apply_apply]
        rw [hC]
      change eU ⁻¹' Audit.A3307.coneU (e.symm ⁻¹' A) ∩
          eU ⁻¹' Audit.A3307.coneU (e.symm ⁻¹' B) =
          eU ⁻¹' Audit.A3307.coneU (e.symm ⁻¹' (A ∩ B)) at hpre
      rwa [hEq A, hEq B, hEq (A ∩ B)] at hpre
    have hP_nat : ∀ s : Set ℕ,
        (pure : ℕ → Ultrafilter ℕ) ⁻¹' {p : Ultrafilter ℕ | s ∈ p} = s := fun s => by
      ext n
      have hn := Set.ext_iff.mp (hP0 (e.symm ⁻¹' s)) (e n)
      change e.symm ⁻¹' s ∈ (pure (e n) : Ultrafilter ℕ+) ↔ e.symm (e n) ∈ s at hn
      rw [← heU_pure n] at hn
      change e ⁻¹' (e.symm ⁻¹' s) ∈ (pure n : Ultrafilter ℕ) ↔ e.symm (e n) ∈ s at hn
      have hEq : e ⁻¹' (e.symm ⁻¹' s) = s := Set.ext fun k => by
        change e.symm (e k) ∈ s ↔ k ∈ s
        rw [e.symm_apply_apply]
      rw [hEq, e.symm_apply_apply] at hn
      exact hn
    let τ : TopologicalSpace (Ultrafilter ℕ) :=
      TopologicalSpace.induced eU (inferInstance : TopologicalSpace (Ultrafilter ℕ+))
    have hB : @TopologicalSpace.IsTopologicalBasis (Ultrafilter ℕ) τ
        (Set.range (fun A : Set ℕ => {p : Ultrafilter ℕ | A ∈ p})) := by
      rw [← hrange_pre]
      exact hBasis_ind _ eU _ hB0
    have hC : @CompactSpace (Ultrafilter ℕ) τ := hCompact_ind _ eU hC0
    have hT : @T2Space (Ultrafilter ℕ) τ := hT2_ind _ eU hT0
    have hInj : Function.Injective (pure : ℕ → Ultrafilter ℕ) := fun n m h =>
      e.injective (hI0 (by rw [← heU_pure n, ← heU_pure m, h]))
    have hEmb : @Topology.IsEmbedding ℕ (Ultrafilter ℕ) _ τ (pure : ℕ → Ultrafilter ℕ) := by
      letI : TopologicalSpace (Ultrafilter ℕ) := τ
      exact ⟨⟨hTopExt fun s =>
        ⟨fun _ => ⟨{p : Ultrafilter ℕ | s ∈ p}, hB.isOpen ⟨s, rfl⟩, hP_nat s⟩,
         fun _ => isOpen_discrete s⟩⟩, hInj⟩
    have hD : @DenseRange (Ultrafilter ℕ) τ ℕ (pure : ℕ → Ultrafilter ℕ) :=
      hDense_ind _ eU e (pure : ℕ+ → Ultrafilter ℕ+) (pure : ℕ → Ultrafilter ℕ) heU_pure hD0
    have hCl : ∀ A : Set ℕ, {p : Ultrafilter ℕ | A ∈ p} =
        @closure (Ultrafilter ℕ) τ ((pure : ℕ → Ultrafilter ℕ) '' A) := by
      intro A
      letI : TopologicalSpace (Ultrafilter ℕ) := τ
      have hcompl : ({p : Ultrafilter ℕ | A ∈ p})ᶜ = {p : Ultrafilter ℕ | Aᶜ ∈ p} :=
        Set.ext fun p => by
          change A ∉ p ↔ Aᶜ ∈ p
          constructor
          · intro hna
            exact (Ultrafilter.mem_or_compl_mem p A).resolve_left hna
          · intro hca ha
            haveI : (p : Filter ℕ).NeBot := p.neBot
            obtain ⟨x, hx, hxc⟩ := Filter.nonempty_of_mem
              (Filter.inter_mem (f := (p : Filter ℕ)) ha hca)
            exact hxc hx
      have hclosed : IsClosed {p : Ultrafilter ℕ | A ∈ p} := by
        rw [← isOpen_compl_iff, hcompl]
        exact hB.isOpen ⟨Aᶜ, rfl⟩
      apply Set.Subset.antisymm
      · intro p hp
        rw [mem_closure_iff]
        intro U hU hpU
        obtain ⟨_, ⟨B, rfl⟩, hpB, hBU⟩ := hB.isOpen_iff.mp hU p hpU
        haveI : (p : Filter ℕ).NeBot := p.neBot
        have hAB : A ∩ B ∈ (p : Filter ℕ) := Filter.inter_mem (f := (p : Filter ℕ)) hp hpB
        obtain ⟨n, hnA, hnB⟩ := Filter.nonempty_of_mem hAB
        have hpnB : (pure n : Ultrafilter ℕ) ∈ {q : Ultrafilter ℕ | B ∈ q} :=
          (Set.ext_iff.mp (hP_nat B) n).mpr hnB
        exact ⟨pure n, hBU hpnB, n, hnA, rfl⟩
      · refine closure_minimal ?_ hclosed
        rintro _ ⟨n, hnA, rfl⟩
        exact (Set.ext_iff.mp (hP_nat A) n).mpr hnA
    exact ⟨hInt1, τ, hB, hC, hT, hEmb, hD, hCl⟩
  · rintro ⟨hInt1, τ, hB1, hC1, hT1, hEmb1, hD1, hCl1⟩
    let τ₀ : TopologicalSpace (Ultrafilter ℕ+) := inferInstance
    let τ₁ : TopologicalSpace (Ultrafilter ℕ+) := TopologicalSpace.induced eU.symm τ
    have hB1' : @TopologicalSpace.IsTopologicalBasis (Ultrafilter ℕ+) τ₁
        (Set.range (Audit.A3307.coneU (α := ℕ+))) := by
      rw [← hrange_pre_symm]
      exact hBasis_ind τ eU.symm _ hB1
    have hgen₀ : τ₀ = TopologicalSpace.generateFrom
        (Set.range (Audit.A3307.coneU (α := ℕ+))) := by
      first
      | rfl
      | (change TopologicalSpace.generateFrom _ = _
         congr 1
         ext s
         simp only [Audit.A3307.coneU, Set.mem_setOf_eq, Set.mem_range]
         exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩)
      | (apply hTopExt
         intro U
         constructor
         · intro hU
           have hEq : U = ⋃₀ {w : Set (Ultrafilter ℕ+) |
               ∃ u ∈ U, ∃ t ∈ u, w = Audit.A3307.coneU t ∧ w ⊆ U} := by
             ext v
             constructor
             · intro hv
               obtain ⟨t, ht, hsub⟩ := hU v hv
               exact ⟨Audit.A3307.coneU t, ⟨v, hv, t, ht, rfl, hsub⟩, ht⟩
             · rintro ⟨_, ⟨_, _, _, _, rfl, hsub⟩, hvt⟩
               exact hsub hvt
           rw [hEq]
           refine (TopologicalSpace.generateFrom _).isOpen_sUnion _ ?_
           rintro _ ⟨_, _, t, _, rfl, _⟩
           exact TopologicalSpace.GenerateOpen.basic _ ⟨t, rfl⟩
         · intro hU
           change TopologicalSpace.GenerateOpen _ U at hU
           induction hU with
           | basic _ hw =>
             obtain ⟨t, rfl⟩ := hw
             exact fun u hu => ⟨t, hu, fun _ hv => hv⟩
           | univ =>
             exact fun u _ => ⟨Set.univ, Filter.univ_mem (f := (u : Filter ℕ+)),
               fun _ _ => trivial⟩
           | inter _ _ _ _ ih₁ ih₂ =>
             exact fun u ⟨h1, h2⟩ =>
               let ⟨t₁, ht₁, hs₁⟩ := ih₁ u h1
               let ⟨t₂, ht₂, hs₂⟩ := ih₂ u h2
               ⟨t₁ ∩ t₂, Filter.inter_mem (f := (u : Filter ℕ+)) ht₁ ht₂,
                 fun v ⟨hv1, hv2⟩ => ⟨hs₁ hv1, hs₂ hv2⟩⟩
           | sUnion _ _ ih =>
             exact fun u ⟨w, hw, huw⟩ =>
               let ⟨t, ht, hsub⟩ := ih w hw u huw
               ⟨t, ht, fun v hv => ⟨w, hw, hsub hv⟩⟩)
    have hτ_eq : τ₁ = τ₀ := hB1'.eq_generateFrom.trans hgen₀.symm
    have hB0 : @TopologicalSpace.IsTopologicalBasis (Ultrafilter ℕ+) τ₀
        (Set.range (Audit.A3307.coneU (α := ℕ+))) := hτ_eq ▸ hB1'
    have hC0 : @CompactSpace (Ultrafilter ℕ+) τ₀ := hτ_eq ▸ hCompact_ind τ eU.symm hC1
    have hT0 : @T2Space (Ultrafilter ℕ+) τ₀ := hτ_eq ▸ hT2_ind τ eU.symm hT1
    have hD0 : @DenseRange (Ultrafilter ℕ+) τ₀ ℕ+ (pure : ℕ+ → Ultrafilter ℕ+) :=
      hτ_eq ▸ hDense_ind τ eU.symm e.symm (pure : ℕ → Ultrafilter ℕ)
        (pure : ℕ+ → Ultrafilter ℕ+) heUs_pure hD1
    have hI0 : Function.Injective (pure : ℕ+ → Ultrafilter ℕ+) := fun x y h =>
      e.symm.injective (hEmb1.injective (by rw [← heUs_pure x, ← heUs_pure y, h]))
    have hP0 : ∀ A : Set ℕ+,
        (pure : ℕ+ → Ultrafilter ℕ+) ⁻¹' Audit.A3307.coneU A = A := by
      intro A
      letI : TopologicalSpace (Ultrafilter ℕ) := τ
      ext x
      have hmem_iff : x ∈ (pure : ℕ+ → Ultrafilter ℕ+) ⁻¹' Audit.A3307.coneU A ↔
          (pure (e.symm x) : Ultrafilter ℕ) ∈
            closure ((pure : ℕ → Ultrafilter ℕ) '' (e ⁻¹' A)) := by
        rw [← hCl1 (e ⁻¹' A)]
        change A ∈ (pure x : Ultrafilter ℕ+) ↔ e ⁻¹' A ∈ (pure (e.symm x) : Ultrafilter ℕ)
        rw [← heUs_pure x]
        change A ∈ (pure x : Ultrafilter ℕ+) ↔
          e.symm ⁻¹' (e ⁻¹' A) ∈ (pure x : Ultrafilter ℕ+)
        have hA : e.symm ⁻¹' (e ⁻¹' A) = A := Set.ext fun y => by
          change e (e.symm y) ∈ A ↔ y ∈ A
          rw [e.apply_symm_apply]
        rw [hA]
      rw [hmem_iff]
      constructor
      · intro hcl
        by_contra hx
        have hOpen : IsOpen {p : Ultrafilter ℕ | ({e.symm x} : Set ℕ) ∈ p} :=
          hB1.isOpen ⟨{e.symm x}, rfl⟩
        have hpx : (pure (e.symm x) : Ultrafilter ℕ) ∈
            {p : Ultrafilter ℕ | ({e.symm x} : Set ℕ) ∈ p} :=
          Ultrafilter.mem_pure.mpr rfl
        obtain ⟨_, hmem, k, hkA, rfl⟩ := mem_closure_iff.mp hcl _ hOpen hpx
        have hk : k = e.symm x := Ultrafilter.mem_pure.mp hmem
        rw [hk] at hkA
        have hx' : x ∈ A := by
          change e (e.symm x) ∈ A at hkA
          rwa [e.apply_symm_apply] at hkA
        exact hx hx'
      · intro hx
        refine subset_closure ⟨e.symm x, ?_, rfl⟩
        change e (e.symm x) ∈ A
        rwa [e.apply_symm_apply]
    have hInt0 : ∀ A B : Set ℕ+,
        Audit.A3307.coneU A ∩ Audit.A3307.coneU B = Audit.A3307.coneU (A ∩ B) := by
      intro A B
      have h := hInt1 (e ⁻¹' A) (e ⁻¹' B)
      have hpre := congrArg (fun S => eU.symm ⁻¹' S) h
      have hEq : ∀ C : Set ℕ+,
          eU.symm ⁻¹' {p : Ultrafilter ℕ | e ⁻¹' C ∈ p} = Audit.A3307.coneU C :=
        fun C => Set.ext fun q => by
          change e.symm ⁻¹' (e ⁻¹' C) ∈ q ↔ C ∈ q
          have hC : e.symm ⁻¹' (e ⁻¹' C) = C := Set.ext fun x => by
            change e (e.symm x) ∈ C ↔ x ∈ C
            rw [e.apply_symm_apply]
          rw [hC]
      change eU.symm ⁻¹' {p : Ultrafilter ℕ | e ⁻¹' A ∈ p} ∩
          eU.symm ⁻¹' {p : Ultrafilter ℕ | e ⁻¹' B ∈ p} =
          eU.symm ⁻¹' {p : Ultrafilter ℕ | e ⁻¹' (A ∩ B) ∈ p} at hpre
      rwa [hEq A, hEq B, hEq (A ∩ B)] at hpre
    exact ⟨⟨hB0, hC0, hT0⟩, hD0, hI0, hP0, hInt0⟩

end Sub.S3307s52
