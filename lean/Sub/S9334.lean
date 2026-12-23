import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9334

open Finset
open Audit.A7734

theorem prove_claim_19 : Audit.A7734.claim_19 := by
  intro t T hbip hnoiso D hD
  classical
  obtain ⟨col⟩ := hbip
  have hcol01 : ∀ v : Fin t, col v = 0 ∨ col v = 1 := by
    intro v
    have hv := (col v).isLt
    have hval : (col v).val = 0 ∨ (col v).val = 1 := by omega
    rcases hval with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hadj_col : ∀ u v : Fin t, T.Adj u v → col u ≠ col v :=
    fun u v h => col.valid h
  set X : Finset (Fin t) := Finset.univ.filter (fun v => col v = 0) with hXdef
  set Y : Finset (Fin t) := Finset.univ.filter (fun v => col v = 1) with hYdef
  have hmemX : ∀ v, v ∈ X ↔ col v = 0 := by
    intro v
    simp only [hXdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmemY : ∀ v, v ∈ Y ↔ col v = 1 := by
    intro v
    simp only [hYdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hXYcard : X.card + Y.card = t := by
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro v hvX hvY
      rw [hmemX] at hvX
      rw [hmemY] at hvY
      rw [hvX] at hvY
      exact absurd hvY (by decide)
    have hunion : X ∪ Y = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcol01 v with h | h
      · exact Or.inl ((hmemX v).mpr h)
      · exact Or.inr ((hmemY v).mpr h)
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  set nbhd : Finset (Fin t) → Finset (Fin t) :=
    fun S => S.biUnion (fun x => Finset.univ.filter (fun y => T.Adj x y)) with hnbhddef
  have hmem_nbhd : ∀ S y, y ∈ nbhd S ↔ ∃ x ∈ S, T.Adj x y := by
    intro S y
    simp only [hnbhddef, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image X.powerset
    (fun S => (S.card : ℤ) - (nbhd S).card)
    ⟨∅, by simp⟩
  rw [Finset.mem_powerset] at hSmem
  set B : Finset (Fin t) := nbhd S with hBdef
  have hBsubY : B ⊆ Y := by
    intro y hy
    rw [hBdef, hmem_nbhd] at hy
    obtain ⟨x, hxS, hadj⟩ := hy
    rw [hmemY]
    have hcolx : col x = 0 := (hmemX x).mp (hSmem hxS)
    have hne := hadj_col x y hadj
    rcases hcol01 y with h | h
    · rw [hcolx, h] at hne
      exact absurd rfl hne
    · exact h
  set A : Finset (Fin t) := X \ S with hAdef
  have hAcard : A.card = X.card - S.card := by
    rw [hAdef, Finset.card_sdiff_of_subset hSmem]
  set I : Finset (Fin t) := S ∪ (Y \ B) with hIdef
  have hIindep : T.IsIndepSet (I : Set (Fin t)) := by
    intro u hu v hv huv hadj
    rw [hIdef] at hu hv
    simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_diff,
      Finset.mem_coe] at hu hv
    rcases hu with huS | ⟨huY, huB⟩ <;> rcases hv with hvS | ⟨hvY, hvB⟩
    · have h1 : col u = 0 := (hmemX u).mp (hSmem huS)
      have h2 : col v = 0 := (hmemX v).mp (hSmem hvS)
      exact hadj_col u v hadj (by rw [h1, h2])
    · exact hvB ((hmem_nbhd S v).mpr ⟨u, huS, hadj⟩)
    · exact huB ((hmem_nbhd S u).mpr ⟨v, hvS, hadj.symm⟩)
    · have h1 : col u = 1 := (hmemY u).mp huY
      have h2 : col v = 1 := (hmemY v).mp hvY
      exact hadj_col u v hadj (by rw [h1, h2])
  have hIcard : I.card = S.card + (Y.card - B.card) := by
    have hdisj : Disjoint S (Y \ B) := by
      rw [Finset.disjoint_left]
      intro v hvS hv
      rw [Finset.mem_sdiff] at hv
      have h1 : col v = 0 := (hmemX v).mp (hSmem hvS)
      have h2 : col v = 1 := (hmemY v).mp hv.1
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [hIdef, Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset hBsubY]
  have hmax_apply : ∀ S' : Finset (Fin t), S' ⊆ X →
      (S'.card : ℤ) - (nbhd S').card ≤ (S.card : ℤ) - (B.card : ℤ) := by
    intro S' hS'
    have h := hSmax S' (Finset.mem_powerset.mpr hS')
    rw [hBdef] at h ⊢
    exact h
  have hhallA : ∀ U : Finset A, U.card ≤
      (U.biUnion (fun a => Finset.univ.filter
        (fun y => T.Adj a.val y ∧ y ∉ B))).card := by
    intro U
    set U' : Finset (Fin t) := U.image Subtype.val with hU'def
    have hU'card : U'.card = U.card := by
      rw [hU'def, Finset.card_image_of_injOn]
      intro a _ b _ h
      exact Subtype.ext h
    have hU'subA : U' ⊆ A := by
      intro v hv
      rw [hU'def, Finset.mem_image] at hv
      obtain ⟨a, _, rfl⟩ := hv
      exact a.property
    have hbi : U.biUnion (fun a => Finset.univ.filter
          (fun y => T.Adj a.val y ∧ y ∉ B)) = nbhd U' \ B := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨a, haU, hadj, hyB⟩
        refine ⟨?_, hyB⟩
        rw [hmem_nbhd]
        exact ⟨a.val, Finset.mem_image.mpr ⟨a, haU, rfl⟩, hadj⟩
      · rintro ⟨hy, hyB⟩
        rw [hmem_nbhd] at hy
        obtain ⟨x, hxU', hadj⟩ := hy
        rw [hU'def, Finset.mem_image] at hxU'
        obtain ⟨a, haU, rfl⟩ := hxU'
        exact ⟨a, haU, hadj, hyB⟩
    rw [hbi, ← hU'card]
    have hdisjSU : Disjoint S U' := by
      rw [Finset.disjoint_left]
      intro v hvS hvU
      have hvA := hU'subA hvU
      rw [hAdef, Finset.mem_sdiff] at hvA
      exact hvA.2 hvS
    have hnbhd_union : nbhd (S ∪ U') = B ∪ nbhd U' := by
      ext y
      rw [hmem_nbhd]
      constructor
      · rintro ⟨x, hx, hadj⟩
        rw [Finset.mem_union] at hx
        rcases hx with hxS | hxU
        · exact Finset.mem_union_left _ ((hmem_nbhd S y).mpr ⟨x, hxS, hadj⟩)
        · exact Finset.mem_union_right _ ((hmem_nbhd U' y).mpr ⟨x, hxU, hadj⟩)
      · intro hy
        rw [Finset.mem_union] at hy
        rcases hy with hyB | hyU
        · rw [hBdef, hmem_nbhd] at hyB
          obtain ⟨x, hxS, hadj⟩ := hyB
          exact ⟨x, Finset.mem_union_left _ hxS, hadj⟩
        · rw [hmem_nbhd] at hyU
          obtain ⟨x, hxU, hadj⟩ := hyU
          exact ⟨x, Finset.mem_union_right _ hxU, hadj⟩
    have hcard_nbhd : (nbhd (S ∪ U')).card = B.card + (nbhd U' \ B).card := by
      rw [hnbhd_union]
      have heq : B ∪ nbhd U' = B ∪ (nbhd U' \ B) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      rw [heq, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro y hyB hy
      rw [Finset.mem_sdiff] at hy
      exact hy.2 hyB
    have hsubX : S ∪ U' ⊆ X := by
      apply Finset.union_subset hSmem
      exact fun v hv => (Finset.mem_sdiff.mp (hU'subA hv)).1
    have hmax := hmax_apply (S ∪ U') hsubX
    rw [Finset.card_union_of_disjoint hdisjSU, hcard_nbhd] at hmax
    have h1 : (U'.card : ℤ) ≤ ((nbhd U' \ B).card : ℤ) := by
      push_cast at hmax
      omega
    exact_mod_cast h1
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun a : A => Finset.univ.filter
        (fun y => T.Adj a.val y ∧ y ∉ B))).mp hhallA
  have hf_adj : ∀ a : A, T.Adj a.val (f a) ∧ f a ∉ B := by
    intro a
    have h := hf_mem a
    rw [Finset.mem_filter] at h
    exact h.2
  have hf_col : ∀ a : A, col (f a) = 1 := by
    intro a
    have hcol_a : col a.val = 0 :=
      (hmemX a.val).mp (Finset.mem_sdiff.mp a.property).1
    have hne := hadj_col a.val (f a) (hf_adj a).1
    rcases hcol01 (f a) with h | h
    · rw [hcol_a, h] at hne
      exact absurd rfl hne
    · exact h
  have hhallB : ∀ W : Finset B, W.card ≤
      (W.biUnion (fun b => S.filter (fun s => T.Adj s b.val))).card := by
    intro W
    set W' : Finset (Fin t) := W.image Subtype.val with hW'def
    set P : Finset (Fin t) :=
      W.biUnion (fun b => S.filter (fun s => T.Adj s b.val)) with hPdef
    have hW'card : W'.card = W.card := by
      rw [hW'def, Finset.card_image_of_injOn]
      intro a _ b _ h
      exact Subtype.ext h
    have hW'subB : W' ⊆ B := by
      intro v hv
      rw [hW'def, Finset.mem_image] at hv
      obtain ⟨b, _, rfl⟩ := hv
      exact b.property
    have hPsubS : P ⊆ S := by
      intro s hs
      rw [hPdef, Finset.mem_biUnion] at hs
      obtain ⟨b, _, hs⟩ := hs
      rw [Finset.mem_filter] at hs
      exact hs.1
    have hnbhd_sub : nbhd (S \ P) ⊆ B \ W' := by
      intro y hy
      rw [hmem_nbhd] at hy
      obtain ⟨s, hs, hadj⟩ := hy
      rw [Finset.mem_sdiff] at hs
      rw [Finset.mem_sdiff]
      constructor
      · exact (hmem_nbhd S y).mpr ⟨s, hs.1, hadj⟩
      · intro hyW
        apply hs.2
        rw [hW'def, Finset.mem_image] at hyW
        obtain ⟨b, hbW, rfl⟩ := hyW
        rw [hPdef, Finset.mem_biUnion]
        exact ⟨b, hbW, Finset.mem_filter.mpr ⟨hs.1, hadj⟩⟩
    have hmax := hmax_apply (S \ P) (fun v hv => hSmem (Finset.mem_sdiff.mp hv).1)
    rw [Finset.card_sdiff_of_subset hPsubS] at hmax
    have hcard_le : (nbhd (S \ P)).card ≤ B.card - W'.card :=
      le_trans (Finset.card_le_card hnbhd_sub)
        (le_of_eq (Finset.card_sdiff_of_subset hW'subB))
    have h1 : (W'.card : ℤ) ≤ (P.card : ℤ) := by
      have hPle : P.card ≤ S.card := Finset.card_le_card hPsubS
      have hWle : W'.card ≤ B.card := Finset.card_le_card hW'subB
      have h2 : ((nbhd (S \ P)).card : ℤ) ≤ (B.card : ℤ) - (W'.card : ℤ) := by
        have h3 : ((B.card - W'.card : ℕ) : ℤ) = (B.card : ℤ) - (W'.card : ℤ) := by
          rw [Nat.cast_sub hWle]
        rw [← h3]
        exact_mod_cast hcard_le
      push_cast at hmax
      omega
    rw [← hW'card]
    exact_mod_cast h1
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun b : B => S.filter (fun s => T.Adj s b.val))).mp hhallB
  have hg_prop : ∀ b : B, g b ∈ S ∧ T.Adj (g b) b.val := by
    intro b
    have h := hg_mem b
    rw [Finset.mem_filter] at h
    exact h
  have hg_col : ∀ b : B, col (g b) = 0 :=
    fun b => (hmemX (g b)).mp (hSmem (hg_prop b).1)
  have hb_col : ∀ b : B, col b.val = 1 :=
    fun b => (hmemY b.val).mp (hBsubY b.property)
  have ha_col : ∀ a : A, col a.val = 0 :=
    fun a => (hmemX a.val).mp (Finset.mem_sdiff.mp a.property).1
  set MA : Finset (Sym2 (Fin t)) :=
    Finset.univ.image (fun a : A => s(a.val, f a)) with hMAdef
  set MB : Finset (Sym2 (Fin t)) :=
    Finset.univ.image (fun b : B => s(g b, b.val)) with hMBdef
  have hMAcard : MA.card = A.card := by
    rw [hMAdef, Finset.card_image_of_injOn]
    · simp only [Finset.card_univ, Fintype.card_coe]
    · intro a _ a' _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have e1 : col a.val = col (f a') := by rw [h1]
        rw [ha_col a, hf_col a'] at e1
        exact absurd e1 (by decide)
  have hMBcard : MB.card = B.card := by
    rw [hMBdef, Finset.card_image_of_injOn]
    · simp only [Finset.card_univ, Fintype.card_coe]
    · intro b _ b' _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h2
      · exfalso
        have e1 : col (g b) = col b'.val := by rw [h1]
        rw [hg_col b, hb_col b'] at e1
        exact absurd e1 (by decide)
  have hMdisj : Disjoint MA MB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rw [hMAdef, Finset.mem_image] at heA
    obtain ⟨a, _, rfl⟩ := heA
    rw [hMBdef, Finset.mem_image] at heB
    obtain ⟨b, _, heq⟩ := heB
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have haS : a.val ∈ S := by rw [← h1]; exact (hg_prop b).1
      exact (Finset.mem_sdiff.mp a.property).2 haS
    · have e1 : col a.val = col b.val := by rw [← h2]
      rw [ha_col a, hb_col b] at e1
      exact absurd e1 (by decide)
  set M : Finset (Sym2 (Fin t)) := MA ∪ MB with hMdef
  have hMcard : M.card = A.card + B.card := by
    rw [hMdef, Finset.card_union_of_disjoint hMdisj, hMAcard, hMBcard]
  set Fset : Finset (Fin t) := Finset.univ.image f with hFdef
  set Gset : Finset (Fin t) := Finset.univ.image g with hGdef
  have hFcard : Fset.card = A.card := by
    rw [hFdef, Finset.card_image_of_injOn]
    · simp only [Finset.card_univ, Fintype.card_coe]
    · intro a _ a' _ h
      exact hf_inj h
  have hGcard : Gset.card = B.card := by
    rw [hGdef, Finset.card_image_of_injOn]
    · simp only [Finset.card_univ, Fintype.card_coe]
    · intro b _ b' _ h
      exact hg_inj h
  set W : Finset (Fin t) := A ∪ Fset ∪ Gset ∪ B with hWdef
  have hdisj_AF : Disjoint A Fset := by
    rw [Finset.disjoint_left]
    intro v hvA hvF
    rw [hFdef, Finset.mem_image] at hvF
    obtain ⟨a, _, rfl⟩ := hvF
    have e1 : col (f a) = 0 := (hmemX (f a)).mp (Finset.mem_sdiff.mp hvA).1
    rw [hf_col a] at e1
    exact absurd e1 (by decide)
  have hdisj_AG : Disjoint A Gset := by
    rw [Finset.disjoint_left]
    intro v hvA hvG
    rw [hGdef, Finset.mem_image] at hvG
    obtain ⟨b, _, rfl⟩ := hvG
    exact (Finset.mem_sdiff.mp hvA).2 (hg_prop b).1
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have e1 : col v = 0 := (hmemX v).mp (Finset.mem_sdiff.mp hvA).1
    have e2 : col v = 1 := (hmemY v).mp (hBsubY hvB)
    rw [e1] at e2
    exact absurd e2 (by decide)
  have hdisj_FG : Disjoint Fset Gset := by
    rw [Finset.disjoint_left]
    intro v hvF hvG
    rw [hFdef, Finset.mem_image] at hvF
    obtain ⟨a, _, rfl⟩ := hvF
    rw [hGdef, Finset.mem_image] at hvG
    obtain ⟨b, _, hb⟩ := hvG
    have e1 : col (f a) = col (g b) := by rw [hb]
    rw [hf_col a, hg_col b] at e1
    exact absurd e1 (by decide)
  have hdisj_FB : Disjoint Fset B := by
    rw [Finset.disjoint_left]
    intro v hvF hvB
    rw [hFdef, Finset.mem_image] at hvF
    obtain ⟨a, _, rfl⟩ := hvF
    exact (hf_adj a).2 hvB
  have hdisj_GB : Disjoint Gset B := by
    rw [Finset.disjoint_left]
    intro v hvG hvB
    rw [hGdef, Finset.mem_image] at hvG
    obtain ⟨b, _, rfl⟩ := hvG
    have e2 : col (g b) = 1 := (hmemY (g b)).mp (hBsubY hvB)
    rw [hg_col b] at e2
    exact absurd e2 (by decide)
  have hWcard : W.card = 2 * M.card := by
    have h1 : (A ∪ Fset).card = A.card + Fset.card :=
      Finset.card_union_of_disjoint hdisj_AF
    have h2 : Disjoint (A ∪ Fset) Gset :=
      Finset.disjoint_union_left.mpr ⟨hdisj_AG, hdisj_FG⟩
    have h3 : (A ∪ Fset ∪ Gset).card = A.card + Fset.card + Gset.card := by
      rw [Finset.card_union_of_disjoint h2, h1]
    have h4 : Disjoint (A ∪ Fset ∪ Gset) B :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_AB, hdisj_FB⟩, hdisj_GB⟩
    rw [hWdef, Finset.card_union_of_disjoint h4, h3, hFcard, hGcard, hMcard]
    ring
  choose nb hnb using hnoiso
  set E : Finset (Sym2 (Fin t)) :=
    M ∪ (Finset.univ \ W).image (fun v => s(v, nb v)) with hEdef
  have hEcard_le : E.card ≤ I.card := by
    have h1 : E.card ≤ M.card + (Finset.univ \ W).card := by
      refine le_trans (Finset.card_union_le _ _) ?_
      exact Nat.add_le_add_left Finset.card_image_le _
    have h2 : (Finset.univ \ W).card = t - W.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ,
        Fintype.card_fin]
    have hBle : B.card ≤ Y.card := Finset.card_le_card hBsubY
    have hSle : S.card ≤ X.card := Finset.card_le_card hSmem
    have hWle : W.card ≤ t := by
      have hle := Finset.card_le_card (Finset.subset_univ W)
      rwa [Finset.card_univ, Fintype.card_fin] at hle
    zify [hWle, hBle, hSle] at h1 h2 hAcard hIcard ⊢
    omega
  have hEcovers : covers T E := by
    constructor
    · intro e he
      rw [Finset.mem_coe, hEdef, Finset.mem_union] at he
      rcases he with heM | heU
      · rw [hMdef, Finset.mem_union] at heM
        rcases heM with heA | heB
        · rw [hMAdef, Finset.mem_image] at heA
          obtain ⟨a, _, rfl⟩ := heA
          exact (SimpleGraph.mem_edgeSet T).mpr (hf_adj a).1
        · rw [hMBdef, Finset.mem_image] at heB
          obtain ⟨b, _, rfl⟩ := heB
          exact (SimpleGraph.mem_edgeSet T).mpr (hg_prop b).2
      · rw [Finset.mem_image] at heU
        obtain ⟨v, _, rfl⟩ := heU
        exact (SimpleGraph.mem_edgeSet T).mpr (hnb v)
    · intro v
      by_cases hvW : v ∈ W
      · rw [hWdef, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hvW
        rcases hvW with ((hvA | hvF) | hvG) | hvB
        · refine ⟨s(v, f ⟨v, hvA⟩), ?_, Sym2.mem_mk_left v _⟩
          rw [hEdef, Finset.mem_union]
          left
          rw [hMdef, Finset.mem_union]
          left
          rw [hMAdef, Finset.mem_image]
          exact ⟨⟨v, hvA⟩, Finset.mem_univ _, rfl⟩
        · rw [hFdef, Finset.mem_image] at hvF
          obtain ⟨a, _, rfl⟩ := hvF
          refine ⟨s(a.val, f a), ?_, Sym2.mem_mk_right _ _⟩
          rw [hEdef, Finset.mem_union]
          left
          rw [hMdef, Finset.mem_union]
          left
          rw [hMAdef, Finset.mem_image]
          exact ⟨a, Finset.mem_univ _, rfl⟩
        · rw [hGdef, Finset.mem_image] at hvG
          obtain ⟨b, _, rfl⟩ := hvG
          refine ⟨s(g b, b.val), ?_, Sym2.mem_mk_left _ _⟩
          rw [hEdef, Finset.mem_union]
          left
          rw [hMdef, Finset.mem_union]
          right
          rw [hMBdef, Finset.mem_image]
          exact ⟨b, Finset.mem_univ _, rfl⟩
        · refine ⟨s(g ⟨v, hvB⟩, v), ?_, Sym2.mem_mk_right _ _⟩
          rw [hEdef, Finset.mem_union]
          left
          rw [hMdef, Finset.mem_union]
          right
          rw [hMBdef, Finset.mem_image]
          exact ⟨⟨v, hvB⟩, Finset.mem_univ _, rfl⟩
      · refine ⟨s(v, nb v), ?_, Sym2.mem_mk_left v _⟩
        rw [hEdef, Finset.mem_union]
        right
        rw [Finset.mem_image]
        exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvW⟩, rfl⟩
  have hD_le : D.card ≤ T.indepNum :=
    le_trans (le_trans (hD.2 E hEcovers) hEcard_le)
      hIindep.card_le_indepNum
  obtain ⟨J, hJ⟩ := T.exists_isNIndepSet_indepNum
  have hindep_le : T.indepNum ≤ D.card := by
    have hchoice : ∀ v : Fin t, ∃ e, e ∈ D ∧ v ∈ e := fun v => hD.1.2 v
    choose e heD hev using hchoice
    have hcard : J.card ≤ D.card := by
      apply Finset.card_le_card_of_injOn e
      · intro v _
        exact heD v
      · intro u huJ v hvJ heq
        by_contra hne
        have he_edge : e u ∈ T.edgeSet := hD.1.1 (Finset.mem_coe.mpr (heD u))
        obtain ⟨a, b, hab⟩ : ∃ a b, e u = s(a, b) :=
          Sym2.inductionOn (e u) (fun a b => ⟨a, b, rfl⟩)
        rw [hab] at he_edge
        have hadj_ab : T.Adj a b := (SimpleGraph.mem_edgeSet T).mp he_edge
        have hu_mem : u = a ∨ u = b := by
          have h := hev u
          rw [hab] at h
          exact Sym2.mem_iff.mp h
        have hv_mem : v = a ∨ v = b := by
          have h := hev v
          rw [← heq, hab] at h
          exact Sym2.mem_iff.mp h
        have hadj_uv : T.Adj u v := by
          rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
          · exact absurd rfl hne
          · exact hadj_ab
          · exact hadj_ab.symm
          · exact absurd rfl hne
        exact hJ.isIndepSet (Finset.mem_coe.mpr huJ) (Finset.mem_coe.mpr hvJ)
          hne hadj_uv
    rw [← hJ.card_eq]
    exact hcard
  exact le_antisymm hindep_le hD_le

end Sub.S9334
