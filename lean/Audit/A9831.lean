import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9831

open Finset
open scoped symmDiff

def layer (U : Finset ℕ) (r : ℕ) := powersetCard r U

theorem in_layer {U A : Finset ℕ} {r : ℕ} :
    A ∈ layer U r ↔ A ⊆ U ∧ A.card = r := mem_powersetCard

theorem replace_layer {U A : Finset ℕ} {s i j : ℕ} (ha : A ∈ layer U s)
    (hi : i ∈ A) (hj : j ∉ A) (hu : j ∈ U) : insert j (A.erase i) ∈ layer U s := by
  obtain ⟨hs,hc⟩ := in_layer.mp ha
  refine in_layer.mpr ⟨insert_subset hu ((erase_subset _ _).trans hs),?_⟩
  rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hj), card_erase_add_one hi,hc]

theorem replace_adj {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∉ A) :
    (A ∆ (insert j (A.erase i))).card = 2 := by
  have hij : i ≠ j := by rintro rfl;exact hj hi
  have he : A ∆ insert j (A.erase i) = {i,j} := by
    ext x
    simp only [mem_symmDiff,mem_insert,mem_erase,mem_singleton]
    grind
  rw [he]
  simp [hij]

def johnsonEdge (U : Finset ℕ) (s : ℕ) (A B : Finset ℕ) :=
  A ∈ layer U s ∧ B ∈ layer U s ∧ (A ∆ B).card = 2

def grayLine (M : Finset ℕ) (s : ℕ) (A B : Finset ℕ) :=
  ∃ L : List (Finset ℕ), L.Nodup ∧ (∀ T, T ∈ L ↔ T ∈ layer M s) ∧
    L.head? = some A ∧ L.getLast? = some B ∧ L.IsChain (johnsonEdge M s)

theorem gray_zero (M : Finset ℕ) : grayLine M 0 ∅ ∅ := by
  refine ⟨[∅],by simp,fun A => ?_,rfl,rfl,by simp⟩
  simp [in_layer];rintro rfl;exact empty_subset _

theorem gray_full (M : Finset ℕ) : grayLine M M.card M M := by
  refine ⟨[M],by simp,fun A => ?_,rfl,rfl,by simp⟩
  rw [List.mem_singleton,in_layer]
  exact ⟨by rintro rfl;exact ⟨subset_refl _,rfl⟩,fun h => eq_of_subset_of_card_le h.1 h.2.ge⟩

theorem gray_join {M A B C : Finset ℕ} {s i y : ℕ} (hi : i ∉ M)
    (hy : y ∉ C) (hiy : i ≠ y) (hc : C ∈ layer M s) (hy' : y ∈ M)
    (h1 : grayLine M s A C) (h2 : grayLine M (s+1) (insert y C) B) :
    grayLine (insert i M) (s+1) (insert i A) B := by
  obtain ⟨L,hL,hml,hl1,hl2,hlc⟩ := h1
  obtain ⟨R,hR,hmr,hr1,hr2,hrc⟩ := h2
  have hn : ∀ T ∈ layer M s, i ∉ T := fun _ ht => notMem_mono (in_layer.mp ht).1 hi
  have add : ∀ T ∈ layer M s, insert i T ∈ layer (insert i M) (s+1) := by
    intro T ht
    exact in_layer.mpr ⟨insert_subset_insert i (in_layer.mp ht).1,
      by rw [card_insert_of_notMem (hn _ ht),(in_layer.mp ht).2]⟩
  have stay : ∀ T ∈ layer M (s+1), T ∈ layer (insert i M) (s+1) := by
    intro T ht
    obtain ⟨hu,hc⟩ := in_layer.mp ht
    exact in_layer.mpr ⟨hu.trans (subset_insert _ _),hc⟩
  refine ⟨L.map (insert i) ++ R,?_,?_,?_,?_,?_⟩
  · rw [List.nodup_append]
    refine ⟨hL.map_on ?_,hR,?_⟩
    · intro U hu V hv he
      have h := congrArg (fun T : Finset ℕ => T.erase i) he
      simpa only [erase_insert (hn _ ((hml _).mp hu)),erase_insert (hn _ ((hml _).mp hv))] using h
    intro U hu V hv he
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hu
    subst V
    exact hi ((in_layer.mp ((hmr _).mp hv)).1 (mem_insert_self _ _))
  · intro T
    simp only [List.mem_append,List.mem_map,hml,hmr]
    constructor
    · rintro (⟨U,hu,rfl⟩|ht)
      · exact add _ hu
      exact stay _ ht
    intro ht
    obtain ⟨hsub,hcard⟩ := in_layer.mp ht
    by_cases h : i ∈ T
    · refine .inl ⟨T.erase i,in_layer.mpr ⟨?_,by rw [card_erase_of_mem h,hcard];omega⟩,
        insert_erase h⟩
      intro t h'
      exact (mem_insert.mp (hsub (mem_erase.mp h').2)).resolve_left (mem_erase.mp h').1
    refine .inr (in_layer.mpr ⟨?_,hcard⟩)
    intro t h'
    exact (mem_insert.mp (hsub h')).resolve_left fun e => h (e ▸ h')
  · simp [List.head?_append,hl1]
  · simp [List.getLast?_append,hr2]
  apply List.IsChain.append
  · rw [List.isChain_map]
    apply hlc.imp
    intro X Y he
    refine ⟨add _ he.1,add _ he.2.1,?_⟩
    have hix := hn _ he.1
    have hiy' := hn _ he.2.1
    rw [show insert i X ∆ insert i Y = X ∆ Y by
      ext t
      by_cases ht : t = i
      · subst t;simp [mem_symmDiff,hix,hiy']
      simp [mem_symmDiff,ht]]
    exact he.2.2
  · exact hrc.imp fun _ _ h => ⟨stay _ h.1,stay _ h.2.1,h.2.2⟩
  simp only [List.getLast?_map,hl2,Option.map_some,hr1,Option.mem_def,Option.some.injEq]
  intro X hx Y hy''
  subst X;subst Y
  have hcy : insert y C ∈ layer M (s+1) :=
    in_layer.mpr ⟨insert_subset hy' (in_layer.mp hc).1,by rw [card_insert_of_notMem hy,(in_layer.mp hc).2]⟩
  refine ⟨add _ hc,stay _ hcy,?_⟩
  have h := replace_adj (mem_insert_self i C) (show y ∉ insert i C by simp [Ne.symm hiy,hy])
  rwa [erase_insert (hn C hc)] at h

def grayRule (W : Finset ℕ) : Prop :=
  ∀ R ⊆ W, ∀ i ∈ W, ∀ j ∈ W, i ∉ R → j ∉ R → i ≠ j →
    grayLine W (R.card+1) (insert i R) (insert j R)

theorem gray_step {M R : Finset ℕ} {i j : ℕ} (hi : i ∉ M) (hj : j ∈ M)
    (hr : R ⊆ M) (hjr : j ∉ R) (ih : grayRule M) :
    grayLine (insert i M) (R.card+1) (insert i R) (insert j R) := by
  have hij : i ≠ j := by rintro rfl;exact hi hj
  have hfull : insert j R ⊆ M := insert_subset hj hr
  by_cases hx : M ⊆ insert j R
  · have he : M = insert j R := Subset.antisymm hx hfull
    have hright : grayLine M (R.card+1) (insert j R) (insert j R) := by
      have h := gray_full M
      rw [he,card_insert_of_notMem hjr] at h
      rwa [he]
    by_cases hne : R.Nonempty
    · obtain ⟨a,ha⟩ := hne
      have haj : a ≠ j := by rintro rfl;exact hjr ha
      have hia : i ≠ a := by rintro rfl;exact hi (hr ha)
      have hl := ih (R.erase a) ((erase_subset _ _).trans hr) a (hr ha) j hj
        (notMem_erase _ _) (notMem_mono (erase_subset _ _) hjr) haj
      rw [insert_erase ha,card_erase_add_one ha] at hl
      have hcore := replace_layer (in_layer.mpr ⟨hr,rfl⟩) ha hjr hj
      have hright' : grayLine M (R.card+1) (insert a (insert j (R.erase a))) (insert j R) := by
        rw [insert_comm a j,insert_erase ha];exact hright
      exact gray_join hi (by simp [haj]) hia hcore (hr ha) hl hright'
    have hr0 := not_nonempty_iff_eq_empty.mp hne
    subst R
    exact gray_join hi hjr hij (in_layer.mpr ⟨hr,rfl⟩) hj (gray_zero M) hright
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hx
  obtain ⟨hzj,hzr⟩ := not_or.mp (mt mem_insert.mpr hz')
  by_cases hne : R.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have haj : a ≠ j := by rintro rfl;exact hjr ha
    have haz : a ≠ z := by rintro rfl;exact hzr ha
    have hl := ih (R.erase a) ((erase_subset _ _).trans hr) a (hr ha) z hz
      (notMem_erase _ _) (notMem_mono (erase_subset _ _) hzr) haz
    rw [insert_erase ha,card_erase_add_one ha] at hl
    have hcore := replace_layer (in_layer.mpr ⟨hr,rfl⟩) ha hzr hz
    have hright := ih (insert j (R.erase a)) (insert_subset hj ((erase_subset _ _).trans hr))
      z hz a (hr ha) (by simp [hzj,hzr]) (by simp [haj]) (Ne.symm haz)
    rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hjr),card_erase_add_one ha,
      insert_comm a j,insert_erase ha,insert_comm z j] at hright
    exact gray_join hi (by simp [Ne.symm hzj,hjr]) hij hcore hj hl hright
  have hr0 := not_nonempty_iff_eq_empty.mp hne
  subst R
  have hiz : i ≠ z := by rintro rfl;exact hi hz
  exact gray_join hi hzr hiz (in_layer.mpr ⟨hr,rfl⟩) hz (gray_zero M)
    (ih ∅ hr z hz j hj hzr hjr hzj)

theorem gray_rule (W : Finset ℕ) : grayRule W := by
  induction h : W.card using Nat.strong_induction_on generalizing W with
  | ind k ih =>
    intro R hr i hi j hj hir hjr hij
    have ht := gray_step (notMem_erase i W) (mem_erase.mpr ⟨Ne.symm hij,hj⟩)
      (subset_erase.mpr ⟨hr,hir⟩) hjr (ih _ (by rw [← h];exact card_erase_lt_of_mem hi) _ rfl)
    rwa [insert_erase hi] at ht

def subsetGraph (M : Finset ℕ) (s : ℕ) : SimpleGraph ↥(layer M s) where
  Adj A B := (A.val ∆ B.val).card = 2
  symm := ⟨fun A B h => by rwa [symmDiff_comm]⟩
  loopless := ⟨fun A h => by simp at h⟩

theorem line_walk {M : Finset ℕ} {s : ℕ} {L : List (Finset ℕ)}
    {A B : ↥(layer M s)} (hl : L.head? = some A.val) (hr : L.getLast? = some B.val)
    (hc : L.IsChain (johnsonEdge M s)) :
    ∃ p : (subsetGraph M s).Walk A B, p.support.map Subtype.val = L := by
  induction L generalizing A with
  | nil => simp at hl
  | cons X L ih =>
    have e : X = A.val := Option.some.inj hl
    subst X
    cases L with
    | nil =>
      have e : A = B := Subtype.ext (Option.some.inj hr)
      subst B
      exact ⟨.nil,rfl⟩
    | cons Y L =>
      obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨p,hp⟩ := ih (A := ⟨Y,he.2.1⟩) rfl (List.getLast?_cons_cons.symm.trans hr) hc
      have hadj : (subsetGraph M s).Adj A ⟨Y,he.2.1⟩ := he.2.2
      exact ⟨.cons hadj p,by rw [SimpleGraph.Walk.support_cons,List.map_cons,hp]⟩

theorem line_hamilton {M A B : Finset ℕ} {s : ℕ} (hl : grayLine M s A B)
    (he : johnsonEdge M s A B) (hn : (layer M s).card ≠ 2) : (subsetGraph M s).IsHamiltonian := by
  obtain ⟨L,hnd,hm,hl,hr,hc⟩ := hl
  obtain ⟨p,hp⟩ := line_walk (A := ⟨A,he.1⟩) (B := ⟨B,he.2.1⟩) hl hr hc
  have hph : p.IsHamiltonian := by
    rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support,p.isPath_def]
    refine ⟨List.Nodup.of_map Subtype.val (by rwa [hp]),?_⟩
    intro w
    have h := (hm w.val).mpr w.property
    rw [← hp,List.mem_map] at h
    obtain ⟨v,hv,he⟩ := h
    exact (Subtype.ext he : v = w) ▸ hv
  apply hph.isHamiltonian_of_adj he.2.2
  rw [hph.length_eq,Fintype.card_coe];omega

theorem gray_cycle {M : Finset ℕ} {s : ℕ} (hs : 0 < s) (hm : s < M.card) :
    ∃ A B, grayLine M s A B ∧ johnsonEdge M s A B := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hm.le
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,hj,hja⟩ := exists_mem_notMem_of_card_lt_card (show A.card < M.card by omega)
  have hij : i ≠ j := by rintro rfl;exact hja hi
  have hl := gray_rule M (A.erase i) ((erase_subset _ _).trans ha) i (ha hi) j hj
    (notMem_erase _ _) (notMem_mono (erase_subset _ _) hja) hij
  rw [card_erase_add_one hi,hc,insert_erase hi] at hl
  have h := in_layer.mpr ⟨ha,hc⟩
  exact ⟨_,_,hl,h,replace_layer h hi hja hj,replace_adj hi hja⟩

-- Revolving-door convention: visit every s-set exactly once, then make
-- a final move from the last to the first. On a singleton make no moves.
-- A loopless two-vertex graph permits the two directed steps A,B,A.
def circulating (M : Finset ℕ) (s : ℕ) : Prop :=
  ∃ (L : List (Finset ℕ)) (A : Finset ℕ),
    L.Nodup ∧ (∀ T, T ∈ L ↔ T ∈ layer M s) ∧ L.head? = some A ∧
    (L = [A] ∨ (L ++ [A]).IsChain (johnsonEdge M s))

theorem two_iff (M : Finset ℕ) (s : ℕ) (hs : s ≤ M.card) :
    (layer M s).card = 2 ↔ M.card = 2 ∧ s = 1 := by
  rw [layer, card_powersetCard]
  constructor
  · intro h
    have hpos : s ≠ 0 := by rintro rfl; simp at h
    have hlt : s < M.card := lt_of_le_of_ne hs (by rintro rfl; simp at h)
    have hmin := Nat.choose_le_choose s (show s + 1 ≤ M.card from hlt)
    rw [Nat.choose_succ_self_right, h] at hmin
    have hs1 : s = 1 := by omega
    subst s
    exact ⟨by simpa using h, rfl⟩
  rintro ⟨h,rfl⟩
  simp [h]

-- [REPAIR] The proof of Fact 7 uses hamiltonian in a revolving-door
-- enumeration. Give the cyclic enumeration for every layer, including the
-- singleton and the two-vertex case, then separately classify Hamiltonicity
-- under the simple-cycle convention in Mathlib. No size is omitted.
-- A one-vertex graph is Hamiltonian there. The sole exception for simple
-- cycles is |M|=2, s=1, where closing the listing uses the same edge twice.
def claim_1 : Prop :=
  ∀ M : Finset ℕ, ∀ s : ℕ, s ≤ M.card →
    circulating M s ∧ ((subsetGraph M s).IsHamiltonian ↔ ¬ (M.card = 2 ∧ s = 1))

theorem prove_claim_1 : claim_1 := by
  intro M s hs
  rw [← two_iff M s hs]
  by_cases h0 : s = 0
  · subst s
    have hc : (layer M 0).card = 1 := by simp [layer]
    refine ⟨⟨[∅], ∅, by simp, ?_, rfl, Or.inl rfl⟩, iff_of_true
      (SimpleGraph.IsHamiltonian.of_card_eq_one (by rwa [Fintype.card_coe])) (by omega)⟩
    intro T
    simp [in_layer]
    rintro rfl
    exact empty_subset _
  by_cases he : s = M.card
  · subst s
    have hc : (layer M M.card).card = 1 := by simp [layer]
    refine ⟨⟨[M], M, by simp, ?_, rfl, Or.inl rfl⟩, iff_of_true
      (SimpleGraph.IsHamiltonian.of_card_eq_one (by rwa [Fintype.card_coe])) (by omega)⟩
    intro T
    rw [List.mem_singleton,in_layer]
    exact ⟨by rintro rfl;exact ⟨subset_refl _,rfl⟩,fun h => eq_of_subset_of_card_le h.1 h.2.ge⟩
  obtain ⟨A,B,hl,hAB⟩ := gray_cycle (by omega : 0 < s) (by omega : s < M.card)
  refine ⟨?_, fun h h2 =>
    SimpleGraph.not_isHamiltonian_of_card_eq_two (by rwa [Fintype.card_coe]) h,
    line_hamilton hl hAB⟩
  obtain ⟨L,nd,cover,hfirst,hlast,chain⟩ := hl
  refine ⟨L,A,nd,cover,hfirst,Or.inr (chain.append (by simp) ?_)⟩
  simp only [hlast,List.head?_cons,Option.mem_def,Option.some.injEq]
  intro X hx Y hy
  subst X
  subst Y
  exact ⟨hAB.2.1,hAB.1,by rw [symmDiff_comm]; exact hAB.2.2⟩

end Audit.A9831
