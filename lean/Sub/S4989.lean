import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Audit.A4888
import Audit.A4888s1
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4989

open Audit.A4888 Audit.A4888s1

theorem lfMkLine {n : ℕ} (p v : Fin n → ℝ) :
    (AffineSubspace.mk' p (Submodule.span ℝ {v}) : Set (Fin n → ℝ)) = jointLine p v := by
  apply Set.ext
  intro x
  rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  change (∃ t : ℝ, t • v = x - p) ↔ ∃ t : ℝ, p + t • v = x
  exact exists_congr fun t => by rw [eq_sub_iff_add_eq, add_comm]

theorem lineRep {n : ℕ} {l : AffineSubspace ℝ (Fin n → ℝ)} (hl : IsLineN n l) :
    ∃ p v : Fin n → ℝ, v ≠ 0 ∧ (l : Set (Fin n → ℝ)) = jointLine p v := by
  have hd : l.direction ≠ ⊥ := (Submodule.isAtom_iff_finrank_eq_one.mpr hl).ne_bot
  have hne : l ≠ ⊥ := fun heq => hd (by rw [heq, AffineSubspace.direction_bot])
  obtain ⟨p, hp⟩ := (AffineSubspace.nonempty_iff_ne_bot l).mpr hne
  obtain ⟨v, hv, hv0⟩ := l.direction.ne_bot_iff.mp hd
  have hdir := eq_span_singleton_of_mem_of_finrank_eq_one hl hv hv0
  refine ⟨p, v, hv0, ?_⟩
  rw [← AffineSubspace.mk'_eq (show p ∈ l from hp), hdir, lfMkLine]

theorem lineOfRep {n : ℕ} (p v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ l : AffineSubspace ℝ (Fin n → ℝ), IsLineN n l ∧
      (l : Set (Fin n → ℝ)) = jointLine p v := by
  refine ⟨AffineSubspace.mk' p (Submodule.span ℝ {v}), ?_, lfMkLine p v⟩
  unfold IsLineN
  rw [AffineSubspace.direction_mk', finrank_span_singleton hv]


open Audit.A4888s1

theorem jf_inter {n : ℕ} (p : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (hv : LinearIndependent ℝ v) (i j : Fin n) (hij : i ≠ j) :
    jointLine p (v i) ∩ jointLine p (v j) = {p} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have hst : s • v i = t • v j := add_left_cancel (hs.trans ht.symm)
    have hc : (Finsupp.single i s : Fin n →₀ ℝ) = Finsupp.single j t :=
      hv (by simpa using hst)
    have hzero : s = 0 := by
      simpa [Finsupp.single_apply, hij.symm] using DFunLike.congr_fun hc i
    simpa [hzero] using hs.symm
  · rintro rfl
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

-- Each singleton is the intersection of two members of a finite family.
theorem jointFinite {n : ℕ} (hn : 3 ≤ n) (L : Finset (Set (Fin n → ℝ))) :
    (Audit.A4888s1.jointPoints L).Finite := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let f : ↥L × ↥L → Set (Fin n → ℝ) := fun q => q.1.val ∩ q.2.val
  refine Set.Finite.of_injOn ?_ Set.singleton_injective.injOn (Set.finite_range f)
  rintro p ⟨v, hv, hL⟩
  exact ⟨(⟨_, hL i⟩, ⟨_, hL j⟩), jf_inter p v hv i j hij⟩


open scoped Classical

private theorem rjRankLeCard {n : ℕ} (T : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (ht : ∀ l ∈ T, Audit.A4888.IsLineN n l) :
    Module.finrank ℝ (Finset.sup (α := Submodule ℝ (Fin n → ℝ)) T (fun l => l.direction)) ≤
      T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l S hnot ih =>
    have hl : Module.finrank ℝ l.direction = 1 := ht l (Finset.mem_insert_self l S)
    have hs := ih (fun m hm => ht m (Finset.mem_insert_of_mem hm))
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hnot]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    rw [hl, Nat.add_comm 1]
    exact Nat.add_le_add_right hs 1

theorem rankOfJoint {n : ℕ} (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (hl : ∀ l ∈ L, Audit.A4888.IsLineN n l) (x : Fin n → ℝ)
    (hx : x ∈ Audit.A4888s1.jointPoints
      (L.image (fun l : AffineSubspace ℝ (Fin n → ℝ) => (l : Set (Fin n → ℝ))))) :
    x ∈ Audit.A4888.jointsSet n L := by
  obtain ⟨v, hv, hlines⟩ := hx
  have witness (i : Fin n) : ∃ l ∈ L, (l : Set (Fin n → ℝ)) = Audit.A4888s1.jointLine x (v i) :=
    Finset.mem_image.mp (hlines i)
  let line (i : Fin n) := Classical.choose (witness i)
  have hline (i : Fin n) : line i ∈ L ∧
      (line i : Set (Fin n → ℝ)) = Audit.A4888s1.jointLine x (v i) :=
    Classical.choose_spec (witness i)
  have hpoint (i : Fin n) (t : ℝ) : x + t • v i ∈ line i := by
    change x + t • v i ∈ (line i : Set (Fin n → ℝ))
    rw [(hline i).2]
    exact ⟨t, rfl⟩
  have hxline (i : Fin n) : x ∈ line i := by simpa using hpoint i 0
  have hdir (i : Fin n) : v i ∈ (line i).direction := by
    simpa only [vsub_eq_sub, one_smul, add_sub_cancel_left] using
      AffineSubspace.vsub_mem_direction (hpoint i 1) (hxline i)
  let T := Finset.univ.image line
  have hsub : T ⊆ L := by
    intro l h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (hline i).1
  have hthrough : ∀ l ∈ T, x ∈ l := by
    intro l h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hxline i
  let D := T.sup fun l => l.direction
  have hspan : Submodule.span ℝ (Set.range v) ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : line i ∈ T := Finset.mem_image_of_mem line (Finset.mem_univ i)
    have hle : (line i).direction ≤ D := Finset.le_sup (f := fun l => l.direction) hi
    exact hle (hdir i)
  -- n ≤ dimension ≤ number of distinct witnesses ≤ n.
  have hlo : n ≤ Module.finrank ℝ D := by
    simpa only [finrank_span_eq_card hv, Fintype.card_fin] using Submodule.finrank_mono hspan
  have hmid : Module.finrank ℝ D ≤ T.card := rjRankLeCard T (fun l h => hl l (hsub h))
  have hhi : T.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := line))
  exact ⟨T, hsub, le_antisymm hhi (hlo.trans hmid), hthrough,
    le_antisymm (hmid.trans hhi) hlo⟩


open scoped Classical

theorem jointOfRank {n : ℕ} (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (hl : ∀ l ∈ L, Audit.A4888.IsLineN n l) (x : Fin n → ℝ)
    (hx : x ∈ Audit.A4888.jointsSet n L) :
    x ∈ Audit.A4888s1.jointPoints
      (L.image (fun l : AffineSubspace ℝ (Fin n → ℝ) => (l : Set (Fin n → ℝ)))) := by
  obtain ⟨T, hT, hcard, hthrough, hrank⟩ := hx
  let e : Fin n ≃ T := (Finset.equivFinOfCardEq hcard).symm
  have hgen : ∀ i : Fin n, ∃ v : Fin n → ℝ, v ∈ (e i).val.direction ∧
      ∀ w ∈ (e i).val.direction, ∃ t : ℝ, t • v = w := by
    intro i
    obtain ⟨v, _, hv⟩ := finrank_eq_one_iff'.mp (hl _ (hT (e i).property))
    refine ⟨v.val, v.property, fun w hw => ?_⟩
    obtain ⟨t, ht⟩ := hv ⟨w, hw⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice hgen
  refine ⟨v, ?_, ?_⟩
  · rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin, Set.finrank]
    refine hrank.ge.trans (Submodule.finrank_mono (Finset.sup_le ?_))
    intro l hlt
    obtain ⟨i, hi⟩ := e.surjective ⟨l, hlt⟩
    have he : (e i).val = l := congrArg Subtype.val hi
    rw [← he]
    intro w hw
    obtain ⟨t, rfl⟩ := (hv i).2 w hw
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_range_self i))
  · intro i
    have hxi := hthrough _ (e i).property
    refine Finset.mem_image.mpr ⟨(e i).val, hT (e i).property, Set.ext fun y => ?_⟩
    constructor
    · intro hy
      obtain ⟨t, ht⟩ := (hv i).2 (y - x) (AffineSubspace.vsub_mem_direction hy hxi)
      exact ⟨t, by change x + t • v i = y; rw [ht, add_comm, sub_add_cancel]⟩
    · rintro ⟨t, rfl⟩
      change x + t • v i ∈ (e i).val
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((e i).val.direction.smul_mem t (hv i).1) hxi


open scoped Classical
open Audit.A4888 Audit.A4888s1

theorem transport {n : ℕ} (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (hl : ∀ l ∈ L, IsLineN n l) :
    jointsSet n L = jointPoints
      (L.image (fun l : AffineSubspace ℝ (Fin n → ℝ) => (l : Set (Fin n → ℝ)))) :=
  Set.ext fun x => ⟨jointOfRank L hl x, rankOfJoint L hl x⟩

theorem card_transport {n : ℕ} (L : Finset (AffineSubspace ℝ (Fin n → ℝ))) :
    (L.image (fun l : AffineSubspace ℝ (Fin n → ℝ) => (l : Set (Fin n → ℝ)))).card =
      L.card := by
  apply Finset.card_image_of_injective
  intro l m h
  exact SetLike.coe_injective h

theorem solution : Audit.A4888.claim_1 ↔ Audit.A4888s1.claim_1 := by
  constructor
  · intro h n hn
    obtain ⟨C,hC,bound⟩ := h n hn
    refine ⟨C,hC,?_⟩
    intro K hk
    refine ⟨jointFinite hn K,?_⟩
    have rep (k : ↥K) : ∃ l : AffineSubspace ℝ (Fin n → ℝ), IsLineN n l ∧
        (l : Set (Fin n → ℝ)) = k.val := by
      obtain ⟨p,v,hv,hkv⟩ := hk k.val k.property
      rw [hkv]
      exact lineOfRep p v hv
    choose r hr he using rep
    let L := K.attach.image r
    have hl : ∀ l ∈ L, IsLineN n l := by
      intro l h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact hr k
    have hi : L.image (fun l : AffineSubspace ℝ (Fin n → ℝ) => (l : Set (Fin n → ℝ))) = K := by
      ext s
      constructor
      · intro h
        obtain ⟨l, hm, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
        rw [he]
        exact k.property
      · intro hs
        exact Finset.mem_image.mpr ⟨r ⟨s,hs⟩, Finset.mem_image_of_mem r (Finset.mem_attach _ _), he _⟩
    have hc := card_transport L
    rw [hi] at hc
    have res := bound L hl
    rw [transport L hl, hi, ← hc] at res
    exact res
  · intro h n hn
    obtain ⟨C,hC,bound⟩ := h n hn
    refine ⟨C,hC,?_⟩
    intro L hl
    have hrep : ∀ s ∈ L.image (fun l : AffineSubspace ℝ (Fin n → ℝ) => (l : Set (Fin n → ℝ))),
        ∃ p v : Fin n → ℝ, v ≠ 0 ∧ s = jointLine p v := by
      intro s h
      obtain ⟨l,hm,rfl⟩ := Finset.mem_image.mp h
      exact lineRep (hl l hm)
    have res := (bound _ hrep).2
    rw [card_transport] at res
    rw [transport L hl]
    exact res

end Sub.S4989
