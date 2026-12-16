import Audit.A4888
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5011

def jointLine {n : ℕ} (p v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.range fun t : ℝ => p + t • v

def jointPoints {n : ℕ} (lines : Finset (Set (Fin n → ℝ))) : Set (Fin n → ℝ) :=
  {p | ∃ v : Fin n → (Fin n → ℝ), LinearIndependent ℝ v ∧
    ∀ i : Fin n, jointLine p (v i) ∈ lines}


open Audit.A4888

theorem lfMkLine {n : ℕ} (p v : Fin n → ℝ) :
    (AffineSubspace.mk' p (Submodule.span ℝ {v}) : Set (Fin n → ℝ)) = jointLine p v := by
  apply Set.ext
  intro x
  rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  change (∃ t : ℝ, t • v = x - p) ↔ ∃ t : ℝ, p + t • v = x
  exact exists_congr fun t => by rw [eq_sub_iff_add_eq, add_comm]

theorem lineOfRep {n : ℕ} (p v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ l : AffineSubspace ℝ (Fin n → ℝ), IsLineN n l ∧
      (l : Set (Fin n → ℝ)) = jointLine p v := by
  refine ⟨AffineSubspace.mk' p (Submodule.span ℝ {v}), ?_, lfMkLine p v⟩
  unfold IsLineN
  rw [AffineSubspace.direction_mk', finrank_span_singleton hv]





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
    (hx : x ∈ jointPoints
      (L.image (fun l : AffineSubspace ℝ (Fin n → ℝ) => (l : Set (Fin n → ℝ))))) :
    x ∈ Audit.A4888.jointsSet n L := by
  obtain ⟨v, hv, hlines⟩ := hx
  have witness (i : Fin n) : ∃ l ∈ L, (l : Set (Fin n → ℝ)) = jointLine x (v i) :=
    Finset.mem_image.mp (hlines i)
  let line (i : Fin n) := Classical.choose (witness i)
  have hline (i : Fin n) : line i ∈ L ∧
      (line i : Set (Fin n → ℝ)) = jointLine x (v i) :=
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
    x ∈ jointPoints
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
open Audit.A4888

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


theorem gridPower (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, C * ((3 : ℝ) * (m : ℝ)^2) ^ (((3 : ℝ) + 1) / (3 : ℝ)) < (m : ℝ)^3 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (81 * C ^ 3)
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
  refine ⟨m, lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_⟩
  have hbase : 0 ≤ (3 : ℝ) * (m : ℝ) ^ 2 := by positivity
  have hexp : (((3 : ℝ) + 1) / 3) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [mul_pow, ← Real.rpow_mul_natCast hbase, hexp, Real.rpow_natCast]
  calc
    C ^ 3 * (3 * (m : ℝ) ^ 2) ^ 4 = (81 * C ^ 3) * (m : ℝ) ^ 8 := by ring
    _ < (m : ℝ) * (m : ℝ) ^ 8 := mul_lt_mul_of_pos_right hm (pow_pos hm0 8)
    _ = ((m : ℝ) ^ 3) ^ 3 := by ring



abbrev GridSpace := Fin 3 → ℝ

-- One varying coordinate and two prescribed coordinates.
def axisFiber (i : Fin 3) (b : Fin 2 → ℝ) : Set GridSpace :=
  {x | ∀ k : Fin 2, x (i.succAbove k) = b k}

theorem axisFiber_eq (i : Fin 3) (b : Fin 2 → ℝ) (p : GridSpace)
    (hp : p ∈ axisFiber i b) :
    axisFiber i b = jointLine p ((Pi.basisFun ℝ (Fin 3)) i) := by
  rw [Pi.basisFun_apply]
  ext x
  constructor
  · intro hx
    refine ⟨x i - p i, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simp
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp [hp k, hx k]
  · rintro ⟨t, rfl⟩ k
    simp [hp k]

def gridPoint {n m : ℕ} (u : Fin n → Fin m) : Fin n → ℝ :=
  fun j => ((u j).val : ℝ)

noncomputable def gridLines (m : ℕ) : Finset (Set GridSpace) := by
  classical
  exact Finset.univ.image fun r : Fin 3 × (Fin 2 → Fin m) =>
    axisFiber r.1 (gridPoint r.2)

theorem gridLines_card (m : ℕ) : (gridLines m).card ≤ 3 * m ^ 2 := by
  classical
  unfold gridLines
  exact Finset.card_image_le.trans (by simp)

theorem gridLines_valid (m : ℕ) :
    ∀ ℓ ∈ gridLines m, ∃ p v : GridSpace, v ≠ 0 ∧ ℓ = jointLine p v := by
  classical
  intro ℓ h
  obtain ⟨⟨i, u⟩, _, rfl⟩ := Finset.mem_image.mp h
  let p : GridSpace := Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (gridPoint u)
  refine ⟨p, (Pi.basisFun ℝ (Fin 3)) i, (Pi.basisFun ℝ (Fin 3)).ne_zero i, ?_⟩
  apply axisFiber_eq
  intro k
  exact Fin.insertNth_apply_succAbove i _ _ k

theorem gridPoint_joint (m : ℕ) (u : Fin 3 → Fin m) :
    gridPoint u ∈ jointPoints (gridLines m) := by
  classical
  refine ⟨Pi.basisFun ℝ (Fin 3), (Pi.basisFun ℝ (Fin 3)).linearIndependent, ?_⟩
  intro i
  exact Finset.mem_image.mpr ⟨(i, u ∘ i.succAbove), Finset.mem_univ _,
    axisFiber_eq i _ (gridPoint u) (fun _ => rfl)⟩

theorem gridDirection (v : Fin 3 → GridSpace) (hv : LinearIndependent ℝ v)
    (i : Fin 3) : ∃ d, v d i ≠ 0 := by
  by_contra! h
  have hle : Submodule.span ℝ (Set.range v) ≤
      LinearMap.ker (LinearMap.proj i : GridSpace →ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    exact h d
  rw [hv.span_eq_top_of_card_eq_finrank (Module.finrank_pi ℝ).symm] at hle
  have hzero : (fun _ : Fin 3 => (1 : ℝ)) i = 0 :=
    hle (show (fun _ : Fin 3 => (1 : ℝ)) ∈ (⊤ : Submodule ℝ GridSpace) from Submodule.mem_top)
  exact one_ne_zero hzero

-- Every coordinate of a joint is fixed by some incident line.
theorem gridJoint_coord (m : ℕ) (p : GridSpace) (hp : p ∈ jointPoints (gridLines m))
    (j : Fin 3) : ∃ k : Fin m, (k.val : ℝ) = p j := by
  classical
  obtain ⟨v, hv, hlines⟩ := hp
  obtain ⟨i, hij⟩ := exists_ne j
  obtain ⟨d, hd⟩ := gridDirection v hv i
  obtain ⟨⟨a, u⟩, _, he⟩ := Finset.mem_image.mp (hlines d)
  change axisFiber a (gridPoint u) = jointLine p (v d) at he
  have hbase : p ∈ axisFiber a (gridPoint u) := by
    rw [he]
    exact ⟨0, by simp⟩
  have hstep : p + v d ∈ axisFiber a (gridPoint u) := by
    rw [he]
    exact ⟨1, by simp⟩
  have hia : i = a := by
    by_contra hne
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    apply hd
    have eq := (hstep k).trans (hbase k).symm
    rw [hk, Pi.add_apply] at eq
    exact add_left_cancel (eq.trans (add_zero _).symm)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (show j ≠ a by rw [← hia]; exact hij.symm)
  rw [← hk]
  exact ⟨u k, (hbase k).symm⟩

theorem gridJoint_card (m : ℕ) : (jointPoints (gridLines m)).ncard = m ^ 3 := by
  have he : jointPoints (gridLines m) = Set.range (gridPoint (m := m) (n := 3)) := by
    ext p
    constructor
    · intro hp
      choose u hu using gridJoint_coord m p hp
      exact ⟨u, funext hu⟩
    · rintro ⟨u, rfl⟩
      exact gridPoint_joint m u
  have hinj : Function.Injective (gridPoint (m := m) (n := 3)) := by
    intro u w h
    funext i
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) (congrFun h i)
  rw [he, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp


/-- In dimension three the printed exponent is 4/3. The coordinate grid
has m^3 joints on at most 3*m^2 lines. This contradicts every fixed C. -/
theorem solution : ¬ Audit.A4888.claim_1 := by
  intro h
  obtain ⟨C, hC, bound⟩ := h 3 (by decide)
  obtain ⟨m, hm⟩ := gridPower C hC
  let K := gridLines m
  have rep (k : ↥K) : ∃ l : AffineSubspace ℝ (Fin 3 → ℝ), IsLineN 3 l ∧
      (l : Set (Fin 3 → ℝ)) = k.val := by
    obtain ⟨p,v,hv,hkv⟩ := gridLines_valid m k.val k.property
    rw [hkv]
    exact lineOfRep p v hv
  choose r hr he using rep
  let L := K.attach.image r
  have hl : ∀ l ∈ L, IsLineN 3 l := by
    intro l h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact hr k
  have hi : L.image (fun l : AffineSubspace ℝ (Fin 3 → ℝ) => (l : Set (Fin 3 → ℝ))) = gridLines m := by
    ext s
    constructor
    · intro h
      obtain ⟨l, hmem, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [he]
      exact k.property
    · intro hs
      exact Finset.mem_image.mpr ⟨r ⟨s,hs⟩, Finset.mem_image_of_mem r (Finset.mem_attach _ _), he _⟩
  have hc := card_transport L
  rw [hi] at hc
  have hj := bound L hl
  rw [transport L hl, hi, ← hc, gridJoint_card] at hj
  push_cast at hj
  apply hm.not_ge
  refine hj.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hC.le)
  exact_mod_cast gridLines_card m

end Sub.S5011
