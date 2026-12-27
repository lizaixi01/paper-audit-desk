import Mathlib
import Audit.A3500
import Audit.A3500s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s5

open Audit.A3500 Audit.A3500s5

abbrev Bits (n : ℕ) := Fin n → Bool

def enc (n : ℕ) : Bits n ≃ Vertex n :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

noncomputable def families (n : ℕ) : Finset (Bits n) ≃ Set (Vertex n) where
  toFun V := {x | (enc n).symm x ∈ V}
  invFun W := (Set.toFinite {x | enc n x ∈ W}).toFinset
  left_inv V := by
    apply Finset.ext
    intro x
    rw [Set.Finite.mem_toFinset]
    change (enc n).symm (enc n x) ∈ V ↔ x ∈ V
    rw [Equiv.symm_apply_apply]
  right_inv W := by
    apply Set.ext
    intro x
    rw [Set.mem_setOf_eq, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Equiv.apply_symm_apply]

variable {m n : ℕ}

theorem enc_mem (x : Bits n) (V : Finset (Bits n)) :
    enc n x ∈ families n V ↔ x ∈ V := by
  change (enc n).symm (enc n x) ∈ V ↔ _
  rw [Equiv.symm_apply_apply]

theorem enc_bit (x y : Bits n) (i : Fin n) :
    enc n x i = enc n y i ↔ x i = y i :=
  finTwoEquiv.symm.apply_eq_iff_eq

theorem enc_coords (V : Finset (Bits n)) :
    coordinateSet (families n V) = (coordDiff V : Set (Fin n)) := by
  ext i
  change (∃ x ∈ families n V, ∃ y ∈ families n V, x i ≠ y i) ↔ _
  simp only [(enc n).surjective.exists, enc_mem, ne_eq, enc_bit,
    Finset.mem_coe, coordDiff, Finset.mem_filter, Finset.mem_univ, true_and]

theorem enc_cube (x : Bits n) (V : Finset (Bits n)) :
    enc n x ∈ cubeHull (families n V) ↔ x ∈ cubeOf V := by
  change (∀ y ∈ families n V, ∀ i ∉ coordinateSet (families n V), enc n x i = y i) ↔ _
  simp only [(enc n).surjective.forall, enc_mem, enc_coords, Finset.mem_coe, enc_bit,
    cubeOf, Finset.mem_filter, Finset.mem_univ, true_and]

theorem enc_dist (x y : Bits n) :
    hammingDistance (enc n x) (enc n y) = ham x y := by
  unfold hammingDistance ham
  apply congrArg Finset.card
  ext i
  simp only [diffSet, Finset.mem_filter, ne_eq, enc_bit]

def maps (m n : ℕ) := (enc m).arrowCongr (enc n)

theorem maps_apply (f : Bits m → Bits n) (x : Bits m) :
    maps m n f (enc m x) = enc n (f x) := by
  change enc n (f ((enc m).symm (enc m x))) = enc n (f x)
  rw [Equiv.symm_apply_apply]

theorem enc_feas (V : Finset (Bits m)) (U : Finset (Bits n)) (f : Bits m → Bits n) :
    feasibleMap f V U ↔ FeasibleMap (families m V) (families n U) (maps m n f) := by
  simp only [feasibleMap, FeasibleMap, PreservesHammingOn, (enc m).surjective.forall,
    (maps m n).surjective.exists, enc_mem, maps_apply, enc_cube, enc_dist,
    Equiv.apply_eq_iff_eq, and_assoc, eq_comm]

theorem enc_subset (V W : Finset (Bits n)) :
    families n V ⊆ families n W ↔ V ⊆ W := by
  rw [Set.subset_def, (enc n).surjective.forall]
  exact forall_congr' fun x => imp_congr (enc_mem x V) (enc_mem x W)

theorem enc_image (f : Bits m → Bits n) (V : Finset (Bits m)) :
    maps m n f '' families m V = families n (V.image f) := by
  rw [Set.ext_iff, (enc n).surjective.forall]
  intro y
  simp only [Set.mem_image, (enc m).surjective.exists, enc_mem,
    maps_apply, Equiv.apply_eq_iff_eq, Finset.mem_image]

theorem enc_track (V : Finset (Bits m)) (U : Finset (Bits n)) (f : Bits m → Bits n)
    (φ : coordDiff V → coordDiff U) :
    (∀ W ⊆ V, ∀ j : Fin n, j ∈ coordDiff (W.image f) ↔
      ∃ i : Fin m, ∃ _ : i ∈ coordDiff W, ∃ h : i ∈ coordDiff V, (φ ⟨i, h⟩ : Fin n) = j) ↔
    (∀ W : Set (Vertex m), W ⊆ families m V →
      coordinateSet (maps m n f '' W) = {j : Fin n |
        ∃ e : coordDiff V, (e : Fin m) ∈ coordinateSet W ∧ (φ e : Fin n) = j}) := by
  refine (families m).forall_congr fun W => imp_congr (enc_subset W V).symm ?_
  rw [enc_image, enc_coords, enc_coords, Set.ext_iff]
  refine forall_congr' fun j => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, hi, hv, hj⟩
    exact ⟨⟨i, hv⟩, hi, hj⟩
  · rintro ⟨⟨i, hv⟩, hi, hj⟩
    exact ⟨i, hi, hv, hj⟩

theorem pair_diff (f : Bits m → Bits n) (x y : Bits m) (j : Fin n) :
    j ∈ coordDiff (({x, y} : Finset (Bits m)).image f) ↔ f x j ≠ f y j := by
  simp [coordDiff, ne_comm]

theorem bit_unique : ∀ a b c : Bool, (a ≠ b ↔ a ≠ c) → b = c := by decide

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A3500.claim_5 ↔ Audit.A3500s5.claim_1 := by
  unfold Audit.A3500.claim_5 Audit.A3500s5.claim_1
  refine forall_congr' fun m => forall_congr' fun n => ?_
  refine (families m).forall_congr fun V => (families n).forall_congr fun U =>
    (maps m n).forall_congr fun f => ?_
  rw [← enc_feas V U f]
  refine imp_congr_ctx Iff.rfl fun hf => ?_
  rw [enc_coords V, enc_coords U]
  refine exists_congr fun φ => and_congr Iff.rfl ?_
  erw [← enc_track V U f φ]
  refine and_congr_right fun hφ => ?_
  refine (enc m).forall_congr fun x => ?_
  rw [enc_mem]
  refine imp_congr_ctx Iff.rfl fun hx => (maps m n).forall_congr fun g => ?_
  erw [← enc_track V U g φ]
  simp only [(enc m).surjective.forall, enc_mem, maps_apply, Equiv.apply_eq_iff_eq]
  constructor
  · exact fun h _ => h
  · intro h hg h0
    refine h ?_ hg h0
    intro y hy
    have hs : ({x, y} : Finset (Bits m)) ⊆ V :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have he : g y = f y := by
      funext j
      have hj := (hg _ hs j).trans (hφ _ hs j).symm
      rw [pair_diff, pair_diff, h0] at hj
      exact bit_unique _ _ _ hj
    rw [he]
    exact hf.1 y hy

end Sub.S3500s5
