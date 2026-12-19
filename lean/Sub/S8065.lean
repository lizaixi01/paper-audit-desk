import Mathlib
import Audit.A3500

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8065

open Audit.A3500

open Finset

variable {m n : ℕ}

private lemma mem_diff {v w : Fin m → Bool} {i : Fin m} :
    i ∈ diffSet v w ↔ v i ≠ w i := by simp [diffSet]

private lemma mem_cube {V : Finset (Fin m → Bool)} {x : Fin m → Bool} (hx : x ∈ V) :
    x ∈ cubeOf V := by
  refine mem_filter.mpr ⟨mem_univ _, fun y hy i hi => ?_⟩
  by_contra hn
  exact hi (mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,hn⟩)

private lemma ham_zero {x y : Fin m → Bool} (h : ham x y = 0) : x = y := by
  have he : diffSet x y = ∅ := card_eq_zero.mp h
  funext i
  by_contra hn
  have := mem_diff.mpr hn
  simp [he] at this

private lemma ham_one {x y : Fin m → Bool} (h : ham x y = 1) : ∃ i, y = flipAt x i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (diffSet x y).card = 1 from h)
  refine ⟨i, ?_⟩
  funext j
  have he : x j ≠ y j ↔ j = i := by rw [← mem_diff, hi, mem_singleton]
  cases hx : x j <;> cases hy : y j <;> simp_all [flipAt]

private lemma flip_inj (x : Fin m → Bool) : Function.Injective (flipAt x) := by
  intro i j he
  have hh : diffSet x (flipAt x i) = diffSet x (flipAt x j) := by rw [he]
  simpa only [diffSet_flipAt, singleton_inj] using hh

private lemma flip_distance (x y : Fin m → Bool) (i : Fin m) :
    ham (flipAt x i) y < ham x y ↔ x i ≠ y i := by
  have hflip : diffSet (flipAt x i) y =
      if x i = y i then insert i (diffSet x y) else (diffSet x y).erase i := by
    ext j
    rw [mem_diff]
    by_cases hj : j = i
    · subst j
      cases hx : x i <;> cases hy : y i <;> simp [flipAt, mem_diff, hx, hy]
    split <;> simp [mem_diff, flipAt, hj]
  unfold ham
  rw [hflip]
  split
  · rename_i he
    simp [card_insert_of_notMem (mt mem_diff.mp (not_not.mpr he)),he]
  rename_i he
  have hi := mem_diff.mpr he
  have hp := card_pos.mpr (show (diffSet x y).Nonempty from ⟨i,hi⟩)
  rw [card_erase_of_mem hi]
  exact iff_of_true (by omega) he

private lemma bool_relation {a b c u v w : Bool}
    (h : a ≠ b ↔ u ≠ v) (k : a ≠ c ↔ u ≠ w) : b ≠ c ↔ v ≠ w := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> simp_all

private lemma realize_diffs {V : Finset (Fin m → Bool)} {a b : Fin m → Bool}
    {x y : Fin n → Bool} (ha : a ∈ V) (hb : b ∈ V)
    (φ : coordDiff V → Fin n) (hi : Function.Injective φ)
    (hbit : ∀ i, a i.val ≠ b i.val ↔ x (φ i) ≠ y (φ i))
    (hd : ham x y = ham a b) (j : Fin n) (hj : x j ≠ y j) :
    ∃ i : coordDiff V, a i.val ≠ b i.val ∧ φ i = j := by
  let S := univ.filter (fun i : coordDiff V => a i.val ≠ b i.val)
  have hs : S.card = (diffSet a b).card := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · exact fun i h => mem_diff.mpr (mem_filter.mp h).2
    · exact fun _ _ _ _ h => Subtype.ext h
    intro i h
    have hne := mem_diff.mp h
    have hm : i ∈ coordDiff V := mem_filter.mpr ⟨mem_univ _,a,ha,b,hb,hne⟩
    exact ⟨⟨i,hm⟩, mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩
  have he : S.image φ = diffSet x y := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨i, he, rfl⟩ := mem_image.mp hj
      exact mem_diff.mpr ((hbit i).mp (mem_filter.mp he).2)
    rw [card_image_of_injective S hi, hs]
    exact hd.le
  have hm : j ∈ S.image φ := by rw [he]; exact mem_diff.mpr hj
  obtain ⟨i,hi',he'⟩ := mem_image.mp hm
  exact ⟨i, (mem_filter.mp hi').2, he'⟩

private lemma unique_from_pairs {V : Finset (Fin m → Bool)}
    (φ : coordDiff V → Fin n) {f g : (Fin m → Bool) → (Fin n → Bool)}
    (h : ∀ S ⊆ V, ∀ j, j ∈ coordDiff (S.image f) ↔
      ∃ i : Fin m, ∃ _ : i ∈ coordDiff S, ∃ h' : i ∈ coordDiff V, φ ⟨i,h'⟩ = j)
    (h' : ∀ S ⊆ V, ∀ j, j ∈ coordDiff (S.image g) ↔
      ∃ i : Fin m, ∃ _ : i ∈ coordDiff S, ∃ hi : i ∈ coordDiff V, φ ⟨i,hi⟩ = j)
    (v : Fin m → Bool) (hv : v ∈ V) (he : g v = f v) :
    ∀ x ∈ V, g x = f x := by
  intro x hx
  funext j
  have hsub : ({v,x} : Finset (Fin m → Bool)) ⊆ V := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have ht := (h _ hsub j).trans (h' _ hsub j).symm
  rw [image_insert, image_singleton, image_insert, image_singleton, he, prove_claim_19,
    prove_claim_19, mem_diff, mem_diff] at ht
  cases ha : f v j <;> cases hb : f x j <;> cases hc : g x j <;> simp_all

theorem prove_claim_5 : Audit.A3500.claim_5 := by
  intro m n V U f hf
  obtain ⟨hV, ft, _, hdist, hext⟩ := hf
  obtain ⟨x,hx⟩ : (cubeOf V).Nonempty := by
    rcases V.eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact ⟨fun _ => false, by simp [h,cubeOf]⟩
    exact ⟨x,mem_cube hx⟩
  have hp (i : coordDiff V) : flipAt x i.val ∈ cubeOf V :=
    prove_claim_9 V x i.val hx i.property
  have hs (i : coordDiff V) : ∃ j, ft (flipAt x i.val) = flipAt (ft x) j := by
    apply ham_one
    rw [hdist _ hx _ (hp i), ham, diffSet_flipAt, card_singleton]
  choose φ hφ using hs
  have hi : Function.Injective φ := by
    intro i j hij
    have heq : ft (flipAt x i.val) = ft (flipAt x j.val) := by rw [hφ,hφ,hij]
    have hz : ham (flipAt x i.val) (flipAt x j.val) = 0 := by
      rw [← hdist _ (hp i) _ (hp j), heq]
      simp [ham,diffSet]
    exact Subtype.ext (flip_inj x (ham_zero hz))
  have hbase (u) (hu : u ∈ V) (i : coordDiff V) :
      x i.val ≠ u i.val ↔ ft x (φ i) ≠ f u (φ i) := by
    rw [← hext _ hu, ← flip_distance, ← flip_distance, ← hφ,
      hdist _ (hp i) _ (mem_cube hu), hdist _ hx _ (mem_cube hu)]
  have hbit (u v) (hu : u ∈ V) (hv : v ∈ V) (i : coordDiff V) :
      u i.val ≠ v i.val ↔ f u (φ i) ≠ f v (φ i) :=
    bool_relation (hbase u hu i) (hbase v hv i)
  have him (i : coordDiff V) : φ i ∈ coordDiff U := by
    obtain ⟨u,hu,v,hv,hh⟩ := (mem_filter.mp i.property).2
    exact mem_filter.mpr ⟨mem_univ _, f u,hV u hu,f v,hV v hv,(hbit _ _ hu hv i).mp hh⟩
  have hd (u v) (hu : u ∈ V) (hv : v ∈ V) : ham (f u) (f v) = ham u v := by
    rw [← hext _ hu, ← hext _ hv,hdist _ (mem_cube hu) _ (mem_cube hv)]
  have hall (S) (hS : S ⊆ V) (j : Fin n) :
      j ∈ coordDiff (S.image f) ↔
      ∃ i : Fin m, ∃ _ : i ∈ coordDiff S, ∃ hi : i ∈ coordDiff V, φ ⟨i,hi⟩ = j := by
    constructor
    · intro hj
      obtain ⟨a,ha,b,hb,hh⟩ := (mem_filter.mp hj).2
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      obtain ⟨i,hi',hr⟩ := realize_diffs (hS hu) (hS hv) φ hi (hbit _ _ (hS hu) (hS hv))
        (hd _ _ (hS hu) (hS hv)) j hh
      exact ⟨i.val, mem_filter.mpr ⟨mem_univ _,u,hu,v,hv,hi'⟩, i.property,hr⟩
    rintro ⟨i,hi',hv',rfl⟩
    obtain ⟨u,hu,v,hv,hh⟩ := (mem_filter.mp hi').2
    exact mem_filter.mpr ⟨mem_univ _, f u,mem_image_of_mem _ hu, f v,mem_image_of_mem _ hv,
      (hbit _ _ (hS hu) (hS hv) ⟨i,hv'⟩).mp hh⟩
  refine ⟨fun i => ⟨φ i,him i⟩, ?_, hall, ?_⟩
  · exact fun a b h => hi (congrArg Subtype.val h)
  intro v hv g hg he
  exact unique_from_pairs φ hall hg v hv he

end Sub.S8065
