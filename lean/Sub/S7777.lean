import Mathlib
import Audit.A2921

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7777

open Audit.A2921

open Finset

abbrev VecZ (d : ℕ) := Fin d → ℤ

def packZ {d : ℕ} (u : VecZ 1 × VecZ d) : VecZ (d+1) :=
  Fin.cons (u.1 0) u.2

def splitZ {d : ℕ} (z : VecZ (d+1)) : VecZ 1 × VecZ d :=
  (fun _ => z 0, fun i => z i.succ)

theorem splitPack {d : ℕ} (u : VecZ 1 × VecZ d) : splitZ (packZ u) = u := by
  apply Prod.ext
  · funext i
    rw [Subsingleton.elim i 0]
    rfl
  · funext i
    simp [splitZ,packZ]

theorem packSplit {d : ℕ} (z : VecZ (d+1)) : packZ (splitZ z) = z := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [splitZ,packZ]

theorem packSum {n d : ℕ} (x : Fin n → VecZ 1) (y : Fin n → VecZ d) :
    ∑ j, packZ (x j,y j) = packZ (∑ j, x j, ∑ j, y j) := by
  funext i
  cases i using Fin.cases <;> simp [packZ]

def gridZ (s : Finset ℤ) (d : ℕ) := Fintype.piFinset (fun _ : Fin d => s)

theorem gridPack {s : Finset ℤ} {d : ℕ} {x : VecZ 1} {y : VecZ d} :
    packZ (x,y) ∈ gridZ s (d+1) ↔ x ∈ gridZ s 1 ∧ y ∈ gridZ s d := by
  simp only [gridZ, Fintype.mem_piFinset]
  constructor
  · intro h
    constructor
    · intro i
      rw [Subsingleton.elim i 0]
      exact h 0
    · intro i
      simpa [packZ] using h i.succ
  · rintro ⟨hx,hy⟩ i
    cases i using Fin.cases with
    | zero => exact hx 0
    | succ i => simpa [packZ] using hy i

theorem gridImage (s : Finset ℤ) (d : ℕ) :
    gridZ s (d+1) = (gridZ s 1 ×ˢ gridZ s d).image packZ := by
  ext z
  rw [mem_image]
  constructor
  · intro hz
    have hz' := hz
    rw [← packSplit z] at hz'
    exact ⟨splitZ z, mem_product.mpr (gridPack.mp hz'), packSplit z⟩
  · rintro ⟨⟨x,y⟩, h, rfl⟩
    exact gridPack.mpr (mem_product.mp h)

def tuplesZ {n : ℕ} (S : Fin n → Finset ℤ) (d : ℕ) :=
  Fintype.piFinset (fun j => gridZ (S j) d)

def sumsZ {n : ℕ} (S : Fin n → Finset ℤ) (d : ℕ) :=
  (tuplesZ S d).image fun x => ∑ j, x j

theorem tuplesPack {n d : ℕ} {S : Fin n → Finset ℤ} {x : Fin n → VecZ 1}
    {y : Fin n → VecZ d} :
    (fun j => packZ (x j,y j)) ∈ tuplesZ S (d+1) ↔ x ∈ tuplesZ S 1 ∧ y ∈ tuplesZ S d := by
  simp only [tuplesZ, Fintype.mem_piFinset, gridPack, forall_and]

theorem sumsImage {n : ℕ} (S : Fin n → Finset ℤ) (d : ℕ) :
    sumsZ S (d+1) = (sumsZ S 1 ×ˢ sumsZ S d).image packZ := by
  ext z
  rw [mem_image]
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    let x := fun j => (splitZ (u j)).1
    let y := fun j => (splitZ (u j)).2
    have he : (fun j => packZ (x j,y j)) = u := funext fun j => packSplit (u j)
    have hxy := tuplesPack.mp (show (fun j => packZ (x j,y j)) ∈ tuplesZ S (d+1) by rwa [he])
    refine ⟨(∑ j, x j, ∑ j, y j), mem_product.mpr
      ⟨mem_image.mpr ⟨x,hxy.1,rfl⟩,mem_image.mpr ⟨y,hxy.2,rfl⟩⟩, ?_⟩
    exact (packSum x y).symm.trans (congrArg (fun f => ∑ j, f j) he)
  · rintro ⟨⟨r,t⟩, h, rfl⟩
    obtain ⟨hr,ht⟩ := mem_product.mp h
    obtain ⟨x,hx,ex⟩ := mem_image.mp hr
    obtain ⟨y,hy,ey⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨_, tuplesPack.mpr ⟨hx,hy⟩,
      (packSum x y).trans (congrArg₂ (fun a b => packZ (a,b)) ex ey)⟩

def fiberZ {n d : ℕ} (S : Fin n → Finset ℤ) (z : VecZ d) :=
  (tuplesZ S d).filter fun x => ∑ j, x j = z

noncomputable def valueZ {n d : ℕ} (p : Fin n → ℝ) (f : Fin n → VecZ d → ℝ)
    (x : Fin n → VecZ d) := ∏ j, (f j (x j)) ^ (p j)

theorem fiberNonempty {n d : ℕ} {S : Fin n → Finset ℤ} {z : VecZ d}
    (hz : z ∈ sumsZ S d) : (fiberZ S z).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩

theorem boundMaximum {α : Type} {s : Finset α} {g : α → ℝ} {r : ℝ}
    (hs : s.Nonempty) (h : ∀ x ∈ s, g x ≤ r) : maxOver s g ≤ r := by
  rw [maxOver, dite_eq_left hs]
  apply max'_le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact h x hx

theorem belowMaximum {α : Type} {s : Finset α} {g : α → ℝ} {x : α}
    (hx : x ∈ s) : g x ≤ maxOver s g := by
  rw [maxOver, dite_eq_left (show s.Nonempty from ⟨x,hx⟩)]
  exact le_max' _ _ (mem_image_of_mem g hx)

noncomputable def sumTailZ {n d : ℕ} (S : Fin n → Finset ℤ)
    (f : Fin n → VecZ (d+1) → ℝ) (j : Fin n) (r : VecZ 1) :=
  ∑ y ∈ gridZ (S j) d, f j (packZ (r,y))

theorem totalMass {n d : ℕ} (p : Fin n → ℝ) (S : Fin n → Finset ℤ)
    (f : Fin n → VecZ (d+1) → ℝ) :
    fburRhs n p S (d+1) f = fburRhs n p S 1 (sumTailZ S f) := by
  unfold fburRhs
  apply prod_congr rfl
  intro j _
  congr 1
  change (∑ z ∈ gridZ (S j) (d+1), f j z) = _
  rw [gridImage, sum_image (Function.LeftInverse.injective splitPack).injOn, sum_product]
  rfl

theorem sliceStep {n d : ℕ} {p : Fin n → ℝ} {S : Fin n → Finset ℤ}
    (hd : FburHolds n p S d) (f : Fin n → VecZ (d+1) → ℝ)
    (hf : ∀ j x, 0 ≤ f j x) (hs : ∀ j x, ¬ (∀ i, x i ∈ S j) → f j x = 0) :
    fburLhs n p S 1 (sumTailZ S f) ≤ fburLhs n p S (d+1) f := by
  change (∑ r ∈ sumsZ S 1, maxOver (fiberZ S r) (valueZ p (sumTailZ S f))) ≤
    ∑ z ∈ sumsZ S (d+1), maxOver (fiberZ S z) (valueZ p f)
  rw [sumsImage S d, sum_image (Function.LeftInverse.injective splitPack).injOn, sum_product]
  refine sum_le_sum ?_
  intro r hr
  apply boundMaximum (fiberNonempty hr)
  intro x hx
  let g (j : Fin n) (y : VecZ d) := f j (packZ (x j, y))
  have hg (j : Fin n) (y : VecZ d) (hy : ¬∀ i, y i ∈ S j) : g j y = 0 := by
    apply hs
    intro he
    exact hy (fun i => by simpa [packZ] using he i.succ)
  apply (hd g (fun j y => hf j _) hg).trans
  change (∑ t ∈ sumsZ S d, maxOver (fiberZ S t) (valueZ p g)) ≤ _
  apply sum_le_sum
  intro t ht
  apply boundMaximum (fiberNonempty ht)
  intro y hy
  have hxy : (fun j => packZ (x j, y j)) ∈ fiberZ S (packZ (r,t)) := by
    obtain ⟨hxm,hxs⟩ := mem_filter.mp hx
    obtain ⟨hym,hys⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨tuplesPack.mpr ⟨hxm,hym⟩, by rw [packSum, hxs, hys]⟩
  exact belowMaximum (g := valueZ p f) hxy

theorem prove_claim_2 : Audit.A2921.claim_2 := by
  intro n p S _ _
  constructor
  · exact fun h => h 1 le_rfl
  · intro h1 d hd
    induction d, hd using Nat.le_induction with
    | base => exact h1
    | succ d _ ih =>
      intro f hf hs
      have hg (j : Fin n) (r : VecZ 1) (hr : ¬∀ i, r i ∈ S j) : sumTailZ S f j r = 0 := by
        apply sum_eq_zero
        intro y _
        apply hs
        intro he
        exact hr (fun i => by rw [Subsingleton.elim i 0]; exact he 0)
      rw [totalMass]
      exact (h1 (sumTailZ S f) (fun j _ => sum_nonneg fun _ _ => hf j _) hg).trans (sliceStep ih f hf hs)

end Sub.S7777
