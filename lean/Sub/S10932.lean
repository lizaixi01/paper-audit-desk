import Mathlib
import Audit.A3019

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10932

open Audit.A3019 Finset
abbrev boxF (s : Finset ℤ) (d : ℕ) := Fintype.piFinset (fun _ : Fin d => s)
abbrev ptsF {n : ℕ} (S : Fin n → Finset ℤ) (d : ℕ) := Fintype.piFinset (fun j => boxF (S j) d)
abbrev outF {n : ℕ} (S : Fin n → Finset ℤ) (d : ℕ) := (ptsF S d).image (fun x => ∑ j, x j)
def joinF {d : ℕ} (u : Fin 1 → ℤ) (v : Fin d → ℤ) : Fin (d+1) → ℤ := Fin.cons (u 0) v
noncomputable def valF {n d : ℕ} (p : Fin n → ℝ) (S : Fin n → Finset ℤ)
    (f : Fin n → (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) : ℝ :=
  maxOver ((ptsF S d).filter (fun x => ∑ j, x j = z)) (fun x => ∏ j, (f j (x j)) ^ (p j))

open Audit.A3019 Finset

theorem joinEquivF {d : ℕ} :
    Function.Bijective (fun q : (Fin 1 → ℤ) × (Fin d → ℤ) => joinF q.1 q.2) := by
  constructor
  · rintro ⟨u,v⟩ ⟨a,b⟩ h
    change joinF u v = joinF a b at h
    apply Prod.ext
    · funext i
      rw [Subsingleton.elim i 0]
      simpa [joinF] using congrFun h 0
    funext i
    simpa [joinF] using congrFun h i.succ
  intro z
  exact ⟨(fun _ => z 0, Fin.tail z),Fin.cons_self_tail z⟩

theorem joinMemF {d : ℕ} {s : Finset ℤ} {u : Fin 1 → ℤ} {v : Fin d → ℤ} :
    joinF u v ∈ boxF s (d+1) ↔ u ∈ boxF s 1 ∧ v ∈ boxF s d := by
  simp only [boxF,Fintype.mem_piFinset]
  rw [Fin.forall_fin_succ]
  simp [joinF]

theorem sumBoxF {d : ℕ} (s : Finset ℤ) (g : (Fin (d+1) → ℤ) → ℝ) :
    (∑ z ∈ boxF s (d+1), g z) = ∑ u ∈ boxF s 1, ∑ v ∈ boxF s d, g (joinF u v) := by
  let e := Equiv.ofBijective _ (joinEquivF (d:=d))
  symm
  calc
    _ = ∑ q ∈ boxF s 1 ×ˢ boxF s d, g (e q) :=
      (sum_product _ _ (fun q => g (e q))).symm
    _ = _ := sum_equiv e (fun q => mem_product.trans joinMemF.symm) (fun _ _ => rfl)

open Audit.A3019 Finset

theorem sumJoinF {n d : ℕ} (x : Fin n → Fin 1 → ℤ) (y : Fin n → Fin d → ℤ) :
    (∑ j, joinF (x j) (y j)) = joinF (∑ j, x j) (∑ j, y j) := by
  funext i
  cases i using Fin.cases <;> simp [joinF,Finset.sum_apply]

theorem ptsJoinF {n d : ℕ} {S : Fin n → Finset ℤ} {x : Fin n → Fin 1 → ℤ}
    {y : Fin n → Fin d → ℤ} (hx : x ∈ ptsF S 1) (hy : y ∈ ptsF S d) :
    (fun j => joinF (x j) (y j)) ∈ ptsF S (d+1) := by
  exact Fintype.mem_piFinset.mpr fun j =>
    joinMemF.mpr ⟨Fintype.mem_piFinset.mp hx j,Fintype.mem_piFinset.mp hy j⟩

theorem sumOutF {n d : ℕ} (S : Fin n → Finset ℤ) (g : (Fin (d+1) → ℤ) → ℝ) :
    (∑ z ∈ outF S (d+1), g z) = ∑ u ∈ outF S 1, ∑ v ∈ outF S d, g (joinF u v) := by
  let J := fun q : (Fin 1 → ℤ) × (Fin d → ℤ) => joinF q.1 q.2
  have bij : Function.Bijective J := joinEquivF
  have eq : outF S (d+1) = (outF S 1 ×ˢ outF S d).image J := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      choose q hq using (fun i => bij.2 (w i))
      let x := fun i => (q i).1
      let y := fun i => (q i).2
      have good (j) : x j ∈ boxF (S j) 1 ∧ y j ∈ boxF (S j) d := by
        apply joinMemF.mp
        change J (q j) ∈ boxF (S j) (d+1)
        rw [hq]
        exact Fintype.mem_piFinset.mp hw j
      have hx : x ∈ ptsF S 1 := Fintype.mem_piFinset.mpr fun j => (good j).1
      have hy : y ∈ ptsF S d := Fintype.mem_piFinset.mpr fun j => (good j).2
      refine mem_image.mpr ⟨(∑ j, x j,∑ j, y j),mem_product.mpr
        ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,?_⟩
      exact (sumJoinF x y).symm.trans (sum_congr rfl fun j _ => hq j)
    intro hz
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    change u ∈ outF S 1 at hu
    change v ∈ outF S d at hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,ptsJoinF hx hy,sumJoinF x y⟩
  rw [eq,sum_image bij.1.injOn,sum_product]


theorem majorF {n d : ℕ} {p : Fin n → ℝ} {S : Fin n → Finset ℤ}
    {f : Fin n → (Fin d → ℤ) → ℝ} {g : (Fin d → ℤ) → ℝ}
    (h : ∀ x ∈ ptsF S d, (∏ j, (f j (x j)) ^ (p j)) ≤ g (∑ j, x j)) :
    fburLhs n p S d f ≤ ∑ z ∈ outF S d, g z := by
  change (∑ z ∈ outF S d, valF p S f z) ≤ _
  refine sum_le_sum fun z hz => ?_
  obtain ⟨x,hx,eq⟩ := mem_image.mp hz
  let fiber := (ptsF S d).filter (fun x => ∑ j, x j = z)
  let score := fun x : Fin n → Fin d → ℤ => ∏ j, (f j (x j)) ^ (p j)
  have ne : fiber.Nonempty := ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
  rw [valF,maxOver,dite_eq_left ne]
  obtain ⟨y,hy,mx⟩ := mem_image.mp (max'_mem _ (ne.image score))
  obtain ⟨py,sy⟩ := mem_filter.mp hy
  exact (le_of_eq mx.symm).trans ((h y py).trans_eq (congrArg g sy))

theorem leValMaxF {α : Type} (s : Finset α) (score : α → ℝ) (x : α) (hx : x ∈ s) :
    score x ≤ maxOver s score := by
  have hn : s.Nonempty := ⟨x,hx⟩
  rw [maxOver,dite_eq_left hn]
  exact le_max' (s.image score) (score x) (mem_image_of_mem score hx)

theorem attainedF {n d : ℕ} (p : Fin n → ℝ) {S : Fin n → Finset ℤ}
    (f : Fin n → (Fin d → ℤ) → ℝ) {x : Fin n → Fin d → ℤ} (hx : x ∈ ptsF S d) :
    (∏ j, (f j (x j)) ^ (p j)) ≤ valF p S f (∑ j, x j) := by
  have mem : x ∈ (ptsF S d).filter (fun y => ∑ j, y j = ∑ j, x j) :=
    mem_filter.mpr ⟨hx,rfl⟩
  exact leValMaxF _ (fun y : Fin n → Fin d → ℤ => ∏ j, (f j (y j)) ^ (p j)) x mem


-- [REPAIR] PROOF_COMPLETION L374-L384: the supports are finite, so positive exponents and nonnegativity allow us to sum only over attainable output vectors. Peel off the first coordinate, keeping the other d coordinates together.
theorem liftF {n d : ℕ} {p : Fin n → ℝ} {S : Fin n → Finset ℤ}
    (h1 : FburHolds n p S 1) (hd : FburHolds n p S d) : FburHolds n p S (d+1) := by
  intro f nn supp
  let m (j : Fin n) (u : Fin 1 → ℤ) := ∑ v ∈ boxF (S j) d, f j (joinF u v)
  have mn (j u) : 0 ≤ m j u := sum_nonneg fun _ _ => nn j _
  have ms (j u) (h : ¬ ∀ i, u i ∈ S j) : m j u = 0 := by
    apply sum_eq_zero
    intro v _
    apply supp
    intro mem
    exact h (Fintype.mem_piFinset.mp (joinMemF.mp (Fintype.mem_piFinset.mpr mem)).1)
  have mass : fburRhs n p S (d+1) f = fburRhs n p S 1 m := by
    apply prod_congr rfl
    intro j _
    exact congrArg (fun r : ℝ => r ^ p j) (sumBoxF (S j) (f j))
  rw [mass]
  refine (h1 m mn ms).trans ?_
  change fburLhs n p S 1 m ≤ ∑ z ∈ outF S (d+1), valF p S f z
  rw [sumOutF]
  apply majorF
  intro x hx
  let w (j : Fin n) (v : Fin d → ℤ) := f j (joinF (x j) v)
  have ws (j v) (h : ¬ ∀ i, v i ∈ S j) : w j v = 0 := by
    apply supp
    intro mem
    exact h (Fintype.mem_piFinset.mp (joinMemF.mp (Fintype.mem_piFinset.mpr mem)).2)
  refine (hd w (fun j v => nn j _) ws).trans ?_
  apply majorF
  intro y hy
  have e := attainedF p f (ptsJoinF hx hy)
  rw [sumJoinF] at e
  exact e

-- [REPAIR] SAFE_GENERALIZATION L372-L376: we also cover the empty family n=0. Its sole attainable output is zero and the empty product is one, so both sides reduce to one.
theorem prove_claim_2 : Audit.A3019.claim_2 := by
  intro n p S _ _
  refine ⟨fun h => h 1 le_rfl,?_⟩
  intro h d hd
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ d _ ih => exact liftF h ih

end Sub.S10932
