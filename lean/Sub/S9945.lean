import Audit.A9825
import Audit.A9825s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9945

open Finset Audit.A9825
open scoped Classical
variable {n : ℕ}

def toNat (n : ℕ) : Fin n ↪ ℕ := ⟨fun x => x.val + 1,fun _ _ h => Fin.ext (Nat.succ.inj h)⟩
def asNat (n : ℕ) := (Finset.mapEmbedding (toNat n)).toEmbedding

theorem rangeEq (n : ℕ) : initialN n = univ.map (toNat n) := by
  ext i
  simp only [initialN,mem_Icc,Finset.mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨⟨i-1,by omega⟩,show i-1+1=i by omega⟩
  · rintro ⟨x,rfl⟩
    change 1 ≤ x.val + 1 ∧ x.val + 1 ≤ n
    omega

def level (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k

theorem layers (n k : ℕ) : layer (initialN n) k = (level n k).map (asNat n) := by
  rw [rangeEq,layer,powersetCard_map]
  rfl

theorem uniform (k : ℕ) (A : Finset (Finset (Fin n))) :
    uniformFam n k (A.map (asNat n)) ↔ A ⊆ level n k := by
  rw [uniformFam,layers,Finset.map_subset_map]

theorem liftFam {k : ℕ} {A : Finset (Finset ℕ)} (h : uniformFam n k A) :
    ∃ B : Finset (Finset (Fin n)), A = B.map (asNat n) := by
  unfold uniformFam at h
  rw [layers] at h
  refine ⟨(level n k).filter fun x => asNat n x ∈ A, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (h hy)
    exact Finset.mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (mem_filter.mp hx).2

theorem overlap (x y : Finset (Fin n)) :
    ¬ Disjoint (asNat n x) (asNat n y) ↔ (x ∩ y).Nonempty := by
  change ¬ Disjoint (x.map (toNat n)) (y.map (toNat n)) ↔ _
  rw [Finset.disjoint_map,not_disjoint_iff]
  simp only [Finset.Nonempty,mem_inter]

theorem inside (x : Fin n) : toNat n x ∈ initialN n := by
  rw [rangeEq]
  exact Finset.mem_map.mpr ⟨x,mem_univ _,rfl⟩

theorem admitsFamily (r : ℕ) (F : Finset (Finset (Fin n))) :
    uniformFam n r (F.map (asNat n)) ∧ meetsFam (F.map (asNat n)) ↔
    Audit.A9825s1.admissible r F := by
  simp only [uniform,meetsFam,Finset.forall_mem_map,overlap,Audit.A9825s1.admissible]
  simp [level,Finset.subset_iff]

theorem transport (i j : Fin n) (F : Finset (Finset (Fin n))) :
    articleMove (toNat n i) (toNat n j) (F.map (asNat n)) =
    (Audit.A9825s1.stepFam i j F).map (asNat n) := by
  have eq (x : Finset (Fin n)) :
      (if toNat n i ∈ asNat n x ∧ toNat n j ∉ asNat n x then
        insert (toNat n j) ((asNat n x).erase (toNat n i)) else asNat n x) =
      asNat n (Audit.A9825s1.stepOne i j x) := by
    change (if toNat n i ∈ x.map (toNat n) ∧ toNat n j ∉ x.map (toNat n) then
      insert (toNat n j) ((x.map (toNat n)).erase (toNat n i)) else x.map (toNat n)) =
      (Audit.A9825s1.stepOne i j x).map (toNat n)
    simp only [Finset.mem_map',Audit.A9825s1.stepOne]
    split <;> simp only [Finset.map_insert,Finset.map_erase]
  unfold articleMove Audit.A9825s1.stepFam
  rw [Finset.map_eq_image _ (F.image _)]
  conv_lhs => arg 2; rw [Finset.map_eq_image]
  rw [Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp only [Function.comp_apply,eq,Finset.mem_map']
  split <;> rfl

theorem sameMove (i : ℕ) (F : Finset (Finset ℕ)) : articleMove i i F = F := by
  unfold articleMove
  simp

theorem hmEq (r : ℕ) (X : Finset (Fin n)) (z : Fin n) :
    hilton n r (toNat n z) (asNat n X) = (Audit.A9825s1.hm r X z).map (asNat n) := by
  rw [hilton,fullStar,Audit.A9825s1.hm,Finset.map_insert,layers,Finset.filter_filter,Finset.filter_map]
  congr 1
  rw [Finset.map_inj]
  apply Finset.filter_congr
  intro S _
  change (toNat n z ∈ S.map (toNat n) ∧ ¬ Disjoint (asNat n S) (asNat n X)) ↔ _
  rw [Finset.mem_map',overlap]

theorem eqH (r : ℕ) (F : Finset (Finset (Fin n))) :
    ofTypeH n r (F.map (asNat n)) ↔ Audit.A9825s1.ofTypeH r F := by
  rw [ofTypeH,layers,Audit.A9825s1.ofTypeH]
  constructor
  · rintro ⟨y,hy,Y,hY,hz,he⟩
    rw [rangeEq] at hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hY
    rw [hmEq,Finset.map_inj] at he
    change toNat n z ∉ X.map (toNat n) at hz
    rw [Finset.mem_map'] at hz
    exact ⟨X,z,(mem_powersetCard.mp hX).2,hz,he⟩
  · rintro ⟨X,z,hX,hz,h⟩
    refine ⟨_,inside z,asNat n X,Finset.mem_map.mpr ⟨X,mem_powersetCard.mpr ⟨subset_univ _,hX⟩,rfl⟩,?_,?_⟩
    · change toNat n z ∉ X.map (toNat n)
      rwa [Finset.mem_map']
    · rw [hmEq,Finset.map_inj]
      exact h

theorem solution : Audit.A9825.claim_1 ↔ Audit.A9825s1.claim_1 := by
  constructor
  · intro h n r hr hn F i j _ ha hs
    obtain ⟨u,m⟩ := (admitsFamily r F).mpr ha
    apply (eqH r F).mp
    refine h n r hr hn _ (inside i) _ (inside j) _ u m ?_
    rw [transport,eqH]
    exact hs
  · intro h n r hr hn i hi j hj G u m hs
    by_cases e : i = j
    · rwa [e,sameMove] at hs
    rw [rangeEq] at hi hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨F,rfl⟩ := liftFam u
    rw [transport,eqH] at hs
    exact (eqH _ F).mpr (h n r hr hn F a b (fun t => e (congrArg _ t)) ((admitsFamily _ F).mp ⟨u,m⟩) hs)

end Sub.S9945
