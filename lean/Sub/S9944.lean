import Audit.A9826
import Audit.A9826s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9944

open Finset Audit.A9826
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
    Audit.A9826s2.admissible r F := by
  simp only [uniform,meetsFam,Finset.forall_mem_map,overlap,Audit.A9826s2.admissible]
  simp [level,Finset.subset_iff]

theorem transport (i j : Fin n) (F : Finset (Finset (Fin n))) :
    articleMove (toNat n i) (toNat n j) (F.map (asNat n)) =
    (Audit.A9826s2.stepFam i j F).map (asNat n) := by
  have eq (x : Finset (Fin n)) :
      (if toNat n i ∈ asNat n x ∧ toNat n j ∉ asNat n x then
        insert (toNat n j) ((asNat n x).erase (toNat n i)) else asNat n x) =
      asNat n (Audit.A9826s2.stepOne i j x) := by
    change (if toNat n i ∈ x.map (toNat n) ∧ toNat n j ∉ x.map (toNat n) then
      insert (toNat n j) ((x.map (toNat n)).erase (toNat n i)) else x.map (toNat n)) =
      (Audit.A9826s2.stepOne i j x).map (toNat n)
    simp only [Finset.mem_map',Audit.A9826s2.stepOne]
    split <;> simp only [Finset.map_insert,Finset.map_erase]
  unfold articleMove Audit.A9826s2.stepFam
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

theorem tri (X : Finset (Fin n)) :
    triangle n (asNat n X) = (Audit.A9826s2.triFam X).map (asNat n) := by
  rw [triangle,layers,Finset.filter_map,Finset.map_inj]
  apply Finset.filter_congr
  intro S _
  change 2 ≤ (S.map (toNat n) ∩ X.map (toNat n)).card ↔ _
  rw [← Finset.map_inter,Finset.card_map]

theorem eqK (F : Finset (Finset (Fin n))) :
    ofTypeK n (F.map (asNat n)) ↔ Audit.A9826s2.ofTypeK F := by
  rw [ofTypeK,layers,Audit.A9826s2.ofTypeK]
  constructor
  · rintro ⟨Y,hY,he⟩
    obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hY
    rw [tri,Finset.map_inj] at he
    exact ⟨X,(mem_powersetCard.mp hX).2,he⟩
  · rintro ⟨X,hX,h⟩
    exact ⟨asNat n X,Finset.mem_map.mpr ⟨X,mem_powersetCard.mpr ⟨subset_univ _,hX⟩,rfl⟩,
      by rw [tri,Finset.map_inj]; exact h⟩

theorem solution : Audit.A9826.claim_2 ↔ Audit.A9826s2.claim_1 := by
  constructor
  · intro h n hn F i j _ ha hs
    obtain ⟨u,m⟩ := (admitsFamily 3 F).mpr ha
    apply (eqK F).mp
    refine h n hn _ (inside i) _ (inside j) _ u m ?_
    rw [transport,eqK]
    exact hs
  · intro h n hn i hi j hj G u m hs
    by_cases e : i = j
    · rwa [e,sameMove] at hs
    rw [rangeEq] at hi hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨F,rfl⟩ := liftFam u
    rw [transport,eqK] at hs
    exact (eqK F).mpr (h n hn F a b (fun t => e (congrArg _ t)) ((admitsFamily _ F).mp ⟨u,m⟩) hs)

end Sub.S9944
