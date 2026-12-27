import Audit.A9810
import Audit.A9810s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9943

open Finset Audit.A9810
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

theorem cross (A B : Finset (Finset (Fin n))) :
    crossX (A.map (asNat n)) (B.map (asNat n)) ↔
    ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).Nonempty := by
  simp only [crossX,Finset.forall_mem_map,overlap]

theorem avoid (k : ℕ) (B : Finset (Finset (Fin n))) :
    disjointFamily5 n k (B.map (asNat n)) =
    (Audit.A9810s2.disjointLayer k B).map (asNat n) := by
  rw [disjointFamily5,layers,Finset.filter_map]
  rw [Finset.map_inj]
  apply Finset.filter_congr
  intro a _
  change (∃ b ∈ B.map (asNat n), Disjoint (asNat n a) b) ↔ ∃ b ∈ B, Disjoint a b
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨b,hb,(Finset.disjoint_map (f := toNat n)).mp h⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨asNat n b,Finset.mem_map.mpr ⟨_,hb,rfl⟩,(Finset.disjoint_map (f := toNat n)).mpr h⟩

theorem meets (k : ℕ) (R : Finset (Fin n)) :
    meetsBlock5 n k (asNat n R) =
    ((level n k).filter fun a => (a ∩ R).Nonempty).map (asNat n) := by
  rw [meetsBlock5,layers,Finset.filter_map]
  rw [Finset.map_inj]
  apply Finset.filter_congr
  intro x _
  exact overlap x R

theorem contains (l : ℕ) (R : Finset (Fin n)) :
    (layer (initialN n) l).filter (asNat n R ⊆ ·) =
      ((level n l).filter (R ⊆ ·)).map (asNat n) := by
  rw [layers,Finset.filter_map]
  rw [Finset.map_inj]
  apply Finset.filter_congr
  intro x _
  exact Finset.map_subset_map

theorem solution : Audit.A9810.claim_2 ↔ Audit.A9810s2.claim_1 := by
  constructor
  · intro h n k l r A B hk h1 hr hn ha hb hc hA hB
    obtain ⟨hd,he,R,hR,hU,hV⟩ := h n k l r hk hn h1 hr _ _
      ((uniform k A).mpr ha) ((uniform l B).mpr hb) ((cross A B).mpr hc)
      (by rwa [Finset.card_map]) (by rwa [Finset.card_map])
    rw [layers] at hR
    obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hR
    rw [avoid,Finset.card_map] at hd
    rw [layers,avoid,← Finset.map_sdiff,Finset.map_inj] at he
    rw [meets,Finset.map_inj] at hU
    rw [contains,Finset.map_inj] at hV
    exact ⟨hd,X,hX,hV,he,hU⟩
  · intro h n k l r hk hn h1 hr F G hf hg hc hF hG
    obtain ⟨A,rfl⟩ := liftFam hf
    obtain ⟨B,rfl⟩ := liftFam hg
    rw [Finset.card_map] at hF hG
    obtain ⟨hd,R,hR,hV,he,hU⟩ := h n k l r A B hk h1 hr hn
      ((uniform k A).mp hf) ((uniform l B).mp hg) ((cross A B).mp hc) hF hG
    rw [avoid,Finset.card_map,layers,← Finset.map_sdiff,Finset.map_inj]
    refine ⟨hd,he,asNat n R,?_,?_,?_⟩
    · rw [layers]
      exact Finset.mem_map.mpr ⟨R,hR,rfl⟩
    · rw [meets,Finset.map_inj]
      exact hU
    · rw [contains,Finset.map_inj]
      exact hV

end Sub.S9943
