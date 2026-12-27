import Audit.A9810
import Audit.A9810s1
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10001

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


open Audit.A9810s1
variable {t : ℕ}

def atPos {X : Type} (t : ℕ) (f : ℕ → X) (i : Fin t) := f (toNat t i)

theorem atPosOnto {X : Type} [Inhabited X] (f : Fin t → X) :
    ∃ g : ℕ → X, atPos t g = f := by
  refine ⟨Function.extend (toNat t) f (fun _ => default),?_⟩
  funext i
  exact (toNat t).injective.extend_apply _ _ _

theorem onIndices {P : ℕ → Prop} :
    (∀ i ∈ Icc 1 t, P i) ↔ ∀ i : Fin t, P (toNat t i) := by
  rw [show Icc 1 t = univ.map (toNat t) from rangeEq t]
  simp only [Finset.forall_mem_map,mem_univ,true_implies]

theorem atPosOrdered (k : ℕ → ℕ) : sizes t k ↔ Antitone (atPos t k) := by
  simp only [sizes,onIndices]
  constructor
  · intro h x y hxy
    exact h x y (Nat.succ_le_succ hxy)
  · intro h x y hxy
    exact h (show x ≤ y from Nat.le_of_succ_le_succ hxy)

def liftMany (t : ℕ) {n : ℕ} (F : ℕ → Finset (Finset (Fin n))) :=
  fun i : Fin t => (atPos t F i).map (asNat n)

theorem liftAll {k : Fin t → ℕ} (A : Fin t → Finset (Finset ℕ))
    (hu : ∀ i, uniformFam n (k i) (A i)) :
    ∃ F : ℕ → Finset (Finset (Fin n)), liftMany t F = A := by
  choose B hB using (fun i => liftFam (hu i))
  obtain ⟨F,rfl⟩ := atPosOnto B
  exact ⟨F, funext fun i => (hB i).symm⟩

theorem overlapCount (a b : Finset (Fin n)) :
    (asNat n a ∩ asNat n b).card = (a ∩ b).card := by
  change (a.map (toNat n) ∩ b.map (toNat n)).card = _
  rw [← Finset.map_inter,Finset.card_map]

theorem levelUniform (k : ℕ) (A : Finset (Finset (Fin n))) :
    uniformFam n k (A.map (asNat n)) ↔ ∀ a ∈ A, a.card = k := by
  rw [uniform]
  exact ⟨fun h a ha => (mem_powersetCard.mp (h ha)).2,
    fun h a ha => mem_powersetCard.mpr ⟨Finset.subset_univ _,h a ha⟩⟩

theorem crossTransport (k : ℕ → ℕ) (F : ℕ → Finset (Finset (Fin n))) (q : ℕ) :
    qMulti5 n q (atPos t k) (liftMany t F) ↔ crossData t q k F := by
  simp only [crossData,onIndices,liftMany,qMulti5,qCross5,levelUniform,
    Finset.map_nonempty,Finset.forall_mem_map,overlapCount,ne_eq,EmbeddingLike.apply_eq_iff_eq,
    atPos,forall_and]
  tauto

theorem oneTransport (k : Fin t → ℕ) (A : Fin t → Finset (Finset ℕ)) :
    qMulti5 n 1 k A ↔ multi5 n k A ∧ ∀ i, (A i).Nonempty := by
  have one (a b : Finset ℕ) : 1 ≤ (a ∩ b).card ↔ ¬ Disjoint a b := by
    change 0 < (a ∩ b).card ↔ _
    rw [Finset.card_pos,not_disjoint_iff]
    simp only [Finset.Nonempty,Finset.mem_inter]
  simp only [qMulti5,multi5,qCross5,crossX,one]
  tauto

theorem sumAll {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Icc 1 t, f i = ∑ i : Fin t, f (toNat t i) := by
  rw [show Icc 1 t = univ.map (toNat t) from rangeEq t,Finset.sum_map]

theorem sumAfter {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Icc 2 (t+2), f i =
    ∑ i ∈ univ.erase (0 : Fin (t+2)), f (toNat (t+2) i) := by
  have he : Icc 2 (t+2) = (Icc 1 (t+2)).erase 1 := by
    ext x
    simp only [mem_erase,mem_Icc]
    omega
  rw [he,show Icc 1 (t+2) = univ.map (toNat (t+2)) from rangeEq (t+2)]
  rw [← Finset.sum_map,Finset.map_erase]
  rfl

theorem forbidBound (m k q : ℕ) (hm : m ≤ n) (hq : q ≤ k) :
    qForbid5 n m k q ≤ n.choose k := by
  have hv := Nat.add_choose_eq m (n-m) k
  rw [Nat.add_sub_of_le hm,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  rw [hv,qForbid5]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => Nat.zero_le _)

theorem sumSize (F : ℕ → Finset (Finset (Fin n))) (r : ℕ) :
    (∑ i, (liftMany t F i).card) ≤ r ↔
      ∑ i ∈ Icc 1 t, ((F i).card : ℤ) ≤ (r : ℤ) := by
  rw [sumAll]
  simp only [liftMany,atPos,Finset.card_map]
  norm_cast

theorem firstEq (k : ℕ → ℕ) :
    ((max (firstBound5 n (atPos (t+2) k)) (manyStar5 n (atPos (t+2) k)) : ℕ) : ℤ) =
      max (C n (k 1) - C (n-k (t+2)) (k 1) +
        ∑ i ∈ Icc 2 (t+2), C (n-k (t+2)) (k i-k (t+2)))
        (∑ i ∈ Icc 1 (t+2), C (n-1) (k i-1)) := by
  have hle := Nat.choose_le_choose (k 1) (Nat.sub_le n (k (t+2)))
  rw [sumAfter,sumAll]
  unfold firstBound5 manyStar5 low5 C
  simp only [Nat.cast_max,Nat.cast_add,Nat.cast_sum,atPos, show toNat (t+2) 0 = 1 from rfl,
    show toNat (t+2) (Fin.last (t+1)) = t+2 from rfl]
  rw [Nat.cast_sub hle]
  
theorem boundSame (k q : ℕ) (hk : k ≤ n) (hq : q ≤ k) (ht : 2 ≤ t) :
    ((max (n.choose k - qForbid5 n k k q + (t-1)) (t*(n-q).choose (k-q)) : ℕ) : ℤ) =
      max (C n k - (∑ i ∈ range q, C k i * C (n-k) (k-i)) + t - 1)
        ((t : ℤ) * C (n-q) (k-q)) := by
  rw [Nat.cast_max,Nat.cast_add,Nat.cast_sub (forbidBound k k q hk hq),
    Nat.cast_sub (show 1 ≤ t by omega),Nat.cast_one,Nat.cast_mul]
  simp only [C,qForbid5,Nat.cast_sum,Nat.cast_mul,add_sub_assoc]

theorem qBoundSame (k : ℕ → ℕ) (q : ℕ) (hk : k (t+2) ≤ n) (hq : q ≤ k 1) :
    ((max (qFirst5 n q (atPos (t+2) k)) (qStars5 n q (atPos (t+2) k)) : ℕ) : ℤ) =
      max (C n (k 1) - (∑ i ∈ range q, C (k (t+2)) i * C (n-k (t+2)) (k 1-i)) +
        ∑ i ∈ Icc 2 (t+2), C (n-k (t+2)) (k i-k (t+2)))
        (∑ i ∈ Icc 1 (t+2), C (n-q) (k i-q)) := by
  rw [sumAfter,sumAll]
  unfold qFirst5 qStars5 low5
  simp only [Nat.cast_max,Nat.cast_add,Nat.cast_sum,atPos, show toNat (t+2) 0 = 1 from rfl,
    show toNat (t+2) (Fin.last (t+1)) = t+2 from rfl]
  rw [Nat.cast_sub (forbidBound (k (t+2)) (k 1) q hk hq)]
  simp only [C,qForbid5,Nat.cast_sum,Nat.cast_mul]

theorem lowerSize (k : ℕ → ℕ) (hk : sizes (t+2) k) :
    k (t+2) ≤ k 2 ∧ k 2 ≤ k 1 := by
  constructor
  · exact hk 2 (mem_Icc.mpr (by omega)) (t+2) (mem_Icc.mpr (by omega)) (by omega)
  · exact hk 1 (mem_Icc.mpr (by omega)) 2 (mem_Icc.mpr (by omega)) (by omega)

theorem positiveAll (k : ℕ → ℕ) (hk : sizes (t+2) k) (hp : 0 < k (t+2)) :
    ∀ i, 0 < atPos (t+2) k i := by
  intro i
  exact lt_of_lt_of_le hp
    (hk (toNat (t+2) i) (mem_Icc.mpr (by change 1 ≤ i.val+1 ∧ i.val+1 ≤ t+2; omega))
      (t+2) (mem_Icc.mpr (by omega)) (by change i.val+1 ≤ t+2; omega))

theorem same43 : problem43 ↔ p43 := by
  constructor
  · intro h n s
    suffices full : ∀ t k (F : ℕ → Finset (Finset (Fin n))), sizes (t+2) k →
        0 < k (t+2) → k 1 + k 2 ≤ n → crossData (t+2) 1 k F →
        (∑ i ∈ Icc 1 (t+2), ((F i).card : ℤ)) ≤
        max (C n (k 1) - C (n-k (t+2)) (k 1) +
          ∑ i ∈ Icc 2 (t+2), C (n-k (t+2)) (k i-k (t+2)))
          (∑ i ∈ Icc 1 (t+2), C (n-1) (k i-1)) by
      intro k F hs
      obtain ⟨t,rfl⟩ : ∃ t, s = t+2 := ⟨s-2,by omega⟩
      exact full t k F
    intro t k F ho hp hsum hd
    obtain ⟨hm,hn⟩ := (oneTransport _ _).mp ((crossTransport _ _ _).mpr hd)
    have hb := h n t (atPos (t+2) k) ((atPosOrdered k).mp ho) (positiveAll k ho hp)
      hsum (liftMany (t+2) F) hm hn
    rwa [sumSize,firstEq k] at hb
  · intro h n t K hK hp hsum A hA hne
    obtain ⟨k,rfl⟩ := atPosOnto K
    obtain ⟨F,rfl⟩ := liftAll A hA.1
    have hd := (crossTransport k F 1).mp ((oneTransport _ _).mpr ⟨hA,hne⟩)
    have ho := (atPosOrdered k).mpr hK
    have hl : 0 < k (t+2) := hp (Fin.last (t+1))
    change k 1 + k 2 ≤ n at hsum
    rw [sumSize,firstEq k]
    exact h n (t+2) k F (by omega) ho hl hsum hd

theorem same44 : problem44 ↔ p44 := by
  constructor
  · intro h n t k q F ht hq hqk hsum hd
    have hA : qMulti5 n q (fun _ => k) (liftMany t F) :=
      (crossTransport (fun _ => k) F q).mpr hd
    have hb := h n k q t hq hqk (by omega) ht _ hA
    rw [sumSize,boundSame k q (by omega) (by omega) ht] at hb
    exact hb
  · intro h n k q t hq hqk hsum ht A hA
    obtain ⟨F,rfl⟩ := liftAll A hA.1
    have hd : crossData t q (fun _ => k) F := (crossTransport (fun _ => k) F q).mp hA
    rw [sumSize,boundSame k q (by omega) (by omega) ht]
    exact h n t k q F ht hq hqk (by omega) hd

theorem same45 : problem45 ↔ p45 := by
  constructor
  · intro h n s q k F hs ho hq hk hsum hd
    obtain ⟨t,rfl⟩ : ∃ t, s = t+2 := ⟨s-2,by omega⟩
    obtain ⟨hl,hm⟩ := lowerSize k ho
    have hb := h n t q (atPos (t+2) k) ((atPosOrdered k).mp ho) hq hk
      (show k 1 + k 2 < n+q by omega) _ ((crossTransport k F q).mpr hd)
    rw [sumSize,qBoundSame k q (by omega) (by omega)] at hb
    exact hb
  · intro h n t q K ho hq hk hsum A hA
    obtain ⟨k,rfl⟩ := atPosOnto K
    obtain ⟨F,rfl⟩ := liftAll A hA.1
    have hd := (crossTransport k F q).mp hA
    have hs := (atPosOrdered k).mpr ho
    obtain ⟨hl,hm⟩ := lowerSize k hs
    change q < k (t+2) at hk
    change k 1 + k 2 < n+q at hsum
    rw [sumSize,qBoundSame k q (by omega) (by omega)]
    exact h n (t+2) q k F (by omega) hs hq hk (by omega) hd

theorem solution : Audit.A9810.claim_1 ↔ Audit.A9810s1.claim_1 := by
  constructor
  · intro h h45
    obtain ⟨a,b⟩ := h (same45.mpr h45)
    exact ⟨same44.mp a, same43.mp b⟩
  · intro h h45
    obtain ⟨a,b⟩ := h (same45.mp h45)
    exact ⟨same44.mpr a, same43.mpr b⟩

end Sub.S10001
