import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

namespace Audit.A2546

open Finset
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def Partition {d q : ℕ} (S : Set (E d)) (P : Fin q → Set (E d)) :=
  S = ⋃ i, P i ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ ∀ i, Metric.diam (P i) < 1
def Enough (d q : ℕ) := ∀ S : Set (E d), Metric.diam S = 1 → ∃ P : Fin q → Set (E d), Partition S P
def claim_1 : Prop := ∀ d : ℕ, 0 < d → ∀ S : Set (E d), Metric.diam S = 1 →
  ∃ P : Fin (d+1) → Set (E d), Partition S P ∧ ∀ i, IsClosed (P i)
theorem refute_claim_1 : ¬ claim_1 := by
  intro H
  have hh : (0:ℝ) < 1/2 := by norm_num
  let S := Metric.ball (0 : E 1) (1/2)
  have hd : Metric.diam S = 1 := by
    rw [Metric.diam_ball_eq _ hh.le]
    norm_num
  obtain ⟨P,hp,hc⟩ := H 1 (by decide) S hd
  have closed : IsClosed S := hp.1.symm ▸ isClosed_iUnion_of_finite hc
  have eq := closed.closure_eq
  unfold S at eq
  rw [closure_ball _ (ne_of_gt hh)] at eq
  obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E 1)) (r := 1/2) |>.mpr hh.le
  have a : x ∈ Metric.closedBall (0 : E 1) (1/2) := Metric.sphere_subset_closedBall hx
  rw [eq] at a
  exact (ne_of_lt (Metric.mem_ball.mp a)) (Metric.mem_sphere.mp hx)

abbrev Block := Finset ℕ
def Fam (n k : ℕ) (K : Finset Block) := ∀ A ∈ K, A ⊆ range n ∧ A.card = k
def Larman (rel : ℕ → ℕ → Prop) := ∀ n k t : ℕ, 0 < n → ∀ K, Fam n k K →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → rel t (A ∩ B).card) →
  ∃ f : Block → Fin n, ∀ A ∈ K, ∀ B ∈ K, A ≠ B → f A = f B → rel (t+1) (A ∩ B).card
def claim_2 : Prop := Larman Eq
def larmanLower : Prop := Larman LE.le
def claim_3 : Prop := ∃ N : ℕ, ∀ d, N ≤ d → ∀ q, Enough d q →
  (1.2 : ℝ) ^ Real.sqrt (d : ℝ) ≤ q
def avoid (n : ℕ) (K : Finset Block) :=
  Fam n (n/2) K ∧ ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≠ n/4
def claim_4 : Prop := ∀ k : ℕ, IsPrimePow k → ∀ n, n = 4*k → ∀ K, avoid n K →
  K.card ≤ 2 * Nat.choose (n-1) (n/4-1)
def claim_5 : Prop := ∀ n : ℕ, 0 < n → 4 ∣ n → ∀ K, avoid n K →
  (K.card : ℝ) ≤ (1.99 : ℝ)^n
def claim_6 : Prop := ∀ d : ℕ, 0 < d → ∀ q, Enough d q → d+1 ≤ q
def claim_7 : Prop := ∀ d : ℕ, 0 < d → ∀ q : ℕ, ∀ f : E d → Fin q,
  (∀ x y, dist x y = 1 → f x ≠ f y) → (1.2 : ℝ)^d ≤ q

def side (k : ℕ) (A : Block) := A ⊆ range (4*k) ∧ A.card = 2*k
def rep (k : ℕ) (A : Block) := side k A ∧ 4*k-1 ∈ A
def cut (k : ℕ) (A : Block) : Finset Block :=
  (A ×ˢ (range (4*k) \ A)).image (fun p => {p.1,p.2})
def claim_8 : Prop := ∀ k : ℕ, IsPrimePow k → ∀ A, side k A →
  let m := 4*k
  cut k A ⊆ (range m).powersetCard 2 ∧ (cut k A).card = m^2/4 ∧
  ((range m).powersetCard 2).card = m*(m-1)/2
theorem prove_claim_8 : claim_8 := by
  intro k _ A h
  dsimp
  have sep : ∀ i ∈ A, ∀ j ∈ range (4*k) \ A, i ≠ j := by
    intro i u j v e
    exact (mem_sdiff.mp v).2 (e ▸ u)
  refine ⟨?_,?_,by rw [card_powersetCard,card_range,Nat.choose_two_right]⟩
  · intro e m
    obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp m
    obtain ⟨u,v⟩ := mem_product.mp p
    have ne := sep i u j v
    rw [mem_powersetCard]
    refine ⟨?_,by simp [ne]⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact h.1 u
    · exact (mem_sdiff.mp v).1
  · unfold cut
    rw [card_image_of_injOn,card_product,card_sdiff_of_subset h.1,card_range,h.2]
    · rw [show 4*k - 2*k = 2*k by omega]
      rw [show (4*k)^2 = 2*k*(2*k)*4 by ring, Nat.mul_div_cancel _ (by decide)]
    · rintro ⟨i,j⟩ u ⟨l,r⟩ v e
      obtain ⟨a,b⟩ := mem_product.mp u
      obtain ⟨c,d⟩ := mem_product.mp v
      change ({i,j} : Block) = {l,r} at e
      have hi : i ∈ ({l,r} : Block) := e ▸ mem_insert_self i _
      have hj : j ∈ ({l,r} : Block) := e ▸ (by simp : j ∈ ({i,j} : Block))
      simp [sep i a r d] at hi
      simp [Ne.symm (sep l c j b)] at hj
      exact Prod.ext hi hj

def overlap (k : ℕ) (A C : Block) :=
  (A ∩ C).card^2 + (2*k - (A ∩ C).card)^2
def sqDist (k : ℕ) (A C : Block) := 2*((4*k)^2/4 - overlap k A C)
theorem lowerOverlap : ∀ k : ℕ, IsPrimePow k → ∀ A C, side k A → side k C →
  2*k^2 ≤ overlap k A C ∧ (overlap k A C = 2*k^2 ↔ (A ∩ C).card = k) := by
  intro k _ A C h _
  have u := card_le_card (inter_subset_left (s₁ := A) (s₂ := C))
  rw [h.2] at u
  unfold overlap
  have e : 2*k - (A ∩ C).card + (A ∩ C).card = 2*k := Nat.sub_add_cancel u
  generalize (A ∩ C).card = r at *
  constructor
  · nlinarith [sq_nonneg ((r:ℤ) - ↑(2*k-r:ℕ)), congrArg (fun z : ℕ => z^2) e]
  · constructor
    · intro p
      by_contra bad
      have w : r ≠ 2*k-r := by omega
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (show (r:ℤ) ≠ ↑(2*k-r:ℕ) by omega)),
        congrArg (fun z : ℕ => z^2) e]
    · intro p
      rw [p, show 2*k-k=k by omega]
      ring

theorem cutTest {k : ℕ} {A : Block} {x y : ℕ} (hx : x ∈ range (4*k)) (hy : y ∈ range (4*k)) :
    ({x,y} : Block) ∈ cut k A ↔ (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,p,w⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_product.mp p
    have n := (mem_sdiff.mp b).2
    change ({i,j} : Block) = {x,y} at w
    have hi : i ∈ ({x,y} : Block) := w ▸ mem_insert_self i _
    have hj : j ∈ ({x,y} : Block) := w ▸ (by simp : j ∈ ({i,j} : Block))
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> tauto
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,mem_sdiff.mpr ⟨hy,b⟩⟩,rfl⟩
    · exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨a,mem_sdiff.mpr ⟨hx,b⟩⟩,by simp [pair_comm]⟩

theorem overlapCount {k : ℕ} {A C : Block} (h : side k A) (g : side k C) :
    (cut k A ∩ cut k C).card = overlap k A C := by
  let U := range (4*k)
  let D := (A ×ˢ (U \ A)).filter (fun p => ({p.1,p.2} : Block) ∈ cut k C)
  let L := (A ∩ C) ×ˢ (U \ (A ∪ C))
  let M := (A \ C) ×ˢ (C \ A)
  have split : D = L ∪ M := by
    ext ⟨x,y⟩
    unfold D L M
    simp only [mem_filter,mem_product,mem_sdiff,mem_inter,mem_union]
    by_cases a : x ∈ A
    · by_cases u : y ∈ U
      · rw [cutTest (h.1 a) u]
        tauto
      · have m : y ∉ C := fun hc => u (g.1 hc)
        tauto
    · tauto
  have dis : Disjoint L M := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ l m
    exact (mem_sdiff.mp (mem_product.mp m).1).2 (mem_inter.mp (mem_product.mp l).1).2
  have cardD : D.card = (cut k A ∩ cut k C).card := by
    apply card_bij (fun p _ => ({p.1,p.2} : Block))
    · intro p hp
      exact mem_inter.mpr ⟨mem_image.mpr ⟨p,(mem_filter.mp hp).1,rfl⟩,(mem_filter.mp hp).2⟩
    · rintro ⟨x,y⟩ hx ⟨s,t⟩ hs e
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hx).1
      obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hs).1
      change ({x,y} : Block) = {s,t} at e
      have ni : x ≠ t := fun w => (mem_sdiff.mp v).2 (w ▸ a)
      have nj : y ≠ s := fun w => (mem_sdiff.mp b).2 (w.symm ▸ u)
      have hi : x ∈ ({s,t} : Block) := e ▸ mem_insert_self x _
      have hj : y ∈ ({s,t} : Block) := e ▸ (by simp : y ∈ ({x,y} : Block))
      simp [ni] at hi
      simp [nj] at hj
      exact Prod.ext hi hj
    · intro s hs
      obtain ⟨l,r⟩ := mem_inter.mp hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp l
      exact ⟨p,mem_filter.mpr ⟨hp,r⟩,rfl⟩
  have left : (U \ (A ∪ C)).card = (A ∩ C).card := by
    unfold U
    rw [card_sdiff_of_subset (union_subset h.1 g.1),card_range]
    have q := card_inter_add_card_union A C
    rw [h.2,g.2] at q
    omega
  have diff (B E : Block) (w : side k B) : (B \ E).card = 2*k - (B ∩ E).card := by
    have t := card_sdiff_add_card_inter B E
    rw [w.2] at t
    omega
  rw [← cardD,split,card_union_of_disjoint dis]
  unfold L M overlap
  rw [card_product,card_product,left,diff A C h,diff C A g,inter_comm C A,sq,sq]

def distCuts (k : ℕ) (A C : Block) :=
  (cut k A \ cut k C).card + (cut k C \ cut k A).card
theorem distCutsEq {k : ℕ} (hk : IsPrimePow k) {A C : Block} (a : side k A) (c : side k C) :
    distCuts k A C = sqDist k A C := by
  have ac := card_sdiff_add_card_inter (cut k A) (cut k C)
  have ca := card_sdiff_add_card_inter (cut k C) (cut k A)
  rw [inter_comm] at ca
  rw [overlapCount a c,(prove_claim_8 k hk A a).2.1] at ac
  rw [overlapCount a c,(prove_claim_8 k hk C c).2.1] at ca
  unfold distCuts sqDist
  omega
def claim_9 : Prop := ∀ k : ℕ, IsPrimePow k → ∀ A C, side k A → side k C →
  2*k^2 ≤ (cut k A ∩ cut k C).card ∧ ((cut k A ∩ cut k C).card = 2*k^2 ↔ (A ∩ C).card = k)
theorem prove_claim_9 : claim_9 := by
  intro k hk A C ha hc
  rw [overlapCount ha hc]
  exact lowerOverlap k hk A C ha hc

def claim_10 : Prop := ∀ k : ℕ, IsPrimePow k → ∀ H : Finset Block, (∀ A ∈ H, rep k A) →
  2 * Nat.choose (4*k-1) (4*k/4-1) < H.card →
  ∃ A ∈ H, ∃ C ∈ H, A ≠ C ∧ ∀ U V, rep k U → rep k V → U ≠ V →
    distCuts k A C ≤ distCuts k U V
def claim_11 : Prop := ∀ k : ℕ, IsPrimePow k → ∀ q : ℕ, ∀ f : Block → Fin q,
  (∀ A C, rep k A → rep k C → A ≠ C → f A = f C → (cut k A ∩ cut k C).card ≠ 2*k^2) →
  Nat.choose (4*k) (4*k/2) ≤ 4 * Nat.choose (4*k-1) (4*k/4-1) * q
def claim_12 : Prop := ∃ D : ℕ, ∀ k : ℕ, IsPrimePow k →
  let m := 4*k
  let d := Nat.choose m 2 - 1
  D ≤ d → (1.203 : ℝ)^Real.sqrt (d : ℝ) <
    ((1:ℝ)/2 * Nat.choose m (m/2)) / (2 * (Nat.choose (m-1) (m/4-1) : ℝ))
def claim_13 : Prop := ¬ Enough 1325 (1325+1) ∧
  ∀ d : ℕ, 2014 < d → ¬ Enough d (d+1)

def fillPair (S : Block) := insert 35 (insert 34 S)
def pool : Finset Block := ((range 34).powersetCard 16).image fillPair
def residue (A : Block) := (∑ i ∈ A, i) % 36
theorem poolInfo {A : Block} (u : A ∈ pool) : rep 9 A ∧ 34 ∈ A := by
  obtain ⟨S,m,rfl⟩ := mem_image.mp u
  obtain ⟨a,b⟩ := mem_powersetCard.mp m
  have n : 34 ∉ S := fun h => by have := mem_range.mp (a h); omega
  have p : 35 ∉ S := fun h => by have := mem_range.mp (a h); omega
  refine ⟨⟨⟨?_,by simp [fillPair,n,p,b]⟩,by norm_num [fillPair]⟩,by simp [fillPair]⟩
  intro i hi
  simp only [fillPair,mem_insert] at hi
  rcases hi with rfl|rfl|h
  · decide
  · decide
  · have := mem_range.mp (a h)
    rw [mem_range]; omega

theorem largePool : 36 * (2 * Nat.choose 35 8) < pool.card := by
  unfold pool
  rw [card_image_of_injOn, card_powersetCard, card_range]
  · rw [Nat.choose_eq_factorial_div_factorial (show 8 ≤ 35 by decide),
        Nat.choose_eq_factorial_div_factorial (show 16 ≤ 34 by decide)]
    decide
  · intro A a B b eq
    have sa := (mem_powersetCard.mp a).1
    have sb := (mem_powersetCard.mp b).1
    have undo : ∀ S : Block, S ⊆ range 34 → (fillPair S ∩ range 34) = S := by
      intro S h
      ext n
      simp only [mem_inter,fillPair,mem_insert]
      constructor
      · rintro ⟨e|e|v,m⟩
        · subst n; exact (by decide : 35 ∉ range 34) m |>.elim
        · subst n; exact (by decide : 34 ∉ range 34) m |>.elim
        · exact v
      · exact fun v => ⟨Or.inr (Or.inr v),h v⟩
    exact (undo A sa).symm.trans ((congrArg (fun s : Block => s ∩ range 34) eq).trans (undo B sb))

theorem largeClass (P : Finset Block) (big : 36 * (2 * Nat.choose 35 8) < P.card) : ∃ j ∈ range 36, 2 * Nat.choose 35 8 <
    (P.filter (fun A => residue A = j)).card := by
  by_contra h
  have le : ∀ j ∈ range 36, (P.filter (fun A => residue A = j)).card ≤ 2 * Nat.choose 35 8 :=
    fun j m => Nat.le_of_not_gt (fun x => h ⟨j,m,x⟩)
  have val : ∀ A ∈ P, residue A ∈ range 36 := by
    intro A _
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have e := sum_fiberwise_of_maps_to val (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  have ll := Finset.sum_le_sum le
  rw [e,sum_const,card_range,smul_eq_mul] at ll
  exact (not_le.mpr big) ll

theorem separated {A C : Block} (a : A ∈ pool) (c : C ∈ pool)
    (ne : A ≠ C) (same : residue A = residue C) :
    2 ≤ (A ∩ C).card ∧ (A ∩ C).card ≤ 16 := by
  obtain ⟨⟨⟨sa,ca⟩,ma⟩,xa⟩ := poolInfo a
  obtain ⟨⟨⟨sc,cc⟩,mc⟩,xc⟩ := poolInfo c
  change 35 ∈ A at ma
  change 35 ∈ C at mc
  constructor
  · have sub : ({34,35} : Block) ⊆ A ∩ C := by
      intro x mem
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl
      · exact mem_inter.mpr ⟨xa,xc⟩
      · exact mem_inter.mpr ⟨ma,mc⟩
    have z := card_le_card sub
    simpa using z
  have ra := card_sdiff_add_card_inter A C
  have rc := card_sdiff_add_card_inter C A
  rw [inter_comm] at rc
  have lt : (A ∩ C).card < 18 := by
    by_contra h
    have e : A ∩ C = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have f : A ∩ C = C := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (e.symm.trans f)
  by_contra bad
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (A \ C).card = 1 by omega)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (C \ A).card = 1 by omega)
  have mi := mem_sdiff.mp (show i ∈ A \ C by rw [hi]; simp)
  have mj := mem_sdiff.mp (show j ∈ C \ A by rw [hj]; simp)
  have ui := mem_range.mp (sa mi.1)
  have uj := mem_range.mp (sc mj.1)
  have ei := sum_sdiff (f := fun x : ℕ => x) (show A ∩ C ⊆ A from inter_subset_left)
  have ej := sum_sdiff (f := fun x : ℕ => x) (show A ∩ C ⊆ C from inter_subset_right)
  have di : A \ (A ∩ C) = A \ C := by ext t; simp
  have dj : C \ (A ∩ C) = C \ A := by ext t; simp
  rw [di,hi,sum_singleton] at ei
  rw [dj,hj,sum_singleton] at ej
  unfold residue at same
  rw [← ei,← ej] at same
  have hij : i = j := by omega
  exact mi.2 (hij.symm ▸ mj.1)

theorem gap (r : ℕ) (lo : 2 ≤ r) (hi : r ≤ 16) :
    68 < 2*((4*9)^2/4 - (r^2 + (2*9 - r)^2)) := by
  have e : r + (18-r) = 18 := by omega
  have z : r^2 + (18-r)^2 ≤ 260 := by
    nlinarith [congrArg (fun x : ℕ => x^2) e, congrArg (fun x : ℕ => r*x) e]
  change 68 < 2 * (324 - (r^2 + (18-r)^2))
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem near : ∃ U V, rep 9 U ∧ rep 9 V ∧ U ≠ V ∧ sqDist 9 U V = 68 := by
  let U := insert 35 (range 17)
  let V := insert 35 ((range 17).image (fun x => x+17))
  refine ⟨U,V,?_⟩
  unfold rep side sqDist overlap
  dsimp [U,V]
  decide +kernel

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have ex : ∃ P : Finset Block, 36 * (2 * Nat.choose 35 8) < P.card ∧ P ⊆ pool :=
    ⟨pool,largePool,Subset.rfl⟩
  obtain ⟨P,big,sub⟩ := ex
  obtain ⟨j,_,p⟩ := largeClass P big
  have prime9 : IsPrimePow 9 := (isPrimePow_nat_iff 9).mpr ⟨3,2,by decide,by decide,rfl⟩
  obtain ⟨A,a,C,c,ne,b⟩ := h 9 prime9 (P.filter (fun A => residue A = j))
    (fun _ m => (poolInfo (sub (mem_filter.mp m).1)).1) p
  obtain ⟨lo,hi⟩ := separated (sub (mem_filter.mp a).1) (sub (mem_filter.mp c).1) ne
    ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm)
  obtain ⟨U,V,other⟩ := near
  have small := b U V other.1 other.2.1 other.2.2.1
  rw [distCutsEq prime9 (poolInfo (sub (mem_filter.mp a).1)).1.1
      (poolInfo (sub (mem_filter.mp c).1)).1.1,
    distCutsEq prime9 other.1.1 other.2.1.1,other.2.2.2] at small
  exact (not_lt_of_ge small) (gap _ lo hi)

theorem simplex {d : ℕ} (hd : 0 < d) :
    ∃ u : Option (Fin d) → E d, ∀ i j, i ≠ j → dist (u i) (u j) = 1 := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let c := Real.sqrt (1/2)
  have c2 : c^2 = (1/2:ℝ) := Real.sq_sqrt (by norm_num)
  let a := (c + Real.sqrt (c^2 + (d:ℝ)*c^2)) / d
  have hda : (d:ℝ)*a-c = Real.sqrt (c^2 + (d:ℝ)*c^2) := by
    unfold a
    rw [mul_div_cancel₀ _ dp.ne']
    ring
  have sq : ((d:ℝ)*a-c)^2 = c^2 + (d:ℝ)*c^2 := by
    rw [hda,Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg dp.le (sq_nonneg _)))]
  have iden : (d:ℝ)*a^2 - 2*c*a = c^2 := by
    apply mul_left_cancel₀ dp.ne'
    nlinarith
  let u : Option (Fin d) → E d := fun x => WithLp.toLp 2 (fun l =>
    match x with
    | none => a
    | some i => if l = i then c else 0)
  have e : ∀ i : Fin d, dist (u none) (u (some i)) = 1 := by
    intro i
    rw [EuclideanSpace.dist_eq]
    have v : ∀ j : Fin d, dist (u none j) (u (some i) j)^2 =
        a^2 + (if j = i then c^2 - 2*c*a else 0) := by
      intro j
      change dist a (if j = i then c else (0:ℝ)) ^ 2 = _
      rw [Real.dist_eq,sq_abs]
      by_cases he : j = i <;> simp [he]; ring
    simp only [v,sum_add_distrib]
    simp
    have z : (d:ℝ)*a^2 + (c^2 - 2*c*a) = 1 := by linarith
    rw [z]
  refine ⟨u,?_⟩
  rintro (_|i) (_|j) h
  · exact (h rfl).elim
  · exact e j
  · rw [dist_comm]; exact e i
  have ne : i ≠ j := by intro w; exact h (congrArg some w)
  rw [EuclideanSpace.dist_eq]
  have v : ∀ l : Fin d, dist (u (some i) l) (u (some j) l)^2 =
      (if l = i then c^2 else 0) + (if l = j then c^2 else 0) := by
    intro l
    change dist (if l = i then c else (0:ℝ)) (if l = j then c else 0) ^ 2 = _
    rw [Real.dist_eq,sq_abs]
    by_cases x : l = i
    · subst l; simp [ne]
    · by_cases y : l = j <;> simp [x,y,ne.symm]
  simp only [v,sum_add_distrib]
  simp
  rw [show c^2+c^2 = 1 by linarith]

theorem prove_claim_6 : claim_6 := by
  intro d hd q h
  obtain ⟨u,e⟩ := simplex hd
  have sb := (Set.finite_range u).isBounded
  have d1 : Metric.diam (Set.range u) = 1 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le zero_le_one
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      by_cases w : i = j
      · simp [w]
      · exact (e i j w).le
    · let i : Fin d := ⟨0,hd⟩
      rw [← e none (some i) (by simp)]
      exact Metric.dist_le_diam_of_mem sb (Set.mem_range_self _) (Set.mem_range_self _)
  obtain ⟨P,cover,_,small⟩ := h _ d1
  have selectP : ∀ i, ∃ j, u i ∈ P j := by
    intro i
    apply Set.mem_iUnion.mp
    rw [← cover]
    exact Set.mem_range_self _
  choose f hf using selectP
  have inj : Function.Injective f := by
    intro i j w
    by_contra ne
    have sub : P (f j) ⊆ Set.range u := by
      rw [cover]; exact Set.subset_iUnion P _
    have r := Metric.dist_le_diam_of_mem (sb.subset sub) (w ▸ hf i) (hf j)
    rw [e i j ne] at r
    exact (not_le.mpr (small _)) r
  simpa using Fintype.card_le_of_injective f inj


theorem gramCard {I J F : Type} [Fintype I] [Fintype J] [Field F] (v : I → J → F)
    (h : ∀ c : I → F, (∀ j, ∑ i, c i * (∑ x, v i x * v j x) = 0) → ∀ i, c i = 0) :
    Fintype.card I ≤ Fintype.card J := by
  have li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c e
    apply h
    intro j
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← sum_mul]
    have w := congrFun e x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at w
    rw [w,zero_mul]
  simpa only [Module.finrank_pi] using li.fintype_card_le_finrank

theorem incGram {α F : Type} [DecidableEq α] [Field F]
    (U A B : Finset α) (sub : A ⊆ U) :
    (∑ x : ↥U, (if x.val ∈ A then (1:F) else 0) * (if x.val ∈ B then 1 else 0)) =
      ((A ∩ B).card : F) := by
  have f (x : α) : (if x ∈ A then (1:F) else 0) * (if x ∈ B then 1 else 0) =
      if x ∈ A ∩ B then 1 else 0 := by
    by_cases a : x ∈ A <;> simp [a]
  simp_rw [f]
  rw [← sum_subtype U (fun x => Iff.rfl) (fun x => if x ∈ A ∩ B then (1:F) else 0),sum_boole]
  congr 2
  ext x
  exact mem_filter.trans (and_iff_right_of_imp (fun h => sub (mem_inter.mp h).1))

theorem predecessorMod {p a : ℕ} (hp : 0 < p) (ha : 0 < a) :
    (p*a-1) % p = p-1 ∧ (p*a-1) / p = a-1 := by
  have e : p*a-1 = p-1+p*(a-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    have ge : p ≤ p*a := by nlinarith
    omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt (by omega)]
  simp

theorem lucasStep {p : ℕ} [Fact p.Prime] (a n : ℕ) (hn : 0 < n) :
    ((Nat.choose (n-1) (p^a-1) : ℕ) : ZMod p) = if p^a ∣ n then 1 else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [pow_succ']
    have eq := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n-1) (k:=p*p^a-1))
    obtain ⟨m,d⟩ := predecessorMod hp (pow_pos hp a)
    rw [eq,m,d]
    by_cases dv : p ∣ n
    · obtain ⟨u,rfl⟩ := dv
      have hu : 0 < u := Nat.pos_of_mul_pos_left hn
      obtain ⟨m',d'⟩ := predecessorMod hp hu
      rw [m',d',Nat.choose_self,one_mul,ih u hu]
      simp only [mul_dvd_mul_iff_left hp.ne']
    · have lt : (n-1)%p < p-1 := by
        have low := Nat.mod_lt (n-1) hp
        by_contra b
        have q := Nat.mod_add_div (n-1) p
        apply dv
        exact ⟨(n-1)/p + 1,by rw [mul_add,mul_one]; omega⟩
      rw [Nat.choose_eq_zero_of_lt lt,zero_mul,Nat.cast_zero,ite_eq_right (fun w => dv (dvd_trans (dvd_mul_right _ _) w))]

theorem prove_claim_2 : claim_2 := by
  classical
  intro n k t hn K fam e
  by_cases ge : t < k
  · let v (A : ↥K) (j : ↥(range n)) : ℝ := if j.val ∈ A.val then 1 else 0
    have h : Fintype.card ↥K ≤ Fintype.card ↥(range n) := by
      apply gramCard v
      intro c hc
      have gram (i j : ↥K) : (∑ x, v i x * v j x) =
          (t:ℝ) + if i = j then (k:ℝ) - t else 0 := by
        unfold v
        rw [incGram _ _ _ (fam i i.property).1]
        by_cases ij : i = j
        · subst j
          rw [ite_eq_left rfl,inter_self,(fam i i.property).2]
          ring
        · rw [ite_eq_right ij,add_zero,← e i i.property j j.property (fun w => ij (Subtype.ext w))]
      have key (j : ↥K) : (∑ i, c i) * t + c j * ((k:ℝ)-t) = 0 := by
        have h := hc j
        simp_rw [gram,mul_add,mul_ite,mul_zero,sum_add_distrib] at h
        simpa only [← sum_mul,sum_ite_eq',mem_univ,ite_true] using h
      intro j
      have d : (0:ℝ) < (k:ℝ)-t := sub_pos.mpr (by exact_mod_cast ge)
      have co (i : ↥K) : c i = c j := by
        apply mul_right_cancel₀ d.ne'
        linarith [key i,key j]
      have s : ∑ i, c i = (K.card:ℝ) * c j := by
        rw [sum_congr rfl (fun i _ => co i)]
        simp
      have eq : c j * ((K.card:ℝ)*t + ((k:ℝ)-t)) = 0 := by
        have hh := key j
        rw [s] at hh
        linarith
      exact (mul_eq_zero.mp eq).resolve_right (ne_of_gt (add_pos_of_nonneg_of_pos
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) d))
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥K ≤ Fintype.card (Fin n) by simpa using h)
    refine ⟨fun A => if a : A ∈ K then f ⟨A,a⟩ else ⟨0,hn⟩,?_⟩
    intro A a B b ne eq
    simp only [dite_eq_left a,dite_eq_left b] at eq
    exact (ne (congrArg Subtype.val (f.injective eq))).elim
  · refine ⟨fun _ => ⟨0,hn⟩,?_⟩
    intro A a B b ne _
    have w := e A a B b ne
    have sub : A ⊆ B := by
      have eq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by rw [(fam A a).2,← w];omega)
      exact eq ▸ (inter_subset_right : A ∩ B ⊆ B)
    exact (ne (eq_of_subset_of_card_le sub (by rw [(fam A a).2,(fam B b).2]))).elim

theorem halfBound (k : ℕ) (hk : IsPrimePow k) (K : Finset Block)
    (hK : ∀ A ∈ K, rep k A)
    (avoidK : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≠ k) :
    K.card ≤ Nat.choose (4*k-1) (k-1) := by
  classical
  obtain ⟨p,a,pr,_,eq⟩ := (isPrimePow_nat_iff k).mp hk
  let : Fact p.Prime := ⟨pr⟩
  have pos : 0 < k := eq ▸ pow_pos pr.pos a
  let U := (range (4*k)).erase (4*k-1)
  let J := U.powersetCard (k-1)
  let members (A : ↥K) := (A.val.erase (4*k-1)).powersetCard (k-1)
  let v (A : ↥K) (T : ↥J) : ZMod p := if T.val ∈ members A then 1 else 0
  have bound : Fintype.card ↥K ≤ Fintype.card ↥J := by
    apply gramCard v
    intro c h j
    have gram (i : ↥K) : (∑ x, v i x * v j x) = if i = j then 1 else 0 := by
      obtain ⟨⟨si,ci⟩,mi⟩ := hK i i.property
      obtain ⟨⟨sj,cj⟩,mj⟩ := hK j j.property
      have sub : members i ⊆ J := powersetCard_mono (erase_subset_erase _ si)
      have e : (i.val.erase (4*k-1)) ∩ (j.val.erase (4*k-1)) = (i.val ∩ j.val).erase (4*k-1) := by
        ext z
        simp only [mem_inter,mem_erase]
        tauto
      unfold v
      rw [incGram J _ _ sub]
      unfold members
      have l : 0 < (i.val ∩ j.val).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨mi,mj⟩⟩
      rw [← powersetCard_inter,e,card_powersetCard,card_erase_of_mem (mem_inter.mpr ⟨mi,mj⟩)]
      have step := lucasStep (p:=p) a _ l
      rw [eq] at step
      rw [step]
      by_cases same : i = j
      · subst i
        simp [cj]
      · have ne : i.val ≠ j.val := fun z => same (Subtype.ext z)
        have lt : (i.val ∩ j.val).card < 2*k := by
          by_contra! g
          have u : i.val ∩ j.val = i.val := eq_of_subset_of_card_le inter_subset_left (ci ▸ g)
          have w : i.val ∩ j.val = j.val := eq_of_subset_of_card_le inter_subset_right (cj ▸ g)
          exact ne (u.symm.trans w)
        have nd : ¬ k ∣ (i.val ∩ j.val).card := fun dv =>
          avoidK i i.property j j.property ne (Nat.eq_of_dvd_of_lt_two_mul l.ne' dv lt)
        simp [nd,same]
    have w := h j
    simpa only [gram,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using w
  have mem : 4*k-1 ∈ range (4*k) := mem_range.mpr (by omega)
  simpa only [J,U,Fintype.card_coe,card_powersetCard,card_erase_of_mem mem,card_range] using bound

theorem prove_claim_4 : claim_4 := by
  classical
  intro k hk n e K h
  subst n
  have pos := hk.pos
  have sideK (A) (a : A ∈ K) : side k A := by
    simpa only [side,show 4*k/2 = 2*k by omega] using h.1 A a
  have no (A) (a : A ∈ K) (B) (b : B ∈ K) (ne : A ≠ B) : (A ∩ B).card ≠ k := by
    simpa only [show 4*k/4 = k by omega] using h.2 A a B b ne
  let U := range (4*k)
  let z := 4*k-1
  let L := K.filter (fun A => z ∈ A)
  let R := K.filter (fun A => z ∉ A)
  let co := fun A : Block => U \ A
  have l := halfBound k hk L
    (fun A a => ⟨sideK A (mem_filter.mp a).1,(mem_filter.mp a).2⟩)
    (fun A a B b => no A (mem_filter.mp a).1 B (mem_filter.mp b).1)
  have rel (A : Block) (a : A ∈ R) : co (co A) = A := by
    have sub : A ⊆ U := (sideK A (mem_filter.mp a).1).1
    ext i
    simp only [co,mem_sdiff]
    exact ⟨fun w => by by_contra m; exact w.2 ⟨w.1,m⟩,fun m => ⟨sub m,fun w => w.2 m⟩⟩
  have reps : ∀ A ∈ R.image co, rep k A := by
    intro T hT
    obtain ⟨A,a,rfl⟩ := mem_image.mp hT
    obtain ⟨sub,size⟩ := sideK A (mem_filter.mp a).1
    refine ⟨⟨sdiff_subset,?_⟩,mem_sdiff.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp a).2⟩⟩
    unfold co U
    rw [card_sdiff_of_subset sub,card_range,size]
    omega
  have noR : ∀ A ∈ R.image co, ∀ B ∈ R.image co, A ≠ B → (A ∩ B).card ≠ k := by
    intro S s T t ne
    obtain ⟨A,a,rfl⟩ := mem_image.mp s
    obtain ⟨B,b,rfl⟩ := mem_image.mp t
    obtain ⟨u,v⟩ := sideK A (mem_filter.mp a).1
    obtain ⟨w,x⟩ := sideK B (mem_filter.mp b).1
    have neq := no A (mem_filter.mp a).1 B (mem_filter.mp b).1 (fun eq => ne (congrArg co eq))
    have dist : co A ∩ co B = U \ (A ∪ B) := by
      ext i
      simp only [co,mem_inter,mem_sdiff,mem_union]
      tauto
    rw [dist]
    unfold U
    rw [card_sdiff_of_subset (union_subset u w),card_range]
    have sizes := card_inter_add_card_union A B
    omega
  have r := halfBound k hk (R.image co) reps noR
  rw [card_image_of_injOn] at r
  · have split : L.card + R.card = K.card := card_filter_add_card_filter_not (fun A : Block => z ∈ A)
    rw [show 4*k/4 = k by omega]
    omega
  · intro A a B b f
    exact (rel A a).symm.trans ((congrArg co f).trans (rel B b))

theorem prove_claim_11 : claim_11 := by
  classical
  intro k hk q f proper
  have pos := hk.pos
  let z := 4*k-1
  let T := (range z).powersetCard (2*k-1)
  let S := T.image (insert z)
  have repS : ∀ A ∈ S, rep k A := by
    intro A h
    obtain ⟨B,b,rfl⟩ := mem_image.mp h
    obtain ⟨sub,size⟩ := mem_powersetCard.mp b
    have nz : z ∉ B := fun m => (lt_irrefl z) (mem_range.mp (sub m))
    have l : z < 4*k := by unfold z;omega
    exact ⟨⟨insert_subset (mem_range.mpr l) (sub.trans (range_mono l.le)),
      by rw [card_insert_of_notMem nz,size];omega⟩,mem_insert_self _ _⟩
  have eq : S.card = Nat.choose z (2*k-1) := by
    unfold S T
    rw [card_image_of_injOn,card_powersetCard,card_range]
    intro A a B b h
    have na : z ∉ A := fun m => (lt_irrefl z) (mem_range.mp ((mem_powersetCard.mp a).1 m))
    have nb : z ∉ B := fun m => (lt_irrefl z) (mem_range.mp ((mem_powersetCard.mp b).1 m))
    simpa only [erase_insert na,erase_insert nb] using congrArg (fun X : Block => X.erase z) h
  have cap (i : Fin q) : (S.filter (fun A => f A = i)).card ≤ Nat.choose z (k-1) := by
    apply halfBound k hk _ (fun A a => repS A (mem_filter.mp a).1)
    intro A a B b ne e
    have ra := repS A (mem_filter.mp a).1
    have rb := repS B (mem_filter.mp b).1
    exact proper A B ra rb ne ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
      ((prove_claim_9 k hk A B ra.1 rb.1).2.mpr e)
  have all : S.card ≤ q * Nat.choose z (k-1) := by
    have u := sum_le_sum (s := univ) (fun i _ => cap i)
    have x := sum_fiberwise S f (fun _ => (1:ℕ))
    simp at x
    simpa only [x,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using u
  have twice : Nat.choose (4*k) (2*k) = 2 * S.card := by
    have g := Nat.choose_succ_succ z (2*k-1)
    rw [show z.succ = 4*k by unfold z;omega,show (2*k-1).succ = 2*k by omega] at g
    have sym := Nat.choose_symm (show 2*k ≤ z by unfold z;omega)
    rw [show z - 2*k = 2*k-1 by unfold z;omega] at sym
    rw [g,← sym,eq]
    ring
  rw [show 4*k/2 = 2*k by omega,show 4*k/4 = k by omega,twice]
  change 2 * S.card ≤ 4 * Nat.choose z (k-1) * q
  nlinarith

theorem quarterBound (k : ℕ) (hk : 0 < k) :
    (27:ℝ)^k * (Nat.choose (4*k-1) (k-1) : ℝ) ≤ (256:ℝ)^k := by
  have sub : Nat.choose (4*k-1) (k-1) ≤ Nat.choose (4*k) k := by
    have pas := Nat.choose_succ_succ (4*k-1) (k-1)
    rw [show (4*k-1).succ = 4*k by omega,show (k-1).succ = k by omega] at pas
    omega
  have z := single_le_sum (s:=range (4*k+1))
    (f:=fun i => (1:ℝ)^i * 3^(4*k-i) * (Nat.choose (4*k) i : ℝ))
    (fun _ _ => by positivity) (show k ∈ range (4*k+1) from mem_range.mpr (by omega))
  rw [← add_pow,one_pow,one_mul,show 4*k-k=3*k by omega,pow_mul,pow_mul] at z
  norm_num at z
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast sub) (by positivity)) z

theorem growFactor (k d : ℕ) (hd : d = Nat.choose (4*k) 2 - 1) :
    (1.203:ℝ)^Real.sqrt (d:ℝ) ≤ (1.687:ℝ)^k := by
  have ub : d ≤ 8*k^2 := by
    rw [hd,Nat.choose_two_right]
    have t : 4*k*(4*k-1) ≤ 4*k*(4*k) := Nat.mul_le_mul_left _ (by omega)
    rw [show 4*k*(4*k)=2*(8*k^2) by ring] at t
    omega
  have bd : (d:ℝ) ≤ 8*(k:ℝ)^2 := by exact_mod_cast ub
  have sq : Real.sqrt (d:ℝ) ≤ (99/35:ℝ)*k := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (k:ℝ)]⟩
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1.203) sq) ?_
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1.203)]
  apply pow_le_pow_left₀ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (35:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1.203),show (99/35:ℝ)*(35:ℕ) = ((99:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num

theorem prove_claim_12 : claim_12 := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1
    (show (1:ℝ) < (27/16)/1.687 by norm_num)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp
    (lim.eventually_lt_const (by norm_num : (0:ℝ) < 1/8))
  refine ⟨8*(K+2)^2+1,?_⟩
  intro k hk
  dsimp only
  intro h
  let d := Nat.choose (4*k) 2 - 1
  have db : d ≤ 8*k^2 := by
    unfold d
    rw [Nat.choose_two_right]
    have t : 4*k*(4*k-1) ≤ 4*k*(4*k) := Nat.mul_le_mul_left _ (by omega)
    rw [show 4*k*(4*k)=2*(8*k^2) by ring] at t
    omega
  change 8*(K+2)^2+1 ≤ d at h
  have large : K+2 < k := by nlinarith
  have a := hK k (by omega)
  rw [pow_one,div_pow,div_pow,div_lt_iff₀ (by positivity),← mul_div_assoc,lt_div_iff₀ (by positivity),← mul_div_assoc,lt_div_iff₀ (by positivity)] at a
  have a'' : 8 * (k:ℝ) * 1.687^k * 16^k < 27^k := by linarith
  have b := Nat.four_pow_lt_mul_centralBinom (2*k) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(2*k)=4*k by ring,pow_mul] at b
  have b' : (16:ℝ)^k < 2 * (k:ℝ) * (Nat.choose (4*k) (2*k):ℝ) := by
    norm_num at b
    exact_mod_cast b
  let C : ℝ := Nat.choose (4*k) (2*k)
  let Q : ℝ := Nat.choose (4*k-1) (k-1)
  have qp : 0 < Q := by unfold Q; exact_mod_cast Nat.choose_pos (show k-1 ≤ 4*k-1 by omega)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [show 4*k/2 = 2*k by omega,show 4*k/4 = k by omega]
  refine lt_of_le_of_lt (growFactor k d rfl) ?_
  change (1.687:ℝ)^k < (1/2 * C) / (2*Q)
  apply (lt_div_iff₀ (by positivity)).mpr
  have chain : 8 * (k:ℝ) * 1.687^k * 16^k * Q < 16^k * (2*k*C) := by
    calc
      _ < 27^k * Q := mul_lt_mul_of_pos_right a'' qp
      _ ≤ 256^k := quarterBound k (by omega)
      _ = 16^k * (16:ℝ)^k := by rw [← mul_pow];norm_num
      _ < _ := mul_lt_mul_of_pos_left b' (by positivity)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 4*k*16^k by positivity)
  linarith

end Audit.A2546
