import Mathlib
import Audit.A2546
import Audit.A2546s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2546s11

open Audit.A2546 Audit.A2546s11 Finset

private abbrev Bag := Finset (ℕ × ℕ)
private def pack (p : ℕ × ℕ) : Block := {p.1 - 1,p.2 - 1}
private def view (X : Bag) := X.image pack

private theorem edgeCond {m i j : ℕ} :
    (i,j) ∈ pairsSet m ↔ 1 ≤ i ∧ i < j ∧ j ≤ m := by
  simp [pairsSet,Vset]
  omega

private theorem packInj (m : ℕ) :
    Set.InjOn pack (pairsSet m : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ h ⟨x,y⟩ g e
  obtain ⟨u,v,_⟩ := edgeCond.mp h
  obtain ⟨s,t,_⟩ := edgeCond.mp g
  have a : i-1 ∈ pack (x,y) := e ▸ (show i-1 ∈ pack (i,j) by simp [pack])
  have b : j-1 ∈ pack (x,y) := e ▸ (show j-1 ∈ pack (i,j) by simp [pack])
  simp only [pack,mem_insert,mem_singleton] at a b
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private theorem bounded {k : ℕ} {X : Bag} (h : X ∈ familyK (4*k) k) :
    X ⊆ pairsSet (4*k) := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp h
  exact filter_subset _ _

private theorem viewInj {k : ℕ} {X Y : Bag} (x : X ∈ familyK (4*k) k)
    (y : Y ∈ familyK (4*k) k) (e : view X = view Y) : X = Y := by
  have sub {U W : Bag} (a : U ∈ familyK (4*k) k) (b : W ∈ familyK (4*k) k)
      (p : view U = view W) : U ⊆ W := by
    intro z hz
    have t : pack z ∈ view W := p ▸ mem_image_of_mem pack hz
    obtain ⟨s,hs,g⟩ := mem_image.mp t
    exact (packInj (4*k) (bounded b hs) (bounded a hz) g) ▸ hs
  exact Subset.antisymm (sub x y e) (sub y x e.symm)

private theorem overlap {k : ℕ} {X Y : Bag} (x : X ∈ familyK (4*k) k)
    (y : Y ∈ familyK (4*k) k) :
    (view X ∩ view Y).card = (X ∩ Y).card := by
  have a : Set.InjOn pack ((X : Set (ℕ × ℕ)) ∪ (Y : Set (ℕ × ℕ))) :=
    (packInj (4*k)).mono (Set.union_subset (bounded x) (bounded y))
  unfold view
  rw [← image_inter_of_injOn X Y a]
  apply card_image_of_injOn
  exact (packInj (4*k)).mono (fun _ h => bounded x (mem_inter.mp h).1)

private def liftSide (A : Block) := A.image Nat.succ
private def bagFor (k : ℕ) (A : Block) :=
  crossSet (4*k) (liftSide A) (Vset (4*k) \ liftSide A)

private theorem vertex {m i : ℕ} : i+1 ∈ Vset m ↔ i ∈ range m := by
  simp [Vset]

private theorem lifted {i : ℕ} {A : Block} : i+1 ∈ liftSide A ↔ i ∈ A := by
  simp [liftSide]

private theorem bagMem {k : ℕ} {A : Block} (a : side k A) :
    bagFor k A ∈ familyK (4*k) k := by
  refine mem_image.mpr ⟨liftSide A,mem_powersetCard.mpr ⟨?_,?_⟩,rfl⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact vertex.mpr (a.1 hi)
  · rw [liftSide,card_image_of_injective _ Nat.succ_injective,a.2]

private theorem imageCut {k : ℕ} {A : Block} (a : side k A) :
    view (bagFor k A) = cut k A := by
  ext T
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hp,alt⟩ := mem_filter.mp hm
    obtain ⟨hi,hij,hj⟩ := edgeCond.mp hp
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simp only [lifted,mem_sdiff,vertex] at alt
    apply mem_image.mpr
    rcases alt with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact ⟨(u,v),mem_product.mpr ⟨hu,mem_sdiff.mpr hv⟩,rfl⟩
    · exact ⟨(v,u),mem_product.mpr ⟨hv,mem_sdiff.mpr hu⟩,pair_comm _ _⟩
  · intro h
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_product.mp hm
    obtain ⟨g,b⟩ := mem_sdiff.mp v
    have hi := mem_range.mp (a.1 u)
    have hj := mem_range.mp g
    have ne : i ≠ j := by intro e; exact b (e ▸ u)
    apply mem_image.mpr
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨(i+1,j+1),mem_filter.mpr ⟨edgeCond.mpr (by omega),
        Or.inl ⟨lifted.mpr u,mem_sdiff.mpr ⟨vertex.mpr g,mt lifted.mp b⟩⟩⟩,rfl⟩
    · exact ⟨(j+1,i+1),mem_filter.mpr ⟨edgeCond.mpr (by omega),
        Or.inr ⟨mem_sdiff.mpr ⟨vertex.mpr g,mt lifted.mp b⟩,lifted.mpr u⟩⟩,pair_comm _ _⟩

private theorem otherSide {k : ℕ} {A : Block} (h : side k A) :
    side k (range (4*k) \ A) ∧ cut k (range (4*k) \ A) = cut k A := by
  have back : range (4*k) \ (range (4*k) \ A) = A := by
    ext i
    rw [mem_sdiff,mem_sdiff]
    exact ⟨by tauto,fun hi => ⟨h.1 hi,by tauto⟩⟩
  constructor
  · refine ⟨sdiff_subset,?_⟩
    rw [card_sdiff_of_subset h.1,card_range,h.2]
    omega
  · unfold cut
    rw [back]
    ext p
    constructor <;> intro hp <;>
      obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hp <;>
      obtain ⟨u,v⟩ := mem_product.mp ij <;>
      exact mem_image.mpr ⟨(j,i),mem_product.mpr ⟨v,u⟩,pair_comm _ _⟩

private theorem represented {k : ℕ} (hk : 0 < k) {X : Bag} (x : X ∈ familyK (4*k) k) :
    ∃ A, rep k A ∧ bagFor k A = X := by
  obtain ⟨T,t,rfl⟩ := mem_image.mp x
  obtain ⟨sub,card⟩ := mem_powersetCard.mp t
  let S := (range (4*k)).filter (fun i => i+1 ∈ T)
  have lift : liftSide S = T := by
    ext j
    cases j with
    | zero =>
      have e : 0 ∉ T := fun hz => (by simpa [Vset] using sub hz)
      simp [liftSide,e]
    | succ i =>
      rw [lifted,show S = _ from rfl,mem_filter]
      exact ⟨And.right,fun hi => ⟨vertex.mp (sub hi),hi⟩⟩
  have h : side k S := by
    refine ⟨filter_subset _ _,?_⟩
    rw [← lift,liftSide,card_image_of_injective _ Nat.succ_injective] at card
    exact card
  have e : bagFor k S = crossSet (4*k) T (Vset (4*k) \ T) := by rw [bagFor,lift]
  by_cases top : 4*k-1 ∈ S
  · exact ⟨S,⟨h,top⟩,e⟩
  · obtain ⟨c,f⟩ := otherSide h
    refine ⟨_,⟨c,mem_sdiff.mpr ⟨mem_range.mpr (by omega),top⟩⟩,Eq.trans ?_ e⟩
    apply viewInj (bagMem c) (bagMem h)
    rw [imageCut c,imageCut h,f]

private theorem repInj {k : ℕ} {A B : Block} (a : rep k A) (b : rep k B)
    (e : bagFor k A = bagFor k B) : A = B := by
  have eq : cut k A = cut k B := by rw [← imageCut a.1,← imageCut b.1,e]
  have sub {R T : Block} (r : rep k R) (t : rep k T) (z : cut k R = cut k T) :
      R ⊆ T := by
    intro i hi
    by_contra hn
    have p : ({4*k-1,i} : Block) ∈ cut k T :=
      mem_image.mpr ⟨(4*k-1,i),mem_product.mpr ⟨t.2,mem_sdiff.mpr ⟨r.1.1 hi,hn⟩⟩,rfl⟩
    rw [← z] at p
    obtain ⟨⟨u,v⟩,hu,g⟩ := mem_image.mp p
    have nv := (mem_sdiff.mp (mem_product.mp hu).2).2
    have vmem : v ∈ ({4*k-1,i} : Block) := g ▸ (by simp : v ∈ ({u,v} : Block))
    rcases (show v = 4*k-1 ∨ v = i by simpa using vmem) with rfl|rfl
    · exact nv r.2
    · exact nv hi
  exact Subset.antisymm (sub a b eq) (sub b a eq.symm)

private theorem transferSize {k : ℕ} {A B : Block} (a : rep k A) (b : rep k B) :
    (cut k A ∩ cut k B).card = (bagFor k A ∩ bagFor k B).card := by
  rw [← imageCut a.1,← imageCut b.1]
  exact overlap (bagMem a.1) (bagMem b.1)

private theorem boundEq (k q : ℕ) :
    Nat.choose (4*k) (4*k/2) ≤ 4 * Nat.choose (4*k-1) (4*k/4-1) * q ↔
    (((Nat.choose (4*k) (4*k/2) : ℝ) / 2) /
      (2 * (Nat.choose (4*k-1) (4*k/4-1) : ℝ)) ≤ (q : ℝ)) := by
  have pos : (0 : ℝ) < (Nat.choose (4*k-1) (4*k/4-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 4*k/4-1 ≤ 4*k-1)
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by norm_num)]
  rw [show (q : ℝ) * (2 * (Nat.choose (4*k-1) (4*k/4-1) : ℝ)) * 2 =
    4 * (Nat.choose (4*k-1) (4*k/4-1) : ℝ) * q by ring]
  norm_cast

private theorem toParts (h : Audit.A2546.claim_11) : Audit.A2546s11.claim_1 := by
  classical
  intro m k hm hk parts cover _ _ clean
  subst m
  have inside (A : Block) (a : rep k A) : ∃ p : ↥parts, bagFor k A ∈ p.val := by
    have z := bagMem a.1
    rw [← cover] at z
    obtain ⟨P,hp,b⟩ := mem_biUnion.mp z
    exact ⟨⟨P,hp⟩,b⟩
  have seed : rep k (Ico (2*k) (4*k)) := by
    have kp := hk.pos
    refine ⟨⟨?_,?_⟩,mem_Ico.mpr (by omega)⟩
    · intro i hi
      exact mem_range.mpr (mem_Ico.mp hi).2
    · rw [Nat.card_Ico]
      omega
  let sel (A : Block) : ↥parts :=
    if g : rep k A then Classical.choose (inside A g) else Classical.choose (inside _ seed)
  have hit {A : Block} (a : rep k A) : bagFor k A ∈ (sel A).val := by
    dsimp only [sel]
    rw [dif_pos a]
    exact Classical.choose_spec (inside A a)
  apply (boundEq k parts.card).mp
  apply h k hk parts.card (fun A => parts.equivFin (sel A))
  intro A B a b ne he
  have eq : sel A = sel B := parts.equivFin.injective he
  have hb := hit b
  rw [← eq] at hb
  rw [transferSize a b]
  exact clean _ (sel A).property _ (hit a) _ hb (fun g => ne (repInj a b g))

private theorem toLabels (h : Audit.A2546s11.claim_1) : Audit.A2546.claim_11 := by
  classical
  intro k hk q f clean
  let S := familyK (4*k) k
  let select (X : Bag) : Block :=
    if hx : X ∈ S then Classical.choose (represented hk.pos hx) else ∅
  have valid {X : Bag} (x : X ∈ S) : rep k (select X) ∧ bagFor k (select X) = X := by
    dsimp only [select]
    rw [dif_pos x]
    exact Classical.choose_spec (represented hk.pos x)
  let part (i : Fin q) := S.filter (fun X => f (select X) = i)
  let P := (univ.image part).filter (fun U => U.Nonempty)
  have mem {U : Finset Bag} (a : U ∈ P) : ∃ i, part i = U := by
    obtain ⟨i,_,e⟩ := mem_image.mp (mem_filter.mp a).1
    exact ⟨i,e⟩
  have cover : P.biUnion (fun U => U) = S := by
    ext X
    rw [mem_biUnion]
    constructor
    · rintro ⟨U,a,x⟩
      obtain ⟨i,rfl⟩ := mem a
      exact (mem_filter.mp x).1
    · intro x
      let i := f (select X)
      have p : X ∈ part i := mem_filter.mpr ⟨x,rfl⟩
      exact ⟨part i,mem_filter.mpr ⟨mem_image_of_mem part (mem_univ i),X,p⟩,p⟩
  have disj : ∀ U ∈ P, ∀ W ∈ P, U ≠ W → Disjoint U W := by
    intro U a W b ne
    obtain ⟨i,rfl⟩ := mem a
    obtain ⟨j,rfl⟩ := mem b
    apply disjoint_left.mpr
    intro X x y
    exact ne (congrArg part ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2))
  have avoid : ∀ U ∈ P, ∀ X ∈ U, ∀ Y ∈ U, X ≠ Y → (X ∩ Y).card ≠ 2*k^2 := by
    intro U a X x Y y ne
    obtain ⟨i,rfl⟩ := mem a
    obtain ⟨sx,g⟩ := mem_filter.mp x
    obtain ⟨sy,l⟩ := mem_filter.mp y
    obtain ⟨rx,tx⟩ := valid sx
    obtain ⟨ry,ty⟩ := valid sy
    have diff : select X ≠ select Y := by
      intro z
      exact ne (tx.symm.trans ((congrArg (bagFor k) z).trans ty))
    have res := clean _ _ rx ry diff (g.trans l.symm)
    rw [transferSize rx ry,tx,ty] at res
    exact res
  have count : P.card ≤ q := by
    calc
      _ ≤ (univ.image part).card := card_filter_le _ _
      _ ≤ (univ : Finset (Fin q)).card := card_image_le
      _ = q := by simp
  exact le_trans ((boundEq k P.card).mpr
    (h (4*k) k rfl hk P cover (fun _ a => (mem_filter.mp a).2) disj avoid))
    (Nat.mul_le_mul_left _ count)

theorem solution : Audit.A2546.claim_11 ↔ Audit.A2546s11.claim_1 := by
  constructor
  · exact fun h => toParts h
  · exact fun h => toLabels h

end Sub.S2546s11
