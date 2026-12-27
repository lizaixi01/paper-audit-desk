import Audit.A9805
import Audit.A9805s1
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10144

open Finset Audit.A9805
open scoped Classical

abbrev Fam51 (α : Type) := Finset (Finset α)
variable {n k : ℕ}

theorem linkCard51 (F : Fam51 ℕ) (i : ℕ) :
    (linkX F i).card = (haveX F i).card := by
  apply card_image_of_injOn
  intro A ha B hb he
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  exact (insert_erase ha').symm.trans ((congrArg (insert i) he).trans (insert_erase hb'))

theorem bound51 (F : Fam51 ℕ) : maxDegX n F ≤ F.card := by
  apply Finset.sup_le
  intro i hi
  exact card_filter_le _ _

def lift51 (e : Fin n ↪ ℕ) (F : Fam51 (Fin n)) := F.image (Finset.map e)
def exact51 (e : Fin n ↪ ℕ) := (univ : Finset (Fin n)).map e = initialN n

def natural51 (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => i.val+1,fun _ _ h => Fin.ext (Nat.succ.inj h)⟩
def reversed51 (n : ℕ) : Fin n ↪ ℕ := ⟨revPt n,revPt_inj n⟩

theorem nat51 (n : ℕ) : exact51 (natural51 n) := by
  unfold exact51
  ext i
  simp only [mem_map,mem_univ,true_and, initialN,mem_Icc]
  constructor
  · rintro ⟨j,rfl⟩
    change 1 ≤ j.val+1 ∧ j.val+1 ≤ n
    omega
  · intro h
    refine ⟨⟨i-1,by omega⟩,?_⟩
    change i-1+1 = i
    omega

theorem rev51 (n : ℕ) : exact51 (reversed51 n) := by
  unfold exact51
  ext i
  simp only [mem_map,mem_univ,true_and, initialN,mem_Icc]
  constructor
  · rintro ⟨j,rfl⟩
    change 1 ≤ n-j.val ∧ n-j.val ≤ n
    omega
  · intro h
    refine ⟨⟨n-i,by omega⟩,?_⟩
    change n-(n-i) = i
    omega

theorem lifted51 {e : Fin n ↪ ℕ} (he : exact51 e) (x : Fin n) : e x ∈ initialN n := by
  rw [← (show univ.map e = initialN n from he)]
  exact (mem_map' e).mpr (mem_univ x)

theorem rep51 {e : Fin n ↪ ℕ} (he : exact51 e) {F : Fam51 ℕ} (hf : uniformFam n k F) :
    ∃ G, F = lift51 e G := by
  refine ⟨univ.filter (fun A => A.map e ∈ F),?_⟩
  ext A
  constructor
  · intro h
    have hA := (mem_powersetCard.mp (hf h)).1
    rw [← (show univ.map e = initialN n from he)] at hA
    obtain ⟨B,_,rfl⟩ := subset_map_iff.mp hA
    exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · intro h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hb).2

theorem liftCard51 (e : Fin n ↪ ℕ) (G : Fam51 (Fin n)) : (lift51 e G).card = G.card :=
  card_image_of_injective _ (Finset.map_injective e)

theorem liftDeg51 (e : Fin n ↪ ℕ) (G : Fam51 (Fin n)) (i : Fin n) :
    (haveX (lift51 e G) (e i)).card = Audit.A9805s1.degAt G i := by
  have he : haveX (lift51 e G) (e i) = lift51 e (G.filter (fun A => i ∈ A)) := by
    ext B
    constructor
    · intro h
      obtain ⟨hb,hi⟩ := mem_filter.mp h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,(mem_map' e).mp hi⟩,rfl⟩
    · intro h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hi⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha,(mem_map' e).mpr hi⟩
  rw [he]
  exact liftCard51 _ _

theorem liftDiv51 {e : Fin n ↪ ℕ} (he : exact51 e) (G : Fam51 (Fin n)) :
    (diversityX n (lift51 e G) : ℤ) = Audit.A9805s1.diversity G := by
  have hm : maxDegX n (lift51 e G) = univ.sup (Audit.A9805s1.degAt G) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro y hy
      rw [← (show univ.map e = initialN n from he)] at hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      rw [liftDeg51]
      exact Finset.le_sup (f := Audit.A9805s1.degAt G) hx
    · apply Finset.sup_le
      intro y _
      rw [← liftDeg51 e]
      exact Finset.le_sup (f := fun i => (haveX (lift51 e G) i).card) (lifted51 he y)
  unfold diversityX Audit.A9805s1.diversity
  rw [Int.natCast_sub (bound51 _),hm,liftCard51]

theorem shift51 (e : Fin n ↪ ℕ) (i j : Fin n) (A : Finset (Fin n)) :
    shiftSet (e i) (e j) (A.map e) = (Audit.A9805s1.leftSet i j A).map e := by
  simp only [shiftSet, Audit.A9805s1.leftSet, mem_map']
  split <;> simp [map_insert, map_erase]

theorem move51 (e : Fin n ↪ ℕ) (G : Fam51 (Fin n)) (i j : Fin n) :
    shiftFamily (e i) (e j) (lift51 e G) = lift51 e (Audit.A9805s1.shiftFamily i j G) := by
  have hh : ∀ B : Finset (Fin n), B.map e ∈ lift51 e G ↔ B ∈ G := by
    intro B
    simp [lift51,mem_image,(map_injective e).eq_iff]
  unfold shiftFamily Audit.A9805s1.shiftFamily lift51
  rw [image_union,image_image,image_image]
  congr 1
  · exact congrArg (fun f => G.image f) (funext (shift51 e i j))
  · ext B
    constructor
    · intro h
      obtain ⟨hb,h'⟩ := mem_filter.mp h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
      rw [shift51] at h'
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,(hh _).mp h'⟩,rfl⟩
    · intro h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hs⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha, (shift51 e i j A).symm ▸ (hh _).mpr hs⟩

theorem uniform51 {e : Fin n ↪ ℕ} (he : exact51 e) (G : Fam51 (Fin n)) :
    uniformFam n k (lift51 e G) ↔ ∀ A ∈ G, A.card = k := by
  constructor
  · intro h A hA
    have hu := (mem_powersetCard.mp (h (mem_image_of_mem (map e) hA))).2
    rwa [card_map] at hu
  · intro h B hb
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
    refine mem_powersetCard.mpr ⟨?_,(card_map _).trans (h A hA)⟩
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    exact lifted51 he x

theorem meets51 (e : Fin n ↪ ℕ) (G : Fam51 (Fin n)) :
    meetsFam (lift51 e G) ↔ ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty := by
  constructor
  · intro h A ha B hb
    exact not_disjoint_iff_nonempty_inter.mp (fun hd =>
      h (mem_image_of_mem (map e) ha) (mem_image_of_mem (map e) hb) ((disjoint_map e).mpr hd))
  · intro h A ha B hb
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    exact fun hd => not_disjoint_iff_nonempty_inter.mpr (h U hu V hv) ((disjoint_map e).mp hd)

def lost51 (F : Fam51 ℕ) (i j : ℕ) := F.filter (fun A => shiftSet i j A ∉ F)
def kept51 (F : Fam51 ℕ) (i j : ℕ) := F.filter (fun A => shiftSet i j A ∈ F)
def other51 (F : Fam51 ℕ) (i j : ℕ) := (haveX F i).filter (fun A => j ∉ A)
theorem lossFacts51 {F : Fam51 ℕ} {i j : ℕ} {A : Finset ℕ} (ha : A ∈ lost51 F i j) :
    A ∈ F ∧ j ∈ A ∧ i ∉ A ∧ insert i (A.erase j) ∉ F := by
  obtain ⟨h,h'⟩ := mem_filter.mp ha
  unfold shiftSet at h'
  split at h'
  · rename_i hx
    exact ⟨h,hx.1,hx.2,h'⟩
  · exact (h' h).elim

theorem eraseCard51 (H : Fam51 ℕ) (x : ℕ) (h : ∀ A ∈ H, x ∈ A) :
    (H.image (fun A => A.erase x)).card = H.card := by
  apply card_image_of_injOn
  intro A ha B hb he
  exact (insert_erase (h A ha)).symm.trans ((congrArg (insert x) he).trans (insert_erase (h B hb)))

theorem shiftEq51 (F : Fam51 ℕ) (i j : ℕ) :
    shiftFamily i j F = kept51 F i j ∪ (lost51 F i j).image (shiftSet i j) := by
  ext A
  rw [shiftFamily,mem_union,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      by_cases hx : shiftSet i j B ∈ F
      · left
        apply mem_filter.mpr
        refine ⟨hx,?_⟩
        have hfix : shiftSet i j (shiftSet i j B) = shiftSet i j B := by
          by_cases hb' : j ∈ B ∧ i ∉ B
          · simp [shiftSet,hb']
          · simp [shiftSet,hb']
        rwa [hfix]
      · exact Or.inr (mem_image.mpr ⟨B,mem_filter.mpr ⟨hb,hx⟩,rfl⟩)
    · exact Or.inl h
  · rintro (h|h)
    · exact Or.inr h
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      exact Or.inl (mem_image_of_mem _ (mem_filter.mp hb).1)

theorem shiftCard51 (F : Fam51 ℕ) (i j : ℕ) :
    (shiftFamily i j F).card = F.card := by
  have hdis : Disjoint (kept51 F i j) ((lost51 F i j).image (shiftSet i j)) := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hB).2 (mem_filter.mp ha).1
  have hinj : Set.InjOn (shiftSet i j) ↑(lost51 F i j) := by
    intro A ha B hb he
    have hp {C : Finset ℕ} (hc : C ∈ lost51 F i j) :
        insert j ((shiftSet i j C).erase i) = C := by
      obtain ⟨_,hj,hi,_⟩ := lossFacts51 hc
      have hni : i ∉ C.erase j := fun h => hi (mem_of_mem_erase h)
      simp [shiftSet,hj,hi,erase_insert hni]
    exact (hp ha).symm.trans ((congrArg (fun C => insert j (C.erase i)) he).trans (hp hb))
  rw [shiftEq51,card_union_of_disjoint hdis,card_image_of_injOn hinj]
  exact card_filter_add_card_filter_not _

theorem decline51 (F : Fam51 ℕ) (i j : ℕ) :
    (diversityX n F : ℤ) - (diversityX n (shiftFamily i j F) : ℤ) ≤
      ((lost51 F i j).card : ℤ) := by
  have hb : maxDegX n (shiftFamily i j F) ≤ maxDegX n F + (lost51 F i j).card := by
    apply Finset.sup_le
    intro x hx
    have hs : haveX (shiftFamily i j F) x ⊆ haveX F x ∪ (lost51 F i j).image (shiftSet i j) := by
      intro B hB
      obtain ⟨h,hx⟩ := mem_filter.mp hB
      rw [shiftEq51] at h
      rcases mem_union.mp h with a | b
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp a).1,hx⟩)
      · exact mem_union_right _ b
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add (Finset.le_sup (f := fun y => (haveX F y).card) hx) card_image_le))
  unfold diversityX
  rw [Int.natCast_sub (bound51 _),Int.natCast_sub (bound51 _),shiftCard51]
  omega

theorem compare51 {F : Fam51 ℕ} {i j : ℕ}
    (hd : (linkX F j).card ≤ (linkX F i).card) :
    (lost51 F i j).card ≤ (other51 F i j).card := by
  rw [linkCard51,linkCard51] at hd
  let both := (haveX F i).filter (fun A => j ∈ A)
  have hdis : Disjoint both (lost51 F i j) := by
    apply disjoint_left.mpr
    intro A ha hb
    exact (lossFacts51 hb).2.2.1 (mem_filter.mp (mem_filter.mp ha).1).2
  have sub : both ∪ lost51 F i j ⊆ haveX F j := by
    intro A ha
    rcases mem_union.mp ha with hx | hx
    · obtain ⟨h,hj⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,hj⟩
    · obtain ⟨h,hj,_⟩ := lossFacts51 hx
      exact mem_filter.mpr ⟨h,hj⟩
  have ht := (card_le_card sub).trans hd
  have hs : both.card + (other51 F i j).card = (haveX F i).card :=
    card_filter_add_card_filter_not _
  rw [card_union_of_disjoint hdis,← hs] at ht
  omega

theorem count51 {F : Fam51 ℕ} (hf : uniformFam n k F) {i j : ℕ}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hij : i ≠ j)
    (hd : (linkX F j).card ≤ (linkX F i).card) :
    2 * (lost51 F i j).card ≤ (n-2).choose (k-1) := by
  let U := ((initialN n).erase i).erase j
  let L := lost51 F i j
  let R := other51 F i j
  let A := L.image (fun s => s.erase j)
  let B := R.image (fun s => s.erase i)
  have ml (s : Finset ℕ) (h : s ∈ L) : j ∈ s := (lossFacts51 h).2.1
  have mr (s : Finset ℕ) (h : s ∈ R) : i ∈ s := (mem_filter.mp (mem_filter.mp h).1).2
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,he⟩ := mem_image.mp hy
    have hn := (lossFacts51 hs).2.2.2
    rw [← he,insert_erase (mr t ht)] at hn
    exact hn (mem_filter.mp (mem_filter.mp ht).1).1
  have hsub : A ∪ B ⊆ U.powersetCard (k-1) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨h,hj',hi',_⟩ := lossFacts51 hs
      obtain ⟨su,sk⟩ := mem_powersetCard.mp (hf h)
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hj',sk]⟩
      intro a ha
      obtain ⟨haj,has⟩ := mem_erase.mp ha
      exact mem_erase.mpr ⟨haj,mem_erase.mpr ⟨fun he => hi' (he ▸ has),su has⟩⟩
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨hu,hj'⟩ := mem_filter.mp hs
      obtain ⟨h,hi'⟩ := mem_filter.mp hu
      obtain ⟨su,sk⟩ := mem_powersetCard.mp (hf h)
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hi',sk]⟩
      intro a ha
      obtain ⟨hai,has⟩ := mem_erase.mp ha
      exact mem_erase.mpr ⟨fun he => hj' (he ▸ has),mem_erase.mpr ⟨hai,su has⟩⟩
  have hc : U.card = n-2 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi,initialN,Nat.card_Icc]
    omega
  have htotal := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_powersetCard,hc,
    show A.card = L.card from eraseCard51 L j ml,show B.card = R.card from eraseCard51 R i mr] at htotal
  have hh : L.card ≤ R.card := compare51 hd
  change 2 * L.card ≤ _
  omega

theorem low51 {F : Fam51 ℕ} (hf : uniformFam n k F) {i j : ℕ}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hij : i ≠ j)
    (hd : (linkX F j).card ≤ (linkX F i).card) (hn : n ≤ 2*k) :
    (diversityX n F : ℤ) - (diversityX n (shiftFamily i j F) : ℤ) ≤
      (binX ((n:ℤ)-3) ((k:ℤ)-2) : ℤ) := by
  apply le_trans (decline51 F i j)
  apply Int.ofNat_le.mpr
  have h := count51 hf hi hj hij hd
  by_cases he : (lost51 F i j).card = 0
  · rw [he]; exact Nat.zero_le _
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨hA,hj',hi',_⟩ := lossFacts51 ha
  have hl : k ≤ n-1 := by
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp (hf hA)
    have hu : A ⊆ (initialN n).erase i := by
      intro a ha
      exact mem_erase.mpr ⟨fun e => hi' (e ▸ ha),hs ha⟩
    have hle := card_le_card hu
    rw [hk,card_erase_of_mem hi,initialN,Nat.card_Icc] at hle
    omega
  have hk : 2 ≤ k := by
    by_contra hx
    have ht : k-1 = 0 := by omega
    rw [ht,Nat.choose_zero_right] at h
    omega
  have ha' := Nat.add_one_mul_choose_eq (n-3) (k-2)
  rw [show n-3+1=n-2 by omega,show k-2+1=k-1 by omega] at ha'
  have hu := Nat.mul_le_mul_right (k-1) h
  have hv := Nat.mul_le_mul_right ((n-3).choose (k-2)) (show n-2 ≤ 2*(k-1) by omega)
  have hw : (lost51 F i j).card * (k-1) ≤ (n-3).choose (k-2) * (k-1) := by
    nlinarith
  unfold binX
  rw [ite_eq_left (by omega),show ((n:ℤ)-3).toNat=n-3 by omega,
    show ((k:ℤ)-2).toNat=k-2 by omega]
  exact Nat.le_of_mul_le_mul_right hw (by omega)

theorem bin51 (hn : 2*k < n) :
    binX ((n:ℤ)-3) ((k:ℤ)-2) =
      (if 2 ≤ k then Nat.choose (n-3) (k-2) else 0) := by
  unfold binX
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left (by omega),ite_eq_left hk,
      show ((n:ℤ)-3).toNat=n-3 by omega,show ((k:ℤ)-2).toNat=k-2 by omega]
  · rw [ite_eq_right (by omega),ite_eq_right hk]

theorem orient51 {i j : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j) :
    ∃ (e : Fin n ↪ ℕ) (x y : Fin n), exact51 e ∧ e x = i ∧ e y = j ∧ x < y := by
  obtain ⟨hi0,hin⟩ := mem_Icc.mp hi
  obtain ⟨hj0,hjn⟩ := mem_Icc.mp hj
  by_cases h : i < j
  · let x : Fin n := ⟨i-1,by omega⟩
    let y : Fin n := ⟨j-1,by omega⟩
    refine ⟨natural51 n,x,y,nat51 n,?_,?_,?_⟩
    · change i-1+1 = i; omega
    · change j-1+1 = j; omega
    · change i-1 < j-1; omega
  · let x : Fin n := ⟨n-i,by omega⟩
    let y : Fin n := ⟨n-j,by omega⟩
    refine ⟨reversed51 n,x,y,rev51 n,?_,?_,?_⟩
    · change n-(n-i) = i; omega
    · change n-(n-j) = j; omega
    · change n-i < n-j; omega

theorem solution : Audit.A9805.claim_1 ↔ Audit.A9805s1.claim_1 := by
  constructor
  · intro h n k _ hn F hu hm i j _ hd
    let e := natural51 n
    have he : exact51 e := nat51 n
    have hdeg : (linkX (lift51 e F) (e j)).card ≤ (linkX (lift51 e F) (e i)).card := by
      rwa [linkCard51,linkCard51,liftDeg51,liftDeg51]
    have ho := h n k (lift51 e F) ((uniform51 he _).mpr hu) ((meets51 e _).mpr hm)
      (e i) (lifted51 he _) (e j) (lifted51 he _) hdeg
    rwa [move51, liftDiv51 he,liftDiv51 he,bin51 hn] at ho
  · intro h n k F hf hm i hi j hj hd
    by_cases he : i = j
    · subst j
      apply le_trans (decline51 F i i)
      have hem : lost51 F i i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha
        obtain ⟨_,ha1,ha2,_⟩ := lossFacts51 ha
        exact ha2 ha1
      rw [hem,card_empty]
      omega
    by_cases hn : 2*k < n
    · by_cases hk : 0 < k
      · obtain ⟨e,x,y,hfull,rfl,rfl,hxy⟩ := orient51 hi hj he
        obtain ⟨G,rfl⟩ := rep51 hfull hf
        rw [linkCard51,linkCard51,liftDeg51,liftDeg51] at hd
        rw [move51, liftDiv51 hfull,liftDiv51 hfull,bin51 hn]
        exact h n k hk hn G ((uniform51 hfull _).mp hf) ((meets51 e _).mp hm) x y hxy hd
      · apply le_trans (decline51 F i j)
        have hem : lost51 F i j = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro A ha
          obtain ⟨hA,hj',_⟩ := lossFacts51 ha
          have hs := (mem_powersetCard.mp (hf hA)).2
          have ht := card_pos.mpr (show A.Nonempty from ⟨j,hj'⟩)
          omega
        rw [hem,card_empty]
        omega
    · exact low51 hf hi hj he hd (le_of_not_gt hn)

end Sub.S10144
