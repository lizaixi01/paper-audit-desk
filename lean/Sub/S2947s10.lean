import Mathlib
import Audit.A2947
import Audit.A2947s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s10

open Finset Audit.A2947 Audit.A2947s10
variable {n : ℕ}

private def idx (x : Fin n) := x.val+1
private theorem inj : Function.Injective (@idx n) := by
  intro i j he
  exact Fin.ext (Nat.succ.inj he)
private theorem irange (i : Fin n) : idx i ∈ Icc 1 n := mem_Icc.mpr ⟨by unfold idx;omega,i.isLt⟩
private theorem iright {x : ℕ} (hx : x ∈ Icc 1 n) : ∃ i : Fin n, idx i = x := by
  rw [mem_Icc] at hx
  exact ⟨⟨x-1,by omega⟩,Nat.sub_add_cancel hx.1⟩

private def liftS (s : Finset (Fin n)) := s.image idx
private theorem lifted (s : Finset (Fin n)) (x : Fin n) : idx x ∈ liftS s ↔ x ∈ s := by
  simp [liftS,mem_image,inj.eq_iff]
private theorem pull {s : Finset ℕ} (h : s ⊆ Icc 1 n) : ∃ u : Finset (Fin n), s = liftS u := by
  refine ⟨univ.filter (fun i => idx i ∈ s),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,rfl⟩ := iright (h hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
private theorem lc (s : Finset (Fin n)) : (liftS s).card = s.card :=
  card_image_of_injective _ inj

private theorem rtl (q : Equiv.Perm (Fin n)) : RTLMaxFin q = rlmPos q := by
  ext i
  simp only [RTLMaxFin,rlmPos,mem_filter,mem_univ,true_and,isRLMaxPos,
      card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro h j hj
    exact lt_of_le_of_ne (le_of_not_gt (fun he => h j ⟨hj,he⟩)) (q.injective.ne hj.ne')
  · exact fun h j he => (h j he.1).not_gt he.2

private theorem symEq (M I : Finset (Fin n)) (q : Equiv.Perm (Fin n)) :
    InSymNMI n (liftS M) (liftS I) q ↔ inSnMI M I q := by
  have hv : RTLMaxValues q = liftS (rlmVal q) := by
    unfold RTLMaxValues liftS rlmVal
    rw [image_image,rtl]
    rfl
  have hp : RTLMaxPositions q = liftS (rlmPos q) := by rw [RTLMaxPositions,rtl];rfl
  have linj : Function.Injective (@liftS n) := image_injective inj
  rw [InSymNMI,hv,hp,inSnMI,linj.eq_iff,linj.eq_iff,and_comm]

private theorem plusI (q : Equiv.Perm (Fin n)) (i j : Fin n) :
    (idx (q i),idx (q j)) ∈ IPlus q ↔
      i < j ∧ q j < q i ∧ ∃ r, j < r ∧ q i < q r := by
  simp only [IPlus,mem_image, Prod.exists,mem_filter,mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,r,⟨h₁,h₂,h₃,h₄⟩,ea,eb⟩
    obtain rfl := q.injective (inj ea)
    obtain rfl := q.injective (inj eb)
    exact ⟨h₁,h₃,r,h₂,h₄⟩
  · rintro ⟨h₁,h₃,r,h₂,h₄⟩
    exact ⟨i,j,r,⟨h₁,h₂,h₃,h₄⟩,rfl,rfl⟩

private theorem plusA (q : Equiv.Perm (Fin n)) (i j : Fin n) :
    (idx (q i),idx (q j)) ∈ APlus q ↔
      i < j ∧ q i < q j ∧ ∃ r, j < r ∧ q j < q r := by
  simp only [APlus,mem_image, Prod.exists,mem_filter,mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,r,⟨h₁,h₂,h₃,h₄⟩,ea,eb⟩
    obtain rfl := q.injective (inj ea)
    obtain rfl := q.injective (inj eb)
    exact ⟨h₁,h₃,r,h₂,h₄⟩
  · rintro ⟨h₁,h₃,r,h₂,h₄⟩
    exact ⟨i,j,r,⟨h₁,h₂,h₃,h₄⟩,rfl,rfl⟩

private theorem cin (q : Equiv.Perm (Fin n)) (y : Fin n) :
    Audit.A2947.ciVal q y = Audit.A2947s10.ciVal q (idx y) := by
  have e (x : Fin n) : isInIPlus q y x ↔ (idx y,idx x) ∈ IPlus q := by
    obtain ⟨i,rfl⟩ := q.surjective y
    obtain ⟨j,rfl⟩ := q.surjective x
    rw [plusI, isInIPlus, q.symm_apply_apply, q.symm_apply_apply]
    constructor
    · rintro ⟨h₁,h₂,z,h₃,h₄⟩
      exact ⟨h₂,h₁,q.symm z,h₃, by simpa⟩
    · rintro ⟨h₂,h₁,r,h₃,h₄⟩
      exact ⟨h₁,h₂,q r,by simpa,h₄⟩
  unfold Audit.A2947.ciVal Audit.A2947s10.ciVal
  apply card_bij (fun x _ => idx x)
  · intro x hx
    exact mem_filter.mpr ⟨irange x, (e x).mp (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ he => inj he
  · intro y hy
    obtain ⟨x,rfl⟩ := iright (mem_filter.mp hy).1
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(e x).mpr (mem_filter.mp hy).2⟩,rfl⟩

private theorem can (q : Equiv.Perm (Fin n)) (y : Fin n) :
    Audit.A2947.caVal q y = Audit.A2947s10.caVal q (idx y) := by
  have e (x : Fin n) : isInAPlus q x y ↔ (idx x,idx y) ∈ APlus q := by
    obtain ⟨i,rfl⟩ := q.surjective x
    obtain ⟨j,rfl⟩ := q.surjective y
    rw [plusA, isInAPlus, q.symm_apply_apply, q.symm_apply_apply]
    constructor
    · rintro ⟨h₁,h₂,z,h₃,h₄⟩
      exact ⟨h₂,h₁,q.symm z,h₃, by simpa⟩
    · rintro ⟨h₂,h₁,r,h₃,h₄⟩
      exact ⟨h₁,h₂,q r,by simpa,h₄⟩
  unfold Audit.A2947.caVal Audit.A2947s10.caVal
  apply card_bij (fun x _ => idx x)
  · intro x hx
    exact mem_filter.mpr ⟨irange x, (e x).mp (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ he => inj he
  · intro y hy
    obtain ⟨x,rfl⟩ := iright (mem_filter.mp hy).1
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(e x).mpr (mem_filter.mp hy).2⟩,rfl⟩

private theorem minus (q : Equiv.Perm (Fin n)) (i j : Fin n) :
    (idx (q i),idx (q j)) ∈ AMinus q ↔
      i < j ∧ q i < q j ∧ ¬ ∃ r, j < r ∧ q j < q r := by
  have hm : (idx (q i),idx (q j)) ∈ NonInvPairs q ↔ i < j ∧ q i < q j := by
    simp only [NonInvPairs,mem_image, Prod.exists,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨a,b,h,ea,eb⟩
      obtain rfl := q.injective (inj ea)
      obtain rfl := q.injective (inj eb)
      exact h
    · exact fun h => ⟨i,j,h,rfl,rfl⟩
  rw [AMinus,mem_filter,hm,plusA]
  constructor
  · exact fun ⟨⟨a,b⟩,h⟩ => ⟨a,b,fun e => h ⟨a,b,e⟩⟩
  · exact fun ⟨a,b,h⟩ => ⟨⟨a,b⟩,fun e => h e.2.2⟩

private theorem topbox {s : Finset (Fin n)} (hc : s.card = 2) (x : Fin n) :
    boxCoord s hc x = 2 ↔ ∀ y ∈ s, y < x := by
  rw [← card_filter_eq_iff, Fin.ext_iff]
  unfold boxCoord
  change (s.filter (· < x)).card = 2 ↔ _
  rw [hc]

private theorem two {s : Finset (Fin n)} (hc : s.card = 2) (q : Equiv.Perm (Fin n)) :
    let i := s.orderEmbOfFin hc 0
    let j := s.orderEmbOfFin hc 1
    isMeshOcc pat12 {(2,2)} q s ↔ q i < q j ∧ ¬ ∃ r, j < r ∧ q j < q r := by
  let i := s.orderEmbOfFin hc 0
  let j := s.orderEmbOfFin hc 1
  have hij : i < j := (s.orderEmbOfFin hc).strictMono (by decide)
  have hmem (x : Fin n) : x ∈ s ↔ x = i ∨ x = j := by
    have h := s.image_orderEmbOfFin_univ hc
    have hp : x ∈ (univ.image (s.orderEmbOfFin hc)) ↔ x = i ∨ x = j := by
      simp only [mem_image,mem_univ,true_and,Fin.exists_fin_two,i,j,eq_comm]
    rw [h] at hp
    exact hp
  have ht : (s.image q).card = 2 := by rw [card_image_of_injective _ q.injective, hc]
  constructor
  · rintro ⟨_,hr,he⟩
    have hq : q i < q j := (hr 0 1).mpr (by exact (show (0 : Fin 2) < 1 by decide))
    refine ⟨hq,?_⟩
    rintro ⟨r,hr₁,hr₂⟩
    have hn : r ∉ s := by
      rw [hmem]
      exact not_or.mpr ⟨(hij.trans hr₁).ne',hr₁.ne'⟩
    apply he r hn
    rw [mem_singleton,Prod.mk.injEq,topbox hc,topbox ht]
    constructor
    · intro y hy
      rcases (hmem y).mp hy with rfl | rfl
      · exact hij.trans hr₁
      · exact hr₁
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rcases (hmem x).mp hx with rfl | rfl
      · exact hq.trans hr₂
      · exact hr₂
  · rintro ⟨hq,hno⟩
    refine ⟨hc,?_,?_⟩
    · have hm : StrictMono (fun t => q (s.orderEmbOfFin hc t)) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro t
        fin_cases t
        exact hq
      exact fun _ _ => hm.lt_iff_lt
    · intro r _ hr
      rw [mem_singleton,Prod.mk.injEq,topbox hc,topbox ht] at hr
      have hj : j ∈ s := s.orderEmbOfFin_mem hc 1
      exact hno ⟨r,hr.1 j hj,hr.2 (q j) (mem_image_of_mem q hj)⟩

private theorem minus_card (q : Equiv.Perm (Fin n)) : AMinusCount q = (AMinus q).card := by
  let src := meshOccs 2 pat12 {(2,2)} n q
  have c {s : Finset (Fin n)} (h : s ∈ src) : s.card = 2 := (mem_powersetCard.mp (mem_filter.mp h).1).2
  change src.card = (AMinus q).card
  apply card_bij (fun s h => (idx (q (s.orderEmbOfFin (c h) 0)),idx (q (s.orderEmbOfFin (c h) 1))))
  · intro s hs
    exact (minus q _ _).mpr ⟨(s.orderEmbOfFin (c hs)).strictMono (by decide),
      (two (c hs) q).mp (mem_filter.mp hs).2⟩
  · intro s hs t ht he
    rw [Prod.mk.injEq] at he
    have h : (s.orderEmbOfFin (c hs) : Fin 2 → Fin n) = t.orderEmbOfFin (c ht) := by
      funext i
      fin_cases i
      · exact q.injective (inj he.1)
      · exact q.injective (inj he.2)
    exact (s.image_orderEmbOfFin_univ (c hs)).symm.trans
      ((congrArg (fun a : Fin 2 → Fin n => univ.image a) h).trans (t.image_orderEmbOfFin_univ (c ht)))
  · intro z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    change (idx (q i),idx (q j)) ∈ AMinus q at hz
    obtain ⟨hij,hq,hr⟩ := (minus q i j).mp hz
    let a : Fin 2 → Fin n := ![i,j]
    let s := univ.image a
    have ha : StrictMono a := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro x
      fin_cases x
      exact hij
    have hc : s.card = 2 := by
      unfold s
      rw [card_image_of_injective _ ha.injective,card_univ,Fintype.card_fin]
    have he := orderEmbOfFin_unique hc (fun i => mem_image_of_mem _ (mem_univ i)) ha
    have e0 : s.orderEmbOfFin hc 0 = i := (congrFun he 0).symm
    have e1 : s.orderEmbOfFin hc 1 = j := (congrFun he 1).symm
    have hs : s ∈ src := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,(two hc q).mpr ?_⟩
      simpa only [e0,e1] using And.intro hq hr
    refine ⟨s,hs,?_⟩
    change (idx (q (s.orderEmbOfFin hc 0)),idx (q (s.orderEmbOfFin hc 1))) = (idx (q i),idx (q j))
    rw [e0,e1]

private theorem rel (M : Finset (Fin n)) (p q : Equiv.Perm (Fin n)) :
    (∀ y : Fin n, y ∉ M → Audit.A2947.caVal p y = Audit.A2947.ciVal q y ∧
       Audit.A2947.ciVal p y = Audit.A2947.caVal q y) ↔
    (∀ y ∈ Icc 1 n, y ∉ liftS M →
       Audit.A2947s10.caVal p y = Audit.A2947s10.ciVal q y ∧
       Audit.A2947s10.ciVal p y = Audit.A2947s10.caVal q y) := by
  simp only [can,cin]
  constructor
  · intro h y hy hn
    obtain ⟨i,rfl⟩ := iright hy
    exact h i (fun he => hn ((lifted M i).mpr he))
  · exact fun h y hy => h (idx y) (irange y) (fun he => hy ((lifted M y).mp he))

private theorem topmem (hn : 1 ≤ n) (s : Finset (Fin n)) :
    n ∈ liftS s ↔ (⟨n-1, by omega⟩ : Fin n) ∈ s := by
  have h : idx (⟨n-1, by omega⟩ : Fin n) = n := Nat.sub_add_cancel hn
  simpa only [h] using lifted s ⟨n-1,by omega⟩

private theorem sub (s : Finset (Fin n)) : liftS s ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact irange i

theorem solution : Audit.A2947.claim_10 ↔ Audit.A2947s10.claim_1 := by
  classical
  unfold Audit.A2947.claim_10 Audit.A2947s10.claim_1 SymMI
  constructor
  · intro h m M I hm hi he hn
    have hm' := mem_inter.mp hn
    have hn' := (mem_Icc.mp (hm hm'.1)).1
    obtain ⟨U,rfl⟩ := pull hm
    obtain ⟨V,rfl⟩ := pull hi
    rw [lc,lc] at he
    obtain ⟨f,hf,hff,hs,hc⟩ := h m hn' U V he
      ((topmem hn' U).mp hm'.1) ((topmem hn' V).mp hm'.2)
    let S := {q : Equiv.Perm (Fin m) // InSymNMI m (liftS U) (liftS V) q}
    let g : S → S := fun x => ⟨f x.1, (symEq U V _).mpr (hf _ ((symEq U V _).mp x.2))⟩
    refine ⟨g,?_,?_⟩
    · intro x
      exact Subtype.ext (hff x.1 ((symEq U V _).mp x.2))
    · intro x
      have hx := (symEq U V x.1).mp x.2
      refine ⟨(rel U x.1 (f x.1)).mp (hs _ hx),?_⟩
      exact (minus_card (f x.1)).symm.trans ((hc _ hx).trans (minus_card x.1))
  · intro h m hm U V he hu hv
    obtain ⟨g,hg,hs⟩ := h m (liftS U) (liftS V) (sub U) (sub V)
      (by rw [lc,lc,he]) (mem_inter.mpr ⟨(topmem hm U).mpr hu,(topmem hm V).mpr hv⟩)
    let f : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) := fun x =>
      if hx : inSnMI U V x then (g ⟨x,(symEq U V x).mpr hx⟩).1 else x
    have eq (x : Equiv.Perm (Fin m)) (hx : inSnMI U V x) :
        f x = (g ⟨x,(symEq U V x).mpr hx⟩).1 := by simp only [f,dite_eq_left hx]
    have hf (x : Equiv.Perm (Fin m)) (hx : inSnMI U V x) : inSnMI U V (f x) := by
      rw [eq x hx]
      exact (symEq U V _).mp (g ⟨x,(symEq U V x).mpr hx⟩).2
    refine ⟨f,hf,?_,?_,?_⟩
    · intro x hx
      rw [eq _ (hf _ hx)]
      simp only [eq x hx]
      exact congrArg Subtype.val (hg ⟨x,(symEq U V x).mpr hx⟩)
    · intro x hx
      rw [eq x hx]
      exact (rel U x _).mpr (hs ⟨x,(symEq U V x).mpr hx⟩).1
    · intro x hx
      rw [eq x hx,minus_card,minus_card]
      exact (hs ⟨x,(symEq U V x).mpr hx⟩).2

end Sub.S2947s10
