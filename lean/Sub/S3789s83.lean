import Mathlib
import Audit.A3789
import Audit.A3789s83

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3789s83

open Audit.A3789 Audit.A3789s83 Finset
open scoped Classical

private theorem labels {X C : Type} [Fintype X] [DecidableEq X] [Fintype C]
    {V W : Type*} (e : X ≃ V) (f : C ≃ W) (G : SimpleGraph X) (H : C → C → Prop)
    (L : LGraph V) (K : LGraph W)
    (he : ∀ a b, G.Adj a b ↔ L.Adj (e a) (e b))
    (hf : ∀ a b, H a b ↔ K.Adj (f a) (f b)) :
    homN G H = homCount L K := by
  let r := e.arrowCongr f
  have proj (g : X → C) (i : X) : r g (e i) = f (g i) := by simp [r]
  have corr (g : X → C) :
      homRule G H g ↔ ∀ i j, L.Adj i j → K.Adj (r g i) (r g j) := by
    constructor
    · intro h i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [proj,proj,← he,← hf]
      exact h i j
    · intro h i j a
      apply (hf _ _).mpr
      rw [← proj,← proj]
      exact h _ _ ((he i j).mp a)
  calc
    _ = Nat.card {g : X → C // homRule G H g} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      rfl
    _ = _ := Nat.card_congr (r.subtypeEquiv corr)

private theorem bipLabel {C : Type} [Fintype C] {W : Type*} (f : C ≃ W)
    (H : C → C → Prop) (K : LGraph W) (hf : ∀ a b, H a b ↔ K.Adj (f a) (f b))
    (m n : ℕ) : homN (completeK m n) H = homCount (completeBipartite m n) K := by
  apply labels (Equiv.refl _) f _ _ _ _ _ hf
  intro a b
  cases a <;> cases b <;> simp [completeK,crossG,completeBipartite]

private theorem swapK {W : Type*} (K : LGraph W) (m n : ℕ) :
    homCount (completeBipartite m n) K = homCount (completeBipartite n m) K := by
  let e := Equiv.sumComm (Fin m) (Fin n)
  have adj (i j) : (completeBipartite m n).Adj i j ↔
      (completeBipartite n m).Adj (e i) (e j) := by
    cases i <;> cases j <;> simp [e,completeBipartite]
  unfold homCount
  apply Nat.card_congr
  apply (e.arrowCongr (Equiv.refl W)).subtypeEquiv
  intro g
  constructor
  · intro h i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simpa [← adj] using h i j
  · intro h i j a
    simpa using h _ _ ((adj _ _).mp a)

private theorem triangles {X : Type} {V : Type*} (e : X ≃ V)
    (G : SimpleGraph X) (L : SimpleGraph V)
    (he : ∀ a b, G.Adj a b ↔ L.Adj (e a) (e b)) :
    triangleFree G ↔ TriangleFree L := by
  constructor
  · intro h i j k _ _ _
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨k,rfl⟩ := e.surjective k
    rw [← he, ← he, ← he]
    exact fun u v => h j i k u.symm v
  · intro h j i k a b c
    have u := (he _ _).mp a.symm
    have v := (he _ _).mp b
    have w := (he _ _).mp c
    exact h _ _ _ u.ne v.ne w.ne u v w

private theorem degrees {X : Type} [Fintype X] {V : Type*} [Fintype V] (e : X ≃ V)
    (G : SimpleGraph X) (L : SimpleGraph V) [DecidableRel L.Adj]
    (he : ∀ a b, G.Adj a b ↔ L.Adj (e a) (e b)) (i : X) :
    deg G univ i = L.degree (e i) := by
  rw [deg,nb,← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij' (fun x _ => e x) (fun y _ => e.symm y) ?_ ?_
    (fun x _ => e.symm_apply_apply x) (fun y _ => e.apply_symm_apply y)
  · intro x hx
    exact (L.mem_neighborFinset _ _).mpr ((he _ _).mp (mem_filter.mp hx).2)
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,(he _ _).mpr ?_⟩
    simpa using (L.mem_neighborFinset _ _).mp hy

private theorem flatten {X : Type} [Fintype X] (G : SimpleGraph X) (w : X → X → ℝ) :
    onEdges G univ w =
    ∏ p ∈ univ.filter (fun p : X × X => G.Adj p.1 p.2 ∧ earlier p.1 p.2), w p.1 p.2 := by
  unfold onEdges nb
  rw [prod_filter, ← univ_product_univ, prod_product]
  apply prod_congr rfl
  intro x _
  rw [filter_filter,prod_filter]

private theorem edges {X : Type} [Fintype X] {V : Type*} [Fintype V] [LinearOrder V]
    (e : X ≃ V) (G : SimpleGraph X) (L : SimpleGraph V) [DecidableRel L.Adj]
    (he : ∀ a b, G.Adj a b ↔ L.Adj (e a) (e b))
    (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) :
    onEdges G univ (fun i j => w (e i) (e j)) =
    ∏ p ∈ univ.filter (fun p : V × V => L.Adj p.1 p.2 ∧ p.1 < p.2), w p.1 p.2 := by
  rw [flatten]
  let toR (p : X × X) :=
    if e p.1 < e p.2 then (e p.1,e p.2) else (e p.2,e p.1)
  let toL (p : V × V) :=
    if earlier (e.symm p.1) (e.symm p.2) then (e.symm p.1,e.symm p.2)
    else (e.symm p.2,e.symm p.1)
  have back (u v : V) (a : L.Adj u v) : G.Adj (e.symm u) (e.symm v) :=
    (he _ _).mpr (by simpa using a)
  have rev (i j : X) (a : G.Adj i j) : ¬ earlier i j → earlier j i :=
    fun h => lt_of_le_of_ne (le_of_not_gt h) ((Fintype.equivFin X).injective.ne a.ne.symm)
  refine prod_bij' (fun p _ => toR p) (fun p _ => toL p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    have a := (he i j).mp (mem_filter.mp h).2.1
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases h : e i < e j
    · simpa only [toR,if_pos h] using And.intro a h
    · simpa only [toR,if_neg h] using And.intro a.symm (lt_of_le_of_ne (le_of_not_gt h) a.ne.symm)
  · rintro ⟨i,j⟩ h
    have a := back i j (mem_filter.mp h).2.1
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases h : earlier (e.symm i) (e.symm j)
    · simpa only [toL,if_pos h] using And.intro a h
    · simpa only [toL,if_neg h] using And.intro a.symm (rev _ _ a h)
  · rintro ⟨i,j⟩ h
    have b : earlier i j := (mem_filter.mp h).2.2
    have bn : ¬ earlier j i := not_lt.mpr (le_of_lt b)
    by_cases p : e i < e j <;> simp [toR,toL,p,b,bn]
  · rintro ⟨i,j⟩ h
    have b : i < j := (mem_filter.mp h).2.2
    by_cases p : earlier (e.symm i) (e.symm j) <;> simp [toR,toL,p,b,not_lt.mpr b.le]
  · rintro ⟨i,j⟩ _
    by_cases p : e i < e j <;> simp [toR,p,hs]

private theorem bounds {X C : Type} [Fintype X] [DecidableEq X] [Fintype C]
    {V W : Type*} [Fintype V] [LinearOrder V]
    (e : X ≃ V) (f : C ≃ W) (G : SimpleGraph X) (H : C → C → Prop)
    (L : SimpleGraph V) [DecidableRel L.Adj] (K : LGraph W)
    (he : ∀ a b, G.Adj a b ↔ L.Adj (e a) (e b))
    (hf : ∀ a b, H a b ↔ K.Adj (f a) (f b)) :
    ((homN G H : ℝ) ≤ onEdges G univ (fun i j =>
      (homN (completeK (deg G univ i) (deg G univ j)) H : ℝ) ^
      (1 / ((deg G univ i : ℝ) * (deg G univ j : ℝ))))) ↔
    ((homCount (toLGraph L) K : ℝ) ≤
      ∏ p ∈ univ.filter (fun p : V × V => L.Adj p.1 p.2 ∧ p.1 < p.2),
        (homCount (completeBipartite (L.degree p.1) (L.degree p.2)) K : ℝ) ^
        (1 / ((L.degree p.1 : ℝ) * (L.degree p.2 : ℝ)))) := by
  let w := fun i j => (homCount (completeBipartite (L.degree i) (L.degree j)) K : ℝ) ^
        ((1 : ℝ) / ((L.degree i : ℝ) * (L.degree j : ℝ)))
  have hs (x y) : w x y = w y x := by
    unfold w
    rw [swapK K (L.degree x) (L.degree y),mul_comm]
  rw [labels e f G H (toLGraph L) K he hf,← edges e G L he w hs]
  apply iff_of_eq
  apply congrArg ((homCount (toLGraph L) K : ℝ) ≤ ·)
  apply congrArg (onEdges G univ)
  funext i j
  rw [bipLabel f H K hf, degrees e G L he i, degrees e G L he j]

universe u v

theorem solution : Audit.A3789.claim_83 ↔ Audit.A3789s83.claim_1.{u,v} := by
  constructor
  · intro h V W _ _ _ _ L _ K ht
    let e := (Fintype.equivFin V).symm
    let f := (Fintype.equivFin W).symm
    let G := L.comap e
    let H := fun i j => K.Adj (f i) (f j)
    have he : ∀ a b, G.Adj a b ↔ L.Adj (e a) (e b) := fun _ _ => Iff.rfl
    have hs : Std.Symm H := ⟨fun i j => K.symm_adj (f i) (f j)⟩
    apply (bounds e f G H L K he (fun _ _ => Iff.rfl)).mp
    exact h _ _ G H hs ((triangles e G L he).mpr ht)
  · intro h X C _ _ _ G H hs ht
    let e : X ≃ ULift.{u} X := Equiv.ulift.symm
    let f : C ≃ ULift.{v} C := Equiv.ulift.symm
    let L := G.comap e.symm
    let K : LGraph (ULift.{v} C) := ⟨fun a b => H (f.symm a) (f.symm b),
      fun a b => hs.symm (f.symm a) (f.symm b)⟩
    let z := Fintype.equivFin (ULift.{u} X)
    letI : LinearOrder (ULift.{u} X) := LinearOrder.lift' z z.injective
    have he : ∀ a b, G.Adj a b ↔ L.Adj (e a) (e b) := fun _ _ => Iff.rfl
    apply (bounds e f G H L K he (fun _ _ => Iff.rfl)).mpr
    exact h _ _ L K ((triangles e G L he).mp ht)

end Sub.S3789s83
