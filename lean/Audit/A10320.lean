import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10320

open Finset SimpleGraph
open scoped Classical

abbrev Vtx (n : ℕ) := Fin n
abbrev Graph (n : ℕ) := SimpleGraph (Vtx n)
abbrev Edge (n : ℕ) := Sym2 (Vtx n)
variable {n m k : ℕ}

noncomputable def comps (G : Graph n) : Finset G.ConnectedComponent :=
  Set.toFinset Set.univ
noncomputable def sizes (G : Graph n) : Multiset ℕ :=
  (comps G).val.map fun C => Nat.card C.supp
noncomputable def sub (A : Finset (Edge n)) : Graph n := fromEdgeSet (↑A : Set (Edge n))
noncomputable def πS (A : Finset (Edge n)) := sizes (sub A)
noncomputable def cuts (G : Graph n) (A : Finset (Edge n)) := πS (G.edgeFinset \ A)

-- Here X is expressed by its coordinates in the p-basis of Theorem 1.5.
noncomputable def fiber (G : Graph n) (p : Multiset ℕ) :=
  G.edgeFinset.powerset.filter fun s => πS s=p
noncomputable def powerCoeff (G : Graph n) (p : Multiset ℕ) : ℤ :=
  ∑ s ∈ fiber G p, (-1:ℤ)^s.card
noncomputable def cutCount (G : Graph n) (p : Multiset ℕ) :=
  (G.edgeFinset.powerset.filter fun s => cuts G s=p).card

variable {G H : Graph n} {A : Finset (Edge n)} {u v w z : Vtx n}

theorem subExactly (u : A ⊆ G.edgeFinset) : (sub A).edgeSet = ↑A := by
  rw [sub,edgeSet_fromEdgeSet]
  ext e
  exact ⟨And.left,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (u h))⟩⟩

theorem sizeCount (G : Graph n) :
    (sizes G).card=Nat.card G.ConnectedComponent := by
  rw [sizes,Multiset.card_map]
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  change (comps G).card=_
  rw [show comps G = univ by ext;simp [comps],card_univ,Nat.card_eq_fintype_card]

theorem forestCount (a : G.IsAcyclic) (u : A ⊆ G.edgeFinset) :
    A.card + (πS A).card=n := by
  have h : (sub A).IsAcyclic := by
    apply a.comap (f:=⟨id,?_⟩) Function.injective_id
    intro i j e
    exact G.mem_edgeSet.mp (mem_edgeFinset.mp (u ((fromEdgeSet_adj _).mp e).1))
  have c := h.ncard_edgeSet_add_card_connectedComponent
  rw [subExactly u,Set.ncard_coe_finset,Nat.card_eq_fintype_card (α:=Vtx n),Fintype.card_fin] at c
  rwa [πS,sizeCount]

theorem fiberCoeff (p : Multiset ℕ) (a : G.IsAcyclic) :
    powerCoeff G p=(fiber G p).card * (-1:ℤ)^(n-p.card) := by
  have w (s) (h : s ∈ fiber G p) : (-1:ℤ)^s.card=(-1:ℤ)^(n-p.card) := by
    obtain ⟨b,rfl⟩ := mem_filter.mp h
    have := forestCount a (mem_powerset.mp b)
    congr 1;omega
  rw [powerCoeff,sum_congr rfl w,sum_const,nsmul_eq_mul]



theorem cutFiber (G : Graph n) (p : Multiset ℕ) : cutCount G p=(fiber G p).card := by
  have back {s : Finset (Edge n)} (h : s ⊆ G.edgeFinset) : G.edgeFinset \ (G.edgeFinset \ s)=s := by
    ext; simp only [mem_sdiff];grind
  apply card_bij' (fun s _ => G.edgeFinset \ s) (fun s _ => G.edgeFinset \ s)
  · intro s h
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(mem_filter.mp h).2⟩
  · intro s h
    obtain ⟨u,rfl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      by rw [cuts,back (mem_powerset.mp u)]⟩
  all_goals exact fun _ h => back (mem_powerset.mp (mem_filter.mp h).1)

def part (n : ℕ) (p : Multiset ℕ) : Prop :=
  p.sum=n ∧ ∀ i ∈ p, 0 < i

theorem sizesPart (G : Graph n) : part n (sizes G) := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold part sizes
  rw [show comps G = univ by ext; simp [comps]]
  constructor
  · change (∑ C : G.ConnectedComponent, Nat.card C.supp) = n
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α:=Vtx n), Fintype.card_fin] using
      G.sum_connectedComponent_ncard_supp
  · intro i h
    obtain ⟨C,_,rfl⟩ := Multiset.mem_map.mp h
    exact (Set.ncard_pos (Set.toFinite C.supp)).mpr C.nonempty_supp

theorem fiberPart {p : Multiset ℕ} (hp : 0 < (fiber G p).card) : part n p := by
  obtain ⟨s,h⟩ := card_pos.mp hp
  rw [← (mem_filter.mp h).2]
  exact sizesPart (sub s)

theorem noFiber {p : Multiset ℕ} (h : ¬ part n p) : (fiber G p).card = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => h (fiberPart hp))

-- [REPAIR] TYPO_FIX: L1971 repeats θ_F on the right. For S ⊆ E(H)
-- take θ_H(S), since L1135–1136 and L1967 complement in the same forest.
-- Compare coefficients in the p-basis (L330, L342) with no equal-order
-- assumption. As printed, on the right we test only partitions of |V(F)|.
def claim_1 : Prop :=
  ∀ n m (F : Graph n) (H : Graph m), F.IsAcyclic → H.IsAcyclic →
    (powerCoeff F = powerCoeff H ↔ ∀ p, part n p → cutCount F p=cutCount H p)

theorem prove_claim_1 : claim_1 := by
  intro n m F H a b
  simp only [cutFiber]
  let q := πS (∅ : Finset (Edge n))
  have hq : part n q := sizesPart _
  have pos : 0 < (fiber F q).card :=
    card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),rfl⟩⟩
  by_cases eq : n=m
  · subst m
    constructor
    · intro e p _
      have h := congrFun e p
      rw [fiberCoeff p a,fiberCoeff p b] at h
      exact_mod_cast mul_right_cancel₀ (by simp : (-1:ℤ)^(n-p.card) ≠ 0) h
    · intro e
      funext p
      rw [fiberCoeff p a,fiberCoeff p b]
      by_cases hp : part n p
      · rw [e p hp]
      · rw [noFiber hp, noFiber hp]
  have z : (fiber H q).card=0 := noFiber (fun h => eq (hq.1.symm.trans h.1))
  constructor
  · intro e
    have h := congrFun e q
    rw [fiberCoeff q a, fiberCoeff q b, z,Nat.cast_zero,zero_mul] at h
    have nz : ((fiber F q).card : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
    exact (mul_ne_zero nz (by simp) h).elim
  · intro e
    exact (pos.ne' ((e q hq).trans z)).elim

end Audit.A10320
