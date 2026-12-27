import Audit.A3307
import Audit.A3307s75
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10017

open Audit.A3307 Audit.A3307s75 Filter
open scoped Classical

def restrictPos (A : Set ℕ) : Set ℕ+ := {n | n.val ∈ A}
def forgetPos (x : ℕ+) : ℕ := x.val
theorem injPos : Function.Injective forgetPos := fun _ _ h => Subtype.ext h
def insertPos (A : Set ℕ+) : Set ℕ := forgetPos '' A

theorem posRoundtrip (A : Set ℕ+) : restrictPos (insertPos A) = A := by
  ext n
  exact ⟨fun ⟨m,hm,he⟩ => (show m = n from Subtype.ext he) ▸ hm,fun h => ⟨n,h,rfl⟩⟩

theorem cardInterval (A : Set ℕ) (n : ℕ) :
    (Set.Icc 1 (n+1) ∩ A).ncard = ((prefixN n).filter (· ∈ restrictPos A)).card := by
  let D := (prefixN n).filter (· ∈ restrictPos A)
  have he : Set.Icc 1 (n+1) ∩ A = forgetPos '' (D : Set ℕ+) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hy⟩,ha⟩
      let px : ℕ+ := ⟨x,hx⟩
      have hm : px ∈ prefixN n := Finset.mem_image.mpr
        ⟨x-1,Finset.mem_range.mpr (by omega),Subtype.ext (show x-1+1=x by omega)⟩
      have hp : px ∈ restrictPos A := ha
      have he : px ∈ D := by
        unfold D
        rw [Finset.mem_filter]
        exact ⟨hm,hp⟩
      exact ⟨px,he,rfl⟩
    · rintro ⟨m,hm,rfl⟩
      change m ∈ D at hm
      unfold D at hm
      obtain ⟨h,ha⟩ := Finset.mem_filter.mp hm
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      have hl := Finset.mem_range.mp hk
      exact ⟨⟨Nat.succ_pos k,Nat.succ_le_succ (Nat.le_of_lt_succ hl)⟩,ha⟩
  rw [he, Set.ncard_image_of_injective _ injPos,Set.ncard_coe_finset]

theorem prefixCard (n : ℕ) : (prefixN n).card = n+1 := by
  let f : ℕ → ℕ+ := fun k => ⟨k+1,k.succ_pos⟩
  change ((Finset.range (n+1)).image f).card = _
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro k j he
  exact Nat.succ.inj (congrArg forgetPos he)

theorem sameDens (A : Set ℕ) : upperDensityPos A ↔ 0 < upperD prefixN (restrictPos A) := by
  unfold upperDensityPos upperD
  rw [← Filter.limsup_nat_add (fun N : ℕ => ((Set.Icc 1 N ∩ A).ncard : ℝ) / (N : ℝ)) 1]
  simp only [cardInterval,prefixCard,proportion]

theorem largeTail (B : Set ℕ) (d : ℕ) (h : B.Infinite) :
    {x : ℕ+ | x.val + d ∈ B}.Infinite := by
  apply Set.Infinite.of_image (fun x : ℕ+ => x.val+d)
  apply (h.sdiff (Set.finite_Iic d)).mono
  rintro n ⟨hn,hd⟩
  have gt : d < n := not_le.mp hd
  refine ⟨⟨n-d,by omega⟩,?_,show n-d+d=n by omega⟩
  change n-d+d ∈ B
  rwa [Nat.sub_add_cancel gt.le]

theorem qSame : questionYesAffirmative ↔ ∀ A : Set ℕ+, 0 < upperD prefixN A → diagFree A := by
  constructor
  · intro h A hA
    have hn : upperDensityPos (insertPos A) := by rwa [sameDens,posRoundtrip]
    obtain ⟨t,B,hB,hD⟩ := h (insertPos A) hn
    let s : ℕ+ := ⟨t+2,by omega⟩
    refine ⟨s,_,largeTail B 1 hB,?_⟩
    intro b hb c hc hbc
    have hne : b.val+1 ≠ c.val+1 := fun he => hbc (Subtype.ext (Nat.succ.inj he))
    obtain ⟨u,hu,he⟩ := hD _ ⟨b.val+1,hb,c.val+1,hc,hne,rfl⟩
    have eq : u = s + (b+c) := by
      apply Subtype.ext
      change u.val = t + (b.val + 1 + (c.val + 1)) at he
      change u.val = t+2+(b.val+c.val)
      omega
    rwa [← eq]
  · intro h A hA
    obtain ⟨t,B,hB,hD⟩ := h _ ((sameDens A).mp hA)
    refine ⟨t.val,insertPos B,hB.image injPos.injOn,?_⟩
    rintro _ ⟨_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,hne,rfl⟩
    exact hD b hb c hc (fun he => hne (congrArg forgetPos he))

theorem erdosSame : erdosSumsetConjecture ↔ Audit.A3307.claim_1 := by
  constructor
  · intro h A hA
    have hn : upperDensityPos (insertPos A) := by rwa [sameDens,posRoundtrip]
    obtain ⟨B,C,hB,hC,hs⟩ := h (insertPos A) hn
    refine ⟨_,_,largeTail B 0 hB,largeTail C 0 hC,?_⟩
    intro b hb c hc
    obtain ⟨u,hu,he⟩ := hs _ ⟨b.val,hb,c.val,hc,rfl⟩
    exact (show u = b+c from Subtype.ext he) ▸ hu
  · intro h A hA
    obtain ⟨B,C,hB,hC,hs⟩ := h _ ((sameDens A).mp hA)
    refine ⟨insertPos B,insertPos C,hB.image injPos.injOn,hC.image injPos.injOn,?_⟩
    rintro _ ⟨_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,rfl⟩
    exact hs b hb c hc

theorem solution : Audit.A3307.claim_75 ↔ Audit.A3307s75.claim_1 := by
  constructor
  · intro h hq
    exact erdosSame.mpr (h (qSame.mp hq))
  · intro h hq
    exact erdosSame.mp (h (qSame.mpr hq))

end Sub.S10017
