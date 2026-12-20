import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s6

open Classical
noncomputable def dist {K W : Type} [Field K] [AddCommGroup W] [Module K W] (U V : Submodule K W) : ℕ :=
  Module.finrank K ↥(U ⊔ V)-Module.finrank K ↥(U ⊓ V)
def grass {K W : Type} [Field K] [AddCommGroup W] [Module K W] (l : ℕ) :=
  {V : Submodule K W // Module.finrank K V=l}
def ball {K W : Type} [Field K] [AddCommGroup W] [Module K W] (U : Submodule K W) (l s : ℕ) :=
  {V : Submodule K W // Module.finrank K V=l ∧ dist V U≤2*s}
noncomputable def gauss (q N l : ℕ) : ℝ :=
  if l≤N then ∏ i∈Finset.range l,((q:ℝ)^(N-l+(i+1))-1)/((q:ℝ)^(i+1)-1) else 0
def constantDim {K W : Type} [Field K] [AddCommGroup W] [Module K W] (C : Finset (Submodule K W)) (l : ℕ) : Prop :=
  ∀ U∈C,Module.finrank K U=l
def separated {K W : Type} [Field K] [AddCommGroup W] [Module K W] (C : Finset (Submodule K W)) (D : ℕ) : Prop :=
  ∀ U∈C,∀ V∈C,U≠V → D≤dist U V
def exactDistance {K W : Type} [Field K] [AddCommGroup W] [Module K W] (C : Finset (Submodule K W)) (D : ℕ) : Prop :=
  separated C D ∧ ∃ U∈C,∃ V∈C,U≠V ∧ dist U V=D
noncomputable def printedMiddle (q N l t : ℕ) : Option ℝ :=
  let denom := (((t-1:ℕ):ℝ)*(q:ℝ)^((t-1)^2)*gauss q l t*gauss q (N-l) (t-1))
  if denom=0 then none else some (gauss q N l/denom)
def claim_1 : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N l t D : ℕ) (U : Submodule K W) (C : Finset (Submodule K W)),
      Module.finrank K W=N → Module.finrank K U=l → 0 < t → t≤l →
      constantDim C l → exactDistance C D → 2*t≤D →
      let q := Fintype.card K
      let s := (t-1)/2
      let Gc := (Nat.card (grass (K:=K) (W:=W) l):ℝ)
      let u := (Nat.card (ball U l s):ℝ)
      let w := (Nat.card (ball U l (t-1)):ℝ)
      let p := (q:ℝ)^(s^2)*gauss q l s*gauss q (N-l) s
      ((C.card:ℝ)≤Gc/u ∧ Gc/u=gauss q N l/u ∧
        gauss q N l/u<gauss q N l/p ∧ gauss q N l/p<4*(q:ℝ)^((l-s)*(N-s-l))) ∧
      ∃ C' : Finset (Submodule K W),C'.Nonempty ∧ constantDim C' l ∧ separated C' (2*t) ∧
        Gc/w≤(C.card:ℝ) ∧ Gc/w=gauss q N l/w ∧
        (1/((16:ℝ)*t))*(q:ℝ)^((l-t+1)*(N-t-l+1))<(C.card:ℝ) ∧
        (1/((16:ℝ)*t))*(q:ℝ)^((l-t+1)*(N-t-l+1))<(C'.card:ℝ) ∧
        ∀ (middle : ℝ),printedMiddle q N l t=some middle →
          (1/((16:ℝ)*t))*(q:ℝ)^((l-t+1)*(N-t-l+1)) < middle ∧ middle < gauss q N l/w

end Audit.A3804s6
