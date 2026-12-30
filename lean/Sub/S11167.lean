import Audit.A10794
import Audit.A10794s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11167

open Audit.A10794 Audit.A10794s1 Module

variable {K : Type} [Field K] {n : ℕ} {S : Set (Space K n)}

theorem linear_iff : linearSet S ↔ paiIntroLinear S := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.e, a.zero, a.op, a.assoc, a.comm, fun x =>
      ⟨(a.comm _ _).trans (a.unit x), a.unit x⟩, a.two, a.shift⟩
  · rintro ⟨e, he, op, ha, hc, hu, ht, hs⟩
    exact ⟨⟨e, he, op, hc, ha, fun x => (hu x).2, ht, hs⟩⟩

theorem uniform_iff : uniformDistance S ↔ paiIntroEquidistant S := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x y h => hr x.val x.property y.val y.property (mt Subtype.ext h)⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x hx y hy h => hr ⟨x,hx⟩ ⟨y,hy⟩ (fun e => h (congrArg Subtype.val e))⟩

theorem min_set : paiIntroMinDist S = sInf (dValues S) := by
  unfold paiIntroMinDist
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨x,y,h,e⟩
    exact ⟨x.val,x.property,y.val,y.property,mt Subtype.ext h,e⟩
  · rintro ⟨x,hx,y,hy,h,e⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun k => h (congrArg Subtype.val k),e⟩

theorem max_set : paiIntroMaxDim S = sSup (dimValues S) := by
  unfold paiIntroMaxDim
  apply congrArg sSup
  ext d
  constructor
  · rintro ⟨x,e⟩
    exact ⟨x.val,x.property,e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨⟨x,hx⟩,e⟩

theorem upper (X : Space K n) : dimS X ≤ n := by
  simpa [dimS, Ambient] using Submodule.finrank_le X

theorem shift_dim (a : Addition S) (x y : S) (h : x.val ≠ y.val) :
    0 < ds x.val y.val ∧ ds x.val y.val ∈ dimValues S := by
  have hn : (a.op x y).val ≠ ⊥ := by
    intro he
    have hxy : a.op x y = a.e := Subtype.ext (he.trans a.zero.symm)
    have k := a.assoc x y y
    rw [hxy, a.comm a.e, a.unit, a.two, a.unit] at k
    exact h (congrArg Subtype.val k.symm)
  have hp : 0 < dimS (a.op x y).val := by
    simpa [dimS] using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
  have heq : ds x.val y.val = dimS (a.op x y).val := by
    rw [a.shift x y y, a.two, a.zero]
    rw [ds, inf_eq_right.mpr bot_le]
    simp [dimS]
  rw [heq]
  exact ⟨hp, _, (a.op x y).property, rfl⟩

theorem inside (h : linearSet S) {d : ℕ} (hd : d ∈ dValues S) :
    0 < d ∧ d ∈ dimValues S := by
  obtain ⟨a⟩ := h
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := hd
  exact shift_dim a ⟨x,hx⟩ ⟨y,hy⟩ hxy

theorem exists_d (h : linearSet S) (hn : S.Nontrivial) :
    ∃ δ, basuDistance S δ := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  have ne : (dValues S).Nonempty := ⟨_,x,hx,y,hy,hxy,rfl⟩
  have hd : IsLeast (dValues S) (sInf (dValues S)) := ⟨Nat.sInf_mem ne,fun _ => Nat.sInf_le⟩
  obtain ⟨hp, hm⟩ := inside h hd.1
  have bd : BddAbove (dimValues S) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨X,_,rfl⟩
    exact upper X
  have hl : IsGreatest (dimValues S) (sSup (dimValues S)) :=
    ⟨Nat.sSup_mem ⟨_,hm⟩ bd, fun _ => le_csSup bd⟩
  exact ⟨_,_,_,hd,hl,lt_of_lt_of_le hp (hl.2 hm),rfl⟩

theorem cast_value {δ : ℝ} (hd : basuDistance S δ) :
    (paiIntroNormalized S : ℝ) = δ := by
  obtain ⟨d,l,hd,hl,_,rfl⟩ := hd
  rw [paiIntroNormalized, min_set, max_set, hd.csInf_eq, hl.csSup_eq]
  push_cast
  rfl

theorem two_word (F : Type) [Field F] (m : ℕ) (hm : 0 < m) :
    ∃ C : Set (Space F m), linearSet C ∧ C.Nontrivial ∧ uniformDistance C := by
  classical
  let C : Set (Space F m) := {⊥,⊤}
  let z : C := ⟨⊥,by simp [C]⟩
  let t : C := ⟨⊤,by simp [C]⟩
  have hb : (⊥ : Space F m) ≠ ⊤ := by
    intro h
    have k := congrArg dimS h
    simp [dimS,Ambient] at k
    exact hm.ne k
  have ht : t ≠ z := fun e => hb (congrArg Subtype.val e.symm)
  have casesC : ∀ x : C, x = z ∨ x = t := by
    intro x
    rcases (show x.val = ⊥ ∨ x.val = ⊤ from x.property) with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  let op (x y : C) : C := if x = z then y else if y = z then x else z
  refine ⟨C, ?_, ⟨⊥,z.property,⊤,t.property,hb⟩, ?_⟩
  · refine ⟨⟨z, rfl, op, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x y
      rcases casesC x with rfl|rfl <;> rcases casesC y with rfl|rfl <;> simp [op,ht]
    · intro x y w
      rcases casesC x with rfl|rfl <;> rcases casesC y with rfl|rfl <;>
        rcases casesC w with rfl|rfl <;> simp [op,ht]
    · intro x
      rcases casesC x with rfl|rfl <;> simp [op,ht]
    · intro x
      rcases casesC x with rfl|rfl <;> simp [op,ht]
    · intro x y w
      have hdiag (X : Space F m) : ds X X = 0 := by
        rw [ds, inf_eq_left.mpr le_rfl, two_mul, Nat.sub_self]
      have hswap (X Y : Space F m) : ds X Y = ds Y X := by
        rw [ds, ds, inf_comm X Y, add_comm (dimS X)]
      rcases casesC x with rfl|rfl <;> rcases casesC y with rfl|rfl <;>
        rcases casesC w with rfl|rfl <;> simp only [op,ht,ite_false,ite_true,hdiag]
      all_goals exact hswap _ _
  · apply uniform_iff.mpr
    refine ⟨m,?_⟩
    intro x y h
    rcases casesC x with rfl|rfl <;> rcases casesC y with rfl|rfl
    · exact (h rfl).elim
    · change ds (⊥ : Space F m) ⊤ = m
      rw [ds, inf_eq_left.mpr le_top]
      simp [dimS,Ambient]
    · change ds (⊤ : Space F m) ⊥ = m
      rw [ds, inf_eq_right.mpr bot_le]
      simp [dimS,Ambient]
    · exact (h rfl).elim

theorem solution : Audit.A10794.claim_1 ↔ Audit.A10794s1.claim_1 := by
  constructor
  · intro h F _ _ m hm C hc hn hu
    have a := linear_iff.mpr hc
    obtain ⟨δ,hd⟩ := exists_d a hn
    have e := ((h F m).2.2 C a).2.2 δ hd
    have eq := e.2.2.2.2.mpr (uniform_iff.mpr hu)
    constructor
    · have k := (cast_value hd).trans eq
      apply (Rat.cast_injective (α := ℝ))
      push_cast
      exact k
    · intro D hl ht
      have b := linear_iff.mpr hl
      obtain ⟨τ,hτ⟩ := exists_d b ht
      have hv := ((h F m).2.2 D b).2.2 τ hτ
      have k : (paiIntroNormalized D : ℝ) ≤ (paiIntroNormalized C : ℝ) := by
        rw [cast_value hd,cast_value hτ,eq]
        exact hv.2.2.2.1
      exact_mod_cast k
  · intro h F _ _ m
    have maxpos (hm : 0 < m) : IsGreatest (basuValues F m) (1/2) := by
      obtain ⟨C,hc,hn,hu⟩ := two_word F m hm
      obtain ⟨δ,hd⟩ := exists_d hc hn
      obtain ⟨he,hupp⟩ := h F m hm C (linear_iff.mp hc) hn (uniform_iff.mp hu)
      have hh : δ = 1/2 := by rw [← cast_value hd,he]; push_cast; rfl
      refine ⟨⟨C,hc,hh ▸ hd⟩,?_⟩
      rintro τ ⟨D,hl,hτ⟩
      have hτ' := hτ
      obtain ⟨_,_,⟨⟨x,hx,y,hy,hxy,_⟩,_⟩,_⟩ := hτ'
      have b := hupp D (linear_iff.mp hl) ⟨x,hx,y,hy,hxy⟩
      rw [← hh, ← cast_value hd, ← cast_value hτ]
      exact_mod_cast b
    refine ⟨maxpos,?_,?_⟩
    · intro hm
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro δ ⟨C,_,_,_,_,⟨⟨x,_,rfl⟩,_⟩,hp,_⟩
      exact (lt_of_lt_of_le hp (upper x)).ne' hm
    · intro C hc
      refine ⟨⟨?_,exists_d hc⟩,?_,?_⟩
      · rintro ⟨_,_,_,⟨⟨x,hx,y,hy,hxy,_⟩,_⟩,_⟩
        exact ⟨x,hx,y,hy,hxy⟩
      · intro hn
        obtain ⟨a⟩ := hc
        have hz : (⊥ : Space F m) ∈ C := a.zero ▸ a.e.property
        refine ⟨?_,⟨0,?_⟩,?_⟩
        · ext x
          exact ⟨fun hx => Set.mem_singleton_iff.mpr (by
            by_contra k
            exact hn ⟨x,hx,⊥,hz,k⟩), fun hx => (Set.mem_singleton_iff.mp hx).symm ▸ hz⟩
        · exact fun x hx y hy hxy => (hn ⟨x,hx,y,hy,hxy⟩).elim
        · rintro ⟨_,_,_,⟨⟨x,hx,y,hy,hxy,_⟩,_⟩,_⟩
          exact hn ⟨x,hx,y,hy,hxy⟩
      · intro δ hd
        have unique : ∀ τ, basuDistance C τ → δ = τ := fun τ ht =>
          (cast_value hd).symm.trans (cast_value ht)
        obtain ⟨d,l,hd',hl,hp,he⟩ := hd
        have hn : C.Nontrivial := by
          obtain ⟨x,hx,y,hy,hxy,_⟩ := hd'.1
          exact ⟨x,hx,y,hy,hxy⟩
        have hm : 0 < m := by
          obtain ⟨x,_,hx⟩ := hl.1
          exact lt_of_lt_of_le hp (hx ▸ upper x)
        have hmax := maxpos hm
        have mem : δ ∈ basuValues F m := ⟨C,hc,d,l,hd',hl,hp,he⟩
        have pos : 0 < δ := by
          have pd := (inside hc hd'.1).1
          rw [he]
          positivity
        have iffhalf : δ = 1 / 2 ↔ uniformDistance C := by
          constructor
          · intro eq
            have hp' : 0 < (l : ℝ) := by exact_mod_cast hp
            have he' := (div_eq_iff (show (2:ℝ) * l ≠ 0 by positivity)).mp (he.symm.trans eq)
            have k : (d:ℝ) = (l:ℝ) := by linarith
            have kd : d = l := by exact_mod_cast k
            refine ⟨d,?_⟩
            intro x hx y hy hxy
            have hi : ds x y ∈ dValues C := ⟨x,hx,y,hy,hxy,rfl⟩
            exact le_antisymm ((hl.2 (inside hc hi).2).trans_eq kd.symm) (hd'.2 hi)
          · intro hu
            have hc' := (h F m hm C (linear_iff.mp hc) hn (uniform_iff.mp hu)).1
            have hcast := cast_value (show basuDistance C δ from ⟨d,l,hd',hl,hp,he⟩)
            rw [← hcast,hc']
            push_cast
            rfl
        exact ⟨⟨fun hu => (iffhalf.mpr hu).symm ▸ hmax, fun hh =>
          iffhalf.mp (hh.unique hmax)⟩,unique,pos,hmax.2 mem,iffhalf⟩

end Sub.S11167
