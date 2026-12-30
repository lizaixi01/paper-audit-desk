import Mathlib
import Audit.A10321
import Audit.A10321s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10321s1

open Audit.A10321 (Block ordered)
open Audit.A10321s1 Finset

private abbrev Slots (m : ℕ) := {i : ℕ // i ∈ intervalOneTo m}
private abbrev Subsets (n : ℕ) := {U : Set ℕ // U ∈ Set.powerset (intervalOneTo n)}

private def ix (m : ℕ) : Fin m ≃ Slots m where
  toFun i := ⟨i.val+1, by change 1 ≤ _ ∧ _ ≤ m; omega⟩
  invFun i := ⟨i.val-1, by have p : 1 ≤ i.val ∧ i.val ≤ m := i.property; omega⟩
  left_inv := by intro i; ext; simp
  right_inv := by
    intro i
    have hi : 1 ≤ i.val ∧ i.val ≤ m := i.property
    apply Subtype.ext
    change i.val - 1 + 1 = i.val
    omega

private noncomputable def finitePart (N : ℕ) (U : Set ℕ) : Block := by
  classical
  exact (Icc 1 N).filter fun n => n ∈ U

private theorem mem_part {x N : ℕ} {U : Set ℕ} :
    x ∈ finitePart N U ↔ x ∈ intervalOneTo N ∧ x ∈ U := by
  classical
  unfold finitePart
  rw [mem_filter,mem_Icc]
  rfl

private theorem part_full {x N : ℕ} {U : Set ℕ} (hu : U ⊆ intervalOneTo N) :
    x ∈ finitePart N U ↔ x ∈ U :=
  mem_part.trans ⟨fun t => t.2, fun h => ⟨hu h,h⟩⟩

private theorem chain_order {m : ℕ} (A : Fin m → Block)
    (hm : 2 ≤ m)
    (step : ∀ i j : Fin m, j.val = i.val + 1 →
      hasMaxLtMin (A i : Set ℕ) (A j : Set ℕ)) : ordered A := by
  have ne (i : Fin m) : (A i).Nonempty := by
    by_cases hi : i.val = 0
    · obtain ⟨x,hx,_⟩ := step i ⟨1,by omega⟩ (by simp [hi])
      exact ⟨x,hx⟩
    · obtain ⟨_,_,_,y,hy,_⟩ := step ⟨i.val - 1,by omega⟩ i (by dsimp; omega)
      exact ⟨y,hy⟩
  refine ⟨ne,?_⟩
  intro i j hij x hx y hy
  have aux (n : ℕ) (hn : i.val < n) (hlt : n < m) :
      ∀ z ∈ A ⟨n,hlt⟩, x < z := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hk : n < m := by omega
      let k : Fin m := ⟨n,hk⟩
      obtain ⟨a,ha,ha',b,_,hb',hab⟩ := step k ⟨n+1,hlt⟩ rfl
      intro z hz
      have xa : x ≤ a := by
        by_cases he : i.val = n
        · have hik : i = k := Fin.ext he
          exact ha' x (hik ▸ hx : x ∈ A k)
        · exact (ih (by omega) hk a ha).le
      exact lt_of_le_of_lt xa (lt_of_lt_of_le hab (hb' z hz))
  exact aux j.val hij j.isLt y hy

private theorem extend_coloring (h : Audit.A10321.claim_1) : Audit.A10321s1.claim_1 := by
  classical
  intro m k _ hk
  obtain ⟨N,hN,H⟩ := h k m
  refine ⟨N,hN,fun f => ?_⟩
  let f' := fun U : Block => if h : (U : Set ℕ) ⊆ intervalOneTo N
    then (ix k).symm (f ⟨U,h⟩) else (⟨0,hk⟩ : Fin k)
  obtain ⟨A,hord,hsub,c,hc⟩ := H f'
  let L : Slots m → Set ℕ := fun i => ↑(A ((ix m).symm i))
  have hL (i : Slots m) : L i ⊆ intervalOneTo N :=
    fun _ ha => mem_Icc.mp (hsub _ ha)
  refine ⟨L,hL,⟨ix k c,?_⟩,?_⟩
  · rintro U ⟨I,hI,rfl⟩
    let J : Finset (Fin m) := univ.filter fun i => ix m i ∈ I
    have hj : J.Nonempty := by
      obtain ⟨u,hu⟩ := Set.nonempty_iff_ne_empty.mpr hI
      exact ⟨(ix m).symm u,mem_filter.mpr ⟨mem_univ _,by simpa⟩⟩
    have eq : {x | ∃ i ∈ I, x ∈ L i} = (J.biUnion A : Set ℕ) := by
      ext x
      simp only [Set.mem_setOf,mem_coe,mem_biUnion]
      constructor
      · rintro ⟨i,hi,hx⟩
        exact ⟨(ix m).symm i, mem_filter.mpr ⟨mem_univ _,by simpa⟩,hx⟩
      · rintro ⟨i,hi,hx⟩
        refine ⟨ix m i,(mem_filter.mp hi).2,?_⟩
        simpa only [L,Equiv.symm_apply_apply,mem_coe]
    have hu : (↑(J.biUnion A) : Set ℕ) ⊆ intervalOneTo N := by
      intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_Icc.mp (hsub i hi)
    rw [eq]
    refine ⟨hu,?_⟩
    have a := hc J hj
    simp only [f',dif_pos hu] at a
    exact (ix k).symm_apply_eq.mp a
  · intro i hmi hi hj
    let a := (ix m).symm ⟨i,hi⟩
    let b := (ix m).symm ⟨i+1,hj⟩
    have hab : a < b := by
      have hl : 1 ≤ i ∧ i ≤ m := hi
      change i-1 < (i+1)-1
      omega
    have ha := (A a).max'_mem (hord.1 a)
    have hb := (A b).min'_mem (hord.1 b)
    exact ⟨_,ha,fun x hx => le_max' (A a) x hx,_,hb,
      fun y hy => min'_le (A b) y hy,hord.2 a b hab _ ha _ hb⟩

private theorem restrict_coloring (h : Audit.A10321s1.claim_1) : Audit.A10321.claim_1 := by
  classical
  intro k m
  by_cases hk : 0 < k
  case neg =>
    refine ⟨1,one_pos,fun f => ?_⟩
    have t := (f ∅).isLt
    omega
  by_cases hm : 2 ≤ m
  case neg =>
    refine ⟨1,one_pos,fun f => ⟨fun _ => {1},⟨fun _ => singleton_nonempty _,
      fun i j hij => by omega⟩,fun i => by simp,f {1},?_⟩⟩
    intro I hI
    congr 1
    ext x
    obtain ⟨i,hi⟩ := hI
    simp only [mem_biUnion, mem_singleton]
    exact ⟨fun ⟨_,_,hx⟩ => hx,fun hx => ⟨i,hi,hx⟩⟩
  obtain ⟨N,hN,H⟩ := h m k (by omega) hk
  refine ⟨N,hN,fun f => ?_⟩
  let g : Subsets N → Slots k := fun U => ix k (f (finitePart N U.val))
  obtain ⟨L,hL,⟨c,hc⟩,hs⟩ := H g
  let A : Fin m → Block := fun i => finitePart N (L (ix m i))
  have ae (i : Fin m) : (↑(A i) : Set ℕ) = L (ix m i) := by
    ext x
    exact part_full (hL _)
  refine ⟨A,chain_order A hm ?_,?_,(ix k).symm c,?_⟩
  · intro i j hij
    rw [ae,ae]
    have ha : i.val + 1 ∈ intervalOneTo (m-1) := by
      change 1 ≤ _ ∧ _ ≤ m-1
      omega
    have hb : i.val + 1 ∈ intervalOneTo m := (ix m i).property
    have hd : i.val + 1 + 1 ∈ intervalOneTo m := by
      change 1 ≤ _ ∧ _ ≤ m
      omega
    have he : ix m j = ⟨i.val+1+1,hd⟩ := Subtype.ext (congrArg (· + 1) hij)
    rw [he]
    exact hs _ ha hb hd
  · intro i x hx
    exact mem_Icc.mpr (mem_part.mp hx).1
  · intro J hJ
    let I : Set (Slots m) := {i | (ix m).symm i ∈ J}
    have hi : I ≠ ∅ := by
      obtain ⟨i,hj⟩ := hJ
      exact Set.nonempty_iff_ne_empty.mp ⟨ix m i, by simp [I,hj]⟩
    have he : (↑(J.biUnion A) : Set ℕ) ∈ FU m L := by
      refine ⟨I,hi,?_⟩
      ext x
      simp only [mem_coe,mem_biUnion,Set.mem_setOf]
      constructor
      · rintro ⟨i,hj,hx⟩
        exact ⟨ix m i,by simp [I,hj],by rw [← ae]; exact hx⟩
      · rintro ⟨i,hj,hx⟩
        refine ⟨(ix m).symm i,hj,?_⟩
        change x ∈ (↑(A _) : Set ℕ)
        rw [ae,Equiv.apply_symm_apply]
        exact hx
    obtain ⟨hu,hu'⟩ := hc _ he
    have eq : finitePart N (J.biUnion A) = J.biUnion A := by
      ext x
      exact part_full hu
    change ix k (f (finitePart N (J.biUnion A))) = c at hu'
    rw [eq] at hu'
    exact (ix k).eq_symm_apply.mpr hu'

theorem solution : Audit.A10321.claim_1 ↔ Audit.A10321s1.claim_1 :=
  ⟨extend_coloring,restrict_coloring⟩

end Sub.S10321s1
