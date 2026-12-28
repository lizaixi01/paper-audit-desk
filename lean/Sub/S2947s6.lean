import Mathlib
import Audit.A2947
import Audit.A2947s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s6

open Audit.A2947 Audit.A2947s6

private theorem runs (w : List ℕ) (x a : ℕ) :
    a ∈ w.takeWhile (fun y => decide (x < y)) ↔
    ∃ (k : ℕ) (hk : k < w.length), a = w[k] ∧
      ∀ (j : ℕ) (hj : j < w.length), j ≤ k → x < w[j] := by
  induction w with
  | nil => simp
  | cons z l ih =>
    rw [List.takeWhile_cons]
    by_cases h : x < z
    · simp only [h, decide_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, hk, h₁, h₂⟩)
        · refine ⟨0, by simp, rfl, ?_⟩
          intro j hj he
          obtain rfl : j = 0 := by omega
          exact h
        · refine ⟨k+1, by simpa using hk, h₁, ?_⟩
          rintro (_|j) hj hle
          · exact h
          · exact h₂ j (by simp at hj; omega) (by omega)
      · rintro ⟨_|k,hk,ha,ht⟩
        · exact Or.inl ha
        · exact Or.inr ⟨k, by simpa using hk, ha, fun j hj he =>
            ht (j+1) (by simpa using hj) (by omega)⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨k,hk,ha,ht⟩
      exact h (ht 0 (by simp) (Nat.zero_le k))

private theorem lam {w : List ℕ} (hd : w.Nodup) (i : Fin w.length) (a : ℕ) :
    a ∈ claimLambda w i ↔ ∃ k : Fin w.length, inLam w i k ∧ a = w[k] := by
  unfold claimLambda
  rw [runs]
  have ln : (w.take i.val).length = i.val := by simp
  have lr : (w.take i.val).reverse.length = i.val := by simp [ln]
  have rev (k : ℕ) (hk : k < (w.take i.val).reverse.length) :
      (w.take i.val).reverse[k] = w[i.val-1-k]'(by omega) := by
    rw [List.getElem_reverse, List.getElem_take]
    congr 1
    omega
  constructor
  · rintro ⟨k,hk,rfl,ht⟩
    refine ⟨⟨i.val-1-k, by omega⟩, ⟨by simp; omega, ?_⟩, rev k hk⟩
    intro j jl jr
    change i.val-1-k ≤ j.val at jl
    have h := ht (i.val-1-j.val) (by omega) (by omega)
    simp only [rev, show i.val-1-(i.val-1-j.val) = j.val by omega] at h
    exact h.le
  · rintro ⟨k,⟨hk,ht⟩,rfl⟩
    refine ⟨i.val-1-k.val, by omega, ?_, ?_⟩
    · simp only [rev, show i.val-1-(i.val-1-k.val) = k.val by omega]
      rfl
    intro j hj he
    rw [rev]
    have h := ht ⟨i.val-1-j, by omega⟩ (by simp; omega) (by simp; omega)
    change w[i.val] ≤ w[i.val-1-j] at h
    exact lt_of_le_of_ne h (fun e => by have := hd.getElem_inj_iff.mp e; omega)

private theorem rho {w : List ℕ} (hd : w.Nodup) (i : Fin w.length) (a : ℕ) :
    a ∈ claimRho w i ↔ ∃ k : Fin w.length, inRho w i k ∧ a = w[k] := by
  unfold claimRho
  rw [runs]
  have ln : (w.drop (i.val+1)).length = w.length - (i.val+1) := List.length_drop
  constructor
  · rintro ⟨k,hk,rfl,ht⟩
    refine ⟨⟨i.val+1+k, by omega⟩, ⟨by simp; omega, ?_⟩, List.getElem_drop⟩
    intro j jl jr
    change j.val ≤ i.val+1+k at jr
    have h := ht (j.val-(i.val+1)) (by omega) (by omega)
    simp only [List.getElem_drop, show i.val+1+(j.val-(i.val+1)) = j.val by omega] at h
    exact h.le
  · rintro ⟨k,⟨hk,ht⟩,rfl⟩
    refine ⟨k.val-(i.val+1), by omega, ?_, ?_⟩
    · simp only [List.getElem_drop, show i.val+1+(k.val-(i.val+1)) = k.val by omega]
      rfl
    intro j hj he
    rw [List.getElem_drop]
    have h := ht ⟨i.val+1+j, by omega⟩ (by simp; omega) (by simp; omega)
    change w[i.val] ≤ w[i.val+1+j] at h
    exact lt_of_le_of_ne h (fun e => by have := hd.getElem_inj_iff.mp e; omega)

private theorem andre_bridge {w : List ℕ} (hd : w.Nodup) :
    isAndreList w ↔ claimAndre w := by
  constructor
  · intro h
    refine ⟨hd, ?_⟩
    intro i a ha
    obtain ⟨k,hk,rfl⟩ := (lam hd i a).mp ha
    obtain ⟨j,hj,hle⟩ := h i k hk
    exact ⟨w[j], (rho hd i w[j]).mpr ⟨j,hj,rfl⟩, hle⟩
  · intro h i k hk
    obtain ⟨b,hb,hle⟩ := h.2 i w[k] ((lam hd i w[k]).mpr ⟨k,hk,rfl⟩)
    obtain ⟨j,hj,rfl⟩ := (rho hd i b).mp hb
    exact ⟨j,hj,hle⟩

private theorem perm_word {n : ℕ} (p : Equiv.Perm (Fin n)) :
    claimPerm n (permList p) := by
  unfold claimPerm permList
  refine ⟨List.length_ofFn, List.nodup_ofFn.mpr ?_, ?_⟩
  · intro i j h
    exact p.injective (Fin.ext (Nat.succ.inj h))
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨by omega, (p i).isLt⟩

private theorem word_perm {n : ℕ} {w : List ℕ} (h : claimPerm n w) :
    ∃ p : Equiv.Perm (Fin n), permList p = w := by
  obtain ⟨rfl, hd, h⟩ := h
  have hh (i : Fin w.length) := h (w.get i) (List.get_mem w i)
  let f : Fin w.length → Fin w.length := fun i => ⟨w.get i - 1, by have := hh i; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h₁ := hh i
    have h₂ := hh j
    have he : w.get i - 1 = w.get j - 1 := congrArg Fin.val hij
    exact hd.get_inj_iff.mp (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  unfold permList
  apply List.ext_getElem List.length_ofFn
  intro i hi hi'
  rw [List.getElem_ofFn]
  change w[i]-1+1 = w[i]
  exact Nat.sub_add_cancel (h _ (List.getElem_mem hi')).1

private theorem last_word {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    (permList p).getLast? = some n ↔ (p ⟨n-1,by omega⟩).val = n-1 := by
  simp only [permList, List.getLast?_eq_getElem?, List.length_ofFn]
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn, Option.some.injEq]
  omega

private theorem at_one {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    let k := (p.symm ⟨0, by omega⟩).val
    (permList p)[k]? = some 1 := by
  dsimp only
  unfold permList
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  simp

private theorem word_split {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    let k := (p.symm ⟨0, by omega⟩).val
    permList p = (permList p).take k ++ [1] ++ (permList p).drop (k+1) := by
  dsimp only
  have h := List.take_append_drop ((p.symm ⟨0, by omega⟩).val+1) (permList p)
  rw [List.take_add_one, at_one hn] at h
  exact h.symm

private theorem unique_split {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (L R : List ℕ) (hs : permList p = L ++ [1] ++ R) :
    let k := (p.symm ⟨0, by omega⟩).val
    L = (permList p).take k ∧ R = (permList p).drop (k+1) := by
  let k := (p.symm ⟨0, by omega⟩).val
  have hk : k < (permList p).length := by simp [k, permList]
  have hl : L.length < (permList p).length := by rw [hs]; simp
  have he : (permList p)[k]? = (permList p)[L.length]? := by
    rw [show (permList p)[k]? = some 1 from at_one hn p, hs, List.append_assoc]
    simp
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hl, Option.some.injEq] at he
  have hkl : k = L.length := (perm_word p).2.1.getElem_inj_iff.mp he
  dsimp only
  rw [show (p.symm ⟨0, by omega⟩).val = L.length from hkl, hs, List.append_assoc]
  simp

theorem solution : Audit.A2947.claim_6 ↔ Audit.A2947s6.claim_1 := by
  constructor
  · intro h n w L R hn hw hl hs
    obtain ⟨p,rfl⟩ := word_perm hw
    obtain ⟨rfl,rfl⟩ := unique_split hn p L R hs
    have hd := (perm_word p).2.1
    rw [← andre_bridge hd, ← andre_bridge (hd.sublist (List.take_sublist _ _)),
        ← andre_bridge (hd.sublist (List.drop_sublist _ _))]
    exact h n hn p ((last_word hn p).mp hl)
  · intro h n hn p hp
    have hd := (perm_word p).2.1
    have h₁ := h n (permList p) _ _ hn (perm_word p) ((last_word hn p).mpr hp) (word_split hn p)
    rw [← andre_bridge hd, ← andre_bridge (hd.sublist (List.take_sublist _ _)),
        ← andre_bridge (hd.sublist (List.drop_sublist _ _))] at h₁
    exact h₁

end Sub.S2947s6
