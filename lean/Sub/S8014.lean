import Mathlib
import Audit.A2392

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8014

open Audit.A2392

theorem validMask {w m : ℕ} (h : m ∈ (List.range (2^w-1)).map (·+1)) :
    0 < w ∧ 0 < ((List.range w).filter m.testBit).length := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at ht
  have h₀ : t+1 ≠ 0 := by omega
  have hl := (Nat.log2_lt h₀).mpr (show t+1 < 2^w by omega)
  exact ⟨by omega,List.length_pos_iff_exists_mem.mpr
    ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr hl,Nat.testBit_log2 h₀⟩⟩⟩

-- Every row contributes a bit. Earlier columns can no longer be changed.
theorem feasible {d s i l c : ℕ} {r rows : List ℕ}
    (h : rows ∈ binaryMatrices d s i l c r) :
    s ≤ l ∧ ∀ j, j < i → j < d → c.testBit j = true := by
  induction s generalizing i l c r with
  | zero =>
    rw [binaryMatrices] at h
    split at h
    next hh =>
      have hc : c = 2^d-1 := by simpa using (Bool.and_eq_true _ _).mp hh |>.2
      exact ⟨Nat.zero_le _, fun j _ hj => by rw [hc,Nat.testBit_two_pow_sub_one,decide_eq_true hj]⟩
    next => simp at h
  | succ s ih =>
    rw [binaryMatrices,List.mem_flatMap] at h
    obtain ⟨m,hm,h⟩ := h
    dsimp only at h
    split at h
    next hle =>
      obtain ⟨hs,hc⟩ := ih h
      have hl := (validMask hm).2
      refine ⟨by omega,?_⟩
      intro j hj hd
      have he := hc j (by omega) hd
      change (c ||| m <<< i).testBit j = true at he
      simpa [Nat.testBit_or,Nat.testBit_shiftLeft,show ¬ j ≥ i by omega] using he
    next => simp at h

def enumerateRows (d : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | 0,_,l,c,r => if l == 0 && c == 2^d-1 then [r.reverse] else []
  | s+1,i,l,c,r =>
    ((List.range (2^(d-i)-1)).map (·+1)).flatMap fun m =>
      let k := ((List.range (d-i)).filter m.testBit).length
      let a := m <<< i
      let c' := Nat.lor c a
      if k+s ≤ l ∧ c'.testBit i = true then
        enumerateRows d s (i+1) (l-k) c' (a::r)
      else []

theorem enumerate_eq (d s i l c : ℕ) (r : List ℕ) :
    binaryMatrices d s i l c r = enumerateRows d s i l c r := by
  induction s generalizing i l c r with
  | zero => rw [binaryMatrices,enumerateRows]
  | succ s ih =>
    rw [binaryMatrices,enumerateRows]
    apply List.flatMap_congr
    intro m hm
    dsimp only
    have hpos := (validMask hm).1
    split_ifs with hl he he
    · exact ih _ _ _ _
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro rows h
      obtain ⟨hs,hc⟩ := feasible h
      exact he ⟨by omega,hc i (by omega) (by omega)⟩
    · omega
    · rfl

def quickSize (selfDual : Bool) (size : ℕ) : List ℕ :=
  ((List.range size).map (·+1)).map fun d =>
    let matrices := enumerateRows d d 0 size 0 []
    if selfDual then (matrices.filter (sameAfterReflection d)).length else matrices.length

theorem quickSize_eq : sizeCounts = quickSize := by
  funext selfDual size
  simp only [sizeCounts,quickSize,enumerate_eq]

theorem selfDualRows : tableCounts true =
    [[1],[0,1],[0,1,1],[0,0,2,1],[0,0,2,3,1],[0,0,1,5,6,1]] := by
  rw [tableCounts,quickSize_eq]
  decide +kernel

theorem primitiveRows : tableCounts false =
    [[1],[0,1],[0,1,1],[0,0,4,1],[0,0,4,11,1],[0,0,1,33,26,1]] := by
  rw [tableCounts,quickSize_eq]
  decide +kernel

theorem prove_claim_1 : Audit.A2392.claim_1 := by
  refine ⟨selfDualRows,primitiveRows,?_⟩
  rw [selfDualRows,primitiveRows]
  decide +kernel

end Sub.S8014
