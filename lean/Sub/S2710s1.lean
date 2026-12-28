import Mathlib
import Audit.A2710
import Audit.A2710s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s1

open Finset Audit.A2710 Audit.A2710s1
private theorem normsup {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    sSup (Set.range (fun i => |f i|)) = ‖f‖ := by
  change (⨆ i, |f i|) = _
  have low (i : I) : ‖f i‖ ≤ ⨆ j, |f j| := by
    rw [Real.norm_eq_abs]
    exact le_ciSup (Finite.bddAbove_range (fun j => |f j|)) i
  obtain ⟨i⟩ := ‹Nonempty I›
  exact le_antisymm (ciSup_le fun j => by rw [← Real.norm_eq_abs];exact norm_le_pi_norm f j)
    ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (low i))).mpr low)

private theorem matsup {n : ℕ} [Nonempty (Fin n)] (C : Fin n → Fin n → ℝ) :
    sSup (Set.range (fun ij : Fin n × Fin n => |C ij.1 ij.2|)) = ‖C‖ := by
  rw [normsup (fun ij : Fin n × Fin n => C ij.1 ij.2)]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro ij
    exact (norm_le_pi_norm (C ij.1) ij.2).trans (norm_le_pi_norm C ij.1)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact norm_le_pi_norm (fun ij : Fin n × Fin n => C ij.1 ij.2) (i,j)

private theorem it {n : ℕ} (p : Uot n) (k : ℕ) :
    sinkhornPair n p.a p.b p.c p.t p.e k = p.iter k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sinkhornPair, Uot.iter, ih]
    unfold Uot.nextPair
    split
    · rfl
    · congr 1
      funext j
      simp only [vUpdate,colSum,Bentry,Uot.flip,Uot.up,Uot.marg,Uot.B]
      simp only [add_comm ((p.iter k).2 j)]

private theorem move {n : ℕ} (p : Uot n) (u v : UotVec n) (k : ℕ) :
    p.D u v (k+1) ≤ p.L k ↔
    delta (uSeq n p.a p.b p.c p.t p.e (k+1)) (vSeq n p.a p.b p.c p.t p.e (k+1)) u v ≤
      lambdaVal p.t p.e (Rval p.a p.b p.c p.e) k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by have := p.hn;omega)
  rw [Rval,matNorm,matsup]
  simp only [delta,uSeq,vSeq,it,linf,normsup,lambdaVal]
  rfl

theorem solution : Audit.A2710.claim_1 ↔ Audit.A2710s1.claim_1 := by
  constructor
  · intro h n hn a b C t e ht he ha hb _ _ hc k u v ho
    let p : Uot n := ⟨a,b,C,t,e,hn,ha,hb,hc,ht,he⟩
    exact (move p u v k).mp (h n p u v ho k)
  · intro h n p u v ho k
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by have := p.hn;omega)
    exact (move p u v k).mpr (h n p.hn p.a p.b p.c p.t p.e p.ht p.he p.ha p.hb
      (sum_pos (fun i _ => p.ha i) univ_nonempty) (sum_pos (fun i _ => p.hb i) univ_nonempty)
      p.hc k u v ho)

end Sub.S2710s1
