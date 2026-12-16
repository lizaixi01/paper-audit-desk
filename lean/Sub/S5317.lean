import Audit.A5249
import Audit.A5249s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5317

open Audit.A5249 Audit.A5249s2 Finset Filter Topology

variable {n : ℕ}

theorem orderValid (v : Limit n) :
    OrderedEnds v ↔ v 0 < v ⟨1,by omega⟩ ∧ Monotone v := by
  constructor
  · exact fun h => ⟨h.2 _ (by simp),h.1⟩
  · rintro ⟨h,m⟩
    refine ⟨m,fun i hi => h.trans_le (m ?_)⟩
    have a : (0 : Fin (n+2)) < i := Fin.pos_iff_ne_zero.mpr hi
    exact show 1 ≤ i.val from a

theorem envelopeEq (L : Loss n) (v : Limit n) (hn : 0 < n+2) {t : ℕ} (ht : 1 ≤ t) :
    gammaBar hn L v t = envelope L v t := by
  unfold gammaBar envelope
  rw [Finset.sup'_univ_eq_ciSup]
  apply congrArg iSup
  funext i
  unfold armGamma
  rw [max_eq_right ht]
  change sSup _ = sSup (Set.range fun j : Set.Ici t => |L i j.val - v i|)
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨⟨j,h⟩,rfl⟩
  · rintro ⟨⟨j,h⟩,rfl⟩
    exact ⟨j,h,rfl⟩

theorem firstEq (L : Loss n) (v : Limit n) (hn : 0 < n+2) (i : Fin (n+2)) :
    gammaBarInv hn L v ((v i - v ⟨0,hn⟩)/2) = firstSmall L v i := by
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨ht,h⟩
    rw [envelopeEq L v hn ht] at h
    exact ⟨ht,h⟩
  · rintro ⟨ht,h⟩
    refine ⟨ht,?_⟩
    rw [envelopeEq L v hn ht]
    exact h

theorem otherEq (n : ℕ) :
    (univ : Finset (Fin (n+2))).filter (fun i => 0 < i.val) = otherArms n := by
  ext i
  simp only [mem_filter,otherArms,mem_erase,mem_univ,true_and,and_true]
  exact Fin.pos_iff_ne_zero

theorem zEq (L : Loss n) (v : Limit n) (hn : 0 < n+2)
    (h : ((univ : Finset (Fin (n+2))).filter fun i => 0 < i.val).Nonempty) :
    (univ.filter (fun i : Fin (n+2) => 0 < i.val)).sup' h (fun i =>
      (n+2)*gammaBarInv hn L v ((v i - v ⟨0,hn⟩)/2)) = uniformZ L v := by
  rw [Finset.sup'_eq_sup,otherEq]
  simp only [firstEq,uniformZ]

theorem solution : Audit.A5249.claim_2 ↔ Audit.A5249s2.claim_1 := by
  constructor
  · intro h n L v hv ha B hd hb
    obtain ⟨hl,hm⟩ := (orderValid v).mp hv
    have step := h (n+2) (by omega) L v ha hl hm
    dsimp only at step
    erw [zEq (n:=n) L v] at step
    exact step B hd hb
  · rintro h (_|_|n) hn L v ha hl hm
    · omega
    · omega
    · dsimp only
      erw [zEq (n:=n) L v]
      exact h n L v ((orderValid v).mpr ⟨hl,hm⟩) ha

end Sub.S5317
