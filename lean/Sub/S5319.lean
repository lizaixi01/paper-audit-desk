import Audit.A5249
import Audit.A5249s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5319

open Audit.A5249 Audit.A5249s3 Finset Filter Topology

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

theorem separateTie (L : Loss n) (v : Limit n) (ha : Arrives L v) (B : ℕ)
    (hw : ∃ i, IsUniformOutput L B i ∧ i ≠ 0) :
    ∃ M : Loss n, Arrives M v ∧ ¬ winner B M 0 := by
  obtain ⟨i,hi,hn⟩ := hw
  let t := B / (n+2)
  let M : Loss n := fun j u => if j = 0 ∧ u = t then L 0 t + 1 else L j u
  refine ⟨M,?_,?_⟩
  · intro j
    apply (ha j).congr'
    filter_upwards [eventually_gt_atTop t] with u hu
    exact (ite_eq_right (show ¬ (j = 0 ∧ u = t) from fun h => hu.ne' h.2)).symm
  · intro hw0
    have e : M 0 t ≤ M i t := hw0 i
    have a : L i t ≤ L 0 t := hi 0
    simp only [M,hn,and_self,ite_true,false_and,ite_false] at e
    linarith

theorem solution : Audit.A5249.claim_3 ↔ Audit.A5249s3.claim_1 := by
  constructor
  · intro h n B v hp hd hv
    obtain ⟨hl,hm⟩ := (orderValid v).mp hv
    obtain ⟨L,ha,hw⟩ := h (n+2) (by omega) B hd (Nat.le_of_dvd hp hd) v hl hm
    erw [zEq (n:=n) L v] at hw
    by_cases hb : B < uniformZ L v
    · obtain ⟨M,hM,hnot⟩ := separateTie L v ha B (hw hb)
      exact ⟨M,hM,fun _ => hnot⟩
    · exact ⟨L,ha,fun c => (hb c).elim⟩
  · rintro h (_|_|n) hn B hd hp v hl hm
    · omega
    · omega
    · obtain ⟨L,ha,hw⟩ := h n B v (by omega) hd ((orderValid (n:=n) v).mpr ⟨hl,hm⟩)
      refine ⟨L,ha,?_⟩
      erw [zEq (n:=n) L v]
      intro hb
      obtain ⟨i,_,hi⟩ := Finset.exists_min_image (univ : Finset (Fin (n+2)))
        (fun j => L j (B/(n+2))) univ_nonempty
      exact ⟨i,fun j => hi j (mem_univ j),fun e => hw hb ((show i = (0 : Arm n) from e) ▸ (show winner B L i from
        fun j => hi j (mem_univ j)))⟩

end Sub.S5319
