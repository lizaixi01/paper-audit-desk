import Mathlib
import Audit.A3276
import Audit.A3276s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3276s7

open Audit.A3276 Audit.A3276s7 Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private theorem remEq (S : Finset V) (v : V) : v ∈ rem G S ↔ v ∈ remSet G S := by
  change _ ↔ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v
  simp only [rem, mem_sdiff, mem_univ, true_and, mem_nbh, not_or, not_exists, not_and]
  exact and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun _ =>
    not_congr ⟨fun h => h.symm, fun h => h.symm⟩)

private theorem degEq (k : ℕ) :
    (∃ i, k + 1 ≤ deg G i) ↔ k + 1 ≤ maxDeg G := by
  change _ ↔ k < univ.sup (fun i => Nat.card {u // G.Adj i u})
  rw [Finset.lt_sup_iff]
  simp only [mem_univ,true_and, Nat.card_eq_fintype_card, Fintype.card_subtype, deg, nbIn]
  rfl

private theorem count (S : Finset V) (v : remSet G S) :
    (nbIn G (rem G S) v.val).card = Nat.card {u : remSet G S // (G.induce (remSet G S)).Adj v u} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card] 
  apply Nat.card_congr
  refine ⟨fun u => ⟨⟨u.val, (remEq G S _).mp (mem_filter.mp u.property).1⟩,
    SimpleGraph.induce_adj.mpr (mem_filter.mp u.property).2⟩, fun u =>
    ⟨u.val.val,mem_filter.mpr ⟨(remEq G S _).mpr u.val.property,SimpleGraph.induce_adj.mp u.property⟩⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem isoK (S : Finset V) (k : ℕ) :
    IsolSetK G k S ↔ maxDeg (G.induce (remSet G S)) ≤ k := by
  rw [maxDeg,Finset.sup_le_iff]
  constructor
  · intro h v _
    rw [← count]
    exact h _ ((remEq G S _).mpr v.property)
  · intro h v hv
    let x : remSet G S := ⟨v, (remEq G S _).mp hv⟩
    exact (count G S x).trans_le (h x (mem_univ _))

private theorem isoF (S : Finset V) (F : Set GraphTy) (g : Fam)
    (e : ∀ m H, (⟨m,H⟩ : GraphTy) ∈ F ↔ g (m+1) H)
    (z : ∀ H, ¬g 0 H) : IsolSetF G F S ↔ isolatingF G g S := by
  constructor
  · intro h m
    cases m with
    | zero => exact fun H hh => (z H hh).elim
    | succ n =>
      rintro H hh ⟨f,inj,r,a⟩
      exact h ⟨n,H⟩ ((e n H).mpr hh)
        ⟨f,fun i => (remEq G S _).mpr (r i),inj,a⟩
  · rintro h ⟨m,H⟩ hh ⟨f,r,inj,a⟩
    exact h (m+1) H ((e m H).mp hh)
      ⟨f,inj,fun i => (remEq G S _).mp (r i),a⟩

private theorem minEq {P Q : Finset V → Prop} (h : ∃ n, ∃ S : Finset V, S.card = n ∧ P S)
    (e : ∀ S, P S ↔ Q S) :
    Nat.find h = sInf {n | ∃ S : Finset V, S.card = n ∧ Q S} := by
  let T : Set ℕ := {n | ∃ S : Finset V, S.card = n ∧ Q S}
  have ne : T.Nonempty := by
    obtain ⟨n,S,E,H⟩ := h
    exact ⟨n,S,E,(e S).mp H⟩
  apply le_antisymm
  · obtain ⟨S,E,H⟩ := (show ∃ S : Finset V, S.card = sInf T ∧ Q S from Nat.sInf_mem ne)
    exact Nat.find_min' h ⟨S,E,(e S).mpr H⟩
  · apply Nat.sInf_le
    obtain ⟨S,E,H⟩ := Nat.find_spec h
    exact ⟨S,E,(e S).mp H⟩

private theorem kEq (k : ℕ) : iotak G k = iotaK G k :=
  minEq (exists_isolK G k) (fun S => isoK G S k)

private theorem fEq (F : Set GraphTy) (g : Fam)
    (e : ∀ m H, (⟨m,H⟩ : GraphTy) ∈ F ↔ g (m+1) H)
    (z : ∀ H, ¬g 0 H) : Audit.A3276.iotaF G F = Audit.A3276s7.iotaF G g :=
  minEq (exists_isolF G F) (fun S => isoF G S F g e z)

theorem solution : Audit.A3276.claim_7 ↔ Audit.A3276s7.claim_1 := by
  constructor
  · intro h W _ _ J _ k _ g a
    let F : Set GraphTy := {H | g (H.1+1) H.2}
    have z : ∀ H, ¬g 0 H := by
      intro H m
      obtain ⟨i,_⟩ := (degEq H k).mpr (a 0 H m)
      exact Fin.elim0 i
    rw [← kEq,← fEq J F g (fun _ _ => Iff.rfl) z]
    exact h W J k F (fun H hh => (degEq H.2 k).mpr (a _ _ hh))
  · intro h W _ _ J k F a
    let g : Fam := fun m => match m with
      | 0 => fun _ => False
      | n+1 => fun H => (⟨n,H⟩ : GraphTy) ∈ F
    rw [kEq, fEq J F g (fun _ _ => Iff.rfl) (fun _ p => p)]
    refine h W J (Fintype.card W) k rfl g ?_
    rintro (_ | n) H hh
    · exact False.elim hh
    · exact (degEq H k).mp (a ⟨n,H⟩ hh)

end Sub.S3276s7
