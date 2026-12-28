import Mathlib
import Audit.A3465
import Audit.A3465s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s14

open Finset SimpleGraph
open Audit.A3465 Audit.A3465s14

set_option maxHeartbeats 1600000 in
theorem solution : Audit.A3465.claim_14 ↔ Audit.A3465s14.claim_1 := by
  classical
  have book {V : Type} (H : SimpleGraph V) (n : ℕ) :
      containsBook H 2 n ↔ ContainsBook H n := by
    constructor
    · rintro ⟨S,T,hS,hT,d,c,v⟩
      obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hS
      have hx : x ∈ ({x,y} : Finset V) := by simp
      have hy : y ∈ ({x,y} : Finset V) := by simp
      exact ⟨x,y,hxy,c hx hy hxy,T,hT,Finset.disjoint_left.mp d hx,
        Finset.disjoint_left.mp d hy,fun z hz => ⟨v x hx z hz, v y hy z hz⟩⟩
    · rintro ⟨x,y,hxy,a,T,hT,hx,hy,v⟩
      refine ⟨{x,y},T,by simp [hxy],hT,Finset.disjoint_left.mpr ?_,?_,?_⟩
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hx
        · exact hy
      · rw [coe_insert,coe_singleton,isClique_pair]
        exact fun _ => a
      · intro z hz t ht
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact (v t ht).1
        · exact (v t ht).2
  have components {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (A B C : Finset V) : isThreeComponents G A B C ↔ IsThreeComponentGraph G A B C := by
    have allV : A ∪ B ∪ C = univ ↔ ∀ x : V, x ∈ A ∨ x ∈ B ∨ x ∈ C := by
      simp only [Finset.eq_univ_iff_forall, mem_union, or_assoc]
    have outer (S : Finset V) (e : (G.induce (S : Set V)).Connected) :
        S.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ S, G.Reachable x y) := by
      obtain ⟨u⟩ := e.nonempty
      refine ⟨⟨u.val, u.property⟩, ?_⟩
      intro x hx y hy
      exact (e.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom
    have inner (S : Finset V) (ne : S.Nonempty)
        (r : ∀ x ∈ S, ∀ y ∈ S, G.Reachable x y)
        (cl : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) : (G.induce (S : Set V)).Connected := by
      have inside {x y : V} (p : G.Walk x y) (hx : x ∈ S) : ∀ z ∈ p.support, z ∈ (S : Set V) := by
        induction p with
        | nil => simpa using hx
        | @cons u v w a p ih =>
          intro z hz
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl|h
          · exact hx
          · exact ih (cl u hx v a) z h
      obtain ⟨u,hu⟩ := ne
      haveI : Nonempty ↥(S : Set V) := ⟨⟨u,hu⟩⟩
      apply SimpleGraph.Connected.mk
      intro x y
      obtain ⟨p⟩ := r x.val x.property y.val y.property
      exact ⟨p.induce (S : Set V) (inside p x.property)⟩
    constructor
    · rintro ⟨d,e,f,t,a,b,c,x,y,z⟩
      exact ⟨(outer A a).1,(outer B b).1,(outer C c).1,fun _ hx => Finset.disjoint_left.mp d hx,
        fun _ hx => Finset.disjoint_left.mp e hx, fun _ hx => Finset.disjoint_left.mp f hx,
        allV.mp t,x,y,z,(outer A a).2,(outer B b).2,(outer C c).2⟩
    · rintro ⟨a,b,c,d,e,f,t,x,y,z,p,q,r⟩
      refine ⟨Finset.disjoint_left.mpr (fun {_} => d _),Finset.disjoint_left.mpr (fun {_} => e _),
        Finset.disjoint_left.mpr (fun {_} => f _), allV.mpr t,
        inner A a p ?_,inner B b q ?_,inner C c r ?_,x,y,z⟩
      · intro i hi j h
        exact (t j).resolve_right (fun m => m.elim (fun m => x i hi j m h) (fun m => y i hi j m h))
      · intro i hi j h
        exact ((t j).resolve_left (fun m => x j m i hi h.symm)).resolve_right (fun m => z i hi j m h)
      · intro i hi j h
        exact ((t j).resolve_left (fun m => y j m i hi h.symm)).resolve_left (fun m => z j m i hi h.symm)
  constructor
  · intro h V G A B C n g
    letI : Fintype V := ⟨A ∪ B ∪ C, fun x => by
      simpa only [mem_union, or_assoc] using g.2.2.2.2.2.2.1 x⟩
    obtain ⟨a,b⟩ := h V G A B C n ((components G A B C).mpr g)
    exact ⟨fun t => (book Gᶜ n).mp (a (by simpa only [le_max_iff, or_assoc] using t)),
      fun t => (book Gᶜ n).mp (b t)⟩
  · intro h V ft de G A B C n g
    obtain ⟨a,b⟩ := h V G A B C n ((components G A B C).mp g)
    exact ⟨fun t => (book Gᶜ n).mpr (a (by simpa only [le_max_iff, or_assoc] using t)),
      fun t => (book Gᶜ n).mpr (b t)⟩

end Sub.S3465s14
