import Audit.A5570
import Audit.A5570s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8871

open Audit.A5570 Audit.A5570.DQ Audit.A5570s41

private abbrev pack41 {T : Type} [CompleteLattice T] (h : T → T → T)
    (adj : ∀ x y z, x ⊓ y ≤ z ↔ y ≤ h x z) : DQ T where
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc := inf_assoc
  mul_one := inf_top_eq
  one_mul := top_inf_eq
  ql := fun x y => h y x
  qr := h
  la := fun x y z => by change x ⊓ y ≤ z ↔ x ≤ h y z; rw [inf_comm,adj]
  ra := adj

variable {T : Type} [DQ T]

private theorem lr41 (fr : QFrame T) (a b : T) : ql a b = qr b a := by
  have l (x : T) : x ≤ ql a b ↔ x ≤ qr b a := by
    rw [← la,← ra,fr,fr,inf_comm]
  exact le_antisymm ((l _).mp le_rfl) ((l _).mpr le_rfl)

private theorem bk41 (fr : QFrame T) (p q b : T) :
    QK p q b ↔ back41 qr p q b := by
  unfold QK QB back41
  rw [lr41 fr,lr41 fr,and_comm]

private theorem dg41 (fr : QFrame T) {p q d : T} (hd : d ≤ p ⊓ q) :
    QD p q d := by
  have aux (x : T) (dx : d ≤ x) : ql d x * x = d := by
    refine le_antisymm ((la _ _ _).mpr le_rfl) ?_
    rw [fr]
    exact le_inf ((la _ _ _).mp (by rw [fr]; exact inf_le_left)) dx
  refine ⟨⟨aux p (hd.trans inf_le_left),?_⟩,hd⟩
  have a := aux q (hd.trans inf_le_right)
  rw [fr,lr41 fr,inf_comm] at a
  rw [fr]; exact a

theorem solution : Audit.A5570.claim_41 ↔ Audit.A5570s41.claim_1 := by
  constructor
  · intro H Q lat h adj
    let instQ : DQ Q := pack41 h adj
    have g := H Q (fun _ _ => rfl)
    have bk {p q b : Q} (a : back41 h p q b) : QK p q b := ⟨⟨a.2.1,a.2.2⟩,a.1⟩
    refine ⟨fun _ _ _ a => (g.1.2.1 (bk a)).2,
      fun _ _ _ _ _ a b => (g.2.1 (bk a) (bk b)).symm, ?_⟩
    intro p q S s
    have typed : ∀ i : S, QK p q i.val := fun i => bk (s i i.property)
    have j := g.2.2 p q S Subtype.val typed
    change h (⨅ i : S, i.val) ⊥ = ⨆ i : S, h i.val ⊥ at j
    rw [sInf_eq_iInf,sSup_image]
    simpa only [iInf_subtype,iSup_subtype] using j
  · intro H Q inst fr
    have a := H Q qr (fun x y z => by rw [← fr,ra])
    have comp {p q r b c : Q} (u : QK p q b) (v : QK q r c) :
        dc (NL q) (NL c) (NL b) = NL (bc q c b) := by
      unfold dc NL bc
      rw [fr]
      simp only [lr41 fr]
      exact (a.2.1 p q r b c ((bk41 fr _ _ _).mp u) ((bk41 fr _ _ _).mp v)).symm
    refine ⟨⟨?_,?_,fun u v => (comp u v).le⟩,fun u v => comp u v,?_⟩
    · intro x y xy
      unfold NL
      apply (la _ _ _).mp
      have e := (la (ql ⊥ y) y ⊥).mpr le_rfl
      rw [fr] at e ⊢
      exact (inf_le_inf_left _ xy).trans e
    · intro p q b u
      apply dg41 fr
      simp only [NL,lr41 fr]
      exact a.1 _ _ _ ((bk41 fr _ _ _).mp u)
    · intro p q I f u
      have j := a.2.2 p q (Set.range f) (by
        rintro _ ⟨i,rfl⟩
        exact (bk41 fr _ _ _).mp (u i))
      simp only [NL,lr41 fr]
      simpa only [sInf_range,← Set.range_comp,sSup_range,Function.comp_def] using j

end Sub.S8871
