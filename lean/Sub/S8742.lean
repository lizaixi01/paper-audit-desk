import Audit.A5556
import Audit.A5556s54

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8742

open Audit.A5556 Audit.A5556s54
variable {Q X Y : Type} [CompleteLattice Q] {K : Quan Q}

private theorem raw54 (k : Quan Q) : quant54 k.m k.e := by
  refine ⟨k.com,k.asc,k.unit,fun p S => ?_⟩
  apply le_antisymm
  · apply k.adj.mpr
    exact sSup_le fun x hx => k.adj.mp (le_sSup ⟨x,hx,rfl⟩)
  · apply sSup_le
    rintro _ ⟨x,hx,rfl⟩
    exact k.mono le_rfl (le_sSup hx)

private noncomputable def pack54 (m : Q → Q → Q) (e : Q) (h : quant54 m e) :
    Quan Q where
  e := e
  m := m
  r := imp54 m
  com := h.1
  asc := h.2.1
  unit := h.2.2.1
  adj := by
    intro x y z
    constructor
    · exact fun hy => le_sSup (s := {r | m x r ≤ z}) hy
    · intro hy
      have mono : Monotone (m x) := by
        intro a b hab
        have hb : sSup ({a,b} : Set Q) = b := by simp [hab]
        have hle : m x a ≤ sSup (m x '' ({a,b} : Set Q)) :=
          le_sSup ⟨a,by simp,rfl⟩
        rwa [← h.2.2.2, hb] at hle
      apply (mono hy).trans
      rw [imp54, h.2.2.2]
      apply sSup_le
      rintro _ ⟨r,hr,rfl⟩
      exact hr

private theorem bridge54 (k : Quan Q) (d : X → X → Q) (s : Q → X → X) :
    lattice54 k.m k.e d s ↔
    QComplete k d ∧ ∀ r x y, d (s r x) y = k.r r (d x y) := by
  have h : imp54 k.m = k.r := by
    funext p q
    exact le_antisymm (sSup_le fun _ ht => k.adj.mp ht)
      (le_sSup (s := {r | k.m p r ≤ q}) (k.ev p q))
  unfold lattice54
  rw [h]
  constructor
  · rintro ⟨i,tr,sep,c,t⟩
    exact ⟨⟨⟨i,fun x y z => (k.com _ _).le.trans (tr x y z)⟩,fun a b => sep _ _ a b,c⟩,t⟩
  · rintro ⟨⟨o,sep,c⟩,t⟩
    exact ⟨o.id,fun x y z => (k.com _ _).le.trans (o.tr x y z),fun _ _ => sep,c,t⟩

private theorem model54 {d : X → X → Q} {s : Q → X → X} (k : Quan Q)
    (h : lattice54 k.m k.e d s) : ∃ a : QMod k X, a.rel = d ∧ a.act = s := by
  obtain ⟨c,t⟩ := (bridge54 k d s).mp h
  obtain ⟨a,ha⟩ := full_to_mod c
  refine ⟨a,ha.1,?_⟩
  funext r x
  exact c.1.ext c.2.1 fun y => (ha.2.2.1 r x y).trans (t r x y).symm

private theorem transport54 (a : QMod K X) (b : QMod K Y) (f : X → Y) :
    ((∀ x y, a.le x y → b.le (f x) (f y)) ∧ ∀ r x, b.act r (f x) = f (a.act r x)) ↔
    ((∀ x y, K.e ≤ a.rel x y → K.e ≤ b.rel (f x) (f y)) ∧
      ∀ x r, b.act r (f x) = f (a.act r x)) := by
  simp only [a.under,b.under]
  exact and_congr Iff.rfl ⟨fun h x r => h r x, fun h r x => h x r⟩

theorem solution : Audit.A5556.claim_54 ↔ Audit.A5556s54.claim_1 := by
  constructor
  · intro h Q i m e hm X Y d g s t hd hg f
    let k := pack54 m e hm
    obtain ⟨a,rfl,rfl⟩ := model54 (d := d) (s := s) k hd
    obtain ⟨b,rfl,rfl⟩ := model54 (d := g) (s := t) k hg
    exact (h k a b f).trans (transport54 a b f)
  · intro h Q X Y i k a b f
    exact (h Q k.m k.e (raw54 k) X Y a.rel b.rel a.act b.act
      ((bridge54 k _ _).mpr ⟨a.complete,a.ten⟩)
      ((bridge54 k _ _).mpr ⟨b.complete,b.ten⟩) f).trans (transport54 a b f).symm

end Sub.S8742
