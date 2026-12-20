import Mathlib
import Audit.A5487
import Audit.A5487s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5487s17

-- Revalidation of the structural proof in Sub.S8500 originally submitted by ysuny1172.
open Audit.A5487
open Set Filter Topology
open scoped ENNReal
open Audit.A5487s17 (distLaw opLaw combine strict)

theorem dist (f : ℝ≥0∞ → U) : DCond f ↔ distLaw f := by
  constructor
  · rintro ⟨u,a,b,g⟩
    exact ⟨a,b,u,fun i h => g i h.1 h.2⟩
  rintro ⟨a,b,u,g⟩
  exact ⟨u,a,b,fun i p q => g i ⟨p,q⟩⟩

theorem tri (T : Op) : Tri T ↔ opLaw 1 T := by
  constructor
  · intro h
    exact ⟨h.unit,h.comm,fun a b c => (h.assoc a b c).symm,
      fun _ _ _ h' => h.mono le_rfl h',fun _ _ _ h' => h.mono h' le_rfl⟩
  rintro ⟨e,w,u,p,q⟩
  exact ⟨⟨fun x => (w _ _).trans (e _),w,by intro x y z t a b;exact (q y a).trans (p z b)⟩,fun a b c => (u a b c).symm⟩

theorem dual (L : OpL) : Conorm L ↔ opLaw 0 L := by
  constructor
  · intro h
    exact ⟨h.unit,h.comm,fun a b c => (h.assoc a b c).symm,
      fun _ _ _ h' => h.mono le_rfl h',fun _ _ _ h' => h.mono h' le_rfl⟩
  rintro ⟨e,w,u,p,q⟩
  exact ⟨by intro x y z t a b;exact (q y a).trans (p z b),
    fun x => ⟨e x,(w _ _).trans (e _)⟩,w,fun a b c => (u a b c).symm⟩

theorem formula (L : OpL) (T : Op) (f g : Ddf) :
    (ten L T f g).val=combine L T f g := by
  funext x
  by_cases e : x=⊤
  · subst x
    rw [combine,ite_eq_left rfl]
    exact (ten L T f g).inf
  rw [combine,ite_eq_right e]
  exact le_antisymm ((ten_bound e).mpr fun r s h => le_sSup ⟨r,s,h,rfl⟩)
    (sSup_le (by rintro _ ⟨r,s,h,rfl⟩;exact ten_term h))

theorem preserve (L : OpL) (T : Op) :
    ClosedPair (ten L T) Strong Strong Strong ↔
      ∀ f g, strict f → strict g → strict (combine L T f g) := by
  constructor
  · rintro h f g ⟨p,c,m⟩ ⟨q,d,n⟩
    let F : Ddf := ⟨f,(dist _).mpr p⟩
    let G : Ddf := ⟨g,(dist _).mpr q⟩
    have z := h F G ⟨c,m⟩ ⟨d,n⟩
    rw [show combine L T f g=(ten L T F G).val from (formula L T F G).symm]
    exact ⟨(dist _).mp (ten L T F G).property,z⟩
  intro h f g p q
  have z := h f g ⟨(dist _).mp f.property,p⟩ ⟨(dist _).mp g.property,q⟩
  rw [←formula] at z
  exact z.2

theorem orderTests (L : OpL) (T : Op) :
    LS L ∧ TSprint T ↔
     (∀ a x b y, a < x → b < y → L a b < L x y) ∧
     (∀ x y a b, x < y → a < b → T x y < T a b) := by
  exact ⟨fun h => ⟨fun a x b y => h.1 a b x y,h.2⟩,
    fun h => ⟨fun a b x y => h.1 a x b y,h.2⟩⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5487.claim_17 ↔ Audit.A5487s17.claim_1 := by
  constructor
  · intro h T L a b c d
    exact (preserve L T).symm.trans
      ((h T L ((tri _).mpr a) b ((dual _).mpr c) d).1.trans (orderTests L T))
  intro h T L a b c d
  have e := (preserve L T).trans
    ((h T L ((tri _).mp a) b ((dual _).mp c) d).trans (orderTests L T).symm)
  exact ⟨e,fun w => ⟨ten_algebra ⟨a,cont_left a.ct.mono b⟩ ⟨c,continuous_rc d c⟩,
    ⟨basisD,basis_strong⟩,e.mpr w⟩⟩

end Sub.S5487s17
