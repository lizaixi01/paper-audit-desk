import Audit.A4985
import Audit.A4985s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5042

open Audit.A4985 Audit.A4985s18

-- Match the printed labels with the chart indices.
def encode11 : LB11 → D11
  | .zero => ⟨0⟩
  | .q => ⟨1⟩
  | .e => ⟨2⟩
  | .k => ⟨3⟩
  | .c => ⟨4⟩
  | .rho => ⟨5⟩
  | .m => ⟨6⟩
  | .t => ⟨7⟩
  | .s => ⟨8⟩
  | .d => ⟨9⟩
  | .one => ⟨10⟩

def decode11 (i : Fin 11) : LB11 :=
  ![LB11.zero, LB11.q, LB11.e, LB11.k, LB11.c, LB11.rho,
    LB11.m, LB11.t, LB11.s, LB11.d, LB11.one] i

theorem encode11_inj : Function.Injective encode11 := by
  have left : ∀ x, decode11 (encode11 x).id = x := by intro x; cases x <;> rfl
  intro x y h
  exact (left x).symm.trans ((congrArg (fun z : D11 => decode11 z.id) h).trans (left y))

theorem encode11_surj : Function.Surjective encode11 := by
  have right : ∀ i : Fin 11, (encode11 (decode11 i)).id = i := by decide +kernel
  rintro ⟨i⟩
  exact ⟨decode11 i, congrArg (fun j => (⟨j⟩ : D11)) (right i)⟩

theorem encode11_mul (x y : LB11) :
    encode11 (table2 x y) = full11 (encode11 x) (encode11 y) := by
  cases x <;> cases y <;> rfl

theorem encode11_order (x y : LB11) :
    encode11 x ≤ encode11 y ↔ le11 x y = true := by
  cases x <;> cases y <;> rfl

theorem encode11_unit : encode11 .e = e11 := rfl

theorem solution : Audit.A4985.claim_18 ↔ Audit.A4985s18.claim_1 := by
  constructor
  · intro h
    change Neutral Set.univ e11 full11 at h
    have comm : ∀ x y, table2 x y = table2 y x := by
      intro x y
      apply encode11_inj
      rw [encode11_mul, encode11_mul]
      exact h.comm _ trivial _ trivial
    have inc : ∀ x y z, le11 x y → le11 (table2 z x) (table2 z y) := by
      intro x y z hxy
      apply (encode11_order _ _).mp
      rw [encode11_mul, encode11_mul]
      exact h.inc _ trivial _ trivial _ trivial ((encode11_order x y).mpr hxy)
    refine ⟨comm, ?_, ?_, inc, ?_⟩
    · intro x y z
      apply encode11_inj
      simp only [encode11_mul]
      exact h.assoc _ trivial _ trivial _ trivial
    · intro x y z hxy
      rw [comm x z, comm y z]
      exact inc x y z hxy
    · intro x
      rw [comm x .e]
      apply And.intro <;> apply encode11_inj <;>
        rw [encode11_mul, encode11_unit] <;> exact h.unit _ trivial
  · rintro ⟨comm, assoc, _, inc, unit⟩
    change Neutral Set.univ e11 full11
    refine ⟨⟨⟨fun _ _ _ _ => trivial, ?_, ?_⟩, ?_⟩, trivial, ?_⟩
    · intro a _ b _
      obtain ⟨x, rfl⟩ := encode11_surj a
      obtain ⟨y, rfl⟩ := encode11_surj b
      rw [← encode11_mul, ← encode11_mul, comm x y]
    · intro a _ b _ c _
      obtain ⟨x, rfl⟩ := encode11_surj a
      obtain ⟨y, rfl⟩ := encode11_surj b
      obtain ⟨z, rfl⟩ := encode11_surj c
      simp only [← encode11_mul, assoc]
    · intro a _ b _ c _ hbc
      obtain ⟨x, rfl⟩ := encode11_surj a
      obtain ⟨y, rfl⟩ := encode11_surj b
      obtain ⟨z, rfl⟩ := encode11_surj c
      rw [← encode11_mul, ← encode11_mul]
      exact (encode11_order _ _).mpr (inc y z x ((encode11_order y z).mp hbc))
    · intro a _
      obtain ⟨x, rfl⟩ := encode11_surj a
      rw [← encode11_unit, ← encode11_mul, (unit x).1]

end Sub.S5042
