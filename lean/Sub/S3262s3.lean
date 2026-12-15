import Mathlib
import Audit.A3262
import Audit.A3262s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3262s3

theorem solution : Audit.A3262.claim_3 ↔ Audit.A3262s3.claim_1 := by
  have arrow_eq : ∀ (Q : Audit.A3262.QuiverData) (C : Set Q.A) (a : Q.A),
      Audit.A3262.arrowGrade Q C a = Audit.A3262s3.indOf C a := by
    intro Q C a
    by_cases h : a ∈ C
    · have h1 : Audit.A3262.arrowGrade Q C a = 1 := by
        simp [Audit.A3262.arrowGrade, h]
      have h2 : Audit.A3262s3.indOf C a = 1 := by
        simp [Audit.A3262s3.indOf, h]
      rw [h1, h2]
    · have h1 : Audit.A3262.arrowGrade Q C a = 0 := by
        simp [Audit.A3262.arrowGrade, h]
      have h2 : Audit.A3262s3.indOf C a = 0 := by
        simp [Audit.A3262s3.indOf, h]
      rw [h1, h2]
  have walk_to_list : ∀ {Q : Audit.A3262.QuiverData} {x y : Q.V},
      (p : Audit.A3262s3.Walk Q.s Q.e x y) →
      ∃ w : List (Q.A × Bool), Audit.A3262.IsWalk Q x y w ∧
        ∀ D : Set Q.A, Audit.A3262.walkGrade Q D w = Audit.A3262s3.gradeWalk D p := by
    intro Q x y p
    induction p with
    | nil x =>
      refine ⟨[], rfl, fun D => ?_⟩
      rfl
    | cons d p ih =>
      obtain ⟨w, hw, hg⟩ := ih
      cases d with
      | fwd a hs he =>
        refine ⟨(a, true) :: w, ⟨?_, ?_⟩, fun D => ?_⟩
        · exact hs
        · show Audit.A3262.IsWalk Q (Q.e a) _ w
          rw [he]
          exact hw
        · show Audit.A3262.arrowGrade Q D a + Audit.A3262.walkGrade Q D w =
            Audit.A3262s3.indOf D a + Audit.A3262s3.gradeWalk D p
          rw [arrow_eq Q D a, hg D]
      | inv a hs he =>
        refine ⟨(a, false) :: w, ⟨?_, ?_⟩, fun D => ?_⟩
        · exact hs
        · show Audit.A3262.IsWalk Q (Q.s a) _ w
          rw [he]
          exact hw
        · show -Audit.A3262.arrowGrade Q D a + Audit.A3262.walkGrade Q D w =
            -Audit.A3262s3.indOf D a + Audit.A3262s3.gradeWalk D p
          rw [arrow_eq Q D a, hg D]
  have list_to_walk : ∀ {Q : Audit.A3262.QuiverData} {x y : Q.V}
      (w : List (Q.A × Bool)), Audit.A3262.IsWalk Q x y w →
      ∃ p : Audit.A3262s3.Walk Q.s Q.e x y,
        ∀ D : Set Q.A, Audit.A3262s3.gradeWalk D p = Audit.A3262.walkGrade Q D w := by
    intro Q x y w
    induction w generalizing x y with
    | nil =>
      intro hw
      have hxy : x = y := hw
      subst hxy
      refine ⟨Audit.A3262s3.Walk.nil x, fun D => ?_⟩
      rfl
    | cons st rest ih =>
      intro hw
      obtain ⟨a, b⟩ := st
      obtain ⟨h1, h2⟩ := hw
      obtain ⟨p, hp⟩ := ih h2
      cases b with
      | true =>
        refine ⟨Audit.A3262s3.Walk.cons (Audit.A3262s3.DAr.fwd a h1 rfl) p, fun D => ?_⟩
        show Audit.A3262s3.indOf D a + Audit.A3262s3.gradeWalk D p =
          Audit.A3262.arrowGrade Q D a + Audit.A3262.walkGrade Q D rest
        rw [hp D, arrow_eq Q D a]
      | false =>
        refine ⟨Audit.A3262s3.Walk.cons (Audit.A3262s3.DAr.inv a h1 rfl) p, fun D => ?_⟩
        show -Audit.A3262s3.indOf D a + Audit.A3262s3.gradeWalk D p =
          -Audit.A3262.arrowGrade Q D a + Audit.A3262.walkGrade Q D rest
        rw [hp D, arrow_eq Q D a]
  have compat_eq : ∀ (Q : Audit.A3262.QuiverData) (C C' : Set Q.A),
      Audit.A3262.Compatible Q C C' ↔ Audit.A3262s3.Compatible Q.s Q.e C C' := by
    intro Q C C'
    constructor
    · intro h x p
      obtain ⟨w, hw, hg⟩ := walk_to_list p
      rw [← hg C, ← hg C']
      exact h x w hw
    · intro h x w hw
      obtain ⟨p, hp⟩ := list_to_walk w hw
      rw [← hp C, ← hp C']
      exact h x p
  have exist_eq : ∀ (Q : Audit.A3262.QuiverData) (C C' : Set Q.A),
      (∃ f : Audit.A3262.QuiverIso (Audit.A3262.coverQuiver Q C)
          (Audit.A3262.coverQuiver Q C'),
        (∀ v, (Audit.A3262.piHom Q C').onV (f.onV v) = (Audit.A3262.piHom Q C).onV v) ∧
        (∀ a, (Audit.A3262.piHom Q C').onA (f.onA a) = (Audit.A3262.piHom Q C).onA a) ∧
        (∀ v, f.onV ((Audit.A3262.tauHom Q C).onV v) =
          (Audit.A3262.tauHom Q C').onV (f.onV v)) ∧
        (∀ a, f.onA ((Audit.A3262.tauHom Q C).onA a) =
          (Audit.A3262.tauHom Q C').onA (f.onA a))) ↔
      ∃ (fv : Q.V × ℤ → Q.V × ℤ) (fa : Q.A × ℤ → Q.A × ℤ),
        Function.Bijective fv ∧
        Function.Bijective fa ∧
        (∀ d : Q.A × ℤ, fv (Audit.A3262s3.sourceZ Q.s d) =
          Audit.A3262s3.sourceZ Q.s (fa d)) ∧
        (∀ d : Q.A × ℤ, fv (Audit.A3262s3.targetZ Q.e C d) =
          Audit.A3262s3.targetZ Q.e C' (fa d)) ∧
        (∀ v : Q.V × ℤ, (fv v).1 = v.1) ∧
        (∀ d : Q.A × ℤ, (fa d).1 = d.1) ∧
        (∀ v : Q.V × ℤ, fv (v.1, v.2 + 1) = ((fv v).1, (fv v).2 + 1)) ∧
        (∀ d : Q.A × ℤ, fa (d.1, d.2 + 1) = ((fa d).1, (fa d).2 + 1)) := by
    intro Q C C'
    constructor
    · rintro ⟨f, hpiV, hpiA, htauV, htauA⟩
      refine ⟨f.onV, f.onA, ⟨f.left_invV.injective, f.right_invV.surjective⟩,
        ⟨f.left_invA.injective, f.right_invA.surjective⟩, fun d => ?_, fun d => ?_,
        fun v => hpiV v, fun d => hpiA d, fun v => htauV v, fun d => htauA d⟩
      · exact (f.map_s d).symm
      · have h : (Q.e (f.onA d).1, (f.onA d).2 - Audit.A3262.arrowGrade Q C' (f.onA d).1) =
            f.onV (Q.e d.1, d.2 - Audit.A3262.arrowGrade Q C d.1) := f.map_e d
        rw [arrow_eq Q C' (f.onA d).1, arrow_eq Q C d.1] at h
        exact h.symm
    · rintro ⟨fv, fa, hbv, hba, hsrc, htgt, hfstV, hfstA, hshV, hshA⟩
      obtain ⟨invV, hinvVl, hinvVr⟩ := Function.bijective_iff_has_inverse.mp hbv
      obtain ⟨invA, hinvAl, hinvAr⟩ := Function.bijective_iff_has_inverse.mp hba
      refine ⟨{ onV := fv
                onA := fa
                map_s := fun d => by
                  show (Q.s (fa d).1, (fa d).2) = fv (Q.s d.1, d.2)
                  exact (hsrc d).symm
                map_e := fun d => by
                  show (Q.e (fa d).1, (fa d).2 - Audit.A3262.arrowGrade Q C' (fa d).1) =
                    fv (Q.e d.1, d.2 - Audit.A3262.arrowGrade Q C d.1)
                  rw [arrow_eq Q C' (fa d).1, arrow_eq Q C d.1]
                  exact (htgt d).symm
                invV := invV
                invA := invA
                left_invV := hinvVl
                right_invV := hinvVr
                left_invA := hinvAl
                right_invA := hinvAr }, fun v => hfstV v, fun d => hfstA d,
        fun v => hshV v, fun d => hshA d⟩
  constructor
  · intro h V A s e C C'
    exact (compat_eq ⟨V, A, s, e⟩ C C').symm.trans
      ((h ⟨V, A, s, e⟩ C C').trans (exist_eq ⟨V, A, s, e⟩ C C'))
  · intro h Q C C'
    exact (compat_eq Q C C').trans
      ((h Q.V Q.A Q.s Q.e C C').trans (exist_eq Q C C').symm)

end Sub.S3262s3
