import Mathlib
import Audit.A3293

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9323

open Audit.A3293

theorem prove_claim_8 : Audit.A3293.claim_8 := by
  intro A _ B X hX
  have hlamInv : ∀ c d : A, lamInv B.toCircGroup c d
      = lamG B.toCircGroup (B.oinv c) d := by
    intro c d
    apply lamG_inj B.toCircGroup c
    rw [lamInv_lam, ← lamG_comp_of_brace B c (B.oinv c) d, B.omul_oinv]
    exact (prove_sub_6 A B d).symm
  have hlam : ∀ (a : A) {x : A}, x ∈ X → lamG B.toCircGroup a x ∈ X := by
    intro a x hx
    have h := hX x hx a 1
    simpa using h
  have hconj : ∀ (b : A) {x : A}, x ∈ X → b * x * b⁻¹ ∈ X := by
    intro b x hx
    have h1 : lamG B.toCircGroup 1 x = x := by
      rw [← oone_eq_one_of_brace B.toCircGroup B.compat]
      exact prove_sub_6 A B x
    have h := hX x hx 1 b
    rwa [h1] at h
  have hrho1 : ∀ {a b : A}, b ∈ X → (rho B (a, b)).1 ∈ X :=
    fun hb => hlam _ hb
  have hrho2 : ∀ {a b : A}, a ∈ X → b ∈ X → (rho B (a, b)).2 ∈ X := by
    intro a b ha _hb
    have h := congrArg Prod.snd (rhoPaper_eq B (a, b))
    rw [← h]
    show lamInv B.toCircGroup (lamG B.toCircGroup a b)
        ((B.omul a b)⁻¹ * a * B.omul a b) ∈ X
    rw [hlamInv]
    apply hlam
    have hc := hconj (B.omul a b)⁻¹ ha
    simpa using hc
  have key : ∀ a b : A,
      lamG B.toCircGroup (lamG B.toCircGroup a b) (rho2 B a b)
        = (lamG B.toCircGroup a b)⁻¹ * a * (lamG B.toCircGroup a b) := by
    intro a b
    simp only [lamG, rho2, rho1]
    rw [← B.omul_assoc, B.omul_oinv, B.oone_omul]
    simp [mul_assoc]
  obtain ⟨hrbij, hsigma, htau, hybe, -⟩ := prove_claim_7 A B
  refine ⟨fun p => (⟨(rho B (p.1.val, p.2.val)).1, hrho1 p.2.2⟩,
      ⟨(rho B (p.1.val, p.2.val)).2, hrho2 p.1.2 p.2.2⟩), ⟨?_, ?_, ?_, ?_⟩,
    fun p => ⟨rfl, rfl⟩⟩
  · constructor
    · intro p q h
      have h1 : (rho B (p.1.val, p.2.val)).1 = (rho B (q.1.val, q.2.val)).1 :=
        congrArg Subtype.val (congrArg Prod.fst h)
      have h2 : (rho B (p.1.val, p.2.val)).2 = (rho B (q.1.val, q.2.val)).2 :=
        congrArg Subtype.val (congrArg Prod.snd h)
      have h3 : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
        hrbij.1 (Prod.ext h1 h2)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h3))
        (Subtype.ext (congrArg Prod.snd h3))
    · rintro ⟨u, v⟩
      obtain ⟨⟨a, b⟩, hab⟩ := hrbij.2 (u.val, v.val)
      have hu : lamG B.toCircGroup a b = u.val := congrArg Prod.fst hab
      have hv : rho2 B a b = v.val := congrArg Prod.snd hab
      have ha : a ∈ X := by
        have hk := key a b
        rw [hu, hv] at hk
        have hmem : u.val * lamG B.toCircGroup u.val v.val * u.val⁻¹ ∈ X :=
          hconj u.val (hlam u.val v.2)
        rw [hk] at hmem
        have heq : u.val * (u.val⁻¹ * a * u.val) * u.val⁻¹ = a := by
          simp [mul_assoc]
        rwa [heq] at hmem
      have hb : b ∈ X := by
        have hmem : lamG B.toCircGroup (B.oinv a) u.val ∈ X := hlam _ u.2
        rw [← hlamInv, ← hu, lam_lamInv] at hmem
        exact hmem
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Prod.ext (Subtype.ext hu) (Subtype.ext hv)⟩
  · intro a
    constructor
    · intro p q h
      have h1 : (rho B (a.val, p.val)).1 = (rho B (a.val, q.val)).1 :=
        congrArg Subtype.val h
      exact Subtype.ext ((hsigma a.val).1 h1)
    · intro u
      obtain ⟨b, hb⟩ := (hsigma a.val).2 u.val
      have hb' : lamG B.toCircGroup a.val b = u.val := hb
      have hbX : b ∈ X := by
        have hmem : lamG B.toCircGroup (B.oinv a.val) u.val ∈ X := hlam _ u.2
        rw [← hlamInv, ← hb', lam_lamInv] at hmem
        exact hmem
      exact ⟨⟨b, hbX⟩, Subtype.ext hb⟩
  · intro b
    constructor
    · intro p q h
      have h1 : (rho B (p.val, b.val)).2 = (rho B (q.val, b.val)).2 :=
        congrArg Subtype.val h
      exact Subtype.ext ((htau b.val).1 h1)
    · intro v
      obtain ⟨a, ha⟩ := (htau b.val).2 v.val
      have ha' : rho2 B a b.val = v.val := ha
      have haX : a ∈ X := by
        set u := lamG B.toCircGroup a b.val with hu
        have huX : u ∈ X := hlam a b.2
        have hk := key a b.val
        rw [ha'] at hk
        have hmem : u * lamG B.toCircGroup u v.val * u⁻¹ ∈ X :=
          hconj u (hlam u v.2)
        rw [hk] at hmem
        have heq : u * (u⁻¹ * a * u) * u⁻¹ = a := by simp [mul_assoc]
        rwa [heq] at hmem
      exact ⟨⟨a, haX⟩, Subtype.ext ha⟩
  · intro t
    have h := hybe (t.1.val, t.2.1.val, t.2.2.val)
    apply Prod.ext
    · apply Subtype.ext
      show (r12map B (r23map B (r12map B (t.1.val, t.2.1.val, t.2.2.val)))).1
          = (r23map B (r12map B (r23map B (t.1.val, t.2.1.val, t.2.2.val)))).1
      exact congrArg Prod.fst h
    · apply Prod.ext
      · apply Subtype.ext
        show (r12map B (r23map B (r12map B (t.1.val, t.2.1.val, t.2.2.val)))).2.1
            = (r23map B (r12map B (r23map B (t.1.val, t.2.1.val, t.2.2.val)))).2.1
        exact congrArg Prod.fst (congrArg Prod.snd h)
      · apply Subtype.ext
        show (r12map B (r23map B (r12map B (t.1.val, t.2.1.val, t.2.2.val)))).2.2
            = (r23map B (r12map B (r23map B (t.1.val, t.2.1.val, t.2.2.val)))).2.2
        exact congrArg Prod.snd (congrArg Prod.snd h)

end Sub.S9323
