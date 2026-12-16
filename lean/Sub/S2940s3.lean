import Mathlib
import Audit.A2940
import Audit.A2940s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2940s3

theorem solution : Audit.A2940.claim_3 ↔ Audit.A2940s3.claim_1 := by
  have key : ∀ k : ℕ,
      let n := (2 * k) ^ 2
      Audit.A2940.sMax (Audit.A2940.allRows (2 * k)) =
        Audit.A2940s3.sensitivity (Audit.A2940s3.rubinsteinF n) n ∧
      Audit.A2940.bMax (Audit.A2940.allRows (2 * k)) =
        Audit.A2940s3.blockSensitivity (Audit.A2940s3.rubinsteinF n) n := by
    intro k
    set n := (2 * k) ^ 2
    set f := Audit.A2940.allRows (2 * k)
    set g := Audit.A2940s3.rubinsteinF n
    let toNat : Audit.A2940.Grid (2 * k) → ℕ :=
      fun x => x.1.val * (2 * k) + x.2.val + 1
    have toNat_mem : ∀ x : Audit.A2940.Grid (2 * k), toNat x ∈ Finset.Icc 1 n := by
      intro x
      rw [Finset.mem_Icc]
      have hx1 : x.1.val < 2 * k := x.1.isLt
      have hx2 : x.2.val < 2 * k := x.2.isLt
      dsimp [toNat]
      refine ⟨by omega, ?_⟩
      have hmul : x.1.val * (2 * k) + (2 * k) ≤ (2 * k) * (2 * k) := by
        have h1 : x.1.val + 1 ≤ 2 * k := hx1
        calc x.1.val * (2 * k) + (2 * k) = (x.1.val + 1) * (2 * k) := by ring
          _ ≤ (2 * k) * (2 * k) := Nat.mul_le_mul_right (2 * k) h1
      have hn : n = (2 * k) * (2 * k) := by dsimp [n]; ring
      omega
    have toNat_inj : Function.Injective toNat := by
      intro a b hab
      dsimp [toNat] at hab
      have ha1 : a.1.val < 2 * k := a.1.isLt
      have ha2 : a.2.val < 2 * k := a.2.isLt
      have hb1 : b.1.val < 2 * k := b.1.isLt
      have hb2 : b.2.val < 2 * k := b.2.isLt
      have hk : 0 < 2 * k := by omega
      have hdiv : (a.1.val * (2 * k) + a.2.val) / (2 * k) =
          (b.1.val * (2 * k) + b.2.val) / (2 * k) := by
        congr 1; omega
      rw [Nat.add_comm (a.1.val * (2 * k)) a.2.val,
          Nat.add_comm (b.1.val * (2 * k)) b.2.val,
          Nat.mul_comm a.1.val (2 * k),
          Nat.mul_comm b.1.val (2 * k),
          Nat.add_mul_div_left a.2.val a.1.val hk,
          Nat.add_mul_div_left b.2.val b.1.val hk,
          Nat.div_eq_of_lt ha2, Nat.div_eq_of_lt hb2,
          Nat.zero_add, Nat.zero_add] at hdiv
      have h1 : a.1 = b.1 := Fin.ext hdiv
      have h2 : a.2 = b.2 := Fin.ext (by
        rw [hdiv] at hab
        omega)
      exact Prod.ext h1 h2
    have toNat_surj : ∀ m ∈ Finset.Icc 1 n, ∃ x : Audit.A2940.Grid (2 * k), toNat x = m := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hk : 0 < 2 * k := by
        by_contra h0
        have hk0 : 2 * k = 0 := by omega
        have hn0 : n = 0 := by simp [n, hk0]
        omega
      have hm1 : m - 1 < (2 * k) * (2 * k) := by
        have hn : n = (2 * k) * (2 * k) := by dsimp [n]; ring
        omega
      let x1 : Fin (2 * k) := ⟨(m - 1) / (2 * k), Nat.div_lt_of_lt_mul hm1⟩
      let x2 : Fin (2 * k) := ⟨(m - 1) % (2 * k), Nat.mod_lt _ hk⟩
      refine ⟨(x1, x2), ?_⟩
      dsimp [toNat, x1, x2]
      have hdm := Nat.div_add_mod (m - 1) (2 * k)
      rw [Nat.mul_comm ((m - 1) / (2 * k)) (2 * k)]
      omega
    let toSet : Finset (Audit.A2940.Grid (2 * k)) → Finset ℕ := fun B => B.image toNat
    let ofSet : Finset ℕ → Finset (Audit.A2940.Grid (2 * k)) :=
      fun B => Finset.univ.filter (fun x => toNat x ∈ B)
    have toSet_sub : ∀ B, toSet B ⊆ Finset.Icc 1 n := by
      intro B m hm
      rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
      exact toNat_mem x
    have toSet_ofSet : ∀ B, B ⊆ Finset.Icc 1 n → toSet (ofSet B) = B := by
      intro B hB
      ext m
      simp only [toSet, ofSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hm
        rcases toNat_surj m (hB hm) with ⟨x, rfl⟩
        exact ⟨x, hm, rfl⟩
    have ofSet_toSet : ∀ B, ofSet (toSet B) = B := by
      intro B
      ext x
      simp only [ofSet, toSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        rw [← toNat_inj hyx]
        exact hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have toSet_inj : Function.Injective toSet := by
      intro A B hAB
      have := congrArg ofSet hAB
      rwa [ofSet_toSet A, ofSet_toSet B] at this
    have card_toSet : ∀ B, (toSet B).card = B.card :=
      fun B => Finset.card_image_of_injective B toNat_inj
    have disjoint_toSet : ∀ A B, Disjoint (toSet A) (toSet B) ↔ Disjoint A B := by
      intro A B
      simp only [Finset.disjoint_left, toSet, Finset.mem_image]
      constructor
      · intro h x hxA hxB
        exact h ⟨x, hxA, rfl⟩ ⟨x, hxB, rfl⟩
      · rintro h m ⟨x, hxA, rfl⟩ ⟨y, hyB, hyx⟩
        rw [toNat_inj hyx] at hyB
        exact h hxA hyB
    let wToH : Audit.A2940.Bits (Audit.A2940.Grid (2 * k)) → Finset ℕ :=
      fun w => toSet (Finset.univ.filter (fun x => w x = true))
    let hToW : Finset ℕ → Audit.A2940.Bits (Audit.A2940.Grid (2 * k)) :=
      fun H x => decide (toNat x ∈ H)
    have wToH_mem : ∀ w, wToH w ∈ (Finset.Icc 1 n).powerset :=
      fun w => Finset.mem_powerset.mpr (toSet_sub _)
    have mem_wToH : ∀ w x, toNat x ∈ wToH w ↔ w x = true := by
      intro w x
      simp only [wToH, toSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, hyx⟩
        rw [← toNat_inj hyx]
        exact hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have wToH_hToW : ∀ H, H ⊆ Finset.Icc 1 n → wToH (hToW H) = H := by
      intro H hH
      have hfilt : Finset.univ.filter (fun x => hToW H x = true) = ofSet H := by
        ext x
        simp only [ofSet, hToW, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      trans toSet (ofSet H)
      · exact congrArg toSet hfilt
      · exact toSet_ofSet H hH
    have wToH_flip : ∀ w B, wToH (Audit.A2940.flipBits w B) = symmDiff (wToH w) (toSet B) := by
      intro w B
      ext m
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
        rw [Finset.mem_filter] at hx
        have hfx := hx.2
        dsimp [Audit.A2940.flipBits] at hfx
        rw [Finset.mem_symmDiff, mem_wToH]
        have hB : toNat x ∈ toSet B ↔ x ∈ B := by
          simp only [toSet, Finset.mem_image]
          exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← toNat_inj hyx], fun h => ⟨x, h, rfl⟩⟩
        rw [hB]
        by_cases hxB : x ∈ B <;> simp [hxB] at hfx ⊢ <;> exact hfx
      · intro hm
        have hm' : m ∈ Finset.Icc 1 n := by
          rw [Finset.mem_symmDiff] at hm
          rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact toSet_sub _ h1
          · exact toSet_sub _ h1
        rcases toNat_surj m hm' with ⟨x, rfl⟩
        rw [mem_wToH]
        rw [Finset.mem_symmDiff, mem_wToH] at hm
        have hB : toNat x ∈ toSet B ↔ x ∈ B := by
          simp only [toSet, Finset.mem_image]
          exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← toNat_inj hyx], fun h => ⟨x, h, rfl⟩⟩
        rw [hB] at hm
        dsimp [Audit.A2940.flipBits]
        by_cases hxB : x ∈ B <;> simp [hxB] at hm ⊢ <;> exact hm
    have fg_eq : ∀ w, f w = g (wToH w) := by
      intro w
      apply Bool.eq_iff_iff.mpr
      dsimp [f, g, Audit.A2940.allRows, Audit.A2940s3.rubinsteinF]
      simp only [decide_eq_true_eq]
      have hsqrt : Nat.sqrt n = 2 * k := by dsimp [n]; rw [sq]; exact Nat.sqrt_eq (2 * k)
      rw [hsqrt]
      constructor
      · intro hw i hi
        rw [Finset.mem_Icc] at hi
        let r : Fin (2 * k) := ⟨i - 1, by omega⟩
        rcases hw r with ⟨p, hp⟩
        simp only [Audit.A2940s3.rubinsteinG, decide_eq_true_eq]
        have hp_lt : p.val < k := by
          have := p.isLt
          omega
        have hrk : r.val * (2 * k) = 2 * (r.val * k) := by ring
        have hr1k : (r.val + 1) * (2 * k) = 2 * (r.val * k + k) := by ring
        let q : ℕ := r.val * k + p.val + 1
        refine ⟨q, ?_, ?_⟩
        · rw [Audit.A2940s3.rubinsteinDelta, hsqrt, Finset.mem_Icc]
          have hir : i - 1 = r.val := rfl
          have hir1 : i = r.val + 1 := by omega
          rw [hir, hir1, hrk, hr1k]
          dsimp [q]
          omega
        · have hsub : ∀ m, (m ∈ wToH w ∧ m ∈ Audit.A2940s3.rubinsteinDelta n i) ↔
              (m = 2 * q - 1 ∨ m = 2 * q) := by
            intro m
            rw [Audit.A2940s3.rubinsteinDelta, hsqrt, Finset.mem_Icc]
            have hir : i - 1 = r.val := rfl
            have hir1 : i = r.val + 1 := by omega
            rw [hir, hir1, hrk, hr1k]
            constructor
            · rintro ⟨hmw, hm1, hm2⟩
              have hj_lt : m - 2 * (r.val * k) - 1 < 2 * k := by omega
              let j : Fin (2 * k) := ⟨m - 2 * (r.val * k) - 1, hj_lt⟩
              have hto : toNat (r, j) = m := by dsimp [toNat, j]; rw [hrk]; omega
              rw [← hto, mem_wToH] at hmw
              have hslot := (hp j).mp hmw
              dsimp [Audit.A2940.slot, j] at hslot
              have hslot_val : (m - 2 * (r.val * k) - 1) / 2 = p.val := congrArg Fin.val hslot
              dsimp [q]
              omega
            · intro hm
              have h1 : 2 * (r.val * k) + 1 ≤ m := by dsimp [q] at hm; omega
              have h2 : m ≤ 2 * (r.val * k + k) := by dsimp [q] at hm; omega
              refine ⟨?_, h1, h2⟩
              let j : Fin (2 * k) := ⟨m - 2 * (r.val * k) - 1, by omega⟩
              have hto : toNat (r, j) = m := by dsimp [toNat, j]; rw [hrk]; omega
              rw [← hto, mem_wToH]
              apply (hp j).mpr
              apply Fin.ext
              dsimp [Audit.A2940.slot, j, q] at hm ⊢
              omega
          letI := Classical.propDecidable
          ext m
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact hsub m
      · intro hg r
        have hi : r.val + 1 ∈ Finset.Icc 1 (2 * k) := by
          rw [Finset.mem_Icc]
          have := r.isLt
          omega
        have hgr := hg (r.val + 1) hi
        simp only [Audit.A2940s3.rubinsteinG, decide_eq_true_eq] at hgr
        rcases hgr with ⟨q, hq_mem, hq_eq⟩
        rw [Audit.A2940s3.rubinsteinDelta, hsqrt, Finset.mem_Icc] at hq_mem
        have hrk : r.val * (2 * k) = 2 * (r.val * k) := by ring
        have hr1k : (r.val + 1) * (2 * k) = 2 * (r.val * k + k) := by ring
        have hq_lo : 2 * (r.val * k) + 1 ≤ 2 * q := by
          simpa [Nat.add_sub_cancel, hrk] using hq_mem.1
        have hq_hi : 2 * q ≤ 2 * (r.val * k + k) := by
          simpa [hr1k] using hq_mem.2
        have hq_lo2 : r.val * k + 1 ≤ q := by omega
        have hq_hi2 : q ≤ r.val * k + k := by omega
        let p : Audit.A2940.Target (2 * k) := ⟨q - r.val * k - 1, by omega⟩
        refine ⟨p, fun j => ?_⟩
        have hj_mem : toNat (r, j) ∈ Audit.A2940s3.rubinsteinDelta n (r.val + 1) := by
          rw [Audit.A2940s3.rubinsteinDelta, hsqrt, Finset.mem_Icc]
          have hj_lt := j.isLt
          dsimp [toNat]
          rw [hrk, hr1k]
          omega
        have hq_iff : ∀ x, x ∈ wToH w ∧ x ∈ Audit.A2940s3.rubinsteinDelta n (r.val + 1) ↔
            x = 2 * q - 1 ∨ x = 2 * q := by
          letI := Classical.propDecidable
          intro x
          rw [← Finset.mem_inter, hq_eq, Finset.mem_insert, Finset.mem_singleton]
        have hiff : toNat (r, j) ∈ wToH w ↔ toNat (r, j) = 2 * q - 1 ∨ toNat (r, j) = 2 * q := by
          rw [← hq_iff (toNat (r, j))]
          exact ⟨fun h => ⟨h, hj_mem⟩, fun h => h.1⟩
        rw [mem_wToH] at hiff
        rw [hiff]
        dsimp [toNat]
        rw [hrk]
        constructor
        · intro h
          apply Fin.ext
          change j.val / 2 = q - r.val * k - 1
          omega
        · intro h
          have hv : j.val / 2 = q - r.val * k - 1 := congrArg Fin.val h
          omega
    have hs : Audit.A2940.sMax f = Audit.A2940s3.sensitivity g n := by
      have hsens : ∀ w, (Audit.A2940.singles f w).card = Audit.A2940s3.sensitivityAt g n (wToH w) := by
        intro w
        rw [← card_toSet]
        congr 1
        ext m
        simp only [toSet, Audit.A2940.singles, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨toNat_mem x, ?_⟩
          have hto : toSet {x} = {toNat x} := by simp [toSet]
          rw [fg_eq w, fg_eq (Audit.A2940.flipBits w {x}), wToH_flip, hto] at hx
          exact Ne.symm hx
        · rintro ⟨hm, hne⟩
          rcases toNat_surj m hm with ⟨x, rfl⟩
          refine ⟨x, ?_, rfl⟩
          have hto : toSet {x} = {toNat x} := by simp [toSet]
          rw [fg_eq w, fg_eq (Audit.A2940.flipBits w {x}), wToH_flip, hto]
          exact Ne.symm hne
      apply le_antisymm
      · apply Finset.sup_le
        intro w _
        rw [hsens w]
        exact Finset.le_sup (wToH_mem w)
      · apply Finset.sup_le
        intro H hH
        have hHsub := Finset.mem_powerset.mp hH
        rw [← wToH_hToW H hHsub, ← hsens (hToW H)]
        exact Finset.le_sup (f := fun w => (Audit.A2940.singles f w).card) (Finset.mem_univ (hToW H))
    have hb : Audit.A2940.bMax f = Audit.A2940s3.blockSensitivity g n := by
      have hbat : ∀ w, Audit.A2940.bAt f w = Audit.A2940s3.blockSensitivityAt g n (wToH w) := by
        intro w
        classical
        apply le_antisymm
        · apply Finset.sup_le
          intro D _
          by_cases hD : Audit.A2940.packing f w D
          · simp only [hD, ↓reduceIte]
            let D' := D.image toSet
            have hD' : D' ∈ (Finset.Icc 1 n).powerset.powerset.filter (fun BSet =>
                (∀ B ∈ BSet, g (wToH w) ≠ g (symmDiff (wToH w) B)) ∧
                (∀ B₁ ∈ BSet, ∀ B₂ ∈ BSet, B₁ ≠ B₂ → Disjoint B₁ B₂)) := by
              rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨?_, ?_, ?_⟩
              · intro B' hB'
                rcases Finset.mem_image.mp hB' with ⟨B, _, rfl⟩
                exact Finset.mem_powerset.mpr (toSet_sub B)
              · intro B' hB'
                rcases Finset.mem_image.mp hB' with ⟨B, hBD, rfl⟩
                have hsens := hD.1 B hBD
                dsimp [Audit.A2940.sensitive] at hsens
                rw [fg_eq, fg_eq, wToH_flip] at hsens
                exact Ne.symm hsens
              · intro B₁' hB₁' B₂' hB₂' hne
                rcases Finset.mem_image.mp hB₁' with ⟨B₁, hB₁D, rfl⟩
                rcases Finset.mem_image.mp hB₂' with ⟨B₂, hB₂D, rfl⟩
                have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
                exact (disjoint_toSet B₁ B₂).mpr (hD.2 hB₁D hB₂D hBne)
            have hcard : D.card = D'.card := (Finset.card_image_of_injective D toSet_inj).symm
            rw [hcard]
            exact Finset.le_sup hD'
          · simp only [hD, ↓reduceIte]
            exact Nat.zero_le _
        · apply Finset.sup_le
          intro BSet hBSet
          rw [Finset.mem_filter, Finset.mem_powerset] at hBSet
          rcases hBSet with ⟨hBSet_sub, hsens_all, hdisj_all⟩
          let D := BSet.image ofSet
          have hD : Audit.A2940.packing f w D := by
            refine ⟨?_, ?_⟩
            · intro B hB
              rcases Finset.mem_image.mp hB with ⟨B', hB'BSet, rfl⟩
              have hB'_sub : B' ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hBSet_sub hB'BSet)
              dsimp [Audit.A2940.sensitive]
              rw [fg_eq, fg_eq, wToH_flip, toSet_ofSet B' hB'_sub]
              exact Ne.symm (hsens_all B' hB'BSet)
            · intro B₁ hB₁ B₂ hB₂ hne
              rcases Finset.mem_image.mp hB₁ with ⟨B₁', hB₁'BSet, rfl⟩
              rcases Finset.mem_image.mp hB₂ with ⟨B₂', hB₂'BSet, rfl⟩
              have hB₁'_sub : B₁' ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hBSet_sub hB₁'BSet)
              have hB₂'_sub : B₂' ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hBSet_sub hB₂'BSet)
              have hBne' : B₁' ≠ B₂' := fun h => hne (by rw [h])
              have hdisj := hdisj_all B₁' hB₁'BSet B₂' hB₂'BSet hBne'
              rw [← toSet_ofSet B₁' hB₁'_sub, ← toSet_ofSet B₂' hB₂'_sub, disjoint_toSet] at hdisj
              exact hdisj
          have hofSet_inj : Set.InjOn ofSet BSet := by
            intro B₁' hB₁' B₂' hB₂' hEq
            have h1 := Finset.mem_powerset.mp (hBSet_sub hB₁')
            have h2 := Finset.mem_powerset.mp (hBSet_sub hB₂')
            rw [← toSet_ofSet B₁' h1, ← toSet_ofSet B₂' h2, hEq]
          have hcard : BSet.card = D.card := (Finset.card_image_of_injOn hofSet_inj).symm
          rw [hcard]
          refine le_trans ?_ (Finset.le_sup (f := fun S =>
            if Audit.A2940.packing f w S then S.card else 0) (Finset.mem_univ D))
          simp only [hD, ↓reduceIte, le_refl]
      apply le_antisymm
      · apply Finset.sup_le
        intro w _
        rw [hbat w]
        exact Finset.le_sup (wToH_mem w)
      · apply Finset.sup_le
        intro H hH
        have hHsub := Finset.mem_powerset.mp hH
        rw [← wToH_hToW H hHsub, ← hbat (hToW H)]
        exact Finset.le_sup (f := Audit.A2940.bAt f) (Finset.mem_univ (hToW H))
    exact ⟨hs, hb⟩
  constructor
  · intro h3 n hn_even hn_sq
    rcases hn_sq with ⟨r, rfl⟩
    have hr : Even r := (Nat.even_mul.mp hn_even).elim id id
    rcases hr with ⟨k, rfl⟩
    have hrr : (k + k) * (k + k) = (2 * k) ^ 2 := by ring
    rw [hrr]
    rcases key k with ⟨hs, hb⟩
    rw [← hs, ← hb]
    exact h3 k
  · intro h1 k
    dsimp only
    rcases key k with ⟨hs, hb⟩
    rw [hs, hb]
    exact h1 ((2 * k) ^ 2) ⟨2 * k * k, by ring⟩ ⟨2 * k, by ring⟩

end Sub.S2940s3
