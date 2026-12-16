import Mathlib
import Audit.A3730
import Audit.A3730s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3730s1

theorem solution : Audit.A3730.claim_1 ↔ Audit.A3730s1.claim_1 := by
  constructor
  · intro hA
    intro S A _ _ m policy behavior mu q hB
    obtain ⟨hbeh, htrans, hpol, hmu, hbehpos, -⟩ := hB
    by_cases hS : Nonempty S
    · by_cases hAt : Nonempty A
      · haveI := hS
        haveI := hAt
        obtain ⟨s0⟩ := hS
        let M' : Audit.A3730.MDPStruct S A :=
          ⟨m.reward, m.transition, htrans.1, htrans.2⟩
        obtain ⟨α0, hα⟩ := hA S A M' policy (fun _ => behavior) mu (q 0) m.gamma 0
          (fun n s => ⟨fun a => (hpol n).1 s a, (hpol n).2 s⟩)
          (fun n s => ⟨fun a => hbeh.1 s a, hbeh.2 s⟩)
          (fun n s a => hbehpos s a)
          (fun n s => ⟨fun a => (hmu n).1 s a, (hmu n).2 s⟩)
          m.gamma_range.1 m.gamma_range.2
        have hg := hα α0 le_rfl s0
        have h0 : (0 : ℝ) < 0 := by
          simp only [Audit.A3730.CQLIterConst, Audit.A3730.TrueIterSeq] at hg
          linarith [hg]
        refine ⟨fun _ => 1, fun n => Nat.rec (motive := fun _ => Audit.A3730s1.QFunction S A) (q 0)
          (fun k qk => Audit.A3730s1.CQLUpdate m (policy k) qk (mu k) behavior 1) n, ?_, ?_, ?_⟩
        · intro k
          norm_num
        · intro k
          rfl
        · intro k s
          linarith [h0]
      · haveI : IsEmpty A := not_nonempty_iff.mp hAt
        obtain ⟨s0⟩ := hS
        have hsum := hbeh.2 s0
        have hsum0 : ∑ a, behavior s0 a = 0 := by simp
        rw [hsum] at hsum0
        have h0 : (0 : ℝ) < 0 := by linarith [hsum0]
        refine ⟨fun _ => 1, fun n => Nat.rec (motive := fun _ => Audit.A3730s1.QFunction S A) (q 0)
          (fun k qk => Audit.A3730s1.CQLUpdate m (policy k) qk (mu k) behavior 1) n, ?_, ?_, ?_⟩
        · intro k
          norm_num
        · intro k
          rfl
        · intro k s
          linarith [h0]
    · refine ⟨fun _ => 1, fun n => Nat.rec (motive := fun _ => Audit.A3730s1.QFunction S A) (q 0)
        (fun k qk => Audit.A3730s1.CQLUpdate m (policy k) qk (mu k) behavior 1) n, ?_, ?_, ?_⟩
      · intro k
        norm_num
      · intro k
        rfl
      · intro k s
        cases hS ⟨s⟩
  · intro hB
    intro S A _ _ _ _ M π β μ q0 γ k hπ hβ hβpos hμ hγpos hγlt
    obtain ⟨s0⟩ := ‹Nonempty S›
    have hbound : ∀ s a, |M.reward s a| ≤ ∑ s', ∑ a', |M.reward s' a'| := by
      intro s a
      apply le_trans _ (Finset.single_le_sum (f := fun s' => ∑ a', |M.reward s' a'|)
        (fun s' _ => Finset.sum_nonneg fun a' _ => abs_nonneg _) (Finset.mem_univ s))
      exact Finset.single_le_sum (f := fun a' => |M.reward s a'|)
        (fun a' _ => abs_nonneg _) (Finset.mem_univ a)
    have hnonneg : 0 ≤ ∑ s', ∑ a', |M.reward s' a'| := by
      apply Finset.sum_nonneg
      intro s _
      apply Finset.sum_nonneg
      intro a _
      exact abs_nonneg _
    obtain ⟨alpha, qHat, -, -, hgap⟩ := hB S A
      { reward := M.reward
        transition := M.trans
        gamma := γ
        rewardMax := ∑ s', ∑ a', |M.reward s' a'|
        reward_bound := hbound
        rewardMax_nonneg := hnonneg
        gamma_range := ⟨hγpos, hγlt⟩ }
      π (β 0) (fun _ => β 0) (fun n => Audit.A3730.TrueIterSeq M π γ q0 n)
      ⟨⟨fun s a => (hβ 0 s).1 a, fun s => (hβ 0 s).2⟩,
       ⟨M.trans_nonneg, M.trans_sum⟩,
       fun n => ⟨fun s a => (hπ n s).1 a, fun s => (hπ n s).2⟩,
       fun n => ⟨fun s a => (hβ 0 s).1 a, fun s => (hβ 0 s).2⟩,
       fun s a => hβpos 0 s a,
       fun n => by
         funext s a
         rfl⟩
    have hg := hgap 0 s0
    have h0 : (0 : ℝ) < 0 := by
      simp only [Audit.A3730s1.ExpectedQGap, Audit.A3730s1.ActionExpectation] at hg
      linarith [hg]
    linarith [h0]

end Sub.S3730s1
