/- Reading edition
Uses finite union bounds to construct nondegenerate prime power residues that
approximately preserve an integer matrix relation between lifted coordinates.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem event_measure_mono2 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono fun ω hω => h ω hω

private theorem event_measure_or_le (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B := by
  unfold prob
  have h : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
  rw [h]
  exact measureReal_union_le _ _

private theorem event_measure_exists_finset_le {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : prob (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) ≤ prob (fun _ => False) :=
      event_measure_mono2 fun ω ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    refine h.trans (le_of_eq ?_)
    simp [prob]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : prob (fun ω => ∃ j ∈ insert i s, A j ω) ≤ prob (fun ω => A i ω ∨ ∃ j ∈ s, A j ω) := by
      refine event_measure_mono2 fun ω ⟨j, hj, hA⟩ => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inl hA
      · exact Or.inr ⟨j, hj, hA⟩
    have h2 := event_measure_or_le (A i) fun ω => ∃ j ∈ s, A j ω
    linarith

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem exists_matrix_compatible_residues {sc : InfiniteDepthScaling} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (g : Matrix σ σ ℤ) {P : Nat.Primes} (hP : P ∈ sc.ω.S) {X : ∀ α, SampleDomain → ZMod (q α)}
    {X' : ∀ α, SampleDomain → ZMod (q' α)} (hX : Uniform2 fun ω α => X α ω)
    (hXBound9 : ∀ α, prob (fun ω => lift2 (X' α) ω ≠ ∑ β, g α β * lift2 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4) :
    ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) ∧
      (∀ α, prob (fun ω => E α ω ≠ project2 _ (lift2 (X α)) ω) ≤ sc.τ / 40) ∧
      ∀ α, prob (fun ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
        project2 _ (lift2 (X' α)) ω) ≤ sc.τ := by
  classical
  set N := Fintype.card σ with hNDef5
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have he : 0 < sc.e := sc.tPowInvPos
  have hELeOneDivT : sc.e ≤ 1 / sc.T := sc.power_bound
  have he1 : sc.e ≤ 1 / 100 := hELeOneDivT.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hTauPos : 0 < sc.τ := sc.tauPos
  have hτ1 : sc.τ ≤ 1 := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact sc.tauBound2.trans (pow_le_one₀ h0 h1)
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hPPowLeYPow : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) hPLeY _
  have hQRealPos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hNRatioLeTauDivForty : ∀ α, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α) ≤ sc.τ / 40 := fun α => by
    have h1 := hq α
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.Y ^ sc.n / q α :=
      div_le_div_of_nonneg_right hPPowLeYPow (hQRealPos α).le
    have h3 : (N : ℝ) * (10 * sc.Y ^ sc.n / q α) = 10 * ((N : ℝ) * (sc.Y ^ sc.n / q α)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [h3] at h1
    linarith
  have hN1 : ∀ α : σ, (1 : ℝ) ≤ N := fun α => by
    haveI : Nonempty σ := ⟨α⟩
    exact_mod_cast Fintype.card_pos
  have hRatioLeTauDivForty : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.τ / 40 := fun α => by
    have h0 : 0 ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α := by positivity
    have h1 := hNRatioLeTauDivForty α
    have h2 := hN1 α
    nlinarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ 1 := (hRatioLeTauDivForty α).trans (by linarith)
    rw [div_le_one (hQRealPos α)] at h2
    exact_mod_cast h2
  obtain ⟨E, hENondeg, hEEstimate⟩ := exists_reduction_close hX hm
  refine ⟨E, hENondeg, fun α => (hEEstimate α).trans (hRatioLeTauDivForty α), fun α => ?_⟩
  have hMatVecNe : ∀ ω, (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
      project2 _ (lift2 (X' α)) ω →
      lift2 (X' α) ω ≠ ∑ β, g α β * lift2 (X β) ω ∨ ∃ β ∈ Finset.univ, E β ω ≠ project2 _ (lift2 (X β)) ω := by
    intro ω hOmega
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hOmega
    simp only [project2, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact congrArg _ (h2 β (Finset.mem_univ β))
  have hsum : ∑ β, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β ≤ sc.τ / 40 := by
    have h1 : ∑ β, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β) ≤ ∑ _β : σ, sc.τ / 40 :=
      Finset.sum_le_sum fun β _ => hNRatioLeTauDivForty β
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNDef5] at h1
    exact le_of_mul_le_mul_left h1 (by linarith [hN1 α])
  have s1 := (event_measure_mono2 hMatVecNe).trans (event_measure_or_le _ _)
  have s2 : prob (fun ω => ∃ β ∈ Finset.univ, E β ω ≠ project2 _ (lift2 (X β)) ω) ≤
      ∑ β, prob (fun ω => E β ω ≠ project2 _ (lift2 (X β)) ω) :=
    event_measure_exists_finset_le Finset.univ fun β ω => E β ω ≠ project2 _ (lift2 (X β)) ω
  have hSumErrorLeTauDivForty : ∑ β, prob (fun ω => E β ω ≠ project2 _ (lift2 (X β)) ω) ≤ sc.τ / 40 :=
    (Finset.sum_le_sum fun β _ => hEEstimate β).trans hsum
  linarith [hXBound9 α]

end ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer
