/- Reading edition
Shows constant indicators are scalar multiples of prefix profiles, that tiered weights
form decreasing profiles, and gives unfolding identities for budget cone evaluations at
primes at least seven.
-/

module

public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

private theorem nondegenerate_eval7 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {F : SampleDomain → σ → ZMod (p ^ n)}
    (hF : Uniform2 F) (α : σ) : Uniform2 fun ω => F ω α :=
  ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem isDecreasingProfile_smul3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) : ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem isDecreasingProfile_truncatedRamp (n : ℕ) : ZeroEstimates.IsDecreasingProfile n (ZeroEstimates.Cone.prefixProfile n 1) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ZeroEstimates.Cone.prefixProfile; split_ifs <;> exact measurable_const
  · unfold ZeroEstimates.Cone.prefixProfile; split_ifs <;> simp
  · unfold ZeroEstimates.Cone.prefixProfile; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold ZeroEstimates.Cone.prefixProfile; rw [if_neg (by omega)]

theorem const_indicator_eq_smul_prefixProfile (n : ℕ) (c : ℝ≥0) :
    (fun j (_ : ℝ) => if j < n then c else 0) = c • ZeroEstimates.Cone.prefixProfile n 1 := by
  funext j μ
  simp only [ZeroEstimates.Cone.prefixProfile, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem isDecreasingProfile_tieredWeight (g : ExtendedGridPoint) {m n : ℕ} (hmn : m ≤ n) (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 1 m) :
    ZeroEstimates.IsDecreasingProfile n (BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold BlockIndex3.tieredWeight
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold BlockIndex3.tieredWeight
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.schemeTensor i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.schemeTensor i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold BlockIndex3.tieredWeight
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold BlockIndex3.tieredWeight
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem budgetEval_unfold_good_prime {w : ZeroEstimates.Setup2} (r m k n : ℕ) (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun o (i : Fin (m + 1)) => E o ((), i)) :
    budgetConePrimeEval (w := w) r m k n g i₀ kl logTwoSteps P E =
      coneSum Finset.univ (fun i : Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • partitionValue (w.core P).W' fun o => E o ((), i)) ⊞₂
      ZeroEstimates.Cone.coneSum2 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  have hA : ∀ i : Fin (m + 1), ZeroEstimates.IsDecreasingProfile n (((5 * r - k : ℕ) : ℝ≥0) • ZeroEstimates.Cone.prefixProfile n 1) := fun _ =>
    isDecreasingProfile_smul3 (isDecreasingProfile_truncatedRamp n) _
  have hB : ∀ i : Fin (m + 1), ZeroEstimates.IsDecreasingProfile n ((5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i)) := fun i =>
    isDecreasingProfile_smul3 (isDecreasingProfile_tieredWeight g hmn i₀ kl logTwoSteps _) _
  have hsplit : scaledBandProfile r m k n g i₀ kl logTwoSteps = (fun _ => ((5 * r - k : ℕ) : ℝ≥0) • ZeroEstimates.Cone.prefixProfile n 1) +
      fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i) := by
    funext i j μ
    simp only [scaledBandProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroEstimates.Cone.prefixProfile]
    split_ifs <;> simp
  unfold budgetConePrimeEval
  rw [dif_pos hP, hsplit, ZeroEstimates.Cone.cone_add_eq_join _ hA hB hE]
  congr 1
  unfold ZeroEstimates.Cone.coneSum2
  refine finsetBoxSum_congr fun i _ => ?_
  beta_reduce
  rw [ZeroEstimates.Cone.layeredDigitSum_smul _ (isDecreasingProfile_truncatedRamp n) _ (nondegenerate_eval7 hE i), ZeroEstimates.Cone.layered_digit_sum_unit_step _ w.uniform_zilber_pink_of_reduction le_rfl (nondegenerate_eval7 hE i)]
  congr 2
  funext o
  exact ZMod.natCast_zmod_val _

theorem budgetEval_decompose {w : ZeroEstimates.Setup2} (r m k n : ℕ) (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun o (i : Fin (m + 1)) => E o ((), i)) :
    budgetConePrimeEval (w := w) r m k n g i₀ kl logTwoSteps P E =
      coneSum Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • partitionValue (w.core P).W' fun o => E o α) ⊞₂
      ZeroEstimates.Cone.coneSum2 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  rw [budgetEval_unfold_good_prime r m k n g i₀ kl logTwoSteps P hP hmn E hE]
  congr 1
  obtain ⟨ℒ, hLMem, hmem, -, -⟩ := (w.sys P hP).exists_common_flat_orthogonal_cone (E := fun (i : Fin (m + 1)) ω => E ω ((), i)) hE
  let f : Fin (m + 1) ↪ Unit × Fin (m + 1) := ⟨fun i => ((), i), fun a b h => (Prod.mk.inj h).2⟩
  have huniv : Finset.map f Finset.univ = Finset.univ := by
    ext ⟨u, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  rw [← huniv, hLMem.cone_sum_map f]
  · rfl
  · intro i _
    have h1 := ZeroEstimates.Cone.layered_digit_sum_unit_step (w.sys P hP) w.uniform_zilber_pink_of_reduction (le_refl n) (nondegenerate_eval7 hE i)
    have h2 := ZeroEstimates.Cone.layeredDigitSum_smul (w.sys P hP) (isDecreasingProfile_truncatedRamp n) ((5 * r - k : ℕ) : ℝ≥0) (nondegenerate_eval7 hE i)
    have hx : ((5 * r - k : ℕ) : ℝ≥0) • partitionValue (w.core P).W' (fun o => E o (f i)) =
        layeredDigitSum (w.sys P hP) n (((5 * r - k : ℕ) : ℝ≥0) • ZeroEstimates.Cone.prefixProfile n 1) (fun ω => E ω ((), i)) := by
      rw [h2, h1]
      congr 2
      funext o
      exact (ZMod.natCast_zmod_val _).symm
    rw [hx]
    exact hmem i _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone _ (isDecreasingProfile_smul3 (isDecreasingProfile_truncatedRamp n) _))

end ZetaTheory.Full2.ConeApproximationAssembly
