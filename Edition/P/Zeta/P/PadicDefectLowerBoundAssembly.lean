/- Reading edition
Expresses log|f_v(node v)| as a sum of p-adic valuations over prime divisors and combines
per-prime local defect lower bounds into a global lower bound for the torsion of the base
space. The namespace name Probabilistic states no probability result in this
module.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights
public import P.Zeta.B.BlockChainLocalDefectBound
public import P.Zeta.L.LocalDefectOfSampledJetInterpolation
public import P.Auxiliary.I.IntegerStepCodimensionProfiles

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem eval_ne_zero2 (v : Fin k) : F.nodePolyExceptEval v ≠ 0 := by
  unfold nodePolyExceptEval nodePolyExcept2
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem log_value_eq_sum_padic (v : Fin k) :
    F.localNodeWeight v = ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
      Real.log ℓ * (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) := by
  have hu : (F.nodePolyExceptEval v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.eval_ne_zero2 v)
  have h := FourPointHeights.sum_log_padicVal_eq_log hu
  have e1 : ∀ ℓ : Nat.Primes, padicValInt ℓ (((F.nodePolyExceptEval v).natAbs : ℕ) : ℤ) = padicValInt ℓ (F.nodePolyExceptEval v) :=
    fun ℓ => by rw [padicValInt.of_nat]; rfl
  simp only [e1] at h
  rw [localNodeWeight, h, Nat.cast_natAbs, Int.cast_abs]

theorem padic_val_eq_zero_of_not_mem {v : Fin k} {ℓ : Nat.Primes}
    (h : ℓ ∉ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs) : padicValInt ℓ (F.nodePolyExceptEval v) = 0 := by
  have hu : (F.nodePolyExceptEval v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.eval_ne_zero2 v)
  rw [FourPointHeights.mem_primeDivisors hu] at h
  exact padicValNat.eq_zero_of_not_dvd h

theorem delta_nonneg (b : ℕ) (B : ℕ → SaturatedFamily A.M) (v : Fin k) : 0 ≤ F.delta b B v := by
  unfold delta sampledJetDimLoss
  exact sub_nonneg.mpr (FiniteRankModel.dim_mono inf_le_left)

theorem base_space_generated : A.Generated F.S :=
  ArithmeticModel.generated_stack fun v => by
    unfold LocalModels.jetStepSpace
    exact ArithmeticModel.generated_sigma_tensor2 fun i => (F.E.fin v).2 _

theorem padic_local_defect_lower_bound (d : DegreeTheory A) (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    1 / 2 * weightedGrowthSum F.radius8 b B * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) ≤
      A.localDefect ℓ F.nodeInterpolationMatrix F.S + ∑ v, F.localValuationWeight ℓ v * F.delta b B v +
        ∑ v, F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b := by
  have h1 := F.local_defect_lower_bound3 ℓ hb hBDvd hB hfin
  have h2 := F.localMapDefect_sampledJets_le ℓ hb hBDvd hB hfin
  have hLocalMapDefectNeTop : A.localMapDefect ℓ F.nodeInterpolationMatrix F.S ≠ ⊤ := ArithmeticModel.extendedLocalDefect_ne_top (ℓ := ℓ) (d.summable F.nodeInterpolationMatrix F.S F.base_space_generated)
  have he : ∀ v, 0 ≤ F.localValuationWeight ℓ v := fun v => by unfold localValuationWeight; positivity
  have hWeightedDeltaNonneg : 0 ≤ ∑ v, F.localValuationWeight ℓ v * F.delta b B v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (he v) (F.delta_nonneg b B v)
  have hc0 : 0 ≤ ∑ v, F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (he v) (Finset.sum_nonneg fun i _ => ZeroEstimates.local_defect_nonneg ℓ (hfin i) _ _)
  have h3 := h1.trans (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_toReal hLocalMapDefectNeTop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hWeightedDeltaNonneg,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg hWeightedDeltaNonneg) hc0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ENNReal.toReal_nonneg hWeightedDeltaNonneg) hc0)] at h3
  rw [ArithmeticModel.localDefect_eq_toReal (ℓ := ℓ)]
  exact h3

theorem torsion_lower_bound_assembly (d : DegreeTheory A) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8) {B : ℕ → SaturatedFamily A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    1 / 2 * weightedGrowthSum F.radius8 b B * ∑ v, F.localNodeWeight v - 2 * (2 * F.radius8 : ℕ) * ∑ v, F.localNodeWeight v * F.delta b B v -
        2 * (2 * F.radius8 : ℕ) * ∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
          F.localLogNodeWeight v ℓ * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b ≤
      A.tau2 F.nodeInterpolationMatrix F.S := by
  classical
  set T : Finset Nat.Primes := Finset.univ.biUnion fun v => FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs
  have hsub : ∀ v, FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (fun v => FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs) (Finset.mem_univ v)
  have hPrimeLogNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  let G : Fin k → Nat.Primes → ℝ := fun v ℓ => Real.log ℓ * (1 / 2 * weightedGrowthSum F.radius8 b B -
      2 * ((2 * F.radius8 : ℕ) : ℝ) * F.delta b B v -
      2 * ((2 * F.radius8 : ℕ) : ℝ) * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b)
  have hLogValuationEq : ∀ ℓ : Nat.Primes, Real.log ℓ * (1 / 2 * weightedGrowthSum F.radius8 b B * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) -
      ∑ v, F.localValuationWeight ℓ v * F.delta b B v -
      ∑ v, F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b) =
      ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) * G v ℓ := by
    intro ℓ
    have e : ∀ v ∈ (Finset.univ : Finset (Fin k)), (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) * G v ℓ =
        Real.log ℓ * (1 / 2 * weightedGrowthSum F.radius8 b B) * (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) -
        Real.log ℓ * (F.localValuationWeight ℓ v * F.delta b B v) -
        Real.log ℓ * (F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro v _
      simp only [G, localValuationWeight]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcomm : ∑ ℓ ∈ T, ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) * G v ℓ =
      ∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) * G v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_subset (hsub v) fun ℓ _ hℓ => ?_).symm
    rw [F.padic_val_eq_zero_of_not_mem hℓ]
    simp
  have hValuationSumEq : ∀ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) * G v ℓ =
      1 / 2 * weightedGrowthSum F.radius8 b B * F.localNodeWeight v - 2 * ((2 * F.radius8 : ℕ) : ℝ) * (F.localNodeWeight v * F.delta b B v) -
        2 * ((2 * F.radius8 : ℕ) : ℝ) * ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
          F.localLogNodeWeight v ℓ * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b := by
    intro v
    have e : ∀ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) * G v ℓ =
        (1 / 2 * weightedGrowthSum F.radius8 b B - 2 * ((2 * F.radius8 : ℕ) : ℝ) * F.delta b B v) *
          (Real.log ℓ * (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) -
        2 * ((2 * F.radius8 : ℕ) : ℝ) *
          (F.localLogNodeWeight v ℓ * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro ℓ _
      simp only [G, localLogNodeWeight]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← F.log_value_eq_sum_padic v]
    ring
  have hsum := ArithmeticModel.summable_log_mul_localDefect (d.summable F.nodeInterpolationMatrix F.S F.base_space_generated)
  calc _ = ∑ v, (1 / 2 * weightedGrowthSum F.radius8 b B * F.localNodeWeight v -
          2 * ((2 * F.radius8 : ℕ) : ℝ) * (F.localNodeWeight v * F.delta b B v) -
          2 * ((2 * F.radius8 : ℕ) : ℝ) * ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
            F.localLogNodeWeight v ℓ * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = ∑ ℓ ∈ T, Real.log ℓ * (1 / 2 * weightedGrowthSum F.radius8 b B * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) -
          ∑ v, F.localValuationWeight ℓ v * F.delta b B v -
          ∑ v, F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_congr rfl fun ℓ _ => hLogValuationEq ℓ, hcomm]
        exact Finset.sum_congr rfl fun v _ => (hValuationSumEq v).symm
    _ ≤ ∑ ℓ ∈ T, Real.log ℓ * A.localDefect ℓ F.nodeInterpolationMatrix F.S :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
          (by linarith [F.padic_local_defect_lower_bound d ℓ hb hBDvd hB hfin]) (hPrimeLogNonneg ℓ)
    _ ≤ A.tau2 F.nodeInterpolationMatrix F.S := hsum.sum_le_tsum T fun ℓ _ => mul_nonneg (hPrimeLogNonneg ℓ) ENNReal.toReal_nonneg

end UniformNodeData

end ZetaTheory.Probabilistic
