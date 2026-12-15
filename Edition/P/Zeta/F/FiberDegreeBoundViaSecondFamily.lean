/- Reading edition
Combines the averaged fiber degree bound with scaled family cost estimates, then
specializes to a second data family, giving bounds via distances, pairing terms, and
endomorphism-order contributions.
-/

module

public import P.Zeta.C.CyclicBinomialJetConstraints
public import P.Zeta.A.AveragedFiberDegreeBound
public import P.Zeta.P.PadicDefectLowerBoundAssembly
public import P.Zeta.O.OffsetAveragingSelection
public import P.Zeta.S.SecondFamilyCostVanishes
public import P.Zeta.S.ScaledFamilyDefectBoundGeneral
public import P.Auxiliary.I.IntegerStepCodimensionProfiles

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace UniformNodeData

theorem fiber_degree_bound_cost : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (F : UniformNodeData A k) (a H : ℕ) (c : SaturatedFiltration A.M)
    (κ : ℝ) (b : ℕ) (a' : Fin k → A.M.F),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 0 < κ → 1 ≤ b → b ∣ 2 * F.radius8 →
      (1 / k : ℝ) * ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.gramDefect +
          6 * (2 * F.radius8 : ℕ) * ∑ v, F.localNodeWeight v * doubledCostBound c (F.E.g v) κ b (F.E.z v) (a' v) +
          2 * (2 * F.radius8 : ℕ) / (κ * b) * ∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
            F.localLogNodeWeight v ℓ * ZeroEstimates.filtrationDefect ℓ c (F.node v : ZMod ℓ) b +
          C * k * (2 * F.radius8 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.radius8 : ℕ) * Real.log (2 * a * H * k * (2 * F.radius8 : ℕ)) := by
  obtain ⟨C, hC⟩ := fiber_degree_average_bound
  refine ⟨C, fun A d k F a H c κ b a' ha hH hn hu hκ hb hBDvd => ?_⟩
  have hWeightNonneg2 : ∀ v ℓ, 0 ≤ F.localLogNodeWeight v ℓ := fun v ℓ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  obtain ⟨θ, hTheta, hNormEstimate, hθ⟩ := weightedBoxSum.exists_offset_le_average c hκ hb F.radius8 F.node (fun v ℓ => F.localLogNodeWeight v ℓ) hWeightNonneg2
    (fun v => FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs)
  have hdisc : ∀ v, F.nodePolyExceptEval v ≠ 0 := by
    intro v
    unfold UniformNodeData.nodePolyExceptEval UniformNodeData.nodePolyExcept2
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hw (F.inj h).symm
  have hΛ : ∀ v, 0 ≤ F.localNodeWeight v := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hdisc v))
  have hB : Antitone (scaledStepFamily c κ F.radius8 θ) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact c.anti (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hfin : ∀ i, (scaledStepFamily c κ F.radius8 θ i).HasFiniteDegree := fun i => c.deg _
  have hloc := F.torsion_lower_bound_assembly d hb hBDvd hB hfin
  have hCApplied := hC A d k F a H ha hH hn hu
  have hz : ∀ v, IsIntegerStep (F.E.z v) F.radius8 := fun v => by
    have h := F.E.int v
    rwa [F.radius_eq v] at h
  have hVertexEstimate : ∀ v, _ := fun v => defect_bound_general A.mass c (F.E.det v) hκ hb hBDvd hTheta hNormEstimate (hz v) (a' v)
  have hΔ : ∀ v, 0 ≤ doubledCostBound c (F.E.g v) κ b (F.E.z v) (a' v) := fun v => by
    unfold doubledCostBound
    positivity
  have hR : (0 : ℝ) ≤ ((2 * F.radius8 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ v, F.localNodeWeight v * norm2 (F.nodeFiltrationAtRadius v) ^ 2 ≤ weightedGrowthSum F.radius8 b (scaledStepFamily c κ F.radius8 θ) * ∑ v, F.localNodeWeight v +
      2 * ((2 * F.radius8 : ℕ) : ℝ) * ∑ v, F.localNodeWeight v * doubledCostBound c (F.E.g v) κ b (F.E.z v) (a' v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (hVertexEstimate v).2 (hΛ v)
    have hzs : F.nodeFiltrationAtRadius v = (F.E.z v).translate2 F.radius8 := rfl
    rw [hzs]
    nlinarith [h]
  have h2 : 2 * ((2 * F.radius8 : ℕ) : ℝ) * ∑ v, F.localNodeWeight v * F.delta b (scaledStepFamily c κ F.radius8 θ) v ≤
      2 * ((2 * F.radius8 : ℕ) : ℝ) * ∑ v, F.localNodeWeight v * doubledCostBound c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hVertexEstimate v).1 (hΛ v))
      (by positivity)
  have h3 : 0 ≤ ((2 * F.radius8 : ℕ) : ℝ) * ∑ v, F.localNodeWeight v * doubledCostBound c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_nonneg hR (Finset.sum_nonneg fun v _ => mul_nonneg (hΛ v) (hΔ v))
  have h4 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 * ((2 * F.radius8 : ℕ) : ℝ))
  have h5 : 2 * ((2 * F.radius8 : ℕ) : ℝ) * ((∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
        F.localLogNodeWeight v ℓ * ZeroEstimates.filtrationDefect ℓ c (F.node v : ZMod ℓ) b) / (κ * b)) =
      2 * ((2 * F.radius8 : ℕ) : ℝ) / (κ * b) * ∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
        F.localLogNodeWeight v ℓ * ZeroEstimates.filtrationDefect ℓ c (F.node v : ZMod ℓ) b := by ring
  linarith [hCApplied, hloc, h1, h2, h3, h4, h5]

theorem fiber_degree_bound_pairing : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (F : UniformNodeData A k) (a H : ℕ) (k' : ℕ)
    (D' : LocalModels.Data2 A.M k') (b : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.radius8 →
    (∀ v, D'.IsAdapted (kernelVector (F.E.g v))) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.gramDefect +
          6 * (2 * F.radius8 : ℕ) * ∑ v, F.localNodeWeight v *
            (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector (F.E.g v))) + b) +
          2 * (2 * F.radius8 : ℕ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
            F.localLogNodeWeight v ℓ * ZeroEstimates.filtrationDefect ℓ D'.supportFiltration (F.node v : ZMod ℓ) b +
          C * k * (2 * F.radius8 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.radius8 : ℕ) * Real.log (2 * a * H * k * (2 * F.radius8 : ℕ)) := by
  obtain ⟨C, hC⟩ := fiber_degree_bound_cost
  refine ⟨C, fun A d k F a H k' D' b ha hH hn hu hk' hb hBDvd hoff => ?_⟩
  have hKPrimePos : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have h := hC A d k F a H D'.supportFiltration (k' : ℝ) b (fun v => ((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector (F.E.g v)))
    ha hH hn hu hKPrimePos hb hBDvd
  have hVertexFiltration : ∀ v, doubledCostBound D'.supportFiltration (F.E.g v) (k' : ℝ) b (F.E.z v)
      (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector (F.E.g v))) =
        2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector (F.E.g v))) + b := by
    intro v
    unfold doubledCostBound
    have hc := MassBound.pairing_discriminant_term_zero A.mass D' hk' (F.E.det v) (hoff v)
    push_cast at hc ⊢
    rw [hc]
    ring
  simp only [hVertexFiltration] at h
  exact h

end UniformNodeData

end ZetaTheory.Probabilistic
