/- Reading edition
Basic identities for a node-based finite distribution, including model coordinates at
lifted points, coprimality of lifted points, nonnegativity of logarithmic node-gap sums, a
degree formula, and reindexing along cyclic shifts.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.R.RotatedIndexCountingEstimates
public import P.ZeroEstimates.D.DegreeDropEstimatesAlongTheFiltration
public import P.ZeroEstimates.I.IntegralFibreStepsAndDegreeFormula
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.LogBound

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem total_radius_eq_card_mul_radius : F.E.degree2 = k * F.radius8 := by
  show ∑ v, F.E.R v = k * F.radius8
  simp [F.radius_eq]

theorem model_u_pointToModel_eq (a : ℕ) (w v : Fin k) : F.E.u v (F.point2 a w) = F.u a w v := by
  have h : F.E.mappedLift v 0 0 = 1 ∧ F.E.mappedLift v 0 1 = -F.node v := by
    rw [F.mappedLift_eq v]; simp [shear6]
  simp only [ArithmeticModel.IntegralSupportData.u, h.1, h.2, UniformNodeData.point2, UniformNodeData.u]
  ring

theorem pointToModel_isCoprime (a : ℕ) (w : Fin k) : IsCoprime (F.point2 a w).1 (F.point2 a w).2 :=
  ⟨1, -F.node w, by simp only [UniformNodeData.point2]; ring⟩

theorem isAdapted_scaled_node {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) : F.E.IsAdapted (intPairToRat (F.point2 a w)) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [intPairToRat, UniformNodeData.point2] at h2
    omega
  · have e : F.E.ratio_scalar_descends v (intPairToRat (F.point2 a w)) = ((F.E.u v (F.point2 a w) : ℤ) : ℚ) := by
      simp only [LocalModels.Data2.ratio_scalar_descends, F.E.cast v, ArithmeticModel.IntegralSupportData.u, intPairToRat, intMatrixCast, Matrix.map_apply]
      push_cast
      ring
    rw [e, model_u_pointToModel_eq]
    exact_mod_cast hu w v

theorem rho_nonneg {p : ℚ × ℚ} (hp : F.E.IsAdapted p) (e : ℕ) : 0 ≤ F.E.rho2 e := by
  rw [← F.E.toData2.dim_eval_eq_dimensionIncrement hp e]
  exact FiniteRankModel.dim_nonneg _

theorem logBalancedWordCount_eq_sum (w : Fin k) :
    F.localNodeWeight w = ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.nodePolyExceptEval w = ∏ v ∈ Finset.univ.erase w, (F.node w - F.node v) := by
    simp [UniformNodeData.nodePolyExceptEval, UniformNodeData.nodePolyExcept2, Polynomial.eval_prod]
  rw [UniformNodeData.localNodeWeight, hd, Int.cast_prod, Finset.abs_prod, Real.log_prod]
  intro v hWitness
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase hWitness) (F.inj h).symm
  exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))

theorem lam_nonneg (w : Fin k) : 0 ≤ F.localNodeWeight w := by
  rw [logBalancedWordCount_eq_sum]
  refine Finset.sum_nonneg fun v hWitness => Real.log_nonneg ?_
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase hWitness) (F.inj h).symm
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)

theorem log_abs_node_poly_except_eval_le {H : ℕ} (hH : 1 ≤ H) (hNodeAbsLe2 : ∀ v, |F.node v| ≤ H) (w : Fin k) :
    F.localNodeWeight w ≤ k * Real.log (2 * H) := by
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  rw [logBalancedWordCount_eq_sum]
  calc ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)|
      ≤ ∑ v ∈ Finset.univ.erase w, Real.log (2 * H) := by
        refine Finset.sum_le_sum fun v hWitness => ?_
        have hNodeNe : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase hWitness) (F.inj h).symm
        have h1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hNodeNe)
        refine Real.log_le_log (by linarith) ?_
        have h2 : |F.node w - F.node v| ≤ 2 * (H : ℤ) := by
          have := abs_sub (F.node w) (F.node v)
          linarith [hNodeAbsLe2 w, hNodeAbsLe2 v]
        have h3 : ((|F.node w - F.node v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
    _ ≤ ∑ _v : Fin k, Real.log (2 * H) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hl
    _ = k * Real.log (2 * H) := by simp

theorem deg_S_eq_neg_sum_D (d : DegreeTheory A) : d.deg F.S = -∑ v, d.D (F.E.z v) := by
  have hw : ∀ v, A.Generated (jetStepSpace (F.E.z v) F.radius8) := fun v => ArithmeticModel.generated_sigma_tensor2 fun i => (F.E.fin v).2 _
  rw [UniformNodeData.S, d.deg_stack hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hR : LocalModels.IsIntegerStep (F.E.z v) F.radius8 := F.radius_eq v ▸ F.E.int v
  rw [ZeroEstimates.degree_eq_neg_sum_step_degrees2 d (F.E.fin v) hR, neg_neg, jetStepSpace, d.deg_sigmaTensor fun i => (F.E.fin v).2 _]
  refine Finset.sum_bij (fun i _ => (F.radius8 : ℤ) - (i : ℕ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun b hb => ?_) (fun i _ => ?_)
  · have := i.2
    simp only [Finset.mem_Ioc]
    omega
  · apply Fin.ext
    omega
  · simp only [Finset.mem_Ioc] at hb
    refine ⟨⟨((F.radius8 : ℤ) - b).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · congr 2
    push_cast
    ring

theorem D_genericFiber_eq_sum_deg (d : DegreeTheory A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    d.D (F.E.eval2 (intPairToRat (F.point2 a w))) = ∑ n : Fin (k * (2 * F.radius8)),
      -d.deg ((F.E.eval2 (intPairToRat (F.point2 a w))).step ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ))) := by
  rw [ZeroEstimates.ConeExtension2.fiber_D_eq_sum_neg_step_degree2 d F.E (pointToModel_isCoprime F a w) (isAdapted_scaled_node F ha hu w)]
  have h2 : 2 * F.E.degree2 = k * (2 * F.radius8) := by rw [total_radius_eq_card_mul_radius]; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun n => -d.deg ((F.E.eval2 (intPairToRat (F.point2 a w))).step
      ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.radius8)),
    ← Finset.sum_range_reflect (fun n => -d.deg ((F.E.eval2 (intPairToRat (F.point2 a w))).step
      ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.radius8))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : k * (2 * F.radius8) - (k * (2 * F.radius8) - 1 - j) - 1 = j := by omega
  simp only [e]

theorem sum_cyclicShift_eq_sum (f : Fin k → ℝ) (n : ℕ) : ∑ c, f (F.cyclicNodeIndex c n) = ∑ w, f w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => F.cyclicNodeIndex c n) (fun c => f (F.cyclicNodeIndex c n))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f w) (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.sum_const, F.card_rotate_eq_one, one_smul]

end ZetaTheory.Probabilistic.LogBound
