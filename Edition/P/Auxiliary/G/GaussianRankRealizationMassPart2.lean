/- Reading edition
Computes the Gaussian pair covariance integral and bounds ray cuts in a rank realization.
Shows the coordinate mass is one and identifies the dimensions and Gram entries of
Gaussian quadrant cut filtrations.
-/

module

public import P.Auxiliary.G.GaussianRealizableCutLevelsPart2
public import P.Auxiliary.T.TaggedMatrixRankRealizations
public import P.Auxiliary.Q.QuadrantLimitsAndGaussianDifferences
import P.Auxiliary.C.CoordinateTailFiltrationGaussian
import P.Auxiliary.F.FiltrationsFromDistributionTails

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.IntersectionBounds2

theorem integral_mul_gaussianPair (p q s : ℝ) : ∫ z, z.1 * z.2 ∂gaussianPair p q s = p * q := by
  have m := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have i := m.integrable (by norm_num)
  have sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_of_integral_eq_zero (X := fun x => x) aemeasurable_id'
      integral_id_gaussianReal).symm.trans (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) :=
    fun z => by ring
  rw [integral_gaussianPair p q s (by fun_prop)]
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x ^ 2),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  · simp [sq, integral_id_gaussianReal]
  exacts [(m.integrable_sq.comp_fst _).const_mul _, (i.mul_prod i).const_mul _]

variable {C R J : Type} {r : TaggedMatrixRank C R} {ρ : RankRealization r} {c₀ : C} {r₀ : R}

theorem le_ray_cut (ρ : RankRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.cut2 k₀ γ c b :=
  (ρ.isGLB_ray_cut k₀ γ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

theorem cutOutInWeight_le (ρ : RankRealization r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.cut2 k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_ray_cut k₀ γ c b).1 ⟨0, le_rfl, by rw [h, zero_mul, sub_zero]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : IsGaussianRealizable r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem rel_unit_interval_eq_one (ρ : RankRealization r) (j : J) :
    ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  rw [ρ.M.rel_sup_left, ρ.rel_U_K_eq_one, ← hc j, h.one_eq_exp hc hr j le_rfl]; simp

variable (W : IntervalDimensionModel ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem coordinate_mass_eq_one (j : J) : W.N.mass2 = 1 := by
  rw [← FiniteRankModel.lattice_unitDim_eq, IntervalModel2.mass_eq_rel W le_sup_right, rel_unit_interval_eq_one h hc hr ρ j]; rfl

theorem isFiltration_truncated (j : J) : IsFiltration fun b => W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine MeasureFiltrations.isFiltration_of_measure_tail (fun a b hab => (W.read Unit).monotone
    (ρ.ray_cut_mono_height_antitone_slope _ _ le_rfl hab)) ((gaussianReal 0 1).map fun z => √(G j j) * z)
    ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _)) (fun a => ?_) ?_
  · rw [IntervalModel2.val_read_eq_rel W (le_ray_cut ρ _ _ _ _) (cutOutInWeight_le ρ _ (hc j) _ _),
      h.rel_cut_eq hc hr ρ j, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      Real.exp_zero, one_mul]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      probReal_univ]
    exact coordinate_mass_eq_one h hc hr W j

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
  (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem dim_inf_eq_gaussianQuadrant (a b : ℝ) : FiniteRankModel.size2 (M := W.N) (W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b)) = gaussianQuadrant p q s a b := by
  rw [← IntervalModel2.read_inf_eq W (le_ray_cut ρ _ _ _ _) (cutOutInWeight_le ρ _ (hc j) _ _) (le_ray_cut ρ _ _ _ _)
      (cutOutInWeight_le ρ _ (hc j') _ _), ← FiniteRankModel.val_eq_dim,
    IntervalModel2.val_read_eq_rel W (le_inf (le_ray_cut ρ _ _ _ _) (le_ray_cut ρ _ _ _ _))
      (inf_le_left.trans (cutOutInWeight_le ρ _ (hc j) _ _)), h.rel_cut_inf_eq hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem gram_eq_of_ray_cut_steps {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b)) : MetricCone.pairing2 x y = G j j' := by
  have law : Filtration2.jointMeasure x y = gaussianPair p q s := Filtration2.jointMeasure_unique x y fun a b => by
    rw [gaussianPair_quadrant, hx, hy, FiniteRankModel.val_eq_dim, dim_inf_eq_gaussianQuadrant h hc hr W hp hq hs]
  rw [Filtration2.inner_eq_integral_mul, law, integral_mul_gaussianPair, hq]

end AuxiliaryTheory.PlanarValuation.IntersectionBounds2
