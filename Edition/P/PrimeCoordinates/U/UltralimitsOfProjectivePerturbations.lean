/- Reading edition
Passes IsOpposite, CancelsOnSteps, and atom bounds to ultralimits. From ρ-bounded
perturbations with mass2 = 1 and vanishing fiber bounds, builds a dimension-preserving
atomless IsProjectiveTripleExtension within ρ of mapped L keeping cancelsOnTriple.
-/

module

public import P.PrimeCoordinates.S.SupportFiberLimitsAndUltraproducts
public import P.PrimeCoordinates.I.IteratedProjectiveTriplePerturbations
public import P.Auxiliary.U.UltraproductMapsActionsAndFiltrations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
open MetricCone LocalModels SubmoduleModel FiniteRankModel

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraLimit 𝒰 L N) {x y z : ∀ i, Filtration2 (L i)} (hx : Filtration2.uniformlyApproximableAlong 𝒰 x)
include hx

theorem isOpposite_ultralimit (hy : Filtration2.uniformlyApproximableAlong 𝒰 y) (h : ∀ i, Filtration2.IsOpposite (x i) (y i)) : Filtration2.IsOpposite (U.ultralimitFiltration x) (U.ultralimitFiltration y) := by
  rw [Filtration2.IsOpposite, ← (U.ultraproduct_boxplus hx hy).2, funext h]
  exact (U.ultraproduct_const 0).2

theorem cancelsOnSteps_ultralimit (hy : Filtration2.uniformlyApproximableAlong 𝒰 y) (hz : Filtration2.uniformlyApproximableAlong 𝒰 z) (o : ∀ i, Filtration2.IsOpposite (x i) (y i))
    (h : ∀ i, Filtration2.CancelsOnSteps (x i) (y i) (z i)) : Filtration2.CancelsOnSteps (U.ultralimitFiltration x) (U.ultralimitFiltration y) (U.ultralimitFiltration z) := by
  have lim := (U.tendsto_scaled_inner hz hx).add (U.tendsto_scaled_inner hz hy)
  simp only [fun i => ((o i).compatible_iff_inner_add_eq_zero (z i)).1 (h i)] at lim
  exact ((isOpposite_ultralimit U hx hy o).compatible_iff_inner_add_eq_zero _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem ultralimit_law_singleton_le {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), HasBoundedIntervalMass (x i).marginalMeasure g m)
    (a : ℝ) : (U.ultralimitFiltration x).marginalMeasure {a} ≤ m := by
  have up : (U.ultralimitFiltration x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.ultraproduct_step hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.ultralimitFiltration x).step (a - g / 2 + g) := by
    rw [U.ultraproduct_step hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_val_cls fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_val_cls fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← law_real_Ico_eq_step_sub (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, law_real_Ico_eq_step_sub _ (by linarith)]
  linarith [Filtration2.val_mono up, Filtration2.val_mono low]
end Ultra

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → UnitFiltration M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, PerturbedTripleExtension p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem uniformlyApproximable_perturbations (s : OnePoint K) : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((Filtration2.tendsto_dist_truncate (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, hyTail⟩ := (S i).tail s A
  have := Filtration2.dist_truncate_le_two_mul (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem exists_dimension_preserving_extension (hBoundedFibers : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), HasBoundedIntervalMass (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.mass2 = 1) : ∃ (M' : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
      (hφ : ∀ A : M.Sub Unit, relativeDimension (M := M') (φ.app Unit A) = relativeDimension A) (L' : OnePoint K → UnitFiltration M'),
      IsProjectiveTripleExtension p L' ∧ hasAtomlessProjectiveLaws p L' ∧ (∀ s, dist (L' s) (mapFiltration φ hφ (L s)) ≤ ρ) ∧
      ∀ y, cancelsOnTriple L y → cancelsOnTriple L' (mapFiltration φ hφ y) := by
  have hC : ∀ i, (S i).N.mass2 ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := exists_ultraproduct_of_bdd 𝒰 (fun i => (S i).N) 1 hC
  have hApproxT := uniformlyApproximable_perturbations (𝒰 := 𝒰) S hr
  have hφ := U.inducedHom_preservesDim (.of_forall fun i => dim_app_eq (S i).φ (S i).hDim7) Unit
  have hFiltrationAll : ∀ y, Filtration2.uniformlyApproximableAlong 𝒰 fun i => mapFiltration (S i).φ (S i).hDim7 y := fun y =>
    .of_eventually_const_measure (.of_forall fun i => Filtration2.distribution_map _ _ _ y)
  have diag : ∀ y, mapFiltration _ hφ y = U.ultralimitFiltration fun i => mapFiltration (S i).φ (S i).hDim7 y := fun y =>
    (U.latticeUltraproduct Unit).map_eq_ultraproduct_of_fixed _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.ultralimitFiltration fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => cancelsOnTriple_of_transfer p fun s s' h k => ?_⟩
  · exact isOpposite_ultralimit _ (hApproxT _) (hApproxT _) fun i => (S i).tripleExt.pairwise_opposite s s' h
  · rw [support_fiber_limit_ultralimit p _ _ U hC (fun v i => (S i).T v) fun v _ => hApproxT v]
    simp only [fun i => (S i).tripleExt.supportFiberLimit_eq s]
  · have : IsProbabilityMeasure (L (embed2 p s)).marginalMeasure := isProbabilityMeasure_iff_real.2 ((Filtration2.distribution_univ _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := hBoundedFibers n
    exact ultralimit_law_singleton_le _ (hApproxT _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.conv_probability_left _) a
  · rw [diag]
    exact le_of_tendsto' ((U.latticeUltraproduct Unit).tendsto_dist_ultraproduct (hApproxT s) (hFiltrationAll _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact cancelsOnSteps_ultralimit _ (hApproxT _) (hApproxT _) (hFiltrationAll y) (fun i => (S i).tripleExt.pairwise_opposite s s' h) fun i => (S i).preserves_cancelsOnSteps s s' y h k
end AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
