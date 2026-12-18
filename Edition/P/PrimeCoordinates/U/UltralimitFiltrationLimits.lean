/- Reading edition
Shows ultralimits of filtrations preserve opposite pairs and cancellation, bounds atom
masses through bounded fibers, and appears to combine these into a limiting unit-mass
extension with controlled laws.
-/

module
public import P.PrimeCoordinates.S.SupportFibreLimitsAndUltraproducts
public import P.PrimeCoordinates.P.PerturbedProjectiveTripleExtensions
public import P.Auxiliary.U.UltralimitTransferOfMaps

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinaryValuation
open MetricCone LocalModels SubmoduleModel FiniteRankModel

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraLimit 𝒰 L N) {x y z : ∀ i, Filtration2 (L i)} (hx : Filtration2.uniformlyApproximableAlong 𝒰 x)
include hx

theorem limit_equiv (hy : Filtration2.uniformlyApproximableAlong 𝒰 y) (h : ∀ i, Filtration2.IsOpposite (x i) (y i)) : Filtration2.IsOpposite (U.ultralimitFiltration x) (U.ultralimitFiltration y) :=
  (U.ultraproduct_boxplus hx hy).2.symm.trans ((U.ultraproduct_congr (.of_forall h)).trans (U.ultraproduct_const 0).2)

theorem cancelsOnSteps_ultralimit (hy : Filtration2.uniformlyApproximableAlong 𝒰 y) (hz : Filtration2.uniformlyApproximableAlong 𝒰 z) (o : ∀ i, Filtration2.IsOpposite (x i) (y i))
    (h : ∀ i, Filtration2.CancelsOnSteps (x i) (y i) (z i)) : Filtration2.CancelsOnSteps (U.ultralimitFiltration x) (U.ultralimitFiltration y) (U.ultralimitFiltration z) :=
  ((limit_equiv U hx hy o).compatible_iff_inner_add_eq_zero _).2 <| tendsto_nhds_unique ((U.tendsto_scaled_inner hz hx).add (U.tendsto_scaled_inner hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).compatible_iff_inner_add_eq_zero _).1 (h i)).symm)

theorem ultralimit_law_singleton_le {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), HasBoundedFibers (x i).extendedGroupLaw g m)
    (a : ℝ) : (U.ultralimitFiltration x).extendedGroupLaw {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.ultralimitFiltration x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.ultraproduct_step hx a).le.trans (iInf₂_le _ (by simp only [Set.mem_Iio]; linarith))
  have bot : (U.cls fun i => (x i).step c) ≤ (U.ultralimitFiltration x).step c := (U.ultraproduct_step hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)
  have le : (U.ultralimitFiltration x).extendedGroupLaw.real (Set.Ico a c) ≤ m.toReal := by
    rw [law_real_Ico_eq_step_sub _ (by linarith [hc])]
    refine (sub_le_sub (ValuedLattice.val_mono top) (ValuedLattice.val_mono bot)).trans (le_of_tendsto
      ((U.tendsto_val_of_dist_tendsto_zero _).sub (U.tendsto_val_of_dist_tendsto_zero fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← law_real_Ico_eq_step_sub _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]; ring]
    exact ENNReal.toReal_mono hm (hi _)
  calc (U.ultralimitFiltration x).extendedGroupLaw {a} ≤ (U.ultralimitFiltration x).extendedGroupLaw (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]; exact ENNReal.ofReal_le_ofReal le
end Ultra

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → TriBits M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, admissibleDefect p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem uniformlyApproximable_perturbations (s : OnePoint K) : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (S i).T s := by
  refine Filtration2.uniformlyApproximableAlong.of_uniform_approx fun ε hε => ?_
  obtain ⟨A, hA⟩ := Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
  choose y hy hd using fun i => (S i).tail s A
  refine ⟨y, .of_eventually_truncate_eq (A + ρ) (.of_forall fun i => Filtration2.SupportedIn.truncate_eq_self ((hy i).mono ?_)),
    hA.mono fun i e => (hd i).trans e⟩
  push_cast; linarith [hr i]

include S in
theorem exists_dimension_preserving_extension (patchState : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), HasBoundedFibers (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.mass2 = 1) : ∃ (M' : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
      (hφ : ∀ A : M.Sub Unit, size2 (M := M') (φ.app Unit A) = size2 A) (L' : OnePoint K → TriBits M'),
      IsProjectiveTripleExtension p L' ∧ hasAtomlessProjectiveLaws p L' ∧ (∀ s, dist (L' s) (mapFiltration φ hφ (L s)) ≤ ρ) ∧
      ∀ y, cancelsOnTriple L y → cancelsOnTriple L' (mapFiltration φ hφ y) := by
  obtain ⟨N, ⟨U⟩⟩ := FiniteRankModel.exists_ultraproduct_of_bdd 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, size2 (M := N) ((U.inducedHom fun i => (S i).φ).app Unit A) = size2 A := fun A => by
    rw [U.inducedHom_app, U.measure_class_eq_ultralimit, ultrafilterLimit_congr (g := fun _ => size2 A) (.of_forall fun i => (S i).hDim7 A), ultrafilterLimit_const]
  have hMapFiltrationEq (y : TriBits M) : mapFiltration _ hφ y = U.ultralimitFiltration fun i => mapFiltration (S i).φ (S i).hDim7 y :=
    (U.ultraLimitSub Unit).map_eq_ultraproduct_of_fixed _ _ _ _ _ _ (fun _ => rfl) y
  have hMappedFamilySpec (y : TriBits M) : Filtration2.uniformlyApproximableAlong 𝒰 fun i => mapFiltration (S i).φ (S i).hDim7 y :=
    .of_eventually_const_measure (.of_forall fun i => isoTransfer_preserves_total _ _ y)
  have of_equiv2 s s' (ne : s ≠ s') :=
    limit_equiv (U.ultraLimitSub Unit) (uniformlyApproximable_perturbations S hr _) (uniformlyApproximable_perturbations S hr _) fun i => (S i).isProjectiveTripleExtension_of_indicator.of_equiv2 s s' ne
  have : ∀ s, IsProbabilityMeasure (L s).extendedGroupLaw := fun s =>
    isProbabilityMeasure_iff_real.2 ((Filtration2.distribution_univ _).trans hM)
  refine ⟨N, _, hφ, fun s => U.ultralimitFiltration fun i => (S i).T s, ⟨of_equiv2, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (support_fiber_limit_ultralimit p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => uniformlyApproximable_perturbations S hr v).trans
      (congrArg U.ultralimitFiltration (funext fun i => (S i).isProjectiveTripleExtension_of_indicator.hPreservesExtremal2 s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := patchState n
    exact ultralimit_law_singleton_le (U.ultraLimitSub Unit) (uniformlyApproximable_perturbations S hr _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]; exact e.conv_probability_left _) a
  · rw [hMapFiltrationEq]
    exact le_of_tendsto ((U.ultraLimitSub Unit).tendsto_dist_ultraproduct (uniformlyApproximable_perturbations S hr s) (hMappedFamilySpec _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [hMapFiltrationEq]
    exact cancelsOnTriple_of_transfer p fun s s' ne k => cancelsOnSteps_ultralimit _ (uniformlyApproximable_perturbations S hr _) (uniformlyApproximable_perturbations S hr _) (hMappedFamilySpec y)
      (fun i => (S i).isProjectiveTripleExtension_of_indicator.of_equiv2 s s' ne) fun i => (S i).eval_pairing_cancels s s' y ne k
end AuxiliaryTheory.PrimeCoordinates.BinaryValuation
