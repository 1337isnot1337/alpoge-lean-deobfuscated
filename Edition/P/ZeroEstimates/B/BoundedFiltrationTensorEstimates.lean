/- Reading edition
Bounds the least upper bound image of a bounded filtration between tensor powers of the
base point and derives a corresponding estimate for centered filtrations.
-/

module
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.Auxiliary.B.BoundedLevelsAndHeightEstimates
public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.I.ImportedChainMetricSpace
public import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness
public import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace ZeroEstimates.Field.Quantitative2.BoundedFiltrationEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem base_pow_mem_closed {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [Closed2.pow_unit] using Closed2.base_pow_mem_closed (T := v.T) (ι := Unit)

theorem base_mem_unit {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [Closed2.pow_unit] using v.T.base_mem_closed Unit

theorem supportedIn_of_isBoundedBy {𝔏 : Type} [CompleteValuedLattice 𝔏] {z : Filtration2 𝔏} {φ : ℝ} (hz : IsBoundedBy z φ) : z.SupportedIn φ :=
  ⟨fun _ ha => hz.step_eq_top_of_le_neg ha, hz.2⟩

theorem lubMap_le_neg_tensorPow {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {z : Filtration2 𝔏} {φ : ℝ} (hz : IsBoundedBy z φ) :
    (v.lubMap z).pt.1 ≤ v.T.scale2 (-φ) v.T.o := by
  refine v.lift_point_le (supportedIn_of_isBoundedBy hz) (v.T.shift_mem_lattice _ (base_mem_unit v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.lift_bot, Closed2.shift_bot]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.placeImage (z.step β) ≤ v.T.o := by simpa [Closed2.pow_unit] using hp.2.1
    calc v.T.scale2 (-β) (v.placeImage (z.step β)) ≤ v.T.scale2 (-β) v.T.o :=
          (Closed2.shift_le_shift_iff (-β) hp.1 (base_pow_mem_closed v)).2 ho
      _ ≤ v.T.scale2 (-φ) v.T.o := Closed2.shift_antitone (by linarith) (base_pow_mem_closed v)

theorem tensorPow_le_lubMap_approx {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {z : Filtration2 𝔏} {φ δ : ℝ} (hz : IsBoundedBy z φ)
    (hδ : 0 < δ) : v.T.scale2 (φ + δ) v.T.o ≤ (v.lubMap (z.discretize δ 0 hδ)).pt.1 := by
  have hDiscretizeSpec := v.lubMapSpec _ (hz.finite_range_discretize hδ)
  have htop : (z.discretize δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.discretize hδ).step_eq_top_of_le_neg le_rfl
  have := hDiscretizeSpec.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.lift_top2, neg_neg] using this

theorem eventually_one_div_succ_le {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

theorem tensorPow_add_eps_le_lubMap {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {z : Filtration2 𝔏} {φ ε : ℝ} (hz : IsBoundedBy z φ)
    (hε : 0 < ε) : v.T.scale2 (φ + ε) v.T.o ≤ (v.lubMap z).pt.1 := by
  set c : v.T.toMeasuredLattice.L Unit := ⟨v.T.scale2 (φ + ε) v.T.o, v.T.shift_mem_lattice _ (base_mem_unit v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → Filtration2 𝔏 := fun k => z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => ValuedLattice.dist2 (v.lubMap (w k)).pt (v.lubMap z).pt) atTop (𝓝 0) := by
    have hInvSuccTendsto : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hRankErrorTendsto : Tendsto (fun k : ℕ => √(ShiftValuedLattice.rank (v.T.toMeasuredLattice.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using hInvSuccTendsto.const_mul (√(ShiftValuedLattice.rank (v.T.toMeasuredLattice.L Unit)))
    refine squeeze_zero (fun k => ValuedLattice.valDist_nonneg _ _) (fun k => ?_) hRankErrorTendsto
    refine (ImportedChain.dist_map_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.lubMap (w k)) (v.lubMap z) ≤ dist (w k) z := by
          simpa using v.lipschitz_map2.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(mass2 𝔏) := Filtration2.dist_discretize_le (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.mass_eq_one, Real.sqrt_one, mul_one]
  have hEventuallyLePt : ∀ᶠ k : ℕ in atTop, c ≤ (v.lubMap (w k)).pt := by
    obtain ⟨K, hK⟩ := eventually_one_div_succ_le hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.scale2 (φ + ε) v.T.o ≤ (v.lubMap (w k)).pt.1
    exact (Closed2.shift_antitone (by linarith [hK k hk]) (base_pow_mem_closed v)).trans (tensorPow_le_lubMap_approx v hz (hδ k))
  exact ValuedLattice.le_of_tendsto_of_le (a := fun _ => c) (x := c)
    (by simpa [ValuedLattice.valDist_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim hEventuallyLePt

theorem tensorPow_le_lubMap {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {z : Filtration2 𝔏} {φ : ℝ} (hz : IsBoundedBy z φ) :
    v.T.scale2 φ v.T.o ≤ (v.lubMap z).pt.1 := by
  have hN := (v.lubMap z).pt.2
  refine Closed2.le_of_forall_shift hN fun ε hε => ?_
  have hC : v.T.scale2 (φ + ε) v.T.o ∈ v.T.C Unit := v.T.tensorPow_mem _ _ (base_pow_mem_closed v)
  have h := (Closed2.shift_le_shift_iff (-ε) hC (v.T.closure3 Unit hN)).2 (tensorPow_add_eps_le_lubMap v hz hε)
  rwa [← Closed2.shift_add5 _ _ (base_pow_mem_closed v), show -ε + (φ + ε) = φ by ring] at h

theorem nu_bound_of_centered_isBoundedBy {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {y : Filtration2 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : IsBoundedBy y.center2 φ) : v.T.Bounded2 (v.nu2 y).pt.1 φ :=
  ⟨tensorPow_le_lubMap v hy, lubMap_le_neg_tensorPow v hy⟩

end ZeroEstimates.Field.Quantitative2.BoundedFiltrationEstimates
