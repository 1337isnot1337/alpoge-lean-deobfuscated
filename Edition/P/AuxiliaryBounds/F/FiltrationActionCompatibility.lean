/- Reading edition
Shows that the filtration action of the finitary linear group preserves Gram pairings and
has closed graph, and derives nonnegativity of Gram pairings between transported elements
and basis values for nonzero directions.
-/

module

public import P.AuxiliaryBounds.O.OrthogonalTransportProperties

import P.AuxiliaryBounds.A.AdaptedExpansionsAndEventualGrowthGram

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (is_fibre_closed_cone_gram_nonneg is_fibre_closed_cone_cancels_on_steps flat_subcone_two_generators isoTransfer_add gram_mapFiltration isometry_mapFiltration)
export _root_.AuxiliaryTheory.PrimeCoordinates (isoTransfer_smul isoTransfer_zero)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace DenseLattice

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ] (a : GroupAction2 Γ M) (g : Γ)

theorem gram_to_filtration2 (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y

theorem isPairedFibreCone_graph2 : IsPairedFibreCone {x : M.F × M.F | a.toFiltration3 g x.1 = x.2} := by
  refine ⟨isoTransfer_zero _ _, fun c x x' (hx : a.toFiltration3 g x = x') => hx ▸ isoTransfer_smul _ _ c x,
    fun x x' y y' (hx : a.toFiltration3 g x = x') (hy : a.toFiltration3 g y = y') => hx ▸ hy ▸ isoTransfer_add _ _ x y,
    isClosed_eq ((isometry_mapFiltration _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (supportFiberLimit_map p _ _ _ (a.hom g) (a.size2 g Unit)).symm.trans
      (supportFiberLimit_congr p _ _ _ _ fun v hVMemMap => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hVMemMap
  rw [Function.leftInverse_invFun (embed2 p).injective]
  exact hz w hw

end DenseLattice

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

namespace GrowthLiftData

variable (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : isAdmissibleWeight p γ)

open DenseLattice

include h hG

theorem to_filtration_f_one_of_compatible_reduction (g : LinearGroup p j) {c : finitaryGL p} (hc : ∀ a, c.1 (reduceCoeffs a) = reduceCoeffs (g.1 a)) {d : CoordSpace p}
    (hd : d ≠ 0) :
    O.T.b.toFiltration3 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.low_eq _ hd, O.low_eq _ hcd, O.T.toFiltration_low g _ (admissible_extension_span_singleton h hG d)]
  refine (O.T.low_congr (admissible_extension_span_singleton h hG (c.1 d)) ?_).symm
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_span_singleton_le_first_coords d] with n hn hB
  rw [even_action_to_filtration, smul_subspace_lift_sum h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem to_filtration_h_one_eq_self_of_supported_on {g : LinearGroup p j} {i : ℕ} (hg : finitaryLinearGroup.Support2 g i) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ)
    (hi : vanishesBelow p i φ) : O.T.b.toFiltration3 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := exists_disjoint_support_functional_element h hG hφ hi
  rw [O.heightEq φ hφ, O.T.transfer_equivariant, even_action_to_filtration, hy _ _ (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg) hI.symm]

theorem gram_opposite_f_one_nonneg (g : LinearGroup p j) (i : ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    0 ≤ pairing2 (O.coordinateOpposite g i) (O.Z.F 1 d) := by
  have hBasisImageAux := up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g i)
  have hw := normFromZero_up_sq h hG (reduce_coeffs_survives_ne_zero g i)
  have key : ∀ᶠ n in atTop, dist (basisLiftSum G g ((Finset.range n).erase i)) (initialLiftSum G n) = √(j * logWindowWidth η) ∧
      dist (basisLiftSum G g ((Finset.range n).erase i)) (levelContribution G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * logWindowWidth η) := by
    filter_upwards [eventually_eq_up_box_transformed_growth_sum h hG g i, finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i,
      eventually_span_singleton_le_first_coords d] with n hV hn hi hB
    set x := basisLiftSum G g ((Finset.range n).erase i)
    have h0 : pairing2 (G.up (j + 1) (evenForm (basisImage g i))) x = 0 := gram_eq_zero_of_on_adapted hBasisImageAux.1 (on_of_fixed_by_generator hBasisImageAux.2) (is_adapted_transformed_growth_sum_erase h hG g i _)
    have hxx : norm2 x ^ 2 = n * (j * logWindowWidth η) - j * logWindowWidth η := by
      have hInnerBound := gram_growth_sum_self h hG (G := G) n; rw [inner_self, hV, normOf_box_sq, h0, hw] at hInnerBound; linarith
    have hxV : pairing2 x (initialLiftSum G n) = norm2 x ^ 2 := by
      rw [hV, (flat_subcone_two_generators (G.up (j + 1) (evenForm (basisImage g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, inner_comm, h0, inner_self, zero_add]
    have hsum : (n - 1 : ℝ) * (j * logWindowWidth η) ≤ pairing2 (levelContribution G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (sum_inner_le_inner_finset_box_sum _ _ _)
      rw [Finset.sum_congr rfl fun l hl => gram_subspace_lift_sum_up_even_linear_form h hG hB (reduce_coeffs_survives_ne_zero g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [dist_sq_eq_norm_sq_sub_inner, hxx, norm_sq_subspace_lift_sum_span_singleton h hG hd hB, inner_comm]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_inner, hxV, ← inner_self (initialLiftSum G n), gram_growth_sum_self h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * logWindowWidth η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.coordinateOpposite g i) _ ≤ _ from O.low_eq d hd ▸
    O.T.dist_low_le_of_eventually_le (admissible_extension_growth_sum_erase h hG g i) (admissible_extension_span_singleton h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [dist_sq_eq_norm_sq_sub_inner, show norm2 (O.coordinateOpposite g i) = _ from O.T.norm_low_of_eventual_dist_eq (admissible_extension_growth_sum_erase h hG g i)
    (key.mono fun _ hn => hn.1), O.norm_from_zero_f_one_sq h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem act_filtration_step (g : LinearGroup p j) {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    O.T.b.toFiltration3 g (O.Z.F γ (reduceCoeffs a)) = O.Z.F γ (reduceCoeffs (g.1 a)) := by
  obtain ⟨c, hc⟩ := exists_compatible_group_reduction g
  obtain ⟨n, hn⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  have hcone := O.Z.pair_cone_extend O.Z (isPairedFibreCone_graph2 O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (reduceCoeffs a) ha
  · exact fun d hd => O.to_filtration_f_one_of_compatible_reduction h hG g hc (by rintro rfl; exact hd (by simp [supportBelow]))
  · intro φ hφ hOver
    show O.T.b.toFiltration3 g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [comp_reduction_symm_eq_of_vanishes_below hn hc hOver]
    exact O.to_filtration_h_one_eq_self_of_supported_on h hG hn hφ hOver

theorem gram_f_map_nonneg_of_supported_on {i : ℕ} {u : W.M.F} (hu : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding i) u)
    (hz : ∀ d, ¬ supportBelow p i d → ∀ᶠ n in atTop,
      pairing2 (initialLiftSum G n) u ≤ pairing2 (levelContribution G (Submodule.span (ZMod p) {d}) n) u)
    {d : CoordSpace p} (hd : d ≠ 0) : 0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  have hcone := O.Z.cone2 (is_fibre_closed_cone_gram_nonneg O.T.mass (O.inducedMap u)) i ?_ ?_ hγ
  · rw [inner_comm]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.gram_map_f_one_nonneg_of_eventually_le h hG (by rintro rfl; exact hd' (by simp [supportBelow])) (hz d' hd')
  · intro φ hφ hOver
    show 0 ≤ pairing2 (O.inducedMap u) (O.Z.H 1 φ)
    rw [O.heightEq φ hφ]
    obtain ⟨I, hdisj, hSubset44⟩ := exists_disjoint_support_functional_element h hG hφ hOver
    have h0 : pairing2 u (hyperplaneLift D η l G φ) = 0 :=
      (inner_comm _ _).trans (gram_eq_zero_of_disjoint_support hdisj.symm (hyperplane_lift_in_fixed_polar_and_support h hG hφ).1 hSubset44 hu)
    exact h0 ▸ O.gram_le_gram_map_map u (hyperplaneLift D η l G φ)

theorem scaled_adjoint_product_nonneg {i : ℕ} {u : W.M.F} (hu : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding i)) u) {d : CoordSpace p}
    (hd : d ≠ 0) :
    0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  refine O.gram_f_map_nonneg_of_supported_on h hG hγ (hu.supported_on_of_depends_on (restrict_dependsOn _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := exists_reduce_coeffs_eq (j := j) d'
  obtain ⟨g, hga, hGSpec⟩ := exists_generator_fixing_earlier_basis hd'
  filter_upwards [eventually_gram_lift_and_erase_of_adapted h hG (is_adapted_of_fixed_by_initial_coords hGSpec hu)] with n hn
  exact hga ▸ hn.1.ge

theorem gram_f_map_nonneg_of_eventually_gram_zero {g : LinearGroup p j} {i : ℕ} {u : W.M.F} (hu : (coordinateExpansion evenEmbedding g i).On2 u)
    (hz : ∀ᶠ n in atTop, ∀ baseSubmodule ≤ initialCoordSubspace p n, pairing2 (levelContribution G baseSubmodule n) u = 0) {d : CoordSpace p} (hd : d ≠ 0) :
    0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  obtain ⟨n, hn, hi⟩ := ((finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)).exists
  refine O.gram_f_map_nonneg_of_supported_on h hG hγ (supported_on_initial_coords_of_on hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, eventually_span_singleton_le_first_coords d'] with m hm hB
  rw [← subspace_lift_sum_bot h hG, hm _ bot_le, hm _ hB]

theorem cancels_on_steps_f_and_gram_opposite_zero (g : LinearGroup p j) (i : ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    Filtration2.CancelsOnSteps (O.G' (basisImage g i)) (O.coordinateOpposite g i) (O.Z.F γ d) ∧ pairing2 (O.coordinateOpposite g i) (O.Z.F γ d) = 0 := by
  obtain ⟨hDiag, hoff⟩ := O.growth_coordinate_opposite_and_cancellation h hG g i
  have hBasisImageAux2 := O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduce_coeffs_survives_ne_zero g i)
  obtain ⟨n, hn, hILtN⟩ := ((finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.cone2 (is_fibre_closed_cone_cancels_on_steps O.T.mass hDiag) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (hBasisImageAux2.weight3 hγ).1 d hd
    rw [inner_comm] at h0 ⊢
    linarith [(hDiag.compatible_iff_inner_add_eq_zero _).1 (hcone.1 d hd)]
  · intro d' hd'
    have hDPrimeNeZero : d' ≠ 0 := by rintro rfl; exact hd' (by simp [supportBelow])
    have h0 := (hBasisImageAux2.weight3 Admissibility.admissible_one).1 d' hDPrimeNeZero
    have h1 := O.gram_opposite_f_one_nonneg h hG g i hDPrimeNeZero
    rw [inner_comm] at h0 h1
    exact (hDiag.compatible_iff_inner_add_eq_zero _).2 (by linarith [hDiag.inner_add_inner_nonpos (O.Z.F 1 d')])
  · intro φ hφ hOver
    show Filtration2.CancelsOnSteps (O.G' (basisImage g i)) (O.coordinateOpposite g i) (O.Z.H 1 φ)
    rw [O.heightEq φ hφ]
    obtain ⟨I, hdisj, hSubset44⟩ := exists_disjoint_support_functional_element h hG hφ hOver
    exact (hoff _ (is_adapted_of_disjoint_support hn hILtN hdisj hSubset44)).1

end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
