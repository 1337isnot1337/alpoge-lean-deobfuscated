/- Reading edition
Proves the group action preserves Gram pairings, determines how lifted linear group
elements act on generator families, and establishes nonnegativity and orthogonality of
pairings between generators and correction elements.
-/

module

public import P.PrimeCoordinates.G.GraphSubgroupNormAndCancellationPart2

import P.PrimeCoordinates.D.DigitCoordinateGrowthSumsPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace NatPrimes

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ] (a : GroupAction2 Γ M) (g : Γ)

theorem gram_to_filtration2 (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y

theorem isPairedFibreCone_graph : IsPairedFibreCone {x : M.F × M.F | a.toFiltration3 g x.1 = x.2} := by
  refine ⟨isoTransfer_zero _ _, fun c x x' (hx : a.toFiltration3 g x = x') => hx ▸ isoTransfer_smul _ _ c x,
    fun x x' y y' (hx : a.toFiltration3 g x = x') (hy : a.toFiltration3 g y = y') => hx ▸ hy ▸ isoTransfer_add _ _ x y,
    isClosed_eq ((isometry_mapFiltration _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (supportFiberLimit_map p _ _ _ (a.hom g) (a.size2 g Unit)).symm.trans
      (supportFiberLimit_congr p _ _ _ _ fun v hVMemMap => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hVMemMap
  rw [Function.leftInverse_invFun (embed2 p).injective]
  exact hz w hw

end NatPrimes

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace GrowthActionCompatibility

variable (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : isAdmissibleWeight p γ)

open NatPrimes

include h hG

theorem toFiltration_F (g : LinearGroup p j) {c : finitaryGL p} (hc : ∀ a, c.1 (reduceCoeffs a) = reduceCoeffs (g.1 a)) {d : CoordSpace p}
    (hd : d ≠ 0) :
    O.T.b.toFiltration3 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.low_eq _ hd, O.low_eq _ hcd, O.T.toFiltration_low g _ (isAdmissibleExtension_span h hG d)]
  refine (O.T.low_congr (isAdmissibleExtension_span h hG (c.1 d)) ?_).symm
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_span_le_prefix d] with n hn hB
  rw [even_coordinate_action_apply, rho_smul_submoduleValue h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem toFiltration_H_fixed {g : LinearGroup p j} {i : ℕ} (hg : finitaryLinearGroup.Support2 g i) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ)
    (hi : vanishesBelow p i φ) : O.T.b.toFiltration3 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := functionalElement_supported_disjoint h hG hφ hi
  rw [O.hFirstLayer φ hφ, O.T.transfer_equivariant, even_coordinate_action_apply, hy _ _ (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg) hI.symm]

theorem gram_lowElement_F_nonneg (g : LinearGroup p j) (i : ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    0 ≤ pairing2 (O.lowerSumExcept g i) (O.Z.F 1 d) := by
  have hBasisImageAux := up_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  have hw := norm_up_sq h hG (reduce_basis_image_ne_zero g i)
  have key : ∀ᶠ n in atTop, dist (ExpansionWitness G g ((Finset.range n).erase i)) (truncatedSum G n) = √(j * dyadicScale η) ∧
      dist (ExpansionWitness G g ((Finset.range n).erase i)) (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * dyadicScale η) := by
    filter_upwards [hasOppositePairs_eventually_split h hG g i, finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i,
      eventually_span_le_prefix d] with n hV hn hi hB
    set x := ExpansionWitness G g ((Finset.range n).erase i)
    have h0 : pairing2 (G.up (j + 1) (evenLinearForm (survives g i))) x = 0 := gram_eq_zero_of_on_adapted hBasisImageAux.1 (adapted_of_fixed_coord hBasisImageAux.2) (isAdapted_erase_sum h hG g i _)
    have hxx : norm2 x ^ 2 = n * (j * dyadicScale η) - j * dyadicScale η := by
      have hInnerBound := gram_hasOppositePairs_self h hG (G := G) n; rw [inner_self, hV, normOf_box_sq, h0, hw] at hInnerBound; linarith
    have hxV : pairing2 x (truncatedSum G n) = norm2 x ^ 2 := by
      rw [hV, (flat_subcone_two_generators (G.up (j + 1) (evenLinearForm (survives g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, inner_comm, h0, inner_self, zero_add]
    have hsum : (n - 1 : ℝ) * (j * dyadicScale η) ≤ pairing2 (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (sum_inner_le_inner_finset_box_sum _ _ _)
      rw [Finset.sum_congr rfl fun l hl => gram_submoduleValue_up h hG hB (reduce_basis_image_ne_zero g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [dist_sq_eq_norm_sq_sub_inner, hxx, norm_sq_spanLiftSum h hG hd hB, inner_comm]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_inner, hxV, ← inner_self (truncatedSum G n), gram_hasOppositePairs_self h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * dyadicScale η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.lowerSumExcept g i) _ ≤ _ from O.low_eq d hd ▸
    O.T.dist_low_le_of_eventually_le (admissibleExtension_growthSum_erase h hG g i) (isAdmissibleExtension_span h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [dist_sq_eq_norm_sq_sub_inner, show norm2 (O.lowerSumExcept g i) = _ from O.T.norm_low_of_eventual_dist_eq (admissibleExtension_growthSum_erase h hG g i)
    (key.mono fun _ hn => hn.1), O.sq_norm_F_one_eq_log h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem act_filtration_step (g : LinearGroup p j) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    O.T.b.toFiltration3 g (O.Z.F γ (reduceCoeffs a)) = O.Z.F γ (reduceCoeffs (g.1 a)) := by
  obtain ⟨c, hc⟩ := exists_finitary_gl_reduce_coeffs g
  obtain ⟨n, hn⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  have hcone := O.Z.pair_cone_extend O.Z (isPairedFibreCone_graph O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (reduceCoeffs a) ha
  · exact fun d hd => O.toFiltration_F h hG g hc (by rintro rfl; exact hd (by simp [supportBelow]))
  · intro φ hφ hOver
    show O.T.b.toFiltration3 g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [dual_fixed_by_reduced_action hn hc hOver]
    exact O.toFiltration_H_fixed h hG hn hφ hOver

theorem gram_F_graph_nonneg_of_supported {i : ℕ} {u : W.M.F} (hu : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding i) u)
    (hz : ∀ d, ¬ supportBelow p i d → ∀ᶠ n in atTop,
      pairing2 (truncatedSum G n) u ≤ pairing2 (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) u)
    {d : CoordSpace p} (hd : d ≠ 0) : 0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  have hcone := O.Z.cone2 (is_fibre_closed_cone_gram_nonneg O.T.mass (O.inducedMap u)) i ?_ ?_ hγ
  · rw [inner_comm]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.gram_graph_F_nonneg_of_eventually h hG (by rintro rfl; exact hd' (by simp [supportBelow])) (hz d' hd')
  · intro φ hφ hOver
    show 0 ≤ pairing2 (O.inducedMap u) (O.Z.H 1 φ)
    rw [O.hFirstLayer φ hφ]
    obtain ⟨I, hdisj, hIndexProperty⟩ := functionalElement_supported_disjoint h hG hφ hOver
    have h0 : pairing2 u (functionalElement D η l G φ) = 0 :=
      (inner_comm _ _).trans (gram_eq_zero_of_disjoint_support hdisj.symm (liftFunctional_polar_supported h hG hφ).1 hIndexProperty hu)
    exact h0 ▸ O.gram_le_gram_graph_map u (functionalElement D η l G φ)

theorem scaled_adjoint_product_nonneg {i : ℕ} {u : W.M.F} (hu : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding i)) u) {d : CoordSpace p}
    (hd : d ≠ 0) :
    0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  refine O.gram_F_graph_nonneg_of_supported h hG hγ (hu.supported_on_of_depends_on (restrict_dependsOn _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := reduce_coeffs_surjective2 (j := j) d'
  obtain ⟨g, hga, hGSpec⟩ := exists_basis_image_fixing_prefix hd'
  filter_upwards [gram_spanLiftSum_eventually_eq h hG (isAdapted_of_fixed_initial hGSpec hu)] with n hn
  exact hga ▸ hn.1.ge

theorem gram_F_graph_nonneg_of_vanishing {g : LinearGroup p j} {i : ℕ} {u : W.M.F} (hu : (coordinateExpansion evenEmbedding g i).On2 u)
    (hz : ∀ᶠ n in atTop, ∀ baseSubmodule ≤ firstCoordsSubmodule p n, pairing2 (subspaceLiftSum G baseSubmodule n) u = 0) {d : CoordSpace p} (hd : d ≠ 0) :
    0 ≤ pairing2 (O.Z.F γ d) (O.inducedMap u) := by
  obtain ⟨n, hn, hi⟩ := ((finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)).exists
  refine O.gram_F_graph_nonneg_of_supported h hG hγ (supportedOn_initial_of_adapted hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, eventually_span_le_prefix d'] with m hm hB
  rw [← submoduleValue_bot h hG, hm _ bot_le, hm _ hB]

theorem lowElement_cancels_and_orthogonal (g : LinearGroup p j) (i : ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    Filtration2.CancelsOnSteps (O.G' (survives g i)) (O.lowerSumExcept g i) (O.Z.F γ d) ∧ pairing2 (O.lowerSumExcept g i) (O.Z.F γ d) = 0 := by
  obtain ⟨hDiag, hoff⟩ := O.adapted_growth_cancellation_and_gram h hG g i
  have hBasisImageAux2 := O.cancelled_growth_of_reduce_ne_zero h hG (reduce_basis_image_ne_zero g i)
  obtain ⟨n, hn, hILtN⟩ := ((finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.cone2 (is_fibre_closed_cone_cancels_on_steps O.T.mass hDiag) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (hBasisImageAux2.weight3 hγ).1 d hd
    rw [inner_comm] at h0 ⊢
    linarith [(hDiag.compatible_iff_inner_add_eq_zero _).1 (hcone.1 d hd)]
  · intro d' hd'
    have hDPrimeNeZero : d' ≠ 0 := by rintro rfl; exact hd' (by simp [supportBelow])
    have h0 := (hBasisImageAux2.weight3 Admissibility.is_admissible_weight_one).1 d' hDPrimeNeZero
    have h1 := O.gram_lowElement_F_nonneg h hG g i hDPrimeNeZero
    rw [inner_comm] at h0 h1
    exact (hDiag.compatible_iff_inner_add_eq_zero _).2 (by linarith [hDiag.inner_add_inner_nonpos (O.Z.F 1 d')])
  · intro φ hφ hOver
    show Filtration2.CancelsOnSteps (O.G' (survives g i)) (O.lowerSumExcept g i) (O.Z.H 1 φ)
    rw [O.hFirstLayer φ hφ]
    obtain ⟨I, hdisj, hIndexProperty⟩ := functionalElement_supported_disjoint h hG hφ hOver
    exact (hoff _ (isAdapted_of_disjoint_support hn hILtN hdisj hIndexProperty)).1

end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
