/- Reading edition
Bounds the squared displacement of a combined filtration under a box sum preserving
isometry and uses displacement to control a Gram pairing under cancellation hypotheses.
-/

module
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.LowerBound
open AuxiliaryTheory MetricCone

variable {L : Type*} [CompleteValuedLattice L]

theorem combined_displacement_sq_le (g : Filtration2 L → Filtration2 L) (hg : Isometry g) (hAdditive2 : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F oppositeFilt : Filtration2 L} {o gramError : ℝ} (hOppositeF : Filtration2.IsOpposite F oppositeFilt) (hy : Filtration2.CancelsOnSteps F oppositeFilt y)
    (hu : Filtration2.CancelsOnSteps F oppositeFilt u) (hFixF : g F = F) (hGramYF : pairing2 y F = 0) (huF : pairing2 u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (hGramLe10 : pairing2 y u ≤ pairing2 u (g y) + gramError) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * gramError + 2 * o * (norm2 ((y ⊞₂ u) ⊞₂ F) + norm2 u) := by
  obtain ⟨p, hp⟩ : ∃ p : Filtration2 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have hNormEq22 : ∀ x, norm2 (g x) = norm2 x := fun x => by
    unfold norm2
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, box_comm y u, hOppositeF.box_add_assoc hu hy, box_comm u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, hOppositeF.box_add_assoc hy hu]
  have hMapBoxEq : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, hAdditive2]
  have hGramBoxZero : pairing2 F (y ⊞₂ u) = 0 := by
    rw [hOppositeF.inner_box_of_compatible hy hu, inner_comm F y, inner_comm F u, hGramYF, huF]; ring
  have hp2 : norm2 p ^ 2 = norm2 y ^ 2 + norm2 u ^ 2 + norm2 F ^ 2 + 2 * pairing2 y u := by
    rw [hp, normOf_box_sq (y ⊞₂ u) F, inner_comm (y ⊞₂ u) F, hGramBoxZero, normOf_box_sq y u]; ring
  have hA : pairing2 (y ⊞₂ F) p = norm2 y ^ 2 + norm2 F ^ 2 + pairing2 y u := by
    rw [e1, MetricCone2.gram_box_self_right, normOf_box_sq, inner_comm (y ⊞₂ F) u, hOppositeF.inner_box_left_of_compatible hy hu, hGramYF, huF,
      inner_comm u y]; ring
  have hB : pairing2 (g p) (g (y ⊞₂ F)) = pairing2 (y ⊞₂ F) p := by rw [inner_comm, inner_isometry_of_map_zero hg h0]
  have hC : pairing2 (g p) (g (y ⊞₂ F)) - pairing2 (g p) (y ⊞₂ F) ≤ norm2 p * o := by
    have h := inner_sub_le_norm_mul_dist (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [hNormEq22] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (normOf_nonneg _))
  have hD : pairing2 (g p) (y ⊞₂ F) + pairing2 (g p) u ≤ pairing2 (g p) p := by
    have h := inner_box_left_of_compatible (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : pairing2 u (g y) + pairing2 u (g (u ⊞₂ F)) ≤ pairing2 u (g p) := by
    rw [hMapBoxEq]; exact inner_box_left_of_compatible _ _ _
  have hF : pairing2 u (u ⊞₂ F) - pairing2 u (g (u ⊞₂ F)) ≤ norm2 u * o := by
    have h := inner_sub_le_norm_mul_dist u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (normOf_nonneg _))
  have hG : pairing2 u (u ⊞₂ F) = norm2 u ^ 2 := by rw [MetricCone2.gram_box_self_right, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * norm2 p ^ 2 - 2 * pairing2 (g p) p := by
    rw [dist_sq_eq_norm_sq_sub_inner, hNormEq22, inner_comm]; ring
  have hcu : pairing2 (g p) u = pairing2 u (g p) := inner_comm _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, hGramLe10]

theorem gram_le_of_combined_displacement (g : Filtration2 L → Filtration2 L) (hg : Isometry g) (hAdditive2 : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F oppositeFilt a approxImage C shiftedPoint4 testFiltration2 hTMem2 lastFiltration : Filtration2 L} {coeff7 κ H υ : ℝ} (hOppositeF : Filtration2.IsOpposite F oppositeFilt)
    (hy : Filtration2.CancelsOnSteps F oppositeFilt y) (hu : Filtration2.CancelsOnSteps F oppositeFilt u) (hFixF : g F = F)
    (hOppositeFilt : Filtration2.IsOpposite hTMem2 lastFiltration) (hBoxCancels2 : Filtration2.CancelsOnSteps hTMem2 lastFiltration ((y ⊞₂ u) ⊞₂ F)) (hAuxCancels : Filtration2.CancelsOnSteps hTMem2 lastFiltration approxImage)
    (hBoundAux3 : dist (g a ⊞₂ hTMem2) (approxImage ⊞₂ hTMem2) ≤ coeff7) (hC : approxImage ⊞₂ C = shiftedPoint4 ⊞₂ F) (hCancelsC2 : Filtration2.CancelsOnSteps F oppositeFilt shiftedPoint4)
    (hZeroOpposite : Filtration2.IsOpposite shiftedPoint4 testFiltration2) (h1 : 0 ≤ pairing2 F a) (h2 : 0 ≤ pairing2 y C) (h3 : 0 ≤ pairing2 u C) (h4 : 0 ≤ pairing2 u testFiltration2)
    (h5 : 0 ≤ pairing2 F testFiltration2) (hGramYF : pairing2 y F ≤ 0) (huF : pairing2 u F ≤ 0) (hκ : norm2 F ^ 2 - κ ≤ pairing2 F C) (hH : -H ≤ pairing2 y testFiltration2) (hUpsilonLe : υ ≤ pairing2 u a) :
    pairing2 y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * norm2 a +
      coeff7 * norm2 ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : Filtration2 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at hBoxCancels2 ⊢
  have hNormEq22 : ∀ x, norm2 (g x) = norm2 x := fun x => by
    unfold norm2
    rw [← hg.dist_eq x 0, h0]
  have hpk : Filtration2.CancelsOnSteps F oppositeFilt p := by rw [hp]; exact hOppositeF.compatible_box (hOppositeF.compatible_box hy hu) hOppositeF.compatible_left
  have s1 : pairing2 a y + pairing2 a u ≤ pairing2 a p := by
    have h := inner_box_left_of_compatible a y u
    have h' := inner_box_left_of_compatible a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ pairing2 a F := by rw [inner_comm]; exact h1
    linarith
  have s2 : pairing2 a p = pairing2 (g a) (g p) := (inner_isometry_of_map_zero hg h0 a p).symm
  have hGramDiffLeDistMulNorm : pairing2 (g a) (g p) - pairing2 (g a) p ≤ dist p (g p) * norm2 a := by
    have h := inner_sub_le_norm_mul_dist (g a) (g p) p
    rw [hNormEq22, dist_comm] at h
    linarith [mul_comm (norm2 a) (dist p (g p))]
  have hGramPGevalUpper : pairing2 p (g a) ≤ pairing2 p approxImage + coeff7 * norm2 p := by
    have h := inner_box_left_of_compatible p (g a) hTMem2
    have h' := inner_sub_le_norm_mul_dist p (g a ⊞₂ hTMem2) (approxImage ⊞₂ hTMem2)
    have h'' := hOppositeFilt.inner_box_left_of_compatible hAuxCancels hBoxCancels2
    have hNormPMulLe := mul_le_mul_of_nonneg_left hBoundAux3 (normOf_nonneg p)
    linarith [mul_comm (norm2 p) coeff7]
  have hGramSumLe : pairing2 p approxImage + pairing2 p C ≤ pairing2 p shiftedPoint4 + pairing2 p F := by
    have h := inner_box_left_of_compatible p approxImage C
    rw [hC, hOppositeF.inner_box_left_of_compatible hCancelsC2 hpk] at h
    exact h
  have hConditionAtP := hZeroOpposite.inner_add_inner_nonpos p
  have hGramPFLeNormFSq : pairing2 p F ≤ norm2 F ^ 2 := by
    have h : pairing2 F p = norm2 F ^ 2 + pairing2 F (y ⊞₂ u) := by
      rw [hp, box_comm (y ⊞₂ u) F, MetricCone2.gram_box_self_right]
    rw [hOppositeF.inner_box_of_compatible hy hu, inner_comm F y, inner_comm F u] at h
    rw [inner_comm]; linarith
  have hNormFSqSubKappaLeGramPC : norm2 F ^ 2 - κ ≤ pairing2 p C := by
    have h := inner_box_left_of_compatible C (y ⊞₂ u) F
    have h' := inner_box_left_of_compatible C y u
    rw [← hp] at h
    linarith [inner_comm C y, inner_comm C u, inner_comm C F, inner_comm C p]
  have hNegHLeGramPTest : -H ≤ pairing2 p testFiltration2 := by
    have h := inner_box_left_of_compatible testFiltration2 (y ⊞₂ u) F
    have h' := inner_box_left_of_compatible testFiltration2 y u
    rw [← hp] at h
    linarith [inner_comm testFiltration2 y, inner_comm testFiltration2 u, inner_comm testFiltration2 F, inner_comm testFiltration2 p]
  have c1 : pairing2 a y = pairing2 y a := inner_comm _ _
  have c2 : pairing2 a u = pairing2 u a := inner_comm _ _
  have hGramGaPSymm : pairing2 (g a) p = pairing2 p (g a) := inner_comm _ _
  linarith

end ZeroEstimates.Field.LowerBound
