/- Reading edition
Quadratic norm linearization and box defect bound k * adjustedDegree3 d q p T via
centered pairing for J, δ ≥ 0, 1 ≤ R, k ≤ R. Modular equivariance with (S ⊔ K) ⊓ x.step
c ≤ K, S ≤ x'.step 0, J ≥ 0 and degree hypotheses bounds joinDefectAway A q S K.
-/

import P.ExplicitBounds.S.ScaleParametersAndRepresentationAxioms
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.B.BoxSumAdditivityOfStepFiltrations
import P.Filtrations.U.UltralimitCenteredSubspaceIndicators
import P.PrimeCoordinates.B.BoundedDiscreteFiltrationGramExpansion
import P.Auxiliary.P.PrimeDivisorsAndCodimensionProfiles
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.L.LatticeFiltrationOperations
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.ExplicitBounds.L.LocalDegreeEstimateAssembly

open scoped NNReal
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

private theorem centered_add_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.centerByFirstMoment ⊞₂ v.centerByFirstMoment = (u ⊞₂ v).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left,
    MetricCone.box_comm, Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

private theorem quadratic_norm_linearization_le {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (hK6 : 0 ≤ k) (δ0 : 0 ≤ δ) (hNormSqEq6 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have hVLeAAddKE : v ≤ a + k * e := by nlinarith [mul_nonneg hK6 e0, mul_le_mul_of_nonneg_left hcs hK6]
  have hKELeK : k * e ≤ k := mul_le_of_le_one_right hK6 e1
  have hKSqESqLeKSq : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hDeltaVLe : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem scaled_adjustedDegree_le_gram_bound {A : ArithmeticModel} (d : DegreeTheory A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.BoxDefectLowerBound C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.isFiniteBasic x) (hxR : LocalModels.IsIntegerStep x R) (hT : A.Generated T)
    (hΛ : (A.pl q).relativeVolume Λ = 0) (hp : (A.pl q).relativeVolume p = 0) (hJNonneg : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (norm2 x.centerByFirstMoment + δ))
    (hEstimate40 : Real.log (q : ℕ) * (A.pl q).b x Λ + J * pairing2 x.centerByFirstMoment x.centerByFirstMoment - δ * J * norm2 x.centerByFirstMoment ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -LocalDegreeBounds.adjustedFiltrationDegree d q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X) (hY :
        LocalDegreeBounds.adjustedFiltrationDegree d q Λ x ≤ Y) :
    k * LocalDegreeBounds.adjustedDegree3 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * norm2 x.centerByFirstMoment + k)) := by
  rw [inner_self] at hEstimate40
  set V := x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T
  have hIR : LocalModels.IsIntegerStep ((k : ℝ≥0) • Filtration2.indicator2 T) R :=
    ((GrowthScaleModels.BoxAdditivity.isIntegerStep_indicator T).smul k).mono (by simpa using hk)
  have hLocalDegreeEstimate := (LocalDegreeBounds.local_degree_estimates.boxSum A d q p hp).2 C x _ R hC hR hx ((ArithmeticModel.isFiniteBasic.indicator2
      hT).smul _) hxR hIR
  rw [(LocalDegreeBounds.local_degree_estimates.boxSum A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at hLocalDegreeEstimate
  have hlip := (abs_le.1 ((LocalDegreeBounds.local_degree_estimates.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : LocalDegreeBounds.adjustedFiltrationDegree d q p x = LocalDegreeBounds.adjustedFiltrationDegree d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold LocalDegreeBounds.adjustedFiltrationDegree; ring
  have e1 : norm2 (Filtration2.indicator2 T).centerByFirstMoment ≤ 1 := by
    simpa using FourPointHeights.centered_norm_le_radius (GrowthScaleModels.BoxAdditivity.isIntegerStep_indicator (M := A.M) T)
  have hNormSqEq6 : norm2 V.centerByFirstMoment ^ 2 = norm2 x.centerByFirstMoment ^ 2 + (k : ℝ) ^ 2 * norm2 (Filtration2.indicator2 T).centerByFirstMoment ^ 2 +
      2 * ((k : ℝ) * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment) := by
    rw [← centered_add_centered, Filtration2.centerByFirstMoment_smul, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm x.centerByFirstMoment,
      NNReal.coe_natCast, mul_pow]
  have hcs : pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment ≤ norm2 (Filtration2.indicator2 T).centerByFirstMoment * norm2 x.centerByFirstMoment :=
    (le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)
  have key := mul_le_mul_of_nonneg_left (quadratic_norm_linearization_le (normOf_nonneg _)
    (normOf_nonneg _) e1 (Nat.cast_nonneg k) hδ hNormSqEq6 hcs) hJNonneg
  have hScaledDistLe := mul_le_mul_of_nonneg_left hdist (normOf_nonneg V.centerByFirstMoment)
  linarith

private theorem actOn_indicator {A : ArithmeticModel} (g : finiteRenamingGroup) (T : A.M.Sub Unit) :
    A.toEquivariantModel.actOn g (Filtration2.indicator2 T) = Filtration2.indicator2 (LocalDegreeBounds.renameSubobject A g T) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [A.toEquivariantModel.actOn_step]
  simp only [Filtration2.step_indicator]
  split_ifs <;> simp [LocalDegreeBounds.renameSubobject]

private theorem actOn_centerByFirstMoment {A : ArithmeticModel} (g : finiteRenamingGroup) (y : A.M.F) :
    A.toEquivariantModel.actOn g y.centerByFirstMoment = (A.toEquivariantModel.actOn g y).centerByFirstMoment := by
  change A.toEquivariantModel.actOn g (y.translate2 (-y.firstMoment)) =
    (A.toEquivariantModel.actOn g y).translate2 (-(A.toEquivariantModel.actOn g y).firstMoment)
  rw [A.toEquivariantModel.actOn_shift, A.toEquivariantModel.firstMoment_actOn]

private theorem actSub_actSub_inv {A : ArithmeticModel} (g : finiteRenamingGroup) (S : A.M.Sub Unit) :
    LocalDegreeBounds.renameSubobject A g (LocalDegreeBounds.renameSubobject A g⁻¹ S) = S := by
  simp only [LocalDegreeBounds.renameSubobject]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem pair_bound_of_filtration_step {A : ArithmeticModel} (d : DegreeTheory A) {J c errorTerm8 eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : finiteRenamingGroup} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.Generated S) (hK : A.Generated K)
    (hp : (A.pl q).relativeVolume p = 0) (hJNonneg : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (hSLeStepZero : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → LocalDegreeBounds.adjustedDegree3 d q p T ≤ J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment
        + errorTerm8)
    (hL : ∀ T, LocalDegreeBounds.adjustedDegree3 d q Λ T + J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment - eL ≤
        LocalDegreeBounds.adjustedDegree3 d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    LocalDegreeBounds.joinDefectAway A q S K ≤ J * c * ValuedLattice.rel S K - LocalDegreeBounds.adjustedDegree3 d q (g • Λ) S -
        LocalDegreeBounds.adjustedDegree3 d q Λ K + 4 + 2 * errorTerm8 +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have hActionAux := actSub_actSub_inv g S
  have hS' : A.Generated (LocalDegreeBounds.renameSubobject A g⁻¹ S) := hS.act2 g⁻¹
  have hsup := (LocalDegreeBounds.local_degree_estimates.adjustedDegreeJoinMeetBound A d q p S K hS hK).2
  have hDegreeBoundP := (LocalDegreeBounds.local_degree_estimates.action_property A d q g p).2.1 _ hS'
  have hDegreeBoundLambda := (LocalDegreeBounds.local_degree_estimates.action_property A d q g Λ).2.1 _ hS'
  rw [hActionAux] at hDegreeBoundP hDegreeBoundLambda
  have hgp : (A.pl q).relativeVolume (g • p) = 0 := by rw [(A.height_smul_origin_fixed q g p).1]; exact hp
  have t2 := (abs_le.1 ((LocalDegreeBounds.local_degree_estimates.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment = pairing2 (Filtration2.indicator2 T) x - val T * x.firstMoment := by
    rw [Filtration2.inner_centerByFirstMoment hm, Filtration2.firstMoment_indicator]
  have hCenteredGramEq : pairing2 (Filtration2.indicator2 (LocalDegreeBounds.renameSubobject A g⁻¹ S)).centerByFirstMoment x.centerByFirstMoment = pairing2 (Filtration2.indicator2 S) (g • x) - val S
      * x.firstMoment := by
    rw [← A.toEquivariantModel.inner_actOn g, actOn_centerByFirstMoment, actOn_centerByFirstMoment, actOn_indicator, hActionAux, Filtration2.inner_centerByFirstMoment hm, Filtration2.firstMoment_indicator,
      A.toEquivariantModel.firstMoment_actOn]
    rfl
  have hSupEstimate := Filtration2.gram_diff_le_of_inf_step_le (le_sup_right : K ≤ S ⊔ K) hSK
  have hInfEstimate := Filtration2.le_gram_diff_of_le_step (inf_le_left : S ⊓ K ≤ S) hSLeStepZero
  have n1 := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x' x
  have hInfInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 (S ⊓ K)) x x'
  have hActionInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x (g • x)
  have hIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_indicator_le_one hm S
  have hInfIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_indicator_le_one hm (S ⊓ K)
  have d1 : norm2 (Filtration2.indicator2 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have d2 : norm2 (Filtration2.indicator2 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg hInfIndicatorNormLeOne
  have d3 : norm2 (Filtration2.indicator2 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have hValMomentSumEq : val (S ⊔ K) * x.firstMoment + val (S ⊓ K) * x.firstMoment = val S * x.firstMoment + val K * x.firstMoment := by
    rw [← add_mul, ← add_mul, ValuedLattice.val_sup_add_val_inf2]
  have hB : pairing2 (Filtration2.indicator2 (S ⊔ K)).centerByFirstMoment x.centerByFirstMoment + pairing2 (Filtration2.indicator2 (S ⊓ K)).centerByFirstMoment x.centerByFirstMoment -
      pairing2 (Filtration2.indicator2 K).centerByFirstMoment x.centerByFirstMoment - pairing2 (Filtration2.indicator2 (LocalDegreeBounds.renameSubobject A g⁻¹ S)).centerByFirstMoment x.centerByFirstMoment ≤
      c * ValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hCenteredGramEq, ValuedLattice.rel_eq_val_sup_sub S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB hJNonneg, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (LocalDegreeBounds.renameSubobject A g⁻¹ S)]

end ArithBounds.PrimeFrameApproximation
