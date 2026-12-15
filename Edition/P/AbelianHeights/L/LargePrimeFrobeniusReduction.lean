/- Reading edition
For primes exceeding an explicit factorial-tower bound, reduces the frame-lifted cone
modulo p, producing a surjective presentation with kernel the fibre ideal and preserving
coordinate nonzerodivisors and weighted grading.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.G.GradedThetaFiberReduction
public import P.AbelianHeights.I.IndependentPresentationsOfLocalCharts
public import P.AbelianHeights.G.GeneratorsNonZeroDivisorsAfterBaseChange
public import P.AbelianHeights.N.NonZeroDivisorBaseChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.AbelianHeights2 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

def badLocusFactorialBound (G : ℕ → ℕ) (s N badLocus : ℕ) : ℕ := N * badLocus * (G (2 * G (G (2 * G s ^ 2))))!

set_option maxHeartbeats 400000 in
theorem coord_ratio_nonZeroDivisor_after_reduction {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {s : ℕ}
    (T : ThetaConeRealization g M) (hs : BoundedConeDatum T s) {N : ℕ} (hN : 0 < N) (hDvd31 : N ∣ (G s)!)
    {F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g} (hF : T.ThetaFramePresentation N F)
    (hCoordTheta : ∀ a, ∃ c, F.coord a = fiberTheta M c) (hcard : card F.Source2 ≤ s) (i : F.Open)
    (a c : F.Source2) (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] adjoinInverse (ThetaFiberFractionField g) (F.den i)) L]
    [Algebra (adjoinInverse (ThetaFiberFractionField g) (F.den i)) L] (S : Submonoid (k ⊗[ℤ] adjoinInverse (ThetaFiberFractionField g) (F.den i))) [IsLocalization S L]
    (hk : ((G (2 * G (G (2 * G s ^ 2))))! : k) ≠ 0)
    (hAlgebraMapCompat : ∀ b : adjoinInverse (ThetaFiberFractionField g) (F.den i), algebraMap (adjoinInverse (ThetaFiberFractionField g) (F.den i)) L b = algebraMap (k ⊗[ℤ] adjoinInverse (ThetaFiberFractionField g) (F.den i)) L (1 ⊗ₜ b))
    (x : chart2 (adjoinInverse (ThetaFiberFractionField g) (F.den i)) F.coord c) (hx : (x : ThetaFiberFractionField g) = F.coord a / F.coord c) :
    (1 : L) ⊗ₜ[adjoinInverse (ThetaFiberFractionField g) (F.den i)] x ∈ nonZeroDivisors (L ⊗[adjoinInverse (ThetaFiberFractionField g) (F.den i)] chart2 (adjoinInverse (ThetaFiberFractionField g) (F.den i)) F.coord c) := by
  obtain ⟨τ, _, y, hy, ι, _, w, π, hw, hπ, hSpec, hl⟩ :=
    exists_independent_chart_presentation hG hT T hs hN hDvd31 hF hCoordTheta hcard i c
  choose l hla hLowerBound using hl
  obtain rfl : π (X (l a)) = x := Subtype.ext ((hla a).trans hx.symm)
  have H : ∀ (k' : Type) [Field k'], ((G (2 * G (G (2 * G s ^ 2))))! : k') ≠ 0 →
      (1 : k') ⊗ₜ[ℤ] π (X (l a)) ∈ nonZeroDivisors (k' ⊗[ℤ] chart2 (adjoinInverse (ThetaFiberFractionField g) (F.den i)) F.coord c) :=
    fun k' _ hk' => generator_tmul_nonZeroDivisor hG hT.2.2.1 hT.2.1.2.2.2.2.2.2.1
      (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy) w hw π hπ hSpec (l a) (hLowerBound a) k' hk'
  exact nonZeroDivisor_of_localized_base_change H k L S hk hAlgebraMapCompat

theorem exists_frobenius_reduction_large_prime {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {s : ℕ} (T : ThetaConeRealization g M)
    (hs : BoundedConeDatum T s) {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (hDvd31 : N ∣ (G s)!)
    {F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g} (hF : T.ThetaFramePresentation N F)
    (hCoordTheta : ∀ a, ∃ c, F.coord a = fiberTheta M c) (hcard : card F.Source2 ≤ s) :
    ∀ p : ℕ, p.Prime → badLocusFactorialBound G s N F.badLocus < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.GradedReduction2 k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.fiberIdeal T.root ω ∧
        (∀ P, ρ.red (T.cone.coordinateClass P) = π (map (Int.castRingHom k) P)) ∧
        ∀ d, ∀ x ∈ ρ.grade d, ∃ P, P.IsWeightedHomogeneous T.cone.lossWeight d ∧ π P = x := by
  classical
  intro p hp hpp k _ _ ω hω
  have hpos : 0 < badLocusFactorialBound G s N F.badLocus :=
    Nat.mul_pos (Nat.mul_pos hN hF.hProdPos5) (Nat.factorial_pos _)
  have hcast : ((badLocusFactorialBound G s N F.badLocus : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [badLocusFactorialBound, Nat.cast_mul, ne_eq, mul_eq_zero, not_or] at hcast
  obtain ⟨⟨hNCastNe, hkAux⟩, hnk⟩ := hcast
  have hpNotDvd : ¬p ∣ T.N₀ := fun h => hNCastNe ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp hpNotDvd k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.hPhiSeparable p hp hpNotDvd).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have hRoot : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, hSep⟩ := T.cone.exists_fiber_annihilator T.hReduction13 hsep hRoot
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.lossWeight) := weightedGradedAlgebra k T.cone.lossWeight
  have hCone := T.cone.fiberIdeal_isHomogeneous ω T.hRootWeightZero
  have hden : ∀ i, T.cone.coordinateRingToFiber T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, ThetaConeRealization.exists_shift_large_norm_denominator, Cone.chartHom_nat_mul_coordinateClass]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr hNCastNe)
      fun h => hch _ (T.hChNonzero _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.fiberIdeal T.root ω
    red := T.cone.coordinateRingToFiber T.root ω
    grade := quotientGrade (weightedHomogeneousSubmodule k T.cone.lossWeight) (T.cone.fiberIdeal T.root ω)
    blockOfSubmodules := quotientGradedAlgebra _ _ hCone
    adjoinEqTop := ?adjoin
    good_of_mem := ?good2
    numSpec := hkAux
    den_ne_zero3 := hden
    jacobian_ne_zero := ?jacobian
    separating := ?separating
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun P => rfl, fun d c hc => T.cone.exists_weighted_homogeneous_lift hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.coordinateClass (X v), by
        rw [Cone.chartHom_coordinateClass, MvPolynomial.map_X]⟩)
  case good2 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.exists_homogeneous_rep_of_eigen hF.bound8 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (is_weighted_homogeneous_map2 _ hG))
  case jacobian =>
    intro f
    rw [hF.jacobianEq, Cone.chartHom_coordinateClass]
    exact fun h => hW _ (hF.frameEquiv2 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case separating =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.fiberIdeal T.root ω)
        (N : k)) := (IsUnit.mk0 _ hNCastNe).map _
    obtain ⟨a, ha⟩ := hxy (hF.denEquiv.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.denEquiv.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, ThetaConeRealization.exists_shift_large_norm_denominator, Cone.chartHom_nat_mul_coordinateClass, mul_pow,
      mul_assoc] at ha hb
    have hRegCons := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have hRegTail := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hRegCons.2).1
    exact dvd_of_dvd_regular_pair_powers (fun h => hch T.k₁ (T.hChNonzero _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) hRegTail hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : adjoinInverse (ThetaFiberFractionField g) (F.den i), ∃ (m : ℕ) (r : T.cone.CoordinateRing3),
        algebraMap T.cone.CoordinateRing3 _ (F.den i) ^ m * b = algebraMap T.cone.CoordinateRing3 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := exists_pow_mul_eq_of_mem_adjoin_inv
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.fiber_fraction_field_isLocalization he hSep (F.den i) hB (hden i) L hL
    exact coord_ratio_nonZeroDivisor_after_reduction hG hT T hs hN hDvd31 hF hCoordTheta hcard i a c k L S hnk hcomp _ rfl

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
