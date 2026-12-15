/- Reading edition
Shows a theta coordinate with integral projective ratios exists at each valuation, and
uses it to prove the existence of a controlled inertia prime family.
-/

import P.PureShimura.I.InertPrimeHeightEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open NumberField

theorem chart2 {D : Datum2} (C : D.ThetaFamilyData) {y} (h : y ∈ D.X) (O : ValuationSubring ℂ) :
    ∃ c₀, C.θ 3 y c₀ ≠ 0 ∧ ∀ c, embed2 (C.θ 3) c₀ y c ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h)
  have : Nonempty (Fin (C.r 3)) := ⟨i⟩
  obtain ⟨c₀, hc⟩ := Finite.exists_max fun c => O.valuation (C.θ 3 y c)
  exact ⟨c₀, fun e => hi (by simpa [e] using hc i), fun c => by
    rw [← O.valuation_le_one_iff, embed2, map_div₀]; exact div_le_one_of_le₀ (hc c) zero_le⟩
theorem main_of_theta : inertiaPrimeFamilyFromInputs := by
  intro hThetaGalois fr hBound hH D C ζ z m₀ isActiveSlot
  classical
  obtain ⟨a, a0, ho, fx, hZeta⟩ := zeta z.1
  obtain ⟨c, cl⟩ := exists_approx_closure (m₀ := m₀) hThetaGalois fr hBound hH z isActiveSlot (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (RefinementWitness (C.r 3) Empty) = m at cl
  have pa := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.mul (.const a)
  obtain ⟨d, hd⟩ := (((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (C.r 3)).mul ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  refine ⟨m, d + c, fun y k η U N P v 𝒬 hBounds hs hRowBound hpr hBinaryPoly hk hQ => ?_⟩
  have := hBounds.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, hRecursive2, r⟩ := hZeta k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P hBinaryPoly).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (SegmentOutputs.of_split_by_predicate (W := approxClosure C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => sum_log_prime_divisors_le a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => SegmentOutputs.union_uniform
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        hPowLe14 ζ (embed2 (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .one2
      (cl y k k₁ η U N v _ _ _ _ t B hBounds hs le hRecursive2 hRowBound hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := approxClosure C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, hFrob, g⟩ := hQ p (h p b).1
    obtain ⟨σ, hRecursive, x, hValuation, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := chart2 C hBounds.1 O
    have f := fx O σ (valuation_natCast_eq_one6 O vp pp (h p b).2) hRecursive
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact hFrob.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, hMaxVal⟩ := Finite.exists_max fun c => O.valuation (embed2 (C.θ 3) c₀ y c - σ (embed2 (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, hRecursive, f, fun _ => rfl, fun e => mv ?_, un, mem, hMaxVal⟩
    have q : ∀ c, σ (embed2 (C.θ 3) c₀ y c) = embed2 (C.θ 3) c₀ y c := fun c => by
      have := hMaxVal c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : ComplexSubfield := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨hBounds.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨hBounds.2.2.1, galois_fix_level_three_root z f⟩, fun i j => ⟨hBounds.2.2.2 i j, ?_⟩⟩ hValuation).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith

end PureShimura2.H.U
