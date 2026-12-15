/- Reading edition
Shows the coordinate map from frame variables into the localized quotient ring is étale
after inverting a scaled product of character, determinant and frame polynomials, assuming
bounded presentation data.
-/

module
public import P.AbelianHeights.C.ChartDataToConeDatum
import P.AbelianHeights.E.EtaleInvertedAdjoinLocalization
import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem lt_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem four_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 (Option τ) (Option τ) a b H H).1 h hb, h0⟩

private theorem bounded_one {σ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial σ ℤ) := by
  have h := (polynomial_bound_properties2 σ σ b b 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem bounded_three_variable_product {b : ℕ} (hb : 3 ≤ b) :
    Bounded2 b (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  have h1 : ∀ i : Fin 3, Bounded2 1 (X i : MvPolynomial (Fin 3) ℤ) := (polynomial_bound_properties2 (Fin 3) (Fin 3) 1 1 0 0).2.2.1
  have h2 := (polynomial_bound_properties2 (Fin 3) (Fin 3) 1 1 (X 0) (X 1)).2.2.2.2.2.2.1 (h1 0) (h1 1)
  have h3 := (polynomial_bound_properties2 (Fin 3) (Fin 3) 2 1 (X 0 * X 1) (X 2)).2.2.2.2.2.2.1 h2 (h1 2)
  exact (polynomial_bound_properties2 (Fin 3) (Fin 3) 3 b _ 0).1 hb h3

private theorem etale_of_subsingleton_codomain {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

open EtaleLocalization in
private theorem etale_of_smooth_adjoin_invert {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ)
    (t : MvPolynomial σ ℤ) (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)
    (hu : aeval v t ≠ 0) (a : ℤ) (ha : a ≠ 0)
    (het : (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale)
    (N : ℕ) (hN : N ≠ 0)
    (hInput34 : Function.Injective (v ∘ e) → Algebra.FormallySmooth (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t) →
      Algebra.Smooth (adjoinWithInverse N (v ∘ e)) (invertedAdjoin v e t N)) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C (N : ℤ) * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale := by
  have hEtale : (polyToInvertedAdjoin v e t a.natAbs).Etale := (etale_localized_aeval_iff v e t I hI a ha hu).1 het
  have hinj := aeval_injective_of_etale v e t a.natAbs hEtale
  have hInjComp : Function.Injective (v ∘ e) := fun i j h => X_injective (R := ℤ) (hinj (by simpa using h))
  have := formallyEtale_rational_of_etale v e t a.natAbs hEtale hinj
  have := hInput34 hInjComp inferInstance
  have hU := formallyUnramified_of_rational v e t N
  have hAlgEtale : Algebra.Etale (adjoinWithInverse N (v ∘ e)) (invertedAdjoin v e t N) :=
    Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨hU, inferInstance⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hcomp : polyToInvertedAdjoin v e t N = (algebraMap (adjoinWithInverse N (v ∘ e)) (invertedAdjoin v e t N)).comp (polyToAdjoinWithInverse v e N) :=
    ring_hom_ext_of_eq_on_X fun i => Subtype.ext (by
      change (polyToInvertedAdjoin v e t N (X i) : K) = (polyToAdjoinWithInverse v e N (X i) : K)
      rw [polyToInvertedAdjoin_apply, polyToAdjoinWithInverse_apply])
  have hθ : (polyToInvertedAdjoin v e t N).Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (polyToAdjoinWithInverse_etale v e (N : ℤ) hN' hinj)
      (RingHom.etale_algebraMap.2 hAlgEtale)
  exact (etale_localized_aeval_iff v e t I hI (N : ℤ) hN' hu).2 hθ

theorem frame_charts_etale_after_inversion {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M}
    {s B : ℕ} (hP : BoundedPresentation2 P s) (hsB : s ≤ B) (hGood : IsAdmissibleLevel g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    (hBoundedW : ∀ f, Bounded2 B (W f)) (D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ)
    (hD : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E))
    (hBoundedD : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ)
    (hch : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
      aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n))
    (hBoundedCh : ∀ k, Bounded2 B (ch k))
    (hDerivativeSpec : ∀ f, (W f).IsWeightedHomogeneous P.lossWeight (thetaFrameExponent g))
    (hDHomog : ∀ E, (D E).IsWeightedHomogeneous P.lossWeight (g + 2))
    (hCLe3 : ∀ k, (ch k).IsWeightedHomogeneous P.lossWeight (4 ^ g))
    (N : ℕ) (hN : (G^[3] B)! ∣ N) :
    ∀ k f E, (aeval fun i : ExtendedSymmetricIndex g => algebraMap P.differenceQuotient
      (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f i)))) : MvPolynomial (ExtendedSymmetricIndex g) ℤ →ₐ[ℤ]
      Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  intro k f E
  have hIndepSections : Size2.QuotientClosure G := hT.1.1.2.1
  have hSA : SmoothnessAfterInverting G := hT.2.2.2.2.2.1
  let v : P.PresentationVariable2 → ThetaFiberFractionField g := fun l => baseFractionToFiberField g (P.generator4 l)
  have hI : ∀ p, p ∈ P.relationIdeal2 ↔ aeval v p = 0 := by
    intro p
    rw [P.mem_relation_ideal_iff, ← EtaleLocalization.map_aeval_int (baseFractionToFiberField g) P.generator4 p,
      map_eq_zero_iff _ (baseFractionToFiberField g).injective]
    exact Iff.rfl
  by_cases hz : Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * (ch k * D E * W f)) = 0
  · have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * (ch k * D E * W f)))) :=
      IsLocalization.subsingleton
        (M := Submonoid.powers (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * (ch k * D E * W f))))
        (by rw [hz]; exact Submonoid.mem_powers 0)
    exact etale_of_subsingleton_codomain _
  have hNNeZero : N ≠ 0 := by
    rintro rfl
    apply hz
    simp
  have hu : aeval v (ch k * D E * W f) ≠ 0 := by
    intro h
    apply hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, map_mul, h, mul_zero]
  obtain ⟨a, m, hmPos, eqn, Δ, ha, -, -, -, -, -, -, het⟩ := P.exists_etale_localized_chart hGood.2.2.2.1 hGood.2.2.2.2.1
    hGood.2.2.2.2.2.2.2.1 hc W hDerivativeSpec hW D hDHomog hD ch hCLe3 hch
  refine etale_of_smooth_adjoin_invert v (fun i => Sum.inl (f i)) (ch k * D E * W f) P.relationIdeal2 hI hu a ha (het k f E)
    N hNNeZero fun hinj hRest => ?_
  obtain ⟨τ, _, y, hy, hGraded⟩ := hP.sized
  let indepField : IndependentParameterField := { K := ThetaFiberFractionField g, τ := τ, y := y, indep := hy }
  have hBltG : B < G B := lt_growth hG B
  have hGMono : G B ≤ G (G B) := hG.1 hBltG.le
  have h4 : 4 ≤ G B := four_le_growth3 hG B
  have hcard : card P.PresentationVariable2 ≤ s := by
    have := hGraded.2.1
    rw [card_sum] at this
    omega
  have hvAlg : ∀ l, AlgOfSize2 B y (v l) := fun l => alg_of_size_mono2 hsB (hGraded.2.2 (Sum.inl l))
  have hPolyAlg : ∀ F : MvPolynomial P.PresentationVariable2 ℤ, Bounded2 B F → AlgOfSize2 (G B) y (aeval v F) := fun F hF =>
    (hIndepSections indepField B P.PresentationVariable2).1 v (aeval v F) hvAlg ⟨F, 1, hF, bounded_one B, by simp, by simp⟩
  have hinv : AlgOfSize2 (G (G B)) y (aeval v (ch k * D E * W f))⁻¹ := by
    have e : aeval ![aeval v (ch k), aeval v (D E), aeval v (W f)] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
        aeval v (ch k * D E * W f) := by
      simp [map_mul]
    refine (hIndepSections indepField (G B) (Fin 3)).1 ![aeval v (ch k), aeval v (D E), aeval v (W f)] _ ?_
      ⟨1, X 0 * X 1 * X 2, bounded_one _, bounded_three_variable_product (by omega), by rw [e]; exact hu, ?_⟩
    · intro j
      fin_cases j
      exacts [hPolyAlg _ (hBoundedCh k), hPolyAlg _ (hBoundedD E), hPolyAlg _ (hBoundedW f)]
    · rw [e, map_one]
      exact mul_inv_cancel₀ hu
  refine hSA indepField (G (G B)) (ExtendedSymmetricIndex g) (Option P.PresentationVariable2) _ _ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hRest N hNNeZero hN
  · exact le_trans hGraded.1 (by omega)
  · exact le_trans (card_le_of_injective _ hinj.of_comp) (by omega)
  · intro i
    exact alg_of_size_mono2 (by omega) (hvAlg _)
  · exact le_trans hGraded.1 (by omega)
  · rw [card_option]
    omega
  · intro o
    cases o with
    | none => exact hinv
    | some l => exact alg_of_size_mono2 (by omega) (hvAlg l)

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
