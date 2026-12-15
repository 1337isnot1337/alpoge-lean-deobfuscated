/- Reading edition
Shows that a valuation subring of K extends to a valuation subring of a larger field lying
over it, with a further undefined property at a chosen transcendental element.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

theorem exists_valuation_extension_transcendental : TranscendentalValuationExtension := by
  intro K Ω _ _ _ w O hw
  classical
  let m : Ideal O := IsLocalRing.maximalIdeal O
  let q : Ideal (Polynomial O) := Ideal.map Polynomial.C m
  have : q.IsPrime := Ideal.isPrime_map_C_of_isPrime
  let ι : O →+* Ω := (algebraMap K Ω).comp (algebraMap O K)
  let φ : Polynomial O →+* Ω := Polynomial.eval₂RingHom ι w
  have hφ : ∀ Q : Polynomial O, φ Q = Polynomial.aeval w (Q.map (algebraMap O K)) := by
    intro Q
    simp [φ, ι, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hInjective18 : Function.Injective (algebraMap O K) := fun a b h => Subtype.ext h
  have hinj : ∀ Q : Polynomial O, φ Q = 0 → Q = 0 := by
    intro Q hQ
    rw [hφ] at hQ
    have h0 := (transcendental_iff.mp hw) _ hQ
    exact Polynomial.map_injective _ hInjective18 (by simpa using h0)
  have hunit : ∀ y : q.primeCompl, IsUnit (φ y) := fun y =>
    isUnit_iff_ne_zero.mpr (fun h => y.2 (by rw [hinj _ h]; exact q.zero_mem))
  let f : Localization.AtPrime q →+* Ω :=
    IsLocalization.lift (M := q.primeCompl) (S := Localization.AtPrime q) hunit
  have hf : ∀ Q, f (algebraMap _ (Localization.AtPrime q) Q) = φ Q := fun Q =>
    IsLocalization.lift_eq (M := q.primeCompl) (S := Localization.AtPrime q) hunit Q
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hPreserved2 : ∀ Q, φ Q ∈ B := fun Q => by rw [← hf]; exact hB _
  have hBase4 : ∀ Q, Q ∉ q → B.valuation (φ Q) = 1 := by
    intro Q hQ
    have hu : IsUnit (algebraMap _ (Localization.AtPrime q) Q) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ q Q).mpr hQ
    have hu' := hu.map (f.codRestrict B.toSubring hB)
    have h1 := (B.valuation_eq_one_iff ⟨_, hB (algebraMap _ (Localization.AtPrime q) Q)⟩).mp hu'
    simpa [hf] using h1
  have hlt : ∀ Q, Q ∈ q → B.valuation (φ Q) < 1 := by
    intro Q hQ
    have hm : algebraMap _ (Localization.AtPrime q) Q ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q Q).mpr hQ
    have hn : ¬ IsUnit ((f.codRestrict B.toSubring hB)
        (algebraMap _ (Localization.AtPrime q) Q)) :=
      fun h => hm (isUnit_of_map_unit _ _ h)
    have h2 : (⟨φ Q, hPreserved2 Q⟩ : B) ∈ IsLocalRing.maximalIdeal B := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro h
      apply hn
      have : (f.codRestrict B.toSubring hB) (algebraMap _ (Localization.AtPrime q) Q) =
          ⟨φ Q, hPreserved2 Q⟩ := Subtype.ext (hf Q)
      rw [this]
      exact h
    exact (B.valuation_lt_one_iff _).mp h2
  have hC : ∀ a : O, φ (Polynomial.C a) = algebraMap K Ω (a : K) := fun a => by simp [φ, ι]
  have hcomap : B.comap (algebraMap K Ω) = O := by
    ext a
    rw [ValuationSubring.mem_comap]
    constructor
    · intro ha
      by_contra hO
      have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hO
      have hUnit : (⟨a⁻¹, hinv⟩ : O) ∈ m := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨v, hWitness⟩ := hu.exists_left_inv
        apply hO
        have hv' : (v : K) * a⁻¹ = 1 := congrArg Subtype.val hWitness
        have ha0 : a ≠ 0 := by rintro rfl; exact hO O.zero_mem
        have : a = v := by
          field_simp at hv'
          exact hv'.symm
        rw [this]; exact v.2
      have hq : Polynomial.C (⟨a⁻¹, hinv⟩ : O) ∈ q := Ideal.mem_map_of_mem _ hUnit
      have h3 := hlt _ hq
      rw [hC] at h3
      have ha0 : a ≠ 0 := by rintro rfl; exact hO O.zero_mem
      have hxy : (⟨algebraMap K Ω a⁻¹,
          by simpa [hC] using hPreserved2 (Polynomial.C ⟨a⁻¹, hinv⟩)⟩ : B) *
          ⟨algebraMap K Ω a, ha⟩ = 1 := by
        apply Subtype.ext
        simp [ha0]
      have hu : IsUnit _ := ⟨⟨_, _, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩
      have := (B.valuation_eq_one_iff _).mp hu
      simp only at this
      rw [this] at h3
      exact lt_irrefl _ h3
    · intro ha
      have := hPreserved2 (Polynomial.C ⟨a, ha⟩)
      rwa [hC] at this
  have hMemOfValLeOne : ∀ x : K, B.valuation (algebraMap K Ω x) ≤ 1 → x ∈ O := by
    intro x hx
    rw [← hcomap, ValuationSubring.mem_comap]
    exact (B.valuation_le_one_iff _).mp hx
  refine ⟨B, hcomap, ?_, ?_⟩
  · have hX : (Polynomial.X : Polynomial O) ∉ q := by
      intro h
      have h1 := (Ideal.mem_map_C_iff.mp h) 1
      rw [Polynomial.coeff_X_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
      exact h1 isUnit_one
    simpa [φ] using hBase4 _ hX
  · intro P i
    by_cases hi : P.coeff i = 0
    · simp [hi]
    have hNonzero : P.support.Nonempty := ⟨i, Polynomial.mem_support_iff.mpr hi⟩
    obtain ⟨j, hj, hOrderBound2⟩ := Finset.exists_max_image P.support
      (fun k => B.valuation (algebraMap K Ω (P.coeff k))) hNonzero
    set c := P.coeff j with hcEq
    have hc : c ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hCoeffBound : ∀ k, c⁻¹ * P.coeff k ∈ O := by
      intro k
      apply hMemOfValLeOne
      by_cases hk : P.coeff k = 0
      · simp [hk]
      have hle := hOrderBound2 k (Polynomial.mem_support_iff.mpr hk)
      rw [map_mul, map_mul]
      calc B.valuation (algebraMap K Ω c⁻¹) * B.valuation (algebraMap K Ω (P.coeff k))
          ≤ B.valuation (algebraMap K Ω c⁻¹) * B.valuation (algebraMap K Ω c) := by gcongr
        _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
    have hlift : Polynomial.C c⁻¹ * P ∈ Polynomial.lifts (algebraMap O K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      rw [Polynomial.coeff_C_mul]
      exact ⟨⟨_, hCoeffBound k⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp hlift
    have hjAux3 : Q ∉ q := by
      intro h
      have h1 := (Ideal.mem_map_C_iff.mp h) j
      have hcj : Q.coeff j = 1 := by
        apply hInjective18
        have := congrArg (fun p => p.coeff j) hQ
        simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at this
        rw [this, map_one, ← hcEq, inv_mul_cancel₀ hc]
      rw [hcj, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
      exact h1 isUnit_one
    have h1 := hBase4 Q hjAux3
    rw [hφ, hQ, map_mul, Polynomial.aeval_C] at h1
    have hP : Polynomial.aeval w P =
        algebraMap K Ω c * (algebraMap K Ω c⁻¹ * Polynomial.aeval w P) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [hP, map_mul, h1, mul_one]
    exact hOrderBound2 i (Polynomial.mem_support_iff.mpr hi)

end ArithmeticCore.MilnorWood2.Cone
