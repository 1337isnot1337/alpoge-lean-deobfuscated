/- Reading edition
Derives the bounded divisorial lift, using transfer of integrality along algebra maps
whose images cover and that elements with integral inverse have valuation one.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace derive_bounded_divisorial_lift

theorem is_integral_of_algebra_map_range {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra A K]
    [Algebra B K] (hinj : Function.Injective (algebraMap B K))
    (hle : ∀ a : A, ∃ b : B, algebraMap B K b = algebraMap A K a) {x : K}
    (hx : IsIntegral A x) : IsIntegral B x := by
  choose f hf using hle
  let g : A →+* B :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hf, map_add, map_add, hf, hf]) }
  have hg : (algebraMap B K).comp g = (RingHom.id K).comp (algebraMap A K) := by
    ext a; exact hf a
  simpa using IsIntegral.map_of_comp_eq g (RingHom.id K) hg hx

theorem valuation_eq_one_of_mem_of_inv_mem7 {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ∈ A)
    (hx' : x⁻¹ ∈ A) (h0 : x ≠ 0) : A.valuation x = 1 :=
  (A.valuation_eq_one_iff ⟨x, hx⟩).1
    (IsUnit.of_mul_eq_one (⟨x⁻¹, hx'⟩ : A) (Subtype.ext (mul_inv_cancel₀ h0)))

end derive_bounded_divisorial_lift

theorem derive_bounded_divisorial_lift : DeriveBoundedDivisorialLift := by
  intro hSetup G hN s d N X w φ O hWDef hw hDegree hO hφ
  classical
  have hTInj : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective X.T hTInj
  let E : IndependentParameterField := { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }
  let c : Empty → X.K := fun e => e.elim
  obtain ⟨r, ℓ, hSpan, hind, hint⟩ := hN E s Empty (Fin N) c w
    ⟨by show Fintype.card (Fin X.n) ≤ s; rw [Fintype.card_fin]; have := hWDef.1; omega,
      by simp, fun l => l.elim⟩
    ⟨by show Fintype.card (Fin X.n) ≤ s; rw [Fintype.card_fin]; have := hWDef.1; omega,
      by simpa using hw.1, hw.2⟩
  set T : Fin r → X.K := fun k => ∑ i, (ℓ k i : X.K) * w i with hTDef
  set κ : IntermediateField ℚ X.K := gen c with hKappa4
  have hκ : ∀ a : κ, ∃ q : ℚ, (a : X.K) = algebraMap ℚ X.K q := by
    intro a
    have h : gen c = ⊥ := by
      show IntermediateField.adjoin ℚ (Set.range c) = ⊥
      rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
    have ha : (a : X.K) ∈ (⊥ : IntermediateField ℚ X.K) := h ▸ a.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ha
    exact ⟨q, hq.symm⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ Algebra.adjoin ℚ (Set.range T) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap a =>
      obtain ⟨q, hq⟩ := hκ a
      rw [show algebraMap κ X.K a = (a : X.K) from rfl, hq]
      exact Subalgebra.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hTMem : ∀ k, T k ∈ O := fun k =>
    sum_mem fun i _ => mul_mem (intCast_mem O _) (hO.2 i)
  have hAdjoinMem : ∀ x ∈ Algebra.adjoin ℚ (Set.range T), x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hTMem k
    | algebraMap q => rw [eq_ratCast]; exact hO.1 q
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hIndep : AlgebraicIndependent ℚ T := hind.restrictScalars (algebraMap ℚ κ).injective
  have hIntegral : ∀ j, IsIntegral (Algebra.adjoin ℚ (Set.range T)) (w j) := fun j =>
    derive_bounded_divisorial_lift.is_integral_of_algebra_map_range (fun a b h => Subtype.ext h)
      (fun a => ⟨⟨a.1, hsub _ a.2⟩, rfl⟩) (hint j)
  have hAlgebraic : ∀ x ∈ gen w, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) x := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact (hIntegral j).isAlgebraic
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (Algebra.adjoin ℚ (Set.range T)) X.K q]
      exact isAlgebraic_algebraMap _
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy
  have hBasis : IsTranscendenceBasis ℚ T :=
    hIndep.isTranscendenceBasis_iff_isAlgebraic.2
      (X.basis.isAlgebraic_iff.2 fun i => hAlgebraic _ (hDegree i))
  have : Algebra.IsIntegral ℚ κ := ⟨fun a => by
    obtain ⟨q, hq⟩ := hκ a
    have : a = algebraMap ℚ κ q := Subtype.ext hq
    rw [this]; exact isIntegral_algebraMap⟩
  have hBasisKappa : IsTranscendenceBasis κ T := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ κ).1 hBasis
  have hrn : r = X.n := by
    have := hBasis.cardinalMk_eq X.basis
    simpa [Cardinal.mk_fin] using this
  have hFG : (⊤ : IntermediateField κ X.K).FG := by
    refine ⟨Finset.univ.image X.y, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin ℚ (Set.range X.y) ≤ IntermediateField.restrictScalars ℚ
        (IntermediateField.adjoin κ ((Finset.univ.image X.y : Finset X.K) : Set X.K)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact IntermediateField.subset_adjoin κ _ (by simp)
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range X.y) := by
      have htop : IntermediateField.adjoin ℚ (Set.range X.y) = ⊤ := X.top
      rw [htop]; trivial
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have hnot : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) φ := by
    intro h
    have h' : IsIntegral O φ := derive_bounded_divisorial_lift.is_integral_of_algebra_map_range (fun a b hab => Subtype.ext hab)
      (fun a => ⟨⟨a.1, hAdjoinMem _ (hsub _ a.2)⟩, rfl⟩) h
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
    exact hφ (hb ▸ b.2)
  obtain ⟨q, v, R, B, e, hq, hValuation, -, hR, hB, -, hBMem, -⟩ := hSetup X.K κ hFG r T hBasisKappa φ hnot
  have hqNotDvdOne : ¬ q ∣ 1 := fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  have hSR : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
    intro x hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hx
    exact (hR _).2 ⟨a, 1, hqNotDvdOne, by simp⟩
  have hRLeOne : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    hBMem x ((hB x).2 (isIntegral_algebraMap (R := R) (A := X.K) (x := ⟨x, hx⟩)))
  have hIntegralLeOne : ∀ x, IsIntegral (Algebra.adjoin κ (Set.range T)) x → v x ≤ 1 := fun x hx =>
    hBMem x ((hB x).2 (derive_bounded_divisorial_lift.is_integral_of_algebra_map_range (fun a b h => Subtype.ext h)
      (fun a => ⟨⟨a.1, hSR _ a.2⟩, rfl⟩) hx))
  have hmem : ∀ x, x ∈ v.valuationSubring ↔ v x ≤ 1 := v.mem_valuationSubring_iff
  have hRatMem : ∀ q' : ℚ, (q' : X.K) ∈ v.valuationSubring := fun q' => (hmem _).2 (hRLeOne _ (hSR _ (by
    have := Subalgebra.algebraMap_mem (Algebra.adjoin κ (Set.range T)) (q' : κ)
    rwa [map_ratCast] at this)))
  have hTMem2 : ∀ k, T k ∈ v.valuationSubring := fun k =>
    (hmem _).2 (hRLeOne _ (hSR _ (Algebra.subset_adjoin ⟨k, rfl⟩)))
  obtain ⟨k, hk⟩ : ∃ k, 0 < MvPolynomial.degreeOf k q := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h0 : q.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff]
      intro μ hμ x
      have := (MvPolynomial.degreeOf_le_iff.1 (hcon x)) μ hμ
      omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    rw [h0]
    refine IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 ?_)
    intro hc
    rw [hc, map_zero] at h0
    exact hq.ne_zero h0
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := k.pos; omega⟩
  have hm : X.n - 1 = m := by omega
  let σ : Fin (X.n - 1) → Fin (m + 1) := fun i => k.succAbove (Fin.cast hm i)
  have hσ : Function.Injective σ :=
    Fin.succAbove_right_injective.comp (Fin.cast_injective hm)
  have hSigmaNe : ∀ i, σ i ≠ k := fun i => Fin.succAbove_ne k _
  refine ⟨v.valuationSubring, ⟨T ∘ σ, ⟨hRatMem, fun i => hTMem2 (σ i)⟩, fun i => hSpan.2.2 (σ i), ?_⟩,
    ⟨hRatMem, fun j => (hmem _).2 (hIntegralLeOne _ (hint j))⟩, fun h => absurd ((hmem φ).1 h) (not_le.2 hValuation)⟩
  intro P hP
  set Q : MvPolynomial (Fin (m + 1)) κ :=
    MvPolynomial.rename σ (MvPolynomial.map (algebraMap ℚ κ) P) with hQ
  have hAevalEq : MvPolynomial.aeval (T ∘ σ) P = MvPolynomial.aeval T Q := by
    rw [hQ, MvPolynomial.aeval_rename, MvPolynomial.aeval_map_algebraMap]
  have hQNeZero : Q ≠ 0 := by
    intro h
    have h1 : MvPolynomial.map (algebraMap ℚ κ) P = 0 :=
      MvPolynomial.rename_injective σ hσ (by rw [map_zero]; exact h)
    exact hP (MvPolynomial.map_injective _ (algebraMap ℚ κ).injective (by rw [h1, map_zero]))
  have hDegreeZero : MvPolynomial.degreeOf k Q = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.degreeOf_le_iff]
    intro μ hμ
    rw [hQ, MvPolynomial.support_rename_of_injective hσ, Finset.mem_image] at hμ
    obtain ⟨μ', _, rfl⟩ := hμ
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact hSigmaNe i hi)]
  have hnd : ¬ q ∣ Q := by
    rintro ⟨t, ht⟩
    have htNe : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hQNeZero ht
    have := MvPolynomial.degreeOf_mul_eq (n := k) hq.ne_zero htNe
    rw [← ht, hDegreeZero] at this
    omega
  have hx0 : MvPolynomial.aeval T Q ≠ 0 := fun h =>
    hQNeZero ((algebraicIndependent_iff_injective_aeval.1 hind) (by rw [h, map_zero]))
  rw [hAevalEq]
  exact derive_bounded_divisorial_lift.valuation_eq_one_of_mem_of_inv_mem7 _
    ((hmem _).2 (hRLeOne _ ((hR _).2 ⟨Q, 1, hqNotDvdOne, by simp⟩)))
    ((hmem _).2 (hRLeOne _ ((hR _).2 ⟨1, Q, hnd, by rw [map_one, inv_mul_cancel₀ hx0]⟩))) hx0

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
