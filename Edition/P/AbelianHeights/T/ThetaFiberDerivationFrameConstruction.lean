/- Reading edition
Transfers analytic theta identities to the fiber fraction field and combines gradient span
relations with determinant formulas to construct a derivation frame over the coefficient
ring.
-/

module
public import P.AbelianHeights.T.ThetaFiberFieldAndCoefficientData
public import P.AbelianHeights.R.RiemannQuarticThetaRelations
public import P.Arithmetic.G.GradedPiecesAndChartLocalizations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence

private theorem base_to_fiber_field_eq_algebra_map (F : SiegelChartAlgebra g) :
    baseToFiberField g F = algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (basePullback g F) := rfl

theorem fiber_derivation_base_fraction_zero (j : Fin g) (x : FractionRing (SiegelChartAlgebra g)) :
    fiberFieldDerivation j (baseFractionToFiberField g x) = 0 := by
  have hb : ∀ F : SiegelChartAlgebra g,
      fiberFieldDerivation j (baseFractionToFiberField g (algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) F)) = 0 := by
    intro F
    rw [baseFractionToFiberField, IsFractionRing.lift_algebraMap]
    change fiberFieldDerivation j (baseToFiberField g F) = 0
    rw [base_to_fiber_field_eq_algebra_map, fiber_field_derivation_algebraMap, fiber_deriv_basePullback, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := SiegelChartAlgebra g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem discriminant_twist_root_pow_eight_mul {M : ℕ} (hM : 0 < M) : thetaRootOfUnity M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem ThetaCoefficientRingData.exists_algebra_map_eq {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M)
    (T : ThetaCoefficientRingData g M c B) {x : ℂ} (hx : x ∈ cyclotomicIntegers2 M) :
    ∃ b : B, algebraMap B (ThetaFiberFractionField g) b = algebraMap ℂ (ThetaFiberFractionField g) x := by
  rw [cyclotomicIntegers2] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.mapRoot, ← map_pow, discriminant_twist_root_pow_eight_mul hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (ThetaFiberFractionField g)).map_add, (algebraMap ℂ (ThetaFiberFractionField g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (ThetaFiberFractionField g)).map_mul, (algebraMap ℂ (ThetaFiberFractionField g)).map_mul, hb, hb']⟩

private abbrev ContactDerivationFrameQuadruple (g M : ℕ) :=
  ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M

private theorem mem_of_smul_mem_of_span_eq_top {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem exists_parity_class_completing_triple {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : ThetaCharacteristic g M) :
    ∃ s : ThetaCharacteristic g M, ∀ d, sameCharacteristicParity d s → evenCharacteristicSum a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have hParityEq : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem ThetaCoefficientRingData.mem_of_theta_null_pair_smul_mem {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaCoefficientRingData g M c₀ B) {S : Submodule B V}
    {v : V} (a b : ThetaCharacteristic g M) (n : ℕ)
    (h : ∀ c d, evenCharacteristicSum a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine mem_of_smul_mem_of_span_eq_top (T.nullSpanTop a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := exists_parity_class_completing_triple hM h2 a b c
  refine mem_of_smul_mem_of_span_eq_top (T.nullSpanTop s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.isIntegral2.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem ThetaCoefficientRingData.derivation_algebra_map_eq_zero3 {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (ThetaFiberFractionField g)] (T : ThetaCoefficientRingData g M c B) (j : Fin g) (b : B) :
    fiberFieldDerivation j (algebraMap B (ThetaFiberFractionField g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, fiber_derivation_base_fraction_zero]

private def ThetaCoefficientRingData.relativeDerivation {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (T : ThetaCoefficientRingData g M c B) (j : Fin g) : Derivation B (ThetaFiberFractionField g) (ThetaFiberFractionField g) :=
  Derivation.mk'
    { toFun := fiberFieldDerivation j
      map_add' := (fiberFieldDerivation j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.derivation_algebra_map_eq_zero3,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (fiberFieldDerivation j).leibniz f f'

private theorem ThetaCoefficientRingData.relative_derivation_apply {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (T : ThetaCoefficientRingData g M c B) (j : Fin g) (f : ThetaFiberFractionField g) : T.relativeDerivation j f = fiberFieldDerivation j f := rfl

private theorem fiber_derivation_theta_formula (M : ℕ) (j : Fin g) (a : ThetaCharacteristic g M) :
    fiberFieldDerivation j (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (scaledThetaGenerator M a)) =
      algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (fiberScaleCoord g * scaledWeightedTheta {j} M 1 a) := by
  rw [fiber_field_derivation_algebraMap, scaledThetaGenerator, Derivation.leibniz,
    fiber_deriv_fiberScaleCoord, fiber_deriv_scaledWeightedTheta, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def scaledDoubledFiberTheta (M : ℕ) (b : ThetaCharacteristic g M) : ThetaFiberFractionField g :=
  algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (fiberScaleCoord g ^ 4 * scaledWeightedTheta 0 M 2 b)

private theorem holomorphic_eq_of_values_eq {f f' : ExtendedChartAlgebra g} (h : ∀ x, holomorphicAlgebra.value2 x f = holomorphicAlgebra.value2 x f') :
    f = f' := Subtype.ext (funext h)

private theorem value_weighted_fiber_theta (x : extendedChartOpen g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : ThetaCharacteristic g M) : holomorphicAlgebra.value2 x (scaledWeightedTheta s M r c) =
      weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem value_fiber_scale_coordinate (x : extendedChartOpen g) : holomorphicAlgebra.value2 x (fiberScaleCoord g) = x.1 (.inr none) := rfl

private theorem value_pulled_back_base_scale (x : extendedChartOpen g) :
    holomorphicAlgebra.value2 x (basePullback g (scaleCoordinate2 g)) = x.1 (.inl none) := rfl

private theorem value_pulled_back_derived_theta (x : extendedChartOpen g) (s : Multiset (Fin g)) (M : ℕ)
    (c : ThetaCharacteristic g M) : holomorphicAlgebra.value2 x (basePullback g (derivedThetaFunction s M c)) =
      weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) 0 c := rfl

private theorem fiber_theta_wronskian_identity {M : ℕ} {a b c d : ThetaCharacteristic g M} (l : ContactDerivationFrameQuadruple g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
          (weightedThetaSeries2 0 M τ z b * weightedThetaSeries2 {j} M τ z a - weightedThetaSeries2 0 M τ z a * weightedThetaSeries2 {j} M τ z b) =
        ∑ x : ContactDerivationFrameQuadruple g M, l x * weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 *
          weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
        (fiberTheta M b * fiberFieldDerivation j (fiberTheta M a) -
          fiberTheta M a * fiberFieldDerivation j (fiberTheta M b)) =
      ∑ x : ContactDerivationFrameQuadruple g M, algebraMap ℂ (ThetaFiberFractionField g) (l x) * fiberTheta M x.1 * fiberTheta M x.2.1 *
        baseToFiberField g (thetaGenerator M x.2.2.1) * scaledThetaGradientEntry M x.2.2.2 j := by
  have hA :
      (2 : ExtendedChartAlgebra g) ^ g * basePullback g (thetaGenerator M c) * basePullback g (thetaGenerator M d) *
          (scaledThetaGenerator M b * (fiberScaleCoord g * scaledWeightedTheta {j} M 1 a) -
            scaledThetaGenerator M a * (fiberScaleCoord g * scaledWeightedTheta {j} M 1 b)) =
        ∑ x : ContactDerivationFrameQuadruple g M, algebraMap ℂ (ExtendedChartAlgebra g) (l x) * scaledThetaGenerator M x.1 * scaledThetaGenerator M x.2.1 *
          basePullback g (thetaGenerator M x.2.2.1) * basePullback g (scaleCoordinate2 g * derivedThetaFunction {j} M x.2.2.2) := by
    refine holomorphic_eq_of_values_eq fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      scaledThetaGenerator, thetaGenerator, value_weighted_fiber_theta, value_fiber_scale_coordinate, value_pulled_back_base_scale,
      value_pulled_back_derived_theta, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (ExtendedChartAlgebra g) (ThetaFiberFractionField g)] at h
  simp only [fiberTheta, fiber_derivation_theta_formula, scaledThetaGradientEntry, base_to_fiber_field_eq_algebra_map, map_mul]
  linear_combination h

private theorem fiber_doubled_theta_gradient_identity {M : ℕ} {e b c d : ThetaCharacteristic g M} (l : ContactDerivationFrameQuadruple g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * weightedThetaSeries2 {j} M τ 0 e * weightedThetaSeries2 0 M τ ((2 : ℂ) • z) b *
          weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d =
        ∑ x : ContactDerivationFrameQuadruple g M, l x * weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 *
          (weightedThetaSeries2 0 M τ z x.2.2.2 * weightedThetaSeries2 {j} M τ z x.2.2.1 -
            weightedThetaSeries2 0 M τ z x.2.2.1 * weightedThetaSeries2 {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : ThetaFiberFractionField g) ^ (g + 1) * scaledThetaGradientEntry M e j * scaledDoubledFiberTheta M b * baseToFiberField g (thetaGenerator M c) *
        baseToFiberField g (thetaGenerator M d) =
      baseToFiberField g (scaleCoordinate2 g) ^ 3 * ∑ x : ContactDerivationFrameQuadruple g M, algebraMap ℂ (ThetaFiberFractionField g) (l x) *
        fiberTheta M x.1 * fiberTheta M x.2.1 *
        (fiberTheta M x.2.2.2 * fiberFieldDerivation j (fiberTheta M x.2.2.1) -
          fiberTheta M x.2.2.1 * fiberFieldDerivation j (fiberTheta M x.2.2.2)) := by
  have hA :
      (2 : ExtendedChartAlgebra g) ^ (g + 1) * basePullback g (scaleCoordinate2 g * derivedThetaFunction {j} M e) *
          (fiberScaleCoord g ^ 4 * scaledWeightedTheta 0 M 2 b) * basePullback g (thetaGenerator M c) *
          basePullback g (thetaGenerator M d) =
        basePullback g (scaleCoordinate2 g) ^ 3 * ∑ x : ContactDerivationFrameQuadruple g M, algebraMap ℂ (ExtendedChartAlgebra g) (l x) *
          scaledThetaGenerator M x.1 * scaledThetaGenerator M x.2.1 *
          (scaledThetaGenerator M x.2.2.2 * (fiberScaleCoord g * scaledWeightedTheta {j} M 1 x.2.2.1) -
            scaledThetaGenerator M x.2.2.1 * (fiberScaleCoord g * scaledWeightedTheta {j} M 1 x.2.2.2)) := by
    refine holomorphic_eq_of_values_eq fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      scaledThetaGenerator, thetaGenerator, value_weighted_fiber_theta, value_fiber_scale_coordinate, value_pulled_back_base_scale,
      value_pulled_back_derived_theta, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (ExtendedChartAlgebra g) (ThetaFiberFractionField g)] at h
  simp only [fiberTheta, fiber_derivation_theta_formula, scaledThetaGradientEntry, scaledDoubledFiberTheta, base_to_fiber_field_eq_algebra_map,
    map_mul, map_pow]
  linear_combination h

private theorem fiber_theta_fourth_power_identity {M : ℕ} {c : ThetaCharacteristic g M} (l : ContactDerivationFrameQuadruple g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ z c ^ 4 =
        ∑ x : ContactDerivationFrameQuadruple g M, l x * weightedThetaSeries2 0 M τ ((2 : ℂ) • z) x.1 * weightedThetaSeries2 0 M τ 0 x.2.1 *
          weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2) :
    baseToFiberField g (scaleCoordinate2 g) ^ 3 * ((2 : ThetaFiberFractionField g) ^ g * fiberTheta M c ^ 4) =
      ∑ x : ContactDerivationFrameQuadruple g M, algebraMap ℂ (ThetaFiberFractionField g) (l x) * scaledDoubledFiberTheta M x.1 * baseToFiberField g (thetaGenerator M x.2.1) *
        baseToFiberField g (thetaGenerator M x.2.2.1) * baseToFiberField g (thetaGenerator M x.2.2.2) := by
  have hA :
      basePullback g (scaleCoordinate2 g) ^ 3 * ((2 : ExtendedChartAlgebra g) ^ g * scaledThetaGenerator M c ^ 4) =
        ∑ x : ContactDerivationFrameQuadruple g M, algebraMap ℂ (ExtendedChartAlgebra g) (l x) * (fiberScaleCoord g ^ 4 * scaledWeightedTheta 0 M 2 x.1) *
          basePullback g (thetaGenerator M x.2.1) * basePullback g (thetaGenerator M x.2.2.1) *
          basePullback g (thetaGenerator M x.2.2.2) := by
    refine holomorphic_eq_of_values_eq fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      scaledThetaGenerator, thetaGenerator, value_weighted_fiber_theta, value_fiber_scale_coordinate, value_pulled_back_base_scale,
      value_pulled_back_derived_theta, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (ExtendedChartAlgebra g) (ThetaFiberFractionField g)] at h
  simp only [fiberTheta, scaledDoubledFiberTheta, base_to_fiber_field_eq_algebra_map, map_mul, map_pow]
  linear_combination h

private theorem base_scale_ne_zero_in_fiber : baseToFiberField g (scaleCoordinate2 g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  exact one_ne_zero (congrArg (fun f : SiegelChartAlgebra g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (base_to_fiber_field_injective (h.trans (baseToFiberField g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem ThetaCoefficientRingData.theta_wronskian_mem_gradient_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : ThetaCoefficientRingData g M c B) (a b : ThetaCharacteristic g M) :
    (fun j : Fin g => fiberTheta M b * T.relativeDerivation j (fiberTheta M a) -
      fiberTheta M a * T.relativeDerivation j (fiberTheta M b)) ∈
        Submodule.span B {v : Fin g → ThetaFiberFractionField g | ∃ w ∈ gradedPiece B (fiberTheta (g := g) M) 2, ∃ e,
          v = w • scaledThetaGradientEntry M e} := by
  refine T.mem_of_theta_null_pair_smul_mem hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := wronskian_quadratic_relation hM h2 hcd
  choose β hβ using fun x => T.exists_algebra_map_eq hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => fiberTheta M b *
      T.relativeDerivation j (fiberTheta M a) - fiberTheta M a * T.relativeDerivation j (fiberTheta M b)) =
      ∑ x : ContactDerivationFrameQuadruple g M, (β x * T.null x.2.2.1) •
        ((fiberTheta M x.1 * fiberTheta M x.2.1) • scaledThetaGradientEntry M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.mapNull, hβ, ThetaCoefficientRingData.relative_derivation_apply]
    exact (fiber_theta_wronskian_identity l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mul_mem_graded_piece (coord_mem_graded_piece_one _ x.1) (coord_mem_graded_piece_one _ x.2.1), x.2.2.2, rfl⟩)

private theorem ThetaCoefficientRingData.doubled_gradient_mem_wronskian_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaCoefficientRingData g M c B) (b e : ThetaCharacteristic g M) :
    (scaledDoubledFiberTheta M b / baseToFiberField g (scaleCoordinate2 g) ^ 3) • scaledThetaGradientEntry M e ∈
      Submodule.span B {v : Fin g → ThetaFiberFractionField g | ∃ w ∈ gradedPiece B (fiberTheta (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        fiberTheta M b * T.relativeDerivation j (fiberTheta M a) -
          fiberTheta M a * T.relativeDerivation j (fiberTheta M b)} := by
  refine T.mem_of_theta_null_pair_smul_mem hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := derivative_duplication_relation hM h2 hcd
  choose β hβ using fun x => T.exists_algebra_map_eq hM (hl x)
  have hκ := pow_ne_zero 3 (base_scale_ne_zero_in_fiber (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((scaledDoubledFiberTheta M b / baseToFiberField g (scaleCoordinate2 g) ^ 3) • scaledThetaGradientEntry M e) =
      ∑ x : ContactDerivationFrameQuadruple g M, β x • ((fiberTheta M x.1 * fiberTheta M x.2.1) • fun j =>
        fiberTheta M x.2.2.2 * T.relativeDerivation j (fiberTheta M x.2.2.1) -
          fiberTheta M x.2.2.1 * T.relativeDerivation j (fiberTheta M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.mapNull, hβ, ThetaCoefficientRingData.relative_derivation_apply]
    calc _ = (2 : ThetaFiberFractionField g) ^ (g + 1) * scaledThetaGradientEntry M e j * scaledDoubledFiberTheta M b *
          baseToFiberField g (thetaGenerator M c₁) * baseToFiberField g (thetaGenerator M d) / baseToFiberField g (scaleCoordinate2 g) ^ 3 := by
          ring
      _ = baseToFiberField g (scaleCoordinate2 g) ^ 3 * (∑ x : ContactDerivationFrameQuadruple g M, algebraMap ℂ (ThetaFiberFractionField g) (l x) *
          fiberTheta M x.1 * fiberTheta M x.2.1 *
          (fiberTheta M x.2.2.2 * fiberFieldDerivation j (fiberTheta M x.2.2.1) -
            fiberTheta M x.2.2.1 * fiberFieldDerivation j (fiberTheta M x.2.2.2))) /
            baseToFiberField g (scaleCoordinate2 g) ^ 3 := by rw [fiber_doubled_theta_gradient_identity l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mul_mem_graded_piece (coord_mem_graded_piece_one _ x.1) (coord_mem_graded_piece_one _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem ThetaCoefficientRingData.theta_pow_four_gradient_mem_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaCoefficientRingData g M c B) (c₁ e : ThetaCharacteristic g M) :
    fiberTheta M c₁ ^ 4 • scaledThetaGradientEntry M e ∈
      Submodule.span B {v : Fin g → ThetaFiberFractionField g | ∃ w ∈ gradedPiece B (fiberTheta (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        fiberTheta M b * T.relativeDerivation j (fiberTheta M a) -
          fiberTheta M a * T.relativeDerivation j (fiberTheta M b)} := by
  obtain ⟨l, hl, hrel⟩ := theta_fourth_power_duplication hM h2 c₁
  choose β hβ using fun x => T.exists_algebra_map_eq hM (hl x)
  have hκ := pow_ne_zero 3 (base_scale_ne_zero_in_fiber (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.isIntegral2.pow g)]
  have key : (2 : B) ^ g • (fiberTheta M c₁ ^ 4 • scaledThetaGradientEntry M e) =
      ∑ x : ContactDerivationFrameQuadruple g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((scaledDoubledFiberTheta M x.1 / baseToFiberField g (scaleCoordinate2 g) ^ 3) • scaledThetaGradientEntry M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.mapNull, hβ]
    calc _ = baseToFiberField g (scaleCoordinate2 g) ^ 3 * ((2 : ThetaFiberFractionField g) ^ g * fiberTheta M c₁ ^ 4) /
          baseToFiberField g (scaleCoordinate2 g) ^ 3 * scaledThetaGradientEntry M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [fiber_theta_fourth_power_identity l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.doubled_gradient_mem_wronskian_span hM h2 x.1 e)

private theorem ThetaCoefficientRingData.map_minor_eq_volume_mul_gradient_det {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (T : ThetaCoefficientRingData g M c B) (E : Fin g → ThetaCharacteristic g M) :
    algebraMap B (ThetaFiberFractionField g) (T.minor E) =
      scaledBaseCoordinateSquare g c * (Matrix.of fun i j => scaledThetaGradientEntry M (E i) j).det := by
  have hm : (Matrix.of fun i j => scaledThetaGradientEntry M (E i) j) =
      (baseToFiberField g).mapMatrix (scaleCoordinate2 g • Matrix.of fun i j => derivedThetaFunction {j} M (E i)) := by
    ext i j
    rfl
  rw [T.rootSpec, scaledBaseCoordinateSquare, scaledGradientDet, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem ThetaCoefficientRingData.exists_theta_derivation_frame {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : ThetaCoefficientRingData g M c B) : ∃ P : ChartDerivationData B (ThetaCharacteristic g M) g (fiberTheta M),
      (∀ j f, P.deriv j f = fiberFieldDerivation j f) ∧ P.coordinates2 = scaledThetaGradientEntry M ∧
        P.volume = scaledBaseCoordinateSquare g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.relativeDerivation
     coordinates2 := scaledThetaGradientEntry M
     volume := scaledBaseCoordinateSquare g c
     minor := T.minor
     rootSpec := T.map_minor_eq_volume_mul_gradient_det
     minorsSpanTop := T.minorsSpanTop
     wronskian := T.theta_wronskian_mem_gradient_span hM h2
     gradient := T.theta_pow_four_gradient_mem_span hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end ArithmeticCore.AbelianHeights2
