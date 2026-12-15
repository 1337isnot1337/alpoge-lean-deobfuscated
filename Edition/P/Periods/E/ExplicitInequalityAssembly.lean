/- Reading edition
Combines the concrete estimate interfaces to prove torsion-or-height, bad reduction, and
cyclic orbit period bounds with the explicit final bound function, establishing the
explicit inequalities.
-/

import P.AdditionalResults.A.AbelianEnumerationCorollaryTransfer
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.R.RationalTorsionReductionToThetaSystems

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module CategoryTheory AlgebraicGeometry ArithmeticThetaSystem Filter MonObj
open NumberFieldHeights4 (Ground2 AbelianVariety2 CanonicalHeightExists ThetaHeightBounded)

variable {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ}

private def toEnumerationCharts (c : A.importedCharts m) : importedCharts A.toEnumerationVariety.toAbelianVarietyData.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def toAdditivePoint (P : A.rationalPoints2) : CoordinateFamily A.toEnumerationVariety.toAbelianVarietyData (RingHom.id K) := Additive.ofMul P

omit [NumberField K] in
private theorem projRatio_zpow (P : A.rationalPoints2) (j : ℤ) : toAdditivePoint (P ^ j) = j • toAdditivePoint P := rfl

private theorem mono33 {g D D' : ℕ} {H H' : ℝ} {Ω : NumberFieldHeights4.sourceSiegel g} (h : ThetaHeightBounded Ω D H)
    (hD : D ≤ D') (hH : H ≤ H') : ThetaHeightBounded Ω D' H' := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hD, c.trans hH⟩

private theorem LowHeight.one_le_height {g k Γ} {X : ArithmeticThetaSystem g k Γ} {D H} (h : X.LowHeight D H) : 1 ≤ H := by
  obtain ⟨S, -, h⟩ := h.smallPrimeSet
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans h

private theorem IsDeterminingSet.mono {g k Γ} {X : ArithmeticThetaSystem g k Γ} {S T} (h : IsDeterminingSet X S) (le : S ⊆ T) :
    IsDeterminingSet X T := fun r r₀ hr F hF z => h r r₀ hr F hF fun x hx => z x (le hx)

private theorem bound_of_estimates (cmFieldPropertiesProof : CanonicalHeightExists) (free : NormalizedHeightIndependent) (rules : FixedHeightRules) (effective_enlarged_height_transfer : EffectiveEnlargedHeightTransfer)
    (principal : EightfoldRetraction2) (computable_height_bound_exists : FinalHeightBound) (lift : ThetaUniformizationExists) (law : LawExists) (galoisStable : QuarticFormLawMatch)
    (point : PointThetaCorrespondence) {e C} (hPrimes4 : AdmissibleConstants e C) {c : A.importedCharts m} {P : A.rationalPoints2} {q : ℝ}
    (hq : c.HasCanonicalHeight2 P q) {ε : AlgNumbers →+* ℂ} {U} {t : Fin (dim A.toEnumerationVariety.toAbelianVarietyData) → _}
    {u : _ →+ CoordinateFamily _ (ε.comp (algebraMap K AlgNumbers))} (hu : IsNormalizedExponential (X := A.toEnumerationVariety.toAbelianVarietyData) (U := U) t u) :
    ∃ (k : ℕ) (Z : ThetaCoordinateUniformization (toEnumerationCharts c) u k) (X : _) (a : _) (W : ArithmeticThetaSystem (8 * A.dim2) 1 _) (ψ : Hom X W)
      (χ : Hom W X), Z.IsLaw2 (e := ε) X ∧ (∀ j : ℤ, Z.CoversPoint (j • toAdditivePoint P) (j • a) ∧
        (j • a ∈ X.periodLattice3 ↔ j • toAdditivePoint P = 0)) ∧ ψ.IsIsometricEmbedding ∧
        (∀ x, χ.real (ψ.real x) = x) ∧ 0 ≤ q ∧ W.IsNearTorsion (ψ.real a) (iteratedHeightBound e C (8 * A.dim2) (finrank ℚ K)) q := by
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (toEnumerationCharts c) U t u hu
  obtain ⟨X, hX⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨witness, ne, -⟩ := galoisStable K _ ε m _ U t u hu k Z X hX
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z X (toAdditivePoint P) hX
  obtain ⟨W, ψ, χ, hψ, hχ⟩ := principal _ _ _ X
  have index := stabilizer_index_le_finrank (K := K) (e := ε)
  have height : X.HasThetaHeightBound a q := by
    refine (rules _ _ _ X a q fixed).1 2 _ Z.fourFormProduct index.1 witness ne fun δ δ₀ => ?_
    filter_upwards [hq.eventually_lt_const (show q < q + δ / 4 by linarith), eventually_gt_atTop 0] with j hj j₀
    intro L _ _ i y hy
    obtain ⟨⟨x, hx⟩, e₁, -⟩ := ((cmFieldPropertiesProof.1 K A).2 (P ^ j)).2 m c
    obtain ⟨⟨x', hx'⟩, e₂, -⟩ := ((cmFieldPropertiesProof.1 K A).2 (P ^ j)⁻¹).2 m c
    obtain ⟨w, hw, e₃⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    have e₄ := free _ L K i _ _ y w hy hw
    have L₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    rw [e₁ x hx, e₂ x' hx', div_lt_iff₀ (by positivity), ← add_div] at hj
    rw [← div_le_iff₀' L₀, e₄, e₃, mul_div_assoc]
    push_cast
    linarith
  have pass := effective_enlarged_height_transfer _ _ _ W _ _ X ψ a hψ
  exact ⟨k, Z, X, a, W, ψ, χ, hX, fun j => ⟨(ha j).1, (ha j).2.1⟩, hψ, hχ, height.1,
    computable_height_bound_exists e C hPrimes4 _ _ W _ _ q index.1 index.2 (pass.1.2 fixed) ((pass.2 index.1 fixed q).2 height)⟩

omit [NumberField K] in
private theorem exists_embedding_extension2 (σ : K →+* ℂ) : ∃ ε : AlgNumbers →+* ℂ, ε.comp (algebraMap K AlgNumbers) = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
  exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩

private theorem exists_normalized_uniformization (A : AbelianVariety2 K) : ∃ (ε : AlgNumbers →+* ℂ) (U : _) (t : Fin (dim A.toEnumerationVariety.toAbelianVarietyData) → _)
    (u : _ →+ CoordinateFamily _ (ε.comp (algebraMap K AlgNumbers))), IsNormalizedExponential (X := A.toEnumerationVariety.toAbelianVarietyData) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((NumberFieldHeights4.cmFieldPropertiesProof.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K AlgNumbers))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem final_bound_scaled_le (e C : ℕ → ℕ → ℕ) (g d : ℕ) : 128 * iteratedHeightBound e C (8 * g) d ≤ scaledFinalBound e C g d ∧
    d * iteratedHeightBound e C (8 * g) d ≤ scaledFinalBound e C g d := by
  unfold scaledFinalBound
  constructor <;> gcongr <;> omega

private theorem mem_periodLattice_of_retraction {g k G Γ} {X : ArithmeticThetaSystem g k Γ} {W : ArithmeticThetaSystem G 1 Γ} {ψ : Hom X W} {χ : Hom W X}
    (h : ∀ x, χ.real (ψ.real x) = x) {ν : ℕ} {a} (o : ν • ψ.real a ∈ W.periodLattice3) : ν • a ∈ X.periodLattice3 := by
  have := χ.real_mem_periodLattice o
  rwa [map_nsmul, h] at this

private theorem dense_orbit_determining (dense : DenseOrbitDetermines) (hPatch : EndomorphismLifts) {c : A.importedCharts m}
    {P : A.rationalPoints2} {ε : AlgNumbers →+* ℂ} {U} {t : Fin (dim A.toEnumerationVariety.toAbelianVarietyData) → _} {u : _ →+ CoordinateFamily _ (ε.comp (algebraMap K AlgNumbers))}
    (hu : IsNormalizedExponential (X := A.toEnumerationVariety.toAbelianVarietyData) (U := U) t u) {k} {Z : ThetaCoordinateUniformization (toEnumerationCharts c) u k} {X} (hX : Z.IsLaw2 (e := ε) X)
    {a} (ha : Z.CoversPoint ((1 : ℤ) • toAdditivePoint P) ((1 : ℤ) • a)) (h : AbelianVariety2.IsDense (AbelianVariety2.maps2 P)) :
    IsDeterminingSet X (.range fun ρ : Hom X X => ρ.real a) := by
  rw [one_smul, one_smul] at ha
  choose ρ hρ using fun f => hPatch K _ ε m _ U t u hu k Z X f hX
  refine (dense K _ ε m _ U t u hu k Z X _ (fun f : A.toGrp ⟶ A.toGrp => toAdditivePoint (P ≫ f.hom.hom)) (fun f => (ρ f).real a)
    hX (fun f => ?_) fun O hO => ?_).mono (Set.range_comp_subset_range ρ fun ρ : Hom X X => ρ.real a)
  · refine (congrArg (·.left) (hρ f a)).trans ?_
    exact (congrArg (· ≫ f.hom.hom.left) ha).trans (Category.assoc _ _ _)
  · obtain ⟨_, ⟨f, rfl⟩, hf⟩ := h O hO
    exact ⟨f, hf⟩

private theorem orbit_period_of_bad_reduction {B : ℕ → ℕ → ℕ} (badLocus : NumberFieldHeights4.BadReductionHeightBound B) {c'}
    (linear : NumberFieldHeights4.IsWeightedPerturbation c') : NumberFieldHeights4.EndomorphismOrbitPeriodBound fun g d => B g d * (c' (g, d, 1) + 1) := by
  intro K _ A m c P q hq g₀ h σ Λ hΛ
  obtain ⟨S, hS, sum⟩ := badLocus K A m c P q hq g₀ h
  obtain ⟨h₁, h₂⟩ := linear K A S σ Λ 1 hS hΛ one_ne_zero
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  beta_reduce
  generalize B A.dim2 (finrank ℚ K) = B at sum ⊢
  generalize c' (A.dim2, finrank ℚ K, 1) = D at h₁ h₂ ⊢
  have B₁ : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at sum
    linarith)
  have hD : D ≤ B * (D + 1) := by nlinarith
  have hH : D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) ≤
      (B * (D + 1) : ℕ) * (q + Real.log |(discr K : ℝ)|) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hD) D₀
    have := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) D)
    push_cast at *
    nlinarith
  exact ⟨h₁.imp fun _ o => ⟨o.1, mono33 o.2 hD hH⟩, fun Ω o => mono33 (h₂ Ω o) hD hH⟩

omit [NumberField K] in
private theorem period_lattice_of_matrices {B : AbelianVariety3 K} {ε : AlgNumbers →+* ℂ} {g k g' k' : ℕ} {c : importedCharts B.X (Fin m)}
    {u : (Fin g → ℂ) →+ CoordinateFamily B (ε.comp (algebraMap K AlgNumbers))} {Z : ThetaCoordinateUniformization c u k} {X} (hX : Z.IsLaw2 X)
    {Ω : NumberFieldHeights4.sourceSiegel g'} {N : Matrix (Fin g') (Fin g) ℂ} {Q : Matrix (Fin g) (Fin g') ℂ} (hNQ2 : Q * N = k' • 1)
    (hN : ∀ x ∈ X.periodLattice3, ∃ l, N *ᵥ remaining_condition X.Ω x = remaining_condition Ω.1 (localShiftPoint l))
    (hQ : ∀ l, ∃ x ∈ X.periodLattice3, Q *ᵥ remaining_condition Ω.1 (localShiftPoint l) = remaining_condition X.Ω x) : NumberFieldHeights4.LatticeMapsWithScalarComposite u.ker Ω k' := by
  have unit := Z.det_ne_zero.isUnit
  obtain ⟨R, hR⟩ := Z.siegelProof.exists_differential_equiv_rat
  rw [hX.period] at hN hQ
  refine ⟨N * Z.linear⁻¹, Z.linear * Q, ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hNQ2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv _ unit]
  · obtain ⟨x, hx⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    rw [hR] at hx
    obtain ⟨l, hl⟩ := hN x ((hX.periods x).2 (by
      rw [Z.coverEq, hx, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      exact hz))
    exact ⟨Sum.elim l.1 l.2, (diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec Ω.1 _).symm.trans (hl.symm.trans (by rw [hx, mulVec_mulVec]))⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, e₁⟩ := hQ (n ∘ Sum.inl, n ∘ Sum.inr)
    rw [diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec] at e₁
    have := (hX.periods x).1 hx
    rw [Z.coverEq, ← e₁, mulVec_mulVec] at this
    exact this

section

variable (cmFieldPropertiesProof : CanonicalHeightExists) (free : NormalizedHeightIndependent) (rules : FixedHeightRules) (effective_enlarged_height_transfer : EffectiveEnlargedHeightTransfer)
  (principal : EightfoldRetraction2) (computable_height_bound_exists : FinalHeightBound) (lift : ThetaUniformizationExists) (law : LawExists) (galoisStable : QuarticFormLawMatch)
  (point : PointThetaCorrespondence) {e C : ℕ → ℕ → ℕ} (hPrimes4 : AdmissibleConstants e C)
include cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4

private theorem torsion_or_height_lower : NumberFieldHeights4.TorsionOrHeightLowerBound (scaledFinalBound e C) := fun K _ A m c P q hq => by
  obtain ⟨ε, U, t, u, hu⟩ := exists_normalized_uniformization A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, hPowNeZero4, hν, h⟩ :=
    bound_of_estimates cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4 hq hu
  have B := (final_bound_scaled_le e C A.dim2 (finrank ℚ K)).1
  refine h.imp (fun o => ⟨ν, hPowNeZero4, by omega, ?_⟩) fun ⟨_, _, _, _, Y, _, _, _, _, low⟩ => (LowHeight.one_le_height low).trans ?_
  · have := (ha ν).2.1 (natCast_zsmul a ν ▸ mem_periodLattice_of_retraction hχ o)
    rwa [natCast_zsmul] at this
  · gcongr
    omega

variable (patchState : DenseOrbitUnramified) (dense : DenseOrbitDetermines) (hPatch : EndomorphismLifts)
include patchState dense hPatch

private theorem bad_reduction_height_bound (exists_dimension_bound_theta_polys : BadPrimesBounded) (good : GoodReductionAwayFrom2) :
    NumberFieldHeights4.BadReductionHeightBound (scaledFinalBound e C) := fun K _ A m c P q hq g₀ h => by
  obtain ⟨ε, U, t, u, hu⟩ := exists_normalized_uniformization A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, hPowNeZero4, -, hν⟩ :=
    bound_of_estimates cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4 hq hu
  obtain ⟨off, on⟩ := patchState _ _ _ X a ν g₀ hPowNeZero4.ne' (dense_orbit_determining dense hPatch hu hX (ha 1).1 h)
  obtain ⟨g', -, k', -, Y, φ, b, -, hb, low⟩ := hν.resolve_left fun o => off (mem_periodLattice_of_retraction hχ o)
  obtain ⟨S, hS, sum⟩ := low.smallPrimeSet
  obtain ⟨T, hT, out⟩ := (exists_dimension_bound_theta_polys K).2.2 S
  replace hb := χ.real_mem_periodLattice hb
  rw [map_sub, map_nsmul, hχ] at hb
  refine ⟨T, fun w hw => NumberFieldHeights4.good_reduction_iff_enumeration.2 (AbelianVarietyEnumeration.good_reduction_iff_enumeration.2 (good K _ ε m _ U t u hu k Z X S w hX
    (on _ _ Y (χ.comp φ) b hb S hS) (out w hw))), ?_⟩
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (final_bound_scaled_le e C A.dim2 (finrank ℚ K)).2) q₀
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left sum (zero_le_one.trans d₁)]

private theorem dense_point_bound (inside : SubsystemIsogenyLift) (classical : ClassicalThetaNullHeight) {c : A.importedCharts m} {P : A.rationalPoints2} {q : ℝ}
    (hq : c.HasCanonicalHeight2 P q) (g₀ : dim A.toEnumerationVariety.toAbelianVarietyData ≠ 0)
    (h : AbelianVariety2.IsDense (AbelianVariety2.zpowRange P)) {ε : AlgNumbers →+* ℂ} {U} {t : Fin (dim A.toEnumerationVariety.toAbelianVarietyData) → _}
    {u : _ →+ CoordinateFamily _ (ε.comp (algebraMap K AlgNumbers))} (hu : IsNormalizedExponential (X := A.toEnumerationVariety.toAbelianVarietyData) (U := U) t u) :
    ∃ h ≤ 8 * A.dim2, ∃ (Ω : NumberFieldHeights4.sourceSiegel h) (k : ℕ), 0 < k ∧
      k ≤ scaledFinalBound e C A.dim2 (finrank ℚ K) ∧ NumberFieldHeights4.LatticeMapsWithScalarComposite u.ker Ω k ∧ ThetaHeightBounded Ω
        (scaledFinalBound e C A.dim2 (finrank ℚ K)) (scaledFinalBound e C A.dim2 (finrank ℚ K) * q) := by
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, hψ, hχ, q₀, ν, hPowNeZero4, -, hν⟩ :=
    bound_of_estimates cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4 hq hu
  have off := (patchState _ _ _ X a ν g₀ hPowNeZero4.ne' (dense_orbit_determining dense hPatch hu hX (ha 1).1 fun O hO =>
    (h O hO).imp fun _ o => ⟨((cmFieldPropertiesProof.1 K A).2 P).1 o.1, o.2⟩)).1
  obtain ⟨g', hg', k', hk', Y, φ, b, hφ, hb, low⟩ := hν.resolve_left fun o => off (mem_periodLattice_of_retraction hχ o)
  obtain ⟨N, Q, hNQ2, hN, hQ⟩ := inside _ _ _ X _ W ψ χ g' k' Y φ a b ν hψ hχ hφ hPowNeZero4.ne'
    (dense K _ ε m _ U t u hu k Z X ℤ (fun j => j • toAdditivePoint P) (fun j => j • a) hX (fun j => (ha j).1) fun O hO => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h O hO
      exact ⟨j, by rw [← projRatio_zpow]; exact hj⟩) hb
  obtain ⟨L, _, _, i, y, hy, deg, height⟩ := low.thetaNullValue
  have B := (final_bound_scaled_le e C A.dim2 (finrank ℚ K)).1
  refine ⟨g', hg', ⟨Y.Ω, Y.siegelProof⟩, k', Y.ne_zero.bot_lt, by omega, period_lattice_of_matrices hX hNQ2 hN hQ,
    mono33 (classical g' ⟨Y.Ω, Y.siegelProof⟩ L i y hy) (by omega) ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 B) q₀
  push_cast at this
  linarith

private theorem cyclic_orbit_period_bound (inside : SubsystemIsogenyLift) (classical : ClassicalThetaNullHeight) :
    NumberFieldHeights4.CyclicOrbitPeriodBound (scaledFinalBound e C) := fun K _ A m c P q hq g₀ h σ Λ hΛ => by
  obtain ⟨ε, rfl⟩ := exists_embedding_extension2 σ
  obtain ⟨u, U, t, rfl, h₁, h₂, h₃, h₄⟩ := hΛ
  exact dense_point_bound cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4 patchState dense hPatch
    inside classical hq g₀ h (t := t) (u := u) ⟨h₁, h₂, h₃, h₄⟩

end

theorem main_of_estimates : CanonicalHeightExists → NormalizedHeightIndependent → FixedHeightRules → EffectiveEnlargedHeightTransfer → EightfoldRetraction2 → BadPrimesBounded → FinalHeightBound →
    DenseOrbitUnramified → SubsystemIsogenyLift → ThetaUniformizationExists → LawExists → QuarticFormLawMatch → PointThetaCorrespondence → DenseOrbitDetermines → EndomorphismLifts → GoodReductionAwayFrom2 →
    ClassicalThetaNullHeight → FinalBoundProperties :=
  fun cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal exists_dimension_bound_theta_polys computable_height_bound_exists patchState inside lift law galoisStable point dense hPatch good
    classical _ _ hPrimes4 =>
  have badLocus := bad_reduction_height_bound cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4 patchState dense
    hPatch exists_dimension_bound_theta_polys good
  ⟨torsion_or_height_lower cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4, badLocus,
    cyclic_orbit_period_bound cmFieldPropertiesProof free rules effective_enlarged_height_transfer principal computable_height_bound_exists lift law galoisStable point hPrimes4 patchState dense hPatch
      inside classical, fun _ => orbit_period_of_bad_reduction badLocus⟩

end PeriodLatticeRealization.ConcreteEstimates
