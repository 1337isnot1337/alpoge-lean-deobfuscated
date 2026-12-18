/- Reading edition
Uses integral power coordinates and a nonzero minor to construct independent vectors
congruent to scalar multiples of a given tuple when small relations are absent.
Warning: the namespace name mentions a quotient size bound that this file does not state.
`hDetUnit4` carries two meanings, a unit determinant and a nonzero determinant.
-/

import P.ExplicitBounds.I.IntegralRelationsFromPowerCoordinates
import P.ExplicitBounds.F.FourierLatticeApproximation
import P.ExplicitBounds.I.IndependentVectorsFromLatticeCovering

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open NumberField Module Polynomial
open ArithBounds.NumberFieldReduction2 (logHouse_mul_le logHouse_add_le logHouse_neg logHouse_one logHouse_pow_le logHouse_intCast)
open IntegralCoordinateTransfer (coordinateHeightFactor IntegralCoordinateData)

variable {F : Type} [Field F] [NumberField F]

def powerCoordinateMap {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def congruenceSubgroup2 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem powerCoordinateMap_apply {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    powerCoordinateMap θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem mem_congruenceSubgroup_iff {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ congruenceSubgroup2 y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [congruenceSubgroup2, funext_iff]

theorem logHouse_powerCoordinateMap_le {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    ArithmeticCore.HeightElimination.logHouse (powerCoordinateMap θ m i) ≤ E + d * ArithmeticCore.HeightElimination.logHouse θ + d := by
  have h := log_house_sum_le_add_card Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (log_house_nonneg4 θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (log_house_nonneg4 θ)
      linarith [log_house_int_smul_le (m (i, a)) (θ ^ (a : ℕ)), integer_log_height_le_of_abs_le_exp hE (hm a),
        logHouse_pow_le θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem logHouse_coordinate_factor_le {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : IntegralCoordinateData F d θ f Δ co) (a : ℕ) :
    ArithmeticCore.HeightElimination.logHouse (quotientCoeff f θ a) ≤
      (d + 1) * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + d := by
  have hθ : ArithmeticCore.HeightElimination.logHouse θ ≤ coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := hT.generatorLogHouseBound
  have hK : 0 ≤ (d + 1) * (coordinateHeightFactor d : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
    mul_nonneg (by positivity) (by linarith [one_le_log_discr_bound (F := F)])
  have h := log_house_sum_le_add_card (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (log_house_nonneg4 θ) d.cast_nonneg
      have : ArithmeticCore.integerLogHeight (f.coeff (a + 1 + i)) ≤ coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
        hT.coeffHeightBound (a + 1 + i)
      linarith [log_house_int_smul_le (f.coeff (a + 1 + i)) (θ ^ i), logHouse_pow_le θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem congruence_comap_of_no_small_relation {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : IntegralCoordinateData F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, ArithmeticCore.HeightElimination.logHouse (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) < w)
    (hLogBound : Real.log B + (d + 1) * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, ArithmeticCore.HeightElimination.logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    NoSmallDualRelation ((congruenceSubgroup2 y w).comap (powerCoordinateMap (d := d) θ)) w B := by
  classical
  intro l hl hlCond
  have hD := one_le_log_discr_bound (F := F)
  have hθ : ArithmeticCore.HeightElimination.logHouse θ ≤ coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := hT.generatorLogHouseBound
  have hOneLeB : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (coordinateHeightFactor d : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
    mul_nonneg (by positivity) (by linarith)
  have hCoBound : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) := by
    intro j p
    refine (abs_le_exp_integer_log_height _).trans (Real.exp_le_exp.2 ?_)
    have : ArithmeticCore.integerLogHeight (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ ArithmeticCore.HeightElimination.logHouse (θ ^ (j : ℕ) * y p.1) +
        coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
      hT.power_basis_coordinate_height_le _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (log_house_nonneg4 θ) d.cast_nonneg
    linarith [logHouse_mul_le (θ ^ (j : ℕ)) (y p.1), logHouse_pow_le θ j, hY p.1]
  have hSumZero : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (hlCond _ ?_) ?_
    · rw [AddSubgroup.mem_comap, mem_congruenceSubgroup_iff]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [powerCoordinateMap_apply, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.mul_eq_sum_proj_mul]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (hCoBound j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, hProp⟩ := coordinate_relation_to_integral_relation hT y l hSumZero
  by_contra hNotDep
  refine hProp hNotDep (hrel _ (fun i => ?_) hsum)
  have h := log_house_sum_le_add_card Finset.univ (fun a : Fin d => l (i, a) • quotientCoeff f θ a)
    (B := Real.log B + ((d + 1) * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + d))
    (by linarith [Real.log_nonneg hOneLeB, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [log_house_int_smul_le (l (i, a)) (quotientCoeff f θ a), logHouse_coordinate_factor_le hT a,
        integer_log_height_le_log_of_abs_le hOneLeB (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem exists_nonzero_minor_of_power_basis_rows {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (hWitness : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => powerCoordinateMap θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 hWitness
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have hSpan : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, hSpanEq, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, hSpanEq]; exact fun z _ => hSpan z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have hDetUnit4 := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => hDetUnit4.ne_zero ?_⟩
  have hMapMatrixEq : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => powerCoordinateMap θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [powerCoordinateMap_apply, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, hMapMatrixEq, map_zero] at h1
  exact h1

theorem exists_independent_small_congruences (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, ArithmeticCore.HeightElimination.logHouse (y i) ≤ Y) → L + Y + C * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, ArithmeticCore.HeightElimination.logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          ArithmeticCore.HeightElimination.logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
          ArithmeticCore.HeightElimination.logHouse (t b) ≤ 2 * Real.log w ∧ ArithmeticCore.HeightElimination.logHouse (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨constD, hConstD⟩ := exists_small_residue_representative2 d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (coordinateHeightFactor d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max constD 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F
  have hD1 : 1 ≤ D := one_le_log_discr_bound
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have hLeC1D : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have hC1MulDNonneg : 0 ≤ C₁ * D := le_trans (by positivity) hLeC1D
  have hMLeMD : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hMNonneg hD1
  have hdLeMulD : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hdNonneg hD1
  have hdKDNonneg : 0 ≤ d * K * D := by positivity
  have hConstLeC2 : constD * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hC2DNonneg : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have hYNonneg : 0 ≤ Y := (log_house_nonneg4 (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have hwGeOne : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hLogWNonneg : 0 ≤ Real.log w := Real.log_nonneg hwGeOne
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have hLLt : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have hHeightWEq : ArithmeticCore.HeightElimination.logHouse (w : 𝓞 F) = Real.log w := by
      have := logHouse_intCast (F := F) w
      rwa [Int.cast_natCast, integer_log_height_nat_cast_of_one_le hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, hHeightWEq, log_house_zero,
          logHouse_one]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, log_house_zero]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hOneLeB : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBLeExp : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpLtBAdd : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_integral_coordinate_data2 F d hd
  have hθ : ArithmeticCore.HeightElimination.logHouse θ ≤ K * D := hT.generatorLogHouseBound
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have hLogBound : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 hBLeExp]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (congruenceSubgroup2 y w).comap (powerCoordinateMap (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, mem_congruenceSubgroup_iff, map_zsmul]
    exact ⟨0, powerCoordinateMap θ m, fun i => by simp⟩
  obtain ⟨v, hvProp, hDetUnit4, hvBound⟩ := shortFullRankVectors_of_approximation
    latticeApproximation_holds (μ × Fin d) _ w B (by omega) hB1 hU
    (congruence_comap_of_no_small_relation hT y w B hB1 hY hsize hLogBound hrel)
  rw [← hM] at hvBound
  obtain ⟨e, he⟩ := exists_nonzero_minor_of_power_basis_rows (NumberFieldBounds.linearIndependent_powers_rat_of_int d θ
      hT.linearIndependent) hd v hDetUnit4
  choose P U hP using fun k => (mem_congruenceSubgroup_iff y w _).1 (AddSubgroup.mem_comap.1 (hvProp (e k)))
  choose T hTSpec3 hHeightLe using fun k => hConstD F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using hTSpec3
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = powerCoordinateMap θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left hExpLtBAdd hu, mul_le_mul_of_nonneg_left hOneLeB hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 hMNonneg]
  have hEntryHeightLe : ∀ k i,
      ArithmeticCore.HeightElimination.logHouse (powerCoordinateMap θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hvAbsLe : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (hvBound (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := logHouse_powerCoordinateMap_le θ (v (e k)) i (by linarith) fun a => hvAbsLe (i, a)
    have := mul_le_mul_of_nonneg_left hθ hdNonneg
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have hHeightTLe : ArithmeticCore.HeightElimination.logHouse (T k) ≤ Real.log w + constD * D := by simpa only [integer_log_height_nat_cast_of_one_le hw1] using hHeightLe k
  have hTyHeightLe : ArithmeticCore.HeightElimination.logHouse (T k * y i) ≤ Real.log w + constD * D + Y := by
    linarith [logHouse_mul_le (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [hEntryHeightLe k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = powerCoordinateMap θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := log_house_le_log_house_nat_cast_mul hw1 (U k i + Q k * y i)
  have h2 := logHouse_add_le (powerCoordinateMap θ (v (e k)) i) (-(T k * y i))
  rw [logHouse_neg, ← hsub] at h2
  have h3 : max (ArithmeticCore.HeightElimination.logHouse (powerCoordinateMap θ (v (e k)) i)) (ArithmeticCore.HeightElimination.logHouse (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [hEntryHeightLe k i]) (by linarith)
  linarith

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
