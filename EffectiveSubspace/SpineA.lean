import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SubspaceBranchB
import RationalAbc.PrimeSelection
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Effective Subspace Spine A: Number-Field Bounds, Rescaling, House Bounds, and Component Specs

Reading edition of project 11:
- `P.M54084` (lines 10–64): discriminant-log scale (`discLogScale`, `discLogBound`), signed maximal
  minors (`signedMaximalMinor`), and number-field explicit arithmetic bound specifications
- `P.M21713` (lines 6–74): bounded integer weight rescaling proof (`placeRescalingSpec`)
- `P.M71112` (lines 9–63): norm and infinite-place log bounds (`normAndPlaceLowerBoundsSpec`)
- `P.M13706` (lines 9–109): Minkowski ideal small nonzero element proof (`smallIdealElementSpec`)
- `P.M46933` (lines 9–194): integer approximation at infinite places (`integerApproxRealPlacesSpec`)
- `P.M78830` (lines 10–155): multi-unit solution component data, existence specs, slack specs, and
  explicit cutoffs
- `P.M04381` (lines 12–146): single-unit solution component data, existence specs, slack specs, and
  explicit cutoffs
- `P.M52899` (lines 11–272): ring-of-integers house bounds, polynomial house norm (`polyHouseNorm`),
  and subadditivity of `ringIntLogHouse` and `integerLogHeight`
- `P.M26910` (lines 15–202): finite-place grouping (`finitePlaceGroupIndex`,
  `finitePlaceGroupIdeal`) and explicit parameter bounds (`frameLargeWeightBound_ineqs`)
-/

open scoped BigOperators NNReal ENNReal nonZeroDivisors Classical
open MvPolynomial NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module
open RationalAbcReading RationalAbcReading.Auxiliary

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Number-Field Explicit Arithmetic Bounds (`P.M54084`) -/

-- Project 11 · P.M54084 · lines 10–16
def discLogScale (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def discLogBound (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (discLogScale d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def signedMaximalMinor {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipIndex j i))

-- Project 11 · P.M54084 · lines 18–63
def IntegerApproxRealPlacesSpec : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F,
    |w (θ : F) - x w| ≤ Real.exp (discLogBound F d)

def IntegerRoundingSpec : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (discLogBound F d)

def SmallIdealElementSpec : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discLogBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def BezoutHeightBoundSpec : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) : F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, ringIntLogHouse (A g) ≤ ((d : ℝ) + 2) * ∑ g', ringIntLogHouse (V g') + integerLogHeight x +
        ((Fintype.card ι : ℝ) + 1) * discLogBound F d

def CofactorProportionalSpec : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, signedMaximalMinor y j = μ * ξ j

def TwoCoordHeightSpec : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ affineHeight ξ ≤ ((N : ℝ) - 1) * affineHeight (![ξ j₁, ξ j₂] : Fin 2 → F)

def TwoTermGcdReductionSpec : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (s : ℕ), s ≤ d ∧ M₀ ≠ 0 ∧ integerLogHeight M₀ ≤ discLogBound F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (s : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], ringIntLogHouse x ≤ affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + discLogBound F d) ∧
      ringIntLogHouse g ≤ max (ringIntLogHouse ξ₁) (ringIntLogHouse ξ₂) + discLogBound F d ∧
      (d : ℝ) * affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - discLogBound F d ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|

def NormAndPlaceLowerBoundsSpec : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    integerLogHeight (Algebra.norm ℤ x) ≤ (d : ℝ) * ringIntLogHouse x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * ringIntLogHouse x) ≤ Real.log (w (x : F)))

/-! ## Bounded Integer Weight Rescaling (`P.M21713`) -/

-- Project 11 · P.M21713 · lines 6–73
theorem one_le_placeScaleDivisor {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) :
    1 ≤ placeScaleDivisor r a := by
  unfold placeScaleDivisor
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)

theorem placeScaleDivisor_sub_one_mul_le_sup {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (placeScaleDivisor r a - 1) * r ≤ Finset.univ.sup a := by
  unfold placeScaleDivisor
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _

theorem sup_le_sum_nat {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem scaledPlaceExp_le_sq {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    scaledPlaceExp r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold scaledPlaceExp placeScaleDivisor
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)

theorem add_one_le_placeScaleDivisor_mul_scaledPlaceExp_add {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ)
    (i : Fin N) :
    a i + 1 ≤ placeScaleDivisor r a * scaledPlaceExp r a i + placeScaleDivisor r a := by
  have hk := one_le_placeScaleDivisor hr a
  have h1 := Nat.div_add_mod (a i) (placeScaleDivisor r a)
  have h2 := Nat.mod_lt (a i) (show 0 < placeScaleDivisor r a by omega)
  unfold scaledPlaceExp
  omega

theorem placeRescalingSpec : PlaceRescalingSpec := by
  intro N r a hr
  have hk := one_le_placeScaleDivisor hr a
  have hsum : (∑ i, a i) + N ≤ placeScaleDivisor r a * (∑ i, scaledPlaceExp r a i) + N * placeScaleDivisor r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      add_one_le_placeScaleDivisor_mul_scaledPlaceExp_add hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have hDivLeSum : (placeScaleDivisor r a - 1) * r ≤ ∑ i, a i :=
    (placeScaleDivisor_sub_one_mul_le_sup r a).trans (sup_le_sum_nat a)
  refine ⟨scaledPlaceExp_le_sq hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, scaledPlaceExp r a i
    set k := placeScaleDivisor r a
    have hDivReal : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast hDivLeSum
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have hrPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hkSub : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ hrPos]; exact hDivReal
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hkSub hN
    rw [mul_div_assoc]
    nlinarith
  · unfold placeScaleDivisor
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (sup_le_sum_nat a)

/-! ## Norm and Place Log Bounds (`P.M71112`) -/

-- Project 11 · P.M71112 · lines 9–62
theorem abs_norm_le_infinitePlace_mul_house_pow {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (w : InfinitePlace F) :
    |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
  have h := norm_norm_le_norm_mul_house_pow (x : F) w.embedding
  rw [InfinitePlace.norm_embedding_eq, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Algebra.coe_norm_int] at h
  simpa using h

theorem infinitePlace_apply_le_house {F : Type} [Field F] [NumberField F] (x : F) (w : InfinitePlace F) :
    w x ≤ house x :=
  infinitePlace_le_house w x

theorem normAndPlaceLowerBoundsSpec : NormAndPlaceLowerBoundsSpec := by
  intro d F _ _ hd x
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  set H := max 1 (house (x : F)) with hH
  have hH1 : 1 ≤ H := le_max_left _ _
  have hHouse : house (x : F) ≤ H := le_max_right _ _
  have hHPos : 0 < H := lt_of_lt_of_le one_pos hH1
  have hlh : ringIntLogHouse x = Real.log H := rfl
  have key : ∀ w : InfinitePlace F, |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * H ^ (d - 1) := by
    intro w
    refine (abs_norm_le_infinitePlace_mul_house_pow x w).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) hHouse _) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hN : |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := by
      refine (key w).trans ?_
      have hw : w (x : F) ≤ H := (infinitePlace_apply_le_house _ w).trans hHouse
      calc w (x : F) * H ^ (d - 1) ≤ H * H ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ d := by rw [← pow_succ']; congr 1; omega
    have hmax : max 1 |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := max_le (one_le_pow₀ hH1) hN
    unfold integerLogHeight
    rw [hlh, ← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  · intro hx w
    have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have hNormNe : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
      exact_mod_cast Int.one_le_abs hNormNe
    have hw0 : 0 < w (x : F) := by
      rw [InfinitePlace.pos_iff]
      exact_mod_cast hx
    have h1 : 1 ≤ w (x : F) * H ^ (d - 1) := hN1.trans (key w)
    have hLogSum : 0 ≤ Real.log (w (x : F)) + ((d - 1 : ℕ) : ℝ) * Real.log H := by
      rw [← Real.log_pow, ← Real.log_mul hw0.ne' (by positivity)]
      exact Real.log_nonneg h1
    rw [hlh]
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hc] at hLogSum
    linarith

/-! ## Small Nonzero Ideal Element (`P.M13706`) -/

-- Project 11 · P.M13706 · lines 9–108
theorem exists_ne_zero_mem_ideal_infinitePlace_lt {F : Type} [Field F] [NumberField F] (U : Ideal (𝓞 F))
    (hU : U ≠ ⊥) (t : ℝ≥0)
    (ht : (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F < (t : ℝ) ^ Module.finrank ℚ F) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) < t := by
  classical
  have hU0 : U ≠ 0 := by rwa [Ideal.zero_eq_bot]
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F ⟨U, mem_nonZeroDivisors_of_ne_zero hU0⟩
  have hM : minkowskiBound F I = ENNReal.ofReal ((Ideal.absNorm U : ℝ) *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) * 2 ^ Module.finrank ℚ F) := by
    rw [← ENNReal.ofReal_toReal (minkowskiBound_lt_top F I).ne]
    congr 1
    simp_rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank]
    rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))]
    simp only [I, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hV : MeasureTheory.volume (convexBodyLT F (fun _ ↦ t)) =
      ENNReal.ofReal ((convexBodyLTFactor F : ℝ) * (t : ℝ) ^ Module.finrank ℚ F) := by
    rw [convexBodyLT_volume]
    simp only [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
    rw [← NNReal.coe_pow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    simp only [ENNReal.coe_mul, ENNReal.coe_pow]
  have hcf : (1 : ℝ) ≤ convexBodyLTFactor F := by exact_mod_cast one_le_convexBodyLTFactor F
  have hA : (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F ≤ (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F := by
    have h0 : 0 ≤ √|(discr F : ℝ)| := Real.sqrt_nonneg _
    have h2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces F ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
          2 ^ Module.finrank ℚ F ≤ (Ideal.absNorm U : ℝ) * (1 * √|(discr F : ℝ)|) *
          2 ^ Module.finrank ℚ F := by gcongr
      _ = (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F := by ring
  have hMNonneg : 0 ≤ (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F := by positivity
  have htNonneg : 0 ≤ (t : ℝ) ^ Module.finrank ℚ F := by positivity
  have hlt : (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F < (convexBodyLTFactor F : ℝ) * (t : ℝ) ^ Module.finrank ℚ F :=
    (hA.trans_lt ht).trans_le (le_mul_of_one_le_left htNonneg hcf)
  have h : minkowskiBound F I < MeasureTheory.volume (convexBodyLT F (fun _ ↦ t)) := by
    rw [hM, hV]
    exact (ENNReal.ofReal_lt_ofReal_iff (hMNonneg.trans_lt hlt)).mpr hlt
  obtain ⟨a, ha, hnz, hw⟩ := exists_ne_zero_mem_ideal_lt F I h
  have ha' : a ∈ (U : FractionalIdeal (𝓞 F)⁰ F) := ha
  obtain ⟨u, hu, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp ha'
  refine ⟨u, hu, ?_, fun w ↦ ?_⟩
  · rintro rfl
    exact hnz (by simp)
  · simpa using hw w

theorem smallIdealElementSpec : SmallIdealElementSpec := by
  intro d F _ _ hd U hU
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hN : (0 : ℝ) < Ideal.absNorm U := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hU)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  have hs : (d : ℝ) + 1 + Real.log |(discr F : ℝ)| ≤ discLogBound F d := by
    unfold discLogBound discLogScale
    push_cast
    have hk : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg hL hk]
  have hExpBound : (2 : ℝ) ^ d * √|(discr F : ℝ)| < Real.exp (discLogBound F d) := by
    have h1 : √|(discr F : ℝ)| ≤ |(discr F : ℝ)| := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have h2 : (2 : ℝ) ^ d ≤ Real.exp d := by
      have := Real.exp_nat_mul 1 d
      rw [mul_one] at this
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) he.le d
    calc (2 : ℝ) ^ d * √|(discr F : ℝ)| ≤ Real.exp d * |(discr F : ℝ)| :=
          mul_le_mul h2 h1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ < Real.exp d * |(discr F : ℝ)| * Real.exp 1 :=
          lt_mul_of_one_lt_right (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
      _ = Real.exp ((d : ℝ) + 1 + Real.log |(discr F : ℝ)|) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
          ring
      _ ≤ Real.exp (discLogBound F d) := Real.exp_le_exp.mpr hs
  have hB0 : 0 ≤ Real.exp (discLogBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d) := by positivity
  have hPowEq : (Real.exp (discLogBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)) ^ d =
      Real.exp (discLogBound F d) ^ d * Ideal.absNorm U := by
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hN.le (by omega)]
  have hSelfPow : Real.exp (discLogBound F d) ≤ Real.exp (discLogBound F d) ^ d :=
    le_self_pow₀ (Real.one_le_exp (by linarith)) (by omega)
  obtain ⟨u, hu, hu0, hlt⟩ := exists_ne_zero_mem_ideal_infinitePlace_lt U hU
    (Real.toNNReal (Real.exp (discLogBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d))) (by
      rw [Real.coe_toNNReal _ hB0, hd, hPowEq]
      calc (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ d
            = ((2 : ℝ) ^ d * √|(discr F : ℝ)|) * Ideal.absNorm U := by ring
        _ < Real.exp (discLogBound F d) * Ideal.absNorm U := mul_lt_mul_of_pos_right hExpBound hN
        _ ≤ Real.exp (discLogBound F d) ^ d * Ideal.absNorm U := mul_le_mul_of_nonneg_right hSelfPow hN.le)
  refine ⟨u, hu, hu0, fun w ↦ ?_⟩
  have h := hlt w
  rw [Real.coe_toNNReal _ hB0] at h
  exact h.le

/-! ## Integer Approximation at Infinite Places (`P.M46933`) -/

-- Project 11 · P.M46933 · lines 9–193
theorem minkowskiBound_one_le (F : Type) [Field F] [NumberField F] :
    minkowskiBound F ↑1 ≤
      ((NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ Module.finrank ℚ F : ℝ≥0) : ℝ≥0∞) := by
  have hK : |discr F| ≤ (((discr F).natAbs : ℕ) : ℤ) := by simp
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank,
    volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show (NNReal.sqrt ((discr F).natAbs : ℝ≥0) : ℝ≥0∞) =
      (1 : ℝ≥0∞) * NNReal.sqrt ((discr F).natAbs : ℝ≥0) by rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rwa [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, ← Int.cast_abs,
      NNReal.coe_natCast, ← Int.cast_natCast, Int.cast_le]

theorem exists_primitive_element_infinitePlace_le (F : Type) [Field F] [NumberField F] :
    ∃ a : 𝓞 F, IntermediateField.adjoin ℚ {(a : F)} = ⊤ ∧ ∀ w : InfinitePlace F,
      w (a : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ Module.finrank ℚ F + 2 := by
  set B : ℝ≥0 := NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ Module.finrank ℚ F + 1 with hB
  have hlt : minkowskiBound F ↑1 < (B : ℝ≥0∞) := by
    refine (minkowskiBound_one_le F).trans_lt ?_
    rw [hB, ENNReal.coe_lt_coe]
    exact lt_add_one _
  have hBReal : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ Module.finrank ℚ F + 1 := by
    rw [hB, NNReal.coe_add, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_pow, NNReal.coe_natCast,
      Nat.cast_natAbs, Int.cast_abs, NNReal.coe_one, NNReal.coe_ofNat]
  have hB1 : (1 : ℝ) ≤ B := by
    rw [hBReal]
    have : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ Module.finrank ℚ F := by positivity
    linarith
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨a, ha, hle⟩ := exists_primitive_element_lt_of_isReal F hw₀ (B := B)
      (hlt.trans_le (by
        calc (B : ℝ≥0∞) = 1 * B := by rw [one_mul]
          _ ≤ convexBodyLTFactor F * B := by gcongr; exact_mod_cast one_le_convexBodyLTFactor F))
    refine ⟨a, ha, fun w => ?_⟩
    have h1 := (hle w).le
    rw [NNReal.coe_max, NNReal.coe_one, max_eq_left hB1, hBReal] at h1
    linarith
  · obtain ⟨a, ha, hle⟩ := exists_primitive_element_lt_of_isComplex F hw₀ (B := B)
      (hlt.trans_le (by
        calc (B : ℝ≥0∞) = 1 * B := by rw [one_mul]
          _ ≤ convexBodyLT'Factor F * B := by gcongr; exact_mod_cast one_le_convexBodyLT'Factor F))
    refine ⟨a, ha, fun w => ?_⟩
    have h1 := (hle w).le
    have hs : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ 1 + B := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith [hBReal]

theorem exists_ringInt_mixedEmbedding_dist_le (F : Type) [Field F] [NumberField F] (a : 𝓞 F)
    (ha : IntermediateField.adjoin ℚ {(a : F)} = ⊤) (H : ℝ) (hH : 1 ≤ H)
    (haH : ∀ w : InfinitePlace F, w (a : F) ≤ H) (y : mixedSpace F) :
    ∃ θ : 𝓞 F, ‖y - mixedEmbedding F (θ : F)‖ ≤ Module.finrank ℚ F * H ^ (Module.finrank ℚ F - 1) := by
  set n := (minpoly ℚ (a : F)).natDegree with hn
  have hnd : n = Module.finrank ℚ F := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (a : F)).1 ha
  set v : Fin n → mixedSpace F := fun i => mixedEmbedding F ((a : F) ^ (i : ℕ)) with hv
  have hLinInd := linearIndependent_pow (K := ℚ) (a : F)
  have hCardN : Fintype.card (Fin n) = Module.finrank ℚ F := by simp [hnd]
  have hSpanQ := hLinInd.span_eq_top_of_card_eq_finrank' hCardN
  let bQ : Basis (Fin n) ℚ F := Basis.mk hLinInd hSpanQ.ge
  have hmem : ∀ f : F, mixedEmbedding F f ∈ Submodule.span ℝ (Set.range v) := by
    intro f
    rw [← bQ.sum_repr f, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
    simp [bQ, hv, Basis.mk_apply]
  have hSpanTop : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← (latticeBasis F).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [latticeBasis_apply]
    exact hmem _
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (mixedSpace F) := by
    rw [Fintype.card_fin, mixedEmbedding.finrank, hnd]
  let b : Basis (Fin n) ℝ (mixedSpace F) :=
    Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hSpanTop hcard) hSpanTop
  have hb : ∀ i, b i = v i := by
    intro i; simp [b, Basis.mk_apply]
  refine ⟨∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ), ?_⟩
  have hθ : mixedEmbedding F ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
      ∑ i, (⌊b.repr y i⌋ : ℝ) • v i := by
    have hc : ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
        ∑ i, ⌊b.repr y i⌋ • (a : F) ^ (i : ℕ) := by
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul, map_pow]
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]
  have hdiff : y - mixedEmbedding F ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
      ∑ i, Int.fract (b.repr y i) • v i := by
    rw [hθ]
    calc y - ∑ i, (⌊b.repr y i⌋ : ℝ) • v i
        = ∑ i, b.repr y i • b i - ∑ i, (⌊b.repr y i⌋ : ℝ) • v i := by rw [b.sum_repr y]
      _ = ∑ i, Int.fract (b.repr y i) • v i := by
        simp_rw [hb, ← Finset.sum_sub_distrib, ← sub_smul, Int.self_sub_floor]
  rw [hdiff]
  have hvNorm : ∀ i : Fin n, ‖v i‖ ≤ H ^ (Module.finrank ℚ F - 1) := by
    intro i
    rw [hv, norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun w _ => ?_
    rw [normAtPlace_apply, map_pow]
    calc w (a : F) ^ (i : ℕ) ≤ H ^ (i : ℕ) := pow_le_pow_left₀ (apply_nonneg _ _) (haH w) _
      _ ≤ H ^ (Module.finrank ℚ F - 1) := pow_le_pow_right₀ hH (by have := i.isLt; omega)
  calc ‖∑ i, Int.fract (b.repr y i) • v i‖ ≤ ∑ i, ‖Int.fract (b.repr y i) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, H ^ (Module.finrank ℚ F - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
        calc Int.fract (b.repr y i) * ‖v i‖ ≤ 1 * ‖v i‖ :=
              mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
          _ ≤ H ^ (Module.finrank ℚ F - 1) := by rw [one_mul]; exact hvNorm i
    _ = Module.finrank ℚ F * H ^ (Module.finrank ℚ F - 1) := by simp [hnd]

theorem finrank_mul_primitiveBound_pow_le_exp (F : Type) [Field F] [NumberField F] :
    (Module.finrank ℚ F : ℝ) * (Real.sqrt |(discr F : ℝ)| * 2 ^ Module.finrank ℚ F + 2) ^
        (Module.finrank ℚ F - 1) ≤
      Real.exp (discLogBound F (Module.finrank ℚ F)) := by
  set d := Module.finrank ℚ F with hd
  have hd1 : 1 ≤ d := Module.finrank_pos
  set N : ℝ := |(discr F : ℝ)| with hN
  have hN1 : 1 ≤ N := by
    have h0 : (discr F : ℤ) ≠ 0 := discr_ne_zero F
    rw [hN, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  set E : ℝ := Real.exp 1 * N with hE
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hE2 : 2 ≤ E := by rw [hE]; nlinarith
  have hE1 : 1 ≤ E := by linarith
  have hExpEq : Real.exp (discLogBound F d) = E ^ discLogScale d := by
    have hNPos : (0 : ℝ) < N := by linarith
    simp only [discLogBound, Real.exp_nat_mul, Real.exp_add, ← hN, Real.exp_log hNPos, hE]
  rw [hExpEq]
  have hsq : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hPowE : (2 : ℝ) ^ d ≤ E ^ d := pow_le_pow_left₀ (by norm_num) hE2 d
  have hH : Real.sqrt N * 2 ^ d + 2 ≤ E ^ (d + 2) := by
    have h2 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1
    have hNE : N ≤ E := by rw [hE]; nlinarith
    have hs0 := Real.sqrt_nonneg N
    calc Real.sqrt N * 2 ^ d + 2 ≤ N * 2 ^ d + N * 2 ^ d := by nlinarith
      _ = 2 * (N * 2 ^ d) := by ring
      _ ≤ E * (E * E ^ d) := by
          apply mul_le_mul hE2 _ (by positivity) (by linarith)
          exact mul_le_mul hNE hPowE (by positivity) (by linarith)
      _ = E ^ (d + 2) := by ring
  have hdLePow : (d : ℝ) ≤ E ^ d := by
    have : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hExpLeScale : d + (d + 2) * (d - 1) ≤ discLogScale d := by
    unfold discLogScale
    calc d + (d + 2) * (d - 1) ≤ d + (d + 2) * d := by gcongr; exact Nat.sub_le d 1
      _ ≤ 16 * (d + 1) ^ 2 := by nlinarith
  calc (d : ℝ) * (Real.sqrt N * 2 ^ d + 2) ^ (d - 1) ≤ E ^ d * (E ^ (d + 2)) ^ (d - 1) :=
        mul_le_mul hdLePow (pow_le_pow_left₀ (by positivity) hH _) (by positivity) (by positivity)
    _ = E ^ (d + (d + 2) * (d - 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ E ^ discLogScale d := pow_le_pow_right₀ hE1 hExpLeScale

theorem integerApproxRealPlacesSpec : IntegerApproxRealPlacesSpec := by
  intro d F _ _ hd x hx
  subst hd
  obtain ⟨a, ha, haH⟩ := exists_primitive_element_infinitePlace_le F
  have hH1 : (1 : ℝ) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ Module.finrank ℚ F + 2 := by
    have := Real.sqrt_nonneg |(discr F : ℝ)|
    have : (0 : ℝ) ≤ 2 ^ Module.finrank ℚ F := by positivity
    nlinarith
  let y : mixedSpace F := (fun w => x w.1, fun w => (x w.1 : ℂ))
  obtain ⟨θ, hθ⟩ := exists_ringInt_mixedEmbedding_dist_le F a ha _ hH1 haH y
  refine ⟨θ, fun w => ?_⟩
  have key : |w (θ : F) - x w| ≤ ‖y - mixedEmbedding F (θ : F)‖ := by
    rcases w.isReal_or_isComplex with hw | hw
    · have h1 : ‖(y - mixedEmbedding F (θ : F)).1 ⟨w, hw⟩‖ ≤ ‖y - mixedEmbedding F (θ : F)‖ :=
        (norm_le_pi_norm _ _).trans (norm_fst_le _)
      have h2 : (y - mixedEmbedding F (θ : F)).1 ⟨w, hw⟩ = x w - embedding_of_isReal hw (θ : F) := by
        simp [y]
      rw [h2] at h1
      rw [← norm_embedding_of_isReal hw, ← abs_of_nonneg (hx w), ← Real.norm_eq_abs (x w)]
      exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans h1)
    · have h1 : ‖(y - mixedEmbedding F (θ : F)).2 ⟨w, hw⟩‖ ≤ ‖y - mixedEmbedding F (θ : F)‖ :=
        (norm_le_pi_norm _ _).trans (norm_snd_le _)
      have h2 : (y - mixedEmbedding F (θ : F)).2 ⟨w, hw⟩ = (x w : ℂ) - w.embedding (θ : F) := by
        simp [y]
      rw [h2] at h1
      have h3 : ‖(x w : ℂ)‖ = x w := by rw [Complex.norm_real, Real.norm_of_nonneg (hx w)]
      rw [← norm_embedding_eq w, ← h3]
      exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans h1)
  exact key.trans (hθ.trans (finrank_mul_primitiveBound_pow_le_exp F))

/-! ## Multi-Unit Solution Component Bounds and Cutoffs (`P.M78830`) -/

-- Project 11 · P.M78830 · lines 10–10
def infinitePlaceWeightShift {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ :=
  frameSeriesShift N q t * ∑ i, c i + N * frameOverheadParam N q

section MultiUnitComponents

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M78830 · lines 15–72
structure MultiUnitArchimedeanData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (fI : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ)
    (J : ℝ) (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  yHeight : ∀ b i, ringIntLogHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  epsHeight : ∀ ρ, ringIntLogHouse (ε ρ) ≤ (2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * J
  thetaHeight : ringIntLogHouse θ ≤ 2 * frameHeightScale N q d t * J
  epsFormHeight : ∀ w i b, ringIntLogHouse (ε (num w) * ∑ j, B (fI w) i j * y b j) ≤
    (2 * frameHeightScale N q d t + c w i + 1 / (2 * frameScaleExponent N q d t)) * J
  epsThetaHeight : ∀ w, ringIntLogHouse (ε (num w) * θ) ≤
    (3 * frameHeightScale N q d t - infinitePlaceWeightShift q t (c w) +
      1 / (2 * frameScaleExponent N q d t)) * J
  prodHeight : ringIntLogHouse ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) ≤
    ((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
      2 * frameHeightScale N q d t) * J
  prodNeZero : (∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ ≠ 0
  normLower : ((d : ℝ) * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + frameHeightScale N q d t) -
      frameSeriesShift N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * frameOverheadParam N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) : ℝ)|

structure MultiUnitFinitePlaceData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F)
    (y' : UnitExponentIndex N q (frameMaxExponent N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F) (M : ℤ) : Prop where
  mNeZero : M ≠ 0
  mHeight : integerLogHeight M ≤ o
  uNeZero : ∀ g, u g ≠ 0
  scaledFormEq : ∀ g i b,
    (M : 𝓞 F) ^ frameMaxExponent N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  bezoutEq : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ frameUnitPower N q t g' =
    (M : 𝓞 F) ^ frameTotalShiftBound N q t
  uHeight : ∀ g, ringIntLogHouse (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  yPrimeHeight : ∀ x, ringIntLogHouse (y' x) ≤ frameLargeWeightBound N q d t * J
  coeffHeight : ∀ g, ringIntLogHouse (A g) ≤ frameLargeWeightBound N q d t * J
  normSumLower : frameSeriesShift N q t * finitePlaceExcessSum T a -
      frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * frameOverheadParam N q * J ≤
    ∑ g, (frameUnitPower N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure MultiUnitMinorData (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N)
    (s : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  jNe : j₁ ≠ j₂
  shiftLe : s ≤ d
  m0NeZero : M₀ ≠ 0
  m0Height : integerLogHeight M₀ ≤ o
  firstMinorEq : (M₀ : 𝓞 F) * signedMaximalMinor y j₁ = g * a
  combMinorEq : (M₀ : 𝓞 F) * (signedMaximalMinor y j₂ + (s : 𝓞 F) * signedMaximalMinor y j₁) = g * cc
  bezoutEq : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  gNeZero : g ≠ 0
  ccNeZero : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  aHeight : ringIntLogHouse a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  ccHeight : ringIntLogHouse cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  gHeight : ringIntLogHouse g ≤ N * J
  s0Height : ringIntLogHouse s₀ ≤ frameLargeWeightBound N q d t * J
  t0Height : ringIntLogHouse t₀ ≤ frameLargeWeightBound N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|

end MultiUnitComponents

-- Project 11 · P.M78830 · lines 75–154
def MultiUnitArchimedeanExistence (cI : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (fI : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (cI N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F),
      MultiUnitArchimedeanData N q d t B fI y c J num ε θ

def MultiUnitFinitePlaceExistence (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (fF : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, evalIntegralForm B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finitePlaceTotalSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, ringIntLogHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    ∃ (u' : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F)
      (y' : UnitExponentIndex N q (frameMaxExponent N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F) (M : ℤ),
      MultiUnitFinitePlaceData N q d t B T a y ((cN N q d t u : ℝ) * integralMatrixOverhead B) J u' y' A M

def MultiUnitMinorExistence (cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, ringIntLogHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cM N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (j₁ j₂ : Fin N) (s : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      MultiUnitMinorData N q d t u y ((cM N q d t u : ℝ) * integralMatrixOverhead B) J j₁ j₂ s M₀ a cc g s₀ t₀ h'

def MultiUnitStageZeroSlackSpec : Prop :=
  ∀ (N q d t u : ℕ) (S E xI xF x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + frameHeightScale N q d t) -
        frameSeriesShift N q t * S - d * N * frameOverheadParam N q - d) * J ≤ xI →
    frameSeriesShift N q t * E - frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) -
        6 * d * N * frameOverheadParam N q * J ≤ xF →
    xI + xF ≤ x →
    0 ≤ frameStageTargetWeight N q d t u 0 0 ∧
    frameStageTargetWeight N q d t u 0 0 + 1 / (framePrimeCutoff N q d t u : ℝ) ≤
      frameStageExponent N q d t u 0 * (x / J)

def MultiUnitHigherStageSlackSpec : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' →
    h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ frameStageTargetWeight N q d t u h' j ∧
      frameStageTargetWeight N q d t u h' j + 1 / (framePrimeCutoff N q d t u : ℝ) ≤
        frameStageExponent N q d t u j * (x / J)

def multiUnitWitnessCutoff (cI cN cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (frameTotalShiftBound N q t + frameMaxExponent N t + frameScaleExponent N q d t * d + d + 4) *
    (cI N q d t u + cN N q d t u + cM N q d t u + 1)

def MultiUnitWitnessAssemblySpec : Prop :=
  ∀ cI cN cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    MultiUnitArchimedeanExistence cI → MultiUnitFinitePlaceExistence cN → MultiUnitMinorExistence cM →
    MultiUnitStageZeroSlackSpec → MultiUnitHigherStageSlackSpec → NormAndPlaceLowerBoundsSpec →
    MultiUnitWitnessExistence (multiUnitWitnessCutoff cI cN cM)

def minorAuxOverhead (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def multiUnitArchimedeanCutoff (N q d t _u : ℕ) : ℕ :=
  8 * (N + 1) * (frameScaleExponent N q d t + 1) * minorAuxOverhead N d

def multiUnitFinitePlaceCutoff (N q d t _u : ℕ) : ℕ :=
  discLogScale d * (2 + frameUnitIndexCard N q t * d +
    (d + 2) * frameTotalShiftBound N q t * frameUnitIndexCard N q t +
    frameTotalShiftBound N q t * frameUnitIndexCard N q t * d +
    frameUnitIndexCard N q t + frameMaxExponent N t * frameUnitIndexCard N q t * d +
    frameMaxExponent N t * d) + N + 1

def minorCutoff (N _q d _t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

/-! ## Single-Unit Solution Component Bounds and Cutoffs (`P.M04381`) -/

section UnitFormComponents

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M04381 · lines 12–69
structure UnitFormArchimedeanData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (fI : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ)
    (J : ℝ) (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  yHeight : ∀ b i, ringIntLogHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  epsHeight : ∀ ρ, ringIntLogHouse (ε ρ) ≤ (2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * J
  thetaHeight : ringIntLogHouse θ ≤ 2 * frameHeightScale N q d t * J
  epsFormHeight : ∀ w i b, ringIntLogHouse (ε (num w) * ∑ j, B (fI w) i j * y b j) ≤
    (2 * frameHeightScale N q d t + c w i + 1 / (2 * auxScaleExponent N q d t)) * J
  epsThetaHeight : ∀ w, ringIntLogHouse (ε (num w) * θ) ≤
    (3 * frameHeightScale N q d t - infinitePlaceWeightShift q t (c w) +
      1 / (2 * auxScaleExponent N q d t)) * J
  prodHeight : ringIntLogHouse ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) ≤
    ((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
      2 * frameHeightScale N q d t) * J
  prodNeZero : (∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ ≠ 0
  normLower : ((d : ℝ) * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + frameHeightScale N q d t) -
      frameSeriesShift N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * frameOverheadParam N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) : ℝ)|

structure UnitFormFinitePlaceData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F) (M : ℤ) : Prop where
  mNeZero : M ≠ 0
  mHeight : integerLogHeight M ≤ o
  uNeZero : ∀ g, u g ≠ 0
  scaledFormEq : ∀ f i b,
    (M : 𝓞 F) ^ auxPowerParam N q t * ∑ j, B f i j * y b j = u (f, i) ^ auxPowerParam N q t * y' (f, i, b)
  bezoutEq : ∑ f, A f * ∏ f' ∈ Finset.univ.erase f, ∏ i, u (f', i) ^ auxUnitPower N q t =
    (M : 𝓞 F) ^ auxTotalShiftBound N q t
  uHeight : ∀ g, ringIntLogHouse (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  yPrimeHeight : ∀ x, ringIntLogHouse (y' x) ≤ auxLargeWeightBound N q d t * J
  coeffHeight : ∀ g, ringIntLogHouse (A g) ≤ auxLargeWeightBound N q d t * J
  normSumLower : frameSeriesShift N q t * finitePlaceExcessSum T a -
      frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * frameOverheadParam N q * J ≤
    ∑ g, (auxUnitPower N q t : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure UnitFormMinorData (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N)
    (s : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  jNe : j₁ ≠ j₂
  shiftLe : s ≤ d
  m0NeZero : M₀ ≠ 0
  m0Height : integerLogHeight M₀ ≤ o
  firstMinorEq : (M₀ : 𝓞 F) * signedMaximalMinor y j₁ = g * a
  combMinorEq : (M₀ : 𝓞 F) * (signedMaximalMinor y j₂ + (s : 𝓞 F) * signedMaximalMinor y j₁) = g * cc
  bezoutEq : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  gNeZero : g ≠ 0
  ccNeZero : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  aHeight : ringIntLogHouse a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  ccHeight : ringIntLogHouse cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  gHeight : ringIntLogHouse g ≤ N * J
  s0Height : ringIntLogHouse s₀ ≤ auxLargeWeightBound N q d t * J
  t0Height : ringIntLogHouse t₀ ≤ auxLargeWeightBound N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|

end UnitFormComponents

-- Project 11 · P.M04381 · lines 72–145
def UnitFormArchimedeanExistence (cI : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (fI : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (cI N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F),
      UnitFormArchimedeanData N q d t B fI y c J num ε θ

def UnitFormFinitePlaceExistence (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (fF : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, evalIntegralForm B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finitePlaceTotalSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, ringIntLogHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    (auxVolumeCutoff N q t : ℝ) * Real.log (placeNormProduct T) ≤ J →
    ∃ (u' : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F) (M : ℤ),
      UnitFormFinitePlaceData N q d t B T a y ((cN N q d t u : ℝ) * integralMatrixOverhead B) J u' y' A M

def UnitFormMinorExistence (cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, ringIntLogHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cM N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (j₁ j₂ : Fin N) (s : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      UnitFormMinorData N q d t u y ((cM N q d t u : ℝ) * integralMatrixOverhead B) J j₁ j₂ s M₀ a cc g s₀ t₀ h'

def UnitFormStageZeroSlackSpec : Prop :=
  ∀ (N q d t u : ℕ) (S E xI xF x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + frameHeightScale N q d t) -
        frameSeriesShift N q t * S - d * N * frameOverheadParam N q - d) * J ≤ xI →
    frameSeriesShift N q t * E - frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) -
        6 * d * N * frameOverheadParam N q * J ≤ xF →
    xI + xF ≤ x →
    0 ≤ auxStageTargetWeight N q d t u 0 0 ∧
    auxStageTargetWeight N q d t u 0 0 + 1 / (auxPrimeCutoff N q d t u : ℝ) ≤
      auxStageExponent N q d t u 0 * (x / J)

def UnitFormHigherStageSlackSpec : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' →
    h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ auxStageTargetWeight N q d t u h' j ∧
      auxStageTargetWeight N q d t u h' j + 1 / (auxPrimeCutoff N q d t u : ℝ) ≤
        auxStageExponent N q d t u j * (x / J)

def unitFormWitnessCutoff (cI cN cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (auxTotalShiftBound N q t + auxPowerParam N q t + auxScaleExponent N q d t * d + d + 4) *
    (cI N q d t u + cN N q d t u + cM N q d t u + 1)

def UnitFormWitnessAssemblySpec : Prop :=
  ∀ cI cN cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    UnitFormArchimedeanExistence cI → UnitFormFinitePlaceExistence cN → UnitFormMinorExistence cM →
    UnitFormStageZeroSlackSpec → UnitFormHigherStageSlackSpec → NormAndPlaceLowerBoundsSpec →
    UnitFormWitnessExistence (unitFormWitnessCutoff cI cN cM)

def unitFormArchimedeanCutoff (N q d t _u : ℕ) : ℕ :=
  8 * (N + 1) * (auxScaleExponent N q d t + 1) * minorAuxOverhead N d

def unitFormFinitePlaceCutoff (N q d t _u : ℕ) : ℕ :=
  discLogScale d * (2 + auxUnitIndexCard N q t * d +
    (d + 2) * auxTotalShiftBound N q t * auxUnitIndexCard N q t +
    auxTotalShiftBound N q t * auxUnitIndexCard N q t * d +
    auxUnitIndexCard N q t + auxPowerParam N q t * auxUnitIndexCard N q t * d +
    auxPowerParam N q t * d) + N + 1

/-! ## Polynomial Coefficient House Bounds (`P.M52899`) -/

section HouseBounds

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M52899 · lines 11–55
theorem house_ringInt_nonneg (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem house_ringInt_zero : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem house_ringInt_one_le : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem house_ringInt_add_le (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem house_ringInt_mul_le (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_ringInt_neg (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem house_intCast_le (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem house_natCast_le (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := house_intCast_le (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly

variable {σ : Type}

-- Project 11 · P.M52899 · lines 60–183
def polyHouseNorm (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem polyHouseNorm_nonneg (p : MvPolynomial σ (𝓞 F)) : 0 ≤ polyHouseNorm p :=
  Finset.sum_nonneg fun _ _ => house_ringInt_nonneg _

theorem polyHouseNorm_eq_sum_subset (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    polyHouseNorm p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold polyHouseNorm
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, house_ringInt_zero]

theorem house_coeff_le_polyHouseNorm (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ polyHouseNorm p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => house_ringInt_nonneg _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, house_ringInt_zero]
    exact polyHouseNorm_nonneg p

theorem polyHouseNorm_zero : polyHouseNorm (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [polyHouseNorm]

theorem polyHouseNorm_monomial (m : σ →₀ ℕ) (c : 𝓞 F) :
    polyHouseNorm (MvPolynomial.monomial m c) = house (c : F) := by
  classical
  rw [polyHouseNorm_eq_sum_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left]
  rfl

theorem polyHouseNorm_C (c : 𝓞 F) : polyHouseNorm (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, polyHouseNorm_monomial]

theorem polyHouseNorm_one_le : polyHouseNorm (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, polyHouseNorm_C]
  exact house_ringInt_one_le

theorem polyHouseNorm_X_le (v : σ) : polyHouseNorm (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, polyHouseNorm_monomial]
  exact house_ringInt_one_le

theorem polyHouseNorm_add_le (p q : MvPolynomial σ (𝓞 F)) :
    polyHouseNorm (p + q) ≤ polyHouseNorm p + polyHouseNorm q := by
  classical
  rw [polyHouseNorm_eq_sum_subset (p + q) MvPolynomial.support_add,
    polyHouseNorm_eq_sum_subset p Finset.subset_union_left,
    polyHouseNorm_eq_sum_subset q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [AddMonoidAlgebra.coeff_add]; exact house_ringInt_add_le _ _

theorem polyHouseNorm_neg (p : MvPolynomial σ (𝓞 F)) : polyHouseNorm (-p) = polyHouseNorm p := by
  unfold polyHouseNorm
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, house_ringInt_neg]

theorem polyHouseNorm_sub_le (p q : MvPolynomial σ (𝓞 F)) :
    polyHouseNorm (p - q) ≤ polyHouseNorm p + polyHouseNorm q := by
  rw [sub_eq_add_neg, ← polyHouseNorm_neg q]
  exact polyHouseNorm_add_le _ _

theorem polyHouseNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    polyHouseNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyHouseNorm (f i) :=
  Finset.le_sum_of_subadditive polyHouseNorm polyHouseNorm_zero.le polyHouseNorm_add_le s f

theorem polyHouseNorm_mul_le (p q : MvPolynomial σ (𝓞 F)) :
    polyHouseNorm (p * q) ≤ polyHouseNorm p * polyHouseNorm q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [e]
  calc polyHouseNorm (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, polyHouseNorm (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        polyHouseNorm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F) : F) := by
        refine Finset.sum_le_sum fun a _ => (polyHouseNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [polyHouseNorm_monomial]
        exact house_ringInt_mul_le _ _
    _ = polyHouseNorm p * polyHouseNorm q := by
        unfold polyHouseNorm
        rw [Finset.sum_mul_sum]

theorem polyHouseNorm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    polyHouseNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyHouseNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyHouseNorm_one_le
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyHouseNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (polyHouseNorm_nonneg _))

theorem polyHouseNorm_pow_le (p : MvPolynomial σ (𝓞 F)) (n : ℕ) :
    polyHouseNorm (p ^ n) ≤ polyHouseNorm p ^ n := by
  induction n with
  | zero => simpa using polyHouseNorm_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyHouseNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (polyHouseNorm_nonneg _))

theorem polyHouseNorm_units_smul_le (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) :
    polyHouseNorm (u • p) ≤ polyHouseNorm p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, polyHouseNorm_neg])

theorem polyHouseNorm_det_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, polyHouseNorm (M i j) ≤ B) :
    polyHouseNorm M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc polyHouseNorm (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, polyHouseNorm (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := polyHouseNorm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (polyHouseNorm_units_smul_le _ _).trans ?_
        refine (polyHouseNorm_prod_le _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => polyHouseNorm_nonneg _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

-- Project 11 · P.M52899 · lines 187–271
theorem house_det_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := polyHouseNorm_det_le (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞 F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, polyHouseNorm_C]; exact hB i j)
  rwa [← RingHom.map_det, polyHouseNorm_C] at h

theorem ringIntLogHouse_nonneg (x : 𝓞 F) : 0 ≤ ringIntLogHouse x := Real.log_nonneg (le_max_left _ _)

theorem max_one_house_eq_exp_ringIntLogHouse (x : 𝓞 F) :
    max 1 (house (x : F)) = Real.exp (ringIntLogHouse x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem house_le_exp_ringIntLogHouse (x : 𝓞 F) : house (x : F) ≤ Real.exp (ringIntLogHouse x) :=
  (max_one_house_eq_exp_ringIntLogHouse x) ▸ le_max_right _ _

theorem ringIntLogHouse_le_of_house_le_exp (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp L) :
    ringIntLogHouse x ≤ L := by
  unfold ringIntLogHouse
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem ringIntLogHouse_zero : ringIntLogHouse (0 : 𝓞 F) = 0 := by
  unfold ringIntLogHouse
  rw [house_ringInt_zero, max_eq_left zero_le_one, Real.log_one]

theorem ringIntLogHouse_mul_le (x y : 𝓞 F) :
    ringIntLogHouse (x * y) ≤ ringIntLogHouse x + ringIntLogHouse y := by
  refine ringIntLogHouse_le_of_house_le_exp _ (add_nonneg (ringIntLogHouse_nonneg x) (ringIntLogHouse_nonneg y)) ?_
  rw [Real.exp_add]
  exact (house_ringInt_mul_le x y).trans (mul_le_mul (house_le_exp_ringIntLogHouse x) (house_le_exp_ringIntLogHouse y)
    (house_ringInt_nonneg y) (Real.exp_pos _).le)

theorem ringIntLogHouse_pow_le (x : 𝓞 F) (n : ℕ) :
    ringIntLogHouse (x ^ n) ≤ n * ringIntLogHouse x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact ringIntLogHouse_le_of_house_le_exp _ le_rfl (by rw [Real.exp_zero]; exact house_ringInt_one_le)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (ringIntLogHouse_mul_le _ _).trans (by linarith)

theorem ringIntLogHouse_prod_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    ringIntLogHouse (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ringIntLogHouse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact ringIntLogHouse_le_of_house_le_exp _ le_rfl (by rw [Real.exp_zero]; exact house_ringInt_one_le)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (ringIntLogHouse_mul_le _ _).trans (by linarith)

theorem integerLogHeight_nonneg (M : ℤ) : 0 ≤ integerLogHeight M := Real.log_nonneg (le_max_left _ _)

theorem max_one_abs_eq_exp_integerLogHeight (M : ℤ) :
    max 1 |(M : ℝ)| = Real.exp (integerLogHeight M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem log_abs_le_integerLogHeight (M : ℤ) : Real.log |(M : ℝ)| ≤ integerLogHeight M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using integerLogHeight_nonneg 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem integerLogHeight_mul_le (M M' : ℤ) :
    integerLogHeight (M * M') ≤ integerLogHeight M + integerLogHeight M' := by
  unfold integerLogHeight
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem integerLogHeight_prod_le {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    integerLogHeight (∏ i ∈ s, f i) ≤ ∑ i ∈ s, integerLogHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integerLogHeight]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (integerLogHeight_mul_le _ _).trans (by linarith)

theorem house_intCast_le_exp_integerLogHeight (M : ℤ) :
    house (((M : 𝓞 F) : F)) ≤ Real.exp (integerLogHeight M) :=
  (house_intCast_le M).trans ((le_max_right _ _).trans (max_one_abs_eq_exp_integerLogHeight M).le)

end HouseBounds

/-! ## Finite Place Grouping and Height Bounds (`P.M26910`) -/

section FinitePlaceGrouping

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M26910 · lines 15–99
theorem maximalIdeal_pow_dvd_span_of_finitePlace_le (v : FinitePlace F) (x : 𝓞 F) (n : ℕ)
    (h : v (x : F) ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹) :
    v.maximalIdeal.asIdeal ^ n ∣ Ideal.span {x} := by
  by_cases hx : x = 0
  · subst hx
    rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  · have he := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    have hN : (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) with hm
    have hpos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m := by positivity
    have hvx : v (x : F) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ := by
      field_simp
      linarith
    have hnm : n ≤ m := by
      by_contra hlt
      push Not at hlt
      have hlt' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹ <
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ :=
        inv_strictAnti₀ hpos (pow_lt_pow_right₀ hN hlt)
      linarith
    exact (pow_dvd_pow _ hnm).trans (pow_multiplicity_dvd _ _)

theorem mem_of_prod_maximalIdeal_pow_le (v : FinitePlace F) (s : Finset (FinitePlace F)) (k : FinitePlace F → ℕ)
    (h : ∏ v' ∈ s, v'.maximalIdeal.asIdeal ^ k v' ≤ v.maximalIdeal.asIdeal) : v ∈ s := by
  obtain ⟨v', hv', hle⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp h
  have hle' := Ideal.IsPrime.le_of_pow_le hle
  have heq : v'.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal :=
    v'.maximalIdeal.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle'
  have hvEq : v' = v := (FinitePlace.maximalIdeal_inj v' v).mp (IsDedekindDomain.HeightOneSpectrum.ext heq)
  exact hvEq ▸ hv'

theorem finitePlace_le_of_mul_mem_span (v : FinitePlace F) (z x W : 𝓞 F) (hz : z ∉ v.maximalIdeal.asIdeal)
    (h : z * x ∈ Ideal.span {W}) : v (x : F) ≤ v (W : F) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hz1 : v (z : F) = 1 := by
    have h1 := (FinitePlace.norm_eq_one_iff_notMem F v.maximalIdeal z).mpr hz
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hc1 : v (c : F) ≤ 1 := by
    have h1 := FinitePlace.norm_le_one F v.maximalIdeal c
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hcx : ((z : F) * (x : F)) = (c : F) * (W : F) := by exact_mod_cast hc.symm
  have hvEq := congrArg v hcx
  rw [map_mul, map_mul, hz1, one_mul] at hvEq
  rw [hvEq]
  exact mul_le_of_le_one_left (apply_nonneg v _) hc1

theorem nonempty_finitePlace : Nonempty (FinitePlace F) := by
  have hd : Module.finrank ℤ (𝓞 F) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos.ne'
  have h2 : ¬ IsUnit (2 : 𝓞 F) := by
    intro hu
    have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
    have e : Algebra.norm ℤ (2 : 𝓞 F) = 2 ^ Module.finrank ℤ (𝓞 F) := by
      simpa using Algebra.norm_algebraMap (S := 𝓞 F) (2 : ℤ)
    rw [e, isUnit_pow_iff hd, Int.isUnit_iff] at h
    omega
  have hSpanNe : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := fun h => h2 (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hSpanNe
  have hbot : P ≠ ⊥ := by
    intro hb
    have h2mem : (2 : 𝓞 F) ∈ P := hle (Ideal.mem_span_singleton_self _)
    rw [hb, Ideal.mem_bot] at h2mem
    exact two_ne_zero h2mem
  exact ⟨FinitePlace.mk ⟨P, hP.isPrime, hbot⟩⟩

theorem ringIntLogHouse_le_of_norm_le (x : 𝓞 F) (R : ℝ) (h1 : 1 ≤ R) (h : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤ R) :
    ringIntLogHouse x ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 ((canonicalEmbedding.norm_le_iff (x : F) R).mpr h))

end FinitePlaceGrouping

-- Project 11 · P.M26910 · lines 103–140
theorem nat_cast_mul_sub_sub_eq_max_zero (l n s : ℕ) :
    ((l * (n - 1) - s : ℕ) : ℝ) = max 0 ((l : ℝ) * ((n : ℝ) - 1) - s) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : l * (0 - 1) - s = 0 := by simp
    rw [e1]
    simp only [Nat.cast_zero]
    rw [max_eq_left (by nlinarith)]
  · have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rcases le_or_gt s (l * (n - 1)) with hle | hgt
    · have hsl' : (s : ℝ) ≤ (l : ℝ) * ((n : ℝ) - 1) := by rw [← h1]; exact_mod_cast hle
      rw [Nat.cast_sub hle, Nat.cast_mul, h1, max_eq_right (by linarith)]
    · have hsl' : (l : ℝ) * ((n : ℝ) - 1) < s := by rw [← h1]; exact_mod_cast hgt
      rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero, max_eq_left (by linarith)]

theorem frameUnitPower_le_frameTotalShiftBound (N q t : ℕ) (g : UnitExponentIndex N q (frameMaxExponent N t)) :
    frameUnitPower N q t g ≤ frameTotalShiftBound N q t := by
  have h1 : ∑ i, (g.2 i : ℕ) ≤ N * frameMaxExponent N t := by
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, frameMaxExponent N t :=
          Finset.sum_le_sum fun i _ => Fin.is_le (g.2 i)
      _ = N * frameMaxExponent N t := by simp
  unfold frameUnitPower frameTotalShiftBound
  calc frameSeriesShift N q t * ((∑ i, (g.2 i : ℕ)) - 1) - frameOverheadParam N q ≤
        frameSeriesShift N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ frameSeriesShift N q t * (N * frameMaxExponent N t) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h1)
    _ = frameSeriesShift N q t * N * frameMaxExponent N t := by ring

theorem card_unitExponentIndex_eq (N q t : ℕ) :
    Fintype.card (UnitExponentIndex N q (frameMaxExponent N t)) = frameUnitIndexCard N q t := by
  simp [UnitExponentIndex, frameUnitIndexCard, Fintype.card_prod, Fintype.card_fin]

theorem two_le_frameScaleFactor {N t : ℕ} (hN : 1 ≤ N) : 2 ≤ frameScaleFactor N t := by
  have h1 : 1 ≤ N * (N + 1) * (t + 1) := Nat.mul_pos (Nat.mul_pos hN (by omega)) (by omega)
  unfold frameScaleFactor
  calc 2 ≤ 24 * 1 := by norm_num
    _ ≤ 24 * (N * (N + 1) * (t + 1)) := Nat.mul_le_mul_left _ h1
    _ = 24 * N * (N + 1) * (t + 1) := by ring

section GroupingDefs

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M26910 · lines 144–153
def finitePlaceGroupIndex (N q t : ℕ) (hN : 1 ≤ N) (fF : FinitePlace F → Fin q)
    (a : FinitePlace F → Fin N → ℕ) (v : FinitePlace F) :
    UnitExponentIndex N q (frameMaxExponent N t) :=
  (fF v, fun i => ⟨scaledPlaceExp (frameScaleFactor N t) (a v) i,
    Nat.lt_succ_of_le ((placeRescalingSpec N (frameScaleFactor N t) (a v) (two_le_frameScaleFactor hN)).1 i)⟩)

def finitePlaceGroupIdeal (N q t : ℕ) (hN : 1 ≤ N) (T : Finset (FinitePlace F))
    (fF : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) : Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => finitePlaceGroupIndex N q t hN fF a v = g),
    v.maximalIdeal.asIdeal ^ placeScaleDivisor (frameScaleFactor N t) (a v)

end GroupingDefs

-- Project 11 · P.M26910 · lines 157–201
theorem frameLargeWeightBound_ineqs (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * frameTotalShiftBound N q t + 1 ≤ frameLargeWeightBound N q d t ∧
    3 + 6 * N * frameMaxExponent N t * d ≤ frameLargeWeightBound N q d t := by
  have hr : 1 ≤ frameMaxExponent N t := by
    unfold frameMaxExponent
    have := two_le_frameScaleFactor (N := N) (t := t) (by omega)
    nlinarith
  have hl : 1 ≤ frameSeriesShift N q t := by
    show 0 < _
    unfold frameSeriesShift
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold frameOverheadParam; omega))
      (by omega)
  have h4 : 4 ≤ frameUnitIndexCard N q t := by
    unfold frameUnitIndexCard
    have : 4 ≤ (frameMaxExponent N t + 1) ^ N := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
        _ ≤ (frameMaxExponent N t + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    nlinarith
  have hgs : frameTotalShiftBound N q t = frameSeriesShift N q t * N * frameMaxExponent N t := rfl
  have hw : frameTotalShiftBound N q t * frameUnitIndexCard N q t * (8 * d * N + 8) + 4 * N + 4 ≤
      frameLargeWeightBound N q d t := by
    unfold frameLargeWeightBound; omega
  constructor
  · have : 6 * N * (d + 2) * frameTotalShiftBound N q t ≤
        frameTotalShiftBound N q t * frameUnitIndexCard N q t * (8 * d * N + 8) := by
      have h1 : 6 * N * (d + 2) ≤ 4 * (8 * d * N + 8) := by nlinarith
      calc 6 * N * (d + 2) * frameTotalShiftBound N q t ≤
            4 * (8 * d * N + 8) * frameTotalShiftBound N q t := Nat.mul_le_mul_right _ h1
        _ ≤ frameUnitIndexCard N q t * (8 * d * N + 8) * frameTotalShiftBound N q t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
        _ = frameTotalShiftBound N q t * frameUnitIndexCard N q t * (8 * d * N + 8) := by ring
    omega
  · have hA : 6 * N * frameMaxExponent N t * d ≤ N * frameMaxExponent N t * (8 * d * N) := by
      have h0 : 6 * (N * frameMaxExponent N t * d) ≤ (8 * N) * (N * frameMaxExponent N t * d) :=
        Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * frameMaxExponent N t * d = 6 * (N * frameMaxExponent N t * d) := by ring
        _ ≤ (8 * N) * (N * frameMaxExponent N t * d) := h0
        _ = N * frameMaxExponent N t * (8 * d * N) := by ring
    have hB : 1 ≤ N * frameMaxExponent N t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ frameSeriesShift N q t * frameUnitIndexCard N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * frameMaxExponent N t * d ≤
        frameTotalShiftBound N q t * frameUnitIndexCard N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * frameMaxExponent N t * d ≤
            N * frameMaxExponent N t * (8 * d * N) + N * frameMaxExponent N t * 8 := by omega
        _ = N * frameMaxExponent N t * (8 * d * N + 8) := by ring
        _ ≤ (frameSeriesShift N q t * frameUnitIndexCard N q t) * (N * frameMaxExponent N t * (8 * d * N + 8)) :=
          Nat.le_mul_of_pos_left _ hln
        _ = frameTotalShiftBound N q t * frameUnitIndexCard N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

end EffectiveSubspaceReading
