import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.WittEmbeddingBridge
import MordellPlaneCurves.Arith.WittModelSpecs
import RationalAbc.Auxiliary.Basic
import RationalAbc.Certificates.Construction
import RationalAbc.Certificates.Family
import RationalAbc.Certificates.Lift
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing

/-!
# Number-Field Primitive Elements, Ideal Height Helpers, and ABC Basis Bounds

Reading edition of project 11 number-field basis, house, and log-height modules:
- `P.M34463` (lines 1–35): house bounds from complex embeddings and infinite places, embedding
  count, and norm product identities (`house_le_of_embeddings`, `house_le_of_infinitePlaces`,
  `infinitePlace_le_house`, `card_algHom_complex`, `one_le_abs_algebraNorm`,
  `prod_embeddings_norm_eq_abs_algebraNorm`).
- `P.M62845` (lines 1–94): small integral primitive element via Minkowski's bound, power basis
  construction, and discriminant bound (`exists_primitive_integral_element_house_le`,
  `powerBasis_of_adjoin_eq_top`, `exists_int_eq_powerBasis_discr`, `abs_powerBasis_discr_le`).
- `P.M68960` (lines 1–24), `P.M71087` (lines 22–28), `P.M48689` (lines 12–16),
  `P.M23309` (lines 29–34), & `P.M95527` (lines 1–106): log-norm (`logAbsNorm`), ideal log
  radical (`idealLogRadical`), quadratic map (`fourXDivSq`), number-field radical height
  (`nfRadicalHeight`), `NumberFieldAbcBound`, and number-field ABC parameters and specs
  (`logHouseInt`, `discrLogParam`, `AbcNfPointSpec`, `AbcNfReductionSpec`,
  `AbcNfOfEliminationSpec`).
- `P.M70007` (lines 1–86): elementary height transformation identities and `4X / (1 + X)^2`
  bounds (`absoluteLogHeight_arith_identities`, `absoluteLogHeight_fourXDivSq_bounds`).
- `P.M17749` (lines 1–109): height-norm-ideal identity
  (`finrank_mul_absoluteLogHeight_add_log_absNorm_span`).
- `P.M64882` (lines 1–148): log-house (`logHouseInt`), log-norm (`logAbsNorm`), and integer
  log-height (`integerLogHeight`) arithmetic inequalities.
- `P.M82500` (lines 1–82) & `P.M41860` (lines 1–100): Minkowski ideal element lemma and
  bounded-height integral fraction representation (`exists_ne_zero_mem_ideal_infinitePlace_le`,
  `exists_coprime_int_rep_of_infinitePlaces_le_exp`).
- `P.M93981` (lines 1–100): monotonicity of `NumberFieldAbcBound`, parameter bounds, and
  norm/height inequalities (`NumberFieldAbcBound.mono`, `integerLogHeight_mul_le`,
  `integerLogHeight_algebraNorm_le`, `logHouseInt_intCast_le_two`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules (`P.M35372`, `P.M38393`, `P.M42691`, `P.M21353`, `P.M10611`) and `IntegralClearing` can
import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Module MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

/-! ### House, Embeddings, and Norm Identities (`P.M34463`) -/

-- Project 11 · P.M34463 · lines 10–35
section EmbeddingsAndHouse

variable {F : Type} [Field F] [NumberField F]

/-- Upper bound on `house x` from bounds on all complex embeddings `φ : F →+* ℂ`. (`w355204`) -/
theorem house_le_of_embeddings (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

/-- Upper bound on `house x` from bounds on all infinite places `w : InfinitePlace F`. (`w549901`) -/
theorem house_le_of_infinitePlaces (x : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B :=
  house_le_of_embeddings x hB fun φ => by
    simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

/-- Every infinite place evaluation `w x` is at most `house x`. (`w541291`) -/
theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x :=
  w.norm_embedding_eq x ▸ norm_embedding_le_house x w.embedding

/-- Number of `ℚ`-algebra embeddings `F →ₐ[ℚ] ℂ` equals `finrank ℚ F`. (`w497620`) -/
theorem card_algHom_complex : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F :=
  AlgHom.card ℚ F ℂ

/-- A nonzero algebraic integer `x : 𝓞 F` has `1 ≤ |(Algebra.norm ℤ x : ℝ)|`. (`w239066`) -/
theorem one_le_abs_algebraNorm {x : 𝓞 F} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
  mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

/-- Product of `‖σ x‖` over all embeddings `σ : F →ₐ[ℚ] ℂ` equals `|(Algebra.norm ℤ x : ℝ)|`.
(`w607883`) -/
theorem prod_embeddings_norm_eq_abs_algebraNorm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), ← Algebra.coe_norm_int x]
  simp

end EmbeddingsAndHouse

/-! ### Small Integral Primitive Element and Power-Basis Discriminant (`P.M62845`) -/

-- Project 11 · P.M62845 · lines 14–93
section PrimitiveElementDiscr

-- w548307
private theorem minkowskiBound_one_le (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound,
    mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  exact mul_le_of_le_one_left (by simp) (pow_le_one₀ (by simp) (by simp))

/-- Existence of a primitive algebraic integer `θ : 𝓞 F` with
`house θ ≤ √|discr F| * 2 ^ [F : ℚ] + 2`. (`w989880`) -/
theorem exists_primitive_integral_element_house_le (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1
  have hB : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp [B, Int.norm_eq_abs]
  have hlt : mixedEmbedding.minkowskiBound F 1 < B :=
    (minkowskiBound_one_le F).trans_lt (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨θ, hθ, hw⟩ : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) < B + 1 := by
    rcases w₀.isReal_or_isComplex with h | h
    · obtain ⟨θ, hθ, hw⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
        (hlt.trans_le (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
          (mixedEmbedding.one_le_convexBodyLTFactor F))))
      refine ⟨θ, hθ, fun w ↦ (hw w).trans_le ?_⟩
      exact_mod_cast max_le (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left B.2)
    · obtain ⟨θ, hθ, hw⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
        (hlt.trans_le (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
          (mixedEmbedding.one_le_convexBodyLT'Factor F))))
      refine ⟨θ, hθ, fun w ↦ (hw w).trans_le (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)⟩
      nlinarith [NNReal.coe_nonneg B]
  refine ⟨θ, hθ, ?_⟩
  have := house_le_of_infinitePlaces (θ : F) (B + 1) (by positivity)
    fun w ↦ (hw w).le
  linarith

/-- Build a `PowerBasis ℚ F` generated by `θ` when `ℚ(θ) = ⊤`. (`w825422`) -/
theorem powerBasis_of_adjoin_eq_top {F : Type} [Field F] [NumberField F] (θ : F)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : ∃ pb : PowerBasis ℚ F, pb.gen = θ :=
  ⟨(IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral θ)).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv), by simp⟩

/-- When `pb.gen` is `ℤ`-integral, `Algebra.discr ℚ pb.basis` is an integer. (`w320863`) -/
theorem exists_int_eq_powerBasis_discr {F : Type} [Field F] [NumberField F]
    (pb : PowerBasis ℚ F) (hint : IsIntegral ℤ pb.gen) :
    ∃ n : ℤ, (n : ℚ) = Algebra.discr ℚ pb.basis := by
  have : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i ↦ by rw [PowerBasis.coe_basis]; exact hint.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨n, by simpa using hn⟩

/-- Bound on `|discr pb.basis|` in terms of `house pb.gen`. (`w119240`) -/
theorem abs_powerBasis_discr_le {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (H : ℝ) (hH : 1 ≤ H)
    (hh : house pb.gen ≤ H) : |(n : ℝ)| ≤ (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
  let e : Fin pb.dim ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_algHom_complex, pb.finrank])
  have hconj (i : Fin pb.dim) : ‖e i pb.gen‖ ≤ H :=
    (norm_embedding_le_house pb.gen (e i : F →+* ℂ)).trans hh
  have hdiff (i j : Fin pb.dim) : ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ (2 * H) ^ 2 := by
    rw [norm_pow]
    gcongr
    linarith [norm_sub_le (e j pb.gen) (e i pb.gen), hconj i, hconj j]
  have hC : 1 ≤ (2 * H) ^ 2 := one_le_pow₀ (by linarith)
  calc |(n : ℝ)|
    _ = ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
      rw [← hn]
      simp
    _ = ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, ‖(e j pb.gen - e i pb.gen) ^ 2‖ := by
      rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e]
      simp only [norm_prod]
    _ ≤ ∏ i : Fin pb.dim, ∏ _j ∈ Finset.Ioi i, (2 * H) ^ 2 := by
      gcongr with i _ j _
      exact hdiff i j
    _ ≤ ∏ _i : Fin pb.dim, ((2 * H) ^ 2) ^ pb.dim := by
      gcongr with i
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans (by simp))
    _ = (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]

end PrimitiveElementDiscr

/-! ### Log-Norm, Number-Field Radical Height, and ABC Parameters (`P.M68960`, `P.M71087`, `P.M48689`, `P.M23309`, `P.M95527`) -/

section NumberFieldAbcDefs

-- Project 11 · P.M68960 · lines 12–22
/-- Log of the absolute integer norm `Real.log |Algebra.norm ℤ x|`. (`w370835`) -/
def logAbsNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

/-- Sum of `Real.log (Ideal.absNorm P)` over distinct prime ideal factors `P` of `I`. (`w781594`) -/
def idealLogRadical {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

/-- Rational map `4 * X / (1 + X) ^ 2`. (`w760411`) -/
def fourXDivSq {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

/-- Polynomial cutoff factor `100 * (d + 1) ^ 3` for degree-`d` number-field models. (`w859182`) -/
def nfAbcPolyBound (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

/-- Combined polynomial and parameter-`r` cutoff multiplier `100 * (nfAbcPolyBound d + (d + 1) * r ^ 4)`.
(`w316249`) -/
def nfAbcScaleBound (d r : ℕ) : ℕ := 100 * (nfAbcPolyBound d + (d + 1) * r ^ 4)

-- Project 11 · P.M71087 · lines 22–28
/-- Normalized number-field radical height of `x : F`. (`w647290`) -/
def nfRadicalHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
  (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
      (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

/-- Effective number-field `abc` inequality at degree `d`, slack `ε`, and discriminant multiplier `A`.
(`w588642`) -/
def NumberFieldAbcBound (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + ε) * nfRadicalHeight x + A * (1 + Real.log |(discr F : ℝ)|)

-- Project 11 · P.M23309 · lines 29–34
/-- Nonnegativity of `nfRadicalHeight`. (`w293640`) -/
theorem nfRadicalHeight_nonneg {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ nfRadicalHeight x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

/-- Vacuous `NumberFieldAbcBound` when the degree is `0`. (`w622566`) -/
theorem numberFieldAbcBound_zero (ε A : ℝ) : NumberFieldAbcBound 0 ε A :=
  fun _ _ _ h => absurd h finrank_pos.ne'

-- Project 11 · P.M48689 · line 15
/-- Exponent helper `if j = 0 then r else j` for prime-factorization grouping. (`ex`) -/
def nfAbcExponent (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j

-- Project 11 · P.M95527 · lines 14–105
/-- Variable indexing for the number-field `abc` auxiliary polynomial system. (`v574918`) -/
abbrev AbcNfVar (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)

namespace AbcNfVar

variable {r : ℕ}

/-- Slot `0`: first unit factor `u₀`. (`v599770`) -/
abbrev u0 : AbcNfVar r := .inl 0
/-- Slot `1`: second unit factor `u₁`. (`v641011`) -/
abbrev u1 : AbcNfVar r := .inl 1
/-- Slot `2`: radical cofactor `w₀`. (`v604374`) -/
abbrev w0 : AbcNfVar r := .inl 2
/-- Slot `3`: radical cofactor `w₁`. (`w277002`) -/
abbrev w1 : AbcNfVar r := .inl 3
/-- Slot `4`: coordinate `a`. (`a`) -/
abbrev a : AbcNfVar r := .inl 4
/-- Slot `5`: coordinate `b`. (`b`) -/
abbrev b : AbcNfVar r := .inl 5
/-- Slot `6`: coordinate `c`. (`c`) -/
abbrev c : AbcNfVar r := .inl 6
/-- Slot `7`: auxiliary multiplier `m`. (`m`) -/
abbrev m : AbcNfVar r := .inl 7
/-- Slot `8`: auxiliary cofactor `s`. (`s`) -/
abbrev s : AbcNfVar r := .inl 8
/-- Slot `9`: auxiliary cofactor `t`. (`t`) -/
abbrev t : AbcNfVar r := .inl 9
/-- Slot `10`: common higher-power factor `d₀`. (`v034202`) -/
abbrev d0 : AbcNfVar r := .inl 10
/-- Quotient variables `q i` for `i : Fin 3`. (`q`) -/
abbrev q (i : Fin 3) : AbcNfVar r := .inr (.inl i)
/-- Prime-power variables `u v j`. (`u`) -/
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : AbcNfVar r := .inr (.inr (v, j))

end AbcNfVar

/-- Product `∏ j, X (u v j) ^ nfAbcExponent r j` for `v : Fin 3`. (`w857491`) -/
def nfAbcUnitProd (r : ℕ) (v : Fin 3) : MvPolynomial (AbcNfVar r) ℤ :=
  ∏ j, X (AbcNfVar.u v j) ^ nfAbcExponent r j

/-- Common divisor polynomial `∏ v, ∏ j, X (u v j) ^ (nfAbcExponent r j - 1)`. (`w464261`) -/
def nfAbcCommonFactor (r : ℕ) : MvPolynomial (AbcNfVar r) ℤ :=
  ∏ v, ∏ j, X (AbcNfVar.u v j) ^ (nfAbcExponent r j - 1)

/-- Seven polynomial relations for the number-field `abc` reduction. (`rel`) -/
def nfAbcRel (r : ℕ) : Fin 7 → MvPolynomial (AbcNfVar r) ℤ :=
  ![X AbcNfVar.w0 - nfAbcUnitProd r 0 *
      (nfAbcUnitProd r 2 * X (AbcNfVar.q 1) + X AbcNfVar.u1 ^ r * nfAbcUnitProd r 1 * X (AbcNfVar.q 2)),
    X AbcNfVar.w1 - nfAbcUnitProd r 1 *
      (nfAbcUnitProd r 2 * X (AbcNfVar.q 0) - X AbcNfVar.u0 ^ r * nfAbcUnitProd r 0 * X (AbcNfVar.q 2)),
    X AbcNfVar.a - X AbcNfVar.u0 ^ r * X AbcNfVar.w0,
    X AbcNfVar.b - X AbcNfVar.u1 ^ r * X AbcNfVar.w1,
    X AbcNfVar.c - (X AbcNfVar.a + X AbcNfVar.b),
    X AbcNfVar.m - (X AbcNfVar.s * X AbcNfVar.b + X AbcNfVar.t * X AbcNfVar.a),
    X AbcNfVar.d0 - nfAbcCommonFactor r]

/-- Stage target variable (`d0` at stage `0`, `c` at later stages). (`w031609`) -/
def nfAbcStageVar (r : ℕ) : ℕ → AbcNfVar r
  | 0 => AbcNfVar.d0
  | _ + 1 => AbcNfVar.c

/-- Scale factor `8 * (m + 1) ^ 2`. (`w355979`) -/
def nfAbcMulScale (m : ℕ) : ℕ := 8 * (m + 1) ^ 2

/-- Stage exponent `(8 * d) ^ j * (κ + 1)`. (`w354531`) -/
def nfAbcExpScale (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)

/-- Stage vanishing exponent sequence. (`v387176`) -/
def nfAbcStageExp (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => nfAbcMulScale m * (l - (2 * s + 1))
  | j + 1 => nfAbcExpScale d κ (j + 1)

/-- Stage weight threshold sequence. (`w868153`) -/
def nfAbcStageWeight (d r s l m κ : ℕ) (τ : AbcNfVar r → ℝ) : ℕ → ℝ
  | 0 => d * nfAbcMulScale m *
      ((τ AbcNfVar.w0 + τ AbcNfVar.w1) * (l + s) +
        (τ AbcNfVar.u0 + τ AbcNfVar.u1) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ AbcNfVar.a) (max (τ AbcNfVar.b) (τ AbcNfVar.c)) +
      ((d - 1) * τ AbcNfVar.c + τ AbcNfVar.m) *
        ∑ i ∈ Finset.range (j + 1), (nfAbcExpScale d κ (i + 1) : ℝ)

/-- Total ambient degree/prime cutoff for the number-field `abc` filtration. (`w500368`) -/
def nfAbcCutoff (d r s l m κ : ℕ) : ℕ :=
  100 * d * r ^ 4 * (nfAbcMulScale m * (l + s + 1) + nfAbcExpScale d κ (d + 1))

/-- Recursive `nullFiltration` specialized to the number-field `abc` relation system. (`w749925`) -/
def nfAbcNullFiltration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (τ : AbcNfVar r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (WittCoordinatePolynomial K fun _ : AbcNfVar r × Fin d => m + 1) :=
  nullFiltration (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => wittVariables p (fun _ : AbcNfVar r × Fin d => m + 1) K (y, x.2))
      (nfAbcRel r x.1))
    (fun x => τ x.1) γ
    fun j _ => (∏ i, liftForm p _ K (X (nfAbcStageVar r j, i))) ^ g j

/-- Characteristic-`p` membership claim from the second-stage number-field `abc` construction.
(`w292731`) -/
def NfAbcSecondStageVanishingProp : Prop :=
  ∀ s l m κ d r k : ℕ, FamilyAt s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l →
    nfAbcCutoff d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : AbcNfVar r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      liftForm p _ (PrimeFieldClosure p) (∏ i, X (AbcNfVar.c, i) ^ e i * X (AbcNfVar.m, i) ^ e' i) ∈
        nfAbcNullFiltration p (PrimeFieldClosure p) d r m k τ
          (nfAbcStageWeight d r s l m κ τ) (nfAbcStageExp d s l m κ) (d + 1)

section LogHouseDefs

variable {F : Type} [Field F] [NumberField F]

/-- Log-house `Real.log (max 1 (house (x : F)))` of an algebraic integer `x : 𝓞 F`. (`w168457`) -/
def logHouseInt (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))

/-- Discriminant log parameter `1 + Real.log |discr F|`. (`w627752`) -/
def discrLogParam (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

/-- Integral point witness specification for the number-field `abc` proof. (`w406886`) -/
structure AbcNfPointSpec (d r : ℕ) (δ h o : ℝ) (z : AbcNfVar r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (nfAbcRel r i) = 0
  ne : z AbcNfVar.c ≠ 0 ∧ z AbcNfVar.m ≠ 0
  all : ∀ x, logHouseInt (z x) ≤ 10 * d * h
  primary : ∀ x ∈ ({AbcNfVar.w0, AbcNfVar.w1, AbcNfVar.a, AbcNfVar.b, AbcNfVar.c} :
      Set (AbcNfVar r)),
    logHouseInt (z x) ≤ h + o
  unit : logHouseInt (z AbcNfVar.u0) ≤ h / r + o ∧ logHouseInt (z AbcNfVar.u1) ≤ h / r + o
  small : logHouseInt (z AbcNfVar.m) ≤ o
  cNorm : d * (h - o) ≤ integerLogHeight (Algebra.norm ℤ (z AbcNfVar.c))
  lo : d * (logHouseInt (z AbcNfVar.w0) + logHouseInt (z AbcNfVar.w1) + h * (δ - 6 / r) - o) ≤
    integerLogHeight (Algebra.norm ℤ (z AbcNfVar.d0))
  hi : integerLogHeight (Algebra.norm ℤ (z AbcNfVar.d0)) ≤ 10 * d * h

end LogHouseDefs

/-- Reduction specification producing an `AbcNfPointSpec` witness for large-height `x : F`.
(`w797187`) -/
def AbcNfReductionProp (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 →
      nfRadicalHeight x ≤ (1 - δ) * absoluteLogHeight x →
      cF d r * discrLogParam F ≤ absoluteLogHeight x →
      ∃ (h : ℝ) (z : AbcNfVar r → 𝓞 F),
        absoluteLogHeight x ≤ h ∧ AbcNfPointSpec d r (δ / 2 ^ (d + 2)) h (cF d r * discrLogParam F) z

/-- Scale parameter `22 * (t + 2) * 2 ^ (d + 2)`. (`w807948`) -/
def nfAbcParamR (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)

/-- Scale parameter `40 * (s + 1) * (t + 2) * 2 ^ (d + 2)`. (`w900349`) -/
def nfAbcParamL (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)

/-- Discriminant constant `nfAbcParamR d t * cF d (nfAbcParamR d t) + J₀ + Q + 1`. (`w466947`) -/
def nfAbcConst (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ :=
  nfAbcParamR d t * cF d (nfAbcParamR d t) + J₀ + Q + 1

/-- Reduction from `AbcNfReductionProp`, `NfAbcSecondStageVanishingProp`, and
`NumberFieldPrimeSelectionBound` to `NumberFieldAbcBound`. (`w198344`) -/
def AbcNfOfEliminationProp : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), AbcNfReductionProp cF → NfAbcSecondStageVanishingProp →
    ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → FamilyAt s (nfAbcParamL s d t) m κ →
      NumberFieldPrimeSelectionBound d (AbcNfVar (nfAbcParamR d t)) (Fin 7) (m + 1) (d + 1)
        (nfAbcCutoff d (nfAbcParamR d t) s (nfAbcParamL s d t) m κ) J₀ Q →
      NumberFieldAbcBound d (1 / (t + 1)) (nfAbcConst cF d t J₀ Q)

end NumberFieldAbcDefs

/-! ### Elementary Height Identities and `4X / (1 + X)^2` Bounds (`P.M70007`) -/

-- Project 11 · P.M70007 · lines 16–85
section HeightTransformations

/-- Basic arithmetic inequalities and identities for `absoluteLogHeight`. (`w038229`) -/
theorem absoluteLogHeight_arith_identities (F : Type) [Field F] [NumberField F] (y : F) :
    absoluteLogHeight (y + 1) ≤ absoluteLogHeight y + Real.log 2 ∧
      absoluteLogHeight (2 * y) ≤ absoluteLogHeight y + Real.log 2 ∧
      absoluteLogHeight y⁻¹ = absoluteLogHeight y ∧
      absoluteLogHeight (y ^ 2) = 2 * absoluteLogHeight y ∧
      absoluteLogHeight (-y) = absoluteLogHeight y := by
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have htw : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, htw] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, htw] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ finrank ℚ F * Real.log 2 + b) :
      a / finrank ℚ F ≤ b / finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold absoluteLogHeight
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

-- w005537
private theorem absoluteLogHeight_inv_shift_le {F : Type} [Field F] [NumberField F] (y : F) :
    absoluteLogHeight (2 * (1 + y)⁻¹ - 1) ≤ absoluteLogHeight y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := absoluteLogHeight_arith_identities F y
  obtain ⟨-, -, B, -, -⟩ := absoluteLogHeight_arith_identities F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := absoluteLogHeight_arith_identities F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := absoluteLogHeight_arith_identities F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := absoluteLogHeight_arith_identities F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := absoluteLogHeight_arith_identities F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc absoluteLogHeight (2 * (1 + y)⁻¹ - 1)
      = absoluteLogHeight (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ absoluteLogHeight (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ absoluteLogHeight (y + 1) + Real.log 2 + Real.log 2 := by
        gcongr
        exact B ▸ C
    _ ≤ absoluteLogHeight y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = absoluteLogHeight y + 3 * Real.log 2 := by ring

/-- Two-sided height comparison `2 * ht X - 5 ≤ ht (4X / (1 + X)^2) ≤ 2 * ht X + 5` for
`X ≠ -1`. (`w693243`) -/
theorem absoluteLogHeight_fourXDivSq_bounds {F : Type} [Field F] [NumberField F] (X : F)
    (hX : X ≠ -1) :
    2 * absoluteLogHeight X - 5 ≤ absoluteLogHeight (fourXDivSq X) ∧
      absoluteLogHeight (fourXDivSq X) ≤ 2 * absoluteLogHeight X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have hlog2 : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with hYdef
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [hYdef, add_sub_cancel]
    field_simp
    ring
  have hfour : fourXDivSq X = -(Y ^ 2) + 1 := by
    rw [fourXDivSq, hYdef]
    field_simp
    ring
  have hY := absoluteLogHeight_inv_shift_le Y
  rw [hXY] at hY
  have hX' := absoluteLogHeight_inv_shift_le X
  rw [← hYdef] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := absoluteLogHeight_arith_identities F Y
  obtain ⟨hA, -, -, -, -⟩ := absoluteLogHeight_arith_identities F (-(Y ^ 2))
  obtain ⟨-, -, -, -, hB⟩ := absoluteLogHeight_arith_identities F (Y ^ 2)
  obtain ⟨hC, -, -, -, -⟩ := absoluteLogHeight_arith_identities F (-fourXDivSq X)
  obtain ⟨-, -, -, -, hD⟩ := absoluteLogHeight_arith_identities F (fourXDivSq X)
  rw [← hfour, hB, hsq] at hA
  rw [show -fourXDivSq X + 1 = Y ^ 2 by rw [hfour]; ring, hD, hsq] at hC
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' hA hC

end HeightTransformations

/-! ### Finite-Place Product Formula and Height-Norm-Ideal Identity (`P.M17749`) -/

-- Project 11 · P.M17749 · lines 19–108
section HeightNormIdealIdentity

section FinitePlace

variable {K : Type} [Field K] [NumberField K]

-- w310652
private lemma finitePlace_coe_le_one (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K _ r

-- w848691
private lemma finitePlace_le_max_pow_of_mem_span_pow (w : FinitePlace K) {a c : 𝓞 K} {n : ℕ}
    {y : 𝓞 K} (hy : y ∈ Ideal.span {a, c} ^ n) : w (y : K) ≤ max (w a) (w c) ^ n := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simpa using finitePlace_coe_le_one w r
  | add x y i _ _ hx hy => push_cast; exact (FinitePlace.add_le w _ _).trans (max_le hx hy)
  | mem_mul m hm i x _ hx =>
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hm
    push_cast [smul_eq_mul]
    rw [pow_succ', map_mul]
    refine mul_le_mul ?_ hx (by positivity) (by positivity)
    refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_) <;>
      simpa only [map_mul] using mul_le_of_le_one_left (by positivity) (finitePlace_coe_le_one w _)

-- w135958
private lemma exists_pow_ideal_eq_span_singleton {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow, pow_card_eq_one]
  rw [show (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ _, pow_mem hI' _⟩ from rfl, ClassGroup.mk0_eq_one_iff] at h
  exact h.principal

-- w001887
private lemma max_finitePlace_pow_eq_generator (w : FinitePlace K) {a c g : 𝓞 K} {n : ℕ}
    (hg : Ideal.span {a, c} ^ n = Ideal.span {g}) : max (w a) (w c) ^ n = w (g : K) := by
  refine le_antisymm ?_ (finitePlace_le_max_pow_of_mem_span_pow w (hg ▸ Ideal.mem_span_singleton_self g))
  have key {y : 𝓞 K} (hy : y ∈ Ideal.span {a, c}) : w (y : K) ^ n ≤ w (g : K) := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hg ▸ Ideal.pow_mem_pow hy n)
    rw [← map_pow, show (y : K) ^ n = s * g by exact_mod_cast hs.symm, map_mul]
    exact mul_le_of_le_one_left (by positivity) (finitePlace_coe_le_one w s)
  rcases le_total (w a) (w c) with h | h
  · rw [max_eq_right h]; exact key (Ideal.subset_span (by simp))
  · rw [max_eq_left h]; exact key (Ideal.subset_span (by simp))

-- w450771
private lemma ideal_span_pair_ne_bot {R : Type*} [CommRing R] {a c : R} (hc : c ≠ 0) :
    Ideal.span {a, c} ≠ ⊥ :=
  fun h ↦ hc <| Ideal.mem_bot.mp <| h ▸ Ideal.subset_span (by simp)

-- w543166
private lemma finprod_max_finitePlace_div_one {a c : 𝓞 K} (hc : c ≠ 0) :
    ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / Ideal.absNorm (Ideal.span {a, c}) := by
  obtain ⟨n, hn, g, hg⟩ := exists_pow_ideal_eq_span_singleton (ideal_span_pair_ne_bot (a := a) hc)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot, pow_eq_zero_iff hn.ne'] at hg
    exact ideal_span_pair_ne_bot hc hg
  have hcK : (c : K) ≠ 0 := by exact_mod_cast hc
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero (by exact_mod_cast hg0) (pow_ne_zero _ hcK)
  have hw (w : FinitePlace K) : max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    have hwc : 0 < w (c : K) := FinitePlace.pos_iff.mpr hcK
    rw [map_div₀, ← div_self hwc.ne', max_div_div_right hwc.le, div_pow,
      max_finitePlace_pow_eq_generator w hg, map_div₀, map_pow]
  have hfin : (fun w : FinitePlace K ↦ max (w ((a : K) / c)) 1).HasFiniteMulSupport :=
    (FinitePlace.hasFiniteMulSupport hy).subset fun w h1 h ↦
      h1 <| (pow_eq_one_iff_of_nonneg (by positivity) hn.ne').mp <| (hw w).trans h
  refine (pow_left_inj₀ (finprod_nonneg fun w ↦ by positivity) (by positivity) hn.ne').mp ?_
  rw [finprod_pow hfin, finprod_congr hw, FinitePlace.prod_eq_inv_abs_norm hy, div_pow,
    ← Nat.cast_pow, ← map_pow Ideal.absNorm, hg, Ideal.absNorm_span_singleton, div_eq_mul_inv,
    map_mul, Algebra.norm_inv, map_pow, ← Algebra.coe_norm_int, ← Algebra.coe_norm_int]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_inv, abs_pow, mul_inv, inv_inv, div_eq_mul_inv,
    mul_comm]

end FinitePlace

/-- Height-norm-ideal identity for a fraction `(a : F) / c` of algebraic integers with `c ≠ 0`.
(`w411532`) -/
theorem finrank_mul_absoluteLogHeight_add_log_absNorm_span (F : Type) [Field F] [NumberField F]
    (a c : 𝓞 F) (hc : c ≠ 0) :
    finrank ℚ F * absoluteLogHeight ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      logAbsNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hI : (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr <| mt Ideal.absNorm_eq_zero_iff.mp (ideal_span_pair_ne_bot hc)
  have hN : |((Algebra.norm ℤ c : ℤ) : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have hmax (x : ℝ) : max x 1 ≠ 0 := (lt_max_of_lt_right one_pos).ne'
  rw [absoluteLogHeight, mul_div_cancel₀ _ hd, show Height.logHeight₁ ((a : F) / c) =
      Real.log (Height.mulHeight₁ ((a : F) / c)) from rfl, mulHeight₁_eq,
    finprod_max_finitePlace_div_one hc, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ ↦
      pow_ne_zero _ (hmax _)) (div_ne_zero hN hI), Real.log_div hN hI,
    Real.log_prod fun v _ ↦ pow_ne_zero _ (hmax _), logAbsNorm]
  simp only [Real.log_pow, max_comm (1 : ℝ)]
  ring

end HeightNormIdealIdentity

/-! ### Log-House and Log-Norm Calculus (`P.M64882`) -/

-- Project 11 · P.M64882 · lines 15–147
section LogHouseCalculus

variable {F : Type} [Field F] [NumberField F]

/-- Subadditivity of `logHouseInt` under multiplication. (`w137327`) -/
theorem logHouseInt_mul_le (x y : 𝓞 F) :
    logHouseInt (x * y) ≤ logHouseInt x + logHouseInt y := by
  rw [logHouseInt, logHouseInt, logHouseInt, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

/-- Log-house bound for sums of algebraic integers:
`logHouseInt (x + y) ≤ max (logHouseInt x) (logHouseInt y) + 1`. (`w608365`) -/
theorem logHouseInt_add_le (x y : 𝓞 F) :
    logHouseInt (x + y) ≤ max (logHouseInt x) (logHouseInt y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc logHouseInt (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + logHouseInt y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (logHouseInt x) (logHouseInt y) + 1 :=
        by linarith [le_max_right (logHouseInt x) (logHouseInt y), Real.log_two_lt_d9]

/-- Negation invariance of `logHouseInt`. (`w223511`) -/
theorem logHouseInt_neg (x : 𝓞 F) : logHouseInt (-x) = logHouseInt x := by
  simp [logHouseInt, house]

/-- Lower bound on `logHouseInt (x * y)` in terms of `logHouseInt x` and `logHouseInt y`.
(`w196034`) -/
theorem logHouseInt_left_le_mul (x y : 𝓞 F) (hy : y ≠ 0) :
    logHouseInt x ≤ logHouseInt (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouseInt y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using one_le_abs_algebraNorm hy
  have hM : house (x : F) ≤ M := by
    refine house_le_of_embeddings _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [logHouseInt, logHouseInt, logHouseInt, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

/-- `logHouseInt (1 : 𝓞 F) = 0`. (`w915336`) -/
theorem logHouseInt_one : logHouseInt (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [logHouseInt, h]

/-- Power bound for `logHouseInt`. (`w200685`) -/
theorem logHouseInt_pow_le (x : 𝓞 F) (k : ℕ) : logHouseInt (x ^ k) ≤ k * logHouseInt x := by
  rw [logHouseInt, logHouseInt, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

/-- Product-of-powers bound for `logHouseInt`. (`w513518`) -/
theorem logHouseInt_prod_pow_le {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    logHouseInt (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * logHouseInt (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, logHouseInt_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [logHouseInt_mul_le (u a ^ k a) (∏ j ∈ s, u j ^ k j), logHouseInt_pow_le (u a) (k a)]

/-- Bound `logHouseInt x ≤ s` from infinite-place bounds `w x ≤ Real.exp s` and `0 ≤ s`.
(`w130867`) -/
theorem logHouseInt_le_of_infinitePlaces_le_exp (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : logHouseInt x ≤ s := by
  rw [logHouseInt, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (house_le_of_infinitePlaces _ _ (Real.exp_pos s).le h)

/-- `Real.log (w x) ≤ logHouseInt x` for nonzero `x : 𝓞 F`. (`w685636`) -/
theorem log_infinitePlace_le_logHouseInt (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ logHouseInt x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((infinitePlace_le_house w _).trans (le_max_right _ _))

/-- Product formula relating `logAbsNorm x` to infinite places. (`w742402`) -/
theorem sum_mult_mul_log_infinitePlace_eq_logAbsNorm (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = logAbsNorm x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [logAbsNorm, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

/-- Bounds `0 ≤ logAbsNorm x ≤ finrank ℚ F * logHouseInt x` for nonzero `x : 𝓞 F`. (`w408138`) -/
theorem logAbsNorm_bounds (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ logAbsNorm x ∧ logAbsNorm x ≤ finrank ℚ F * logHouseInt x := by
  refine ⟨Real.log_nonneg (one_le_abs_algebraNorm hx), ?_⟩
  rw [← sum_mult_mul_log_infinitePlace_eq_logAbsNorm x hx, ← InfinitePlace.sum_mult_eq,
    Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (log_infinitePlace_le_logHouseInt x hx w) (Nat.cast_nonneg _)

/-- `logAbsNorm x` equals `Real.log (Ideal.absNorm (Ideal.span {x}))`. (`w185896`) -/
theorem logAbsNorm_eq_log_absNorm_span (x : 𝓞 F) :
    logAbsNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [logAbsNorm, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

/-- Additivity of `logAbsNorm` on nonzero algebraic integers. (`w509958`) -/
theorem logAbsNorm_mul (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logAbsNorm (x * y) = logAbsNorm x + logAbsNorm y := by
  have h1 := one_le_abs_algebraNorm hx
  have h2 := one_le_abs_algebraNorm hy
  rw [logAbsNorm, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    logAbsNorm, logAbsNorm]

/-- `logAbsNorm` of a finite product of powers. (`w110999`) -/
theorem logAbsNorm_prod_pow {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ)
    (hu : ∀ j, u j ≠ 0) :
    logAbsNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logAbsNorm (u j) := by
  have h j := one_le_abs_algebraNorm (hu j)
  simp only [logAbsNorm, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

/-- `logHouseInt (n : 𝓞 F) = integerLogHeight n` for `n : ℤ`. (`w337652`) -/
theorem logHouseInt_intCast (n : ℤ) : logHouseInt (n : 𝓞 F) = integerLogHeight n := by
  simp [logHouseInt, integerLogHeight, house_intCast]

/-- `logAbsNorm (n : 𝓞 F) = finrank ℚ F * Real.log |n|` for `n : ℤ`. (`w267464`) -/
theorem logAbsNorm_intCast (n : ℤ) : logAbsNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [logAbsNorm, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.cast_pow, abs_pow, Real.log_pow]

/-- `integerLogHeight n = Real.log |n|` for nonzero `n : ℤ`. (`w269138`) -/
theorem integerLogHeight_eq_log_abs (n : ℤ) (hn : n ≠ 0) :
    integerLogHeight n = Real.log |(n : ℝ)| := by
  rw [integerLogHeight, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

/-- `Real.log |n| ≤ integerLogHeight n` for all `n : ℤ`. (`w900382`) -/
theorem log_abs_le_integerLogHeight (n : ℤ) : Real.log |(n : ℝ)| ≤ integerLogHeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [integerLogHeight]
  · rw [integerLogHeight_eq_log_abs n hn]

/-- Power bound `integerLogHeight (x ^ k) ≤ k * integerLogHeight x`. (`w275051`) -/
theorem integerLogHeight_pow_le (x : ℤ) (k : ℕ) :
    integerLogHeight (x ^ k) ≤ k * integerLogHeight x := by
  rw [integerLogHeight, integerLogHeight, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end LogHouseCalculus

/-! ### Minkowski Ideal Element and Bounded Integral Fractions (`P.M82500`, `P.M41860`) -/

section IdealIntegralReps

open NumberField.InfinitePlace NumberField.mixedEmbedding

-- Project 11 · P.M82500 · lines 33–81
/-- Every nonzero ideal `I` of `𝓞 F` contains a nonzero element `u` with controlled infinite-place
bounds `w u ≤ exp (discrLogParam F) * t w` whenever `absNorm I ≤ ∏ w, t w ^ w.mult`. (`w371637`) -/
theorem exists_ne_zero_mem_ideal_infinitePlace_le {F : Type} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ) (ht : ∀ w, 0 < t w)
    (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discrLogParam F) * t w := by
  set D : ℝ := |(discr F : ℝ)| with hDdef
  set E : ℝ := Real.exp (discrLogParam F) with hEdef
  have hD : 1 ≤ D := by
    rw [hDdef, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hE : E = Real.exp 1 * D := by
    rw [hEdef, discrLogParam, Real.exp_add, Real.exp_log (by linarith)]
  have hIpos : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI)
  have hd : finrank ℚ F ≠ 0 := finrank_pos.ne'
  have key : (Ideal.absNorm I : ℝ) * (2⁻¹ ^ nrComplexPlaces F * √D) * 2 ^ finrank ℚ F <
      (2 ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) * ∏ w, (E * t w) ^ w.mult := by
    have hDpow : 2⁻¹ ^ nrComplexPlaces F * √D ≤ D ^ finrank ℚ F :=
      calc 2⁻¹ ^ nrComplexPlaces F * √D ≤ 1 * D := by
            gcongr
            · exact pow_le_one₀ (by norm_num) (by norm_num)
            · exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        _ ≤ D ^ finrank ℚ F := by rw [one_mul]; exact le_self_pow₀ hD hd
    calc (Ideal.absNorm I : ℝ) * (2⁻¹ ^ nrComplexPlaces F * √D) * 2 ^ finrank ℚ F
        ≤ Ideal.absNorm I * D ^ finrank ℚ F * 2 ^ finrank ℚ F := by gcongr
      _ < Ideal.absNorm I * D ^ finrank ℚ F * Real.exp 1 ^ finrank ℚ F :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
            (by norm_num) hd) (by positivity)
      _ = Ideal.absNorm I * E ^ finrank ℚ F := by rw [hE, mul_pow]; ring
      _ ≤ (∏ w, t w ^ w.mult) * E ^ finrank ℚ F := by gcongr
      _ = ∏ w, (E * t w) ^ w.mult := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq,
            mul_comm]
      _ ≤ _ := le_mul_of_one_le_left
          (Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_pos (Real.exp_pos _) (ht w)).le _)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
            (one_le_pow₀ (one_le_two.trans Real.two_le_pi)))
  let J := FractionalIdeal.mk0 F ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  let f : InfinitePlace F → NNReal := fun w ↦ ⟨E * t w, (mul_pos (Real.exp_pos _) (ht w)).le⟩
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt F J (f := f) <| by
    rw [convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
    simp only [J, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      ENNReal.ofReal_natCast]
    suffices h : (Ideal.absNorm I : NNReal) * (2⁻¹ ^ nrComplexPlaces F * NNReal.sqrt ‖discr F‖₊) *
        2 ^ finrank ℚ F < convexBodyLTFactor F * ∏ w, f w ^ w.mult by
      simpa [ENNReal.coe_inv_two, ENNReal.inv_pow] using ENNReal.coe_lt_coe.2 h
    have hf (w : InfinitePlace F) : (f w : ℝ) = E * t w := rfl
    rw [← NNReal.coe_lt_coe]
    simpa [hf, D, Int.norm_eq_abs] using key
  simp only [J, FractionalIdeal.coe_mk0] at ha
  obtain ⟨u, hu, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
  exact ⟨u, hu, by rintro rfl; simp at ha0, fun w ↦ (hlt w).le⟩

-- Project 11 · P.M41860 · lines 15–99
-- w451559
private theorem log_absNorm_ideal_nonneg {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

/-- Represent `X : F` with `∀ w, w X ≤ Real.exp B` as `a / c` over `𝓞 F` with bounded log-houses,
denominator norm lower bound, and bounded common-ideal norm. (`w207176`) -/
theorem exists_coprime_int_rep_of_infinitePlaces_le_exp {F : Type} [Field F] [NumberField F]
    (X : F) (B : ℝ) (hB : 0 ≤ B) (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ logHouseInt c ≤ absoluteLogHeight X + discrLogParam F ∧
      logHouseInt a ≤ absoluteLogHeight X + discrLogParam F + B ∧
      logHouseInt (c - a) ≤ absoluteLogHeight X + discrLogParam F + B + 1 ∧
      finrank ℚ F * (absoluteLogHeight X - B) ≤ logAbsNorm c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * discrLogParam F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : 0 ≤ discrLogParam F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold discrLogParam
    linarith
  obtain ⟨a', c', hc', hac'⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, hJ⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have hprod : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← hJ]; simpa using hc0
  have hI0 : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ hprod (by rw [h, Ideal.bot_mul])
  have hJ0 : J ≠ ⊥ := fun h ↦ hprod (by rw [h, Ideal.mul_bot])
  have hJnormPos : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hJ0)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ log_absNorm_ideal_nonneg hJ0
  have hmulL : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ discrLogParam F + L / finrank ℚ F := add_nonneg hD (div_nonneg hL0 hd.le)
  have hnorm : logAbsNorm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [logAbsNorm_eq_log_absNorm_span, hJ, map_mul, Nat.cast_mul, Real.log_mul _ hJnormPos.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hI0
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hid1 := finrank_mul_absoluteLogHeight_add_log_absNorm_span F a' c' hc0
  rw [hac', hnorm, hS] at hid1
  obtain ⟨c, hcJ, hc, hcw⟩ := exists_ne_zero_mem_ideal_infinitePlace_le J hJ0
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hmulL,
        ← hL, Real.exp_log hJnormPos]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| hJ ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) hcJ
    refine ⟨a, ?_⟩
    rw [← hac', div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have hlc : logHouseInt c ≤ discrLogParam F + L / finrank ℚ F :=
    logHouseInt_le_of_infinitePlaces_le_exp c hs fun w ↦ by
      rw [Real.exp_add]; exact hcw w
  have hla : logHouseInt a ≤ B + (discrLogParam F + L / finrank ℚ F) :=
    logHouseInt_le_of_infinitePlaces_le_exp a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (hcw w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have hid2 := finrank_mul_absoluteLogHeight_add_log_absNorm_span F a c hc
  rw [hac, hS] at hid2
  have hIac0 := log_absNorm_ideal_nonneg (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have hNc := (logAbsNorm_bounds c hc).2
  have hdc := mul_le_mul_of_nonneg_left hlc hd.le
  rw [mul_add, hmulL] at hdc
  have hsub := logHouseInt_add_le c (-a)
  rw [logHouseInt_neg, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have hℓ : ℓ ≤ absoluteLogHeight X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (logHouseInt c) (logHouseInt a) ≤
      absoluteLogHeight X + discrLogParam F + B :=
    max_le (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end IdealIntegralReps

/-! ### Monotonicity, Parameter Inequalities, and Norm-House Bounds (`P.M93981`) -/

-- Project 11 · P.M93981 · lines 10–99
section AbcParametersAndBounds

/-- Monotonicity of `NumberFieldAbcBound` in the slack `ε`. (`w351061.w588642.mono`) -/
theorem NumberFieldAbcBound.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε')
    (h : NumberFieldAbcBound d ε A) : NumberFieldAbcBound d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (nfRadicalHeight_nonneg x)
  linarith [h F hF x h0 h1]

/-- Lower bounds on `nfAbcCutoff d r s l m κ` and domination of stage exponents. (`w693328`) -/
theorem nfAbcCutoff_bounds {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ nfAbcCutoff d r s l m κ ∧ 50 * d ≤ nfAbcCutoff d r s l m κ ∧
      ∀ j < d + 1, nfAbcStageExp d s l m κ j ≤ nfAbcCutoff d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < nfAbcMulScale m * (l + s + 1) + nfAbcExpScale d κ (d + 1) := by
    unfold nfAbcMulScale; positivity
  have h2 : 100 * d * r ^ 4 ≤ nfAbcCutoff d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : nfAbcMulScale m * (l + s + 1) + nfAbcExpScale d κ (d + 1) ≤
      nfAbcCutoff d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

/-- Geometric sum bound for `nfAbcExpScale`. (`w652662`) -/
theorem nfAbcExpScale_sum_le {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, nfAbcExpScale d κ (i + 1) ≤ nfAbcExpScale d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : nfAbcExpScale d κ (j + 1 + 1) = 8 * d * nfAbcExpScale d κ (j + 1) := by
      unfold nfAbcExpScale; ring
    have := Nat.le_mul_of_pos_left (nfAbcExpScale d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

/-- Monotonicity of `nfAbcExpScale` in `j`. (`w943519`) -/
theorem nfAbcExpScale_mono {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    nfAbcExpScale d κ i ≤ nfAbcExpScale d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

/-- Lower bound `8 * d * (κ + 1) ≤ nfAbcExpScale d κ (j + 1)`. (`w146035`) -/
theorem nfAbcExpScale_lower {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ nfAbcExpScale d κ (j + 1) := by
  simpa [nfAbcExpScale] using nfAbcExpScale_mono hd κ (show 1 ≤ j + 1 by omega)

/-- Nonnegativity of `integerLogHeight`. (`w893217`) -/
theorem integerLogHeight_nonneg' (x : ℤ) : 0 ≤ integerLogHeight x :=
  integerLogHeight_nonneg x

/-- Nonnegativity of `logHouseInt`. (`w661367`) -/
theorem logHouseInt_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logHouseInt x :=
  Real.log_nonneg (le_max_left _ _)

/-- `1 ≤ discrLogParam F`. (`w604207`) -/
theorem one_le_discrLogParam (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogParam F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold discrLogParam
  linarith

/-- Subadditivity of `integerLogHeight` under multiplication. (`w939210`) -/
theorem integerLogHeight_mul_le (x y : ℤ) :
    integerLogHeight (x * y) ≤ integerLogHeight x + integerLogHeight y := by
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

/-- `|Algebra.norm ℤ x| ≤ house x ^ finrank ℚ F`. (`w191515`) -/
theorem abs_algebraNorm_le_house_pow' {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

/-- `integerLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * logHouseInt x`. (`w580970`) -/
theorem integerLogHeight_algebraNorm_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    integerLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * logHouseInt x := by
  unfold integerLogHeight logHouseInt
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_algebraNorm_le_house_pow' x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

/-- Small integers `|c| ≤ 3` satisfy `logHouseInt (c : 𝓞 F) ≤ 2`. (`w162795`) -/
theorem logHouseInt_intCast_le_two {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    logHouseInt (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold logHouseInt
  linarith

end AbcParametersAndBounds

end MordellPlaneCurvesReading.Arith
