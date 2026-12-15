import Mathlib.RingTheory.Adjoin.PowerBasis
import MordellPlaneCurves.Arith.NumberFieldBasis
import MordellPlaneCurves.Arith.TowerComputability
import MordellPlaneCurves.Arith.WittEmbeddingBridge
import RationalAbc.Certificates.Construction
import RationalAbc.Certificates.Lift
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing
import RationalAbc.Weights.Coordinates

/-!
# Number-Field Integral Basis Models and Coordinate Bounds

Reading edition of project 11:
- `P.M82765` (lines 1–82): number-field bridge slack (`nfBridgeSlack`), integral basis model
  specification (`IntegralBasisModel` / `w200268`), multivariate scalar homogenization
  (`homogenizeMvPoly` / `v089293`), signed norm factor (`signedNormFactor` / `w516089`), and
  integer/number-field Witt null-filtration vanishing predicates (`IntWittNullVanishing` /
  `w903762`, `NfWittNullVanishing` / `w210520`), reusing `nfBridgeCutoff` (`w713114`) and
  `sq_le_nfBridgeCutoff` (`w103461`) from `TowerComputability.lean`.
- `P.M61877` (lines 1–146): power-basis construction from `ℤ`-linearly independent powers,
  discriminant-norm identity, and explicit Bézout relation for the derivative norm.
- `P.M81874` (lines 1–90): small primitive algebraic integer and minimal polynomial coefficient
  bounds, reusing `exists_primitive_integral_element_house_le` (`P.M62845`) from
  `NumberFieldBasis.lean`.
- `P.M93626` (lines 1–129): discriminant height bound via derivative evaluation and embeddings,
  reusing `P.M34463` from `NumberFieldBasis.lean`.
- `P.M68901` (lines 1–131): Cramer's-rule / adjugate coordinate log-height bound for `co x a`.
- `P.M28071` (lines 1–64): assembly of `exists_integralBasisModel` (`w447804`).
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

/-! ### Integral Basis Model Definitions and Witt Null-Vanishing Predicates (`P.M82765`) -/

section IntegralBasisDefs

open MvPolynomial

-- Project 11 · P.M82765 · lines 31–80

/-- Weight slack `1 / (20 * k ^ 2)` for the number-field Witt prime-selection bridge. (`w281334`) -/
def nfBridgeSlack (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

/-- Integral basis model data `(θ, f, Δ, co)` over a degree-`d` number field `F`, packaging
bounded minimal polynomial coefficients, bounded generator house, Bézout relation for `Δ`, and
coordinate decomposition `Δ * x = ∑ a, co x a • θ ^ a`. (`w200268`) -/
structure IntegralBasisModel (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  bezout : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  logHeight_discr_le : integerLogHeight Δ ≤ nfBridgeBaseBound d * discrLogParam F
  logHeight_coeff_le : ∀ i, integerLogHeight (f.coeff i) ≤ nfBridgeBaseBound d * discrLogParam F
  logHouse_gen_le : Real.log (max 1 (house (θ : F))) ≤ nfBridgeBaseBound d * discrLogParam F
  mul_discr_eq : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  logHeight_coord_le :
    ∀ x a, integerLogHeight (co x a) ≤
      Real.log (max 1 (house (x : F))) + nfBridgeBaseBound d * discrLogParam F

/-- Multiply the coefficient of each monomial `m` of `P : MvPolynomial σ R` by the scalar
`Δ ^ (e - deg m)`, with truncated subtraction (so the factor is `1` when `deg m ≥ e`). (`v089293`) -/
def homogenizeMvPoly {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

/-- Factor `±Nf` renamed to the variables `(u j, ·)` in `ℤ[ι × Fin d]`, signed so its value at `co (z (u j))` is `|Nf(co (z (u j)))|`. (`w516089`) -/
def signedNormFactor {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι)
    (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

/-- Null-filtration vanishing predicate for an integer Witt point `z' : ι → ℤ`. (`w903762`) -/
def IntWittNullVanishing (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ nullFiltration (φ := Unit) p (PrimeFieldClosure p) n k
      (fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ' i)) τ' γ'
      (fun j _ => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    evalWitt (PrimeFieldClosure p) (fun _ : ι => n)
      (integerWittPoint p (PrimeFieldClosure p) z') G = 0

/-- Null-filtration vanishing predicate for an algebraic-integer point `z : ι → 𝓞 F` across `d`
Witt embeddings `σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))`. (`w210520`) -/
def NfWittNullVanishing (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ nullFiltration (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeFieldClosure p)
      n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (l, q.2))
        (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, liftForm p _ _ (X (u j, i))) ^ g j) s,
    evalWitt (PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end IntegralBasisDefs

/-! ### Power Basis, Discriminant Norm, and Bézout Relation (`P.M61877`) -/

section PowerBasisDiscrBezout

open Polynomial

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M61877 · lines 11–35
private theorem aeval_eq_sum_fin {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S)
    (d : ℕ) (r : R[X]) (h : r.natDegree < d) :
    aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

private theorem eq_zero_of_natDegree_lt_of_aeval_eq_zero {d : ℕ} {θ : F}
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (r : ℚ[X]) (h : r.natDegree < d)
    (h0 : aeval θ r = 0) : r = 0 := by
  rw [aeval_eq_sum_fin θ d r h] at h0
  ext i
  rw [coeff_zero]
  by_cases hi : i < d
  · exact Fintype.linearIndependent_iff.1 hind _ h0 ⟨i, hi⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem ne_one_of_natDegree_pos {f : ℤ[X]} (h : 0 < f.natDegree) : f ≠ 1 := by
  rintro rfl
  simp at h

private theorem basis_repr_aeval_eq_coeff {d : ℕ} {θ : F} (b : Module.Basis (Fin d) ℚ F)
    (hb : ∀ a, b a = θ ^ (a : ℕ)) (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) :
    b.repr (aeval θ r) i = r.coeff i := by
  rw [aeval_eq_sum_fin θ d r h]
  simp_rw [← hb, ← Int.cast_smul_eq_zsmul ℚ, b.repr_sum_self]

-- Project 11 · P.M61877 · lines 37–143
omit [NumberField F] in
/-- Coercion of `aeval θ p` for an integer polynomial `p` and `θ : 𝓞 F`. (`w219833`) -/
theorem coe_aeval_intPoly (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p :=
  (aeval_algebraMap_apply F θ p).symm

/-- Lift `ℤ`-linear independence of powers of `θ : 𝓞 F` to `ℚ`-linear independence in `F`.
(`w011639`) -/
theorem linearIndependent_rat_pow_of_int (d : ℕ) (θ : 𝓞 F)
    (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
  simpa [Function.comp_def] using hind.map' (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap
    (LinearMap.ker_eq_bot.2 RingOfIntegers.coe_injective)

/-- Minimal polynomial of `θ : F` over `ℚ` equals `f.map (algebraMap ℤ ℚ)` when `f(θ) = 0` and
powers `1, θ, ..., θ^(d-1)` are linearly independent. (`w474095`) -/
theorem minpoly_eq_map_of_linearIndependent (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (hfMonic : f.Monic) (hfDeg : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := .of_finite ℚ θ
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ θ (by rwa [aeval_map_algebraMap])
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hfMonic.map _) hdvd ?_).symm
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hfDeg]
  by_contra! hlt
  exact minpoly.ne_zero hint (eq_zero_of_natDegree_lt_of_aeval_eq_zero hind _ hlt (minpoly.aeval ℚ θ))

/-- Construct a `PowerBasis ℚ F` from `ℚ`-linearly independent powers `θ^0, ..., θ^(d-1)`.
(`w595849`) -/
def powerBasisOfLinearIndependent (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (hdPos : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, hdPos⟩⟩
    basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

/-- Basis evaluation `powerBasisOfLinearIndependent.basis a = θ ^ (a : ℕ)`. (`w603551`) -/
theorem powerBasisOfLinearIndependent_apply (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (hdPos : 0 < d) (a : Fin d) :
    (powerBasisOfLinearIndependent d θ hind hd hdPos).basis a = θ ^ (a : ℕ) :=
  (powerBasisOfLinearIndependent d θ hind hd hdPos).basis_eq_pow a

/-- Discriminant formula for `powerBasisOfLinearIndependent` in terms of `Algebra.norm ℚ (f'(θ))`.
(`w628585`) -/
theorem discr_powerBasisOfLinearIndependent (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (hdPos : 0 < d) (f : ℤ[X]) (hfMonic : f.Monic) (hfDeg : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (powerBasisOfLinearIndependent d θ hind hd hdPos).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  have hgen : (powerBasisOfLinearIndependent d θ hind hd hdPos).gen = θ := rfl
  rw [Algebra.discr_powerBasis_eq_norm, hd, hgen,
    minpoly_eq_map_of_linearIndependent d θ hind f hfMonic hfDeg hf,
    derivative_map, aeval_map_algebraMap]

/-- Any `x : 𝓞 F` multiplied by the power-basis discriminant `Δ` lies in `ℤ[θ]` of degree `< d`.
(`w858895`) -/
theorem exists_discr_mul_eq_sum_pow (d : ℕ) (θ : 𝓞 F)
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdPos : 0 < d) (f : ℤ[X]) (hfMonic : f.Monic)
    (hfDeg : f.natDegree = d) (hf : aeval θ f = 0) (Δ : ℤ)
    (hΔ : (Δ : ℚ) = Algebra.discr ℚ (powerBasisOfLinearIndependent d (θ : F) hind hd hdPos).basis)
    (x : 𝓞 F) :
    ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ
    (B := powerBasisOfLinearIndependent d (θ : F) hind hd hdPos) (RingOfIntegers.isIntegral_coe θ)
    (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  replace hp : aeval (θ : F) p =
      Algebra.discr ℚ (powerBasisOfLinearIndependent d (θ : F) hind hd hdPos).basis • (x : F) := hp
  have hlt : (p %ₘ f).natDegree < d :=
    (natDegree_modByMonic_lt p hfMonic (ne_one_of_natDegree_pos (by omega))).trans_eq hfDeg
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← aeval_eq_sum_fin θ d _ hlt, aeval_modByMonic_eq_self_of_root hf]
  apply RingOfIntegers.ext
  rw [coe_aeval_intPoly, hp, ← hΔ, Algebra.smul_def, map_intCast]
  simp

private def derivMulMatrix (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

/-- Explicit integer `N = Algebra.norm ℚ (f'(θ))` together with Bézout polynomials `A * f + B * f' = N`.
(`w990415`) -/
theorem exists_int_norm_derivative_and_bezout (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (hdPos : 0 < d) (f : ℤ[X]) (hfMonic : f.Monic) (hfDeg : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin d) ℚ F, ∀ a, b a = θ ^ (a : ℕ) :=
    ⟨_, powerBasisOfLinearIndependent_apply d θ hind hd hdPos⟩
  set M := derivMulMatrix d f
  have hf1 := ne_one_of_natDegree_pos (f := f) (by omega)
  have hM : Algebra.leftMulMatrix b (aeval θ (derivative f)) = M.map (algebraMap ℤ ℚ) := by
    ext i j
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) =
        aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [aeval_modByMonic_eq_self_of_root hf, map_mul, map_pow, aeval_X]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j, e,
      basis_repr_aeval_eq_coeff b hb _ ((natDegree_modByMonic_lt _ hfMonic hf1).trans_eq hfDeg)]
    rfl
  have hP : aeval (aeval θ (derivative f)) M.charpoly = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    apply Algebra.leftMulMatrix_injective b
    rw [← aeval_algHom_apply, map_zero, hM, ← Matrix.charpoly_map, Matrix.aeval_self_charpoly]
  obtain ⟨g, hg⟩ : f ∣ derivative f * (divX M.charpoly).comp (derivative f) +
      C (M.charpoly.coeff 0) := by
    rw [← modByMonic_eq_zero_iff_dvd hfMonic]
    refine (Polynomial.map_eq_zero_iff (RingHom.injective_int (algebraMap ℤ ℚ))).1
      (eq_zero_of_natDegree_lt_of_aeval_eq_zero hind _ ?_ ?_)
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      exact (natDegree_modByMonic_lt _ hfMonic hf1).trans_eq hfDeg
    · rw [aeval_map_algebraMap, aeval_modByMonic_eq_self_of_root hf, ← hP]
      conv_rhs => rw [← X_mul_divX_add M.charpoly]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
  refine ⟨M.det, ?_, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX M.charpoly).comp (derivative f)), ?_⟩
  · rw [Algebra.norm_eq_matrix_det b, hM]
    exact RingHom.map_det (algebraMap ℤ ℚ) M
  · rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, C_mul]
    linear_combination (-C ((-1 : ℤ) ^ d)) * hg

end PowerBasisDiscrBezout

/-! ### Bounded Primitive Element and Minimal Polynomial (`P.M81874`) -/

section BoundedPrimitiveElement

-- Project 11 · P.M81874 · lines 13–88
private theorem one_le_abs_discr (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ |(discr F : ℝ)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_discrLogParam' (F : Type) [Field F] [NumberField F] :
    1 ≤ discrLogParam F := by
  unfold discrLogParam
  linarith [Real.log_nonneg (one_le_abs_discr F)]

private theorem log_max_one_le_of_house_le (d : ℕ) {A h : ℝ} (hA : 1 ≤ A)
    (hh : h ≤ Real.sqrt A * 2 ^ d + 2) : Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hsqrt : Real.sqrt A ≤ A := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hmax : max 1 h ≤ 2 ^ d * 4 * A := max_le (by nlinarith) (by nlinarith)
  have hlog := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  push_cast at hlog
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private theorem logHeight_le_baseBound_of_abs_le (d : ℕ) {c : ℤ} {H X : ℝ} (hH : 1 ≤ H)
    (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) (hX : Real.log H ≤ 2 * (d + 1) * X) (hX1 : 1 ≤ X) :
    integerLogHeight c ≤ nfBridgeBaseBound d * X := by
  have hmax : max 1 |(c : ℝ)| ≤ (2 * H) ^ d :=
    max_le (one_le_pow₀ (by linarith)) (by rwa [mul_pow, mul_comm])
  have hlog := Real.log_le_log (by positivity) hmax
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold integerLogHeight nfBridgeBaseBound
  push_cast
  calc Real.log (max 1 |(c : ℝ)|) ≤ d * (X + 2 * (d + 1) * X) := hlog.trans (by gcongr; linarith)
    _ = d * (2 * d + 3) * X := by ring
    _ ≤ 16 * (d + 1) ^ 3 * X := mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg hd 3, sq_nonneg (d : ℝ)]) (by linarith)

/-- Existence of a primitive algebraic integer `θ : 𝓞 F` with minimal-polynomial degree `d` and
bounded log-house `Real.log (max 1 (house θ)) ≤ 2 * (d + 1) * discrLogParam F`. (`w161535`) -/
theorem exists_integral_primitive_minpoly_deg_and_house_le (F : Type) [Field F] [NumberField F]
    (d : ℕ) (hd : Module.finrank ℚ F = d) :
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧
      Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogParam F := by
  obtain ⟨θ, hgen, hθ⟩ := exists_primitive_integral_element_house_le F
  refine ⟨θ, hd ▸ (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hgen, ?_⟩
  rw [hd] at hθ
  exact log_max_one_le_of_house_le d (one_le_abs_discr F) hθ

/-- Existence of the integral minimal polynomial `f` of `θ` with degree `d`, `ℤ`-linearly
independent powers, and coefficient log-height bounds. (`w234477`) -/
theorem exists_minpoly_int_bounds (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (hd : Module.finrank ℚ F = d) (hDeg : (minpoly ℚ (θ : F)).natDegree = d)
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogParam F) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧
      ∀ i, integerLogHeight (f.coeff i) ≤ nfBridgeBaseBound d * discrLogParam F := by
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have hmp : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmpDeg : (minpoly ℤ θ).natDegree = d := by
    rw [← hDeg, hmp, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      RingOfIntegers.minpoly_coe]
  have hli : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) := by
    have h := linearIndependent_pow (K := ℚ) (θ : F)
    rw [hDeg] at h
    refine LinearIndependent.of_comp (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap ?_
    convert (LinearIndependent.iff_fractionRing ℤ ℚ).2 h using 1
    ext a
    simp
  refine ⟨minpoly ℤ θ, minpoly.monic (RingOfIntegers.isIntegral θ), hmpDeg, minpoly.aeval ℤ θ,
    hli, fun i => ?_⟩
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [hmp, Polynomial.coeff_map, hd, RingOfIntegers.minpoly_coe, max_comm] at hc
  refine logHeight_le_baseBound_of_abs_le d (le_max_left _ _) ?_ hθ (one_le_discrLogParam' F)
  have hc' : |((minpoly ℤ θ).coeff i : ℝ)| ≤ max 1 (house (θ : F)) ^ d * d.choose (d / 2) := by
    simpa [Int.norm_eq_abs, house] using hc
  refine hc'.trans ?_
  gcongr
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

end BoundedPrimitiveElement

/-! ### Discriminant Height Bound via Derivative Norm (`P.M93626`) -/

section DiscrHeightBound

open Polynomial

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M93626 · lines 16–88
private theorem one_le_discrLogParam_local : 1 ≤ discrLogParam F :=
  one_le_discrLogParam' F

private theorem abs_algebraNorm_le_house_pow_local (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← prod_embeddings_norm_eq_abs_algebraNorm, ← card_algHom_complex,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem abs_coeff_le_of_minpoly {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (hfMin : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [hfMin, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem house_aeval_derivative_le (θ : F) (f : ℤ[X]) {d : ℕ} (hfDeg : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem logHeight_norm_le_cubic {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (hlogH : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    integerLogHeight N ≤ 4 * (d + 1) ^ 3 * L := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le hd1 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have hlogPow : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have hlogd : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsum : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left hlogH (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ d)]
  calc integerLogHeight N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [hlogPow]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

-- Project 11 · P.M93626 · lines 89–128
/-- Existence of nonzero `Δ : ℤ` with Bézout relation, bounded `integerLogHeight Δ`, and coordinate
decomposition `Δ * x = ∑ a, v a • θ ^ a` for every `x : 𝓞 F`. (`w625975`) -/
theorem exists_discr_bezout_and_coord_witness (F : Type) [Field F] [NumberField F] (d : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (hfMonic : f.Monic)
    (hfDeg : f.natDegree = d) (hfRoot : Polynomial.aeval θ f = 0)
    (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogParam F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      integerLogHeight Δ ≤ 4 * (d + 1) ^ 3 * discrLogParam F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hdPos : 0 < d := hd ▸ Module.finrank_pos
  have hQ := linearIndependent_rat_pow_of_int d θ hind
  have hfRootF : aeval (θ : F) f = 0 := by rw [← coe_aeval_intPoly, hfRoot]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    exists_int_norm_derivative_and_bezout d (θ : F) hQ hd hdPos f hfMonic hfDeg hfRootF
  have hΔ : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (powerBasisOfLinearIndependent d (θ : F) hQ hd hdPos).basis := by
    rw [discr_powerBasisOfLinearIndependent d (θ : F) hQ hd hdPos f hfMonic hfDeg hfRootF, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    exists_discr_mul_eq_sum_pow d θ hQ hd hdPos f hfMonic hfDeg hfRoot _ hΔ⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (powerBasisOfLinearIndependent d (θ : F) hQ hd hdPos).basis
    rw [← hΔ] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have hderiv := house_aeval_derivative_le (θ : F) f hfDeg hdPos
      (abs_coeff_le_of_minpoly hd _ f (minpoly_eq_map_of_linearIndependent d (θ : F) hQ f
        hfMonic hfDeg hfRootF)) hH (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, coe_aeval_intPoly, hN]
    have hN' := abs_algebraNorm_le_house_pow_local (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, coe_aeval_intPoly, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) hderiv _)
    have hsign : integerLogHeight ((-1) ^ (d * (d - 1) / 2) * N) = integerLogHeight N := by
      simp only [integerLogHeight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hsign]
    exact logHeight_norm_le_cubic hdPos hH one_le_discrLogParam_local hθ hN'

end DiscrHeightBound

/-! ### Coordinate Log-Height Bound (`P.M68901`) -/

section CoordinateLogHeightBound

open Polynomial

-- Project 11 · P.M68901 · lines 12–130
/-- Cramer's-rule / adjugate log-height bound on the basis coordinates `v a` of `(Δ : 𝓞 F) * x =
∑ a, v a • θ ^ a`. (`w430114`) -/
theorem integerLogHeight_integral_coord_le (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (_f : Polynomial ℤ) (Δ : ℤ) (hd : Module.finrank ℚ F = d) (_hfMonic : _f.Monic)
    (_hfDeg : _f.natDegree = d) (_hfRoot : Polynomial.aeval θ _f = 0)
    (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogParam F) (_hΔ : Δ ≠ 0)
    (hΔBound : integerLogHeight Δ ≤ 4 * (d + 1) ^ 3 * discrLogParam F) (x : 𝓞 F) (v : Fin d → ℤ)
    (hv : (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)) (a : Fin d) :
    integerLogHeight (v a) ≤ Real.log (max 1 (house (x : F))) + nfBridgeBaseBound d *
        discrLogParam F := by
  set H : ℝ := max 1 (house (θ : F))
  set X : ℝ := max 1 (house (x : F))
  set C : ℝ := max 1 |(Δ : ℝ)|
  have hH : 1 ≤ H := le_max_left _ _
  have hX : 1 ≤ X := le_max_left _ _
  have hC : 1 ≤ C := le_max_left _ _
  have hQ : LinearIndependent ℚ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
    convert hind.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F)) using 1
    ext j
    simp
  have : Nonempty (Fin d) := ⟨a⟩
  let b : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hQ
    (by rw [Fintype.card_fin, hd])
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hd, Fintype.card_fin])
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => e i ((θ : F) ^ (j : ℕ))
  have hb : ⇑b = fun j : Fin d => (θ : F) ^ (j : ℕ) :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have hemb : Algebra.embeddingsMatrixReindex ℚ ℂ b e = M.transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, M, hb]
  rw [hemb, Matrix.det_transpose] at hdisc
  have hint : IsIntegral ℤ (Algebra.discr ℚ b) := Algebra.discr_isIntegral ℚ fun j => by
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe θ).pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b (by rw [← hn]; simp)
  have hdet1 : 1 ≤ ‖M.det‖ := by
    have h2 : ‖M.det‖ ^ 2 = |(n : ℝ)| := by
      rw [← norm_pow, ← hdisc, ← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith [norm_nonneg M.det]
  have hmulVec : M.mulVec (fun j => (v j : ℂ)) = fun i => (Δ : ℂ) * e i (x : F) := by
    funext i
    have h := congrArg (fun y : 𝓞 F => e i (algebraMap (𝓞 F) F y)) hv
    simp only [map_mul, map_intCast, map_sum, zsmul_eq_mul, map_pow] at h
    change (Δ : ℂ) * e i (algebraMap (𝓞 F) F x) = _ at h
    simp [Matrix.mulVec, dotProduct, M, h, mul_comm]
  have hca : M.det * (v a : ℂ) = ∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F)) := by
    have h := congrFun (congrArg M.adjugate.mulVec hmulVec) a
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have hMij : ∀ i j, ‖M i j‖ ≤ H ^ d := fun i j => by
    simp only [M, Matrix.of_apply, map_pow, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_embedding_le_house _ _).trans
      (le_max_right _ _)) _).trans (pow_le_pow_right₀ hH j.isLt.le)
  have hadj : ∀ i, ‖M.adjugate a i‖ ≤ (d : ℝ) ^ d * (H ^ d) ^ d := fun i => by
    rw [Matrix.adjugate_apply]
    refine (norm_det_le_factorial_mul_pow (M.updateRow i (Pi.single a 1)) (H ^ d) fun k l => ?_).trans
      (by
        simp only [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow d)
          (pow_nonneg (pow_nonneg (zero_le_one.trans hH) d) d))
    rcases eq_or_ne k i with rfl | hk
    · rw [Matrix.updateRow_self]
      exact (by by_cases hl : l = a <;> simp [hl] : ‖(Pi.single a 1 : Fin d → ℂ) l‖ ≤ 1).trans
        (one_le_pow₀ hH)
    · rw [Matrix.updateRow_ne hk]
      exact hMij k l
  have hrhs : ∀ i, ‖(Δ : ℂ) * e i (x : F)‖ ≤ C * X := fun i => by
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (le_max_right _ _) ((norm_embedding_le_house _ _).trans (le_max_right _ _))
      (norm_nonneg _) (by positivity)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast a.pos
  have hbound : max 1 |(v a : ℝ)| ≤ d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ (one_le_pow₀ hH))))
      (one_le_mul_of_one_le_of_one_le hC hX)) ?_
    calc |(v a : ℝ)| ≤ ‖M.det‖ * |(v a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hdet1
      _ = ‖∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖ := by
        rw [← hca, norm_mul, Complex.norm_intCast]
      _ ≤ ∑ _i : Fin d, (d : ℝ) ^ d * (H ^ d) ^ d * (C * X) :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (hadj i) (hrhs i) (norm_nonneg _) (by positivity)
      _ = d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X) := by simp [mul_assoc]
  have hL : 1 ≤ discrLogParam F := by
    have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    simp only [discrLogParam]
    linarith [Real.log_nonneg h]
  have hdPos : (0 : ℝ) < d := by linarith
  have hP : 0 < (d : ℝ) ^ d * (H ^ d) ^ d := by
    have : 0 < H := by linarith
    positivity
  have hlogProd : Real.log (d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X)) =
      Real.log d + (d * Real.log d + d * (d * Real.log H)) + (Real.log C + Real.log X) := by
    rw [Real.log_mul (by positivity) (by nlinarith), Real.log_mul hdPos.ne' hP.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by linarith) (by linarith),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have hlogBound := (Real.log_le_log (by positivity) hbound).trans_eq hlogProd
  have hlogd : Real.log d ≤ d := (Real.log_le_sub_one_of_pos hdPos).trans (by linarith)
  have t1 : (d : ℝ) * Real.log d ≤ d * d := mul_le_mul_of_nonneg_left hlogd hdPos.le
  have t2 : (d : ℝ) * (d * Real.log H) ≤ d * (d * (2 * (d + 1) * discrLogParam F)) := by gcongr
  have hlogC : Real.log C ≤ 4 * (d + 1) ^ 3 * discrLogParam F := hΔBound
  change Real.log (max 1 |(v a : ℝ)|) ≤ _
  simp only [nfBridgeBaseBound]
  push_cast
  nlinarith [mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3) (sub_nonneg.2 hL),
    mul_nonneg (mul_nonneg hdPos.le hdPos.le) (sub_nonneg.2 hL)]

end CoordinateLogHeightBound

/-! ### Existence of `IntegralBasisModel` (`P.M28071`) -/

section AssembleIntegralBasisModel

-- Project 11 · P.M28071 · lines 14–62
private theorem zero_le_discrLogParam (F : Type) [Field F] [NumberField F] :
    0 ≤ discrLogParam F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold discrLogParam
  linarith [Real.log_nonneg h]

private theorem four_cube_le_nfBridgeBaseBound (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ nfBridgeBaseBound d := by
  unfold nfBridgeBaseBound
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem two_succ_le_nfBridgeBaseBound (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ nfBridgeBaseBound d := by
  unfold nfBridgeBaseBound
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

/-- Every degree-`d` number field `F` admits an `IntegralBasisModel F d θ f Δ co`. (`w447804`) -/
theorem exists_integralBasisModel (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      IntegralBasisModel F d θ f Δ co := by
  obtain ⟨θ, hDeg, hθ⟩ := exists_integral_primitive_minpoly_deg_and_house_le F d hd
  obtain ⟨f, hfMonic, hfd, hfRoot, hind, hf⟩ := exists_minpoly_int_bounds F d θ hd hDeg hθ
  obtain ⟨Δ, hΔ, hbez, hΔBound, hcoords⟩ :=
    exists_discr_bezout_and_coord_witness F d θ f hd hfMonic hfd hfRoot hind hθ
  choose c hc using hcoords
  have hadd (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := zero_le_discrLogParam F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c hadd,
    { finrank_eq := hd
      monic := hfMonic
      natDegree_eq := hfd
      aeval_eq_zero := hfRoot
      linearIndependent := hind
      bezout := hbez
      ne_zero := hΔ
      logHeight_discr_le := hΔBound.trans <|
        mul_le_mul_of_nonneg_right (four_cube_le_nfBridgeBaseBound d) hL
      logHeight_coeff_le := hf
      logHouse_gen_le := hθ.trans <|
        mul_le_mul_of_nonneg_right (two_succ_le_nfBridgeBaseBound d) hL
      mul_discr_eq := hc
      logHeight_coord_le := fun x a =>
        integerLogHeight_integral_coord_le F d θ f Δ hd hfMonic hfd hfRoot hind hθ hΔ hΔBound
          x (c x) (hc x) a }⟩

end AssembleIntegralBasisModel

end MordellPlaneCurvesReading.Arith
