import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.ValuationCore

/-!
# Integral Model Helpers (Part 1)

Reading edition of project 11:
- `P.M20549` (lines 8–20): conversion `bivariateToNestedPoly` from `MvPolynomial (Fin 2) R` to
  `R[X][X]`, shifted reciprocal polynomial `shiftedReciprocalPoly`, and monic shifted reciprocal
  `monicShiftedReciprocal`
- `P.M00168` (lines 10–138): chart construction `exists_curveModel_inv_sub_of_irreducible`,
  generator preservation `adjoin_inv_sub_mul_eq_top`, and separability
  `separable_map_of_monic_eval₂_eq_zero`
- `P.M02311` (lines 8–117): integral scaling `exists_integral_scaling_of_totalDegree_le` with
  bounded log-houses
- `P.M21133` (lines 8–77): positive `y`-degree `natDegree_bivariateToNestedPoly_pos` and
  nonvanishing fiber specialization `bivariateToNestedPoly_map_eval_ne_zero`
- `P.M89522` (lines 8–179): degree bounds, monicity, and evaluation identities for
  `monicShiftedReciprocal`
- `P.M42711` (lines 12–151): `exists_small_separable_specialization` finding a small integer
  shift `e ≤ 2 * δ ^ 2 + δ` with nonvanishing leading coefficient and separable specialization
- `P.M73084` (lines 9–330): root height bounds `absoluteLogHeight_le_sum_support_of_root`,
  reciprocal-shift height `absoluteLogHeight_natCast_add_inv_le`, and coordinate height transfer
  `absoluteLogHeight_coord_le_of_eval_ne_zero`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module
open scoped IntermediateField.algebraAdjoinAdjoin

-- Project 11 · P.M20549 · lines 8–20
section BivariateTransforms

variable {R : Type*} [CommRing R]

/-- View a bivariate polynomial `G(X₀, X₁)` as a univariate polynomial in `X₁` over `R[X₀]`. -/
def bivariateToNestedPoly (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

/-- Shifted reciprocal polynomial `t ^ δ * p(e + t⁻¹)` in `t`. -/
def shiftedReciprocalPoly (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

/-- Monic polynomial obtained from `bivariateToNestedPoly G` by substituting `X₀ = e + t⁻¹`
and scaling the second variable by `leadingCoeff(x) * t ^ δ`. -/
def monicShiftedReciprocal (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (bivariateToNestedPoly G).natDegree + ∑ j ∈ Finset.range (bivariateToNestedPoly G).natDegree,
    C (shiftedReciprocalPoly δ e ((bivariateToNestedPoly G).coeff j) *
      shiftedReciprocalPoly δ e (bivariateToNestedPoly G).leadingCoeff ^
        ((bivariateToNestedPoly G).natDegree - 1 - j)) * X ^ j

end BivariateTransforms

-- Project 11 · P.M00168 · lines 10–26
section BivariateNestedEquiv

variable {R : Type*} [CommRing R]

private def nestedPolyToBivariate : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def bivariateNestedEquiv : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X])
    nestedPolyToBivariate
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [nestedPolyToBivariate])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [nestedPolyToBivariate]
      · fin_cases i <;> simp [nestedPolyToBivariate])

private theorem bivariateNestedEquiv_apply (G : MvPolynomial (Fin 2) R) :
    bivariateNestedEquiv G = bivariateToNestedPoly G := rfl

end BivariateNestedEquiv

-- Project 11 · P.M00168 · lines 29–138
section ReciprocalChart

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem eval₂_bivariateToNestedPoly_aeval (x y : Ω)
    (G : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (bivariateToNestedPoly G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [bivariateToNestedPoly]
  | add p q hp hq => simp_all [bivariateToNestedPoly]
  | mul_X p i hp => fin_cases i <;> simp_all [bivariateToNestedPoly]

private theorem integral_and_finrank_of_irreducible_bivariate
    (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω)
    (hx : Transcendental AlgebraicNumbers x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral AlgebraicNumbers⟮x⟯ y ∧
      finrank AlgebraicNumbers⟮x⟯ AlgebraicNumbers⟮x⟯⟮y⟯ =
        (bivariateToNestedPoly F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin AlgebraicNumbers {x}) :=
    hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental AlgebraicNumbers x hx
  let φ := (bivariateToNestedPoly F).map
    (e : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {x})
  have hPhiIrr : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (bivariateToNestedPoly F) from rfl,
      MulEquiv.irreducible_iff, ← bivariateNestedEquiv_apply, MulEquiv.irreducible_iff]
    exact hirr
  have hPhiDeg : φ.natDegree = (bivariateToNestedPoly F).natDegree :=
    natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← eval₂_bivariateToNestedPoly_aeval] at hF'
  have hDegNe : (bivariateToNestedPoly F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (bivariateToNestedPoly F).coeff 0 = 0 :=
      transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply bivariateNestedEquiv.injective
    rw [bivariateNestedEquiv_apply, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := hPhiIrr.isPrimitive (by rwa [hPhiDeg])
  let ψ := φ.map (algebraMap (Algebra.adjoin AlgebraicNumbers {x}) AlgebraicNumbers⟮x⟯)
  have hPsiIrr : Irreducible ψ :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := AlgebraicNumbers⟮x⟯)).1 hPhiIrr
  have hPsiDeg : ψ.natDegree = (bivariateToNestedPoly F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ AlgebraicNumbers⟮x⟯), hPhiDeg]
  have hcomp :
      ((algebraMap AlgebraicNumbers⟮x⟯ Ω).comp
        (algebraMap (Algebra.adjoin AlgebraicNumbers {x}) AlgebraicNumbers⟮x⟯)).comp
        (e : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {x}) =
        (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have hEvalZero : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral AlgebraicNumbers⟮x⟯ y :=
    (show IsAlgebraic AlgebraicNumbers⟮x⟯ y from ⟨ψ, hPsiIrr.ne_zero, hEvalZero⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible hPsiIrr hEvalZero,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hPsiIrr.ne_zero)), hPsiDeg]

/-- Construct a `CurveModel` with parameter `(x - e)⁻¹` from an irreducible bivariate relation. -/
theorem exists_curveModel_inv_sub_of_irreducible
    (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) (e : AlgebraicNumbers)
    (hx : Transcendental AlgebraicNumbers x) (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : CurveModel Ω,
      C.t = (x - algebraMap AlgebraicNumbers Ω e)⁻¹ ∧
        C.deg = (bivariateToNestedPoly F).natDegree := by
  set t := (x - algebraMap AlgebraicNumbers Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap AlgebraicNumbers Ω e := by simp [t]
  have heq : AlgebraicNumbers⟮t⟯ = AlgebraicNumbers⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers x)
        (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self AlgebraicNumbers t))
        (IntermediateField.algebraMap_mem _ e)
  have htTrans : Transcendental AlgebraicNumbers t := fun h =>
    hx (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, hfin⟩ := integral_and_finrank_of_irreducible_bivariate F x y hx hF hirr
  have htop : AlgebraicNumbers⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers), adjoin_simple_adjoin_simple, hgen]
  have hOmegaFin : FiniteDimensional AlgebraicNumbers⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have hOmegaRank : finrank AlgebraicNumbers⟮x⟯ Ω = (bivariateToNestedPoly F).natDegree := by
    rw [← finrank_top', ← htop, hfin]
  have hfinT : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω := by rw [heq]; exact hOmegaFin
  have hrank : finrank AlgebraicNumbers⟮t⟯ Ω = (bivariateToNestedPoly F).natDegree := by
    rw [heq]; exact hOmegaRank
  have : FunctionField.HasParameter AlgebraicNumbers Ω := ⟨⟨t, htTrans, hfinT⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  have hsep : FunctionField.isSeparatingParameter AlgebraicNumbers t := ⟨htTrans, inferInstance⟩
  exact ⟨⟨t, htTrans, hfinT, FunctionField.dualDerivation AlgebraicNumbers t,
    FunctionField.deriv_self_of_separating hsep⟩, rfl, hrank⟩

/-- Replacing generators `(x, y)` by `((x - e)⁻¹, a * y)` for `0 ≠ a ∈ AlgebraicNumbers⟮x⟯`
preserves generation of `Ω`. -/
theorem adjoin_inv_sub_mul_eq_top (x y a : Ω) (e : AlgebraicNumbers)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (ha : a ≠ 0) (hax : a ∈ AlgebraicNumbers⟮x⟯) :
    AlgebraicNumbers⟮(x - algebraMap AlgebraicNumbers Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := AlgebraicNumbers⟮(x - algebraMap AlgebraicNumbers Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap AlgebraicNumbers Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by
    simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have haL : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem haL) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

/-- A monic polynomial over `AlgebraicNumbers[X]` of degree `C.deg` satisfied by a primitive
generator `y₁` maps to a separable polynomial over `Ω`. -/
theorem separable_map_of_monic_eval₂_eq_zero (C : CurveModel Ω)
    (p : AlgebraicNumbers[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (hdeg : p.natDegree = C.deg)
    (hgen : AlgebraicNumbers⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  let f : AlgebraicNumbers[X] →+* AlgebraicNumbers⟮C.t⟯ :=
    (aeval (AdjoinSimple.gen AlgebraicNumbers C.t)).toRingHom
  have hf : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have haeval : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral AlgebraicNumbers⟮C.t⟯ y₁ := ⟨p.map f, hq, haeval⟩
  have htop : AlgebraicNumbers⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers), adjoin_simple_adjoin_simple, hgen]
  have hdegEq : (p.map f).natDegree = (minpoly AlgebraicNumbers⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, hdeg, CurveModel.deg, ← adjoin.finrank hint, htop, finrank_top']
  have hmin : p.map f = minpoly AlgebraicNumbers⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ haeval) hdegEq.le
  rw [← hf, ← Polynomial.map_map, hmin]
  exact (minpoly.irreducible hint).separable.map

end ReciprocalChart

-- Project 11 · P.M02311 · lines 8–117
section IntegralScaling

variable {K : Type} [Field K] [NumberField K]

private lemma log_max_one_house_le_logHeight₁ (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have hHouse : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [hHouse.symm]; exact house_nonneg c
  rw [hHouse, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma logHeight₁_eq_finrank_mul_absoluteLogHeight (c : K) :
    Height.logHeight₁ c = finrank ℚ K * absoluteLogHeight c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [absoluteLogHeight, mul_div_cancel₀ _ hd.ne']

private lemma card_support_le_sq_of_totalDegree_le {R : Type*} [CommSemiring R]
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ) :
    G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ m ∈ G.support, m 0 ≤ δ ∧ m 1 ≤ δ := by
    intro m hm
    have h := (MvPolynomial.le_totalDegree hm).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) ?_ ?_
        · intro m hm
          have := hle m hm
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

/-- Clear denominators of a bivariate polynomial `G` by a positive integer `m` with explicit
height and log-house bounds. -/
theorem exists_integral_scaling_of_totalDegree_le (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ) (hH : ∀ m, absoluteLogHeight (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)),
      0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ idx, Real.log (max 1 (house ((G₀.coeff idx : 𝓞 K) : K))) ≤
        2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n hn0 hnle hintCoeff using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have hCoeffH : ∀ idx, Height.logHeight₁ (G.coeff idx) ≤ finrank ℚ K * H := fun idx ↦ by
    rw [logHeight₁_eq_finrank_mul_absoluteLogHeight]
    exact mul_le_mul_of_nonneg_left (hH idx) hd
  have hLogN : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn0 c))) (hnle c)
  set m := ∏ idx ∈ G.support, n (G.coeff idx) with hm
  have hm0 : 0 < m := Finset.prod_pos fun idx _ ↦ Nat.pos_of_ne_zero (hn0 _)
  have hint : ∀ idx, IsIntegral ℤ ((m : K) * G.coeff idx) := by
    intro idx
    by_cases hmo : idx ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul,
        mul_comm ((n (G.coeff idx) : ℕ) : K), mul_assoc]
      exact (isIntegral_natCast _).mul (hintCoeff _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun idx ↦ ⟨(m : K) * G.coeff idx, hint idx⟩
  have ha : ∀ idx, ((a idx : 𝓞 K) : K) = m * G.coeff idx := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ idx ∈ G.support, MvPolynomial.monomial idx (a idx)
  have hG₀ : ∀ idx, ((G₀.coeff idx : 𝓞 K) : K) = m * G.coeff idx := by
    intro idx
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : idx ∈ G.support
    · rw [Finset.sum_eq_single_of_mem idx hmo fun b _ hb ↦ by
        simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have hLogM : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ idx ∈ G.support, Real.log (n (G.coeff idx)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun idx _ ↦ Nat.cast_ne_zero.mpr (hn0 _)
      _ ≤ ∑ _idx ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun idx _ ↦ (hLogN _).trans (hCoeffH idx)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_support_le_sq_of_totalDegree_le G hδ))
            (mul_nonneg hd hH0)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, hLogM, fun idx ↦ ?_⟩
  · ext idx
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ idx
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff idx)
    have hmax : max 1 ((m : ℝ) * house (G.coeff idx)) ≤ m * max 1 (house (G.coeff idx)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff idx))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have hLogMul : Real.log (max 1 ((m : ℝ) * house (G.coeff idx))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff idx))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_max_one_house_le_logHeight₁ (G.coeff idx)).trans (hCoeffH idx)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have hBound : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd hH0]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end IntegralScaling

-- Project 11 · P.M21133 · lines 8–77
section FiberNonvanishing

private theorem nestedPolyToBivariate_bivariateToNestedPoly {R : Type*} [CommRing R]
    (G : MvPolynomial (Fin 2) R) :
    nestedPolyToBivariate (bivariateToNestedPoly G) = G := by
  have h : nestedPolyToBivariate.comp
      (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [nestedPolyToBivariate]
    · intro j; fin_cases j <;> simp [nestedPolyToBivariate]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K]

/-- An irreducible genus `≥ 2` plane curve has positive degree in the second variable. -/
theorem natDegree_bivariateToNestedPoly_pos {G : MvPolynomial (Fin 2) K}
    {i : K →+* AlgebraicNumbers} (hG : IsHighGenusCurve (MvPolynomial.map i G)) :
    0 < (bivariateToNestedPoly G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : bivariateToNestedPoly G = C ((bivariateToNestedPoly G).coeff 0) :=
    eq_C_of_natDegree_eq_zero (by omega)
  set a := (bivariateToNestedPoly G).coeff 0
  have hGeq : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← nestedPolyToBivariate_bivariateToNestedPoly G, hc]
    simp [nestedPolyToBivariate]
  have key : ((MvPolynomial.aeval ![x, y] :
      MvPolynomial (Fin 2) AlgebraicNumbers →ₐ[AlgebraicNumbers] Ω) :
      MvPolynomial (Fin 2) AlgebraicNumbers →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) :
        AlgebraicNumbers[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← hGeq]
    exact hxy
  have hmap0 : a.map i = 0 := by
    by_contra hne
    exact hx ⟨_, hne, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp hmap0
  apply hirr.ne_zero
  rw [hGeq, ha0]
  simp

/-- Specializing `X₀ = x₀` in an irreducible genus `≥ 2` plane curve never produces the zero
polynomial in `X₁`. -/
theorem bivariateToNestedPoly_map_eval_ne_zero {G : MvPolynomial (Fin 2) K}
    {i : K →+* AlgebraicNumbers} (hG : IsHighGenusCurve (MvPolynomial.map i G)) (x₀ : K) :
    (bivariateToNestedPoly G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ bivariateToNestedPoly G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have hdvdG : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd nestedPolyToBivariate hdvd
    rw [nestedPolyToBivariate_bivariateToNestedPoly] at this
    simpa [nestedPolyToBivariate] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) hdvdG
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have hqNe : MvPolynomial.aeval ![x, y] q ≠ 0 :=
      (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap AlgebraicNumbers Ω (i x₀) = 0 := by
      simpa [hqNe] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end FiberNonvanishing

-- Project 11 · P.M89522 · lines 8–179
section ShiftedReciprocalProperties

section Ring

variable {R : Type*} [CommRing R]

private theorem bivariateToNestedPoly_eq_sum (G : MvPolynomial (Fin 2) R) :
    bivariateToNestedPoly G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [bivariateToNestedPoly, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem coeff_bivariateToNestedPoly (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (bivariateToNestedPoly G).coeff j =
      ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [bivariateToNestedPoly_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem add_le_totalDegree_of_mem_support {G : MvPolynomial (Fin 2) R}
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

/-- `bivariateToNestedPoly` commutes with mapping coefficients. -/
theorem bivariateToNestedPoly_map {S : Type*} [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    bivariateToNestedPoly (G.map f) = (bivariateToNestedPoly G).map (mapRingHom f) := by
  simp only [bivariateToNestedPoly]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Degree in `X₁` is bounded by `G.totalDegree`. -/
theorem natDegree_bivariateToNestedPoly_le (G : MvPolynomial (Fin 2) R) :
    (bivariateToNestedPoly G).natDegree ≤ G.totalDegree := by
  rw [bivariateToNestedPoly_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := add_le_totalDegree_of_mem_support hd; omega)

/-- Each coefficient polynomial in `X₀` of degree `j` in `X₁` has degree at most `δ - j`. -/
theorem natDegree_coeff_bivariateToNestedPoly_le {G : MvPolynomial (Fin 2) R} {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) (j : ℕ) :
    ((bivariateToNestedPoly G).coeff j).natDegree ≤ δ - j := by
  rw [coeff_bivariateToNestedPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans
      (by have := add_le_totalDegree_of_mem_support hd; omega)
  · simp

private theorem natDegree_shiftedReciprocalPoly_le (δ : ℕ) (e : R) (p : R[X]) :
    (shiftedReciprocalPoly δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hlin : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have hpow : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hlin)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
        natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le hpow))
          (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem coeff_sum_range_C_mul_X_pow (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem degree_sum_range_C_mul_X_pow_lt (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sum_range_C_mul_X_pow, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
/-- `monicShiftedReciprocal` is always monic. -/
theorem monic_monicShiftedReciprocal (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (monicShiftedReciprocal δ e G).Monic :=
  monic_X_pow_add (degree_sum_range_C_mul_X_pow_lt _ _)

/-- The `natDegree` of `monicShiftedReciprocal` equals `(bivariateToNestedPoly G).natDegree`. -/
theorem natDegree_monicShiftedReciprocal (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (monicShiftedReciprocal δ e G).natDegree = (bivariateToNestedPoly G).natDegree := by
  rw [monicShiftedReciprocal, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_range_C_mul_X_pow_lt _ _

/-- Coefficient degree bound in `t` for `monicShiftedReciprocal`. -/
theorem natDegree_coeff_monicShiftedReciprocal_le {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (_hδ : G.totalDegree ≤ δ) (i : ℕ) :
    ((monicShiftedReciprocal δ e G).coeff i).natDegree ≤
      δ * ((monicShiftedReciprocal δ e G).natDegree - i) := by
  rw [natDegree_monicShiftedReciprocal, monicShiftedReciprocal, coeff_add, coeff_X_pow,
    coeff_sum_range_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (natDegree_shiftedReciprocalPoly_le _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _
        (natDegree_shiftedReciprocalPoly_le _ _ _)))).trans ?_
    have : (bivariateToNestedPoly G).natDegree - i =
        ((bivariateToNestedPoly G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp

end Ring

private theorem eval₂_shiftedReciprocalPoly {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    {δ : ℕ} (e : R) {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (shiftedReciprocalPoly δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [shiftedReciprocalPoly, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem eval₂_bivariateToNestedPoly {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (x y : S) (G : MvPolynomial (Fin 2) R) :
    (bivariateToNestedPoly G).eval₂ (eval₂RingHom g x) y = MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (bivariateToNestedPoly G) = _
  rw [bivariateToNestedPoly, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a; simp
  · funext i; fin_cases i <;> simp

private theorem shifted_reciprocal_algebra_identity {S : Type*} [CommRing S] {N : ℕ}
    (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N +
        ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem eval₂_monicShiftedReciprocal {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (bivariateToNestedPoly G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (monicShiftedReciprocal δ e G).eval₂ (eval₂RingHom g t)
        ((bivariateToNestedPoly G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (bivariateToNestedPoly G).natDegree) *
        (bivariateToNestedPoly G).leadingCoeff.eval₂ g x ^
          ((bivariateToNestedPoly G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have hdeg : ∀ j, ((bivariateToNestedPoly G).coeff j).natDegree ≤ δ :=
    fun j => (natDegree_coeff_bivariateToNestedPoly_le hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (shiftedReciprocalPoly δ e ((bivariateToNestedPoly G).coeff j)).eval₂ g t =
      t ^ δ * ((bivariateToNestedPoly G).coeff j).eval₂ g x :=
    fun j => eval₂_shiftedReciprocalPoly g e (hdeg j) ht
  have hsN : (shiftedReciprocalPoly δ e (bivariateToNestedPoly G).leadingCoeff).eval₂ g t =
      t ^ δ * (bivariateToNestedPoly G).leadingCoeff.eval₂ g x :=
    eval₂_shiftedReciprocalPoly g e (hdeg _) ht
  rw [← eval₂_bivariateToNestedPoly, eval₂_eq_sum_range (p := bivariateToNestedPoly G),
    Finset.sum_range_succ, monicShiftedReciprocal]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact shifted_reciprocal_algebra_identity hN (t ^ δ) _ y
    (fun j => ((bivariateToNestedPoly G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- Evaluating `monicShiftedReciprocal δ e G₀` at `(t, leadingCoeff(x) * t ^ δ * y)` is a
nonzero-factor multiple of `G₀(x, y)` whenever `(x - e) * t = 1`. -/
theorem evalModel_monicShiftedReciprocal {L : Type} [Field L] (φ : K →+* L)
    (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ} (hδ : G₀.totalDegree ≤ δ)
    (hN : 0 < (bivariateToNestedPoly G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    evalModel φ t
        ((bivariateToNestedPoly G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x *
          t ^ δ * y)
        (monicShiftedReciprocal δ (e : 𝓞 K) G₀) =
      t ^ (δ * (bivariateToNestedPoly G₀).natDegree) *
        (bivariateToNestedPoly G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x ^
          ((bivariateToNestedPoly G₀).natDegree - 1) *
        MvPolynomial.eval₂ (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by
    rw [map_natCast]; exact ht
  exact eval₂_monicShiftedReciprocal _ G₀ hδ hN _ x y t hte

end ShiftedReciprocalProperties

-- Project 11 · P.M42711 · lines 12–151
section SeparableSpecialization

section Helpers

variable {S : Type*} [CommRing S]

private lemma natDegree_det_le_of_coeff_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n S[X]) (d : ℕ) (h : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, d := Finset.sum_le_sum (fun i _ => h _ _)
    _ = Fintype.card n * d := by simp

private lemma natDegree_resultant_le (f g : S[X][X]) (m n d : ℕ)
    (hf : ∀ k, (f.coeff k).natDegree ≤ d) (hg : ∀ k, (g.coeff k).natDegree ≤ d) :
    (resultant f g m n).natDegree ≤ (m + n) * d := by
  rw [resultant]
  refine (natDegree_det_le_of_coeff_le _ d (fun i j => ?_)).trans (by simp)
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg]

end Helpers

variable {K : Type} [Field K]

/-- Find a small integer shift `e ≤ 2 * δ ^ 2 + δ` at which the leading coefficient is nonzero
and the specialization of `bivariateToNestedPoly G₀` is separable over `K`. -/
theorem exists_small_separable_specialization (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (i : K →+* AlgebraicNumbers) (δ : ℕ) (hδ : G₀.totalDegree ≤ δ)
    (hirr : Irreducible (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) G₀))
    (hy : 0 < (bivariateToNestedPoly G₀).natDegree) :
    ∃ e : ℕ, e ≤ 2 * δ ^ 2 + δ ∧ (bivariateToNestedPoly G₀).leadingCoeff.eval (e : 𝓞 K) ≠ 0 ∧
      (((bivariateToNestedPoly G₀).map (evalRingHom (e : 𝓞 K))).map
        (algebraMap (𝓞 K) K)).Separable := by
  classical
  set A := bivariateToNestedPoly G₀ with hA
  set φ : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hφdef
  have hφ : Function.Injective φ := i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hMapInj : Function.Injective (mapRingHom φ) := map_injective φ hφ
  obtain ⟨B, hB⟩ : ∃ B : AlgebraicNumbers[X][X], B = A.map (mapRingHom φ) := ⟨_, rfl⟩
  have hBDeg : B.natDegree = A.natDegree := by
    rw [hB]; exact natDegree_map_eq_of_injective hMapInj A
  have hBIrr : Irreducible B := by
    have := (MulEquiv.irreducible_iff (bivariateNestedEquiv (R := AlgebraicNumbers))).mpr hirr
    rwa [show bivariateNestedEquiv (MvPolynomial.map φ G₀) = B from
      hB ▸ bivariateToNestedPoly_map φ G₀] at this
  have hprim : B.IsPrimitive := hBIrr.isPrimitive (by omega)
  have hBSep : (B.map (algebraMap AlgebraicNumbers[X]
      (FractionRing AlgebraicNumbers[X]))).Separable :=
    ((hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing AlgebraicNumbers[X])).mp hBIrr).separable
  have hψ : Function.Injective
      (algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X])) :=
    IsFractionRing.injective _ _
  have hResNe : resultant B (derivative B) ≠ 0 := by
    intro h0
    have h1 : resultant
          (B.map (algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X])))
          (derivative (B.map (algebraMap AlgebraicNumbers[X]
            (FractionRing AlgebraicNumbers[X])))) =
        algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X])
          (resultant B (derivative B)) := by
      rw [derivative_map, natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ,
        resultant_map_map]
    exact resultant_ne_zero _ _ hBSep (by rw [h1, h0, map_zero])
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant B (derivative B) le_rfl le_rfl
    (Or.inl (by omega))
  have hACoeffDeg : ∀ k, (A.coeff k).natDegree ≤ δ := fun k =>
    (natDegree_coeff_bivariateToNestedPoly_le hδ k).trans (Nat.sub_le δ k)
  have hADeg : A.natDegree ≤ δ := (natDegree_bivariateToNestedPoly_le G₀).trans hδ
  have hBCoeffDeg : ∀ k, (B.coeff k).natDegree ≤ δ := fun k => by
    rw [hB, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hACoeffDeg k)
  have hB'CoeffDeg : ∀ k, ((derivative B).coeff k).natDegree ≤ δ := fun k => by
    rw [coeff_derivative]
    have : ((k : AlgebraicNumbers[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_succ, natDegree_natCast]
    exact natDegree_mul_le.trans (by rw [this, add_zero]; exact hBCoeffDeg (k + 1))
  have hResDeg : (resultant B (derivative B)).natDegree ≤
      (A.natDegree + (A.natDegree - 1)) * δ := by
    refine (natDegree_resultant_le B (derivative B) _ _ δ hBCoeffDeg hB'CoeffDeg).trans ?_
    have := natDegree_derivative_le B
    exact Nat.mul_le_mul_right _ (by omega)
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hBLeadNe : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hBLeadDeg : B.leadingCoeff.natDegree ≤ δ := hBCoeffDeg _
  have hBLeadEq : B.leadingCoeff = A.leadingCoeff.map φ := by
    rw [hB, leadingCoeff_map_of_injective hMapInj, coe_mapRingHom]
  have hProdNe : B.leadingCoeff * resultant B (derivative B) ≠ 0 := mul_ne_zero hBLeadNe hResNe
  have hProdDeg : (B.leadingCoeff * resultant B (derivative B)).natDegree ≤ 2 * δ ^ 2 := by
    refine natDegree_mul_le.trans ?_
    have h2 : (A.natDegree + (A.natDegree - 1)) * δ + δ = 2 * A.natDegree * δ := by
      have : A.natDegree + (A.natDegree - 1) + 1 = 2 * A.natDegree := by omega
      rw [← this]
      ring
    have h3 : 2 * A.natDegree * δ ≤ 2 * δ ^ 2 := by
      rw [sq, mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right δ hADeg)
    linarith
  obtain ⟨e, he, hEvalNe⟩ : ∃ e ∈ Finset.range (2 * δ ^ 2 + δ + 1),
      (B.leadingCoeff * resultant B (derivative B)).eval (e : AlgebraicNumbers) ≠ 0 := by
    by_contra! h
    have hsub : (Finset.range (2 * δ ^ 2 + δ + 1)).image (Nat.cast : ℕ → AlgebraicNumbers) ⊆
        (B.leadingCoeff * resultant B (derivative B)).roots.toFinset := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hProdNe]
      exact h e he
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
    have h2 := (Multiset.toFinset_card_le _).trans
      (card_roots' (B.leadingCoeff * resultant B (derivative B)))
    linarith
  rw [eval_mul, mul_ne_zero_iff] at hEvalNe
  obtain ⟨hLeadEval, hResEval⟩ := hEvalNe
  refine ⟨e, Nat.lt_succ_iff.mp (Finset.mem_range.mp he), fun h0 => hLeadEval ?_, ?_⟩
  · rw [hBLeadEq, eval_map, ← map_natCast φ e, eval₂_at_apply, h0, map_zero]
  · rw [← separable_map i, Polynomial.map_map, Polynomial.map_map]
    have hcomp : (i.comp (algebraMap (𝓞 K) K)).comp (evalRingHom (e : 𝓞 K)) =
        (evalRingHom (e : AlgebraicNumbers)).comp (mapRingHom φ) := by
      refine RingHom.ext fun q => ?_
      simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom]
      rw [eval_map, ← map_natCast φ e, eval₂_at_apply]
      rfl
    rw [hcomp, ← Polynomial.map_map, ← hB]
    have hPQ' := congrArg (Polynomial.map (evalRingHom (e : AlgebraicNumbers))) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom] at hPQ'
    rw [← derivative_map] at hPQ'
    refine ⟨C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ *
        P.map (evalRingHom (e : AlgebraicNumbers)),
      C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ *
        Q.map (evalRingHom (e : AlgebraicNumbers)), ?_⟩
    have hc : C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ *
        C ((resultant B (derivative B)).eval (e : AlgebraicNumbers)) = (1 : AlgebraicNumbers[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hResEval, C_1]
    linear_combination
      C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ * hPQ' + hc

end SeparableSpecialization

-- Project 11 · P.M73084 · lines 9–330
section CoordinateHeightTransfer

private lemma abs_leadingCoeff_mul_max_le_arch {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {p : F[X]} (hp : p ≠ 0) {y : F} (h : p.eval y = 0) :
    v p.leadingCoeff * max (v y) 1 ≤ 2 * ⨆ k : Fin (p.natDegree + 1), v (p.coeff k) := by
  set n := p.natDegree
  set M := ⨆ k : Fin (n + 1), v (p.coeff k)
  have hM : ∀ k ≤ n, v (p.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v p.leadingCoeff ≤ M := hM n le_rfl
  have hleadPos : 0 < v p.leadingCoeff := v.pos (leadingCoeff_ne_zero.mpr hp)
  rcases le_or_gt (v y) 1 with hy | hy
  · rw [max_eq_right hy, mul_one]
    linarith
  · rw [max_eq_left hy.le]
    have hsum : p.leadingCoeff * y ^ n = -∑ i ∈ Finset.range n, p.coeff i * y ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v y
    have h1 : v p.leadingCoeff * r ^ n ≤ M * ∑ i ∈ Finset.range n, r ^ i := by
      calc v p.leadingCoeff * r ^ n = v (p.leadingCoeff * y ^ n) := by rw [map_mul, map_pow]
        _ = v (∑ i ∈ Finset.range n, p.coeff i * y ^ i) := by rw [hsum, AbsoluteValue.map_neg]
        _ ≤ ∑ i ∈ Finset.range n, v (p.coeff i * y ^ i) := v.sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, M * r ^ i := by
            gcongr with i hi
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_right (hM i (by simp at hi; omega)) (by positivity)
        _ = M * ∑ i ∈ Finset.range n, r ^ i := by rw [Finset.mul_sum]
    have hg := geom_sum_mul r n
    have hMPos : 0 < M := lt_of_lt_of_le hleadPos hlead
    have hrn : 0 < r ^ n := by positivity
    have h2 : v p.leadingCoeff * (r - 1) * r ^ n < M * r ^ n := by
      calc v p.leadingCoeff * (r - 1) * r ^ n = v p.leadingCoeff * r ^ n * (r - 1) := by ring
        _ ≤ M * (∑ i ∈ Finset.range n, r ^ i) * (r - 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = M * (r ^ n - 1) := by rw [mul_assoc, hg]
        _ < M * r ^ n := by nlinarith
    have h3 : v p.leadingCoeff * (r - 1) < M := lt_of_mul_lt_mul_right h2 hrn.le
    nlinarith

private lemma abs_leadingCoeff_mul_max_le_nonarch {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {p : F[X]} (hp : p ≠ 0) {y : F}
    (h : p.eval y = 0) :
    v p.leadingCoeff * max (v y) 1 ≤ ⨆ k : Fin (p.natDegree + 1), v (p.coeff k) := by
  set n := p.natDegree
  set M := ⨆ k : Fin (n + 1), v (p.coeff k)
  have hM : ∀ k ≤ n, v (p.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v p.leadingCoeff ≤ M := hM n le_rfl
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rcases le_or_gt (v y) 1 with hy | hy
  · rw [max_eq_right hy, mul_one]
    exact hlead
  · rw [max_eq_left hy.le]
    have hsum : p.leadingCoeff * y ^ n = -∑ i ∈ Finset.range n, p.coeff i * y ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v y
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
      rcases Nat.eq_zero_or_eq_succ_pred n with h0 | h0
      · rw [h0, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, neg_zero] at hsum
        exact absurd hsum hl
      · exact ⟨_, h0⟩
    have hne : (Finset.range n).Nonempty := ⟨0, by simp [hm]⟩
    have h1 : v p.leadingCoeff * (r * r ^ m) ≤ M * r ^ m := by
      calc v p.leadingCoeff * (r * r ^ m) = v (p.leadingCoeff * y ^ n) := by
            rw [map_mul, map_pow, hm, pow_succ, mul_comm (r ^ m) r]
        _ = v (∑ i ∈ Finset.range n, p.coeff i * y ^ i) := by rw [hsum, AbsoluteValue.map_neg]
        _ ≤ (Finset.range n).sup' hne (fun i => v (p.coeff i * y ^ i)) := hv.apply_sum_le_sup hne
        _ ≤ M * r ^ m := by
            refine Finset.sup'_le hne _ fun i hi => ?_
            have hi' : i ≤ m := by simp at hi; omega
            rw [map_mul, map_pow]
            exact mul_le_mul (hM i (by omega)) (pow_le_pow_right₀ hy.le hi') (by positivity)
              (lt_of_lt_of_le (v.pos hl) hlead).le
    have hrm : 0 < r ^ m := by positivity
    have : v p.leadingCoeff * r * r ^ m ≤ M * r ^ m := by rw [mul_assoc]; exact h1
    exact le_of_mul_le_mul_right this hrm

private lemma iSup_abs_smul_pair {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (c y : F) :
    ⨆ i, v ((c • ![y, 1]) i) = v c * max (v y) 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← Real.mul_iSup_of_nonneg (v.nonneg c)]
  congr 1
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp))

open Height AdmissibleAbsValues in
private lemma mulHeight₁_le_of_root {F : Type*} [Field F] [AdmissibleAbsValues F]
    {p : F[X]} (hp : p ≠ 0) {y : F} (h : p.eval y = 0) :
    mulHeight₁ y ≤ 2 ^ totalWeight F * mulHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) := by
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hx : (fun k : Fin (p.natDegree + 1) => p.coeff k) ≠ 0 := fun H => by
    have := congrFun H (Fin.last _)
    simp only [Fin.val_last, Pi.zero_apply] at this
    exact hl this
  have hy : p.leadingCoeff • ![y, 1] ≠ 0 := fun H => by simpa [hl] using congrFun H 1
  rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight _ hl, mulHeight_eq hy, mulHeight_eq hx]
  simp only [iSup_abs_smul_pair]
  rw [← mul_assoc]
  have harch :
      (archAbsVal.map fun v : AbsoluteValue F ℝ => v p.leadingCoeff * max (v y) 1).prod ≤
        2 ^ totalWeight F * (archAbsVal.map fun v : AbsoluteValue F ℝ =>
          ⨆ k : Fin (p.natDegree + 1), v (p.coeff k)).prod := by
    have h2 : (2 : ℝ) ^ totalWeight F =
        (archAbsVal.map fun _ : AbsoluteValue F ℝ => (2 : ℝ)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, totalWeight]
    rw [h2, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
      fun v _ => abs_leadingCoeff_mul_max_le_arch v hp h
  have hnon : ∏ᶠ v : nonarchAbsVal (K := F), v.val p.leadingCoeff * max (v.val y) 1 ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k : Fin (p.natDegree + 1), v.val (p.coeff k) :=
    finprod_le_finprod₀ (by fun_prop)
      (fun v => mul_nonneg (v.val.nonneg _) (le_max_of_le_right zero_le_one)) (by fun_prop) fun v =>
      abs_leadingCoeff_mul_max_le_nonarch (isNonarchimedean _ v.prop) hp h
  have h0 :
      0 ≤ (archAbsVal.map fun v : AbsoluteValue F ℝ => v p.leadingCoeff * max (v y) 1).prod :=
    Multiset.prod_map_nonneg fun v _ => mul_nonneg (v.nonneg _) (le_max_of_le_right zero_le_one)
  exact mul_le_mul harch hnon (finprod_nonneg fun _ => by positivity) (h0.trans harch)

open Height AdmissibleAbsValues Finset in
private lemma mulHeight_le_prod_mulHeight₁ {F : Type*} [Field F] [AdmissibleAbsValues F]
    {ι : Type*} [Fintype ι] (x : ι → F) : mulHeight x ≤ ∏ i, mulHeight₁ (x i) := by
  by_cases hx : x = 0
  · rw [hx, mulHeight_zero]
    exact one_le_prod₀ fun i _ => one_le_mulHeight₁ _
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  rw [mulHeight_eq hx]
  simp only [Height.mulHeight₁_eq]
  rw [prod_mul_distrib, ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod]
  gcongr
  · exact finprod_nonneg fun v => Real.iSup_nonneg fun i => v.val.nonneg _
  · exact Multiset.prod_map_nonneg fun v _ => prod_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg fun i => v.nonneg _)
      fun v _ => ciSup_le fun i => le_prod_max_one (mem_univ i) fun i => v (x i)
  · exact finprod_le_finprod₀ (by fun_prop) (fun v => Real.iSup_nonneg fun i => v.val.nonneg _)
      (by fun_prop) fun v => ciSup_le fun i => le_prod_max_one (mem_univ i) fun i => v.val (x i)

variable {K : Type} [Field K] [NumberField K]

open Height in
/-- Height bound for any root of a nonzero univariate polynomial over `K`. -/
theorem absoluteLogHeight_le_sum_support_of_root {p : K[X]} (hp : p ≠ 0) {y : K}
    (hy : p.eval y = 0) :
    absoluteLogHeight y ≤ ∑ i ∈ p.support, absoluteLogHeight (p.coeff i) + Real.log 2 := by
  have hb : mulHeight₁ y ≤
      2 ^ totalWeight K * ∏ k : Fin (p.natDegree + 1), mulHeight₁ (p.coeff k) :=
    (mulHeight₁_le_of_root hp hy).trans <| mul_le_mul_of_nonneg_left
      (mulHeight_le_prod_mulHeight₁ fun k : Fin (p.natDegree + 1) => p.coeff k) (by positivity)
  have hlog : logHeight₁ y ≤
      totalWeight K * Real.log 2 + ∑ k : Fin (p.natDegree + 1), logHeight₁ (p.coeff k) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    calc Real.log (mulHeight₁ y)
        ≤ Real.log (2 ^ totalWeight K * ∏ k : Fin (p.natDegree + 1), mulHeight₁ (p.coeff k)) :=
          Real.log_le_log (mulHeight₁_pos _) hb
      _ = totalWeight K * Real.log 2 + ∑ k : Fin (p.natDegree + 1), logHeight₁ (p.coeff k) := by
          rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun k _ =>
              mulHeight₁_ne_zero _),
            Real.log_pow, Real.log_prod fun k _ => mulHeight₁_ne_zero _]
          rfl
  have hsum : ∑ k : Fin (p.natDegree + 1), logHeight₁ (p.coeff k) =
      ∑ i ∈ p.support, logHeight₁ (p.coeff i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => logHeight₁ (p.coeff i))]
    refine (Finset.sum_subset (supp_subset_range_natDegree_succ) fun i _ hi => ?_).symm
    rw [notMem_support_iff.mp hi, logHeight₁_zero]
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [totalWeight_eq_finrank K, hsum] at hlog
  simp only [absoluteLogHeight]
  rw [← Finset.sum_div, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

open Height in
/-- Height bound for `(e : K) + t⁻¹` in terms of the height of `t`. -/
theorem absoluteLogHeight_natCast_add_inv_le (e : ℕ) (t : K) :
    absoluteLogHeight ((e : K) + t⁻¹) ≤ absoluteLogHeight t + Real.log (e + 1) + Real.log 2 := by
  have h1 := logHeight₁_add_le (e : K) t⁻¹
  rw [logHeight₁_inv, totalWeight_eq_finrank K] at h1
  have h2 : logHeight₁ (e : K) ≤ finrank ℚ K * Real.log (e + 1) := by
    have h := logHeight₁_sum_le (K := K) (Finset.range e) fun _ => 1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
      mul_zero, add_zero, totalWeight_eq_finrank K] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · exact Real.log_le_log (by exact_mod_cast he) (by linarith)
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [absoluteLogHeight]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

section Ring

variable {R : Type*} [CommRing R]

private lemma bivariateToNestedPoly_add (G G' : MvPolynomial (Fin 2) R) :
    bivariateToNestedPoly (G + G') = bivariateToNestedPoly G + bivariateToNestedPoly G' :=
  MvPolynomial.eval₂_add _ _

private lemma bivariateToNestedPoly_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    bivariateToNestedPoly (MvPolynomial.monomial d c) = C (C c * X ^ d 0) * X ^ d 1 := by
  rw [bivariateToNestedPoly, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
  simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_pow]
  ring

/-- Coefficient `(j, k)` of `bivariateToNestedPoly G` equals `G.coeff (single 0 k + single 1 j)`. -/
theorem coeff_coeff_bivariateToNestedPoly (G : MvPolynomial (Fin 2) R) (j k : ℕ) :
    ((bivariateToNestedPoly G).coeff j).coeff k =
      G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  induction G using MvPolynomial.induction_on' with
  | monomial d c =>
    have key : d = Finsupp.single 0 k + Finsupp.single 1 j ↔ k = d 0 ∧ j = d 1 :=
      ⟨fun h => by simp [h], fun ⟨hk, hj⟩ => by ext i; fin_cases i <;> simp [hk, hj]⟩
    rw [bivariateToNestedPoly_monomial, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    simp only [key]
    by_cases hj : j = d 1 <;> by_cases hk : k = d 0 <;> simp [hj, hk]
  | add p q hp hq => simp [bivariateToNestedPoly_add, hp, hq]

private lemma eval_map_evalRingHom_bivariateToNestedPoly (G : MvPolynomial (Fin 2) R) (a b : R) :
    ((bivariateToNestedPoly G).map (evalRingHom a)).eval b = MvPolynomial.eval ![a, b] G := by
  induction G using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [bivariateToNestedPoly_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
    simp [mul_assoc]
  | add p q hp hq =>
    rw [bivariateToNestedPoly_add, Polynomial.map_add, eval_add, hp, hq, map_add]

private lemma coeff_eq_zero_of_add_gt_totalDegree {G : MvPolynomial (Fin 2) R} {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) {a b : ℕ} (hab : δ < a + b) :
    G.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
  by_contra h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl] at this
  omega

private lemma eval_coeff_bivariateToNestedPoly {G : MvPolynomial (Fin 2) R} {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) (j : ℕ) (a : R) :
    ((bivariateToNestedPoly G).coeff j).eval a =
      ∑ k ∈ Finset.range (δ + 1), G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) * a ^ k := by
  have hdeg : ((bivariateToNestedPoly G).coeff j).natDegree < δ + 1 :=
    Nat.lt_succ_of_le <| natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_coeff_bivariateToNestedPoly]
      exact coeff_eq_zero_of_add_gt_totalDegree hδ (by omega)
  rw [eval_eq_sum_range' hdeg]
  simp_rw [coeff_coeff_bivariateToNestedPoly]

end Ring

open Height in
/-- Bound the height of both coordinates of a point `P` on `G = 0` in terms of `P 0`. -/
theorem absoluteLogHeight_coord_le_of_eval_ne_zero (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ) (hH : ∀ m, absoluteLogHeight (G.coeff m) ≤ H)
    (P : Fin 2 → K) (hP : MvPolynomial.eval P G = 0)
    (hFiber : (bivariateToNestedPoly G).map (evalRingHom (P 0)) ≠ 0) (j : Fin 2) :
    absoluteLogHeight (P j) ≤ (δ + 2) ^ 4 * (H + 1 + absoluteLogHeight (P 0)) := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hhtNonneg : ∀ z : K, 0 ≤ absoluteLogHeight z :=
    fun z => div_nonneg (zero_le_logHeight₁ z) hd.le
  have hH0 : 0 ≤ H := (hhtNonneg _).trans (hH 0)
  set h := absoluteLogHeight (P 0) with hh
  have hh0 : 0 ≤ h := hhtNonneg _
  have hD : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hPow4 : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := one_le_pow₀ (by linarith)
  fin_cases j
  · change h ≤ _
    nlinarith
  change absoluteLogHeight (P 1) ≤ _
  set q := (bivariateToNestedPoly G).map (evalRingHom (P 0)) with hq
  have hqEval : q.eval (P 1) = 0 := by
    rw [hq, eval_map_evalRingHom_bivariateToNestedPoly]
    convert hP
    ext i
    fin_cases i <;> rfl
  have hcoeff : ∀ i, q.coeff i = ∑ k ∈ Finset.range (δ + 1),
      G.coeff (Finsupp.single 0 k + Finsupp.single 1 i) * P 0 ^ k := fun i => by
    rw [hq, coeff_map, coe_evalRingHom, eval_coeff_bivariateToNestedPoly hδ]
  have hL : ∀ m, logHeight₁ (G.coeff m) ≤ finrank ℚ K * H := fun m => by
    have := hH m
    rwa [absoluteLogHeight, div_le_iff₀ hd, mul_comm] at this
  have hx : logHeight₁ (P 0) = finrank ℚ K * h := by
    rw [hh, absoluteLogHeight, mul_div_cancel₀ _ hd.ne']
  have hCoeffHt : ∀ i, absoluteLogHeight (q.coeff i) ≤
      Real.log (δ + 1) + (δ + 1) * (H + δ * h) := fun i => by
    have h1 := logHeight₁_sum_le (K := K) (Finset.range (δ + 1))
      fun k => G.coeff (Finsupp.single 0 k + Finsupp.single 1 i) * P 0 ^ k
    have h2 : ∀ k ∈ Finset.range (δ + 1),
        logHeight₁ (G.coeff (Finsupp.single 0 k + Finsupp.single 1 i) * P 0 ^ k) ≤
          finrank ℚ K * (H + δ * h) := fun k hk => by
      have hk' : (k : ℝ) ≤ δ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc _ ≤ logHeight₁ (G.coeff (Finsupp.single 0 k + Finsupp.single 1 i)) +
              logHeight₁ (P 0 ^ k) := logHeight₁_mul_le _ _
        _ ≤ finrank ℚ K * H + δ * (finrank ℚ K * h) := by
            rw [logHeight₁_pow, hx]
            gcongr
            exact hL _
        _ = finrank ℚ K * (H + δ * h) := by ring
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    rw [totalWeight_eq_finrank K, Finset.card_range] at h1
    rw [hcoeff, absoluteLogHeight, div_le_iff₀ hd]
    push_cast at h1 h3 ⊢
    nlinarith
  have hsupp : q.support ⊆ Finset.range (δ + 1) := fun i hi => by
    rw [Finset.mem_range]
    by_contra hi'
    apply mem_support_iff.mp hi
    rw [hcoeff]
    exact Finset.sum_eq_zero fun k _ => by
      rw [coeff_eq_zero_of_add_gt_totalDegree hδ (by omega), zero_mul]
  have hRootHt := absoluteLogHeight_le_sum_support_of_root hFiber hqEval
  have hsum : ∑ i ∈ q.support, absoluteLogHeight (q.coeff i) ≤
      (δ + 1) * (Real.log (δ + 1) + (δ + 1) * (H + δ * h)) := by
    calc _ ≤ ∑ i ∈ Finset.range (δ + 1), absoluteLogHeight (q.coeff i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsupp fun i _ _ => hhtNonneg _
      _ ≤ ∑ i ∈ Finset.range (δ + 1), (Real.log (δ + 1) + (δ + 1) * (H + δ * h)) :=
          Finset.sum_le_sum fun i _ => hCoeffHt i
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hLogDelta : Real.log (δ + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < δ + 1 by linarith)
    linarith
  have hLogDelta0 : 0 ≤ Real.log (δ + 1) := Real.log_nonneg (by linarith)
  have hLog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have e1 : ((δ : ℝ) + 1) ^ 2 ≤ (δ + 2) ^ 4 := by nlinarith
  have e2 : ((δ : ℝ) + 1) ^ 2 * δ ≤ (δ + 2) ^ 4 := by nlinarith
  have e3 : ((δ : ℝ) + 1) * δ + 1 ≤ (δ + 2) ^ 4 := by nlinarith
  calc absoluteLogHeight (P 1) ≤ (δ + 1) * (Real.log (δ + 1) + (δ + 1) * (H + δ * h)) + Real.log 2 := by
        linarith
    _ ≤ ((δ + 1) * δ + 1) + (δ + 1) ^ 2 * H + (δ + 1) ^ 2 * δ * h := by nlinarith
    _ ≤ (δ + 2) ^ 4 * 1 + (δ + 2) ^ 4 * H + (δ + 2) ^ 4 * h := by
        gcongr
        · linarith
    _ = (δ + 2) ^ 4 * (H + 1 + h) := by ring

end CoordinateHeightTransfer

end MordellPlaneCurvesReading
