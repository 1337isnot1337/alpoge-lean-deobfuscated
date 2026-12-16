/- Reading edition
Combines valuation estimates, polynomial degree bounds and integral representatives modulo
powers of f(x) to establish a conditional Diophantine conclusion for plane curves over
complex fields.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace PlaneCurveBounds

def integralOverX {L : Type} [Field L] [Algebra ℂ L] (x e : L) : Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e

def hasBoundedRepresentation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (B : ℕ) (e : L) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def hasSmallRelation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y e : L) : Prop :=
  hasBoundedRepresentation n f x y (auxDegreeBound3 n) e ∧ ∃ r : Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ auxDegreeBound3 n) ∧
    e ^ n + ∑ j, Polynomial.aeval x (r j) * e ^ (j : ℕ) = 0

def hasIntegralAuxiliaries (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L)
    (ε : Fin 4 → Fin 7 → L) : Prop :=
  ∃ (γ η : L) (E : Fin 4 → Fin 7 → Fin 4 → L), hasSmallRelation n f x y γ ∧ hasSmallRelation n f x y η ∧
    (∀ i a j, hasSmallRelation n f x y (E i a j)) ∧ ϖ ^ n = Polynomial.aeval x f * γ ∧
    ∑ i, ∑ a, ε i a = 1 + Polynomial.aeval x f * η ∧
    ∀ i a, a ≠ 0 → ε i a * ratio_scalar_descends c 1 x y i = ϖ * E i a 0 + Polynomial.aeval x f * E i a 1 ∧
      ε i a * ϖ ^ (a : ℕ) = ratio_scalar_descends c 1 x y i * E i a 2 + Polynomial.aeval x f ^ 7 * E i a 3

def hasLocalAuxiliaries (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L) (ε : Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ) (E : Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, hasSmallRelation n f x y (E i a j)) ∧ A.totalDegree ≤ auxDegreeBound3 n ∧ U.totalDegree ≤ auxDegreeBound3 n ∧
    A.totalDegree + 2 * quadraticDegreeBound n < quadraticDegreeBound n * f.natDegree ∧ r.Monic ∧ r.natDegree ≤ auxDegreeBound3 n ∧
    aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a * aeval ![x, y] A = ϖ ^ (quadraticDegreeBound n / branchExponent a) * E i a 0 + Polynomial.aeval x f ^ quadraticDegreeBound n * E i a 1

def hasBoundedAuxiliaries (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) :
    Prop :=
  ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), hasSmallRelation n f x y ϖ ∧ (∀ i a, hasSmallRelation n f x y (ε i a)) ∧
    hasIntegralAuxiliaries n c f x y ϖ ε ∧ hasLocalAuxiliaries n f x y ϖ ε

def definesPlaneCurve (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P

def hasCurveDegreeBounds (n : ℕ) (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L]
    (x y : L) : Prop :=
  ∀ e, integralOverX x e → ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def BoundedRemainderModuloPow (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, integralOverX x e → ∀ m : ℕ, ∃ e' w, integralOverX x e' ∧ integralOverX x w ∧ e = e' + Polynomial.aeval x f ^ m * w ∧
    hasBoundedRepresentation n f x y ((m + 2 * n ^ 2) * f.natDegree + n) e'

def hasBoundedIntegralLifts (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, integralOverX x e → ∀ (G : Polynomial ℂ) (Q : MvPolynomial (Fin 2) ℂ) (B : ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G * (Polynomial.aeval x f ^ (2 * n ^ 2) * e) → hasBoundedRepresentation n f x y B e

def SmallRepresentationCriterion (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e (D : ℕ), integralOverX x e → hasBoundedRepresentation n f x y D e → n * (D + n) ≤ auxDegreeBound3 n → hasSmallRelation n f x y e

def hasPolynomialReduction (n : ℕ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ A : MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2 * n * (A.totalDegree + n) ∧ r.natDegree ≤ n * (A.totalDegree + n)

def coversZerosOfPolynomial (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∀ v, v ∈ T ↔ IsGeometricValuation ℂ v ∧ (∃ t, secondaryOrder (v t) = 1) ∧ v (Polynomial.aeval x f) < 1

def hasLocalLinearFormBounds (c : Fin 4 → Fin 3 → ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ secondaryOrder (v (ratio_scalar_descends c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1

def hasPolynomialOrderBounds (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, integralOverX x u → integralOverX x w → ∀ m : ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ secondaryOrder (v w) ≤ secondaryOrder (v u)) ∨
    (m : ℤ) * secondaryOrder (v (Polynomial.aeval x f)) ≤ secondaryOrder (v u)) →
    ∃ b c, integralOverX x b ∧ integralOverX x c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def hasLocalCurveBounds (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (T : Finset (Valuation L Γ)) : Prop :=
  (∀ v ∈ T, ∀ e, integralOverX x e → v e ≤ 1) ∧ (∀ v ∈ T, secondaryOrder (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, integralOverX x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ secondaryOrder (v (e - τ v))

def hasLocalApproximation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∃ A : MvPolynomial (Fin 2) ℂ, A.totalDegree + 2 * quadraticDegreeBound n < quadraticDegreeBound n * f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((quadraticDegreeBound n / branchExponent (cl v).2 : ℕ) : ℤ) ≤ secondaryOrder (v (aeval ![x, y] A))

def hasIntegralApproximation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, integralOverX x u → integralOverX x w → ∀ m sizeU sizeW : ℕ, hasBoundedRepresentation n f x y sizeU u → hasBoundedRepresentation n f x y sizeW w → m ≤ quadraticDegreeBound n →
    sizeU + sizeW ≤ 10 ^ 5 * n ^ 6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ secondaryOrder (v w) ≤ secondaryOrder (v u)) ∨
      (m : ℤ) * secondaryOrder (v (Polynomial.aeval x f)) ≤ secondaryOrder (v u)) →
    ∃ b c, hasSmallRelation n f x y b ∧ hasSmallRelation n f x y c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def hasBoundedApproximation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (T : Finset (Valuation L Γ)) (cl : Valuation L Γ → Fin 4 × Fin 7) (ϖ : L) (ε : Fin 4 → Fin 7 → L) : Prop :=
  integralOverX x ϖ ∧ hasBoundedRepresentation n f x y (30 * n ^ 4) ϖ ∧ hasSmallRelation n f x y ϖ ∧
  (∀ i a, integralOverX x (ε i a) ∧ hasBoundedRepresentation n f x y (1600 * n ^ 4) (ε i a) ∧ hasSmallRelation n f x y (ε i a)) ∧
  ∀ v ∈ T, secondaryOrder (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (quadraticDegreeBound n : ℤ) ≤ secondaryOrder (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (quadraticDegreeBound n : ℤ) ≤ secondaryOrder (v (ε i a)))

theorem sum_exponents_fin_two2 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem aeval_bivariate_eq_sum {R L : Type} [CommRing R] [Field L] [Algebra R L] (x y : L)
    (Q : MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s) * (x ^ (s 0) * y ^ (s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem support_exponent_le_total_degree2 {R : Type} [CommSemiring R] (Q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem dvd_of_height_one_valuation_le {R : Type} [CommRing R] [IsDedekindDomain R] {u w g : R} (hu : u ≠ 0)
    (hg : g ≠ 0) (h : ∀ P : IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w * b + g * c := by
  have hgs : Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus : Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI : Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd : Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK : K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr : Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have hKNeBot : K ≠ ⊥ := hpr.ne_zero
      let P : IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, hKNeBot⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have hMultLe2 := P.multiplicity_le_of_ideal_ge
        (le_sup_right : Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases hgMemIdeal : g ∈ P.asIdeal
      · rcases h P hgMemIdeal with ⟨hw, hwu⟩ | hgu
        · have hws : Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left : Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact hMultLe2.trans hgu
      · have h0 : multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact hgMemIdeal
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem : u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩

def intToLex : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

def discreteValueToGamma : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative intToLex)

theorem discrete_value_to_gamma_exp (k : ℤ) :
    discreteValueToGamma (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem order_dim_discrete_value_exp (k : ℤ) : secondaryOrder (discreteValueToGamma (WithZero.exp k)) = -k ∧
    size2 (discreteValueToGamma (WithZero.exp k)) = 0 := by
  rw [discrete_value_to_gamma_exp]
  constructor
  · simp only [secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl

theorem monotone_discrete_value_to_gamma : Monotone discreteValueToGamma := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [discrete_value_to_gamma_exp, discrete_value_to_gamma_exp, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩

theorem discrete_value_lt_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : discreteValueToGamma a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one discreteValueToGamma, ← WithZero.exp_zero, discrete_value_to_gamma_exp, discrete_value_to_gamma_exp,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩

def heightOneGammaValuation {R : Type} (L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) : Valuation L Γ :=
  (P.valuation L).map discreteValueToGamma monotone_discrete_value_to_gamma

theorem height_one_gamma_valuation_apply {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, size2 (heightOneGammaValuation L P g) = 0) ∧ (∃ t, secondaryOrder (heightOneGammaValuation L P t) = 1) ∧
    (∀ r : R, r ≠ 0 →
      secondaryOrder (heightOneGammaValuation L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r : R, r ∈ P.asIdeal → heightOneGammaValuation L P (algebraMap R L r) < 1) ∧
    (∀ r : R, heightOneGammaValuation L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [heightOneGammaValuation, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [size2]
    · rw [← WithZero.exp_log h]
      exact (order_dim_discrete_value_exp _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [heightOneGammaValuation, Valuation.map_apply, hπ, (order_dim_discrete_value_exp _).1]
    rfl
  · rw [heightOneGammaValuation, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr, (order_dim_discrete_value_exp _).1, neg_neg]
  · rw [heightOneGammaValuation, Valuation.map_apply]
    exact discrete_value_lt_one_of_lt_one ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [heightOneGammaValuation, Valuation.map_apply, ← map_one discreteValueToGamma]
    exact monotone_discrete_value_to_gamma (P.valuation_le_one (K := L) r)

theorem valuation_order_of_lex3 (r : ℝ) (k : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  unfold secondaryOrder
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp

theorem lex_int_le_iff (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem lex_int_lt_iff (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem lex_int_mul (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), a + b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp

theorem gamma_one_eq_lex_zero :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_one]
  rfl

theorem eq_lex_of_dim_zero (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q : ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr : r = 0 := by
    unfold size2 at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [valuation_order_of_lex3]
  simp

theorem valuation_eq_lex_of_dim_zero {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) (g : L)
    (hg : g ≠ 0) : ∃ k : ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧ secondaryOrder (v g) = k :=
  ⟨secondaryOrder (v g), eq_lex_of_dim_zero (v g) ((Valuation.ne_zero_iff v).mpr hg) (hWitness g), rfl⟩

theorem valuation_le_one_iff_order_nonneg {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) (g : L)
    (M : ℤ) : (g = 0 ∨ M ≤ secondaryOrder (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0 : ℝ), -M)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := valuation_eq_lex_of_dim_zero hWitness g hg
    rw [hk', hk, lex_int_le_iff]
    simp only [hg, false_or]
    omega

theorem valuation_order_comparison_iff {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) :
    (∀ g : L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -secondaryOrder (v g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → secondaryOrder (v (g * h)) = secondaryOrder (v g) + secondaryOrder (v h)) ∧
    (∀ g : L, g ≠ 0 → secondaryOrder (v g⁻¹) = -secondaryOrder (v g)) ∧
    (∀ g : L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ secondaryOrder (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g < 1 ↔ 0 < secondaryOrder (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g = 1 ↔ secondaryOrder (v g) = 0)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ secondaryOrder (v h) ≤ secondaryOrder (v g))) ∧
    (∀ (M : ℤ) (g h : L), (g = 0 ∨ M ≤ secondaryOrder (v g)) → (h = 0 ∨ M ≤ secondaryOrder (v h)) →
      g + h = 0 ∨ M ≤ secondaryOrder (v (g + h))) ∧
    ∀ {ι : Type} (S : Finset ι) (g : ι → L) (M : ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ secondaryOrder (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ secondaryOrder (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => eq_lex_of_dim_zero (v g) ((Valuation.ne_zero_iff v).mpr hg) (hWitness g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := valuation_eq_lex_of_dim_zero hWitness g hg
    obtain ⟨l, hl, hl'⟩ := valuation_eq_lex_of_dim_zero hWitness h hh
    rw [hk', hl', map_mul, hk, hl, lex_int_mul, valuation_order_of_lex3]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_eq_lex_of_dim_zero hWitness g hg
    obtain ⟨l, hl, hl'⟩ := valuation_eq_lex_of_dim_zero hWitness g⁻¹ (inv_ne_zero hg)
    have h1 : v (g⁻¹ * g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, lex_int_mul, gamma_one_eq_lex_zero, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_eq_lex_of_dim_zero hWitness g hg
    rw [hk', hk, gamma_one_eq_lex_zero, lex_int_le_iff]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_eq_lex_of_dim_zero hWitness g hg
    rw [hk', hk, gamma_one_eq_lex_zero, lex_int_lt_iff]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_eq_lex_of_dim_zero hWitness g hg
    rw [hk', hk, gamma_one_eq_lex_zero, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := valuation_eq_lex_of_dim_zero hWitness g hg
    obtain ⟨l, hl, hl'⟩ := valuation_eq_lex_of_dim_zero hWitness h hh
    rw [hk', hl', hk, hl, lex_int_le_iff]
    omega
  · intro M g h hg hh
    exact (valuation_le_one_iff_order_nonneg hWitness _ M).2
      (v.map_add_le ((valuation_le_one_iff_order_nonneg hWitness g M).1 hg) ((valuation_le_one_iff_order_nonneg hWitness h M).1 hh))
  · intro ι S g M hS
    exact (valuation_le_one_iff_order_nonneg hWitness _ M).2
      (v.map_sum_le fun i hi => (valuation_le_one_iff_order_nonneg hWitness (g i) M).1 (hS i hi))

theorem valuation_eval_eq_pow_nat_degree_of_one_lt {L : Type} [Field L] (v : Valuation L Γ) (g : Polynomial L) (z : L)
    (hc : ∀ i, v (g.coeff i) ≤ 1) (hl : v g.leadingCoeff = 1) (hz : 1 < v z) :
    v (g.eval z) = v z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (g.coeff g.natDegree * z ^ g.natDegree) = v z ^ g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i) * v z ^ i ≤ v z ^ i := mul_le_of_le_one_left' (hc i)
    _ < v z ^ g.natDegree := pow_lt_pow_right₀ hz hi

theorem valuation_order_zero4 : secondaryOrder (0 : Γ) = 0 := by
  simp [secondaryOrder]

theorem valuation_order_map_npow {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    {t : L} (htNeZero24 : t ≠ 0) (j : ℕ) : secondaryOrder (v (t ^ j)) = (j : ℤ) * secondaryOrder (v t) := by
  obtain ⟨-, hA2, -⟩ := valuation_order_comparison_iff hWitness
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ htNeZero24) htNeZero24, ih]
    push_cast
    ring

theorem int_polynomial_scaled_eval {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (u : R)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m : R) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm hNonzero
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply hNonzero
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem int_bivariate_eval_in_extension {K E : Type} [Field K] [Field E] [Algebra K E] (x' : K) (y : E)
    (P : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem valuation_order_map_npow2 {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    (g : L) (hg : g ≠ 0) (n : ℕ) : secondaryOrder (v (g ^ n)) = n * secondaryOrder (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((valuation_order_comparison_iff hWitness).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (valuation_order_comparison_iff hWitness).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem order_le_transfer_of_le_one_imp {L : Type} [Field L] {v v' : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    (hv' : ∀ g, size2 (v' g) = 0) (h : ∀ g, v g ≤ 1 → v' g ≤ 1) (g k : L) (hg : g ≠ 0) (hk : k ≠ 0)
    (hle : secondaryOrder (v k) ≤ secondaryOrder (v g)) : secondaryOrder (v' k) ≤ secondaryOrder (v' g) := by
  obtain ⟨-, m1, hNoDense, l1, -⟩ := valuation_order_comparison_iff hWitness
  obtain ⟨-, hValOrder, hIotaTwo2, hOrderNonnegIff, -⟩ := valuation_order_comparison_iff hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk : g * k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1 : v (g * k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', hNoDense _ hk]
    omega
  have h2 := (hOrderNonnegIff _ hgk).1 (h _ h1)
  rw [hValOrder _ _ hg hk', hIotaTwo2 _ hk] at h2
  omega

theorem exists_le_one_and_one_lt_of_ne {L : Type} [Field L] {v v' : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    (hv' : ∀ g, size2 (v' g) = 0) (ht : ∃ t, secondaryOrder (v t) = 1) (ht' : ∃ t, secondaryOrder (v' t) = 1) (hNonzero : v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have htNeZero24 : t ≠ 0 := by
    rintro rfl
    simp [secondaryOrder] at ht
  have htNeZero : t' ≠ 0 := by
    rintro rfl
    simp [secondaryOrder] at ht'
  obtain ⟨e1, -, hNoDense, l1, -⟩ := valuation_order_comparison_iff hWitness
  obtain ⟨e2, -, hIotaTwo2, hOrderNonnegIff, -⟩ := valuation_order_comparison_iff hv'
  have hk : 0 ≤ secondaryOrder (v' t) := (hOrderNonnegIff t htNeZero24).1 (hcon t ((l1 t htNeZero24).2 (by omega)))
  have pos : ∀ g : L, g ≠ 0 → ∀ n : ℕ, secondaryOrder (v g) = n → secondaryOrder (v' g) = n * secondaryOrder (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n htNeZero24
    have q : secondaryOrder (v (t ^ n)) = n := by rw [valuation_order_map_npow2 hWitness t htNeZero24, ht, mul_one]
    have a1 := order_le_transfer_of_le_one_imp hWitness hv' hcon g (t ^ n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := order_le_transfer_of_le_one_imp hWitness hv' hcon (t ^ n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [valuation_order_map_npow2 hv' t htNeZero24] at a1 a2
    exact le_antisymm a2 a1
  have key : ∀ g : L, g ≠ 0 → secondaryOrder (v' g) = secondaryOrder (v' t) * secondaryOrder (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (secondaryOrder (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [hNoDense g hg, hn, neg_neg])
      rw [hIotaTwo2 g hg] at hi
      rw [hn]
      linear_combination (-1 : ℤ) * hi
  have hOrderOne9 : secondaryOrder (v' t) = 1 := by
    have := key t' htNeZero
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply hNonzero
  apply Valuation.ext
  intro g
  by_cases hg : g = 0
  · simp [hg]
  · have e : secondaryOrder (v' g) = secondaryOrder (v g) := by rw [key g hg, hOrderOne9, one_mul]
    rw [e1 g hg, e2 g hg, e]

theorem valuation_order_map_npow3 {L : Type} [Field L] {u : Valuation L Γ} (hu : ∀ g, size2 (u g) = 0)
    {z : L} (hz : z ≠ 0) (m : ℕ) : secondaryOrder (u (z ^ m)) = m * secondaryOrder (u z) := by
  induction m with
  | zero =>
    simpa using ((valuation_order_comparison_iff hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (valuation_order_comparison_iff hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring

theorem valuation_order_map_npow4 {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : secondaryOrder (v (g ^ k)) = k * secondaryOrder (v g) := by
  have LinearGroup := valuation_order_comparison_iff hWitness
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (LinearGroup.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, LinearGroup.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem valuation_order_map_npow5 {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : secondaryOrder (v (g ^ k)) = k * secondaryOrder (v g) := by
  obtain ⟨-, hmul, -⟩ := valuation_order_comparison_iff hWitness
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem valuation_order_map_div3 {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : secondaryOrder (v (g / h)) = secondaryOrder (v g) - secondaryOrder (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := valuation_order_comparison_iff hWitness
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring

def intGamma (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem int_gamma_le_iff {a b : ℤ} : intGamma a ≤ intGamma b ↔ a ≤ b := by
  simp [intGamma, Prod.Lex.toLex_le_toLex]

theorem int_gamma_lt_iff {a b : ℤ} : intGamma a < intGamma b ↔ a < b := by
  simp [intGamma, Prod.Lex.toLex_lt_toLex]

theorem int_gamma_mul (a b : ℤ) : intGamma a * intGamma b = intGamma (a + b) := by
  simp only [intGamma, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0 : ℝ), a) + toLex ((0 : ℝ), b) = toLex ((0 : ℝ) + 0, a + b) from rfl, add_zero]

theorem int_gamma_zero : intGamma 0 = 1 := rfl

theorem eq_int_gamma_neg_order {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) : γ = intGamma (-secondaryOrder γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, intGamma]
  congr 1
  have hu : u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]

theorem ne_zero_of_order_one {L : Type} [Field L] {v : Valuation L Γ}
    {t : L} (ht : secondaryOrder (v t) = 1) : t ≠ 0 := by
  rintro rfl
  simp [secondaryOrder] at ht

theorem valuation_sum_eq_pow_of_one_lt {L : Type} [Field L] {v : Valuation L Γ} {z : L} (hz : 1 < v z) {ι : Type}
    (s : Finset ι) (b : ι → L) (k : ι → ℕ) (i0 : ι) (hiMem12 : i0 ∈ s) (hLeadValOne : v (b i0) = 1)
    (hb : ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i * z ^ k i) = v z ^ k i0 := by
  rw [← Finset.add_sum_erase s _ hiMem12]
  have hlead : v (b i0 * z ^ k i0) = v z ^ k i0 := by rw [map_mul, hLeadValOne, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, hbNe⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i) * v z ^ k i ≤ 1 * v z ^ k i := by gcongr
    _ = v z ^ k i := one_mul _
    _ < v z ^ k i0 := pow_lt_pow_right₀ hz hk

theorem dimension_bound_div_factor (n : ℕ) (a : Fin 7) : quadraticDegreeBound n / branchExponent a = 84 / branchExponent a * (n ^ 2 + n + 1) := by
  unfold quadraticDegreeBound
  generalize n ^ 2 + n + 1 = R
  fin_cases a <;> simp [branchExponent] <;> omega

theorem section_defect_numeric_bound {R S de F n : ℕ} (hR : R = n ^ 2 + n + 1) (hde : de ≤ n) (h1 : 0 < de)
    (hs : S + 168 * de < 84 * de * F) :
    R * S < (84 * R * F - 2 * (84 * R) - 1 + 2 - de) * de ∧
      84 * R * F - 2 * (84 * R) - 1 + 2 * (84 * R) < 84 * R * F ∧ 3 ≤ F := by
  have hF : 3 ≤ F := by
    by_contra h
    push Not at h
    have : 84 * de * F ≤ 84 * de * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 3 := ⟨F - 3, by omega⟩
  have e0 : 84 * R * (G + 3) = 84 * (R * G) + 252 * R := by ring
  have e1 : 84 * de * (G + 3) = 84 * (de * G) + 252 * de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1 : n ≤ R := by rw [hR]; omega
  have hDeSq : de * de < R + de := by
    have : de * de ≤ n * n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2 : 84 * (R * G) + 252 * R - 2 * (84 * R) - 1 + 2 - de =
      84 * (R * G) + 84 * R + 1 - de := by
    omega
  rw [e2]
  have hDeBound : de ≤ 84 * (R * G) + 84 * R + 1 := by omega
  zify [hDeBound]
  have hS : (S : ℤ) + 1 ≤ 84 * (de * G) + 84 * de := by
    exact_mod_cast (by omega : S + 1 ≤ 84 * (de * G) + 84 * de)
  have hDeSqInt : (de : ℤ) * de < R + de := by exact_mod_cast hDeSq
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℤ) ≤ R)]

theorem representation_size_bound {n d m sizeU sizeW : ℕ} (hd : d ≤ 6 * n ^ 2) (hm : m ≤ quadraticDegreeBound n)
    (hB : sizeU + sizeW ≤ 10 ^ 5 * n ^ 6) :
    n * (2 * n ^ 2 * d + sizeU + sizeW + ((m + 2 * n ^ 2) * d + n) + n) ≤ auxDegreeBound3 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold auxDegreeBound3
  unfold quadraticDegreeBound at hm
  have hDegreeBound33 : m * d ≤ (84 * (n ^ 2 + n + 1)) * (6 * n ^ 2) := Nat.mul_le_mul hm hd
  have hMulDegLe : n ^ 2 * d ≤ n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ hd
  have p1 : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hCubeLeSixth : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hFourthLeSixth2 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hTotalBound : 2 * n ^ 2 * d + sizeU + sizeW + ((m + 2 * n ^ 2) * d + n) + n ≤ 101600 * n ^ 6 := by
    nlinarith
  calc n * (2 * n ^ 2 * d + sizeU + sizeW + ((m + 2 * n ^ 2) * d + n) + n)
      ≤ n * (101600 * n ^ 6) := Nat.mul_le_mul_left _ hTotalBound
    _ ≤ (9 * n) ^ 7 := by ring_nf; nlinarith [Nat.zero_le (n ^ 7)]

theorem valuation_order_mul_of_ne_zero (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [secondaryOrder, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem le_iff_order_ge_of_dim_eq2 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b) :
    a ≤ b ↔ secondaryOrder b ≤ secondaryOrder a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem valuation_map_le_iff_order_ge {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ secondaryOrder (v h) ≤ secondaryOrder (v g) :=
  le_iff_order_ge_of_dim_eq2 _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((hWitness g).trans (hWitness h).symm)

theorem add_eq_zero_or_le_order_add {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) {g h : L}
    {k : ℤ} (hg : g = 0 ∨ k ≤ secondaryOrder (v g)) (hh : h = 0 ∨ k ≤ secondaryOrder (v h)) :
    g + h = 0 ∨ k ≤ secondaryOrder (v (g + h)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hh
  by_cases hhZero2 : h = 0
  · subst hhZero2
    simpa using hg
  by_cases hs : g + h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left hhZero2
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((valuation_map_le_iff_order_ge hWitness hs hg0).1 hm)
  · exact hh'.trans ((valuation_map_le_iff_order_ge hWitness hs hhZero2).1 hm)

theorem valuation_order_normalized {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0)
    (h1 : secondaryOrder (v 1) = 0) {F e e' w τ : L} {k : ℕ} (hF : v F < 1) (hw : v w ≤ 1)
    (he : e = e' + F ^ k * w) (ha : e = τ ∨ (k : ℤ) ≤ secondaryOrder (v (e - τ))) :
    e' = τ ∨ (k : ℤ) ≤ secondaryOrder (v (e' - τ)) := by
  have hk : F ^ k * w = 0 ∨ (k : ℤ) ≤ secondaryOrder (v (F ^ k * w)) := by
    by_cases h0 : F ^ k * w = 0
    · exact Or.inl h0
    right
    have hFkNeZero : F ^ k ≠ 0 := left_ne_zero_of_mul h0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      valuation_order_mul_of_ne_zero _ _ ((Valuation.ne_zero_iff v).2 hFkNeZero) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ secondaryOrder (v w) := by
      have := (valuation_map_le_iff_order_ge hWitness hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have hPowerProperty : ∀ j : ℕ, F ^ j ≠ 0 → (j : ℤ) ≤ secondaryOrder (v (F ^ j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0 : F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F ^ j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          valuation_order_mul_of_ne_zero _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have hOrderPos : 1 ≤ secondaryOrder (v F) := by
          by_contra hc
          have : v 1 ≤ v F := (valuation_map_le_iff_order_ge hWitness one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [hPowerProperty k hFkNeZero]
  have hsub : e' - τ = (e - τ) + -(F ^ k * w) := by rw [he]; ring
  have hg : e - τ = 0 ∨ (k : ℤ) ≤ secondaryOrder (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh : -(F ^ k * w) = 0 ∨ (k : ℤ) ≤ secondaryOrder (v (-(F ^ k * w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases add_eq_zero_or_le_order_add hWitness hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h

theorem small_remainder_degree_le {n d : ℕ} (hd : d ≤ 6 * n ^ 2) : (2 + 2 * n ^ 2) * d + n ≤ 30 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2 + 2 * n ^ 2) * d + n ≤ (2 + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 30 * n ^ 4 := by nlinarith

theorem large_remainder_degree_le {n d : ℕ} (hd : d ≤ 6 * n ^ 2) :
    (quadraticDegreeBound n + 2 * n ^ 2) * d + n ≤ 1600 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (quadraticDegreeBound n + 2 * n ^ 2) * d + n ≤ (quadraticDegreeBound n + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 1600 * n ^ 4 := by unfold quadraticDegreeBound; nlinarith

theorem quartic_degree_cost_le_error {n C : ℕ} (hC : C ≤ 1600) : n * (C * n ^ 4 + n) ≤ auxDegreeBound3 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : C * n ^ 5 ≤ 1600 * n ^ 5 := Nat.mul_le_mul_right _ hC
  unfold auxDegreeBound3
  rw [mul_pow]
  nlinarith

theorem valuation_order_coe4 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [secondaryOrder]

theorem dim_coe4 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [size2]

theorem le_iff_order_ge_of_dim_zero2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hDimGammaZero2 : size2 γ = 0) (hDimDeltaZero : size2 δ = 0) :
    γ ≤ δ ↔ secondaryOrder δ ≤ secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [dim_coe4] at hDimGammaZero2 hDimDeltaZero
  rw [valuation_order_coe4, valuation_order_coe4, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, hDimGammaZero2, hDimDeltaZero]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem order_mul_of_nonzero {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, valuation_order_coe4, valuation_order_coe4, valuation_order_coe4, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem valuation_order_one3 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuation_order_coe4, toAdd_one, ofLex_zero]
  rfl

def orderAtLeast2 {L : Type} [Field L] (v : Valuation L Γ) (N : ℤ) (g : L) : Prop :=
  g = 0 ∨ N ≤ secondaryOrder (v g)

theorem order_at_least_mono {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g : L} (h : M ≤ N)
    (hg : orderAtLeast2 v N g) : orderAtLeast2 v M g :=
  hg.imp id fun h' => le_trans h h'

theorem order_ge_of_valuation_le {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) (hle : v g ≤ v h) : secondaryOrder (v h) ≤ secondaryOrder (v g) :=
  (le_iff_order_ge_of_dim_zero2 ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (hWitness g) (hWitness h)).1 hle

theorem order_at_least_add {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) {N : ℤ}
    {g h : L} (hg : orderAtLeast2 v N g) (hh : orderAtLeast2 v N h) : orderAtLeast2 v N (g + h) := by
  by_cases hs : g + h = 0
  · exact Or.inl hs
  by_cases hg0 : g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases hhZero2 : h = 0
  · rw [hhZero2, add_zero]; exact hg
  have hg' : N ≤ secondaryOrder (v g) := hg.resolve_left hg0
  have hh' : N ≤ secondaryOrder (v h) := hh.resolve_left hhZero2
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (order_ge_of_valuation_le hWitness hs hhZero2 hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (order_ge_of_valuation_le hWitness hs hg0 hm))

theorem order_at_least_neg {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : orderAtLeast2 v N g) : orderAtLeast2 v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)

theorem order_at_least_sub {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) {N : ℤ}
    {g h : L} (hg : orderAtLeast2 v N g) (hh : orderAtLeast2 v N h) : orderAtLeast2 v N (g - h) := by
  rw [sub_eq_add_neg]; exact order_at_least_add hWitness hg (order_at_least_neg hh)

theorem order_at_least_sum {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) {N : ℤ}
    {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, orderAtLeast2 v N (g i)) :
    orderAtLeast2 v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (orderAtLeast2 v N) (fun _ _ => order_at_least_add hWitness) (Or.inl rfl) hg

theorem order_at_least_mul {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g h : L}
    (hg : orderAtLeast2 v M g) (hh : orderAtLeast2 v N h) : orderAtLeast2 v (M + N) (g * h) := by
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases hhZero2 : h = 0
  · exact Or.inl (by rw [hhZero2, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, order_mul_of_nonzero ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 hhZero2)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left hhZero2)

theorem order_at_least_pow {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : orderAtLeast2 v N g) (k : ℕ) : orderAtLeast2 v (k * N) (g ^ k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, valuation_order_one3]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := order_at_least_mul ih hg
    rwa [show (k : ℤ) * N + N = ((k + 1 : ℕ) : ℤ) * N by push_cast; ring] at this

theorem order_at_least_zero_of_le_one {L : Type} [Field L] {v : Valuation L Γ} (hWitness : ∀ g, size2 (v g) = 0) {g : L}
    (hg : v g ≤ 1) : orderAtLeast2 v 0 g := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := order_ge_of_valuation_le hWitness hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, valuation_order_one3] at this

theorem ne_zero_of_order_ne_zero {L : Type} [Field L] {v : Valuation L Γ} {g : L} (h : secondaryOrder (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [secondaryOrder])

theorem order_at_least_of_pow_factor {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {u w F : L} {m : ℕ}
    (hu : orderAtLeast2 v N u) (hm : (m : ℤ) * secondaryOrder (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ secondaryOrder (v w) ≤ secondaryOrder (v u)) ∨ (m : ℤ) * secondaryOrder (v F) ≤ secondaryOrder (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))

theorem valuation_le_of_pow_factor {L : Type} [Field L] {v : Valuation L Γ} {u w F : L} {m : ℕ}
    (hu : orderAtLeast2 v (secondaryOrder (v w)) u) (hw : w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ secondaryOrder (v w) ≤ secondaryOrder (v u)) ∨ (m : ℤ) * secondaryOrder (v F) ≤ secondaryOrder (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)

theorem order_mul9 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem order_pow3 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : secondaryOrder (γ ^ k) = k * secondaryOrder γ := by
  induction k with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, order_mul9 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem int_bivariate_eval_scaled {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (u : R) (D : ℕ)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m : R) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' hNonzero
      split_ifs with hD
      · exfalso
        apply hNonzero
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem sum_exponents_le_total_degree {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem section_defect_degree_inequality {n D degreeF : ℕ} (hD : D + 2 * quadraticDegreeBound n < quadraticDegreeBound n * degreeF) (hf : degreeF ≤ 6 * n ^ 2) :
    1 ≤ n ∧ D ≤ 1512 * n ^ 4 ∧ D ≤ auxDegreeBound3 n ∧ 2 * n * (D + n) ≤ auxDegreeBound3 n ∧ n * (D + n) ≤ auxDegreeBound3 n ∧
      quadraticDegreeBound n ≤ 252 * n ^ 2 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3 : quadraticDegreeBound n ≤ 252 * n ^ 2 := by
    unfold quadraticDegreeBound
    nlinarith
  have hA : D ≤ 1512 * n ^ 4 := by
    have : quadraticDegreeBound n * degreeF ≤ 252 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul h3 hf
    nlinarith
  have hPowLe : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have hFifthLeSeventh : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have hnLeFourth : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have hTowerEq : auxDegreeBound3 n = 4782969 * n ^ 7 := by unfold auxDegreeBound3; ring
  have hU : 2 * n * (D + n) ≤ 3026 * n ^ 5 := by
    have : D + n ≤ 1513 * n ^ 4 := by omega
    calc 2 * n * (D + n) ≤ 2 * n * (1513 * n ^ 4) := Nat.mul_le_mul_left _ this
      _ = 3026 * n ^ 5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [hTowerEq]; omega
  · rw [hTowerEq]; omega
  · rw [hTowerEq]
    have : n * (D + n) ≤ 2 * n * (D + n) := by nlinarith
    omega

theorem irreducible_dvd_of_eval_eq_zero {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    {q : Polynomial (Polynomial ℂ)} (hq : Irreducible q)
    (hQVanishing : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p : Polynomial (Polynomial ℂ)} (hp : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  have hNatDegree11 : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at hQVanishing
    have hr : r = 0 := hinj (by rw [hQVanishing, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive hNatDegree11
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial ℂ))]
  have hIrredMap : Irreducible (q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hq
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := (Irreducible.coprime_iff_not_dvd hIrredMap).mpr hnd
  have hg : ((IsFractionRing.lift hinj : FractionRing (Polynomial ℂ) →+* L).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  have h1 := congrArg (Polynomial.eval₂ (IsFractionRing.lift hinj) y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    Polynomial.eval₂_map, hg, hQVanishing, hp, Polynomial.eval₂_one] at h1
  simp at h1

theorem aeval_eq_bivariate_sum {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

theorem dvd_of_irreducible_curve_vanishing {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hirr : Irreducible Φ) (hx : Transcendental ℂ x) (hΦ : aeval ![x, y] Φ = 0) : definesPlaneCurve Φ x y := by
  intro P hPz
  have hIrredBivar : Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [aeval_eq_bivariate_sum] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (irreducible_dvd_of_eval_eq_zero hx hIrredBivar hΦ hPz)
  simpa using h

theorem aeval_int_polynomial_in_x {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x y : L) :
    aeval ![x, y] (up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0 : MvPolynomial (Fin 2) ℂ) f
  simpa [up] using this.symm

theorem aeval_complex_polynomial_in_x {L : Type} [Field L] [Algebra ℂ L] (r : Polynomial ℂ) (x y : L) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0 : MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm

theorem aeval_affine_linear_form {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aeval ![x, y] (ratio_scalar_descends c 1 (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) i) = ratio_scalar_descends c 1 x y i := by
  simp [ratio_scalar_descends]

theorem total_degree_aeval_x_le (r : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem degree_bound_of_irreducible {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible Φ)
    (hd : Φ.totalDegree ≤ n) : 1 ≤ n := by
  by_contra h0
  have hTotalDegreeZero : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hTotalDegreeZero] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem curve_polynomial_degree_bounds {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} {f : Polynomial ℤ} {L : Type} [Field L]
    [Algebra ℂ L] {x y e : L} (hDataZ : definesPlaneCurve Φ x y) (he : hasSmallRelation n f x y e) :
    ∃ P, IntegralWithBoundedCoeffs n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e := by
  obtain ⟨⟨P, hTotalDegreeLe4, hP⟩, r, hrd, hrSpec⟩ := he
  refine ⟨P, ⟨⟨hTotalDegreeLe4, fun _ => trivial⟩, r,
    fun j => ⟨(total_degree_aeval_x_le _).trans (hrd j), fun _ => trivial⟩, hDataZ _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, aeval_int_polynomial_in_x, aeval_complex_polynomial_in_x]
  generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
  have key : ∀ j : Fin n, Polynomial.aeval x (r j) * (φ * e) ^ (j : ℕ) * φ ^ (n - j) =
      φ ^ n * (Polynomial.aeval x (r j) * e ^ (j : ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, hrSpec, mul_zero]

theorem curve_relation_of_hypotheses {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : IsPlaneCurveModel n c f Φ L x y) :
    definesPlaneCurve Φ x y ∧ (hasBoundedAuxiliaries n c f x y → ExistsIntegralCertificate n c f Φ fun _ => True) := by
  have hDataZ : definesPlaneCurve Φ x y := dvd_of_irreducible_curve_vanishing hP.irred2.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨hDataZ, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, hPowerProperty, hsum, hrel⟩,
    ⟨A, U, r, E', hEntryPrimeBound, hA, hU, hAN, hr, hrd, hRepresentationBound3, hCrossMul⟩⟩ := h
  have hn := degree_bound_of_irreducible hP.irred2.1 hP.irred2.2
  obtain ⟨π, hPiDeg, hπ⟩ := curve_polynomial_degree_bounds hDataZ hϖ
  obtain ⟨g, hgDeg, hg⟩ := curve_polynomial_degree_bounds hDataZ hγ
  obtain ⟨hh, hhDeg, hhSpec⟩ := curve_polynomial_degree_bounds hDataZ hη
  choose pairedTerm hEntryB hProdAux13 using fun i a => curve_polynomial_degree_bounds hDataZ (hε i a)
  choose entryA hEntryC hControl using fun i a j => curve_polynomial_degree_bounds hDataZ (hE i a j)
  choose entryB hEntryA hNB using fun i a j => curve_polynomial_degree_bounds hDataZ (hEntryPrimeBound i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![pairedTerm i a, entryA i a 0, entryA i a 1, entryA i a 2, entryA i a 3, entryB i a 0,
    entryB i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(total_degree_aeval_x_le r).trans hrd, fun _ => trivial⟩, hDataZ _ ?_, hDataZ _ ?_, hDataZ _ ?_,
    fun i a => ⟨fun ha => ⟨hDataZ _ ?_, hDataZ _ ?_⟩, hDataZ _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [hEntryB, hEntryC, hEntryA]
  · simp only [map_sub, map_mul, aeval_complex_polynomial_in_x, hRepresentationBound3, sub_self]
  · simp only [map_sub, map_mul, map_pow, aeval_int_polynomial_in_x, hπ, hg]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    have hφ : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ ^ n * hPowerProperty + Polynomial.aeval x f * γ * hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, aeval_int_polynomial_in_x, hhSpec, Matrix.cons_val_zero, hProdAux13]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ * hsum
  · simp [aeval_int_polynomial_in_x, aeval_affine_linear_form, hπ, hProdAux13, hControl]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ 2 * (hrel i a ha).1
  · simp [aeval_int_polynomial_in_x, aeval_affine_linear_form, hπ, hProdAux13, hControl]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ ((a : ℕ) + 1) * (hrel i a ha).2
  · simp [aeval_int_polynomial_in_x, hπ, hProdAux13, hNB]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ (quadraticDegreeBound n / branchExponent a + 1) * hCrossMul i a

def asPolynomialInY (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ

theorem eval_as_polynomial_in_y {F : Type} [Field F] [Algebra ℂ F] (Φ : MvPolynomial (Fin 2) ℂ) (x y : F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (asPolynomialInY Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [asPolynomialInY, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [asPolynomialInY]
  | mul_X p i hp =>
    simp only [asPolynomialInY, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp

theorem as_polynomial_in_y_pderiv (Φ : MvPolynomial (Fin 2) ℂ) :
    asPolynomialInY (pderiv 1 Φ) = Polynomial.derivative (asPolynomialInY Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [asPolynomialInY, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [asPolynomialInY]
  | mul_X p i hp =>
    simp only [asPolynomialInY, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem coeff_as_polynomial_in_y (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    (asPolynomialInY Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m 0) else 0 := by
  conv_lhs => rw [asPolynomialInY, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem support_degree_sum_le {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem coeff_in_y_nat_degree_le (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    ((asPolynomialInY Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [coeff_as_polynomial_in_y]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := support_degree_sum_le hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

theorem coeff_in_y_zero_above_total_degree (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) (hj : Φ.totalDegree < j) :
    (asPolynomialInY Φ).coeff j = 0 := by
  rw [coeff_as_polynomial_in_y]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := support_degree_sum_le hm
  rw [ite_eq_right (by omega)]

theorem coeff_in_y_at_total_degree (Φ : MvPolynomial (Fin 2) ℂ) :
    (asPolynomialInY Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [coeff_as_polynomial_in_y]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := support_degree_sum_le hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm hNonzero
      rw [ite_eq_right fun h => hNonzero (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]

theorem top_component_eval_one_x_coeff (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := support_degree_sum_le hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term : ∀ m : Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm hNonzero
      rw [ite_eq_right fun h => hNonzero (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]

theorem total_degree_pos_of_irreducible {Φ : MvPolynomial (Fin 2) ℂ} (h : Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have hTotalDegreeZero : Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hTotalDegreeZero
  rw [hTotalDegreeZero] at h
  by_cases ha : Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

theorem top_y_coeff_ne_zero_of_infinity {Φ : MvPolynomial (Fin 2) ℂ}
    (hinf : (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd : 0 < Φ.totalDegree) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0 : aeval ![(1 : Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, top_component_eval_one_x_coeff] at this

theorem nat_degree_in_y_eq_total_degree {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (asPolynomialInY Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_in_y_zero_above_total_degree Φ j (by exact_mod_cast hj)
  · rw [coeff_in_y_at_total_degree]; exact Polynomial.C_ne_zero.mpr hc

theorem leading_coeff_in_y_eq_constant {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (asPolynomialInY Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, nat_degree_in_y_eq_total_degree hc, coeff_in_y_at_total_degree]

theorem as_polynomial_in_y_ne_zero {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      asPolynomialInY Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [leading_coeff_in_y_eq_constant hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

theorem nat_degree_det_le3 {k D : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k * D := by simp

theorem resultant_derivative_degree_le2 (Φ : MvPolynomial (Fin 2) ℂ) :
    ((asPolynomialInY Φ).resultant (Polynomial.derivative (asPolynomialInY Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree := by
  refine nat_degree_det_le3 _ fun i j => ?_
  have hG : ∀ m, ((asPolynomialInY Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (coeff_in_y_nat_degree_le Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (asPolynomialInY Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [show ((m : Polynomial ℂ) + 1) = ((m + 1 : ℕ) : Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp

theorem curve_resultant_properties {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ}
    (hC : SingularRootsCondition c f Φ) (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ : ℂ)
    (h : Polynomial.aeval θ ((asPolynomialInY Φ).resultant (Polynomial.derivative (asPolynomialInY Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0) : Polynomial.aeval θ f = 0 := by
  set ev : Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with hEvalEq82
  set G := asPolynomialInY Φ with hG
  have hlc : ev G.leadingCoeff ≠ 0 := by
    rw [leading_coeff_in_y_eq_constant hc, hEvalEq82]
    simpa using hc
  have hNatDegree11 : (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, nat_degree_in_y_eq_total_degree hc]
  have h0 : (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← hNatDegree11, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [hNatDegree11])
  have hLeadMapNe : (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 hLeadMapNe
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have hNonzero : G.map ev ≠ 0 := fun h => hLeadMapNe (by rw [h, Polynomial.leadingCoeff_zero])
  have hrRoot := (Polynomial.mem_roots hNonzero).mp hr
  have e1 : MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := eval_as_polynomial_in_y Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans hrRoot using 2
  have e2 : MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := eval_as_polynomial_in_y (pderiv 1 Φ) θ r
    rw [as_polynomial_in_y_pderiv, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have hEvalZero2 : MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have hPderivZero : MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r hEvalZero2 (Or.inl hPderivZero)

theorem curve_resultant_degree_bound {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} (hC : SingularRootsCondition c f Φ) (hfNeZero2 : f.map (Int.castRingHom ℂ) ≠ 0)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2) :
    (asPolynomialInY Φ).resultant (Polynomial.derivative (asPolynomialInY Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (asPolynomialInY Φ).resultant (Polynomial.derivative (asPolynomialInY Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) := by
  set R := (asPolynomialInY Φ).resultant (Polynomial.derivative (asPolynomialInY Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set fComplex := f.map (Int.castRingHom ℂ) with hfc
  have hmem : ∀ θ : ℂ, R.IsRoot θ → θ ∈ fComplex.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := curve_resultant_properties hC hc θ h'
    rw [Polynomial.mem_roots hfNeZero2, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have hProdNeZero13 : R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset fComplex.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨hProdNeZero13, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) hProdNeZero13 ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ : θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots hProdNeZero13).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n ^ 2 := (resultant_derivative_degree_le2 Φ).trans hdn
      _ ≤ 2 * n ^ 2 * _ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _

theorem adjoin_y_over_x_eq_top {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (monicPoly3 : Polynomial (Polynomial ℂ)) (hPolyMonic : monicPoly3.Monic)
    (hGEvalZero3 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y monicPoly3 = 0) (H : Polynomial (Polynomial ℂ))
    (hHEvalZero : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e : L) (he : integralOverX x e) :
    ∃ P : Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H) * e := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hEvalEq82 : ∀ P : Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have : FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _ : Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA : IsIntegral (Polynomial ℂ) y := ⟨monicPoly3, hPolyMonic, hGEvalZero3⟩
  have hyIntegral : IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have hAevalMem : ∀ p : Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have : Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop : (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E : IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := hAevalMem (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := hAevalMem Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj : Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyIntegral.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have : FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop hyIntegral hadj).finite
  have hDualEq := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have heDual : e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have hProdIntegral : IsIntegral (Polynomial ℂ) (e * w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hProdIntegral)
  rw [hDualEq, Submodule.mem_smul_pointwise_iff_exists] at heDual
  obtain ⟨z, hz, hzSpec⟩ := heDual
  have hsep : (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have hNonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have hMinpolyEq := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [hMinpolyEq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at hNonzero hzSpec
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y)) * e = z := by
    rw [← hzSpec, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNonzero, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) hHEvalZero
  have hMinpolyAeval := minpoly.aeval (Polynomial ℂ) y
  have hDerivRel : Polynomial.aeval y (Polynomial.derivative H) * e = Polynomial.aeval y h * z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, hMinpolyAeval, zero_mul, add_zero, ← hz']
    ring
  have hmem : Polynomial.aeval y h * z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [hEvalEq82, hEvalEq82]; exact hP.trans hDerivRel.symm⟩

theorem degree_y_aeval_x_eq_zero (a : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp

theorem aeval_nested_polynomial_expansion {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : Polynomial (Polynomial ℂ))
    (d : ℕ) (hQ : Q.natDegree < d) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j, ?_, ?_⟩
  · intro m hm
    have h1 : degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degree_y_aeval_x_eq_zero, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd : 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp

theorem curve_extension_degree_bound {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : IsPlaneCurveModel n c f Φ L x y) : hasCurveDegreeBounds n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := total_degree_pos_of_irreducible hP.irred2.1
  have hc := top_y_coeff_ne_zero_of_infinity (hP.inf _ rfl).1 hd
  have hDegLe : Φ.totalDegree ≤ n := hP.irred2.2
  have hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2 := by
    have h1 : Φ.totalDegree + (Φ.totalDegree - 1) ≤ 2 * n := by omega
    calc (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ (2 * n) * n :=
          Nat.mul_le_mul h1 hDegLe
      _ = 2 * n ^ 2 := by ring
  have hfNeZero2 : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf : f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ : Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := asPolynomialInY Φ with hG
  set monicPoly3 := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) * G
    with hPolyMonic
  have hMonic18 : monicPoly3.Monic := as_polynomial_in_y_ne_zero hc
  have hGEvalZero3 : Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, eval_as_polynomial_in_y]; exact hΦ
  have hEvalZero30 : Polynomial.eval₂ φ y monicPoly3 = 0 := by rw [hPolyMonic, Polynomial.eval₂_mul, hGEvalZero3, mul_zero]
  obtain ⟨ctrlPoly, hP1⟩ := adjoin_y_over_x_eq_top hx hgen monicPoly3 hMonic18 hEvalZero30 G hGEvalZero3 e he
  obtain ⟨hProdNeZero13, W, hW⟩ := curve_resultant_degree_bound (n := n) hP.cover.2 hfNeZero2 hc hdn
  have hNatDegEq3 : G.natDegree = Φ.totalDegree := nat_degree_in_y_eq_total_degree hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) hNatDegEq3.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [hNatDegEq3])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hGEvalZero3, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx : Polynomial.aeval x f ^ (2 * n ^ 2) =
      φ ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key : Polynomial.aeval x f ^ (2 * n ^ 2) * e =
      Polynomial.eval₂ φ y (Polynomial.C W * q * ctrlPoly) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set relPoly := Polynomial.C W * q * ctrlPoly
  have hCtrlNeOne : monicPoly3 ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at hEvalZero30; exact one_ne_zero hEvalZero30
  have hlt : (relPoly %ₘ monicPoly3).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt relPoly hMonic18 hCtrlNeOne).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans hNatDegEq3.le)
  have hModEval : Polynomial.eval₂ φ y (relPoly %ₘ monicPoly3) = Polynomial.eval₂ φ y relPoly := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div relPoly monicPoly3]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hEvalZero30, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := aeval_nested_polynomial_expansion x y (relPoly %ₘ monicPoly3) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, hModEval, key]⟩

theorem degree_y_eq_of_top_coeff (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (hTotalDegreeLe4 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ) (a : ℂ) (B : ℕ), m 1 = k →
    m 0 + m 1 ≤ B → ∃ H R : MvPolynomial (Fin 2) ℂ, monomial m a = P * H + R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt : m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((sum_exponents_fin_two2 m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm : m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have hmZeroEq : m' 0 = m 0 := by simp [hm']
    have hmOneEq : m' 1 = m 1 - D := by simp [hm']
    set tailPoly := P - monomial (Finsupp.single 1 D) c0 with hRemainderDef2
    have hPDecomp : P = monomial (Finsupp.single 1 D) c0 + tailPoly := by rw [hRemainderDef2]; ring
    have hMonoExpand : monomial m a = P * monomial m' (a / c0) -
        ∑ b ∈ tailPoly.support, monomial (m' + b) (a / c0 * tailPoly.coeff b) := by
      have h1 : tailPoly * monomial m' (a / c0) =
          ∑ b ∈ tailPoly.support, monomial (m' + b) (a / c0 * tailPoly.coeff b) := by
        conv_lhs => rw [tailPoly.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (tailPoly.coeff b)]
      rw [← h1, hPDecomp, add_mul, add_sub_cancel_right, monomial_mul_monomial,
        add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have hMonomialDecomp : ∀ b ∈ tailPoly.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0 * tailPoly.coeff b) = P * H + R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have hbNeSingle : b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, hRemainderDef2, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs : b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [hRemainderDef2, coeff_sub, coeff_monomial, if_neg (Ne.symm hbNeSingle), sub_zero] at hb
      have hbDegLe : b 0 + b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [sum_exponents_fin_two2] at this
        omega
      have hb1 : b 1 < D := by
        by_contra hcon
        apply hbNeSingle
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! jetNorm liftedSum hEntropyBound2 hRTotalDegreeLe hRs using hMonomialDecomp
    refine ⟨monomial m' (a / c0) - ∑ b ∈ tailPoly.support, jetNorm b, -∑ b ∈ tailPoly.support, liftedSum b, ?_, ?_, ?_⟩
    · rw [hMonoExpand, Finset.sum_congr rfl hEntropyBound2, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => hRTotalDegreeLe b hb)
    · intro m'' hmSupp
      rw [support_neg] at hmSupp
      obtain ⟨b, hb, hMemSummandSupport⟩ := Finset.mem_biUnion.1 (support_sum hmSupp)
      exact hRs b hb m'' hMemSummandSupport

theorem total_degree_eq_of_top_y_coeff (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (hTotalDegreeLe4 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ H R : MvPolynomial (Fin 2) ℂ, Q = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have hMonomialDecomp : ∀ b ∈ Q.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [sum_exponents_fin_two2] at this
    exact degree_y_eq_of_top_coeff P D hTotalDegreeLe4 hc (b 1) b _ _ rfl this
  choose! jetNorm liftedSum hEntropyBound2 hRTotalDegreeLe hRs using hMonomialDecomp
  refine ⟨∑ b ∈ Q.support, jetNorm b, ∑ b ∈ Q.support, liftedSum b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl hEntropyBound2, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => hRTotalDegreeLe b hb)
  · intro m hm
    obtain ⟨b, hb, hMemSummandSupport⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m hMemSummandSupport

theorem total_degree_polynomial_in_x_le (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega

theorem support_polynomial_in_x_y_zero (p : Polynomial ℂ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).support) : m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp

theorem aeval_polynomial_in_x {L : Type} [Field L] [Algebra ℂ L] (x y : L) (p : Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp

theorem eq_zero_of_dvd_of_degree_y_lt (P K : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd : P ∣ K) (hK : ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => hc (by simp [h])
  have hHNeZero : H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have hDegreeLower3 : D ≤ degreeOf 1 (P * H) := by
    rw [degreeOf_mul_eq hP0 hHNeZero]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have hDegreePos3 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff hDegreePos3).2 hK
  omega

theorem integral_bivariate_eval {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : integralOverX x y)
    (Q : MvPolynomial (Fin 2) ℂ) : integralOverX x (aeval ![x, y] Q) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx : IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have hWitness : ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have : aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hWitness i)

theorem bounded_eval_of_curve_reduction {L : Type} [Field L] [Algebra ℂ L] {x y : L} (P : MvPolynomial (Fin 2) ℂ)
    (D : ℕ) (hTotalDegreeLe4 : P.totalDegree ≤ D) (hc : P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP : aeval ![x, y] P = 0) : integralOverX x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := total_degree_eq_of_top_y_coeff P D hTotalDegreeLe4 hc (X 1 ^ D)
  have hYPowEq : y ^ D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X ^ D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * Polynomial.X ^ (b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hYPowEq, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * y ^ (b 1)
    simp [mul_assoc]

theorem integral_mul_add {L : Type} [Field L] [Algebra ℂ L] {x u v w : L} (hu : integralOverX x u)
    (hWitness : integralOverX x v) (hw : integralOverX x w) : integralOverX x (u - v * w) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := hWitness
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')

theorem pure_y_totalDegree_coeff_ne_zero_of_plane_curve_model {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hP : IsPlaneCurveModel n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t : Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨hNatDegree11, hsep, -⟩ := hP.inf t ht
  have hNonzero : t ≠ 0 := hsep.ne_zero
  have hlt : t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, hDegreeBound33⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hDegreeBound33
    have hm1 : m 1 < Φ.totalDegree := by
      by_contra hcon
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree hNonzero, hNatDegree11] at hlt
  exact lt_irrefl _ hlt

theorem curve_integral_representatives {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : IsPlaneCurveModel n c f Φ L x y) (hDataZ : definesPlaneCurve Φ x y) (hD : hasCurveDegreeBounds n Φ f x y) :
    BoundedRemainderModuloPow n f x y ∧ hasBoundedIntegralLifts n f x y := by
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := pure_y_totalDegree_coeff_ne_zero_of_plane_curve_model hP
  have hTotalDegreeLe4 : Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have hPhiEval : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have hDegreeLe22 : Φ.totalDegree ≤ n := hP.irred2.2
  have hy : integralOverX x y := bounded_eval_of_curve_reduction Φ _ hTotalDegreeLe4 hc0 hPhiEval
  have hfNeZero2 : f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, hP0Mem4, hP0⟩ := hD e he
    set fComplex2 := f.map (Int.castRingHom ℂ) with hfq
    have hfx : Polynomial.aeval x fComplex2 = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have hMapNeZero : fComplex2 ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hfNeZero2
    set g := fComplex2 ^ (m + 2 * n ^ 2) with hg
    have hg0 : g ≠ 0 := pow_ne_zero _ hMapNeZero
    have hgd : g.natDegree = (m + 2 * n ^ 2) * f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) * X 1 ^ (b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) * X 1 ^ (b 1)
      with hP'
    have hsplit : P0 = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g * W + P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hDivMod : (Polynomial.X ^ (b 0) : Polynomial ℂ) =
          g * (Polynomial.X ^ (b 0) / g) + Polynomial.X ^ (b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX : (X 0 : MvPolynomial (Fin 2) ℂ) ^ (b 0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) := by
        rw [← map_mul, ← map_add, ← hDivMod, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have hIntegralW : integralOverX x (aeval ![x, y] W) := integral_bivariate_eval hy W
    have hgx : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f ^ m * Polynomial.aeval x f ^ (2 * n ^ 2) := by
      rw [aeval_polynomial_in_x, hg, map_pow, hfx, ← pow_add]
    have hfm : integralOverX x (Polynomial.aeval x f ^ m) := by
      have := integral_bivariate_eval hy (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (fComplex2 ^ m))
      rwa [aeval_polynomial_in_x, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f ^ m * aeval ![x, y] W, aeval ![x, y] W,
      integral_mul_add he hfm hIntegralW, hIntegralW, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (total_degree_polynomial_in_x_le _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1 : (Polynomial.X ^ (b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr : Polynomial.X ^ (b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := hP0Mem4 b hb
      rw [hgd] at h1
      generalize (m + 2 * n ^ 2) * f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, hP0Mem4, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, hRTotalDegreeLe, hRs⟩ := total_degree_eq_of_top_y_coeff Φ _ hTotalDegreeLe4 hc0 Q
    have hEvalRel := aeval_polynomial_in_x x y G
    have hK : R - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G * P0 = 0 := by
      apply eq_zero_of_dvd_of_degree_y_lt Φ _ Φ.totalDegree hc0
      · apply hDataZ
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, hPhiEval, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, hEvalRel, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, hWitness, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, support_polynomial_in_x_y_zero G u hu, zero_add]
          exact hP0Mem4 v hWitness
    have hREq := sub_eq_zero.1 hK
    have hAevalGNe : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have : Polynomial.aeval x G = 0 := by rw [← hEvalRel, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases hPZeroNeZero2 : P0 = 0
    · rw [hPZeroNeZero2, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain hAevalGNe hPZeroNeZero2
      rw [← hREq] at this
      omega

def weightedSubstitution2 (t : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X * Polynomial.X ^ t)

theorem weighted_substitution_coeff (t : ℕ) (g : Polynomial (Polynomial ℂ)) (N j : ℕ) :
    ((weightedSubstitution2 t g).coeff N).coeff j =
      if j * t ≤ N then (g.coeff j).coeff (N - j * t) else 0 := by
  have h2 : weightedSubstitution2 t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X ^ k) *
      (Polynomial.X ^ (k * t) * (g.coeff k).map Polynomial.C) := by
    rw [weightedSubstitution2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3 : ∀ k, ((Polynomial.C (Polynomial.X ^ k) * (Polynomial.X ^ (k * t) *
      (g.coeff k).map Polynomial.C) : Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k * t ≤ N then (g.coeff k).coeff (N - k * t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5 : k = j
    · subst h5
      by_cases h4 : k * t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h : k = j ∧ k * t ≤ N => h5 h.1)]
      split_ifs with hPowBound44 h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = j ∧ k * t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp

theorem weighted_substitution_degree_le (t W : ℕ) (g : Polynomial (Polynomial ℂ))
    (h : ∀ j, (g.coeff j).natDegree + j * t ≤ W ∨ g.coeff j = 0) :
    (weightedSubstitution2 t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [weighted_substitution_coeff, Polynomial.coeff_zero]
  split_ifs with hjAux
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl

theorem coeff_weight_le_substitution_degree (t : ℕ) (g : Polynomial (Polynomial ℂ)) (j : ℕ) (hj : g.coeff j ≠ 0) :
    (g.coeff j).natDegree + j * t ≤ (weightedSubstitution2 t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := weighted_substitution_coeff t g ((g.coeff j).natDegree + j * t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)

theorem weighted_substitution_ne_zero (t : ℕ) (g : Polynomial (Polynomial ℂ)) (hg : g ≠ 0) :
    weightedSubstitution2 t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := weighted_substitution_coeff t g (k + j * t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm

theorem weighted_degree_det_le {m : ℕ} (N : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W : ℕ) (h : ∀ i j, (N i j).natDegree ≤ W) : N.det.natDegree ≤ m * W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m * W := by simp

theorem eval_det_of_matrix_relation {L : Type} [Field L] [Algebra ℂ L] (x y z : L) {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM : ∀ j : Fin m, z * y ^ (j : ℕ) = ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v : Fin m → L := fun i => y ^ (i : ℕ) with hv'
  have hWitness : M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i) * y ^ (i : ℕ) = z * y ^ (j : ℕ)
    exact (hM j).symm
  have hPowerProperty : ∀ k : ℕ, (M' ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hWitness, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key : ∀ p : Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, hPowerProperty, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm

def hasBoundedPowerExpansion {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) (z : L) : Prop :=
  ∃ g : Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i) * y ^ (i : ℕ)

theorem bounded_power_expansion_zero {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) :
    hasBoundedPowerExpansion x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩

theorem bounded_power_expansion_add {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z w : L}
    (hz : hasBoundedPowerExpansion x y m N z) (hw : hasBoundedPowerExpansion x y m N w) :
    hasBoundedPowerExpansion x y m N (z + w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g + g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem bounded_power_expansion_smul {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z : L} (q : ℂ)
    (hz : hasBoundedPowerExpansion x y m N z) : hasBoundedPowerExpansion x y m N (algebraMap ℂ L q * z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q * g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem bounded_power_expansion_sum {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → L) (h : ∀ i ∈ s, hasBoundedPowerExpansion x y m N (F i)) :
    hasBoundedPowerExpansion x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => bounded_power_expansion_add) (bounded_power_expansion_zero x y m N) h

theorem power_expansion_of_monomial_sum {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    ∀ b a N, a + b ≤ N → hasBoundedPowerExpansion x y m N (x ^ a * y ^ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb : b < m
  · refine ⟨fun i => if (i : ℕ) = b then Polynomial.X ^ a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb : m ≤ b := Nat.le_of_not_lt hb
    have : x ^ a * y ^ b =
        ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (a + s 0) * y ^ (b - m + s 1)) := by
      have hb' : y ^ b = y ^ (b - m) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine bounded_power_expansion_sum _ _ fun s hs => bounded_power_expansion_smul _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega

theorem bounded_expansion_of_support_sum {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (Q : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hQ : Q.totalDegree ≤ N) :
    hasBoundedPowerExpansion x y m N (aeval ![x, y] Q) := by
  rw [aeval_bivariate_eq_sum]
  exact bounded_power_expansion_sum _ _ fun s hs => bounded_power_expansion_smul _
    (power_expansion_of_monomial_sum x y m S cf hS hy _ _ _ ((support_exponent_le_total_degree2 Q s hs).trans hQ))

theorem top_component_eval_degree_le (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have hMonomialDecomp : ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have hNatDegree11 : s 0 + s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have hSupportTerm : ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) i ^ s i).coeff e =
      (Polynomial.C (H.coeff s) * (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl hSupportTerm, Finset.sum_congr rfl hMonomialDecomp, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have : H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]

theorem curve_top_y_coefficient_ne_zero {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : IsPlaneCurveModel n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0 + t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y ^ Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t) * (x ^ (t 0) * y ^ (t 1)) := by
  have hde : 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.irred2.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc : Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.irred2.2, ?_⟩
  have hLeadCoeffNe : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← top_component_eval_degree_le]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0 : Fin 2 →₀ ℕ := Finsupp.single 1 e with htNeZero24
  have hmem : t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hLeadCoeffNe
  have hrel := hP.field.2.2.2.1
  rw [aeval_bivariate_eq_sum, ← Finset.add_sum_erase _ _ hmem] at hrel
  have hAtZero8 : t0 0 = 0 := by simp [t0]
  have htZeroOne : t0 1 = e := by simp [t0]
  rw [hAtZero8, htZeroOne, pow_zero, one_mul] at hrel
  have hl : algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr hLeadCoeffNe
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := support_exponent_le_total_degree2 Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key : y ^ e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u) * (x ^ (u 0) * y ^ (u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring

theorem power_expansion_of_bounded_support {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree + m) ∧
      ∀ j : Fin m, aeval ![x, y] P * y ^ (j : ℕ) =
        ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ) := by
  have h : ∀ j : Fin m,
      hasBoundedPowerExpansion x y m (P.totalDegree + m) (aeval ![x, y] P * y ^ (j : ℕ)) := by
    intro j
    have h1 : aeval ![x, y] P * y ^ (j : ℕ) = aeval ![x, y] (P * MvPolynomial.X 1 ^ (j : ℕ)) := by
      simp
    rw [h1]
    refine bounded_expansion_of_support_sum x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩

theorem det_coefficient_degree_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ t) (φ : Polynomial ℂ) :
    (weightedSubstitution2 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X))).natDegree ≤
      m * (φ.natDegree + t) := by
  set ψ : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ * Polynomial.X) with hψ
  have h1 : weightedSubstitution2 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X)) =
      ((weightedSubstitution2 t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply weighted_degree_det_le
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX : ((weightedSubstitution2 t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, weightedSubstitution2, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC : ((weightedSubstitution2 t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, weightedSubstitution2, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem total_degree_univariate_lift_le (g : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem bounded_expansion_gives_relation {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) : hasPolynomialReduction n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := power_expansion_of_bounded_support x y m S cf hS hy A
  set t := A.totalDegree + m with ht
  set evalA := aeval ![x, y] A with hAL
  have hχ := eval_det_of_matrix_relation x y evalA hm M hM2
  have hCharpolyMonic3 : M.charpoly.Monic := Matrix.charpoly_monic M
  have hNatDegree11 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := det_coefficient_degree_bound M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have hCoeffDegreeLe3 : ∀ k, (M.charpoly.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := coeff_weight_le_substitution_degree t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0 : M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hCharpolyMonic3.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X ^ j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch : ∀ k, h.coeff k = M.charpoly.coeff (k + j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have hEvalEq82 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom evalA h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at hEvalEq82
  set h0 := h.coeff 0 with hhZero2
  have hhZeroNe : h0 ≠ 0 := by rw [hhZero2, hch, zero_add]; exact hj0
  have hlc : h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hhZeroNe
  set ι : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp : (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹) * (h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹ * h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1 : aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom evalA h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom evalA h.divX * evalA =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left hEvalEq82
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1 : (h.divX).coeff i = M.charpoly.coeff (i + 1 + j) := by
      rw [Polynomial.coeff_divX, hch]
    have hIdxLe : i + 1 + j ≤ m := by
      rw [← hNatDegree11]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have hCoeffDegLe : (ι ((h.divX).coeff i)).totalDegree ≤ m * t :=
      (total_degree_univariate_lift_le _).trans (hi1 ▸ hCoeffDegreeLe3 _)
    have hPowDegLe : (A ^ i).totalDegree ≤ m * t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have hMulLe42 : m * t ≤ n * (A.totalDegree + n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3 : h0.natDegree ≤ m * t := by
      rw [hhZero2, hch, zero_add]
      exact hCoeffDegreeLe3 j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))

theorem small_relation_of_power_expansion {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hx : Transcendental ℂ x)
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    SmallRepresentationCriterion n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn : 1 ≤ n := by omega
  have hDegreeLe22 : D ≤ auxDegreeBound3 n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans hDegreeLe22, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := power_expansion_of_bounded_support x y m S cf hS hy P
  set t := P.totalDegree + m with ht
  set φ : Polynomial ℂ := (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) with hφ
  have hPhiNeZero : φ ≠ 0 := pow_ne_zero _ hf
  have hAevalPhi : Polynomial.aeval x φ = Polynomial.aeval x f ^ (2 * n ^ 2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hCharpolyMonic3 : M.charpoly.Monic := Matrix.charpoly_monic M
  have hNatDegree11 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ * Polynomial.X) with hg
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hDegreeLower3 : Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval e (Polynomial.C φ * Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ * e = _
      rw [hAevalPhi]
    rw [h1, Polynomial.aeval_def]
    exact eval_det_of_matrix_relation x y _ hm M hM2
  have hgm : g.coeff m = φ ^ m := by
    have h1 : M.charpoly.coeff m = 1 := by
      have := hCharpolyMonic3.coeff_natDegree
      rwa [hNatDegree11] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ hPhiNeZero hgm.symm
  have hgNatDeg : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hNRange
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ hPhiNeZero
  have hMinpolyDvd : minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he hDegreeLower3
  have hMinpolyMonic : (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := hMinpolyDvd
  have hQVanishing : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have hDegSum : g.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hMinpolyMonic.ne_zero hQVanishing]
  have hLeadCoeff : q.leadingCoeff = φ ^ m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hMinpolyMonic.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, hgNatDeg, hgm]
  have hEvalIdentity4 := det_coefficient_degree_bound M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (weighted_substitution_ne_zero t _ hMinpolyMonic.ne_zero)
    (weighted_substitution_ne_zero t _ hQVanishing)] at hEvalIdentity4
  have hqCoeff := coeff_weight_le_substitution_degree t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hQVanishing)
  rw [← Polynomial.leadingCoeff, hLeadCoeff, Polynomial.natDegree_pow] at hqCoeff
  have hmDegSum : m = μ.natDegree + q.natDegree := by rw [← hgNatDeg, hDegSum]
  have hSubstDeg2 : (weightedSubstitution2 t μ).natDegree ≤ μ.natDegree * t := by
    have e1 : m * (φ.natDegree + t) = m * φ.natDegree + μ.natDegree * t + q.natDegree * t := by
      rw [hmDegSum]; ring
    nlinarith
  have hCoeffDeg4 : ∀ k, (μ.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := coeff_weight_le_substitution_degree t μ k hk
      have : μ.natDegree * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
      omega
  have hMuDegLe : μ.natDegree ≤ n := by omega
  set p := Polynomial.X ^ (n - μ.natDegree) * μ with hp
  have hpmon : p.Monic := (Polynomial.monic_X_pow _).mul hMinpolyMonic
  have hpdeg : p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul hMinpolyMonic, Polynomial.natDegree_X_pow]
    omega
  have hpe : Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ auxDegreeBound3 n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt : m * t ≤ auxDegreeBound3 n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (hCoeffDeg4 _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn : p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2 : ∀ k ∈ Finset.range n,
        p.coeff k • e ^ k = Polynomial.aeval x (p.coeff k) * e ^ k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k) * e ^ k) n, add_comm]
    exact hpe

theorem curve_small_relation_bound {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : IsPlaneCurveModel n c f Φ L x y) : SmallRepresentationCriterion n f x y ∧ hasPolynomialReduction n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := curve_top_y_coefficient_ne_zero hP
  have hfNeZero2 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hfNeZero2
  exact ⟨small_relation_of_power_expansion x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    bounded_expansion_gives_relation x y _ hde hdn S cf hS hy⟩

theorem integral_over_x_of_algebra_map {L : Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y : L}
    (halg : ∀ g : (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (hy : IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have : IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) : ℂ⟮x⟯) : L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have : FiniteDimensional ℂ⟮x⟯ L := by
    have h1 : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2 : ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle : ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩

theorem integral_y_of_polynomial_relation {L : Type} [Field L] [Algebra ℂ L] {x y : L} {P : MvPolynomial (Fin 2) ℂ}
    (hx : Transcendental ℂ x) (hP : P ≠ 0) (h0 : MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let xGen : ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ : MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C xGen, Polynomial.X]
  have key : ∀ (t : L) (Q : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C xGen, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [xGen]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr : (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1 : Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1 : Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2 : pr = 0 := by
      by_contra hNonzero
      exact hx ⟨pr, hNonzero, h1⟩
    have e2 : Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0


theorem curve_y_integral_over_x {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : IsPlaneCurveModel n c f Φ L x y) (hT : coversZerosOfPolynomial f x T) : hasPolynomialOrderBounds f x T := by
  intro u w hu hw m hLocalCases2
  let alg : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : Transcendental ℂ x := hP.field.2.1
  obtain ⟨genWitness, hGenWitness⟩ :=
    integral_over_x_of_algebra_map (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (integral_y_of_polynomial_relation hx hP.irred2.1.ne_zero hP.field.2.2.2.1)
  have hfx : Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint : integralOverX x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0 : u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U : integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W : integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G : integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have hUNeZero : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hGNe : G ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have hfNeZero2 : f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr hfNeZero2
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := dvd_of_height_one_valuation_le hUNeZero (pow_ne_zero m hGNe) (w := W) (fun P hPMem => by
    have hGMem : G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m hPMem
    obtain ⟨hlg, ⟨t, ht⟩, hConstVal5, hlt, -⟩ := height_one_gamma_valuation_apply (L := L) P
    have hValuationMem2 : heightOneGammaValuation L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G hGMem⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [secondaryOrder]
      have hqIntegral : integralOverX x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have hIntQInv : integralOverX x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q : integralClosure (Polynomial ℂ) L := ⟨_, hqIntegral⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, hIntQInv⟩
      have hQInv : Q * Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q * algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have hPolyNeZero9 : Q ≠ 0 := fun h => by
        rw [h, zero_mul] at hQInv
        exact zero_ne_one hQInv
      have h1 := hConstVal5 Q hPolyNeZero9
      change secondaryOrder (heightOneGammaValuation L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ hQInv))
    rcases hLocalCases2 _ hValuationMem2 with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have hWNeZero : W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨hWNeZero, ?_⟩
      have e1 := hConstVal5 W hWNeZero
      have e2 := hConstVal5 U hUNeZero
      change secondaryOrder (heightOneGammaValuation L P w) = _ at e1
      change secondaryOrder (heightOneGammaValuation L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := hConstVal5 G hGNe
      have e2 := hConstVal5 U hUNeZero
      change secondaryOrder (heightOneGammaValuation L P (Polynomial.aeval x f)) = _ at e1
      change secondaryOrder (heightOneGammaValuation L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using hGNe))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h

theorem place_valuation_complex_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (q : ℂ) (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 :=
  ((valuation_order_comparison_iff hWitness.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (hWitness.2 q)

theorem place_valuation_polynomial_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (place_valuation_complex_le_one hWitness q hq).le

theorem aeval_int_eq_aeval_complex_map {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

theorem aeval_int_derivative_eq_map {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem separable_complex_of_rational {f : Polynomial ℤ} (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h

theorem valuation_derivative_at_simple_zero {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hWitness : IsGeometricValuation ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (e : L) (he : integralOverX x e) : v e ≤ 1 := by
  classical
  have hq := place_valuation_polynomial_le_one hWitness
  have hx : v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := valuation_eval_eq_pow_nat_degree_of_one_lt v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact place_valuation_complex_le_one hWitness _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← aeval_int_eq_aeval_complex_map] at key
    have h1 : (1 : Γ) ≤ v x ^ ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP : ∀ P : Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, hpMonic2, hpe⟩ := he
  have hEvalZero : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := valuation_eval_eq_pow_nat_degree_of_one_lt v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(hpMonic2.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, hEvalZero, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm

theorem polynomial_eval_nonzero {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    {c : Polynomial ℂ} (hc : c ≠ 0) : Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)

theorem valuation_polynomial_at_pole {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hx : Transcendental ℂ x) (hWitness : IsGeometricValuation ℂ v) {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    secondaryOrder (v (Polynomial.aeval x (a * b))) =
      secondaryOrder (v (Polynomial.aeval x a)) + secondaryOrder (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (valuation_order_comparison_iff hWitness.1).2.1 _ _ (polynomial_eval_nonzero hx ha) (polynomial_eval_nonzero hx hb)

theorem place_eval_le_one_of_le_one {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {c : Polynomial ℂ} (hc : IsUnit c) : secondaryOrder (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact hWitness.2 r

theorem valuation_x_le_one_of_eval_lt_one {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hWitness : IsGeometricValuation ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (q : Polynomial ℂ) : v (Polynomial.aeval x q) ≤ 1 :=
  valuation_derivative_at_simple_zero hf hWitness hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)

theorem valuation_eval_at_root {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hWitness : IsGeometricValuation ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) {a b : Polynomial ℂ} (hab : IsCoprime a b)
    (ha : 0 < secondaryOrder (v (Polynomial.aeval x a))) : secondaryOrder (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := valuation_order_comparison_iff hWitness.1
  have hNonzero : ∀ q : Polynomial ℂ, 0 < secondaryOrder (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, valuation_order_zero4] at hq
    exact lt_irrefl 0 hq
  have key : ∀ q r : Polynomial ℂ, 0 < secondaryOrder (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r * q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_x_le_one_of_eval_lt_one hf hWitness hfx r))
      ((hA.2.2.2.2.1 _ (hNonzero q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2 : Polynomial.aeval x (u * a) + Polynomial.aeval x (w * b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem order_eval_of_separable {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hx : Transcendental ℂ x)
    (hWitness : IsGeometricValuation ℂ v) (hfx : v (Polynomial.aeval x f) < 1) (c : Polynomial ℂ) :
    secondaryOrder (v (Polynomial.aeval x f)) ∣ secondaryOrder (v (Polynomial.aeval x c)) := by
  have hA := valuation_order_comparison_iff hWitness.1
  have hfAux := aeval_int_derivative_eq_map f x
  have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos : 0 < secondaryOrder (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [hfAux]
    exact (hA.2.2.2.2.1 _ (by rw [← hfAux]; exact polynomial_eval_nonzero hx hF0)).mp hfx
  have hex : ∀ g : Polynomial ℂ, 0 < secondaryOrder (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < secondaryOrder (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g : Polynomial ℂ =>
      0 < secondaryOrder (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < secondaryOrder (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, valuation_order_zero4] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [place_eval_le_one_of_le_one hWitness hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [valuation_polynomial_at_pole hx hWitness hq.ne_zero ha] at h
      by_cases hq' : 0 < secondaryOrder (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg : ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := valuation_eval_at_root hf hWitness hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (polynomial_eval_nonzero hx hg0)).mp (valuation_x_le_one_of_eval_lt_one hf hWitness hfx g)
  rw [← hfAux, hg, valuation_polynomial_at_pole hx hWitness hp.ne_zero hg0,
    show secondaryOrder (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c : Polynomial ℂ =>
    secondaryOrder (v (Polynomial.aeval x p)) ∣ secondaryOrder (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show secondaryOrder (v (Polynomial.aeval x p)) ∣ secondaryOrder (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, valuation_order_zero4]
    exact dvd_zero _
  · intro u hu
    show secondaryOrder (v (Polynomial.aeval x p)) ∣ secondaryOrder (v (Polynomial.aeval x u))
    rw [place_eval_le_one_of_le_one hWitness hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show secondaryOrder (v (Polynomial.aeval x p)) ∣ secondaryOrder (v (Polynomial.aeval x (q * a)))
    rw [valuation_polynomial_at_pole hx hWitness hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq : p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr : IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [valuation_polynomial_at_pole hx hWitness hp.ne_zero hr.ne_zero, place_eval_le_one_of_le_one hWitness hr, add_zero]
    · have h1 := valuation_eval_at_root hf hWitness hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (polynomial_eval_nonzero hx hq.ne_zero)).mp (valuation_x_le_one_of_eval_lt_one hf hWitness hfx q)
      rw [show secondaryOrder (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _

theorem order_eval_nonneg {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hWitness : ∀ g, size2 (v g) = 0) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ secondaryOrder (v (Polynomial.aeval x c))) (q : ℂ⟮x⟯) (hq : q ≠ 0) :
    (k : ℤ) ∣ secondaryOrder (v (q : L)) := by
  obtain ⟨-, hA2, hOrderThird, -⟩ := valuation_order_comparison_iff hWitness
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q : L)).1 q.2
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have hs : Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr : Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), hOrderThird _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))

theorem order_eval_at_pole {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hWitness : ∀ g, size2 (v g) = 0) (hfin : FiniteDimensional ℂ⟮x⟯ L) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ secondaryOrder (v (Polynomial.aeval x c))) (t : L) (ht : secondaryOrder (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, hOrderLast⟩ := valuation_order_comparison_iff hWitness
  have htNeZero24 : t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [secondaryOrder] at ht
  have hli : LinearIndependent ℂ⟮x⟯ (fun j : Fin k => t ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNonzero
    push Not at hNonzero
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o : Fin k → ℤ := fun j => secondaryOrder (v ((g j : L) * t ^ (j : ℕ)))
    have hFilterNonempty : (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := hNonzero
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, hiMem, hiMem12⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o hFilterNonempty
    have hgiNe : g i0 ≠ 0 := by simpa using hiMem
    have hgiCastNe : (g i0 : L) ≠ 0 := by simpa using hgiNe
    have hOrderCongr : ∀ j, g j ≠ 0 → ∃ m : ℤ, o j = k * m + ((j : ℕ) : ℤ) := by
      intro j hj
      have hj' : (g j : L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := order_eval_nonneg hWitness k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ htNeZero24), hm, valuation_order_map_npow hWitness htNeZero24, ht, mul_one]
    have hgt : ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0 + 1 ≤ o j := by
      intro j hj
      by_cases hGAtJZero : g j = 0
      · exact Or.inl hGAtJZero
      right
      have hle := hiMem12 j (by simp [hGAtJZero])
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := hOrderCongr i0 hgiNe
        obtain ⟨m1, hm1⟩ := hOrderCongr j hGAtJZero
        rw [hm0, hm1] at h
        have h0 : ((i0 : ℕ) : ℤ) < k := by exact_mod_cast i0.2
        have h1 : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have hTotalDegreeZero : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := Int.natCast_nonneg _
        have hjNonneg : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hd : m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have : (k : ℤ) * (m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have : (k : ℤ) ≤ k * (m0 - m1) := by nlinarith
            nlinarith
        have hmEq : m0 = m1 := by linarith
        rw [hmEq] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j : L) * t ^ (j : ℕ))
      (Finset.mem_univ i0)
    have hSumOrderBound := hOrderLast (Finset.univ.erase i0) (fun j => (g j : L) * t ^ (j : ℕ)) (o i0 + 1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases hSumOrderBound with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero hgiCastNe (pow_ne_zero _ htNeZero24) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho : o i0 = secondaryOrder (v (∑ j ∈ Finset.univ.erase i0, (g j : L) * t ^ (j : ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank

theorem complex_polynomial_scaled_eval {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (u : R) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm hNonzero
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply hNonzero
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem complex_bivariate_eval_in_extension {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y : E) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem curve_local_valuation_bounds {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : IsPlaneCurveModel n c f Φ L x y) : FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have hCharpolyMonic3 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have hDegreePos3 : 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc : Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have : Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.irred2.1.ne_zero this
    · exact h0
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with hNatDegree11
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hNatDegree11; omega
      · exact absurd rfl hm
    obtain ⟨-, hCoeffDegreeLe3⟩ := complex_polynomial_scaled_eval (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1 : ℂ) hhom
    have htop : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1 : ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have hNonzero : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hNonzero
    rw [Polynomial.leadingCoeff, hnd, htop, hCoeffDegreeLe3, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨liftPoly, hScaledEval2⟩ := complex_polynomial_scaled_eval Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) hCharpolyMonic3
  have hPolyNeZero9 : aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at hScaledEval2
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp hScaledEval2.symm)
  have hAevalZero :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [complex_bivariate_eval_in_extension, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint : IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, hPolyNeZero9, hAevalZero⟩
  have hNatDegree11 : (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y hPolyNeZero9 hAevalZero)).trans liftPoly
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ hNatDegree11⟩

theorem algebraic_over_adjoin_x {L : Type} [Field L] [Algebra ℂ L] {x : L}
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI polyAdjoinAlgebra : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hCoeffDegreeLe3 : ∀ p : Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p : ℂ⟮x⟯) : L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (hCoeffDegreeLe3 p).symm
  have : Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k : L)).1 k.2
    by_cases hs : Polynomial.aeval x s = 0
    · have hkZero : k = 0 := Subtype.ext (by simp [hk, hs])
      rw [hkZero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => Polynomial.coeff q 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, hCoeffDegreeLe3, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg : IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)

theorem exists_integral_multiple_over_x {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    ∃ a s : L, integralOverX x a ∧ integralOverX x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (algebraic_over_adjoin_x hfin g).exists_integral_multiple
  have hyx : Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y * g / Polynomial.aeval x y
    field_simp


theorem curve_finite_extension_over_x {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : IsPlaneCurveModel n c f Φ L x y) (hT : coversZerosOfPolynomial f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, integralOverX x e → v e ≤ 1) ∧
      (∀ v ∈ T, secondaryOrder (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g : L, ∃ a s : L, integralOverX x a ∧ integralOverX x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx : Transcendental ℂ x := hP.field.2.1
  have hsep := separable_complex_of_rational hP.cover.1.1
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [aeval_int_derivative_eq_map]
    exact h0
  obtain ⟨hfin, hrank⟩ := curve_local_valuation_bounds hP
  refine ⟨hfx, fun v hWitness e he => valuation_derivative_at_simple_zero hsep ((hT v).1 hWitness).1 ((hT v).1 hWitness).2.2 e he, ?_,
    exists_integral_multiple_over_x hx hfin⟩
  intro v hWitness
  obtain ⟨hDimZero3, ⟨t, ht⟩, hlt⟩ := (hT v).1 hWitness
  have hA := valuation_order_comparison_iff hDimZero3.1
  have hpos : 0 < secondaryOrder (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := order_eval_at_pole hDimZero3.1 hfin (secondaryOrder (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact order_eval_of_separable hsep hx hDimZero3 hlt c) t ht
  omega

theorem integral_of_local_valuation_bounds {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : coversZerosOfPolynomial f x T) {u : Valuation L Γ} (hu : u ∈ T) (c : ℂ)
    (hc : c ≠ 0) : u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, hConstVal5⟩, -, -⟩ := (hT u).1 hu
  exact ((valuation_order_comparison_iff hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (hConstVal5 c)

theorem divisible_of_local_order_bounds {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : coversZerosOfPolynomial f x T) {u : Valuation L Γ} (hu : u ∈ T) (q : ℕ) :
    u (q : L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q : L) = algebraMap ℂ L (q : ℂ) by simp]
    exact (integral_of_local_valuation_bounds hT hu _ (by exact_mod_cast h)).le

theorem integral_quotient_of_divisibility {L : Type} [Field L] [Algebra ℂ L] {x a s : L} (ha : integralOverX x a)
    (hs : integralOverX x s) (q : ℕ) : integralOverX x (a + (q : L) * s) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold integralOverX at ha hs ⊢
  have hq : IsIntegral (Polynomial ℂ) (q : L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q : Polynomial ℂ))
    have e : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) = (q : L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)


theorem integral_remainder_of_local_bounds {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : coversZerosOfPolynomial f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : hasPolynomialOrderBounds f x T) (hI : ∀ v ∈ T, ∀ e, integralOverX x e → v e ≤ 1)
    (hIntegralFraction : ∀ g : L, ∃ a s : L, integralOverX x a ∧ integralOverX x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (hWitness : v ∈ T) (hv' : v' ∈ T) (hNonzero : v ≠ v') :
    ∃ β, integralOverX x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 hWitness
  obtain ⟨⟨hvSpec, -⟩, hVProp7, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := exists_le_one_and_one_lt_of_ne hlv hvSpec htv hVProp7 hNonzero
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := hIntegralFraction g
  let smallSet : Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card + 1)).filter (fun q => u (a / s + (q : L)) < 1)
  have hSmallCard : ∀ u ∈ T, (smallSet u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [smallSet, Finset.mem_filter] at hq hq'
    by_contra hqScale
    have h1 : u ((q : L) - q') < 1 := by
      have e : (q : L) - q' = (a / s + q) - (a / s + q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2 : u ((q : L) - q') = 1 := by
      have e : (q : L) - q' = algebraMap ℂ L ((q : ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact integral_of_local_valuation_bounds hT hu _ (sub_ne_zero.2 (by exact_mod_cast hqScale))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion smallSet)
    (t := Finset.range (T.card + 1)) (by
      calc (T.biUnion smallSet).card ≤ T.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ hSmallCard
        _ < _ := by simp)
  have hNotSmall : ∀ u ∈ T, ¬ u (a / s + q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z : L := a / s + q with hz
  have hzNeZero : z ≠ 0 := by
    intro h; apply hNotSmall v hWitness; rw [h, map_zero]; exact zero_lt_one
  have hvzOne : v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (divisible_of_local_order_bounds hT hWitness q)))
      (not_lt.1 (hNotSmall v hWitness))
  have hOneLt4 : 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (divisible_of_local_order_bounds hT hv' q) hg')]
    exact hg'
  set w : L := a + (q : L) * s with hw
  have hwz : w = s * z := by rw [hw, hz]; field_simp
  have hw0 : w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 hzNeZero
  have hwI : integralOverX x w := integral_quotient_of_divisibility ha hs q
  set m : ℕ := 1 + (secondaryOrder (v s)).toNat + (secondaryOrder (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, hDecomp⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have LinearGroup := valuation_order_comparison_iff hlu
    rw [hwz, LinearGroup.2.1 _ _ hs0 hzNeZero]
    have : ¬ 0 < secondaryOrder (u z) := fun h => hNotSmall u hu ((LinearGroup.2.2.2.2.1 _ hzNeZero).2 h)
    omega)
  have hfm : ∀ u ∈ T, secondaryOrder (u s) < m → u (Polynomial.aeval x f ^ m * c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have LinearGroup := valuation_order_comparison_iff hlu
    have hf1 : 0 < secondaryOrder (u (Polynomial.aeval x f)) := (LinearGroup.2.2.2.2.1 _ hfx).1 hfu
    have hPowerProperty := valuation_order_map_npow3 hlu hfx m
    have hmLeOrder : (m : ℤ) ≤ m * secondaryOrder (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f ^ m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (LinearGroup.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f ^ m * c) = u (Polynomial.aeval x f ^ m) * u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f ^ m) * 1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f ^ m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1 : v (w * b) = v s := by
      have e : w * b = s + -(Polynomial.aeval x f ^ m * c) := by rw [hDecomp]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v hWitness (by omega))]
    rw [map_mul, hwz, map_mul, hvzOne, mul_one] at h1
    have hvs : v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with hLeadValOne | hLeadValOne
    · rw [hLeadValOne, map_zero]; exact zero_lt_one
    have LinearGroup := valuation_order_comparison_iff hvSpec
    have h1 : v' (w * b) ≤ v' s := by
      have e : w * b = s - Polynomial.aeval x f ^ m * c := by rw [hDecomp]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (LinearGroup.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 hLeadValOne) hs0).1 h1
    rw [LinearGroup.2.1 _ _ hw0 hLeadValOne, hwz, LinearGroup.2.1 _ _ hs0 hzNeZero] at h2
    have h3 : secondaryOrder (v' z) < 0 := by
      have : ¬ 0 ≤ secondaryOrder (v' z) := fun h => absurd ((LinearGroup.2.2.2.1 _ hzNeZero).2 h) (not_le.2 hOneLt4)
      omega
    exact (LinearGroup.2.2.2.2.1 _ hLeadValOne).2 (by omega)

theorem integral_over_x_mul {L : Type} [Field L] [Algebra ℂ L] {x a b : L} (ha : integralOverX x a)
    (hb : integralOverX x b) : integralOverX x (a * b) := by
  unfold integralOverX at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb

theorem integral_over_x_pow {L : Type} [Field L] [Algebra ℂ L] {x a : L} (ha : integralOverX x a) (k : ℕ) :
    integralOverX x (a ^ k) := by
  unfold integralOverX at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k

theorem integral_over_x_finset_sum {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} {S : Finset ι}
    {g : ι → L} (h : ∀ i ∈ S, integralOverX x (g i)) : integralOverX x (∏ i ∈ S, g i) := by
  unfold integralOverX at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h

theorem local_bounds_of_integral {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : coversZerosOfPolynomial f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : hasPolynomialOrderBounds f x T) (hI : ∀ v ∈ T, ∀ e, integralOverX x e → v e ≤ 1)
    (hD : ∀ v ∈ T, secondaryOrder (v (Polynomial.aeval x f)) ≤ D)
    (hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, integralOverX x β ∧ v β = 1 ∧ v' β < 1)
    {v : Valuation L Γ} (hWitness : v ∈ T) (M : ℕ) :
    ∃ ε, integralOverX x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ secondaryOrder (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ secondaryOrder (v' ε) := by
  classical
  obtain ⟨hvSpec2, -, hvf⟩ := (hT v).1 hWitness
  have hDimZero : ∀ g, size2 (v g) = 0 := hvSpec2.1
  have hlg : ∀ v' ∈ T, ∀ g, size2 (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β : L,
      v' ∈ T → v' ≠ v → integralOverX x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h : v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v hWitness v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe : ∀ v' ∈ T.erase v, integralOverX x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0 : ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M * D + M := ⟨_, rfl⟩
  obtain ⟨P, hProdEq55⟩ : ∃ P : L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have hPIntegral : integralOverX x P := hProdEq55 ▸ integral_over_x_finset_sum (fun v' h => (hBe v' h).1)
  have hValP : v P = 1 := by
    rw [hProdEq55, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at hValP
    exact zero_ne_one hValP
  have hOrderPosOther : ∀ v' ∈ T, v' ≠ v → 1 ≤ secondaryOrder (v' P) := by
    intro v' hvPrimeMem hNonzero
    have hmem : v' ∈ T.erase v := Finset.mem_erase.2 ⟨hNonzero, hvPrimeMem⟩
    have hProdNeZero13 : ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have hProdLeOne : v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' hvPrimeMem _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have LinearGroup := valuation_order_comparison_iff (hlg v' hvPrimeMem)
    rw [hProdEq55, ← Finset.mul_prod_erase _ _ hmem, LinearGroup.2.1 _ _ (hB0 v' hmem) hProdNeZero13]
    have h1 := (LinearGroup.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (LinearGroup.2.2.2.1 _ hProdNeZero13).1 hProdLeOne
    omega
  obtain ⟨w, hw⟩ : ∃ w : L, w = P ^ K := ⟨_, rfl⟩
  have hwIntegral : integralOverX x w := hw ▸ integral_over_x_pow hPIntegral K
  have hw0 : w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw : v w = 1 := by rw [hw, map_pow, hValP, one_pow]
  have hOrderIff := valuation_order_comparison_iff hDimZero
  have hOrderZero : secondaryOrder (v w) = 0 := (hOrderIff.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo : ∀ v' ∈ T, v' ≠ v → (K : ℤ) ≤ secondaryOrder (v' w) := by
    intro v' hvPrimeMem hNonzero
    rw [hw, valuation_order_map_npow4 (hlg v' hvPrimeMem) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (hOrderPosOther v' hvPrimeMem hNonzero)
  have hKM : (M : ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w ^ 2) hwIntegral (integral_over_x_pow hwIntegral 2) M (by
    intro v' hvPrimeMem
    rcases eq_or_ne v' v with rfl | hNonzero
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' hvPrimeMem hNonzero
      have hd := hD v' hvPrimeMem
      have h2 : (M : ℤ) * secondaryOrder (v' (Polynomial.aeval x f)) ≤ M * D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w * b, integral_over_x_mul hwIntegral hb, ?_, ?_⟩
  · have key : (w * b - 1) * w = -(Polynomial.aeval x f ^ M * c) := by
      linear_combination (-1 : L) * heq
    by_cases hc0 : Polynomial.aeval x f ^ M * c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0 : w * b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have hfNeZero2 : Polynomial.aeval x f ^ M ≠ 0 := left_ne_zero_of_mul hc0
      have hcNeZero : c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => secondaryOrder (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [hOrderIff.2.1 _ _ hε0 hw0, hOrderIff.2.1 _ _ hfNeZero2 hcNeZero, hOrderZero,
        valuation_order_map_npow4 hDimZero hfx M] at hk
      have hOrderPosF : 0 < secondaryOrder (v (Polynomial.aeval x f)) := (hOrderIff.2.2.2.2.1 _ hfx).1 hvf
      have hOrderCNonneg : 0 ≤ secondaryOrder (v c) := (hOrderIff.2.2.2.1 _ hcNeZero).1 (hI v hWitness c hc)
      have : (M : ℤ) ≤ M * secondaryOrder (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) hOrderPosF
      omega
  · intro v' hvPrimeMem hNonzero
    by_cases hLeadValOne : b = 0
    · left
      rw [hLeadValOne, mul_zero]
    · right
      have LinearGroup := valuation_order_comparison_iff (hlg v' hvPrimeMem)
      rw [LinearGroup.2.1 _ _ hw0 hLeadValOne]
      have h1 := hwo v' hvPrimeMem hNonzero
      have h2 := (LinearGroup.2.2.2.1 _ hLeadValOne).1 (hI v' hvPrimeMem b hb)
      omega

theorem local_bounds_of_polynomial_factor {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : coversZerosOfPolynomial f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : hasPolynomialOrderBounds f x T) (hI : ∀ v ∈ T, ∀ e, integralOverX x e → v e ≤ 1)
    (hD : ∀ v ∈ T, secondaryOrder (v (Polynomial.aeval x f)) ≤ D)
    (hIntegralFraction : ∀ g : L, ∃ a s : L, integralOverX x a ∧ integralOverX x s ∧ s ≠ 0 ∧ g = a / s)
    (hε : ∀ v ∈ T, ∀ M : ℕ, ∃ ε, integralOverX x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ secondaryOrder (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ secondaryOrder (v' ε))
    {v : Valuation L Γ} (hWitness : v ∈ T) (τ : L) (hτ : v τ ≤ 1) (M : ℕ) :
    ∃ b, integralOverX x b ∧ (b = τ ∨ (M : ℤ) ≤ secondaryOrder (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ secondaryOrder (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, hRep⟩ := hIntegralFraction τ
  by_cases ha0 : a = 0
  · refine ⟨0, (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [hRep, ha0, zero_div]
  have hDimZero3 : ∀ w ∈ T, ∀ g, size2 (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint : ∀ w ∈ T, ∀ e, integralOverX x e → e ≠ 0 → 0 ≤ secondaryOrder (w e) := fun w hw e he he0 =>
    ((valuation_order_comparison_iff (hDimZero3 w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1 : ∀ w ∈ T, 1 ≤ secondaryOrder (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((valuation_order_comparison_iff (hDimZero3 w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = ∑ w ∈ T, (secondaryOrder (w s)).toNat := ⟨_, rfl⟩
  have hsS : ∀ w ∈ T, secondaryOrder (w s) ≤ S0 := by
    intro w hw
    have h1 : (secondaryOrder (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (secondaryOrder (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (secondaryOrder (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M + S0 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, hCoeffMem5, hEpsilonClose, hε0⟩ := hε v hWitness (m * D + M + S0 + 1)
  obtain ⟨-, hOrderSecond, -, hNonnegIff, hOrdSum, -, -, hOrdInv, -⟩ := valuation_order_comparison_iff (hDimZero3 v hWitness)
  have hTauNeZero4 : τ ≠ 0 := by rw [hRep]; exact div_ne_zero ha0 hs0
  have hTauNonneg9 : 0 ≤ secondaryOrder (v τ) := (hNonnegIff τ hTauNeZero4).1 hτ
  have hOrderSLe : secondaryOrder (v s) ≤ secondaryOrder (v a) := by
    have := valuation_order_map_div3 (hDimZero3 v hWitness) ha0 hs0
    rw [← hRep] at this
    omega
  have hEpsOne : v ε = 1 := by
    rcases hEpsilonClose with h | h
    · rw [h, map_one]
    · by_cases h0 : ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt : v (ε - 1) < 1 := (hOrdSum _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have hLocalCases2 : ∀ w ∈ T, a * ε = 0 ∨ (s ≠ 0 ∧ secondaryOrder (w s) ≤ secondaryOrder (w (a * ε))) ∨
      (m : ℤ) * secondaryOrder (w (Polynomial.aeval x f)) ≤ secondaryOrder (w (a * ε)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, hEpsOne, mul_one]
      exact hOrderSLe
    · rcases hε0 w hw hwv with h0 | hDegreeLower3
      · left
        rw [h0, mul_zero]
      · by_cases hEpsZeroCase : ε = 0
        · left
          rw [hEpsZeroCase, mul_zero]
        right; right
        rw [(valuation_order_comparison_iff (hDimZero3 w hw)).2.1 a ε ha0 hEpsZeroCase]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at hDegreeLower3
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a * ε) s
    (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha hCoeffMem5) hs m hLocalCases2
  have hbe : b = (a * ε - Polynomial.aeval x f ^ m * c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail : ∀ w ∈ T, -(Polynomial.aeval x f ^ m * c / s) = 0 ∨
      (M : ℤ) ≤ secondaryOrder (w (-(Polynomial.aeval x f ^ m * c / s))) := by
    intro w hw
    by_cases hc0 : c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0 : Polynomial.aeval x f ^ m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, valuation_order_map_div3 (hDimZero3 w hw) (mul_ne_zero hF0 hc0) hs0,
      (valuation_order_comparison_iff (hDimZero3 w hw)).2.1 _ _ hF0 hc0, valuation_order_map_npow5 (hDimZero3 w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4 : (m : ℤ) = M + S0 + 1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit : b - τ = τ * (ε - 1) + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe, hRep]
      ring
    have hErrorOrderBound : τ * (ε - 1) = 0 ∨ (M : ℤ) ≤ secondaryOrder (v (τ * (ε - 1))) := by
      by_cases h0 : ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases hEpsilonClose with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [hOrderSecond _ _ hTauNeZero4 h0]
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      have h5 : (0 : ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases hOrdInv M _ _ hErrorOrderBound (htail v hWitness) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, hValMulW, -, -, -, -, -, hOrdInvW, -⟩ := valuation_order_comparison_iff (hDimZero3 w hw)
    have hsplit : b = a * ε / s + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe]
      ring
    have hErrorOrderBound : a * ε / s = 0 ∨ (M : ℤ) ≤ secondaryOrder (w (a * ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases hEpsZeroCase : ε = 0
      · left
        rw [hEpsZeroCase, mul_zero, zero_div]
      right
      rw [valuation_order_map_div3 (hDimZero3 w hw) (mul_ne_zero ha0 hEpsZeroCase) hs0, hValMulW _ _ ha0 hEpsZeroCase]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact hOrdInvW M _ _ hErrorOrderBound (htail w hw)

theorem integral_lift_of_local_congruence {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : coversZerosOfPolynomial f x T)
    (hb : ∀ v ∈ T, ∀ τ : L, v τ ≤ 1 → ∀ M : ℕ, ∃ b, integralOverX x b ∧ (b = τ ∨ (M : ℤ) ≤ secondaryOrder (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ secondaryOrder (v' b)) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, integralOverX x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ secondaryOrder (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, integralOverX x b ∧ (b = τ v ∨ (m : ℤ) ≤ secondaryOrder (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m : ℤ) ≤ secondaryOrder (v' b) := fun v hWitness => hb v hWitness (τ v) (hτ v hWitness) m
  choose! localTerm4 hLocalTermIntegral hVarWeight hbo using hb'
  refine ⟨∑ v ∈ T, localTerm4 v, ?_, ?_⟩
  · letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v hWitness => hLocalTermIntegral v hWitness
  · intro v hWitness
    have hlg : ∀ g, size2 (v g) = 0 := ((hT v).mp hWitness).1.1
    have hA := valuation_order_comparison_iff hlg
    have hsplit : ∑ v' ∈ T, localTerm4 v' - τ v = (localTerm4 v - τ v) + ∑ v' ∈ T.erase v, localTerm4 v' := by
      rw [← Finset.add_sum_erase T localTerm4 hWitness]; ring
    have hSumOrderBound : ∑ v' ∈ T.erase v, localTerm4 v' = 0 ∨ (m : ℤ) ≤ secondaryOrder (v (∑ v' ∈ T.erase v, localTerm4 v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v hWitness (Finset.ne_of_mem_erase hv').symm
    have hErrorOrderBound : localTerm4 v - τ v = 0 ∨ (m : ℤ) ≤ secondaryOrder (v (localTerm4 v - τ v)) := by
      rcases hVarWeight v hWitness with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m : ℤ) _ _ hErrorOrderBound hSumOrderBound with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)

theorem integral_approximation_of_orders {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Finset (Valuation L Γ)}
    {D : ℕ} (hT : coversZerosOfPolynomial f x T) (hfx : Polynomial.aeval x f ≠ 0) (hM : hasPolynomialOrderBounds f x T)
    (hI : ∀ v ∈ T, ∀ e, integralOverX x e → v e ≤ 1) (hD : ∀ v ∈ T, secondaryOrder (v (Polynomial.aeval x f)) ≤ D)
    (hIntegralFraction : ∀ g : L, ∃ a s : L, integralOverX x a ∧ integralOverX x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, integralOverX x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ secondaryOrder (v (e - τ v)) := by
  have hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, integralOverX x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v hWitness v' hv' hNonzero => integral_remainder_of_local_bounds hT hfx hM hI hIntegralFraction hWitness hv' hNonzero
  have hε := fun v (hWitness : v ∈ T) (M : ℕ) => local_bounds_of_integral hT hfx hM hI hD hβ hWitness M
  exact integral_lift_of_local_congruence hT fun v hWitness τ hτ M => local_bounds_of_polynomial_factor hT hfx hM hI hD hIntegralFraction hε hWitness τ hτ M

theorem lt_one_of_dim_zero_order_pos2 {γ : Γ} (hl : size2 γ = 0) (ho : 1 ≤ secondaryOrder γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [eq_int_gamma_neg_order h0 hl, ← int_gamma_zero, int_gamma_lt_iff]; omega

theorem place_valuation_const_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  have h0 : v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [eq_int_gamma_neg_order h0 (hWitness.1 _), hWitness.2 c, neg_zero, int_gamma_zero]

theorem place_valuation_sub_const_le {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (place_valuation_const_eq_one hWitness hc)

theorem place_valuation_sub_const_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {x : L} (hx : v x ≤ 1) (h : Polynomial ℂ) : v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (place_valuation_sub_const_le hWitness _) (pow_le_one' hx i)

theorem valuation_product_linear_factors {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (z : L)
    (s : Multiset ℂ) (h : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha : v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, hWitness⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, hWitness⟩

theorem place_exists_close_root {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {f : Polynomial ℤ} (hf : f ≠ 0) {x : L} (hfx : v (Polynomial.aeval x f) < 1) :
    ∃ α : ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have hRootFactorization := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx : Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← hRootFactorization]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, place_valuation_const_eq_one hWitness (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := valuation_product_linear_factors v x _ hfx
  exact ⟨α, hα⟩

theorem place_unique_close_root {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {x e : L} {α : ℂ} (hx : v x ≤ 1) (he1 : v e ≤ 1) (hxa : v (x - algebraMap ℂ L α) < 1)
    (he : integralOverX x e) : ∃ β : ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, hpMonic2, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm : q.Monic := hpMonic2.map _
  have hMonomialDecomp : ∀ c : Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr : (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree + 1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α)) * e ^ i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, hMonomialDecomp, mul_assoc]
  have hEvalSmall : v (Polynomial.aeval e q) < 1 := by
    have hle : v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (place_valuation_sub_const_eq_one hWitness hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have hRootFactorization := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have hEvalEq82 : Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← hRootFactorization]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hEvalEq82] at hEvalSmall
  obtain ⟨β, _, hβ⟩ := valuation_product_linear_factors v e _ hEvalSmall
  exact ⟨β, hβ⟩

theorem curve_places_over_polynomial_zeros {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : IsPlaneCurveModel n c f Φ L x y) (hT : coversZerosOfPolynomial f x T) (hI : hasLocalCurveBounds Φ f x T) :
    ∀ v ∈ T, ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v hWitness g hg
  have hValuationMem2 := (hT v).mp hWitness
  have hDimZero3 := hValuationMem2.1
  have hxI : integralOverX x x := by
    unfold integralOverX
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx : v x ≤ 1 := hI.1 v hWitness x hxI
  have hf : f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := place_exists_close_root hDimZero3 hf hValuationMem2.2.2
  have res : ∀ h : L, v h ≤ 1 → ∃ β : ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1 : v (e - h) < 1 := by
      rcases hE v hWitness with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact lt_one_of_dim_zero_order_pos2 (hDimZero3.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := place_unique_close_root hDimZero3 hx (hI.1 v hWitness e he) hα he
    refine ⟨β, ?_⟩
    have hs : h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz : c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs : ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1 * (g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0 * (g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_valuation_sub_const_le hDimZero3 c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_valuation_sub_const_le hDimZero3 c0)) hc1

theorem place_order_sub_const_pos {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {g : L} (hg : g ≠ 0) : v g = intGamma (-secondaryOrder (v g)) :=
  eq_int_gamma_neg_order ((Valuation.ne_zero_iff v).mpr hg) (hWitness.1 g)

theorem place_order_linear_factor {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [place_order_sub_const_pos hWitness ((map_ne_zero _).mpr hq), hWitness.2 q, neg_zero, int_gamma_zero]

theorem place_valuation_linear_combination {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (place_order_linear_factor hWitness hq).le

theorem place_order_at_least_add {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {t : L} (ht : secondaryOrder (v t) = 1) (k : ℕ) :
    v t ^ k = intGamma (-k) := by
  induction k with
  | zero => simp [int_gamma_zero]
  | succ k ih =>
    rw [pow_succ, ih, place_order_sub_const_pos hWitness (ne_zero_of_order_one ht), ht, int_gamma_mul]
    congr 1
    push_cast
    ring

theorem place_order_at_least_smul {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {t : L} (ht : secondaryOrder (v t) = 1) {z : L} (hz : v z < 1) :
    v z ≤ v t := by
  by_cases z0 : z = 0
  · simp [z0]
  have h := place_order_at_least_add hWitness ht 1
  rw [pow_one] at h
  rw [place_order_sub_const_pos hWitness z0, ← int_gamma_zero, int_gamma_lt_iff] at hz
  rw [h, place_order_sub_const_pos hWitness z0, int_gamma_le_iff]
  push_cast
  omega

theorem place_order_filtration_closed {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {t : L} (ht : secondaryOrder (v t) = 1) {z : L} (z0 : z ≠ 0) {k : ℕ}
    (h : v z ≤ v t ^ k) : (k : ℤ) ≤ secondaryOrder (v z) := by
  rw [place_order_at_least_add hWitness ht, place_order_sub_const_pos hWitness z0, int_gamma_le_iff] at h
  omega

def placeOrderSubmodule {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v) (t : L)
    (k : ℕ) : Submodule ℂ L where
  carrier := {z | v z ≤ v t ^ k}
  add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun q z hz => by
    show v (q • z) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (place_valuation_linear_combination hWitness q)).trans hz

theorem order_submodule_codim_le {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (hWitness : IsGeometricValuation ℂ v) {t : L}
    (ht : secondaryOrder (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L) (m : ℕ) :
    finrank ℂ ((placeOrderSubmodule v hWitness t m).comap e) ≤
      finrank ℂ ((placeOrderSubmodule v hWitness t (m + 1)).comap e) + 1 := by
  set U := (placeOrderSubmodule v hWitness t m).comap e
  set U' := (placeOrderSubmodule v hWitness t (m + 1)).comap e
  have hut := ne_zero_of_order_one ht
  let W : Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w : Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw : LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g : Fin 2 → L := fun j => e (u j) / t ^ m
  have hg : ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem : v (e (u j)) ≤ v t ^ m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, hQVanishing, hqv⟩ := hm g hg
  have hsum : ((∑ j, q j • u j : U) : D) ∈ U' := by
    show v (e _) ≤ v t ^ (m + 1)
    have he : e ((∑ j, q j • u j : U) : D) = t ^ m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact place_order_at_least_smul hWitness ht hqv
  have hz : ∑ j, q j • w j = 0 := by
    have hW : (∑ j, q j • u j : U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j : U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact hQVanishing (funext (Fintype.linearIndependent_iff.mp hw q hz))

theorem order_submodule_finrank_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (hWitness : IsGeometricValuation ℂ v) {t : L}
    (ht : secondaryOrder (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L)
    (hint : ∀ d, v (e d) ≤ 1) (k : ℕ) :
    finrank ℂ D ≤ finrank ℂ ((placeOrderSubmodule v hWitness t k).comap e) + k := by
  induction k with
  | zero =>
    have h0 : (placeOrderSubmodule v hWitness t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t ^ 0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := order_submodule_codim_le hWitness ht hm e k
    omega

theorem finrank_iInf_lower_bound {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι : Type}
    (T : Finset ι) (P : ι → Submodule ℂ D) (c : ι → ℕ)
    (h : ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i) + c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega

theorem place_order_conditions_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {f : Polynomial ℤ} (hf : 0 < f.natDegree) {x : L} (h : v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have hfNeZero2 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := valuation_sum_eq_pow_of_one_lt hx (Finset.range (f.natDegree + 1)) (fun i => (f.coeff i : L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree : ℤ) : L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine place_order_linear_factor hWitness ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hfNeZero2
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i : ℤ) : L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact place_valuation_linear_combination hWitness _

theorem aeval_eq_sum_over_support {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (x y : L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m) * x ^ m 0) * y ^ m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem place_bivariate_eval_bound2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {Φ : MvPolynomial (Fin 2) ℂ} {x y : L} (hx : v x ≤ 1) (h0 : aeval ![x, y] Φ = 0)
    (hm : Finsupp.single 1 Φ.totalDegree ∈ Φ.support) : v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := valuation_sum_eq_pow_of_one_lt hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m) * x ^ m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos : 0 < v y ^ Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← aeval_eq_sum_over_support, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have hAtZero8 : (Finsupp.single (1 : Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [hAtZero8, pow_zero, mul_one]
    exact place_order_linear_factor hWitness (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' hNonzero
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply hNonzero
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (place_valuation_linear_combination hWitness _) (pow_le_one' hx _)

theorem degree_y_of_top_component {Φ : MvPolynomial (Fin 2) ℂ}
    (h : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde : 0 < Φ.totalDegree) : Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have hDegOneLt : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with hNatDegree11
    · have hMemSupport3 : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree hMemSupport3
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert hMemSupport3
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := hDegOneLt m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X ^ m 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem degree_y_le_degree_y_mul (Φ Q : MvPolynomial (Fin 2) ℂ) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ * Q) := by
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have hNonzero : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ * Q), map_mul, map_mul, Polynomial.natDegree_mul (hNonzero Φ hΦ) (hNonzero Q hQ)]
  omega

theorem independent_of_degree_y_lt {L : Type} [Field L] [Algebra ℂ L] {Φ : MvPolynomial (Fin 2) ℂ} {x y : L}
    (hDataZ : definesPlaneCurve Φ x y) {de : ℕ} (hde : 0 < de) (hNatDegree11 : Finsupp.single 1 de ∈ Φ.support)
    (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.2 < de) (g : I → ℂ)
    (hg : ∑ p, g p • (x ^ p.1.1 * y ^ p.1.2) = 0) : g = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    ∑ p : I, monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (g p) with hProdEq55
  have hCoeffEq57 : ∀ p : I, P.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [hProdEq55, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval : aeval ![x, y] P = 0 := by
    rw [← hg, hProdEq55, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra hNonzero
  have hP : P ≠ 0 := by
    intro h
    apply hNonzero
    funext p
    rw [← hCoeffEq57 p, h]
    simp
  obtain ⟨Q, hQ⟩ := hDataZ P heval
  have hPolyNeZero9 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have hPhiNeZero2 : Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := degree_y_le_degree_y_mul _ _ hPhiNeZero2 hPolyNeZero9
  rw [← hQ] at h1
  have h2 : de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 hNatDegree11
  have h3 : degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega

theorem curve_monomial_independence {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7}
    (hP : IsPlaneCurveModel n c f Φ L x y) (hT : coversZerosOfPolynomial f x T) (hm : hasLocalLinearFormBounds c x y T cl)
    (hs : ∑ v ∈ T, 84 / branchExponent (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree) :
    hasLocalApproximation n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n ^ 2 + n + 1 := ⟨_, rfl⟩
  have hTotalDegPos : 0 < Φ.totalDegree := by
    by_contra h
    have h0 : Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden : Φ.totalDegree ≤ n := hP.irred2.2
  have hN : quadraticDegreeBound n = 84 * R := by rw [hR]; rfl
  obtain ⟨resultWitness, hRSpec14, hWitnessSpec⟩ := section_defect_numeric_bound hR hden hTotalDegPos hs
  have hsupp := degree_y_of_top_component (hP.inf _ rfl).1 hTotalDegPos
  have hDataZ := (curve_relation_of_hypotheses hP).1
  have h0 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with hDe
  set M := 84 * R * f.natDegree - 2 * (84 * R) - 1 with hMDef
  let I : Finset (ℕ × ℕ) := Finset.range (M + 2 - de) ×ˢ Finset.range de
  let e : (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p : I => x ^ p.1.1 * y ^ p.1.2)
  have hinj : ∀ g, e g = 0 → g = 0 := fun g hg =>
    independent_of_degree_y_lt hDataZ hTotalDegPos hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have hDimZero3 : ∀ v ∈ T, IsGeometricValuation ℂ v ∧ (∃ t, secondaryOrder (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v hWitness => (hT v).mp hWitness
  let tt : Valuation L Γ → L := fun v => if h : ∃ t, secondaryOrder (v t) = 1 then h.choose else 0
  have hUniformizer : ∀ v ∈ T, secondaryOrder (v (tt v)) = 1 := fun v hWitness => by
    simp only [tt, dif_pos (hDimZero3 v hWitness).2.1]
    exact (hDimZero3 v hWitness).2.1.choose_spec
  have hint : ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v hWitness g
    have hvx := place_order_conditions_bound (hDimZero3 v hWitness).1 (by omega : 0 < f.natDegree) (hDimZero3 v hWitness).2.2
    have hvy := place_bivariate_eval_bound2 (hDimZero3 v hWitness).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (place_valuation_linear_combination (hDimZero3 v hWitness).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K : Valuation L Γ → ℕ := fun v => quadraticDegreeBound n / branchExponent (cl v).2
  let P : T → Submodule ℂ (I → ℂ) := fun v =>
    (placeOrderSubmodule v.1 (hDimZero3 v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have hProdApplied := finrank_iInf_lower_bound T.attach P (fun v => K v.1) (fun v _ =>
    order_submodule_finrank_bound (hDimZero3 v.1 v.2).1 (hUniformizer v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have hSumEq : ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / branchExponent (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, dimension_bound_div_factor, ← hR]
    ring
  have hfr : finrank ℂ (I → ℂ) = (M + 2 - de) * de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have hNonzero : T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hProdApplied
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
  set A : MvPolynomial (Fin 2) ℂ := ∑ p : I, C (g p) * X 0 ^ p.1.1 * X 1 ^ p.1.2 with hADef
  have hEvalEq82 : aeval ![x, y] A = e g := by
    simp [hADef, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA : A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p) * X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p) : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1 + p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [hEvalEq82]
    exact fun h => hg0 (hinj g h)
  · intro v hWitness
    have hmem : g ∈ P ⟨v, hWitness⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, hWitness⟩)) hgmem
    have hle : v (e g) ≤ v (tt v) ^ K v := hmem
    rw [hEvalEq82]
    exact place_order_filtration_closed (hDimZero3 v hWitness).1 (hUniformizer v hWitness) (fun h => hg0 (hinj g h)) hle

theorem int_polynomial_lift_degree_le (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem bounded_representative_of_congruence {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y u w b e : L} {m sizeU sizeW sizeB : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hN : hasBoundedIntegralLifts n f x y) (he : integralOverX x e)
    (hu : hasBoundedRepresentation n f x y sizeU u) (hw : hasBoundedRepresentation n f x y sizeW w) (hb : hasBoundedRepresentation n f x y sizeB b)
    (heq : u = w * b + Polynomial.aeval x f ^ m * e) :
    hasBoundedRepresentation n f x y (2 * n ^ 2 * f.natDegree + sizeU + sizeW + sizeB) e := by
  obtain ⟨uBound, huAux, hu⟩ := hu
  obtain ⟨wBound, hwAux2, hw⟩ := hw
  obtain ⟨bBound, hPb, hb⟩ := hb
  have hEvalIdentity4 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0 : MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ)) ^ (m + 2 * n ^ 2))
    ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) ^ (2 * n ^ 2) * uBound - wBound * bBound) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)
        (2 * n ^ 2)).trans (Nat.mul_le_mul_left (2 * n ^ 2) (int_polynomial_lift_degree_le f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add hwAux2 hPb).trans ?_)
      generalize 2 * n ^ 2 * f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, hEvalIdentity4, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring

theorem bounded_lift_of_local_approximation {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {T : Finset (Valuation L Γ)} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hNatDegree11 : f.natDegree ≤ 6 * n ^ 2) (hM : hasPolynomialOrderBounds f x T) (hR : BoundedRemainderModuloPow n f x y)
    (hN : hasBoundedIntegralLifts n f x y) (hW : SmallRepresentationCriterion n f x y) : hasIntegralApproximation n f x y T := by
  intro u w hu hw m sizeU sizeW hBoundU hBoundW hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, hcwEq⟩ := hR b₀ hb₀ m
  have hc : integralOverX x (c₀ + w * w') := by
    let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq : u = w * b + Polynomial.aeval x f ^ m * (c₀ + w * w') := by
    rw [huw, hbw]; ring
  have hcAux := bounded_representative_of_congruence hf hN hc hBoundU hBoundW hcwEq heq
  have hc' := representation_size_bound hNatDegree11 hm hB
  refine ⟨b, c₀ + w * w', hW _ _ hb hcwEq ?_, hW _ _ hc hcAux hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega

theorem bounded_representation_weaken {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y e : L}
    {B B' : ℕ} (h : hasBoundedRepresentation n f x y B e) (hB : B ≤ B') : hasBoundedRepresentation n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩


theorem curve_bounded_integral_lifts {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : IsPlaneCurveModel n c f Φ L x y) (hT : coversZerosOfPolynomial f x T) (hM : hasPolynomialOrderBounds f x T)
    (hI : hasLocalCurveBounds Φ f x T) (hR : BoundedRemainderModuloPow n f x y) (hN : hasBoundedIntegralLifts n f x y) (hW : SmallRepresentationCriterion n f x y)
    (cl : Valuation L Γ → Fin 4 × Fin 7) :
    hasIntegralApproximation n f x y T ∧ ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), hasBoundedApproximation n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have hNatDegree11 : f.natDegree ≤ 6 * n ^ 2 := hP.cover.1.2.1
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq : f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have hfNeZero2 : f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 hfNeZero2
  refine ⟨bounded_lift_of_local_approximation hf hNatDegree11 hM hR hN hW, ?_⟩
  have hDimZero3 : ∀ v ∈ T, (∀ g, size2 (v g) = 0) ∧ secondaryOrder (v 1) = 0 := fun v hWitness => by
    obtain ⟨hp, -, -⟩ := (hT v).1 hWitness
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv : ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v hWitness => ((hT v).1 hWitness).2.2
  let τ : Valuation L Γ → L := fun v => if h : ∃ t, secondaryOrder (v t) = 1 then h.choose else 0
  have hτ : ∀ v ∈ T, secondaryOrder (v (τ v)) = 1 := fun v hWitness => by
    have h := ((hT v).1 hWitness).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have hTauNeZero4 : ∀ v ∈ T, τ v ≠ 0 := fun v hWitness h => by
    have := hτ v hWitness
    rw [h, map_zero] at this
    simp [secondaryOrder] at this
  have hτ1 : ∀ v ∈ T, v (τ v) ≤ 1 := fun v hWitness =>
    ((valuation_map_le_iff_order_ge (hDimZero3 v hWitness).1 (hTauNeZero4 v hWitness) one_ne_zero).2
      (by rw [(hDimZero3 v hWitness).2, hτ v hWitness]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, hApproxSpec9⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have hUnifOrderOne : ∀ v ∈ T, secondaryOrder (v ϖ) = 1 := by
    intro v hWitness
    rcases valuation_order_normalized (hDimZero3 v hWitness).1 (hDimZero3 v hWitness).2 (hfv v hWitness) (hI.1 v hWitness w hw) hee (hApproxSpec9 v hWitness)
      with h | h
    · rw [h]
      exact hτ v hWitness
    · have hNonzero : ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [secondaryOrder] at h
      have hlt : v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, valuation_map_le_iff_order_ge (hDimZero3 v hWitness).1 (hTauNeZero4 v hWitness) hNonzero, hτ v hWitness]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v hWitness
  let σ : Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1 : ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE : ∀ i a, ∃ e', integralOverX x e' ∧ hasBoundedRepresentation n f x y ((quadraticDegreeBound n + 2 * n ^ 2) * f.natDegree + n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (quadraticDegreeBound n : ℤ) ≤ secondaryOrder (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, hApproxSpec9⟩ := hI.2.2 (σ i a) (quadraticDegreeBound n) (hσ1 i a)
    obtain ⟨e', w, hwBound, hw, hee, hnum⟩ := hR e he (quadraticDegreeBound n)
    exact ⟨e', hwBound, hnum, fun v hWitness =>
      valuation_order_normalized (hDimZero3 v hWitness).1 (hDimZero3 v hWitness).2 (hfv v hWitness) (hI.1 v hWitness w hw) hee (hApproxSpec9 v hWitness)⟩
  choose ε hEpsilonClose hε2 hLocalEstimate20 using hE
  have hUniformizer3 : hasBoundedRepresentation n f x y (30 * n ^ 4) ϖ := bounded_representation_weaken hnum (small_remainder_degree_le hNatDegree11)
  have hEpsRep : ∀ i a, hasBoundedRepresentation n f x y (1600 * n ^ 4) (ε i a) :=
    fun i a => bounded_representation_weaken (hε2 i a) (large_remainder_degree_le hNatDegree11)
  refine ⟨ϖ, ε, hϖ, hUniformizer3, hW ϖ _ hϖ hUniformizer3 (quartic_degree_cost_le_error (by norm_num)),
    fun i a => ⟨hEpsilonClose i a, hEpsRep i a, hW _ _ (hEpsilonClose i a) (hEpsRep i a) (quartic_degree_cost_le_error (by norm_num))⟩,
    fun v hWitness => ⟨hUnifOrderOne v hWitness, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := hLocalEstimate20 i a v hWitness
    simpa only [σ, h, ↓reduceIte] using this
  · have := hLocalEstimate20 i a v hWitness
    simpa only [σ, h, ↓reduceIte, sub_zero] using this

theorem integral_over_x_add {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : integralOverX x g)
    (hh : integralOverX x h) : integralOverX x (g + h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh

theorem integral_over_x_sub {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : integralOverX x g)
    (hh : integralOverX x h) : integralOverX x (g * h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh

theorem integral_over_x_product {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : integralOverX x g)
    (hh : integralOverX x h) : integralOverX x (g - h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh

theorem integral_over_x_power {L : Type} [Field L] [Algebra ℂ L] {x g : L} (hg : integralOverX x g) (k : ℕ) :
    integralOverX x (g ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k

theorem integral_over_x_aeval {L : Type} [Field L] [Algebra ℂ L] (x : L) (p : Polynomial ℂ) :
    integralOverX x (Polynomial.aeval x p) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)

theorem integral_over_x_int_cast {L : Type} [Field L] [Algebra ℂ L] (x : L) (k : ℤ) : integralOverX x (k : L) := by
  have := integral_over_x_aeval x (k : Polynomial ℂ)
  rwa [map_intCast] at this

theorem integral_over_x_sum {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} (s : Finset ι)
    (g : ι → L) (hg : ∀ i ∈ s, integralOverX x (g i)) : integralOverX x (∑ i ∈ s, g i) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg

theorem integral_over_x_zero {L : Type} [Field L] [Algebra ℂ L] (x : L) : integralOverX x 0 := by
  have := integral_over_x_aeval x 0
  rwa [map_zero] at this

theorem one_le_total_degree_of_irreducible2 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)

theorem total_degree_x_lift_le_nat_degree (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem aeval_int_polynomial_power_lift {L : Type} [Field L] [Algebra ℂ L] (x y : L) (f : Polynomial ℤ) (k : ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^ k) =
      Polynomial.aeval x f ^ k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp

theorem aeval_int_polynomial_power {L : Type} [Field L] [Algebra ℂ L] (x : L) (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ) ^ k) = Polynomial.aeval x f ^ k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem bounded_representation_mono3 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y e : L} {B B' : ℕ} (hB : B ≤ B') (h : hasBoundedRepresentation n f x y B e) : hasBoundedRepresentation n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩

theorem bounded_representation_add {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : hasBoundedRepresentation n f x y B g) (hh : hasBoundedRepresentation n f x y B h) :
    hasBoundedRepresentation n f x y B (g + h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩

theorem bounded_representation_sub {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : hasBoundedRepresentation n f x y B g) (hh : hasBoundedRepresentation n f x y B h) :
    hasBoundedRepresentation n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩

theorem bounded_representation_zero {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (B : ℕ) : hasBoundedRepresentation n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩

theorem bounded_representation_sum {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {B : ℕ} {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, hasBoundedRepresentation n f x y B (g i)) :
    hasBoundedRepresentation n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (hasBoundedRepresentation n f x y B) (fun _ _ => bounded_representation_add)
    (bounded_representation_zero x y B) hg

theorem bounded_representation_aeval {n : ℕ} (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    hasBoundedRepresentation n f x y (Q.totalDegree + 2 * n ^ 2 * f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2 * n ^ 2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (total_degree_x_lift_le_nat_degree _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, aeval_int_polynomial_power_lift, mul_comm]

theorem bounded_representation_mul {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B B' : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : hasBoundedIntegralLifts n f x y)
    (hgh : integralOverX x (g * h)) (hg : hasBoundedRepresentation n f x y B g) (hh : hasBoundedRepresentation n f x y B' h) :
    hasBoundedRepresentation n f x y (B + B') (g * h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ) ^ (2 * n ^ 2)) (P * Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, aeval_int_polynomial_power]
  ring

theorem bounded_representation_pow {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g : L} {B : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : hasBoundedIntegralLifts n f x y) (hgIntegral2 : integralOverX x g)
    (hg : hasBoundedRepresentation n f x y B g) (k : ℕ) : hasBoundedRepresentation n f x y ((k + 1) * B) (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := bounded_representation_mul hf hN
      (by rw [← pow_succ]; exact integral_over_x_power hgIntegral2 _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring

theorem bounded_representation_one {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hn : 1 ≤ n) : hasSmallRelation n f x y 0 := by
  refine ⟨bounded_representation_zero x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega : n ≠ 0)]

theorem support_total_degree_bound {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem top_y_coeff_of_irreducible {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ)
    (ht : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := one_le_total_degree_of_irreducible2 hi
  have hCoeffEq57 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := support_total_degree_bound (Finset.mem_filter.1 hm).1
    by_cases h1 : m 1 = Φ.totalDegree
    · have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, hCoeffEq57]
  rw [this, Polynomial.natDegree_zero] at ht
  omega

theorem integral_of_top_y_coeff {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0 : aeval ![x, y] Φ = 0) : integralOverX x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ * Φ.coeff m) * Polynomial.X ^ (m 0)) *
    Polynomial.X ^ (m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := support_total_degree_bound hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm hNonzero
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := support_total_degree_bound hm
        exact hNonzero (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs : aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]

theorem eval_affine_form {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    ratio_scalar_descends c 1 x y i = aeval ![x, y] (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [ratio_scalar_descends]

theorem affine_form_total_degree_le_one2 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1 : ∀ (q : ℂ) (j : Fin 2), (C q * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _

theorem integral_affine_form {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) {x y : L}
    (hy : integralOverX x y) (i : Fin 4) : integralOverX x (ratio_scalar_descends c 1 x y i) := by
  have hx : integralOverX x x := by
    have := integral_over_x_aeval x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1 : integralOverX x 1 := by
    have := integral_over_x_aeval x 1
    rwa [map_one] at this
  unfold ratio_scalar_descends
  exact integral_over_x_add (integral_over_x_add (integral_over_x_sub (integral_over_x_int_cast x _) h1)
    (integral_over_x_sub (integral_over_x_int_cast x _) hx))
    (integral_over_x_sub (integral_over_x_int_cast x _) hy)

theorem curve_bounded_affine_forms {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : IsPlaneCurveModel n c f Φ L x y) (hT : coversZerosOfPolynomial f x T) (hm : hasLocalLinearFormBounds c x y T cl)
    (hI : hasLocalCurveBounds Φ f x T) (hBoundedRepresentation : hasIntegralApproximation n f x y T) (hN : hasBoundedIntegralLifts n f x y) (hp : hasBoundedApproximation n f x y T cl ϖ ε) :
    hasIntegralAuxiliaries n c f x y ϖ ε := by
  have hn : 1 ≤ n := (one_le_total_degree_of_irreducible2 hP.irred2.1).trans hP.irred2.2
  have hφ : 2 * n ^ 2 * f.natDegree ≤ 12 * n ^ 4 := by
    have := Nat.mul_le_mul_left (2 * n ^ 2) hP.cover.1.2.1
    nlinarith
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hfNeZero2 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 hfNeZero2
  have hOneLeFourth : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have hFourthLeSixth3 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hPowFiveSix : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN : 7 * n ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; nlinarith
  obtain ⟨hIdealMem6, hUniformizer3, -, hpFourth, hpFifth⟩ := hp
  have hy : integralOverX x y := integral_of_top_y_coeff (top_y_coeff_of_irreducible hP.irred2.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have hRatioIntegral : ∀ i, integralOverX x (ratio_scalar_descends c 1 x y i) := integral_affine_form c hy
  have hRepBound3 : ∀ i, hasBoundedRepresentation n f x y (1 + 12 * n ^ 4) (ratio_scalar_descends c 1 x y i) := fun i => by
    rw [eval_affine_form]
    exact bounded_representation_mono3 (Nat.add_le_add (affine_form_total_degree_le_one2 c i) hφ)
      (bounded_representation_aeval f x y _)
  have hIntOne3 : integralOverX x 1 := by
    have := integral_over_x_aeval x 1
    rwa [map_one] at this
  have hOneRep : hasBoundedRepresentation n f x y (1600 * n ^ 4) 1 := by
    have := bounded_representation_aeval (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact bounded_representation_mono3 (by omega) this
  have hDimZero3 : ∀ v ∈ T, ∀ g, size2 (v g) = 0 := fun v hWitness => ((hT v).1 hWitness).1.1
  have hfo : ∀ v ∈ T, secondaryOrder (v (Polynomial.aeval x f)) ≤ n := fun v hWitness =>
    (hI.2.1 v hWitness).trans (by exact_mod_cast hP.irred2.2)
  have hPiOrderBound : ∀ v ∈ T, orderAtLeast2 v 1 ϖ := fun v hWitness => Or.inr (hpFifth v hWitness).1.ge
  have hz : ∀ v ∈ T, ∀ e, integralOverX x e → orderAtLeast2 v 0 e := fun v hWitness e he =>
    order_at_least_zero_of_le_one (hDimZero3 v hWitness) (hI.1 v hWitness e he)
  obtain ⟨_b, γ, _hb, hγ, hGammaRep⟩ := hBoundedRepresentation (ϖ ^ n) 0 (integral_over_x_power hIdealMem6 n)
    (integral_over_x_zero x) 1 (n * (30 * n ^ 4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact bounded_representation_pow hf hN hIdealMem6 hUniformizer3 k)
    (bounded_representation_zero x y 0) (by unfold quadraticDegreeBound; nlinarith) (by nlinarith)
    (fun v hWitness => order_at_least_of_pow_factor (order_at_least_pow (hPiOrderBound v hWitness) n)
      (by have := hfo v hWitness; push_cast; linarith))
  have hsum : ∀ v ∈ T, orderAtLeast2 v (quadraticDegreeBound n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v hWitness
    have h1 : ∑ i : Fin 4, ∑ a : Fin 7, (if (i, a) = cl v then (1 : L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1 : L) else 0)]
      simp
    have h2 : (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1 : L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine order_at_least_sum (hDimZero3 v hWitness) _ _ fun i _ => order_at_least_sum (hDimZero3 v hWitness) _ _ fun a _ => ?_
    by_cases h : (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((hpFifth v hWitness).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((hpFifth v hWitness).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, hEtaMem9, hη, hEtaRep⟩ := hBoundedRepresentation ((∑ i, ∑ a, ε i a) - 1) 0
    (integral_over_x_product
      (integral_over_x_sum _ _ fun i _ => integral_over_x_sum _ _ fun a _ => (hpFourth i a).1) hIntOne3)
    (integral_over_x_zero x) 1 (1600 * n ^ 4) 0
    (bounded_representation_sub (bounded_representation_sum _ _ fun i _ => bounded_representation_sum _ _ fun a _ =>
      (hpFourth i a).2.1) hOneRep)
    (bounded_representation_zero x y 0) (by unfold quadraticDegreeBound; nlinarith) (by nlinarith)
    (fun v hWitness => order_at_least_of_pow_factor (hsum v hWitness) (by have := hfo v hWitness; push_cast; linarith))
  have hE : ∀ i a, ∃ e : Fin 4 → L, (∀ j, hasSmallRelation n f x y (e j)) ∧ (a ≠ 0 →
      ε i a * ratio_scalar_descends c 1 x y i = ϖ * e 0 + Polynomial.aeval x f * e 1 ∧
      ε i a * ϖ ^ (a : ℕ) = ratio_scalar_descends c 1 x y i * e 2 + Polynomial.aeval x f ^ 7 * e 3) := by
    intro i a
    by_cases ha : a = 0
    · exact ⟨0, fun _ => bounded_representation_one x y hn, fun h => absurd ha h⟩
    have hOneLeA : (1 : ℤ) ≤ ((a : ℕ) : ℤ) := by
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have haLeSix : (a : ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have hPowRep : hasBoundedRepresentation n f x y (180 * n ^ 4) (ϖ ^ (a : ℕ)) := by
      rw [hk]
      exact bounded_representation_mono3 (by nlinarith) (bounded_representation_pow hf hN hIdealMem6 hUniformizer3 k)
    have hClassOrder : ∀ v ∈ T, cl v = (i, a) → secondaryOrder (v (ratio_scalar_descends c 1 x y i)) = ((a : ℕ) : ℤ) := by
      intro v hWitness h
      have hl := (hm v hWitness).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨bWitness, c1, hb1, hc1, h1⟩ := hBoundedRepresentation (ε i a * ratio_scalar_descends c 1 x y i) ϖ
      (integral_over_x_sub (hpFourth i a).1 (hRatioIntegral i)) hIdealMem6 1 (1600 * n ^ 4 + (1 + 12 * n ^ 4)) (30 * n ^ 4)
      (bounded_representation_mul hf hN (integral_over_x_sub (hpFourth i a).1 (hRatioIntegral i)) (hpFourth i a).2.1 (hRepBound3 i))
      hUniformizer3 (by unfold quadraticDegreeBound; nlinarith) (by nlinarith) (fun v hWitness => by
        refine valuation_le_of_pow_factor ?_ (ne_zero_of_order_ne_zero (v := v) (by rw [(hpFifth v hWitness).1]; norm_num))
        rw [(hpFifth v hWitness).1]
        by_cases h : cl v = (i, a)
        · refine order_at_least_mono (by linarith) (order_at_least_mul (hz v hWitness _ (hpFourth i a).1)
            (Or.inr (hClassOrder v hWitness h).ge : orderAtLeast2 v ((a : ℕ) : ℤ) (ratio_scalar_descends c 1 x y i)))
        · refine order_at_least_mono ?_
            (order_at_least_mul (((hpFifth v hWitness).2 i a).2 h) (hz v hWitness _ (hRatioIntegral i)))
          have : 7 * (n : ℤ) ≤ quadraticDegreeBound n := by exact_mod_cast hnN
          linarith)
    obtain ⟨bWitnessPow, c2, hb2, hcIntegral, h2⟩ := hBoundedRepresentation (ε i a * ϖ ^ (a : ℕ)) (ratio_scalar_descends c 1 x y i)
      (integral_over_x_sub (hpFourth i a).1 (integral_over_x_power hIdealMem6 _)) (hRatioIntegral i) 7
      (1600 * n ^ 4 + 180 * n ^ 4) (1 + 12 * n ^ 4)
      (bounded_representation_mul hf hN (integral_over_x_sub (hpFourth i a).1 (integral_over_x_power hIdealMem6 _))
        (hpFourth i a).2.1 hPowRep) (hRepBound3 i)
      (by unfold quadraticDegreeBound; nlinarith) (by nlinarith) (fun v hWitness => by
        by_cases h : cl v = (i, a)
        · refine valuation_le_of_pow_factor ?_ (ne_zero_of_order_ne_zero (v := v) (by rw [hClassOrder v hWitness h]; omega))
          rw [hClassOrder v hWitness h]
          refine order_at_least_mono (by linarith) (order_at_least_mul (hz v hWitness _ (hpFourth i a).1)
            (order_at_least_pow (hPiOrderBound v hWitness) (a : ℕ)))
        · refine order_at_least_of_pow_factor (order_at_least_mono ?_ (order_at_least_mul (((hpFifth v hWitness).2 i a).2 h)
            (order_at_least_pow (hPiOrderBound v hWitness) (a : ℕ)))) (le_refl _)
          have := hfo v hWitness
          have : 7 * (n : ℤ) ≤ quadraticDegreeBound n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![bWitness, c1, bWitnessPow, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact hcIntegral
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination hGammaRep
  · linear_combination hEtaRep

theorem place_integral_eval_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {g : L} (hg : v g ≤ 1) : 0 ≤ secondaryOrder (v g) := by
  by_cases h0 : v g = 0
  · simp [secondaryOrder, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := hWitness.1 g
  rw [← ht] at hg hl ⊢
  have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega

theorem scaled_complex_bivariate_eval {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ)
    (u : R) (D : ℕ) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' hNonzero
      split_ifs with hD
      · exfalso
        apply hNonzero
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem curve_local_affine_form_bounds {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : IsPlaneCurveModel n c f Φ L x y) : integralOverX x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold integralOverX
  set D := Φ.totalDegree with hD
  have hc0 : Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have hNatDegree11 : Finsupp.degree (Finsupp.single (1 : Fin 2) D) = D := by simp
    have htop := scaled_complex_bivariate_eval (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd hNatDegree11 h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι : Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh : (Polynomial.aeval y : Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, hCoeffDegreeLe3⟩ := scaled_complex_bivariate_eval (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => sum_exponents_le_total_degree hm)
  have hNonzero : (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [hCoeffDegreeLe3, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have hNatDegEq2 : (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hNonzero
  have hlc : (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, hNatDegEq2]
    simp only [ι]
    rw [hCoeffDegreeLe3, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this

theorem integral_over_x_bivariate_aeval {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : integralOverX x y)
    (A : MvPolynomial (Fin 2) ℂ) : integralOverX x (aeval ![x, y] A) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold integralOverX at hy ⊢
  have hx : IsIntegral (Polynomial ℂ) x := by
    have : algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have : algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q : MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa

theorem integral_over_x_mul_closed {L : Type} [Field L] [Algebra ℂ L] {x e e' : L} (h : integralOverX x e)
    (h' : integralOverX x e') : integralOverX x (e * e') := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold integralOverX at h h' ⊢
  exact h.mul h'

theorem integral_over_x_pow_closed {L : Type} [Field L] [Algebra ℂ L] {x e : L} (h : integralOverX x e) (k : ℕ) :
    integralOverX x (e ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold integralOverX at h ⊢
  exact h.pow k

theorem curve_auxiliary_conditions {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : IsPlaneCurveModel n c f Φ L x y) (hT : coversZerosOfPolynomial f x T) (hI : hasLocalCurveBounds Φ f x T)
    (hBoundedRepresentation : hasIntegralApproximation n f x y T) (hN : hasBoundedIntegralLifts n f x y) (hA : hasLocalApproximation n f x y T cl) (hCurveData6 : hasPolynomialReduction n x y)
    (hp : hasBoundedApproximation n f x y T cl ϖ ε) : hasLocalAuxiliaries n f x y ϖ ε := by
  obtain ⟨A, hAMem, hANonneg, hAv⟩ := hA
  obtain ⟨U, r, hr, hRepresentationBound3, hWeightMemAll, hNatDegLe⟩ := hCurveData6 A hANonneg
  obtain ⟨hIdealMem6, ⟨hpIdeal, hpMem9, hpNorm⟩, -, hε, hWitness⟩ := hp
  obtain ⟨hn, hDA, hSecDeg, hSecCoeff, hSecBound, hCoverLast⟩ := section_defect_degree_inequality hAMem hP.cover.1.2.1
  have hAI : integralOverX x (aeval ![x, y] A) := integral_over_x_bivariate_aeval (curve_local_affine_form_bounds hP) A
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    simp at hAMem
  have hfm : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 hfNeZero2
  have hMapAeval : Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key : ∀ i a, ∃ e0 e1 : L, hasSmallRelation n f x y e0 ∧ hasSmallRelation n f x y e1 ∧
      ε i a * aeval ![x, y] A = ϖ ^ (quadraticDegreeBound n / branchExponent a) * e0 + Polynomial.aeval x f ^ quadraticDegreeBound n * e1 := by
    intro i a
    obtain ⟨hCoeffMem5, ⟨hEpsMem, hPε, hEpsSpec4⟩, -⟩ := hε i a
    have hm1 : 1 ≤ branchExponent a := by fin_cases a <;> simp [branchExponent]
    have hConvLeSeven : branchExponent a ≤ 7 := by fin_cases a <;> simp [branchExponent]
    have hLieBound : 84 ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; omega
    generalize hk : quadraticDegreeBound n / branchExponent a = k
    have hOrderOne9 : 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have hkLe : k ≤ quadraticDegreeBound n := hk ▸ Nat.div_le_self _ _
    have hUnifPowRep : hasBoundedRepresentation n f x y (k * (30 * n ^ 4)) (ϖ ^ k) := by
      refine hN (ϖ ^ k) (integral_over_x_pow_closed hIdealMem6 k)
        ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2 * (k - 1))) (hpIdeal ^ k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hpMem9)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [map_pow, hpNorm, map_pow, hMapAeval, Nat.add_sub_cancel]
      ring
    have hProdRep : hasBoundedRepresentation n f x y (1600 * n ^ 4 + A.totalDegree) (ε i a * aeval ![x, y] A) :=
      ⟨hEpsMem * A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, hEpsSpec4]; ring⟩
    have hsum : 1600 * n ^ 4 + A.totalDegree + k * (30 * n ^ 4) ≤ 10 ^ 5 * n ^ 6 := by
      have hFourthLeSixth : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
      have hDegBound : k * (30 * n ^ 4) ≤ 7560 * n ^ 6 := by
        calc k * (30 * n ^ 4) ≤ (252 * n ^ 2) * (30 * n ^ 4) :=
              Nat.mul_le_mul_right _ (hkLe.trans hCoverLast)
          _ = 7560 * n ^ 6 := by ring
      omega
    have hTermDichotomy : ∀ v ∈ T, ε i a * aeval ![x, y] A = 0 ∨
        (ϖ ^ k ≠ 0 ∧ secondaryOrder (v (ϖ ^ k)) ≤ secondaryOrder (v (ε i a * aeval ![x, y] A))) ∨
        ((quadraticDegreeBound n : ℕ) : ℤ) * secondaryOrder (v (Polynomial.aeval x f)) ≤ secondaryOrder (v (ε i a * aeval ![x, y] A)) := by
      intro v hValuationMem2
      by_cases hu : ε i a * aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have hEpsNe : ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨hPiOrderBound, hClassOrder⟩ := hWitness v hValuationMem2
      have hValPiNe : v ϖ ≠ 0 := by
        intro h
        rw [h] at hPiOrderBound
        simp [secondaryOrder] at hPiOrderBound
      have hPiNe : ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 hValPiNe
      refine ⟨pow_ne_zero _ hPiNe, ?_⟩
      have hVProperty : IsGeometricValuation ℂ v := ((hT v).1 hValuationMem2).1
      rw [map_pow, order_pow3 hValPiNe, hPiOrderBound, map_mul,
        order_mul9 ((Valuation.ne_zero_iff v).2 hEpsNe) ((Valuation.ne_zero_iff v).2 hANonneg)]
      have hε0 : 0 ≤ secondaryOrder (v (ε i a)) := place_integral_eval_le_one hVProperty (hI.1 v hValuationMem2 _ hCoeffMem5)
      have hAvAt := hAv v hValuationMem2
      by_cases hc : cl v = (i, a)
      · rw [hc] at hAvAt
        simp only at hAvAt
        rw [hk] at hAvAt
        push_cast
        linarith
      · rcases (hClassOrder i a).2 hc with h | h
        · exact absurd h hEpsNe
        · have hk' : (k : ℤ) ≤ quadraticDegreeBound n := by exact_mod_cast hkLe
          have : (0 : ℤ) ≤ ((quadraticDegreeBound n / branchExponent (cl v).2 : ℕ) : ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := hBoundedRepresentation _ _ (integral_over_x_mul_closed hCoeffMem5 hAI)
      (integral_over_x_pow_closed hIdealMem6 k) (quadraticDegreeBound n) _ _ hProdRep hUnifPowRep le_rfl hsum hTermDichotomy
    exact ⟨e0, e1, he0, he1, he⟩
  choose firstEntry secondEntry hENonneg hEBound hE using key
  refine ⟨A, U, r, fun i a j => ![firstEntry i a, secondEntry i a] j, ?_, hSecDeg, hWeightMemAll.trans hSecCoeff, hAMem, hr,
    hNatDegLe.trans hSecBound, hRepresentationBound3, ?_⟩
  · intro i a j
    fin_cases j
    · exact hENonneg i a
    · exact hEBound i a
  · intro i a
    simpa using hE i a

end PlaneCurveBounds

theorem diophantine_conclusion_of_few_options : GrowthParametersOfFewOptimal := by
  intro n c f Φ L _ _ x y hP hCover
  obtain ⟨T, cl, hT, hClassOrder, hs⟩ := hCover
  have hA := PlaneCurveBounds.curve_relation_of_hypotheses hP
  have hD := PlaneCurveBounds.curve_extension_degree_bound hP
  obtain ⟨hR, hN⟩ := PlaneCurveBounds.curve_integral_representatives hP hA.1 hD
  obtain ⟨hW, hCurveData6⟩ := PlaneCurveBounds.curve_small_relation_bound hP
  have hM := PlaneCurveBounds.curve_y_integral_over_x hP hT
  obtain ⟨hfx, hI0, hProdNeZero13, hIntegralFraction⟩ := PlaneCurveBounds.curve_finite_extension_over_x hP hT
  have hI : PlaneCurveBounds.hasLocalCurveBounds Φ f x T := ⟨hI0, hProdNeZero13, PlaneCurveBounds.integral_approximation_of_orders hT hfx hM hI0 hProdNeZero13 hIntegralFraction⟩
  have hres := PlaneCurveBounds.curve_places_over_polynomial_zeros hP hT hI
  have hm : PlaneCurveBounds.hasLocalLinearFormBounds c x y T cl := fun v hWitness => ⟨hClassOrder v hWitness, hres v hWitness⟩
  have hC := PlaneCurveBounds.curve_monomial_independence hP hT hm hs
  obtain ⟨hBoundedRepresentation, ϖ, ε, hp⟩ := PlaneCurveBounds.curve_bounded_integral_lifts hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    PlaneCurveBounds.curve_bounded_affine_forms hP hT hm hI hBoundedRepresentation hN hp, PlaneCurveBounds.curve_auxiliary_conditions hP hT hI hBoundedRepresentation hN hC hCurveData6 hp⟩

end ArithmeticCore.DiophantineExamples.Field
