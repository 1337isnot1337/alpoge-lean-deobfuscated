import RationalAbc.Certificates.Derivative
import RationalAbc.LocalEstimate.Translation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integer derivative coefficients and the representation convolution

Project 11, P.M44118:199–231, P.M81871:13–107,
P.M62496:27–38, P.M21505:14–86.
Original mathematics: Alpöge–Anonymous–Claude.

Translate the integral structure constants and the original dual-polynomial
argument for finite operator representations. The prime-shift coefficient
results are handled separately in PR #52. The strict-weight regular
representation is not part of this packet.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section Naturality
variable {R₀ : Type} [CommRing R₀]

-- Project 11 · P.M44118 · lines 199–211 · adapted
-- Interchange the two families in the same Taylor expansion.
private theorem derivative_coefficient_symmetry (I J : WittMultiIndex dep)
    (R : WittCoordinatePolynomial R₀ dep) :
    (wittDerivative p R₀ J R).coeff I = (wittDerivative p R₀ I R).coeff J := by
  classical
  let B := WittCoordinatePolynomial R₀ dep
  let T := WittCoordinatePolynomial B dep
  have hw : ∀ Q : B, evalWitt R₀ dep
      (mapFamily (C : B →+* T) (wittVariables p dep R₀)) Q = C Q := fun Q => by
    have h := map_evalWitt (IsScalarTower.toAlgHom R₀ B T) (wittVariables p dep R₀) Q
    rw [evalWitt_variables] at h
    exact h.symm
  have hv : ∀ Q : B, evalWitt R₀ dep (wittVariables p dep B) Q =
      MvPolynomial.map (algebraMap R₀ B) Q := by
    have h : evalWitt R₀ dep (wittVariables p dep B) = mapAlgHom (Algebra.ofId R₀ B) := by
      refine algHom_ext fun v => ?_
      rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
    exact DFunLike.congr_fun h
  rw [wittDerivative_eq_coeff J, expandAtSum, add_comm,
    evalWitt_add _ _ R (s := insert I (expandAtSum p dep R₀ R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, hv, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, hv, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

-- Project 11 · P.M44118 · lines 228–231
theorem witt_derivative_commute (I J : WittMultiIndex dep) :
    Commute (wittDerivative p R₀ I) (wittDerivative p R₀ J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, derivative_derivative_sum I J Q subset_rfl,
    derivative_derivative_sum J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [derivative_coefficient_symmetry]

-- Temporary private dependency: P.M44118:233–240, also submitted in PR #59.
-- Use the shared coefficient evaluation argument until #59 lands, then remove this helper.
private theorem wittDerivative_map_coefficients {A : Type} [CommRing A]
    (f : R₀ →+* A) (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial R₀ dep) :
    wittDerivative p A I (MvPolynomial.map f Q) =
      MvPolynomial.map f (wittDerivative p R₀ I Q) := by
  letI : Algebra R₀ A := f.toAlgebra
  have h := evalWitt_derivative (p := p) (wittVariables p dep A) I Q
  have heval : ∀ R : WittCoordinatePolynomial R₀ dep,
      evalWitt R₀ dep (wittVariables p dep A) R = MvPolynomial.map f R := by
    intro R
    have e : evalWitt R₀ dep (wittVariables p dep A) = mapAlgHom (Algebra.ofId R₀ A) := by
      refine algHom_ext fun v => ?_
      rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
    rw [e]
    rfl
  rw [heval] at h
  refine Eq.trans ?_ h
  rw [wittDerivative_eq_coeff, expandAtSum, evalWitt, evalWitt]
  exact congrArg (fun G : WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep => G.coeff I)
    (aeval_map_algebraMap A _ Q)

end Naturality

-- Project 11 · P.M81871 · line 13
-- Integral structure constants, independent of the coefficient ring.
def integerDerivativeCoefficient (p : ℕ) [Fact p.Prime] (I J L : WittMultiIndex dep) : ℤ :=
  (wittDerivative p ℤ J (monomial L 1)).coeff I

-- Project 11 · P.M81871 · lines 15–19
theorem monomial_derivative_integer_coefficient {A : Type} [CommRing A]
    (I J L : WittMultiIndex dep) :
    (wittDerivative p A J (monomial L 1)).coeff I =
      (integerDerivativeCoefficient p I J L : A) := by
  have h := wittDerivative_map_coefficients (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [MvPolynomial.map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

-- Project 11 · P.M81871 · lines 21–24
theorem integer_derivative_coefficient_degree [DecidableEq ι] {I J L : WittMultiIndex dep}
    (h : integerDerivativeCoefficient p I J L ≠ 0) :
    slotDegree p L = slotDegree p I + slotDegree p J := by
  obtain ⟨b, hb, hw⟩ := support_derivative (p := p) (MvPolynomial.mem_support_iff.mpr h)
  have e : b = L := by simpa [support_monomial] using hb
  rwa [e] at hw

-- Project 11 · P.M81871 · lines 26–29 · adapted
theorem integer_derivative_coefficient_symmetry (I J L : WittMultiIndex dep) :
    integerDerivativeCoefficient p I J L = integerDerivativeCoefficient p J I L := by
  exact derivative_coefficient_symmetry (p := p) I J (monomial L (1 : ℤ))

-- Project 11 · P.M81871 · lines 31–41
theorem derivative_coeff_integer_sum {A : Type} [CommRing A]
    (I J : WittMultiIndex dep) (Q : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : Q.support ⊆ s) :
    (wittDerivative p A J Q).coeff I =
      ∑ L ∈ s, integerDerivativeCoefficient p I J L • Q.coeff L := by
  classical
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [MvPolynomial.notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, monomial_derivative_integer_coefficient, smul_eq_mul, zsmul_eq_mul, mul_comm]

-- Project 11 · P.M81871 · w181771 · adapted
omit [Fact p.Prime] in
theorem eval_polynomial_sum {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (y : WittFamily p ι S) (T : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : T.support ⊆ s) :
    evalWitt A dep y T = ∑ I ∈ s, T.coeff I • evalWitt A dep y (monomial I 1) := by
  classical
  conv_lhs => rw [T.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [MvPolynomial.notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

-- Project 11 · P.M81871 · lines 52–54
theorem eval_monomial_map_family {A B S : Type} [CommRing A] [CommRing B]
    [CommRing S] [Algebra A S] [Algebra B S]
    (y : WittFamily p ι A) (I : WittMultiIndex dep) :
    evalWitt B dep (mapFamily (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (evalWitt A dep y (monomial I 1)) := by
  simp [evalWitt, aeval_monomial, mapFamily, map_finsuppProd, WittVector.map_coeff]

-- Project 11 · P.M81871 · lines 56–62
theorem eval_zero_family_constantCoeff {A S : Type} [CommRing A] [CommRing S]
    [Algebra A S] (Q : WittCoordinatePolynomial A dep) :
    evalWitt A dep (0 : WittFamily p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := map_evalWitt (Algebra.ofId A S) (0 : WittFamily p ι A) Q
  have h0 : mapFamily (Algebra.ofId A S : A →+* S) (0 : WittFamily p ι A) = 0 := by
    funext l
    exact map_zero (WittVector.map (Algebra.ofId A S : A →+* S))
  have hz : evalWitt A dep (0 : WittFamily p ι A) = MvPolynomial.aeval (0 : WittCoordIdx dep → A) := by
    refine algHom_ext fun v => ?_
    simp [evalWitt_X]
  rw [h0, hz, MvPolynomial.aeval_zero, algebraMap_self, RingHom.id_apply] at h
  exact h.symm

-- Project 11 · P.M81871 · lines 64–79
theorem derivative_eigen_of_witt_multiplicativity {A : Type} [CommRing A]
    {T : WittCoordinatePolynomial A dep}
    (h : ∀ x y : WittFamily p ι (WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep),
      evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T)
    (I : WittMultiIndex dep) :
    wittDerivative p A I T = C (T.coeff I) * T := by
  have h1 : evalWitt A dep
      (mapFamily (C : WittCoordinatePolynomial A dep →+*
        WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep)
        (wittVariables p dep A)) T = C T := by
    have e := map_evalWitt
      (IsScalarTower.toAlgHom A (WittCoordinatePolynomial A dep)
        (WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep))
      (wittVariables p dep A) T
    rw [evalWitt_variables] at e
    exact e.symm
  have h2 : evalWitt A dep (wittVariables p dep (WittCoordinatePolynomial A dep)) T =
      MvPolynomial.map C T := by
    have e : evalWitt A dep (wittVariables p dep (WittCoordinatePolynomial A dep)) =
        mapAlgHom (Algebra.ofId A (WittCoordinatePolynomial A dep)) := by
      refine algHom_ext fun v => ?_
      rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
    rw [e]
    rfl
  rw [wittDerivative_eq_coeff, expandAtSum, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

-- Project 11 · P.M81871 · lines 81–87
theorem witt_multiplicativity_of_derivative_eigen {A S : Type}
    [CommRing A] [CommRing S] [Algebra A S] {T : WittCoordinatePolynomial A dep}
    (h : ∀ I, wittDerivative p A I T = C (T.coeff I) * T)
    (x y : WittFamily p ι S) :
    evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T := by
  classical
  rw [evalWitt_add x y T (s := (expandAtSum p dep A T).support ∪ T.support) Finset.subset_union_left,
    eval_polynomial_sum y T (s := (expandAtSum p dep A T).support ∪ T.support) Finset.subset_union_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

-- Project 11 · P.M81871 · lines 91–98
theorem mul_mem_span_of_generators {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    {s s' : Set E} {M : Submodule R E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M)
    {x y : E} (hx : x ∈ Submodule.span R s) (hy : y ∈ Submodule.span R s') :
    x * y ∈ M := by
  have e := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at e
  refine Submodule.span_le.mpr ?_ e
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

-- Project 11 · P.M81871 · lines 100–107
theorem integer_derivative_sum_mem [DecidableEq ι] {R E : Type} [CommRing R] [AddCommGroup E]
    [Module R E] {M : Submodule R E}
    (I J : WittMultiIndex dep) (s : Finset (WittMultiIndex dep))
    {t : WittMultiIndex dep → E}
    (h : ∀ L, slotDegree p L = slotDegree p I + slotDegree p J → t L ∈ M) :
    ∑ L ∈ s, integerDerivativeCoefficient p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : integerDerivativeCoefficient p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (integer_derivative_coefficient_degree h0)) _

section Representation
variable {K : Type} [Field K]

-- Project 11 · P.M62496 · line 27
def operatorValue {E : Type} [Ring E] [Algebra K E]
    (t : WittMultiIndex dep →₀ E) (y : WittFamily p ι K) : E :=
  t.sum fun I x => evalWitt K dep y (monomial I 1) • x

-- Project 11 · P.M62496 · lines 30–34
structure WittOperatorRepresentation (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {ι : Type} {dep : ι → ℕ} {E : Type} [Ring E] [Algebra K E]
    (t : WittMultiIndex dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ y z : WittFamily p ι K, operatorValue (p := p) (K := K) t (y + z) =
    operatorValue (p := p) (K := K) t y * operatorValue (p := p) (K := K) t z

variable {E : Type} [Ring E] [Algebra K E] {t : WittMultiIndex dep →₀ E}

-- Project 11 · P.M21505 · lines 14–23
omit [Fact p.Prime] in
theorem polynomial_eq_of_witt_evaluations [Infinite K]
    {P Q : WittCoordinatePolynomial K dep}
    (h : ∀ y : WittFamily p ι K, evalWitt K dep y P = evalWitt K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : WittFamily p ι K := fun l =>
    WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : evalWitt K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have e := h y
  rwa [hy] at e

-- Project 11 · P.M21505 · line 28
def dualCoefficientPolynomial (t : WittMultiIndex dep →₀ E) (φ : Module.Dual K E) :
    WittCoordinatePolynomial K dep :=
  ∑ I ∈ t.support, monomial I (φ (t I))

-- Project 11 · P.M21505 · lines 30–36
theorem coeff_dualCoefficientPolynomial (φ : Module.Dual K E) (I : WittMultiIndex dep) :
    (dualCoefficientPolynomial t φ).coeff I = φ (t I) := by
  classical
  rw [dualCoefficientPolynomial, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

-- Project 11 · P.M21505 · lines 38–40
theorem support_dualCoefficientPolynomial (φ : Module.Dual K E) :
    (dualCoefficientPolynomial t φ).support ⊆ t.support := fun I hI => by
  rw [MvPolynomial.mem_support_iff, coeff_dualCoefficientPolynomial] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

-- Project 11 · P.M21505 · lines 43–45
omit [Fact p.Prime] in
theorem eval_dualCoefficientPolynomial (φ : Module.Dual K E) (y : WittFamily p ι K) :
    evalWitt K dep y (dualCoefficientPolynomial t φ) = φ (operatorValue (p := p) (K := K) t y) := by
  rw [eval_polynomial_sum y _ (support_dualCoefficientPolynomial φ), operatorValue, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by
    rw [coeff_dualCoefficientPolynomial, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

-- Project 11 · P.M21505 · lines 47–50
theorem mapFamily_algebraMap_self (y : WittFamily p ι K) :
    mapFamily (algebraMap K K) y = y := by
  funext l
  refine WittVector.ext fun j => ?_
  simp [mapFamily, WittVector.map_coeff]

-- Project 11 · P.M21505 · lines 52–63
theorem exists_coefficient_polynomial {A : Type} [CommRing A]
    (t : WittMultiIndex dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : WittCoordinatePolynomial A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : WittCoordinatePolynomial A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 =>
    MvPolynomial.mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

-- Project 11 · P.M21505 · lines 67–71
theorem translate_dualCoefficientPolynomial (h : WittOperatorRepresentation p K t)
    (φ : Module.Dual K E) (y : WittFamily p ι K) :
    LocalEstimate.translateWitt dep K y (dualCoefficientPolynomial t φ) =
      dualCoefficientPolynomial t (φ ∘ₗ LinearMap.mulLeft K (operatorValue (p := p) (K := K) t y)) :=
  polynomial_eq_of_witt_evaluations (p := p) fun x => by
    rw [LocalEstimate.eval_translate, mapFamily_algebraMap_self,
      eval_dualCoefficientPolynomial, eval_dualCoefficientPolynomial, h.add]
    rfl

-- Project 11 · P.M21505 · lines 73–77
theorem derivative_dualCoefficientPolynomial (h : WittOperatorRepresentation p K t)
    (φ : Module.Dual K E) (J : WittMultiIndex dep) :
    wittDerivative p K J (dualCoefficientPolynomial t φ) =
      dualCoefficientPolynomial t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  polynomial_eq_of_witt_evaluations (p := p) fun y => by
    rw [← LocalEstimate.coeff_translate, translate_dualCoefficientPolynomial h,
      coeff_dualCoefficientPolynomial, eval_dualCoefficientPolynomial]
    rfl

-- Project 11 · P.M21505 · lines 79–86
theorem operator_representation_convolution (h : WittOperatorRepresentation p K t)
    (I J : WittMultiIndex dep) :
    t I * t J = ∑ L ∈ t.support, integerDerivativeCoefficient p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := derivative_coeff_integer_sum (p := p) I J (dualCoefficientPolynomial t φ)
    (support_dualCoefficientPolynomial φ)
  rw [derivative_dualCoefficientPolynomial h, coeff_dualCoefficientPolynomial] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeff_dualCoefficientPolynomial, map_zsmul]

-- Project 11 · P.M62496 · lines 37–38
def operatorDegreeSpan (p : ℕ) (K : Type) [Field K] {E : Type} [Ring E]
    [Algebra K E] [DecidableEq ι] (t : WittMultiIndex dep →₀ E) (S : (ι → ℕ) → Prop) :
    Submodule K E :=
  Submodule.span K {x | ∃ I, S (slotDegree p I) ∧ x = t I}

end Representation

end RationalAbcReading.Elimination
