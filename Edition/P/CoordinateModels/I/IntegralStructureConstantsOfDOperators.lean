/- Reading edition
Defines integer structure constants for D operators on monomials, shows they are symmetric
and respect slot degree, and characterises polynomials whose evaluation turns Witt
addition into multiplication.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.residueLifting
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def degree_scaleCols_le (I J L : WittMultiIndex dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_D_monomial_cast (I J L : WittMultiIndex dep) :
    (D p A J (monomial L 1)).coeff I = (degree_scaleCols_le p I J L : A) := by
  rw [← map_one (Int.castRingHom A), ← map_monomial, diff_map, coeff_map, degree_scaleCols_le, eq_intCast]

theorem slotDegree_eq_of_structConst_ne [DecidableEq ι] {I J L : WittMultiIndex dep} (h : degree_scaleCols_le p I J L ≠ 0) :
    slotDegree p L = slotDegree p I + slotDegree p J := by
  have hI : I ∈ (D p ℤ J (monomial L (1 : ℤ))).support := mem_support_iff.mpr h
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support (p := p) hI
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)] at e

theorem structConst_comm (I J L : WittMultiIndex dep) : degree_scaleCols_le p I J L = degree_scaleCols_le p J I L := by
  have e := congrArg (fun E => constantCoeff (E (monomial L (1 : ℤ))))
    (diff_commute (p := p) (K := ℤ) I J).eq
  simp only [Module.End.mul_apply, constant_coeff_diff] at e
  exact e

private theorem sum_coeff_smul_monomial_eq (Q : CoordPolynomial A dep) {s : Finset (WittMultiIndex dep)} (hs : Q.support ⊆ s) :
    ∑ L ∈ s, Q.coeff L • monomial L (1 : A) = Q := calc
  _ = ∑ L ∈ s, monomial L (Q.coeff L) :=
    Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  _ = ∑ L ∈ Q.support, monomial L (Q.coeff L) :=
    (Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, monomial_zero]).symm
  _ = Q := Q.as_sum.symm

theorem coeff_D_eq_sum (I J : WittMultiIndex dep) (Q : CoordPolynomial A dep) {s : Finset (WittMultiIndex dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, degree_scaleCols_le p I J L • Q.coeff L := by
  conv_lhs => rw [← sum_coeff_smul_monomial_eq Q hs]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_D_monomial_cast, zsmul_eq_mul, smul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem ev_eq_sum_monomials (z : CoordinateFamily p ι S) (Q : CoordPolynomial A dep) {s : Finset (WittMultiIndex dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [← sum_coeff_smul_monomial_eq Q hs]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun I _ => map_smul _ _ _)

theorem ev_map_monomial {B : Type} [CommRing B] [Algebra B S] (y : CoordinateFamily p ι A) (I : WittMultiIndex dep) :
    ev B dep (CoordinateFamily.map (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (ev A dep y (monomial I 1)) := by
  simp only [ev, aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, CoordinateFamily.map,
    WittVector.map_coeff]

theorem ev_zero (Q : CoordPolynomial A dep) :
    ev A dep (0 : CoordinateFamily p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have e : ev A dep (0 : CoordinateFamily p ι S) = (Algebra.ofId A S).comp (ev A dep (0 : CoordinateFamily p ι A)) :=
    algHom_ext fun v => by simp [ev_X]
  rw [e, AlgHom.comp_apply, ev_zero4, Algebra.ofId_apply]

theorem D_eq_C_mul_of_exponential {T : CoordPolynomial A dep}
    (h : ∀ x y : CoordinateFamily p ι (CoordPolynomial (CoordPolynomial A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (I : WittMultiIndex dep) : D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (CoordinateFamily.map (C : CoordPolynomial A dep →+* CoordPolynomial (CoordPolynomial A dep) dep) (wittVariables p dep A)) T = C T := by
    let φ := IsScalarTower.toAlgHom A (CoordPolynomial A dep) (CoordPolynomial (CoordPolynomial A dep) dep)
    exact (ev_map_eq φ (wittVariables p dep A) T).symm.trans (congrArg φ (ev_witt_variables T))
  have h2 : ev A dep (wittVariables p dep (CoordPolynomial A dep)) T = MvPolynomial.map C T := by
    have e := ev_witt_variables (p := p) (MvPolynomial.map (algebraMap A (CoordPolynomial A dep)) T)
    rw [ev, aeval_map_algebraMap] at e
    exact e
  rw [diff_eq_coeff_addition_pullback, wittAdditionPullback, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem exponential_of_D_eq {T : CoordPolynomial A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : CoordinateFamily p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  have h₁ : (wittAdditionPullback p dep A T).support ⊆ (wittAdditionPullback p dep A T).support ∪ T.support :=
    Finset.subset_union_left
  have h₂ : T.support ⊆ (wittAdditionPullback p dep A T).support ∪ T.support := Finset.subset_union_right
  rw [ev_add_taylor x y T h₁, ev_eq_sum_monomials y T h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, map_mul, algHom_C, Algebra.smul_def]
  ring

end points

theorem mul_mem_of_span_mul {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E}
    {M : Submodule K E} (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') : x * y ∈ M := by
  have hM : Submodule.span K s * Submodule.span K s' ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  exact hM (Submodule.mul_mem_mul hx hy)

theorem structConst_sum_mem [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : WittMultiIndex dep) (s : Finset (WittMultiIndex dep)) {t : WittMultiIndex dep → E}
    (h : ∀ L, slotDegree p L = slotDegree p I + slotDegree p J → t L ∈ M) : ∑ L ∈ s, degree_scaleCols_le p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  rcases eq_or_ne (degree_scaleCols_le p I J L) 0 with h0 | h0
  · simp [h0]
  · exact zsmul_mem (h L (slotDegree_eq_of_structConst_ne h0)) _

end AuxiliaryTheory.CoordinateModels.WittPolynomials.residueLifting
