/- Reading edition
Shows nonzero algebraic numbers of bounded height have valuation one under valuations of
residue characteristic exceeding the bound, and that bounded-height numbers form a finite
set.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.V.ValuationDominanceForBivariatePolynomials

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.CongruenceOrbitProjectors
open Polynomial PureShimuraBounds2.K
variable {V : ValuationSubring ℂ} {R p : ℕ} {z : ℂ}

theorem ne_top_of_prime_valuation_lt_one (hp : p.Prime) (l : V.valuation p < 1) : V ≠ ⊤ := by
  rintro rfl
  have := (ValuationSubring.valuation_le_one_iff ⊤ (p : ℂ)⁻¹).2 trivial
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)))] at this
  exact l.not_ge this
open Classical in
theorem valuation_bounded_algebraic_eq_one (algebraic_height_properties : algebraicHeightProperties) (hp : p.Prime) (b : R < p) (l : V.valuation p < 1) (h : flagWeightsSatisfy R z) : V.valuation z = if z = 0 then 0 else 1 := by
  split_ifs with e
  · simp [e]
  have := (V.valuation_le_one_iff _).2 ((algebraic_height_properties R _ (algebraic_height_properties R z h).2.2.1).2.2.2.2.2.1 p hp b V l)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 e))] at this
  exact le_antisymm ((V.valuation_le_one_iff _).2 ((algebraic_height_properties R z h).2.2.2.2.2.1 p hp b V l)) this
theorem equivariant_exponent_bounds (algebraic_height_properties : algebraicHeightProperties) : UniformBoundStatement := by
  intro R S _ d h p hp b V l
  obtain ⟨q, hq, c, W, m, s⟩ := h R
  have k : ∀ P : MvPolynomial (FiniteCoords.ι ℂ Unit) ℂ, productCoeff R P → flagWeightsSatisfy R (ev () P) := fun P h => by
    have : IsEmpty (FiniteCoords.ι ℂ Unit) := inferInstanceAs (IsEmpty Empty)
    rw [ev, MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]; exact h.2 0
  refine d ⟨W, ne_top_of_prime_valuation_lt_one hq m⟩ () ⟨V, ne_top_of_prime_valuation_lt_one hp l⟩ () (fun P Q u v => ?_) s
  show W.valuation _ ≤ W.valuation _ ↔ V.valuation _ ≤ V.valuation _
  rw [valuation_bounded_algebraic_eq_one algebraic_height_properties hq c m (k P u), valuation_bounded_algebraic_eq_one algebraic_height_properties hq c m (k Q v), valuation_bounded_algebraic_eq_one algebraic_height_properties hp b l (k P u), valuation_bounded_algebraic_eq_one algebraic_height_properties hp b l (k Q v)]
  split_ifs <;> simp
theorem finite_bounded_algebraic (R : ℕ) : {z : ℂ | flagWeightsSatisfy R z}.Finite := by
  classical
  refine (bUnion_roots_finite (Int.castRingHom ℂ) R (Set.finite_Icc (-R : ℤ) R)).subset fun z ⟨P, a, b, c, d⟩ =>
    Set.mem_iUnion₂.2 ⟨P, ⟨b, fun i => abs_le.1 (c i)⟩, Multiset.mem_toFinset.2 ((mem_roots
      ((Polynomial.map_ne_zero_iff Int.cast_injective).2 a)).2 ((eval_map _ _).trans d))⟩
theorem uniform_valuation_exponent (algebraic_height_properties : algebraicHeightProperties) : ValuationDenominatorBound := by
  intro R S V c r d un h x xV y s
  by_contra n
  obtain ⟨x0, y2, hxy⟩ := hundred_le_lam (R := R) xV (le_trans (by norm_num) (show 65536 ≤ R from r)) (show R ≤ A 1 R from (lt_ack_right 6 R).le) n
  obtain ⟨u, u1, k⟩ := exists_unit_bivariate_valuation_le_iff (finite_bounded_algebraic R) (fun z t => ⟨integers_mem_valuationSubring (algebraic_height_properties R z t).2.2.2.2.1, integers_mem_valuationSubring (algebraic_height_properties R _ (algebraic_height_properties R z t).2.2.1).2.2.2.2.1⟩) xV x0 y2.le hxy
  have hUxMem : u * x ∈ V := mul_mem ((V.valuation_le_one_iff u).1 u1.le) xV
  have t0 : ((c.factorial : ℂ) * (u * x)) ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 c.factorial_ne_zero)
    (mul_ne_zero (by rintro rfl; simp at u1) x0))
  have hVNeTop : V ≠ ⊤ := by rintro rfl; exact n trivial
  have s' : S V (u * x, y) := by simpa using un x y u 1 u1 (map_one _) s
  have := h _ hUxMem _ (d ⟨V, hVNeTop⟩ (u * x, y) ⟨V, hVNeTop⟩ (u * x, ((c.factorial * (u * x)) ^ c)⁻¹ * y)
    (k _ (eventually_low_gap_top (pow_mem (mul_mem (natCast_mem V _) hUxMem) c) t0)) s')
  rw [mul_inv_cancel_left₀ t0] at this
  exact y2.not_ge ((V.valuation_le_one_iff y).2 this)

end PureShimuraBounds2.CongruenceOrbitProjectors
