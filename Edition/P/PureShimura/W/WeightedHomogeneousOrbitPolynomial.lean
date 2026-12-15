/- Reading edition
Proves the root-scaling identity for elementary symmetric coefficients of linear-factor
products and constructs monic weighted-homogeneous polynomials vanishing on finite
congruence-invariant orbits of polynomial-growth sections.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.heightSubmodule.Q
open Polynomial PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P
open PureShimura2.L (canonical_heights_holds3)

theorem coeff_prod_X_sub_C_mul {ι : Type} (S : Finset ι) (a : ι → ℂ) (J : ℂ) (e : ℕ) :
    (∏ f ∈ S, (X - C (J * a f))).coeff e = J ^ (S.card - e) * (∏ f ∈ S, (X - C (a f))).coeff e := by
  classical
  have : ∏ f ∈ S, (X - C (J * a f)) = (∏ f ∈ S, (X - C (a f))).scaleRoots J := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i s h ih =>
      rw [Finset.prod_insert h, Finset.prod_insert h, mul_scaleRoots_of_noZeroDivisors, ← ih, sub_eq_add_neg X (C (a i)), ← C_neg,
        X_add_C_scaleRoots, neg_mul, C_neg, mul_comm J, sub_eq_add_neg]
  rw [this, coeff_scaleRoots, natDegree_finset_prod_X_sub_C_eq_card, mul_comm]

theorem exists_weighted_orbit_polynomial (cn : ProjectiveThetaImageInvariance) : AuxiliaryPolynomialExistence4 := by
  intro D M k j κ θ S w h
  classical
  choose! F f1 f2 hCombined3 using h
  have v : ∀ f ∈ S, ∀ x : D.X, F f x = f x := fun f m x => (congrFun (f2 f m) x).symm
  have hProductCoeffMem : ∀ e, (fun y => (∏ f ∈ S, (X - C (F f y))).coeff e) ∈ D.polynomialGrowthFunctions := fun e => by
    refine mem_polynomialGrowth_of_eqOn ((∏ f : S, (X - C (⟨F f, f1 f f.2⟩ : relMatrix D))).coeff e).2 fun y _ => ?_
    refine Eq.trans ?_ (coeff_map ((Pi.evalRingHom (fun _ => ℂ) y).comp (relMatrix D).val.toRingHom) e)
    rw [Polynomial.map_prod, ← Finset.prod_coe_sort S]
    exact congrArg (Polynomial.coeff · e) (Finset.prod_congr rfl fun f _ => by rw [Polynomial.map_sub, map_X, map_C]; rfl)
  choose P p1 p2 using fun e => (w.2 (j * (S.card - e)) _).1 ⟨hProductCoeffMem e, fun γ g y m => by
    have hActionSpec := (((canonical_heights_holds3 D M).1 γ).1 g).1
    have inj : Set.InjOn (fun f => D.X.restrict (EntrywiseAnalyticAt.certificateBoxes D γ (k * j) (F f))) S := fun f a f' a' e => funext fun x => by
      obtain ⟨z, hzMem, hzImageEq⟩ := hActionSpec.2.ge x.2
      rw [← v f a, ← v f' a', ← hzImageEq]
      exact (div_left_inj' (pow_ne_zero _ (finite_coord_valuations_below_one cn hActionSpec hzMem).1)).1 (congrFun e ⟨z, hzMem⟩)
    beta_reduce
    rw [← mul_assoc, pow_mul, ← coeff_prod_X_sub_C_mul]
    refine congrArg (Polynomial.coeff · e) (Finset.prod_nbij _ (fun f a => hCombined3 f a γ g) inj
      (Finset.surjOn_of_injOn_of_card_le _ (fun f a => hCombined3 f a γ g) inj le_rfl) fun f a => ?_)
    rw [v _ (hCombined3 f a γ g) ⟨y, m⟩]
    exact congrArg (fun s => X - C s) (mul_div_cancel₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn hActionSpec m).1)).symm⟩
  obtain ⟨p, c1⟩ : ∃ p : Polynomial (MvPolynomial κ ℂ), ∀ e,
      p.coeff e = if e < S.card then P e else if e = S.card then 1 else 0 :=
    ⟨X ^ S.card + ∑ e ∈ Finset.range S.card, monomial e (P e), fun e => by
      simp only [coeff_add, coeff_X_pow, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs <;> first | omega | simp⟩
  have c2 : p.coeff S.card = 1 := by rw [c1, if_neg (lt_irrefl _), if_pos rfl]
  have d : p.natDegree = S.card := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun e l => by
    rw [c1, if_neg l.not_gt, if_neg l.ne']) (c2.trans_ne one_ne_zero)
  refine ⟨p, monic_of_natDegree_le_of_coeff_eq_one _ d.le c2, d, fun e => ?_, fun x Y => ?_⟩
  · rw [c1, d]
    split_ifs with a b
    exacts [p1 e, by rw [b, Nat.sub_self]; exact MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_zero _ _ _]
  · have dg := natDegree_finset_prod_X_sub_C_eq_card S fun f => F f x
    rw [← eval_map, show p.map (MvPolynomial.eval (θ x)) = ∏ f ∈ S, (X - C (F f x)) from Polynomial.ext fun e => by
      rw [coeff_map, c1]
      split_ifs with a b
      · exact (p2 e x x.2).symm
      · rw [b, ← dg, map_one]; exact (monic_prod_X_sub_C _ _).symm
      · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)], eval_prod]
    exact Finset.prod_congr rfl fun f a => by rw [eval_sub, eval_X, eval_C, v f a]

end PureShimura2.heightSubmodule.Q
