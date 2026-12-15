/- Reading edition
Combines an iterated Ackermann submodule degree bound with minimal-polynomial derivative
denominators to prove that integral tuples over multivariate polynomial rings are spanned
by bounded-degree integral generators.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.E.EffectiveLinearSyzygyDegreeBounds
import P.SpecialPoints.B.BoundedDegreeIntegralClosureGenerators

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.IsPlaneNorm
open MvPolynomial
theorem span_degree_bound_ack4 (k : Type) [Field k] : TwistedTorsionFiberOfHeightBounds k 16 (ack 4)^[3] := fun _ _ _ _ _ _ M l h1 h2 h3 x z => Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((LinearSystem.degreeBound_le_tower _ _ _ le_rfl l).trans (slot_degree_mono h1))) ((LinearSystem.kernel_and_solution_degree_bounds h1 (LinearSystem.rank_le_card_cols h2 M) h3).1 x z)
theorem integral_coeffs_mem_bounded_span {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {R b : ℕ} [Field L] [Algebra (MvPolynomial σ k) L] (η : L)
    (q : Polynomial (MvPolynomial σ k)) (r1 : 16 ≤ R) (r2 : Fintype.card σ ≤ R) (i : Function.Injective (algebraMap (MvPolynomial σ k) L))
    (m : q.Monic) (ir : Irreducible q) (hPowLe45 : q.natDegree ≤ R) (hDegreeLe11 : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0)
    (e : (ack 5)^[7] R ≤ b) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ b} := Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((rowSchedule_le_ack_iterate (m := 1) (c := 3) (fun _ => le_rfl) (by omega)).trans e))
  (integral_numerators_span_bounded_degree (span_degree_bound_ack4 k) η q r1 r2 i m ir hPowLe45 hDegreeLe11 z g hg)
theorem norm : integralFractionGeneratorBounds := fun _ _ _ _ _ R η q b r2 i m ir hPowLe45 hDegreeLe11 z => integral_coeffs_mem_bounded_span η q (le_trans (by norm_num) b) r2 i m ir hPowLe45 hDegreeLe11 z
  (((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y (by omega : 5 ≤ 6)) 7 R).trans
    (Function.monotone_iterate_of_id_le (f := ack 6) (fun n => (lt_ack_right 6 n).le) (by omega : 7 ≤ 9) R))

end PureShimuraBounds2.K.IsPlaneNorm
