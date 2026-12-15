/- Reading edition
Shows that every elliptic curve over a number field is realised as a one-dimensional
abelian variety with a plane cubic chart whose points match the projective points after
base change to algebraic numbers.
-/

import P.AbelianHeights.S.SemistableEllipticModelPlan
import P.AbelianHeights.E.EllipticAbelianVariety
import P.AbelianHeights.W.WeierstrassSubtractionFormulas
import P.AbelianHeights.W.WeierstrassAlgebraicProperties

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual AbelianVarietyArithmetic

theorem elliptic_curve_is_abelian_variety : ellipticAsAbelianVariety := by
  intro K _ W _
  haveI : (W.baseChange AlgNumbers).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K AlgNumbers)).IsElliptic
  obtain ⟨hprime, hIntegral, hsmooth, hRest⟩ := weierstrass_algebraic_props (W.baseChange AlgNumbers)
  obtain ⟨A, c, θ, -, hθ, hA⟩ := (EllipticAbelianVariety.elliptic_projective_data hprime hIntegral hsmooth).exists_abelian_variety_of_sub_law
    (weierstrass_sub_morphism (W.baseChange AlgNumbers) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, θ, EllipticAbelianVariety.dim_eq_one_of_equiv_elliptic A θ hRest,
    fun R _ e y hy => (hA R e y hy).trans (EllipticAbelianVariety.forall_homog_eval_eq_zero_iff hprime hIntegral hsmooth e y),
    fun P => ⟨(θ P).point.out, hθ P, (Quotient.out_eq _).symm⟩⟩

end ArithmeticCore.AbelianHeights2.Semistable2
