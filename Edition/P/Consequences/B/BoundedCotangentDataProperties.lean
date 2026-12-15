/- Reading edition
Extracts dimension bounds and bounded polynomial representatives from cotangent data and
proves nonnegativity of logarithmic numerator support and the logarithmic absolute
discriminant.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField MvPolynomial

namespace DataOfSize2
variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : CotangentGenerators ρ} (h : DataOfSize2 g θ ρ ω)
include h

theorem adjoin_theta_eq_top : IntermediateField.adjoin ℚ {θ} = ⊤ := h.1

theorem exists_bounded_int_relation2 :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ ArithmeticCore.V.Vojta.Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0 :=
  h.2.1

theorem r_succ_le_size : r + 1 ≤ g := h.2.2.2.1

theorem form_count_le : ω.g ≤ g := h.2.2.2.2.2.1

theorem exists_bounded_specialisation_eq_rho : ∀ i, ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧ specialise2 θ q = ρ i :=
  h.2.2.2.2.2.2.1

theorem exists_bounded_specialisation_eq_coeff : ∀ a b l, ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧ specialise2 θ q = ω.c a b l :=
  h.2.2.2.2.2.2.2

end DataOfSize2

theorem logNumeratorSupport_nonneg {r : ℕ} {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    (t : F) (e : ℕ) : 0 ≤ logCoordinateRadical z t e :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem log_abs_discr_nonneg15 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end ArithmeticResults.GeneratedCotangent2
