/- Reading edition
Proves a Pythagorean identity for closed subcone projections, establishes nonexpansiveness
of stabilizer projections and bounds the globally fixed projection norm by the absolute
first moment.
-/

module

public import P.PrimeCoordinates.R.RationalApproximationAcrossGoodPrimes
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ForwardStep
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X}
theorem norm_proj_sq_eq_sub_dist_sq (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm2 (proj 𝒦 z) ^ 2 = norm2 z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  have e := (subcone_projection_estimates h hc z).2.1
  rw [MetricCone.pairing2] at e
  linarith
theorem norm_proj_le (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) : norm2 (proj 𝒦 z) ≤ norm2 z :=
  by nlinarith [norm_proj_sq_eq_sub_dist_sq h hc z, normOf_nonneg z, normOf_nonneg (proj 𝒦 z)]
omit [CompleteCATZeroSpace X] in
theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  unfold MetricCone.norm2
  linarith [dist_triangle x y 0]
theorem norm_box_le_add (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y :=
  by nlinarith [normOf_box_sq x y, (abs_le.1 (abs_inner_le_norm_mul_norm x y)).2, normOf_nonneg x, normOf_nonneg y]
theorem norm_proj_sq_lower_of_gram (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ}
    (hGammaLe10 : 0 ≤ ϱ) (hκ : 0 ≤ κ) (low : ϱ * norm2 g ^ 2 - κ * norm2 g ≤ pairing2 u g) :
    ϱ ^ 2 * norm2 g ^ 2 - 2 * κ * ϱ * norm2 g ≤ norm2 (proj 𝒦 u) ^ 2 := by
  have l := low.trans (((subcone_projection_estimates h hc u).2.2.1 g hg).trans
    (abs_le.1 (abs_inner_le_norm_mul_norm (proj 𝒦 u) g)).2)
  nlinarith [mul_le_mul_of_nonneg_left l hGammaLe10, sq_nonneg (norm2 (proj 𝒦 u) - ϱ * norm2 g)]

end Cone

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type}
theorem mass_eq_one (W : EquivariantModel K) : mass2 (W.M.Sub Unit) = 1 := W.mass
theorem dist_centered_eq_abs_first_moment (x : W.M.F) : dist x.center2 x = |x.mean2| := by
  have e := Filtration2.dist_sq_eq_truncation_add_degree (mass_eq_one W) x.center2 x
  rw [Filtration2.truncation_idempotent (mass_eq_one W), dist_self, Filtration2.degree_truncation (mass_eq_one W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; nlinarith)
theorem dist_stabilizerProj_le (Z : SampleDomain → Γ) (x y : W.M.F) : dist (stabilizerProj Z x) (stabilizerProj Z y) ≤ dist x y := by
  simpa [stabilizerProj] using (lipschitz_proj ((stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul x y
theorem fixed_proj (Z : SampleDomain → Γ) (x : W.M.F) : Invariant2 Z (stabilizerProj Z x) :=
  (subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 x).1
theorem firstMoment_stabilizerProj_eq_zero (Z : SampleDomain → Γ) {x : W.M.F} (hx : x.mean2 = 0) : (stabilizerProj Z x).mean2 = 0 := by
  have hm := mass_eq_one W
  have fix : Invariant2 Z (stabilizerProj Z x).center2 := fun g hg =>
    congrArg (fun y : W.M.F => y.translate2 (-(stabilizerProj Z x).mean2)) (fixed_proj Z x g hg)
  have e₁ := Filtration2.dist_sq_eq_truncation_add_degree hm x (stabilizerProj Z x)
  have e₂ := Filtration2.dist_sq_eq_truncation_add_degree hm x (stabilizerProj Z x).center2
  rw [Filtration2.truncation_idempotent hm, Filtration2.degree_truncation hm] at e₂
  have d : dist x (stabilizerProj Z x).center2 ≤ dist x (stabilizerProj Z x) := (abs_le_of_sq_le_sq'
    (by rw [e₁, e₂, hx]; nlinarith [sq_nonneg (stabilizerProj Z x).mean2]) dist_nonneg).2
  have e : (stabilizerProj Z x).center2 = stabilizerProj Z x := eq_proj_of_dist_le ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) fix d
  rw [← e]
  exact Filtration2.degree_truncation hm _
theorem norm_global_proj_le_add_dist {A : ArithmeticModel} (u : A.M.F) : norm2 (fixedProj u) ≤ |u.mean2| := by
  have hm := mass_eq_one A.toEquivariantModel
  obtain ⟨mem, self, -⟩ := subcone_projection_estimates (globally_fixed_closed_subcone (X := A.M.F)).1 globally_fixed_closed_subcone.2 u
  change pairing2 u (fixedProj u) = norm2 (fixedProj u) ^ 2 at self
  have c : (fixedProj u).center2 = 0 := A.truncation_eq_zero_of_invariant _ fun g => mem g
  have n := Filtration2.normOf_truncation_sq hm (fixedProj u)
  have i := Filtration2.inner_truncation hm u (fixedProj u)
  rw [c, MetricCone.normOf_zero] at n
  rw [c, inner_zero_right2] at i
  have a := (pow_left_inj₀ (abs_nonneg (fixedProj u).mean2) (normOf_nonneg (fixedProj u)) two_ne_zero).1
    (by rw [sq_abs]; linarith)
  nlinarith [abs_mul u.mean2 (fixedProj u).mean2, le_abs_self (u.mean2 * (fixedProj u).mean2), normOf_nonneg (fixedProj u),
    abs_nonneg u.mean2]

end AuxiliaryTheory.PrimeCoordinates.ForwardStep
