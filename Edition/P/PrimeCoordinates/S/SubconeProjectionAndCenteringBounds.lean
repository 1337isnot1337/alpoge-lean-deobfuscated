/- Reading edition
Proves Pythagorean and Gram bounds for closed box-cone projections. Shows stabilizerProj
is 1-Lipschitz and preserves firstMoment = 0, and norm2 (fixedProj u) ≤ |u.firstMoment|.
-/

module

public import P.PrimeCoordinates.R.RationalApproxUnderPrimeReduction
public import P.PrimeCoordinates.I.IndependentFiltrationsAndPolarCones
public import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ForwardStep
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X}

theorem norm_proj_sq_eq_sub_dist_sq (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm2 (proj 𝒦 z) ^ 2 = norm2 z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, (subcone_projection_estimates h hc z).2.1]
  ring

theorem norm_proj_le (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) : norm2 (proj 𝒦 z) ≤ norm2 z :=
  (sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [norm_proj_sq_eq_sub_dist_sq h hc]; exact sub_le_self _ (sq_nonneg _))

omit [CompleteCATZeroSpace X] in
theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem norm_box_le_add (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  simpa [norm2] using dist_box_le_add_dist x y 0 0

theorem norm_proj_sq_lower_of_gram (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (hRhoNonneg : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * norm2 g ^ 2 - κ * norm2 g ≤ pairing2 u g) : ϱ ^ 2 * norm2 g ^ 2 - 2 * κ * ϱ * norm2 g ≤ norm2 (proj 𝒦 u) ^ 2 := by
  have up : pairing2 u g ≤ norm2 (proj 𝒦 u) * norm2 g :=
    ((subcone_projection_estimates h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _))
  rcases (normOf_nonneg g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * norm2 g - κ ≤ norm2 (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * norm2 g := by positivity
  rcases le_total (ϱ * norm2 g) κ with hle | hle
  · nlinarith [sq_nonneg (norm2 (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type}

theorem mass_eq_one (W : EquivariantModel K) : mass2 (W.M.Sub Unit) = 1 := W.mass

theorem dist_centered_eq_abs_first_moment (x : W.M.F) : dist x.centerByFirstMoment x = |x.firstMoment| := by
  rw [Filtration2.centerByFirstMoment, Filtration2.dist_translate_self (mass_eq_one W), abs_neg]

theorem dist_stabilizerProj_le (Z : SampleDomain → Γ) (x y : W.M.F) : dist (stabilizerProj Z x) (stabilizerProj Z y) ≤ dist x y := by
  simpa [stabilizerProj] using (lipschitz_proj ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul x y

theorem fixed_proj (Z : SampleDomain → Γ) (x : W.M.F) : Invariant2 Z (stabilizerProj Z x) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 x).1

theorem firstMoment_stabilizerProj_eq_zero (Z : SampleDomain → Γ) {x : W.M.F} (hx : x.firstMoment = 0) : (stabilizerProj Z x).firstMoment = 0 := by
  have fix : Invariant2 Z (stabilizerProj Z x).centerByFirstMoment := fun g hg => by
    rw [Filtration2.centerByFirstMoment, W.smul_eq_actOn, W.actOn_shift, ← W.smul_eq_actOn, fixed_proj Z x g hg]
  have hProjDistLe : dist x (stabilizerProj Z x).centerByFirstMoment ≤ dist x (stabilizerProj Z x) := by
    rw [dist_comm, dist_comm x]
    exact (dist_center_le (mass_eq_one W) _ hx).1
  have e : (stabilizerProj Z x).centerByFirstMoment = stabilizerProj Z x := eq_proj_of_dist_le ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) fix hProjDistLe
  rw [← e, Filtration2.firstMoment_centerByFirstMoment (mass_eq_one W)]

theorem norm_fixedProj_le_abs_firstMoment {A : ArithmeticModel} (u : A.M.F) : norm2 (fixedProj u) ≤ |u.firstMoment| := by
  obtain ⟨inv, self, -⟩ := subcone_projection_estimates (X := A.M.F) globally_fixed_closed_subcone.1 globally_fixed_closed_subcone.2 u
  change pairing2 u (fixedProj u) = norm2 (fixedProj u) ^ 2 at self
  have centerByFirstMoment : pairing2 u.centerByFirstMoment (fixedProj u) ≤ 0 := polar_of_firstMoment_eq_zero (Filtration2.firstMoment_centerByFirstMoment (mass_eq_one _) u) _ inv
  rw [Filtration2.centerByFirstMoment, Filtration2.inner_translate_left, self] at centerByFirstMoment
  have mean : u.firstMoment * (fixedProj u).firstMoment ≤ |u.firstMoment| * norm2 (fixedProj u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Filtration2.abs_firstMoment_le_norm_of_mass_one (mass_eq_one _) _) (abs_nonneg _)
  rcases (normOf_nonneg (fixedProj u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end AuxiliaryTheory.PrimeCoordinates.ForwardStep
