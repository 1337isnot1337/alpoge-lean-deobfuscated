/- Reading edition
Constructs a modular form from a character-equivariant function obeying an automorphy law
and bounded growth, by dividing it by a power of a fixed weight form.
-/

import P.SpecialSubvarieties.E.EquivariantWeightedFunctionAlgebra

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.EmbeddingCompatibility MixedShimura3.LocalUniformization MixedShimura3.MixedDatum MvPolynomial
open MixedShimura2 (hSignSq local_rules)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {χ χ' : Vec2 n ℚ} {φ φ' : Vec2 n ℂ → ℂ} {Γ : Subgroup (IntGL n)}

variable (a : OptimalSubvarietyInputs) (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D) {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
include a idealUnit h₀
theorem exists_form_of_character_equivariant {q s M Λ} (hProd5 : BoundedCoefficients e q s) (lw : Lw e M Λ Γ) (m : ℕ) (h : CharacterEquivariant D μ₀ χ φ)
    (law : ∀ β ∈ MixedShimura2.degree_closure_realization g r M, ∀ δ ∈ Λ, MixedShimura2.FixesLowVectors β ∧ PureShimura2.IsAut2 B.D.L B.D.y₀ δ ∧ ∀ μ, ∀ μ' ∈ hermitianDomain2 D μ₀, e.σ μ = modularAction β δ (e.σ μ') →
      φ μ = ((Siegel2.den β.1 (e.σ μ').1).det * B.D.idx5 (domainActionMatrix B.D δ) (e.σ μ').2 ^ q) ^ m * φ μ')
    (rowSchedule : ∀ A : ℝ, ∃ C : ℝ, ∀ μ ∈ hermitianDomain2 D μ₀, (∀ i j, |(hSignSq (e.σ μ).1 i j).im| ≤ A) →
      ‖φ μ‖ ^ 2 * (hDependsY (e.σ μ).1 * blockMinGram B.D (e.σ μ).2 ^ q) ^ m ≤ C) (hOrderAux : ∀ μ ∈ hermitianDomain2 D μ₀, 0 < hDependsY (e.σ μ).1 * blockMinGram B.D (e.σ μ).2 ^ q) :
    ∃ f, IsForm2 D μ₀ Γ (q * m) χ f ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → f F = φ μ / evalMatrix2 s (of F) ^ m := by
  obtain ⟨f, p⟩ := h.ho
  have hRuleInv : ∀ {b}, IsAut2 D μ₀ b → ∀ μ, μ = local_rules b *ᵥ local_rules b⁻¹ *ᵥ μ := fun h μ => by rw [mulVec_mulVec, (aut_preserves_and_inverse h).2, one_mulVec]
  refine ⟨fun F => f F / evalMatrix2 s F ^ m, ⟨fun F ⟨μ, c⟩ => ((p μ F c).1.fun_div ((analytic_at_eval_poly s F).fun_pow m)
    (pow_ne_zero m (hProd5.ne μ F c))).analyticWithinAt, fun μ F c u d => ?_, fun γ hγ μ F c => ?_, fun t b μ F c => ?_, fun μ F c => ?_⟩,
    fun μ F c => congrArg (· / evalMatrix2 s (of F) ^ m) (p μ F c).2⟩
  · change f (of F * u :) / evalMatrix2 s (of F * u) ^ m * _ = f F / evalMatrix2 s (of F) ^ m
    rw [hProd5.wt, (p μ F c).2, (p μ (of F * u :) ⟨c.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans c.2.2⟩).2, mul_pow,
      ← pow_mul, div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ (pow_ne_zero _ d)]
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, c.2.1, Matrix.neg_mul]
  · obtain ⟨b, β, hβ, δ, hδ, ha, hr⟩ := lw γ hγ
    obtain ⟨hLaw, ia, l⟩ := law β hβ δ hδ
    have c' := survives (aut_preserves_and_inverse b) c (inv_action_mem_domain idealUnit h₀ ⟨_, b⟩ c.1)
    have k := hRuleInv b μ
    generalize local_rules (γ.1.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ μ = μ' at c' k
    rw [show local_rules (γ.1.map (Int.cast : ℤ → ℝ)) = γ.1.map Int.cast from Matrix.ext fun _ _ => ofReal_intCast _] at c' k
    obtain ⟨y, z⟩ := hProd5.law μ F c γ β δ hLaw ia ha hr μ' c'.1 k
    have n0 := hProd5.ne μ F c
    change f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :) / evalMatrix2 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) ^ m = f F / evalMatrix2 s (of F) ^ m
    rw [mul_assoc] at z
    rw [(p _ _ c').2, (p μ F c).2, l μ μ' c'.1 y, ← z, mul_pow (evalMatrix2 _ _), mul_comm (_ ^ m) (φ μ'),
      mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul (z ▸ n0)))]
  · change f ((1 + ad D.L ℂ t)ᵀ * of F :) / evalMatrix2 s ((1 + ad D.L ℂ t)ᵀ * of F) ^ m = _ * (f F / evalMatrix2 s (of F) ^ m)
    rw [hProd5.idx μ F c t b, (p μ F c).2, ← mul_div_assoc, ← h.finiteIndex t b μ c.1,
      (p _ _ (survives (hHalfBound b) c (((idealUnit n D μ₀ h₀).2.1 μ c.1).1 _ ((G D ℂ 2).neg_mem b)))).2]
  · obtain ⟨C, b⟩ := rowSchedule (∑ i, ∑ j, |(hSignSq (e.σ μ).1 i j).im|)
    refine ⟨1 + C / (‖evalMatrix2 s (of F)‖ ^ 2 * (hDependsY (e.σ μ).1 * blockMinGram B.D (e.σ μ).2 ^ q)) ^ m, fun t ht => ?_⟩
    have c' := survives (aut_preserves_and_inverse ht) c (inv_action_mem_domain idealUnit h₀ ⟨_, ht⟩ c.1)
    replace b := b _ c'.1 fun i j => (congrArg _ (congrFun (congrFun (imag_part_invariant_aut e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth
      ((idealUnit n D μ₀ h₀).1 _ _ ht ht).2 c.1) i) j)).trans_le (entry_le_sum_sum (fun i j => abs_nonneg (hSignSq (e.σ μ).1 i j).im) i j)
    have n0 := norm_pos_iff.2 (hProd5.ne _ _ c')
    have p0 := hOrderAux _ c'.1
    rw [← hProd5.nm μ F c t ht _ c'.1 (hRuleInv ht μ)]
    refine le_one_add_of_sq_le ?_
    change ‖f ((t.map ofReal)ᵀ * of F :) / evalMatrix2 s ((t.map ofReal)ᵀ * of F) ^ m‖ ^ 2 ≤ _
    rw [show f ((t.map ofReal)ᵀ * of F :) = _ from (p _ _ c').2, norm_div, norm_pow, div_pow, mul_pow (_ ^ 2), pow_right_comm,
      ← mul_div_mul_right _ _ (pow_pos p0 m).ne']
    exact div_le_div_of_nonneg_right b (mul_pos (pow_pos (pow_pos n0 2) m) (pow_pos p0 m)).le
end ShimuraComponentBounds.IsProductDecomp
