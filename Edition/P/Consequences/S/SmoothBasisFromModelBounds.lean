/- Reading edition
Combines model transformations, growth bounds and trace duality to obtain regular
differential coefficients from integral basis expansions on both coordinate charts.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
public import P.Consequences.T.TwoChartRegularTraceDualBasis

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

namespace SmoothBasisBounds
open IntegralBasisToRegularDualBasis

section Regular
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem smooth_of_two_chart_expansions [CharZero k] (hAuxInput20 : TraceDualCriterion) (𝓑 : IntegralBasisData k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.Smooth2 := by
  intro a
  have ht : Transcendental k 𝓑.t := 𝓑.transcendental
  obtain ⟨l₀, j⟩ := a
  have hTNe : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hFinDim : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [IntegralBasisData.s]
  apply regular_differential_of_two_charts hTNe
  · refine (hAuxInput20 k K 𝓑.t _ ht hFinDim).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := trace_basis_sum_mul_dual 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aeval_mem_adjoin_simple _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aeval_mem_adjoin_simple _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have hFinDimInv : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [adjoin_inv_eq_adjoin]; exact hFinDim
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (hAuxInput20 k K 𝓑.t⁻¹ _ hti hFinDimInv).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (adjoin_inv_eq_adjoin (k := k) 𝓑.t ▸ aeval_mem_adjoin_simple _ _)) (pow_mem ht' _))
    have h := trace_basis_sum_mul_dual 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [adjoin_inv_eq_adjoin, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := simplify_reciprocal_chart_coeff hTNe (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Regular

section RelativeExtension
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem ht_nonneg (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

private theorem height_nonneg15 (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _

omit [NumberField F] in
private theorem degree_le_mono3 {P : F[X][X]} {n n' : ℕ} (h : DegreeLe2 P n) (hn : n ≤ n') : DegreeLe2 P n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem degree_compatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBDegLe, hACoeffHeightLe, hBCoeffHeightLe, he⟩ := h
  exact ⟨A, B, hB, degree_le_mono3 hA hg, hBDegLe.trans hg, fun i j => (hACoeffHeightLe i j).trans hH,
    fun j => (hBCoeffHeightLe j).trans hH, he⟩

private theorem mul_one_add_height_mono {b b' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hb : b ≤ b') :
    (b : ℝ) * (1 + H) ≤ b' * (1 + H) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)

end RelativeExtension

end SmoothBasisBounds

open SmoothBasisBounds

theorem smooth_basis_bounds_of_model_bounds : EffectiveBasisFromModelReduction := by
  intro hImported hUpper hGrowthAux hReductionBound hAuxInput20 _ G G' hGrowth hrep F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ hModelAux hH
  have hG : Good G := hGrowth.1
  have hLeGPrime : jump2 G g ≤ G' g := by simpa using hGrowth.2 g
  obtain ⟨-, -, -, hmono, -, -, -, -, hGrowthEstimate, -, -⟩ := hGrowthAux G hG
  have h3 : G^[3] g ≤ jump2 G g :=
    (hmono 3 99 g g (by norm_num) le_rfl).trans (by simpa using hGrowthEstimate 1 (by norm_num) g)
  have hHNonneg : 0 ≤ H := (height_nonneg15 P₀).trans hH
  obtain ⟨t, y, P, e, hP, hMonic, hPolyBound, hModelBound, he, ht₀, hy₀, hyIntegral, hinf⟩ :=
    hImported G hG F K P₀ t₀ y₀ g H hK hP₀ hModelAux hH
  obtain ⟨𝓑, rfl, hfin, hBasisAux, hcard, hd, hbasis, htable⟩ :=
    hUpper hGrowthAux hReductionBound hAuxInput20 G hG hrep F K t y P e g H hK hP hMonic hPolyBound hModelBound he hHNonneg hyIntegral hinf
  have hIterLe : G^[3] g ≤ G' g := h3.trans hLeGPrime
  have hScaleMono : ∀ {b : ℕ}, b ≤ G' g → (b : ℝ) * (1 + H) ≤ G' g * (1 + H) :=
    fun hb => mul_one_add_height_mono hHNonneg hb
  refine ⟨𝓑, P, y, ⟨hK, hP, degree_le_mono3 hPolyBound hIterLe, hModelBound.trans (hScaleMono hIterLe),
    smooth_of_two_chart_expansions hAuxInput20 𝓑 hfin hBasisAux, hfin, hBasisAux, hcard.trans hLeGPrime, fun l => (hd l).trans hLeGPrime,
    fun l => ⟨degree_compatible_mono (hbasis l).1 hLeGPrime (hScaleMono hLeGPrime), degree_compatible_mono (hbasis l).2 hLeGPrime (hScaleMono hLeGPrime)⟩,
    fun l l' a j => (htable l l' a j).trans (hScaleMono hLeGPrime)⟩,
    degree_compatible_mono ht₀ hIterLe (hScaleMono hIterLe), degree_compatible_mono hy₀ hIterLe (hScaleMono hIterLe)⟩

end ArithmeticResults.Curves2
