/- Reading edition
Shows that every field element is a quotient of chart elements and that zero derivation
dimension implies algebraicity over ℚ.
-/

module
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples
public import P.Consequences.R.RationalDerivationsOfFinitelyGeneratedFields
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Vojta.S.SpecializationAndDeterminantBounds

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

namespace NormalizedFunctionField
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)

theorem xi_ne_zero : Z.ξ ≠ 0 := fun h => one_ne_zero (Z.one.symm.trans (congrFun h Z.o))

theorem IsSpecialization.mono {G G' : Finset Z.K} (hG : G ⊆ G') {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {φ : ArithmeticCore.V.RationalPoint2 Z.K F} (hz : Z.IsSpecialization G' z φ) : Z.IsSpecialization G z φ :=
  ⟨hz.1, fun g hg => hz.2.1 g (hG hg), hz.2.2.1, hz.2.2.2⟩

theorem IsSpecialization.val_ne_zero_and_val_inv2 {G : Finset Z.K} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F}
    {φ : ArithmeticCore.V.RationalPoint2 Z.K F} (hz : Z.IsSpecialization G z φ) {u : Z.K} (hu : u ∈ G) (hu' : u⁻¹ ∈ G)
    (h0 : u ≠ 0) : φ.val u ≠ 0 ∧ φ.val u⁻¹ = (φ.val u)⁻¹ := by
  have h1 := φ.mem_and_val_mul (hz.2.1 u hu) (hz.2.1 _ hu')
  rw [mul_inv_cancel₀ h0, φ.val_one2] at h1
  exact ⟨left_ne_zero_of_mul_eq_one h1.symm, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem exists_div_of_mem_chart (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (x : Z.K) :
    ∃ p ∈ Z.chart2 b, ∃ q ∈ Z.chart2 b, x = p / q := by
  have htop : IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) = ⊤ := by
    rw [eq_top_iff, ← Z.adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    have hl : Z.ξ l = (Z.ξ l / Z.ξ b) / (Z.ξ Z.o / Z.ξ b) := by
      rw [Z.one]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨Z.o, rfl⟩)
  have hx : x ∈ IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) := by
    rw [htop]
    exact IntermediateField.mem_top
  exact IntermediateField.mem_adjoin_iff_div.mp hx

theorem homogeneous_aeval_div_pow_mem_chart (s : MvPolynomial (Fin (r + 1)) k) {e : ℕ} (hs : s.IsHomogeneous e)
    (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) :
    aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s ∧
      aeval Z.ξ s / Z.ξ b ^ e ∈ Z.chart2 b := by
  have h : aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s := by
    rw [div_eq_iff (pow_ne_zero _ hb), mul_comm, ← hs.aeval_const_mul]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  refine ⟨h, ?_⟩
  rw [h, NormalizedFunctionField.chart2, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem fg_top_rat : (⊤ : IntermediateField ℚ Z.K).FG := by
  have : Algebra.EssFiniteType k Z.K := IntermediateField.fg_top_iff.mp
    (Z.adjoin ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp ℚ k Z.K)

theorem isAlgebraic_of_n_eq_zero (hn : Z.n = 0) (x : Z.K) : IsAlgebraic ℚ x := by
  obtain ⟨m, b, hb⟩ := exists_derivation_basis_of_fg2 (K := Z.K) Z.fg_top_rat
  have h1 := Module.finrank_eq_card_basis b
  have h2 := Module.finrank_eq_card_basis Z.D
  simp only [Fintype.card_fin] at h1 h2
  have := hb (by omega)
  exact Algebra.IsAlgebraic.isAlgebraic x

end NormalizedFunctionField

end ArithmeticResults.GeneratedCotangent2
