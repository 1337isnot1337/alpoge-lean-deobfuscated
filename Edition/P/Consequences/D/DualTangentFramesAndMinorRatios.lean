/- Reading edition
Shows that derivations dual to selected closed forms commute and characterizes derivations
annihilating the minor ratios through the frame entries and generated field.
-/

module
public import P.Consequences.C.CotangentGeneratorsOnRationalCharts
public import P.Consequences.F.FormalCotangentMinorsAndRatios
public import P.Consequences.D.DerivationKernelsAndConstantMatrices

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
  {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (Z : NormalizedFunctionField k r)

namespace NormalizedFunctionField

def tripleFormLinear (a : Fin ω.g) : Derivation ℚ Z.K Z.K →ₗ[Z.K] Z.K where
  toFun := Z.tripleForm ω a
  map_add' δ δ' := by
    simp only [tripleForm, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [tripleForm, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem tripleFormLinear_apply (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) :
    Z.tripleFormLinear ω a δ = Z.tripleForm ω a δ := rfl

variable {ω Z}

theorem eq_sum_tripleForm_smul {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K) :
    X = ∑ p, Z.tripleForm ω (I₀ p) X • δ p := by
  have hDecomp2 : ∀ p, Z.tripleForm ω (I₀ p) X = δ.repr X p := by
    intro p
    conv_lhs => rw [← δ.sum_repr X]
    rw [← tripleFormLinear_apply, map_sum]
    simp only [map_smul, tripleFormLinear_apply, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hDecomp2]
  exact (δ.sum_repr X).symm

theorem lie_dual_basis_eq_zero {deg : Index3 → ℕ} (hRhoHeight : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed2) (hRoot12 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  have hsymm := (cotangent_generator_properties k r Index3 ρ deg hRhoHeight ω Z hRoot12).2.2 hω
  rw [eq_sum_tripleForm_smul δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hsymm]
  simp only [hδ]
  split_ifs <;> simp

theorem dual_basis_tripleForm_symm {deg : Index3 → ℕ} (hRhoHeight : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed2) (hRoot12 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.tripleForm ω a (δ q)) = δ q (Z.tripleForm ω a (δ p)) := by
  have h := (cotangent_generator_properties k r Index3 ρ deg hRhoHeight ω Z hRoot12).2.2 hω a (δ p) (δ q)
  have h0 : Z.tripleForm ω a 0 = 0 := by simp [tripleForm]
  rw [lie_dual_basis_eq_zero hRhoHeight hω hRoot12 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

theorem kills_ratios_iff_kills_entries {I₀ : Fin Z.n → Fin ω.g} (δ : Fin Z.n → Derivation ℚ Z.K Z.K)
    (hwAux7 : ∀ I, Z.ratio_const_of_sq_eq ω I₀ I = (Matrix.of fun i p => Z.tripleForm ω (I i) (δ p)).det)
    (hValEq14 : ∀ a p, Z.tripleForm ω a (δ p) = Z.ratio_const_of_sq_eq ω I₀ (Function.update I₀ p a))
    (X : Derivation ℚ Z.K Z.K) :
    (∀ I, X (Z.ratio_const_of_sq_eq ω I₀ I) = 0) ↔ ∀ a p, X (Z.tripleForm ω a (δ p)) = 0 := by
  constructor
  · intro h a p
    rw [hValEq14]
    exact h _
  · intro h I
    rw [hwAux7]
    exact derivation_det_eq_zero X _ fun i j => by simpa using h (I i) j

theorem kills_adjoin_iff_kills_ratios (I₀ : Fin Z.n → Fin ω.g) (X : Derivation ℚ Z.K Z.K) :
    (∀ y ∈ IntermediateField.adjoin ℚ (Set.range (Z.ratio_const_of_sq_eq ω I₀)), X y = 0) ↔
      ∀ I, X (Z.ratio_const_of_sq_eq ω I₀ I) = 0 := by
  constructor
  · intro h I
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨I, rfl⟩)
  · intro h y hy
    exact derivation_eq_zero_of_mem_adjoin2 X (by rintro _ ⟨I, rfl⟩; exact h I) hy

end NormalizedFunctionField

end ArithmeticResults.GeneratedCotangent2
