/- Reading edition
Transfers archimedean square norms and regularity of imported coordinate models along
embeddings, then produces a function-field embedding over the algebraic numbers where the
model coefficient and coordinates are everywhere regular.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2

theorem archSqNorm_comp2 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F]
    {a : L →+* AlgebraicNumbers3} {ψ : K →+* F} {g : ℕ} (hL : ModelNormCompat) (hB : CompositumDescent) (hψ : IsScalarExtensionCompositum a ψ)
    (m : ImportedTopFormModel L K g) (σ : AlgebraicNumbers3 →+* ℂ) :
    m.archSqNorm2 (σ.comp a) = archimedeanFormNorm σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have hNonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis hNonzero σ).symm

theorem isRegularDifferentialCoeff_of_regular2 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F]
    {a : L →+* AlgebraicNumbers3} {ψ : K →+* F} {g : ℕ} (hL : ModelNormCompat) (hB : CompositumDescent) (hψ : IsScalarExtensionCompositum a ψ)
    (m : ImportedTopFormModel L K g) (hm : m.Regular2) : HasPositiveFiniteArchNorms (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have hNonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr hNonzero, fun σ => ?_⟩
  rw [← archSqNorm_comp2 hL hB hψ m σ]
  exact hm _

theorem exists_regular_specialization (k : CountingPrerequisites) (K : Ground2) [NumberField K] (A : AbelianVariety2 K)
    (m : ImportedTopFormModel K A.functionField2 A.dim) (hm : m.Regular2) (hg : A.dim ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers3 F) (ψ : A.functionField2 →+* F),
      IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ ∧ isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
      HasPositiveFiniteArchNorms (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ HasGroupLawData A (algebraMap K AlgebraicNumbers3) ψ A.dim := by
  have K₀ := k.toDistanceBounds
  obtain ⟨R, C, hRCSpec⟩ := k.projective_level_ack_bound
  have hg' : 0 < A.dim := Nat.pos_of_ne_zero hg
  obtain ⟨_, τ, n, u, W, T, hn, hτ, -, hu, -⟩ := hRCSpec 0 K A
  obtain ⟨M₀, hM0Pos, hω⟩ := K₀.dual_span_cover
  have hM : 0 < 2 * n * M₀ A.dim := by have := hM0Pos A.dim; positivity
  have hEvenM : Even (2 * n * M₀ A.dim) := (even_two.mul_right n).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.dual_height_consequence _ _ hM τ hEvenM hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ hEvenM hτ E x hx hg' (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := k.between _ _ hM τ hEvenM hτ E x hx K A _ n u hu ((dvd_mul_left n 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dual_points_triple E F a j _ φ₀ x₀ sp
  have r := isRegularDifferentialCoeff_of_regular2 K₀.dual_points_input K₀.dual_points_consequence b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  exact ⟨F, _, _, ψ, b.closure, K₀.dual_foundation_triple.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, r,
    k.model_property_of_period_coordinates _ _ hM τ hEvenM hτ E x hx K F A _ u ψ j hg' b⟩

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
