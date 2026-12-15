/- Reading edition
Defines a trivial point structure with zero groups over algebraic numbers and combines
several assumed reduction results to prove the main semistability statement, splitting on
whether the abelian variety has dimension zero.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.A.ArchimedeanTopFormBounds

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal

private def trivialPointBounds : GenericPointGroup AlgebraicNumbers3 where
  P _ _ _ := .of PUnit
  map _ := 0
  pt _ := 0
  injective a b _ := AlgHom.ext fun c => (a.commutes c).trans (b.commutes c).symm
  map_pt _ _ := rfl
  add a _ h := ⟨a, rfl, h⟩
  neg := ⟨AlgHom.id _ _, rfl⟩

public theorem semistable_reduction_of_components : TailControlledPointStep := by
  intro K₀ hB hS hP hI ⟨R, C, hCSpec⟩ K _ A m hm
  obtain h₀ | hg := Nat.eq_zero_or_pos A.dim
  · obtain ⟨ψ, hψ, hPsiSpec⟩ := ArchimedeanTopFormBound.exists_embedding_of_dim_zero (algebraMap K AlgebraicNumbers3) ((K₀.small K A).1 h₀).2 h₀
      (m.coeff : A.functionField2) (fun j => m.coord j) (by simpa using m.coeff_ne_zero)
    have r := ArchimedeanTopFormBound.embedded_regular_of_regular K₀.dual_points_input K₀.dual_points_consequence hψ m hm
    exact ⟨AlgebraicNumbers3, _, _, ψ, trivialPointBounds, hψ, hPsiSpec, ⟨r.1, r.2.1, fun _ _ _ a b c _ _ =>
      .inl (by rw [trivialPointBounds.injective c a rfl])⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨_, τ, k, u, W, T, k₀, hτ, -, hu, -⟩ := hCSpec 0 K A
  obtain ⟨M₀, hM0Pos, hω⟩ := K₀.dual_span_cover
  have hM : 0 < 2 * k * M₀ A.dim := by have := hM0Pos A.dim; positivity
  have hEven : Even (2 * k * M₀ A.dim) := (even_two.mul_right k).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.dual_height_consequence _ _ hM τ hEven hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ hEven hτ E x hx hg (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := hB _ _ hM τ hEven hτ E x hx K A _ k u hu ((dvd_mul_left k 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dual_points_triple E F a j _ φ₀ x₀ sp
  have r := ArchimedeanTopFormBound.embedded_regular_of_regular K₀.dual_points_input K₀.dual_points_consequence b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  have sum := hS _ _ hM τ hEven hτ E x hx K F A _ u ψ j hg b
  obtain ⟨G, hG⟩ := hP K F A _ ψ _ b.closure sum
  obtain ⟨⟨Φ, _, _, i₁, i₂, -, -, -, φ', x', p, -, -, -, -, hLast⟩, -⟩ := sum
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨t, -⟩ := (K₀.dual_auxiliary_reduction K (algebraMap K AlgebraicNumbers3)).1 w
  exact ⟨F, _, _, ψ, G, b.closure, K₀.dual_foundation_triple.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, hI F G t _ _ _ Φ i₁ i₂ φ' x' r p hLast, hG⟩

end ArithmeticCore.AbelianHeights2.Semistable2
