/- Reading edition
Shows that linear combinations of derivations and their cotangent evaluations admit formal
power series representations with correspondingly combined coefficients.
-/

module
public import P.Consequences.F.FormalCotangentMinorsAndRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r) {Rel2 : Type}
  {ρ : Rel2 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ)

private theorem finset_sum_derivation_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {m : Type*} (s : Finset m) (δ : m → Derivation R A A) (y : A) :
    (∑ i ∈ s, δ i) y = ∑ i ∈ s, δ i y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem NormalizedFunctionField.tripleForm_sum_smul {m : Type} [Fintype m] (a : Fin ω.g) (u : m → Z.K)
    (δ : m → Derivation ℚ Z.K Z.K) :
    Z.tripleForm ω a (∑ i, u i • δ i) = ∑ i, u i * Z.tripleForm ω a (δ i) := by
  simp only [NormalizedFunctionField.tripleForm, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {o : Fin (r + 1)} {ι F : Type} [Field F] [Algebra k F] {T : Type} [Fintype T]
  {w : ι → MvPowerSeries T F} {indexedWittVariables : Fin (r + 1) → ι}
  {e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)} {m : Type} [Fintype m]

theorem map_sum_smul_derivation_apply {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (δ i y) = algebraMap _ _ (∑ t, b i t * MvPowerSeries.pderiv t Y))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e ((∑ i, u i • δ i) y) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * MvPowerSeries.pderiv t Y) := by
  have key : ∀ i, e ((u i • δ i) y) =
      algebraMap _ _ (U i * ∑ t, b i t * MvPowerSeries.pderiv t Y) := by
    intro i
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hu, hδ i y Y hy, map_mul]
  rw [finset_sum_derivation_apply, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem map_tripleForm_sum_smul {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i a, e (Z.tripleForm ω a (δ i)) = algebraMap _ _ (∑ t, b i t * formalCotangentEntry ω o w indexedWittVariables a t))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    (a : Fin ω.g) :
    e (Z.tripleForm ω a (∑ i, u i • δ i)) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * formalCotangentEntry ω o w indexedWittVariables a t) := by
  have key : ∀ i, e (u i * Z.tripleForm ω a (δ i)) =
      algebraMap _ _ (U i * ∑ t, b i t * formalCotangentEntry ω o w indexedWittVariables a t) := by
    intro i
    rw [map_mul, hu, hδ, map_mul]
  rw [NormalizedFunctionField.tripleForm_sum_smul, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable [DecidableEq T] {ν : Fin Z.n ≃ T}

theorem map_basis_deriv_eq_delta_sum
    (hDerivCompat5 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (s : Fin Z.n) {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e (Z.D s y) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * MvPowerSeries.pderiv t Y) := by
  rw [hDerivCompat5 s y Y hy]
  simp [ite_mul]

theorem map_basis_tripleForm_eq_delta_sum
    (hScaledEq2 : ∀ a s, e (Z.tripleForm ω a (Z.D s)) = algebraMap _ _ (formalCotangentEntry ω o w indexedWittVariables a (ν s)))
    (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.tripleForm ω a (Z.D s)) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * formalCotangentEntry ω o w indexedWittVariables a t) := by
  rw [hScaledEq2 a s]
  simp [ite_mul]

end ArithmeticResults.GeneratedCotangent2
