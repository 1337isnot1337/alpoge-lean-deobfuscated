/- Reading edition
Constructs linear functionals on a projective graded monomial module by combining
coordinates from a section, showing they take prescribed values on monomials and that
finitely many elements generate the module.
-/

module
public import P.AbelianHeights.G.GradedMonomialFunctionalsOverLocalizations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.AbelianHeights2

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K]

def PreservesMonomialRelations (R : Type) [CommRing R] [Algebra R K] [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → K) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * indexedProduct y γ = 0 → ∑ γ, algebraMap R K (b γ) * v γ = 0

abbrev monomialElement (B : Type) [CommRing B] [Algebra B K] (y : ι → K) {m : ℕ} (γ : Fin m → ι) : gradedPiece B y m :=
  ⟨indexedProduct y γ, monomialProduct_mem_gradedPiece B y γ⟩

theorem graded_piece_le_span_list_multi_index3 (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    gradedPiece B y m ≤ Submodule.span B (Set.range (indexedProduct (m := m) y)) := by
  induction m with
  | zero =>
    rw [gradedPiece, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [indexedProduct]⟩
  | succ m ih =>
    rw [gradedPiece, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [indexedProduct, Fin.prod_univ_castSucc]⟩

theorem exists_coordinate_section (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (gradedPiece B y m)] :
    ∃ s : gradedPiece B y m →ₗ[B] ((Fin m → ι) → B), ∀ u, ∑ γ, s u γ • monomialElement B y γ = u := by
  let f := Fintype.linearCombination B (fun γ : Fin m → ι => monomialElement B y γ)
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (graded_piece_le_span_list_multi_index3 B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

omit [Algebra R K] in
theorem exists_clear_denominators7 [Algebra R K] {α : Type} [Fintype α]
    (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (f : α → adjoinInverse K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := isLocalization_away hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

theorem PreservesMonomialRelations.adjoinInverse [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    {m : ℕ} {v : (Fin m → ι) → K} (hWitness : PreservesMonomialRelations R y m v) (b : (Fin m → ι) → adjoinInverse K h)
    (hb : ∑ γ, (b γ : K) * indexedProduct y γ = 0) : ∑ γ, (b γ : K) * v γ = 0 := by
  obtain ⟨e, r, hr⟩ := exists_clear_denominators7 hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 := hWitness r (by simp_rw [hr, mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  simp_rw [hr, mul_assoc, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left hK

def weightedCoordinateFunctional {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : gradedPiece B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : gradedPiece B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [Algebra R K] in
theorem weightedCoordinateFunctional_apply {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : gradedPiece B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : gradedPiece B y m) :
    weightedCoordinateFunctional s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [weightedCoordinateFunctional, LinearMap.sum_apply, Algebra.smul_def]

theorem functional_on_monomial [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : gradedPiece (adjoinInverse K h) y m →ₗ[adjoinInverse K h] ((Fin m → ι) → adjoinInverse K h)}
    (hs : ∀ u, ∑ γ, s u γ • monomialElement (adjoinInverse K h) y γ = u) {v : (Fin m → ι) → R}
    (hWitness : PreservesMonomialRelations R y m fun γ => algebraMap R K (v γ)) (γ : Fin m → ι) :
    weightedCoordinateFunctional s v (monomialElement (adjoinInverse K h) y γ) = algebraMap R _ (v γ) := by
  classical
  set x := s (monomialElement (adjoinInverse K h) y γ) with hx
  have h1 : ∑ δ, (x δ : K) * indexedProduct y δ = indexedProduct y γ := by
    have := congrArg Subtype.val (hs (monomialElement (adjoinInverse K h) y γ))
    simpa [Algebra.smul_def] using this
  have h2 := hWitness.adjoinInverse hinj hh (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : adjoinInverse K h => (z : K))])
  apply Subtype.ext
  rw [weightedCoordinateFunctional_apply]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : adjoinInverse K h)) : (Fin m → ι) → adjoinInverse K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

theorem linearMap_ext_on_monomials {B : Type} [CommRing B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    {s : gradedPiece B y m →ₗ[B] ((Fin m → ι) → B)} (hs : ∀ u, ∑ γ, s u γ • monomialElement B y γ = u)
    {φ ψ : gradedPiece B y m →ₗ[B] B} (h : ∀ γ, φ (monomialElement B y γ) = ψ (monomialElement B y γ)) : φ = ψ := by
  ext u
  rw [← hs u, map_sum, map_sum]
  simp_rw [map_smul, h]

theorem exists_functionals_and_generators [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m n : ℕ} (F : Fin n → (Fin m → ι) → R)
    (hF : ∀ j, PreservesMonomialRelations R y m fun γ => algebraMap R K (F j γ))
    (hgen : ∀ a : (Fin m → ι) → adjoinInverse K h,
      (∀ b : (Fin m → ι) → adjoinInverse K h, ∑ γ, (b γ : K) * indexedProduct y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
        ∃ z : Fin n → adjoinInverse K h, ∀ γ, (a γ : K) = ∑ j, (z j : K) * algebraMap R K (F j γ))
    [Module.Projective (adjoinInverse K h) (gradedPiece (adjoinInverse K h) y m)] :
    ∃ l : Fin n → gradedPiece (adjoinInverse K h) y m →ₗ[adjoinInverse K h] adjoinInverse K h,
      (∀ j γ, l j (monomialElement (adjoinInverse K h) y γ) = algebraMap R (adjoinInverse K h) (F j γ)) ∧
      ∃ t : Fin n → gradedPiece (adjoinInverse K h) y m, ∀ u, u = ∑ j, l j u • t j := by
  obtain ⟨s, hs⟩ := exists_coordinate_section (adjoinInverse K h) y m
  have hl : ∀ j γ, weightedCoordinateFunctional s (F j) (monomialElement (adjoinInverse K h) y γ) = algebraMap R (adjoinInverse K h) (F j γ) :=
    fun j γ => functional_on_monomial hinj hh hs (hF j) γ
  refine ⟨fun j => weightedCoordinateFunctional s (F j), hl, ?_⟩
  have hLinComb : ∀ γ, ∃ z : Fin n → adjoinInverse K h, ∀ δ,
      (s (monomialElement (adjoinInverse K h) y δ) γ : K) = ∑ j, (z j : K) * algebraMap R K (F j δ) := by
    intro γ
    refine hgen (fun δ => s (monomialElement (adjoinInverse K h) y δ) γ) fun b hb => ?_
    have h0 : ∑ δ, b δ • monomialElement (adjoinInverse K h) y δ = 0 :=
      Subtype.ext (by simpa [Algebra.smul_def] using hb)
    have h1 : ∑ δ, b δ * s (monomialElement (adjoinInverse K h) y δ) γ = 0 := by
      have := congrArg (fun u => s u γ) h0
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
        Pi.zero_apply] using this
    exact_mod_cast congrArg Subtype.val h1
  choose z hz using hLinComb
  refine ⟨fun j => ∑ γ, z γ j • monomialElement (adjoinInverse K h) y γ, fun u => ?_⟩
  have key : ∀ γ, s u γ = ∑ j, z γ j * weightedCoordinateFunctional s (F j) u := by
    intro γ
    have e := linearMap_ext_on_monomials hs (φ := LinearMap.proj γ ∘ₗ s)
      (ψ := ∑ j, z γ j • weightedCoordinateFunctional s (F j)) fun δ => by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply]
        simp_rw [LinearMap.smul_apply, hl, smul_eq_mul]
        apply Subtype.ext
        rw [hz γ δ]
        push_cast
        rfl
    simpa using LinearMap.congr_fun e u
  conv_lhs => rw [← hs u]
  simp_rw [key, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => by rw [mul_comm]

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
