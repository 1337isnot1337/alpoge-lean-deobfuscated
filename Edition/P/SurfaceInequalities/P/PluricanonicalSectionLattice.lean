/- Reading edition
Shows multiplication by the m-th power of dt is bijective, builds finite chart atlases
with derivation data, and combines them to identify global pluricanonical sections with an
explicit unit sublattice.
-/

import P.SurfaceInequalities.D.DerivationChartsAndLatticeInputs

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurveData TopologicalSpace
open scoped TensorProduct

namespace PluricanonicalLattice
open IntermediateField

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurveData E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {d : Derivation E C.field C.field} {t : C.field}

theorem bijective_smul_power_differential2 (point_bound_inputs : GaloisBasis) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • power2 E m (D E _ t) := by
  have hf : IsFunctionField2 E C.field := (point_bound_inputs.curveFieldComparison E C).1
  have : FiniteDimensional E⟮t⟯ C.field := (point_bound_inputs.separable2 E C.field hf.1).1 t ht
  exact (point_bound_inputs.powers E C.field hf.1 t m ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩).1

omit [NumberField E] in
theorem power_smul2 (m : ℕ) (c : C.field) (ω : Ω[C.field⁄E]) : power2 E m (c • ω) = c ^ m • power2 E m ω := by
  simpa [power2] using (PiTensorProduct.tprod C.field).map_smul_univ (fun _ : Fin m => c) fun _ => ω

theorem generic2 (hI : Integral) (hM : IsAdaptedModel C f i) {U : 𝒳.Opens} {y : 𝒳} (hy : y ∈ U) :
    genericPoint C.X ∈ i ⁻¹ᵁ U := by
  obtain ⟨_, e, hg, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
  change i (genericPoint C.X) ∈ U
  rw [hg]
  exact ((genericPoint_spec 𝒳).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

theorem chart2 (hP : AffineChartData) (hM : IsAdaptedModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U δ} (h)
    (hU : IsAffineChart f U δ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (genericPointMap2 C i U h) ∧ IsDerivationChart d B θ ∧ ∀ ϑ : Ω[C.field⁄E],
        (∀ a, D E C.field (genericPointMap2 C i U h a) = genericPointMap2 C i U h (δ a) • ϑ) ↔ ϑ = θ • D E _ t := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨B, θ, hB, hp, hθ⟩ := hP E (𝓞 E) C 𝒳 f i hM d hd U δ h hU
  refine ⟨B, θ, hB, hp, fun ϑ => ⟨fun hUBall => ?_, ?_⟩⟩
  · obtain ⟨z, hz, hzGen, -⟩ := hp.gen ⊤ (fun _ => trivial) fun _ _ => trivial
    have hz' : z ∈ (B : Set C.field) := hz
    rw [hB] at hz'
    obtain ⟨a, rfl⟩ := hz'
    have h2 := hUBall a
    rw [hθ] at hzGen
    rw [hD, hθ, mul_smul] at h2
    exact (smul_right_injective _ (left_ne_zero_of_mul hzGen) h2).symm
  · rintro rfl a
    rw [hD, hθ, mul_smul]

theorem exists_generator_coefficient_subalgebra (hP : AffineChartData) (hM : IsAdaptedModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U h ϑ}
    (hU : IsLocalDifferentialGenerator2 C f i U h ϑ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (genericPointMap2 C i U h) ∧ IsDerivationChart d B θ ∧ ϑ = θ • D E _ t := by
  obtain ⟨δ, hδ, hUBall⟩ := hU
  obtain ⟨B, θ, hB, hp, hθ⟩ := chart2 hP hM h1 hD h hδ
  exact ⟨B, θ, hB, hp, (hθ ϑ).mp hUBall⟩

theorem exists_generator_neighborhood (hI : Integral) (hP : AffineChartData) (hM : IsAdaptedModel C f i) (h1 : d t = 1)
    (hD : ∀ u, D E _ u = d u • D E _ t) (y : 𝒳) : ∃ U h ϑ, y ∈ U ∧ IsLocalDifferentialGenerator2 C f i U h ϑ := by
  obtain ⟨U, δ, hy, hU⟩ := hM.nodes y
  obtain ⟨B, θ, -, -, hθ⟩ := chart2 hP hM h1 hD (generic2 hI hM hy) hU
  exact ⟨U, _, _, hy, δ, hU, (hθ _).mpr rfl⟩

theorem mem_global_sections_iff_local_generator (hP : AffineChartData) (hM : IsAdaptedModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) (m : ℕ) (ω) :
    ω ∈ integralDifferentialLattice C f i m ↔ ∀ U h ϑ, IsLocalDifferentialGenerator2 C f i U h ϑ → ∃ a, ω = genericPointMap2 C i U h a • power2 E m ϑ := by
  simp only [integralDifferentialLattice, Submodule.mem_iInf]
  refine forall₄_congr fun U h ϑ hU => ⟨fun hω => ?_, ?_⟩
  · obtain ⟨B, θ, hB, -⟩ := exists_generator_coefficient_subalgebra hP hM h1 hD hU
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [map_add, add_smul]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : genericPointMap2 C i U h a ∈ (B : Set C.field) := hB ▸ ⟨a, rfl⟩
      have hc : c • genericPointMap2 C i U h a ∈ (B : Set C.field) := B.smul_mem ha c
      rw [hB] at hc
      obtain ⟨b, hb⟩ := hc
      exact ⟨b, by rw [hb, smul_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

theorem exists_finite_chart_atlas (hP : AffineChartData) (hC : ExistenceOfCompatibleCover) (hM : IsAdaptedModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t)
    (U : 𝒳 → 𝒳.Opens) (h : ∀ y, genericPoint C.X ∈ i ⁻¹ᵁ U y) (ϑ : 𝒳 → Ω[C.field⁄E]) (hy : ∀ y, y ∈ U y)
    (hU : ∀ y, IsLocalDifferentialGenerator2 C f i (U y) (h y) (ϑ y)) : ∃ (n : ℕ) (y : Fin n → 𝒳)
      (B : Fin n → Subalgebra (𝓞 E) C.field) (θ : Fin n → C.field), IsEtaleAtlas d B θ ∧
        ∀ j, (B j : Set C.field) = .range (genericPointMap2 C i _ (h (y j))) ∧ ϑ (y j) = θ j • D E _ t := by
  choose B θ hB hp hθ using fun y => exists_generator_coefficient_subalgebra hP hM h1 hD (hU y)
  obtain ⟨n, y, hn⟩ := hC E (𝓞 E) C 𝒳 f i hM U hy
  refine ⟨n, y, fun j => B (y j), fun j => θ (y j), ⟨fun j => hp _, fun W hW => ?_⟩, fun j => ⟨hB _, hθ _⟩⟩
  obtain ⟨j, hj⟩ := hn W hW
  refine ⟨j, ?_⟩
  rw [hB]
  rintro _ ⟨a, rfl⟩
  exact hj _ a

theorem mem_unit_sublattice_of_local_generator (point_bound_inputs : GaloisBasis) (hP : AffineChartData) (hC : ExistenceOfCompatibleCover) (hS : RegularFunctionsAndAffineCenters) (hM : IsAdaptedModel C f i)
    (ht : Transcendental E t) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {m : ℕ} (hm : 0 < m) (φ : C.field)
    (H : ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ IsLocalDifferentialGenerator2 C f i U h ϑ ∧
      φ • power2 E m (D E _ t) = genericPointMap2 C i U h a • power2 E m ϑ) : φ ∈ integralLogForms d m := by
  choose U h ϑ a hy hU ha using H
  obtain ⟨n, y, B, θ, hA, hB⟩ := exists_finite_chart_atlas hP hC hM h1 hD U h ϑ hy hU
  refine (hS E C.field (point_bound_inputs.curveFieldComparison E C).1 d t m ht h1 hD hm φ).1 n B θ hA fun j => ?_
  have h2 := ha (y j)
  rw [(hB j).2, power_smul2, smul_smul] at h2
  have h3 : φ = _ := (bijective_smul_power_differential2 point_bound_inputs ht m).1 h2
  rw [h3, mul_div_cancel_right₀ _ (pow_ne_zero m (hA.1 j).ne)]
  change _ ∈ (B j : Set C.field)
  rw [(hB j).1]
  exact ⟨_, rfl⟩

end PluricanonicalLattice

open PluricanonicalLattice in
theorem PluricanonicalLattice : SectionsLatticeInput := by
  intro point_bound_inputs hI hP hC hS E _ _ C 𝒳 f i m hM hm d t ht h1 hD
  choose U h ϑ hy hU using exists_generator_neighborhood hI hP hM h1 hD
  obtain ⟨n, y, B, θ, hA, -⟩ := exists_finite_chart_atlas hP hC hM h1 hD U h ϑ hy hU
  refine ⟨⟨n, B, θ, hA⟩, fun φ => ?_⟩
  rw [mem_global_sections_iff_local_generator hP hM h1 hD]
  constructor
  · intro H
    refine mem_unit_sublattice_of_local_generator point_bound_inputs hP hC hS hM ht h1 hD hm φ fun y => ?_
    obtain ⟨a, ha⟩ := H _ _ _ (hU y)
    exact ⟨_, _, _, a, hy y, hU y, ha⟩
  · intro H U h ϑ hU
    obtain ⟨B, θ, hB, hp, rfl⟩ := exists_generator_coefficient_subalgebra hP hM h1 hD hU
    have h2 : _ ∈ (B : Set C.field) := (hS E C.field (point_bound_inputs.curveFieldComparison E C).1 d t m ht h1 hD hm φ).2 B θ hp H
    rw [hB] at h2
    obtain ⟨a, ha⟩ := h2
    exact ⟨a, by rw [ha, power_smul2, smul_smul, div_mul_cancel₀ _ (pow_ne_zero m hp.ne)]⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
