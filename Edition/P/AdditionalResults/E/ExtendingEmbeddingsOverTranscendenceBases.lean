/- Reading edition
Constructs a field extension receiving an embedding that extends a given map on the base
while keeping a transcendence basis algebraically independent, and descends algebraicity
over Galois-stable subfields.
-/

import P.AdditionalResults.T.TensorLiftsOfFieldEmbeddings
import P.AdditionalResults.L.LinearlyDisjointBaseChangeDescent

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.TranscendenceDegreeSpecialization
open IntermediateField Set
variable {k K A L Ω₀ σ : Type} [Field k] [Field K] [Field A] [Field L] [Field Ω₀]

theorem mk [Algebra k A] [Algebra A L] [Algebra k L] [IsScalarTower k A L] [Algebra k Ω₀] [Finite σ] {w : σ → L} (hw : IsTranscendenceBasis A w) (φ : A →ₐ[k] Ω₀) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Ω₀ Ω) (_ : Algebra k Ω) (_ : IsScalarTower k Ω₀ Ω) (j : L →ₐ[k] Ω),
      (∀ c, j (algebraMap A L c) = algebraMap Ω₀ Ω (φ c)) ∧ AlgebraicIndependent Ω₀ (j ∘ w) := by
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨Ω, _, _, _, _, j, h1, h2⟩ := FieldTensorLift.exists_base_change_field hw Ω₀
  let _ : Algebra k Ω := ((algebraMap Ω₀ Ω).comp (algebraMap k Ω₀)).toAlgebra
  have hj : ∀ c, j (algebraMap A L c) = algebraMap Ω₀ Ω (φ c) := fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply A Ω₀ Ω c)
  exact ⟨Ω, _, _, _, .of_algebraMap_eq' rfl, ⟨j.toRingHom, fun c => by
    rw [IsScalarTower.algebraMap_apply k A L]
    exact (hj _).trans (congrArg _ (φ.commutes c))⟩, hj, FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq j hw h1 h2⟩

variable [Algebra k K] [Algebra k Ω₀] [IsAlgClosed Ω₀]
theorem isAlgebraic_of_conjugates_mem [Algebra K Ω₀] (B : IntermediateField k Ω₀) (F : IntermediateField k K) (hF : ∀ a, algebraMap K Ω₀ a ∈ B → a ∈ F) {c : Ω₀} (hc : IsAlgebraic K c)
    (h : ∀ (s : Ω₀ →ₐ[K] Ω₀) c', s c' = c → c' ∈ B) : IsAlgebraic F c := by
  have hMinpolyMonic := minpoly.monic hc.isIntegral
  have l := (IsAlgClosed.splits ((minpoly K c).map (algebraMap K Ω₀))).mem_lift_of_roots_mem_range (hMinpolyMonic.map _) (algebraMap B Ω₀) fun c' hc' => by
    have r : Polynomial.aeval c' (minpoly K c) = 0 := (Polynomial.mem_aroots.1 hc').2
    obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' (algebraicClosure K Ω₀) Ω₀
    obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root (K := K) (L := algebraicClosure K Ω₀) (x := ⟨c', mem_algebraicClosure_iff.2 ⟨_, hMinpolyMonic.ne_zero, r⟩⟩)
      (y := ⟨c, mem_algebraicClosure_iff.2 hc⟩) (Algebra.IsAlgebraic.isAlgebraic _) (Subtype.ext (by
        rw [IntermediateField.minpoly_eq]
        exact (Polynomial.aeval_algHom_apply (algebraicClosure K Ω₀).val _ _).symm.trans r))
    obtain ⟨s, hs⟩ := CommonExtensionBounds.exists_ringHom_extending_injective t ht (MvPolynomial.map τ.toRingEquiv.toRingHom) (MvPolynomial.map_injective _ τ.injective)
    have h2 : ∀ b : algebraicClosure K Ω₀, s b = τ b := fun b => by simpa using hs (MvPolynomial.C b)
    exact ⟨⟨c', h ⟨s, fun a => (h2 (algebraMap K _ a)).trans (congrArg Subtype.val (τ.commutes a))⟩ c' ((h2 ⟨c', _⟩).trans (congrArg Subtype.val hτ))⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap F K) (minpoly K c)).2 fun n => by
    obtain ⟨b, hb⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 l n
    rw [Polynomial.coeff_map] at hb
    exact ⟨⟨_, hF _ (hb ▸ b.2)⟩, rfl⟩)
  refine ⟨q, fun z => hMinpolyMonic.ne_zero (by rw [← hq, z, Polynomial.map_zero]), ?_⟩
  rw [← Polynomial.aeval_map_algebraMap K, hq, minpoly.aeval]

end UniformBounds2.TranscendenceDegreeSpecialization
