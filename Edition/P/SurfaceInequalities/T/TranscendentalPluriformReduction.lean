/- Reading edition
Shows that powers of differentials scale by powers of coefficients and preserve pluriform
membership, then proves the transcendental pluriform reduction.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace transcendental_pluriform_reduction_proof

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem power_smul2 (m : ℕ) (a : K) (ω : Ω[K⁄F]) :
    SmoothCurveData.power2 F m (a • ω) = a ^ m • SmoothCurveData.power2 F m ω := by
  unfold SmoothCurveData.power2
  have h := MultilinearMap.map_smul_univ (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F]))
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem power_mem_pluriform_of_mem (A : Set K) (ω : Ω[K⁄F]) (h : ω ∈ SmoothCurveData.formsOn2 F A) :
    SmoothCurveData.power2 F 1 ω ∈ SmoothCurveData.pluriformsOn2 F 1 A := by
  let L := (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => Ω[K⁄F]) 0).symm
  have hL : ∀ x, L x = SmoothCurveData.power2 F 1 x := fun x =>
    PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1)) x
  rw [← hL]
  refine Submodule.span_induction (p := fun x _ => L x ∈ SmoothCurveData.pluriformsOn2 F 1 A)
    ?_ ?_ ?_ ?_ h
  · rintro x ⟨c, hc, u, hu, rfl⟩
    rw [map_smul, hL]
    exact Submodule.subset_span ⟨c, hc, fun _ => u, fun _ => hu, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [← algebraMap_smul K r x, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r hx

end transcendental_pluriform_reduction_proof

theorem transcendental_pluriform_reduction_proof : TranscendentalPluriformReduction := by
  intro hInput F _ _ C t ht
  obtain ⟨hHouseOneLe, e, he⟩ := hInput.baseData13 F C
  have hsep := hInput.separable2 F C.field hHouseOneLe
  have : FiniteDimensional F⟮t⟯ C.field := hsep.1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  have hst : IsSeparatingTranscendental F t := ⟨ht, inferInstance⟩
  have hb := hsep.2.2 t hst
  let E : C.field ≃ₗ[C.field] Ω[C.field⁄F] :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton C.field _ (D F _ t)) hb
  let d : Derivation F C.field C.field :=
    (E.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F _)
  have hd : ∀ u, d u • D F _ t = D F _ u := fun u => E.apply_symm_apply (D F _ u)
  have hLocalRingIff : ∀ P : Set C.field → Prop,
      (∀ x : C.X, P (localRing2 x)) ↔
        ∀ W : ValuationSubring C.field, SmoothCurveData.Over F W → P W := by
    intro P
    constructor
    · intro h W hW
      have h1 := he (e.symm ⟨W, hW⟩)
      rw [e.apply_symm_apply] at h1
      replace h1 := h1.1
      have h2 := h (e.symm ⟨W, hW⟩)
      rw [← h1] at h2
      exact h2
    · intro h x
      have h1 := h (e x).1 (e x).2
      rw [← (he x).1]
      exact h1
  have hloc : ∀ W : ValuationSubring C.field, SmoothCurveData.Over F W →
      ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
      s • power2 F m (D F _ z) ∈ pluriformsOn2 F m (W : Set C.field) ↔ s ∈ W := by
    intro W hW
    obtain ⟨⟨hA, hB, hcov⟩, -⟩ := hInput.standard F C.field hHouseOneLe t ht
    have key : ∀ A : Subalgebra F C.field, IsAffineDedekindModel A → (A : Set C.field) ⊆ W →
        ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
          s • power2 F m (D F _ z) ∈ pluriformsOn2 F m (W : Set C.field) ↔ s ∈ W := by
      intro A hA' hAW
      obtain ⟨z, hzMem, hzs, hz⟩ := hInput.local_parameter_exists F C.field hHouseOneLe A W hA' hAW
      refine ⟨z, hAW hzMem, ?_, hz⟩
      intro h0
      have hDzZero : D F _ z = 0 := by rw [← hd z, h0, zero_smul]
      have hbz := (hsep.2.2 z hzs).1
      have : (1 : C.field) = 0 := hbz (by simp [hDzZero])
      exact one_ne_zero this
    rcases hcov W hW with h | h
    · exact key _ hA h
    · exact key _ hB h
  have hLocalValue : ∀ W : ValuationSubring C.field, SmoothCurveData.Over F W → ∀ (m : ℕ) (φ : C.field),
      φ • power2 F m (D F _ t) ∈ pluriformsOn2 F m (W : Set C.field) ↔
        ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ m := by
    intro W hW m φ
    constructor
    · intro h
      obtain ⟨z, hzMem2, hdzNe, hiff⟩ := hloc W hW
      have hm : d z ^ m ≠ 0 := pow_ne_zero _ hdzNe
      have heq : φ • power2 F m (D F _ t) = (φ / d z ^ m) • power2 F m (D F _ z) := by
        rw [← hd z, transcendental_pluriform_reduction_proof.power_smul2, smul_smul, div_mul_cancel₀ _ hm]
      rw [heq] at h
      exact ⟨z, hzMem2, φ / d z ^ m, (hiff m _).1 h, (div_mul_cancel₀ _ hm).symm⟩
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [mul_smul, ← transcendental_pluriform_reduction_proof.power_smul2, hd z]
      exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
  have hinj : ∀ m : ℕ, Function.Injective fun s : C.field => s • power2 F m (D F _ t) :=
    fun m => (hInput.powers F C.field hHouseOneLe t m hst).1.1
  refine ⟨d, ?_, fun u => (hd u).symm, ?_, ?_, ?_⟩
  · apply hb.1
    show d t • D F _ t = (1 : C.field) • D F _ t
    rw [hd t, one_smul]
  · intro m φ
    simp only [SmoothCurveData.pluriforms2, Submodule.mem_iInf, Set.mem_empty_iff_false,
      not_false_eq_true, forall_const]
    rw [hLocalRingIff (fun A => φ • power2 F m (D F _ t) ∈ pluriformsOn2 F m A)]
    exact forall₂_congr fun W hW => hLocalValue W hW m φ
  · intro φ
    simp only [SmoothCurveData.forms2, Submodule.mem_iInf]
    rw [hLocalRingIff (fun A => φ • D F _ t ∈ formsOn2 F A)]
    refine forall₂_congr fun W hW => ⟨fun h => ?_, ?_⟩
    · have h1 := transcendental_pluriform_reduction_proof.power_mem_pluriform_of_mem _ _ h
      rw [transcendental_pluriform_reduction_proof.power_smul2, pow_one] at h1
      exact (hLocalValue W hW 1 φ).1 h1
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [pow_one, mul_smul, hd z]
      exact Submodule.subset_span ⟨c, hc, z, hz, rfl⟩
  · intro m φ v hLoc W hW
    obtain ⟨c, hc, u, hu⟩ := hLoc W hW
    refine ⟨c, hc, u, ?_⟩
    rw [← hd u, smul_smul, transcendental_pluriform_reduction_proof.power_smul2, smul_smul] at hu
    rw [hinj m hu, div_eq_mul_inv, mul_comm (d u)]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
