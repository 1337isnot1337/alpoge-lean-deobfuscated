/- Reading edition
Handles abelian varieties of dimension zero, where the function field is the base field,
by producing an integral model and verifying the bound conditions from field membership
witnesses.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2 NumberField Polynomial
open scoped NNReal ENNReal

namespace DimensionZeroCase

section Approximation3
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem eq_of_tripleForm_eq_of_zero_dim {g : ℕ} (hg : g = 0) {φ χ : F} {x y : Fin g → F} (h : tripleForm L φ x = tripleForm L χ y) : φ = χ := by
  subst hg
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) h
  simpa [tripleForm, exteriorPower.zeroEquiv_ιMulti] using this

theorem mem_of_regularOn_zero_dim {g : ℕ} (hg : g = 0) {R : Type} [CommRing R] [Algebra R F] (O : Subalgebra R F) {φ : F}
    {x : Fin g → Ω[F⁄L]} (h : RegularOn2 L (O : Set F) (φ • exteriorPower.ιMulti F g x)) : φ ∈ O := by
  subst hg
  obtain ⟨n, a, f, ha, e⟩ := h
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) e
  simp only [map_smul, map_sum, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at this
  rw [this]
  exact O.sum_mem fun j _ => (ha j).1
end Approximation3

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem exists_specialization_of_zero_dim (a : K →+* AlgebraicNumbers3) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* AlgebraicNumbers3, IsScalarExtensionCompositum a ψ ∧ isEverywhereRegular (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* AlgebraicNumbers3 := a.comp e.symm.toRingHom
  have hPsiAlg : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have hPsiNe : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => hPsiAlg k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap AlgebraicNumbers3 AlgebraicNumbers3).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicNumbers3 (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicNumbers3 (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : Module.finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    have : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero hPsiNe, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [tripleForm, inv_mul_cancel₀ hPsiNe]

theorem frame_of_surjective_empty (hs : Function.Surjective (algebraMap K E)) : IsFiniteTranscendenceBasis2 K (Fin.elim0 : Fin 0 → E) := by
  have : Module.Finite K E := Module.Finite.equiv
    (AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv
  exact ⟨algebraicIndependent_empty_type, inferInstance⟩

theorem hensel_witness_of_mem (w : Valuation ℂ ℝ≥0) (B : Subfield ℂ) (y : ℂ) (hy : y ∈ B) :
    IsAlgebraic B y ∧ HasHenselWitness w B y := by
  refine ⟨isAlgebraic_algebraMap (⟨y, hy⟩ : B), ⟨y, hy, rfl⟩, fun h1 => ⟨X - C y, fun i => ?_, ?_, ?_⟩⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | (exfalso; omega) | simp [B.one_mem, B.zero_mem, B.neg_mem hy, h1]
  · simp
  · simp

end DimensionZeroCase

open DimensionZeroCase in
public theorem dimension_zero_model_holds : CountingPrerequisites → GaussValuationTheory → IntegralSmoothModelExists → DimensionZeroModel := by
  intro k hG hS K _ A m _ h0
  have hs := ((k.small K A).1 h0).2
  obtain ⟨ψ, hψ, hc⟩ := exists_specialization_of_zero_dim (algebraMap K AlgebraicNumbers3) hs h0 (m.coeff : A.functionField2)
    (fun j => (m.coord j : A.functionField2)) (by simpa using m.coeff_ne_zero)
  refine ⟨ψ, hψ, hc, fun c hc s => ?_⟩
  have hPsiAlg2 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap K AlgebraicNumbers3 d := RingHom.congr_fun hψ.1
  let _ : Algebra AlgebraicNumbers3 ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicNumbers3) (M := ℂ)).toRingHom.toAlgebra
  let T : PEmpty → ℂ := PEmpty.elim
  obtain ⟨⟨w, T', hT'⟩, hG₂⟩ := hG s PEmpty
  have hT : IsGaussValuationAt2 s w T := by rwa [show T = T' from funext fun i => i.elim]
  have hw : ∀ d, w (algebraMap AlgebraicNumbers3 ℂ d) = s.v d := (hG₂ w T hT).2.1
  let ζ : A.functionField2 →+* ℂ := (algebraMap AlgebraicNumbers3 ℂ).comp ψ
  let B := Subfield.closure (Set.range (base_proof K) ∪ Set.range T)
  obtain ⟨O, hO, hle⟩ := hS K PEmpty s w T B B hT rfl le_rfl (fun y hy => hensel_witness_of_mem w B y hy)
    A.functionField2 0 Fin.elim0 ζ (frame_of_surjective_empty hs) (RingHom.ext fun d => by simp [ζ, hPsiAlg2])
    (fun y => by
      obtain ⟨d, rfl⟩ := hs y
      exact Subfield.subset_closure (Or.inl ⟨d, by simp [ζ, hPsiAlg2]⟩))
  have hreg := hc O hO fun r => by
    rw [← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  have hmem : algebraMap K A.functionField2 c * m.coeff ∈ O := by
    refine mem_of_regularOn_zero_dim (L := K) h0 O
      (x := fun j => KaehlerDifferential.D K A.functionField2 (m.coord j : A.functionField2)) ?_
    simpa [ImportedTopFormModel.formIn2, smul_smul] using hreg
  have h1 : s.v (algebraMap K AlgebraicNumbers3 c * ψ m.coeff) ≤ 1 := by
    have := hle _ hmem
    simpa [ζ, hw, hPsiAlg2] using this
  simp only [localFormNorm, ENNReal.mul_iSup]
  refine iSup₂_le fun v t => iSup_le fun ht => ?_
  obtain ⟨tData, T₀, χ, -, e, rfl⟩ := ht
  have hχ := eq_of_tripleForm_eq_of_zero_dim h0 e
  have hVEq : v χ = s.v χ := by simpa using tData.const χ
  rw [← hχ, map_mul] at *
  rw [hVEq, ← hχ]
  exact_mod_cast (by simpa [map_mul] using h1)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
