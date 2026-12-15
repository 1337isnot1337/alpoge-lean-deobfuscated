/- Reading edition
Shows polynomial evaluation commutes with points of an affine chart of a subalgebra and
uses a generating tuple to produce a scheme model, proving a curve existence step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Set

namespace ArithmeticCore.MilnorWood2.Core

open Hyperbolic2 (ComplexVec)
open ArithmeticModel (ComplexPoint ComplexPoint.val)

private lemma aeval_mem_and_eval_val {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} {R : Subalgebra ℂ K} (u : Fin n → K)
    (hu : ∀ l, u l ∈ R) (P : MvPolynomial (Fin n) ℂ) (φ : ComplexPoint R) :
    MvPolynomial.aeval u P ∈ R ∧
      MvPolynomial.eval (fun l => ComplexPoint.val (u l) φ) P = ComplexPoint.val (MvPolynomial.aeval u P) φ := by
  set w : Fin n → R := fun l => ⟨u l, hu l⟩
  have hw : MvPolynomial.aeval u P = (MvPolynomial.aeval w P : K) := by
    rw [← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
    rfl
  have hmem : MvPolynomial.aeval u P ∈ R := hw ▸ (MvPolynomial.aeval w P).2
  refine ⟨hmem, ?_⟩
  have hφ : ∀ l, ComplexPoint.val (u l) φ = (show R →ₐ[ℂ] ℂ from φ) (w l) := fun l => by
    simp [ComplexPoint.val, hu l, w]
  have hP : ComplexPoint.val (MvPolynomial.aeval u P) φ = (show R →ₐ[ℂ] ℂ from φ) (MvPolynomial.aeval w P) := by
    simp only [ComplexPoint.val, hmem, ↓reduceDIte]
    congr 1
    exact Subtype.ext hw
  rw [hP, funext hφ, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

private lemma continuous_chart_val {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K} (s : K) :
    Continuous (ComplexPoint.val s : ComplexPoint R → ℂ) := by
  have h : Continuous fun φ : ComplexPoint R => fun t : K => ComplexPoint.val t φ := continuous_induced_dom
  exact (continuous_apply s).comp h

private lemma nonempty_imported_model_of_adjoin_eq_top {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} (u : Fin n → K)
    (hu : IntermediateField.adjoin ℂ (range u) = ⊤) : Nonempty (ArithmeticCore.V.SchemeSetting2.ImportedModel ℂ K) := by
  classical
  let v : Fin n → K := fun j => if u j = 0 then 1 else u j
  refine ⟨⟨n, Fin.cons 1 v, rfl, ?_, ?_⟩⟩
  · intro b
    refine Fin.cases one_ne_zero (fun j => ?_) b
    simp only [Fin.cons_succ, v]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  · refine eq_top_iff.2 (hu ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨j, rfl⟩
    by_cases h : u j = 0
    · rw [h]
      exact zero_mem _
    · apply IntermediateField.subset_adjoin
      exact ⟨j.succ, by simp [v, h]⟩

theorem curve_existence_step : CurveExistenceStep := by
  intro E hcf n I Δ hinf
  obtain ⟨K, _, _, u, i, hUnit, hadj, hΔ, hI⟩ := hcf n I Δ hinf
  obtain ⟨D, hD⟩ := ((E.specialize7 ℂ K 1).1) ![u i] hUnit
  let w : Option (Fin n) → K := fun o => o.elim (MvPolynomial.aeval u Δ)⁻¹ u
  obtain ⟨R, U, hU, hw⟩ := E.exists_derivation_adapted_chart ℂ K (Option (Fin n)) 1 ![u i] D w (nonempty_imported_model_of_adjoin_eq_top u hadj) hUnit hD
  have hu : ∀ l, u l ∈ R := fun l => hw (some l)
  refine ⟨ComplexPoint R, inferInstance, U, fun φ l => ComplexPoint.val (u l) φ, i, hU.regular8,
    continuous_pi fun l => continuous_chart_val (u l), fun l => hU.hData27 _ (hu l), fun φ => ⟨?_, ?_, ?_⟩⟩
  · rw [hU.proj]
    rfl
  · obtain ⟨hmem, he⟩ := aeval_mem_and_eval_val u hu Δ φ
    rw [he]
    intro h0
    have hinv : (MvPolynomial.aeval u Δ)⁻¹ ∈ R := hw none
    have hmul := map_mul (show R →ₐ[ℂ] ℂ from φ) ⟨_, hmem⟩ ⟨_, hinv⟩
    have h1 : (⟨_, hmem⟩ : R) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hΔ)
    rw [h1, map_one] at hmul
    simp only [ComplexPoint.val, hmem, ↓reduceDIte] at h0
    rw [h0, zero_mul] at hmul
    exact one_ne_zero hmul
  · intro Q hQ
    obtain ⟨hmem, he⟩ := aeval_mem_and_eval_val u hu Q φ
    rw [he]
    simp only [ComplexPoint.val, hmem, ↓reduceDIte]
    have : (⟨_, hmem⟩ : R) = 0 := Subtype.ext (hI Q hQ)
    rw [this]
    exact map_zero (show R →ₐ[ℂ] ℂ from φ)

end ArithmeticCore.MilnorWood2.Core
