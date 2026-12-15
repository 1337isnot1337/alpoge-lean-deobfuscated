/- Reading edition
Enumerates the distinct coordinate vectors of a data set and shows the matrix height
seminorm is a unit subobject and a uniform family, proving matrix height uniformity.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

namespace MatrixHeightUniformity

open Module ValuedFunctionFields
open scoped NNReal Classical

variable {Ω F : Type} {ρ : ℕ}

def vectorEnum (d : Finset (GeneratorDatum Ω F ρ)) : Fin (hNegS d).card → Fin ρ → Ω := fun j => ((hNegS d).equivFin.symm j : Fin ρ → Ω)

theorem vectorEnum_mem (d : Finset (GeneratorDatum Ω F ρ)) (j : Fin (hNegS d).card) : vectorEnum d j ∈ (hNegS d : Set (Fin ρ → Ω)) :=
  ((hNegS d).equivFin.symm j).2

theorem range_vectorEnum (d : Finset (GeneratorDatum Ω F ρ)) : Set.range (vectorEnum d) = (hNegS d : Set (Fin ρ → Ω)) := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact vectorEnum_mem d j
  · intro hWitness
    exact ⟨(hNegS d).equivFin ⟨v, hWitness⟩, by simp [vectorEnum]⟩

variable {L : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {n : ℕ}

def coefficientBoxBound (d : Finset (GeneratorDatum Ω F ρ)) (b : Valuation Ω ℝ≥0) (a : Fin n → Ω) : ℝ≥0 :=
  (d.sup fun i => b i.c) * Finset.univ.sup fun j => b (a j)

theorem sum_smul_single_eq3 (a : Fin n → Ω) : ∑ j, a j • (Pi.single j 1 : Fin n → Ω) = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_smul_smul_single (c : Ω) (a : Fin n → Ω) :
    ∑ j, a j • (c • Pi.single j 1 : Fin n → Ω) = fun k => a k * c := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem exists_sup_attained_nonzero (b : Valuation Ω ℝ≥0) {d : Finset (GeneratorDatum Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    ∃ i ∈ d, (d.sup fun i => b i.c) = b i.c ∧ i.c ≠ 0 := by
  obtain ⟨i₁, hi₁, hc₁⟩ := hc
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup d ⟨i₁, hi₁⟩ fun i => b i.c
  refine ⟨i, hi, he, fun h0 => ?_⟩
  have h1 : b i₁.c ≤ d.sup fun i => b i.c := Finset.le_sup (f := fun i => b i.c) hi₁
  rw [he, h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
  exact hc₁ h1

theorem unitSubobject_matrixHeight (b : Valuation Ω ℝ≥0) {d : Finset (GeneratorDatum Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    HasOrthogonalBasis b (coefficientBoxBound (n := n) d b) ⊤ := by
  obtain ⟨i, -, he, hi⟩ := exists_sup_attained_nonzero b hc
  refine ⟨n, fun j => i.c⁻¹ • Pi.single j 1, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2
      ⟨fun j => a j * i.c, ?_⟩
    rw [sum_smul_smul_single]
    funext k
    simp [mul_assoc, mul_inv_cancel₀ hi]
  · intro a
    rw [sum_smul_smul_single, coefficientBoxBound, he, NNReal.mul_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_left_comm, mul_inv_cancel₀ ((Valuation.ne_zero_iff b).2 hi), mul_one]

theorem matrixHeight_isUniformFamily (hMean3 : MeanValueAxioms L t) {d : Finset (GeneratorDatum Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    HasGaloisOrthonormalBasis (fun b : NormalizedPlace L t => coefficientBoxBound (n := n) d b.1) ⊤ := by
  refine ⟨fun b => unitSubobject_matrixHeight b.1 hc, ?_⟩
  obtain ⟨N, -, hN, -⟩ := hMean3.level FiniteIntermediateField.baseField9 (d.image GeneratorDatum.c)
  refine ⟨N, n, fun j => Pi.single j 1, ?_, ?_, ?_⟩
  · exact Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, sum_smul_single_eq3 a⟩
  · intro γ b b' hm a
    simp only [sum_smul_single_eq3, coefficientBoxBound]
    congr 1
    · refine Finset.sup_congr rfl fun i hi => ?_
      rw [show b'.1 i.c = b.1 (γ i.c) from hm i.c,
        show γ i.c = i.c from γ.commutes ⟨i.c, hN _ (Finset.mem_image_of_mem _ hi)⟩]
    · exact Finset.sup_congr rfl fun j _ => hm (a j)
  · refine cofinite_mono (cofinite_units_of_finset hMean3 (d.image GeneratorDatum.c)) fun b hb a => ?_
    obtain ⟨i, hi, -, hMax12⟩ := exists_sup_attained_nonzero b.1 hc
    have h2 : b.1 i.c = 1 := (hb _ (Finset.mem_image_of_mem _ hi)).2 hMax12
    have h1 : (d.sup fun i => b.1 i.c) = 1 := le_antisymm
      (Finset.sup_le fun i' hi' => (hb _ (Finset.mem_image_of_mem _ hi')).1)
      (h2.symm.le.trans (Finset.le_sup (f := fun i => b.1 i.c) hi))
    simp only [sum_smul_single_eq3, coefficientBoxBound, h1, one_mul]

theorem quotient_norm_map_le {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0)
    (f : V →ₗ[Ω] V') (a : V) : quotientNorm2 ν f ⊤ (f a) ≤ ν a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, Submodule.mem_top, rfl, rfl⟩

end MatrixHeightUniformity

open ValuedFunctionFields MatrixHeightUniformity in
theorem matrix_height_uniformity_holds : CoordLatticeNormStep := by
  intro k
  unfold MatrixHeightUniformity ExistsParameterWitness.ForAllTranscendentalElements
  intro L Ω _ _ _ t hb F ρ d hc hs
  have hMean3 := k.hMoment3 hb
  set f := Fintype.linearCombination Ω (vectorEnum d) with hf
  have hr : (⊤ : Submodule Ω (Fin (hNegS d).card → Ω)).map f = ⊤ := by
    rw [Submodule.map_top, hf, Fintype.range_linearCombination, range_vectorEnum, hs]
  have hμ : HasGaloisOrthonormalBasis (fun b : NormalizedPlace L t => coefficientBoxBound (n := (hNegS d).card) d b.1) ⊤ := matrixHeight_isUniformFamily hMean3 hc
  have hq := ((k.degreeSub.degree L Ω t hb (Fin (hNegS d).card → Ω) (Fin ρ → Ω) (Fin ρ → Ω)).shift_div_gen_eq _ f ⊤ hμ).1
  rw [hr] at hq
  refine ⟨fun b => quotientNorm2 (coefficientBoxBound d b.1) f ⊤, hq, fun b v => ?_⟩
  constructor
  · intro (h : quotientNorm2 (coefficientBoxBound d b.1) f ⊤ v ≤ 1) i hi
    obtain ⟨a, -, ha, he⟩ := ((k.degreeSub.norm Ω _ (Fin ρ → Ω) b.1).quotient2 (coefficientBoxBound d b.1) f ⊤
      (hμ.1 b)).2 v (hr ▸ Submodule.mem_top)
    have hle : ∀ j, b.1 (i.c * a j) ≤ 1 := fun j => by
      refine le_trans ?_ (he ▸ h)
      rw [map_mul, coefficientBoxBound]
      exact mul_le_mul' (Finset.le_sup (f := fun i => b.1 i.c) hi)
        (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ j))
    have hWitness : i.c • v = ∑ j, (⟨i.c * a j, hle j⟩ : b.1.integer) • vectorEnum d j := by
      rw [← ha, hf, Fintype.linearCombination_apply, Finset.smul_sum]
      simp [Subring.smul_def, smul_smul]
    rw [hWitness]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (vectorEnum_mem d j))
  · intro h
    obtain ⟨i, hi, he, hMax12⟩ := exists_sup_attained_nonzero b.1 hc
    have hm := h i hi
    rw [← range_vectorEnum, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨o, ho⟩ := hm
    simp only [Subring.smul_def] at ho
    have hfEq : f (fun j => i.c⁻¹ * o j) = v := by
      rw [hf, Fintype.linearCombination_apply]
      simp_rw [← smul_smul]
      rw [← Finset.smul_sum, ho, smul_smul, inv_mul_cancel₀ hMax12, one_smul]
    have hC : b.1 i.c ≠ 0 := (Valuation.ne_zero_iff _).2 hMax12
    rw [← hfEq]
    refine (quotient_norm_map_le _ f _).trans ?_
    rw [coefficientBoxBound, he]
    calc b.1 i.c * Finset.univ.sup (fun j => b.1 (i.c⁻¹ * o j)) ≤ b.1 i.c * (b.1 i.c)⁻¹ := by
          refine mul_le_mul' le_rfl (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_inv₀]
          exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 (o j).2)
      _ = 1 := mul_inv_cancel₀ hC

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
