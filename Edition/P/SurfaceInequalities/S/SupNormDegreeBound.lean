/- Reading edition
Defines the coordinate supremum norm on vectors, shows the standard basis is orthonormal
for it and that it is admissible, and derives a nonpositive degree bound used for the
degree-bound step.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Matrix

namespace QuotientDegreeLeDropMoment

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {s : ℕ}

def supNorm2 (b : NormalizedPlace L t) (w : Fin s → Ω) : ℝ≥0 := Finset.univ.sup fun a => b.1 (w a)

theorem sum_smul_single_eq (a : Fin s → Ω) : (∑ i, a i • (Pi.single i 1 : Fin s → Ω)) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem supNorm_orthonormal_single (b : NormalizedPlace L t) :
    IsOrthonormal2 b.1 (supNorm2 b) (fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) := by
  intro a
  rw [sum_smul_single_eq]
  rfl

theorem span_single_eq_top : Submodule.span Ω (Set.range fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) = ⊤ := by
  have h := (Pi.basisFun Ω (Fin s)).span_eq
  convert h using 3
  funext i
  exact (Pi.basisFun_apply Ω (Fin s) i).symm

theorem supNorm_admissible : HasGaloisOrthonormalBasis (supNorm2 (L := L) (t := t) (s := s)) (⊤ : Submodule Ω (Fin s → Ω)) := by
  refine ⟨fun b => ⟨s, _, span_single_eq_top, supNorm_orthonormal_single b⟩, FiniteIntermediateField.baseField9, s, _, span_single_eq_top, ?_,
    ⟨1, one_ne_zero, fun b _ => supNorm_orthonormal_single b⟩⟩
  intro γ b b' hm a
  rw [sum_smul_single_eq, sum_smul_single_eq]
  exact Finset.sup_congr rfl fun j _ => hm (a j)

theorem supNorm_degree_of_summable (hMean3 : MeanValueAxioms L t) {v : Fin s → Ω} (h0 : v ≠ 0) (hs : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => size2 (supNorm2 b v)) : vectorDegree (supNorm2 (L := L) (t := t)) v ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by simpa using Function.ne_iff.1 h0
  obtain ⟨hsa, hProductBound⟩ := hMean3.product (v a) ha
  have hle : (fun b : NormalizedPlace L t => size2 (supNorm2 b v)) ≤ fun b => size2 (b.1 (v a)) := fun b =>
    neg_log_le_of_le (zero_lt_iff.2 ((map_ne_zero b.1).2 ha))
      (Finset.le_sup (f := fun a => b.1 (v a)) (Finset.mem_univ a))
  have := hMean3.linear2.mono hMean3.both hs hsa hle
  unfold vectorDegree
  linarith

theorem height_bound_of_submodule (k : GaloisBasis) (hB : FunctionFieldBase L t) {U : Submodule Ω (Fin s → Ω)} :
    avgLogCovolume (supNorm2 (L := L) (t := t)) U ≤ 0 := by
  have hMean3 := k.hMoment3 hB
  have dl := k.degreeSub.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hU : HasGaloisOrthonormalBasis supNorm2 U := dl.sub _ ⊤ U supNorm_admissible le_top
  by_cases hb : U = ⊥
  · subst hb
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω (Fin s → Ω)))) := by
      rw [finrank_bot]
      infer_instance
    have h1 : ∀ b : NormalizedPlace L t, size2 (determinantNorm Ω (supNorm2 b) (base_proof (⊥ : Submodule Ω (Fin s → Ω)))) = 0 := fun b => by
      simp [determinantNorm, neg_log_one]
    unfold avgLogCovolume
    simp only [h1]
    exact (hMean3.linear2.map_zero10).le
  have : FiniteDimensional Ω U := inferInstance
  have hn : (0 : ℝ) < finrank Ω U := by
    have := (Submodule.finrank_eq_zero (S := U)).not.2 hb
    positivity
  have key : ∀ ε : ℝ, 0 < ε → avgLogCovolume (supNorm2 (L := L) (t := t)) U / finrank Ω U - ε ≤ 0 := fun ε hε => by
    obtain ⟨v, hWitness, h0, hle⟩ := dl.small _ U ε hU hb hε
    exact hle.trans (supNorm_degree_of_summable hMean3 h0 (dl.line _ U v hU hWitness h0).1)
  have hq : avgLogCovolume (supNorm2 (L := L) (t := t)) U / finrank Ω U ≤ 0 := by
    by_contra h
    push Not at h
    have := key _ (half_pos h)
    linarith
  have := (div_le_iff₀ hn).1 hq
  linarith

end QuotientDegreeLeDropMoment

open QuotientDegreeLeDropMoment in
theorem degree_bound_proof : DegreeBoundStep := by
  intro k hTowerAux L Ω _ _ _ t hB r ν hν s Ξ U hU
  have hMean3 := k.hMoment3 hB
  have dl := k.degreeSub.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  obtain ⟨hLogSumBound, hLogSumAux, -⟩ := hTowerAux L Ω t hB r ν hν s Ξ
  set f := Ξ.mulVecLin with hf
  set combinedHeight : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0 := fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)
    with hNormDef
  set U' := U.comap f with hComapDef
  have hMapComap : U'.map f = U := Submodule.map_comap_eq_of_le (by simpa [Submodule.map_top] using hU)
  have hNormSub2 : HasGaloisOrthonormalBasis ν U' := dl.sub _ ⊤ U' hν le_top
  have hExtendedNormSub : HasGaloisOrthonormalBasis combinedHeight U' := dl.sub _ ⊤ U' hLogSumBound le_top
  have h1 : avgLogCovolume (fun b => quotientNorm2 (ν b) f ⊤) U = avgLogCovolume (fun b => quotientNorm2 (ν b) f U') U := by
    refine degree_congr fun b y hy => ?_
    unfold quotientNorm2
    congr 1
    ext x
    constructor
    · rintro ⟨v, -, hWitness, rfl⟩
      exact ⟨v, show f v ∈ U from hWitness ▸ hy, hWitness, rfl⟩
    · rintro ⟨v, -, hWitness, rfl⟩
      exact ⟨v, trivial, hWitness, rfl⟩
  have h2 := (dl.shift_div_gen_eq ν f U' hNormSub2).2
  rw [hMapComap] at h2
  have h3 := dl.map_le combinedHeight supNorm2 f U' (fun _ => 1) hExtendedNormSub (hMapComap ▸ (k.degreeSub.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)).sub _ ⊤ U supNorm_admissible le_top)
    (fun _ => one_pos) (by simp only [neg_log_one]; exact hasFiniteDegreeSteps_zero)
    (fun b v _ => by
      rw [one_mul]
      exact le_sup_right (a := ν b v))
  have hm1 : mean2 (fun _ : NormalizedPlace L t => size2 1) = 0 := by
    simp only [neg_log_one]
    exact hMean3.linear2.map_zero10
  rw [hm1, mul_zero, add_zero, hMapComap] at h3
  have h4 := height_bound_of_submodule (L := L) (t := t) k hB (U := U)
  have h5 : avgLogCovolume combinedHeight (U' ⊓ LinearMap.ker f) = avgLogCovolume ν (U' ⊓ LinearMap.ker f) := by
    refine degree_congr fun b v hWitness => ?_
    have hMulVecZero : Ξ *ᵥ v = 0 := by simpa [hf] using hWitness.2
    simp [hNormDef, hMulVecZero]
  obtain ⟨dropWitness, hde⟩ := dl.drop_eq ν combinedHeight U' hNormSub2 hExtendedNormSub
  have hDropLe : (fun b => drop (ν b) (combinedHeight b) U') ≤ matrixNormDrop ν Ξ := fun b => by
    have := (k.degreeSub.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).comparison10 (combinedHeight b) (ν b) ⊤ U' 1
      (hLogSumBound.1 b) (hν.1 b) le_top one_pos fun v _ => by
        rw [one_mul]
        exact le_sup_left
    rw [neg_log_one, mul_zero, sub_zero] at this
    show drop (ν b) (combinedHeight b) U' ≤ drop (ν b) (combinedHeight b) ⊤
    unfold drop at this ⊢
    linarith
  have h7 := hMean3.linear2.mono hMean3.both dropWitness hLogSumAux hDropLe
  rw [h1, h2]
  linarith


end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
