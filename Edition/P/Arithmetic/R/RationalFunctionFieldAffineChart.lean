/- Reading edition
Constructs a model with homogeneous coordinates [1,t] for a transcendental generator and
verifies its affine chart using polynomial evaluation and dual derivations.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.PluriformRegularity

namespace ArithmeticCore.imports

variable {K : Type} [Field K] [Algebra ℂ K] {t : K}

def rationalFunctionModel (ht : Transcendental ℂ t) (hK : IntermediateField.adjoin ℂ {t} = ⊤) : ImportedModel ℂ K where
  M := 1
  x := ![1, t]
  x_zero := rfl
  x_ne b := by
    have h : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
    fin_cases b <;> simp [h]
  coordinatesGenerateField := top_unique (hK.symm.le.trans (IntermediateField.adjoin.mono ℂ _ _ (Set.singleton_subset_iff.2 ⟨1, rfl⟩)))

theorem aeval_one_pair_eq_univariate {A : Type} [CommRing A] [Algebra ℂ A] (G : MvPolynomial (Fin 2) ℂ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) G) := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp

theorem has_complex_value_coord_ratio (X : ImportedModel ℂ K) (y : Fin (X.M + 1) → ℂ) (l b : Fin (X.M + 1)) (hb : y b ≠ 0) :
    HasValueAt2 X (X.x l / X.x b) y (y l / y b) :=
  ⟨.X l, .X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using hb, by simp, by simp⟩

theorem rational_function_model_chart (ht : Transcendental ℂ t) (hK : IntermediateField.adjoin ℂ {t} = ⊤)
    {D : Fin 1 → Derivation ℂ K K} (hD : IsDualDifferentialBasis D ![t]) :
    IsComplexCoordinateChart (rationalFunctionModel ht hK) (0 : Fin 2) D ![t] Set.univ Set.univ fun w => (![1, w 0] : Fin 2 → ℂ) := by
  let A : (Fin 1 → ℂ) →L[ℂ] Fin 2 → ℂ := ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj 0]
  have hψ : (fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ)) = fun w => ![1, 0] + A w := by
    funext w i
    fin_cases i <;> simp [A]
  have hconst : ∀ (y : Fin 2 → ℂ) (c : ℂ), HasValueAt2 (rationalFunctionModel ht hK) (algebraMap ℂ K c) y c := fun y c =>
    ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩
  refine ⟨hD, ⟨isOpen_univ, isOpen_univ⟩, ?_, fun w _ => ⟨⟨fun h => one_ne_zero (congrFun h (0 : Fin 2)),
    fun G _ _ hG => ?_⟩, rfl, trivial⟩, fun y _ _ hy => ⟨fun _ => y (1 : Fin 2), trivial, ?_⟩, fun C _ hC => ?_,
    fun w _ i => ?_, fun w _ i l => ?_⟩
  · exact hψ ▸ (contDiff_const.add A.contDiff).contDiffOn
  · have h := transcendental_iff.1 ht _ ((aeval_one_pair_eq_univariate G t).symm.trans hG)
    exact (aeval_one_pair_eq_univariate G (w 0)).trans (by rw [h, map_zero])
  · exact funext fun i : Fin 2 => by fin_cases i; exacts [hy.symm, rfl]
  · have hc : Continuous fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ) := hψ ▸ continuous_const.add A.continuous
    refine (hC.image (f := fun (y : Fin 2 → ℂ) (_ : Fin 1) => y 1) (by fun_prop)).of_isClosed_subset
      (isClosed_univ.inter (hC.isClosed.preimage hc)) fun w hw => ⟨_, hw.2, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    rfl
  · obtain rfl := Subsingleton.elim i 0
    have h := has_complex_value_coord_ratio (rationalFunctionModel ht hK) (![1, w 0] : Fin 2 → ℂ) (1 : Fin 2) (0 : Fin 2) one_ne_zero
    exact (congrArg₂ (fun r v => HasValueAt2 (rationalFunctionModel ht hK) r (![1, w 0] : Fin 2 → ℂ) v) (div_one t) (div_one (w 0))).mp h
  · obtain rfl := Subsingleton.elim i 0
    have hf : fderiv ℂ (fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ)) w = A := hψ ▸ (A.hasFDerivAt.const_add _).fderiv
    have key : ∀ l : Fin 2, D 0 ((![1, t] : Fin 2 → K) l / 1) = algebraMap ℂ K (A (Pi.single 0 1) l) := fun l => by
      have h := hD.1 0 0
      fin_cases l
      · simp [A]
      · simpa [A] using h
    exact (congrArg₂ (fun r (B : (Fin 1 → ℂ) →L[ℂ] Fin 2 → ℂ) => HasValueAt2 (rationalFunctionModel ht hK) r
      (![1, w 0] : Fin 2 → ℂ) (B (Pi.single 0 1) l)) (key l) hf).mpr (hconst _ _)

end ArithmeticCore.imports
