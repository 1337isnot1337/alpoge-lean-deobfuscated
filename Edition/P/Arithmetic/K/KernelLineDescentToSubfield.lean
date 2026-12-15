/- Reading edition
Proves that a generator of a one-dimensional matrix kernel over an extension field can be
rescaled to have coordinates in the coefficient subfield.
-/

module

public import P.Arithmetic.C.CoefficientDescentToSubfield

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

private lemma exists_leftInverse_of_mulVec_injective {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hA : ∀ w : Fin n → K, A.mulVec w = 0 → w = 0) :
    ∃ B : Matrix (Fin n) (Fin m) K, B * A = 1 := by
  have hinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    have h : A.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hA _ h)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

private lemma mulVec_zero_map_subfield {F : Type} [Field F] (E : Subfield F) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) (w : Fin n → E) (hw : A.mulVec w = 0) :
    (A.map (E.subtype : E →+* F)).mulVec (fun i => (w i : F)) = 0 := by
  ext i
  have := congrArg (fun x : Fin m → E => ((x i : E) : F)) hw
  simpa [Matrix.mulVec, dotProduct] using this

theorem kernel_line_descends_to_subfield : KernelVectorRescalesIntoSubfield := by
  intro F _ E m n A v hWitness hAv hSAux
  obtain ⟨w, hw0, hw⟩ : ∃ w : Fin n → E, w ≠ 0 ∧ A.mulVec w = 0 := by
    by_contra hcon
    obtain ⟨B, hB⟩ := exists_leftInverse_of_mulVec_injective A
      (fun w hw => by_contra fun h => hcon ⟨w, h, hw⟩)
    have hSubsetF : B.map (E.subtype : E →+* F) * A.map (E.subtype : E →+* F) = 1 := by
      rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
    apply hWitness
    rw [← Matrix.one_mulVec v, ← hSubsetF, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  obtain ⟨a, ha⟩ := hSAux _ (mulVec_zero_map_subfield E A w hw)
  refine ⟨a, ?_, fun i => ?_⟩
  · rintro rfl
    apply hw0
    funext i
    have := congrFun ha i
    simpa using this
  · have := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact (w i).2

end ArithmeticCore.UniformDegreeBound2
