/- Reading edition
Constructs the projective bijection induced by an invertible matrix and combines
conjugation and scaling invariance to transfer preperiodic point counts.
-/

module
public import P.Arithmetic.C.ConjugationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open Matrix

namespace CountConjugationReduction

variable {F : Type} [Field F]

theorem gl_mulVec_ne_zero (M : GL (Fin 2) F) {v : Fin 2 → F} (hWitness : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply hWitness
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) h
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this

def projectiveAction (M : GL (Fin 2) F) (P : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (gl_mulVec_ne_zero M P.rep_nonzero)

theorem projectiveAction_mk (M : GL (Fin 2) F) (v : Fin 2 → F) (hWitness : v ≠ 0) :
    projectiveAction M (Projectivization.mk F v hWitness) =
      Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (gl_mulVec_ne_zero M hWitness) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hWitness
  unfold projectiveAction
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, Matrix.mulVec_smul]⟩

theorem projectiveAction_injective (M : GL (Fin 2) F) : Function.Injective (projectiveAction M) := by
  intro P Q h
  unfold projectiveAction at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨a, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul] at ha
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ha
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rwa [Units.smul_def]

theorem projectiveAction_surjective (M : GL (Fin 2) F) : Function.Surjective (projectiveAction M) := by
  intro Q
  refine ⟨projectiveAction M⁻¹ Q, ?_⟩
  rw [show projectiveAction M⁻¹ Q = Projectivization.mk F (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec Q.rep)
      (gl_mulVec_ne_zero M⁻¹ Q.rep_nonzero) from rfl, projectiveAction_mk]
  conv_rhs => rw [← Q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by rw [one_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

theorem preperiodic_projectiveAction_iff (hC : PreperiodicUnderConjugation) (hS : PreperiodicScaleInvariant) {δ : ℕ}
    {f g : HomogeneousMap2 F δ} {M : GL (Fin 2) F} (h : f.IsConjugateBy g M) (P : Projectivization F (Fin 2 → F)) :
    g.isPreperiodic (projectiveAction M P).rep ↔ f.isPreperiodic P.rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
    ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (gl_mulVec_ne_zero M P.rep_nonzero)
  unfold projectiveAction
  rw [← ha, Units.smul_def, hS F δ g _ _ a.ne_zero]
  exact hC F δ f g M h P.rep

end CountConjugationReduction

open CountConjugationReduction in
theorem count_conjugation_reduction : CountConjugationReduction := by
  intro hC hS F _ δ f g M B h
  have hLevelSet : {P : Projectivization F (Fin 2 → F) | g.isPreperiodic P.rep} =
      projectiveAction M '' {P | f.isPreperiodic P.rep} := by
    ext Q
    obtain ⟨P, rfl⟩ := projectiveAction_surjective M Q
    rw [Set.mem_ofPred_eq, (projectiveAction_injective M).mem_set_image, Set.mem_ofPred_eq]
    exact preperiodic_projectiveAction_iff hC hS h P
  unfold HomogeneousMap2.preperiodicCountAtMost
  rw [hLevelSet, (projectiveAction_injective M).encard_image]

end ArithmeticCore.UniformDegreeBound2
