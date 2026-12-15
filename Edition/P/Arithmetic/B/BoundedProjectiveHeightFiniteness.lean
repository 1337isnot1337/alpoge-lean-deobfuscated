/- Reading edition
Bounds individual coordinate heights in normalized representatives and combines finiteness
on coordinate charts to prove finiteness of projective points of bounded height.
-/

module
public import P.Arithmetic.P.ProjectiveTangentHeightReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2

open NumberField Height

private theorem logHeight_coord_le_of_eq_one {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    (x : ι → K) {b : ι} (hb : x b = 1) (i : ι) : logHeight₁ (x i) ≤ logHeight x := by
  have hcomp : x ∘ ![i, b] = ![x i, 1] := by
    funext j
    fin_cases j <;> simp [hb]
  rw [logHeight₁_eq_logHeight, ← hcomp]
  exact logHeight_comp_le _ _

private theorem finite_bounded_height_chart (F : Type) [Field F] [NumberField F] (r : ℕ) (B : ℝ) (b : Fin (r + 1)) :
    {P : Projectivization F (Fin (r + 1) → F) | logHeight P.rep ≤ B ∧ P.rep b ≠ 0}.Finite := by
  set g : Projectivization F (Fin (r + 1) → F) → Fin (r + 1) → F := fun P ↦ (P.rep b)⁻¹ • P.rep with hg
  have hinj : Set.InjOn g {P | logHeight P.rep ≤ B ∧ P.rep b ≠ 0} := by
    intro P hP Q hQ hPQ
    rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep b * (Q.rep b)⁻¹, ?_⟩
    have h := congrArg (fun v ↦ P.rep b • v) hPQ
    simp only [hg, smul_smul, mul_inv_cancel₀ hP.2, one_smul] at h
    exact h.symm
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.Finite.pi (t := fun _ : Fin (r + 1) ↦ {x : F | logHeight₁ x ≤ B})
    fun _ ↦ finite_setOfPred_logHeight₁_le F B).subset ?_
  rintro _ ⟨P, hP, rfl⟩ i -
  have hb : g P b = 1 := by simp [hg, inv_mul_cancel₀ hP.2]
  calc logHeight₁ (g P i) ≤ logHeight (g P) := logHeight_coord_le_of_eq_one _ hb i
    _ = logHeight P.rep := logHeight_smul_eq_logHeight _ (inv_ne_zero hP.2)
    _ ≤ B := hP.1

theorem finite_bounded_projective_height : BoundedProjectiveHeightFiniteness := by
  intro F _ _ r B
  refine (Set.finite_iUnion fun b ↦ finite_bounded_height_chart F r B b).subset ?_
  intro P hP
  obtain ⟨b, hb⟩ := Function.ne_iff.mp P.rep_nonzero
  exact Set.mem_iUnion.mpr ⟨b, hP, hb⟩

end ArithmeticCore.AmpleCotangent2
