/- Reading edition
Shows that a rational linear map compatible with period structures and preserving kernels
of uniformizations lifts to an algebraic group morphism between the associated abelian
varieties.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.B.BaseChangeAndAlgebraicMatrices
import P.AdditionalResults.C.ComplexLinearityOnRationalPeriods
import P.AdditionalResults.S.SpecPointsAndTranslationMaps
import P.AdditionalResults.G.GaloisEquivarianceOfAnalyticMaps

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K F M M' : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ KernelTestBounds A e}
  {j' : V (Fin g') →+ KernelTestBounds B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {π' : RatCharSpace (Fin g') →+ Hypotheses.GeometricPoint2 B}

theorem TorsionUniformization.curve_valuation_ratio_cases (h : TorsionUniformization A X π) (h' : TorsionUniformization B Y π') {ψ : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g')}
    (l : IsPeriodLinear X.Ω Y.Ω ψ) (k : ∀ a, π a = 0 → π' (ψ a) = 0) :
    ∃ φ : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 B, IsAlgebraicPointMap φ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, t, p⟩ := h.hAnalytic2
  obtain ⟨j', t', p'⟩ := h'.hAnalytic2
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := t.sg.exists_differential_equiv_rat
  obtain ⟨P', hP'⟩ := t'.sg.exists_differential_equiv_rat
  have e1 : ∀ a, P'.symm (N *ᵥ P (withTensor a)) = withTensor (ψ a) := fun a => by
    rw [hP, ← hN, ← hP', P'.symm_apply_apply]
  obtain ⟨f, hf⟩ : ∃ f : KernelTestBounds A e →+ KernelTestBounds B e, ∀ a, f (j a) = j' (P'.symm (N *ᵥ P a)) :=
    ⟨_, j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv t.jet_block_map_eq_top)
      ⟨j'.comp (P'.symm.toLinearEquiv.toAddMonoidHom.comp (N.mulVecLin.toAddMonoidHom.comp
        P.toLinearEquiv.toAddMonoidHom)), fun a ha => by
          obtain ⟨b, rfl⟩ := exists_rational_of_nsmul_mem_lattice one_ne_zero (x := a) (by simpa using t.ker.1 ha)
          refine (congrArg j' (e1 b)).trans ?_
          rw [← p', k b (map_injective_of_field A e rfl (((p b).trans ha).trans (map_zero _).symm)), map_zero]⟩⟩
  obtain ⟨φ, a, b⟩ := exists_hom_of_galois_equivariant f fun σ s => t.torsion_eq_iff_mod_eq t' Y.hFinMod (N := N) (fun a a' q => by
    rw [hf, hP, ← q, ← hP', P'.symm_apply_apply]) s
  exact ⟨φ, a, fun x => map_injective_of_field B e rfl (by rw [b, p, hf, e1, p'])⟩

end diagonalEqualizer.stepFiber

end
