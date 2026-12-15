/- Reading edition
Computes how Jacobian determinants of lifted polynomial relations behave under
substitution and evaluation to establish a smoothness criterion on a basic open.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.E.ExtendedAffineSpaceEmbedding
import R.AdditionalResults.A.AffineCoordinateAndEquationMap
import R.AdditionalResults.J.JacobianChartSmoothOnBasicOpen
import R.AdditionalResults.A.AffineSpacePolynomialSubstitution
import R.AdditionalResults.A.AffineSpacePolynomialSections
import R.AdditionalResults.L.LocalSmoothAmbientExtension
import R.AdditionalResults.A.AffineProjectionPartialDerivatives

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem jacobianDetSection_eq_subst_det (k : Type u) [Field k] (M n q : ℕ)
    (lift : Fin q → MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u, 0} (Fin M)), ⊤))
    (s : Fin q → Fin n) :
    jacobianDetSection k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s =
      affineSumPolynomialMap k M n
        (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j))) := by
  have key : ∀ i j : Fin q,
      sectionTransposeJacobian k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s i j =
        (polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm
          (affineSumPolynomialMap k M n (MvPolynomial.pderiv (s i) (lift j))) := by
    intro i j
    have h0 : polyOfSection k M n q (fun j => affineSumPolynomialMap k M n (lift j)) j
        = (polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (affineSumPolynomialMap k M n (lift j)) := rfl
    rw [jacobianMatrix_apply, h0]
    exact pderiv_inr_subst_comm k M n (s i) (lift j)
  have hLiftEq : sectionTransposeJacobian k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s =
      ((((polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          (affineSumPolynomialMap k M n)).mapMatrix)
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact key i j
  show polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (sectionTransposeJacobian k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s).det = _
  rw [hLiftEq, ← RingHom.map_det]
  simp

theorem appTop_jacobianDetSection_eq_eval (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (ambientMap2 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n q : ℕ) (b : Fin n → B')
    (he : e ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M)) = ambientMap2)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (lift : Fin q → MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u, 0} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j)
    (s : Fin q → Fin n) :
    (extendedEmbedding k A ambientMap2 M e σ n b).appTop
        (jacobianDetSection k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s) =
      (Scheme.ΓSpecIso B').inv
        (Matrix.det (Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ σ.hom b ((MvPolynomial.pderiv (s i)) (rel j)))) := by
  have hMapEntryEq : ∀ i j : Fin q,
      (MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e)))
          (MvPolynomial.pderiv (s i) (lift j)) = MvPolynomial.pderiv (s i) (rel j) := by
    intro i j
    rw [← MvPolynomial.pderiv_map, hlift j]
  have hM1 : ((MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e))).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)))
      = Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j) := by
    refine Matrix.ext fun i j => ?_
    simpa [RingHom.mapMatrix_apply] using hMapEntryEq i j
  have hM2 : ((MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j)))
      = Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom σ) b (MvPolynomial.pderiv (s i) (rel j)) := by
    refine Matrix.ext fun i j => ?_
    simp [RingHom.mapMatrix_apply]
  rw [jacobianDetSection_eq_subst_det k M n q lift s,
    embed_appTop_subst_ring_hom k A ambientMap2 M e σ n b he]
  congr 1
  rw [RingHom.map_det, hM1]
  show (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b)
      (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j))) = _
  rw [RingHom.map_det, hM2]

theorem smooth_jacobian_basic_open : SmoothAffinePresentationHypothesis.{u} := by
  intro k _ _ X Y A mapX mapY ambientMap2 _ _ _ _ i _ _ M ρ _ hρ r h _ _ y
  have : IsAffine X := isAffine_of_isAffineHom (f := i)
  obtain ⟨V, hyV, hAffineV, B', τ, hBProp, hτ, hMapCompat, hpb⟩ :=
    SmoothAmbientExtension.exists_local_standard_smooth_lift i r h y
  have := hMapCompat
  let _ : Algebra Γ(A, ⊤) B' := (CommRingCat.Hom.hom τ).toAlgebra
  have halg : (algebraMap Γ(A, ⊤) B') = CommRingCat.Hom.hom τ := rfl
  obtain ⟨⟨ι, κ, hκ, hι, P, hPresent⟩⟩ := hτ
  have := hι
  have := hκ
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  have hA : Algebra.IsStandardSmooth Γ(A, ⊤) B' := ⟨⟨ι, κ, hκ, hι, ⟨P⟩⟩⟩
  have hss : RingHom.IsStandardSmooth (CommRingCat.Hom.hom τ) := hA
  have hSmooth7 : Smooth (specToAffine A τ) :=
    SmoothAmbientExtension.smooth_spec_map_of_standard_smooth τ hss
  have := hSmooth7
  obtain ⟨n, ev, hn⟩ : ∃ (n : ℕ) (_ : ι ≃ Fin n), Nat.card ι = n :=
    ⟨_, Finite.equivFin ι, rfl⟩
  obtain ⟨q, equivFin2, hq⟩ : ∃ (q : ℕ) (_ : κ ≃ Fin q), Nat.card κ = q :=
    ⟨_, Finite.equivFin κ, rfl⟩
  have hCardSubEq : Nat.card ι - Nat.card κ = r := hPresent
  have hle : Nat.card κ ≤ Nat.card ι := Nat.card_le_card_of_injective P.map P.map_inj
  have hnq : n = q + r := by omega
  obtain ⟨b, hb⟩ : ∃ b : Fin n → B', b = fun t => P.val (ev.symm t) := ⟨_, rfl⟩
  obtain ⟨rel, hRelations⟩ : ∃ rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤),
      rel = fun j => MvPolynomial.rename ⇑ev (P.relation (equivFin2.symm j)) := ⟨_, rfl⟩
  obtain ⟨s, hsDef⟩ : ∃ s : Fin q → Fin n, s = fun j => ev (P.map (equivFin2.symm j)) := ⟨_, rfl⟩
  have hsInj : Function.Injective s := by
    intro a₁ a₂ hab
    simp only [hsDef] at hab
    exact equivFin2.symm.injective (P.map_inj (ev.injective hab))
  have hEvalEq26 : (b ∘ ⇑ev) = P.val := by
    funext x
    simp [hb]
  have hvb : (P.val ∘ ⇑ev.symm) = b := by
    funext t
    simp [hb]
  have heval : ∀ p : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.rename ⇑ev p) =
        MvPolynomial.aeval P.val p := by
    intro p
    rw [MvPolynomial.eval₂_rename, hEvalEq26, MvPolynomial.aeval_def, halg]
  have hE : ∀ x : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.aeval P.val (MvPolynomial.rename ⇑ev.symm x) =
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x := by
    intro x
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, hvb, halg]
  have hAevalZeroIff : ∀ x : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.aeval P.val x = 0 ↔ x ∈ Ideal.span (Set.range P.relation) := by
    intro x
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simp [RingHom.mem_ker]
  have hAevalRelZero : ∀ j : κ, MvPolynomial.aeval P.val (P.relation j) = 0 := fun j =>
    (hAevalZeroIff _).mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hsub : Ideal.map (MvPolynomial.rename ⇑ev) (Ideal.span (Set.range P.relation))
      ≤ Ideal.span (Set.range rel) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro z ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span ⟨equivFin2 j, by simp [hRelations]⟩
  have hKerEvalEq : RingHom.ker (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom τ) b) =
      Ideal.span (Set.range rel) := by
    apply le_antisymm
    · intro x hx
      have hx' : MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x = 0 := by
        simpa [RingHom.mem_ker] using hx
      have h1 : MvPolynomial.rename ⇑ev.symm x ∈ Ideal.span (Set.range P.relation) :=
        (hAevalZeroIff _).mp (by rw [hE x]; exact hx')
      have h2 := hsub (Ideal.mem_map_of_mem _ h1)
      rw [MvPolynomial.rename_rename, Equiv.self_comp_symm] at h2
      simpa using h2
    · rw [Ideal.span_le]
      rintro z ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, hRelations]
      rw [heval]
      exact hAevalRelZero _
  have hJacobianEval : ∀ i₀ j₀ : Fin q,
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.pderiv (s i₀) (rel j₀)) =
        MvPolynomial.aeval P.val (P.jacobiMatrix (equivFin2.symm i₀) (equivFin2.symm j₀)) := by
    intro i₀ j₀
    simp only [hsDef, hRelations]
    rw [MvPolynomial.pderiv_rename (f := ⇑ev) ev.injective, heval, P.jacobiMatrix_apply]
  have hj := P.jacobian_eq_jacobiMatrix_det
  have hMatrixEval : (Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          (MvPolynomial.pderiv (s i₀) (rel j₀))).det = P.jacobian := by
    have h1 : (Matrix.of fun i₀ j₀ : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
            (MvPolynomial.pderiv (s i₀) (rel j₀)))
        = (P.jacobiMatrix.map ⇑(MvPolynomial.aeval P.val).toRingHom).submatrix
            ⇑equivFin2.symm ⇑equivFin2.symm := by
      refine Matrix.ext fun i₀ j₀ => ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hJacobianEval i₀ j₀
    rw [h1, Matrix.det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa [Algebra.Generators.algebraMap_apply] using hj.symm
  have hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b p = x := by
    intro x
    refine ⟨MvPolynomial.rename ⇑ev (P.σ x), ?_⟩
    rw [heval]
    exact P.aeval_val_σ x
  choose lift hLiftSpec7 using fun j : Fin q => exists_lift_of_relation k A M ρ n q rel j
  have hΔ : IsUnit ((extendedEmbedding k A ambientMap2 M ρ τ n b).appTop
      (jacobianDetSection k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s)) := by
    rw [appTop_jacobianDetSection_eq_eval k A ambientMap2 M ρ τ n q b hρ rel lift hLiftSpec7 s]
    have h2 : IsUnit ((Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          ((MvPolynomial.pderiv (s i₀)) (rel j₀))).det) := by
      rw [hMatrixEval]
      exact P.jacobian_isUnit
    exact h2.map ((Scheme.ΓSpecIso B').inv).hom
  have hCompSmooth : Smooth (specToAffine A τ ≫ ambientMap2) := by infer_instance
  have hCompFiniteType : LocallyOfFiniteType (specToAffine A τ ≫ ambientMap2) := by infer_instance
  have hQuasiCompactComp : QuasiCompact (specToAffine A τ ≫ ambientMap2) := by infer_instance
  refine ⟨V, hyV, hAffineV, Spec B', specToAffine A τ ≫ ambientMap2, inferInstance, hCompSmooth,
    hCompFiniteType, hQuasiCompactComp, specToAffine A τ, hSmooth7, rfl, hBProp, hMapCompat, hpb, n, q, hnq,
    extendedEmbedding k A ambientMap2 M ρ τ n b, ?_, ?_, (fun j => affineSumPolynomialMap k M n (lift j)),
    jacobianDetSection k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s, ?_, ?_, ?_⟩
  · exact extendedEmbedding_isClosedImmersion k A ambientMap2 M ρ τ n b hρ hgen
  · exact extendedEmbedding_comp_sumLeft k A ambientMap2 M ρ τ n b hρ
  · exact ker_embedding_appTop_eq k A ambientMap2 M ρ τ n b hρ q rel hKerEvalEq lift hLiftSpec7
  · exact preimage_basicOpen_eq_top_of_isUnit k A ambientMap2 M ρ τ n b _ hΔ
  · exact chartMap_smooth_on_basicOpen k M n q (fun j => affineSumPolynomialMap k M n (lift j)) s hsInj

end SchemeGeometry

end
