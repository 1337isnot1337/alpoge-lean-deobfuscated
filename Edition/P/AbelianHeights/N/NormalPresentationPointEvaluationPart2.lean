/- Reading edition
Shows that for a normal theta presentation and τ in the Siegel space, the extra generators
admit complex values making integer polynomial relations agree with chart function values
at τ.
-/

module
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomialsPart2
public import P.Arithmetic.L.LiftingHomsAlongIntegralExtensions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

theorem NormalThetaPresentation.exists_specialization_at_theta_constants (P : NormalThetaPresentation g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.PresentationVariable2 ℤ) (F : SiegelChartAlgebra g),
      aeval P.generator4 G = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F → ∀ x : siegelChartOpen g, x.1 none = 1 →
        symmetricMatrixOfCoordinates x.1 = τ → aeval (Sum.elim (thetaConstant M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, hBaseMem, hBaseSpec⟩ := exists_siegelChart_point hτ 1
  let j := algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
  have hj : Function.Injective j := IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
  let ι : MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2 →+* FunctionField3 g :=
    Ideal.Quotient.lift P.relationIdeal2 (aeval P.generator4).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hIotaMk : ∀ G, ι (Ideal.Quotient.mk P.relationIdeal2 G) = aeval P.generator4 G := fun G => rfl
  let e : SiegelChartAlgebra g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2) := j.range.comap ι
  let φ : A →+* ℂ := (ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : SiegelChartAlgebra g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have hGenMem : ∀ a, Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl a)) ∈ A := fun a =>
    ⟨thetaGenerator M a, by simp [hIotaMk, NormalThetaPresentation.generator4, thetaFraction, j]⟩
  let evalHom : MvPolynomial (ThetaCharacteristic g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, hGenMem a⟩
  have hIotaComp : ι.comp ((algebraMap A (MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2)).comp evalHom) =
      eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, evalHom, eval₂Hom_X']
      exact (hIotaMk (X (Sum.inl a))).trans (by simp [NormalThetaPresentation.generator4])
  have hX : ∀ i, Ideal.Quotient.mk P.relationIdeal2 (X i) ∈
      integralClosure A (MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, hGenMem a⟩
    · obtain ⟨q, hq, hqEval⟩ := P.integral y
      refine ⟨q.map evalHom, hq.map evalHom, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, hIotaComp, map_zero, hIotaMk]
      simpa [NormalThetaPresentation.generator4] using hqEval
  have : Algebra.IsIntegral A (MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.relationIdeal2 G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.relationIdeal2 (C n) = (n : MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2) from
        eq_intCast ((Ideal.Quotient.mk P.relationIdeal2).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := ArithmeticCore.HeightUnderFieldExtension.exists_ring_hom_extension_of_integral2
    (B := MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inr y))), ?_⟩
  intro G F hRel x hx1 hxSpec
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans hBaseSpec.symm
    · exact congrFun (symmetricMatrixOfCoords_injective (hxSpec.trans hBaseMem.symm)) p
  subst hx
  have hPsiEqPhi : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (thetaConstant M τ) fun y =>
      ψ (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.relationIdeal2) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := hPsiEqPhi ⟨_, hGenMem a⟩
        rw [hφ _ (thetaGenerator M a) (by simp [hIotaMk, NormalThetaPresentation.generator4, thetaFraction, j]),
          scaledThetaConstant_apply, hx1, hxSpec, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.relationIdeal2 G ∈ A := ⟨F, by rw [hIotaMk, hRel]⟩
  exact (RingHom.congr_fun key G).trans ((hPsiEqPhi ⟨_, hmem⟩).trans (hφ _ F (by rw [hIotaMk, hRel])))

end ArithmeticCore.AbelianHeights2
