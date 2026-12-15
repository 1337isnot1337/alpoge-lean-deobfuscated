/- Reading edition
Proves an algebraic identity for sign-twisted quotients and uses it to establish the lift
step producing finite generator sets with prescribed valuations.
-/

import P.SurfaceInequalities.T.TwistedCoordinateSeparation

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

open ExpressionBoundExistence (signedParameter)

private theorem signed_parameter_fraction_identity {F : Type} [Field F] {x y q ε σ l g : F} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hq : q ≠ 0)
    (e : q = x + ε * y) : σ * (l + g / (x * y)) + σ * ε * -g / (y * (y + ε * x)) * 1 = σ * l + σ * ε * g / (x * q) * 1 := by
  rw [show y + ε * x = ε * q by rcases hε with rfl | rfl <;> rw [e] <;> ring]
  rcases hε with rfl | rfl <;> field_simp <;> rw [e] <;> ring

theorem lift_step_proof : liftStep5 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  have hM := hP.model.pre
  have hC := o.k.saturated_of_lift_base
  have invertible2 := (o.projectiveIndex.invertible2 L Ω F t hB E.X b S M hM).1
  have hGenNe : ∀ β, M.gen E.X β ≠ 0 := fun β => by simpa using invertible2.1.ne β
  have x0 := BranchValuationAndApproximation.twisted_coords_ne_zero (P := P) hM
  obtain ⟨J, hJAlg, hJBound⟩ := BranchValuationAndApproximation.pair2 (P := P) o hB hM (fun β => G β / M.gen E.X β) k fun ε hε => by
    obtain ⟨g1, g2⟩ := hR.2.2 ε hε (signedParameter M P ε) fun _ => rfl
    obtain ⟨m1, -, hTermMem5⟩ := ((o.projectiveIndex.mul L Ω F t hB E.X b S M hM).2 _ g1).2.1 _ invertible2.1
    rw [show (fun β => G β / M.gen E.X β * signedParameter M P ε β ^ k β) =
      (fun β => G β * signedParameter M P ε β ^ k β) * (M.gen E.X)⁻¹ from funext fun β => by simp [div_eq_mul_inv, mul_right_comm]]
    refine ⟨m1, fun i => ?_⟩
    have := (o.twist L Ω F t hB hg E.X b S M hP.model P hP).1 i
    have := (hTermMem5 i).2.1
    have := (invertible2.2.2 i).1
    have := g2 i
    omega
  have key : ∀ σ ∈ J, ∃ W : Fin ρ → F, ∀ β V, DominatesBranchChart M P β V → (W, σ) - σ • (lam β, 1) ∈ scaledSpan V (G β * selectedParameter M P β ^ k β)
      (insert ((selectedParameter M P β ^ 2)⁻¹ • up F (selectedCoordinateVector P io (1 : Fin ρ → Ω) β)) (scaledCoordinateLifts F (1 : Fin ρ → Ω))) := fun σ hσ => by
    obtain ⟨ε, hε, hs⟩ := hJAlg σ hσ
    have hSep := BranchValuationAndApproximation.value_branch_ideal_eq_one hM hP.sub hε
    have q0 : ∀ β, signedParameter M P ε β ≠ 0 := fun β h => by simpa [h] using hSep β
    have ite : ∀ β j, algebraMap Ω F (selectedCoordinateVector P io 1 β j) = if (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β then 1 else 0 := fun β j => by
      by_cases h : β ∈ P ∨ S.other4 β ∈ P <;> by_cases h' : j = io β <;> simp [selectedCoordinateVector, h, h']
    choose W hW using fun j => BranchValuationAndApproximation.exists_common_approximant o hB hM hP.sub hR hε (fun β => σ * lam β j +
      σ * ε * M.gen E.X β / (selectedParameter M P β * signedParameter M P ε β) * algebraMap Ω F (selectedCoordinateVector P io 1 β j)) (σ * f j) (fun β => by
        rw [hF.lam_reflect, ite, ite, hA.other4]
        simp only [SignedParameterGeneratorBounds.mem_both_swap_iff]
        split_ifs with h
        · have a1 := x0 β
          have a2 := x0 (S.other4 β)
          have a3 := q0 β
          rw [(o.k.loc.jetData L Ω F t hB E.X b S M hM β (SignedParameterGeneratorBounds.mem_paired_of_mem_both hP.sub h.1)).1]
          simp only [selectedParameter, signedParameter, S.mapEq, h.1, h.1.symm, if_true] at a1 a2 a3 ⊢
          exact signed_parameter_fraction_identity hε a1 a2 a3 rfl
        · simp) (fun β => by
        have a1 := (hs β).2.1
        have a2 := hGenNe β
        have a3 := hR.1.ne β
        have hDiffMem14 := q0 β
        have e : σ * lam β j + σ * ε * M.gen E.X β / (selectedParameter M P β * signedParameter M P ε β) * algebraMap Ω F (selectedCoordinateVector P io 1 β j) -
            σ * f j = G β * (signedParameter M P ε β ^ k β * (σ / (G β / M.gen E.X β * signedParameter M P ε β ^ k β) *
              ((lam β j - f j) / M.gen E.X β + ε / (selectedParameter M P β * signedParameter M P ε β) * algebraMap Ω F (selectedCoordinateVector P io 1 β j)))) := by
          field_simp
          ring
        rw [e, map_mul, map_mul, map_mul, map_pow, hSep, one_pow, one_mul]
        refine mul_le_of_le_one_right' (mul_le_one' a1 ((M.v _).map_add_le (hF.controlled_approx_of_same_point β j) ?_))
        rw [ite]
        split_ifs <;> simp [hSep, BranchValuationAndApproximation.value_twisted_coords_eq_one hM, SignedParameterGeneratorBounds.valuation_eq_one_of_eq_one_or_neg_one _ hε])
      (((S.nodeSupport2.finite_toSet.biUnion fun β _ => BranchValuationAndApproximation.finite_poles2 o.k (σ * lam β j + σ * ε * M.gen E.X β /
        (selectedParameter M P β * signedParameter M P ε β) * algebraMap Ω F (selectedCoordinateVector P io 1 β j))).union ((BranchValuationAndApproximation.finite_poles2 o.k σ).union
        ((BranchValuationAndApproximation.finite_poles2 o.k (E.h j)).union E.X.K.hasFiniteSupport))).subset fun x hx => by
        by_cases hn : M.sp x ∈ S.nodeSupport2
        · exact .inl (Set.mem_biUnion hn hx)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support, ← hC.hMemIff Ω F] at c hx
        have a1 := (hC.hMemIff Ω F x _).2 (hF.reg _ x (.inl rfl) j)
        have a2 := (hC.hMemIff Ω F x _).2 (.inr (((o.k.loc.coneGenerators L Ω F t hB E.X b S M hM _).1 x (.inl rfl)).trans c.2.2.2).ge)
        have a3 : E.localCorrection2 x.R j ∈ x.R := by
          unfold Ext.localCorrection2
          split_ifs
          exacts [x.R.zero_mem, c.2.2.1]
        have hDiffMem14 := sub_mem a3 (mul_mem a1 a2)
        rw [div_mul_cancel₀ _ (hGenNe _), sub_sub_cancel] at hDiffMem14
        rw [ite, if_neg fun h => hn (SignedParameterGeneratorBounds.mem_paired_of_mem_both hP.sub h.1), mul_zero, add_zero] at hx
        exact hx (mul_mem c.2.1 hDiffMem14))
    refine ⟨W, fun β V hV => ?_⟩
    have a0 := mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (x0 β))
    have m1 := Submodule.sum_mem (scaledSpan V (G β * selectedParameter M P β ^ k β) (insert ((selectedParameter M P β ^ 2)⁻¹ • up F (selectedCoordinateVector P io (1 : Fin ρ → Ω) β))
      (scaledCoordinateLifts F (1 : Fin ρ → Ω)))) (t := Finset.univ) fun j _ => smul_mem_toFamily_of_div a0 (hW j β V hV) (.inr ⟨j, rfl⟩)
    have hTermMem5 : σ * ε * M.gen E.X β / (selectedParameter M P β * signedParameter M P ε β) * selectedParameter M P β ^ 2 / (G β * selectedParameter M P β ^ k β) ∈ V := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hR.2.1 β)
      have := mul_mem (mul_mem (hV.1 _ (hs β)) (hV.1 _ (SignedParameterGeneratorBounds.sign_mem_localRing M β hε))) (pow_mem (BranchValuationAndApproximation.branch_div_twisted_mem hM hε hV) n)
      have a1 := x0 β
      have a2 := hGenNe β
      have a3 := hR.1.ne β
      have hDiffMem14 := q0 β
      convert this using 1
      simp only [hn, div_pow]
      field_simp
      ring
    convert add_mem m1 (smul_mem_toFamily_of_div a0 hTermMem5 (Set.mem_insert _ _)) using 1
    rw [smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ (x0 β))]
    ext j
    · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      ring
    · simp [up, Prod.snd_sum]
  choose! W hW using key
  refine ⟨J.image fun σ => (W σ, σ), fun β V hV => ⟨?_, fun g hg => ?_⟩⟩
  · rw [Finset.sup_image, ← div_mul_eq_mul_div, ← hJBound β V hV]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hg
    exact hW σ hσ β V hV

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
