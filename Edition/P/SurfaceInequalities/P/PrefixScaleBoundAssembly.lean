/- Reading edition
Assembles a prefix scale bound for the local drop argument from the model's prefix data
and the given degree and scale hypotheses.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.P.PencilQuotientIdentities

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem prefix_scale_bound_holds : PencilMembershipStep := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d hF hc hd
  have hpre := hP.model.pre
  set τ : Ω := t - algebraMap L Ω c with hTauDef2
  obtain ⟨liftMap, hdt, hdc, hlift⟩ := hE.lift
  have hTauRatio : liftMap τ = 1 := by simp [hTauDef2, hdt, hdc]
  have hTauNe : τ ≠ 0 := fun h => by simp [h] at hTauRatio
  have hTauNeZero : algebraMap Ω F τ ≠ 0 := by simpa using hTauNe
  have hATau : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, hTauRatio, map_one]
  have hDTau : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have hPencilConst : logDerivativePair E.a E.X.D (algebraMap Ω F τ) = ((algebraMap Ω F τ)⁻¹, 0) := by
    simp [logDerivativePair, hATau, hDTau]
  obtain ⟨⟨hK0, -, -⟩, -⟩ := o.projectiveIndex.invertible2 L Ω F t hB E.X b S M hpre
  have hGenNeZero : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have hCoord := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.jetData L Ω F t hB E.X b S M hpre
  have hbase : logDerivativePair E.a E.X.D (algebraMap Ω F τ) ∈ pencilGeneratorSet E d := by
    obtain ⟨i, hi, hiφ⟩ := hd.base
    exact ⟨i, hi, by rw [hiφ]⟩
  refine ⟨fun β hβ => ?_, fun β V hV => ⟨hPencilConst ▸ hbase, ?_⟩⟩
  · have hn : β ∈ S.nodeSupport2 := hP.sub hβ
    have hBranchMem : S.other4 β ∈ S.nodeSupport2 := by
      simp only [NodalConfiguration.nodeSupport2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.mapEq] at hn ⊢
      exact fun e => hn e.symm
    have hgx : M.gen E.X β = M.par β / E.X.D (M.par β) := by simp [GaussianRayAgreement.gen, hn]
    have hgy : M.gen E.X (S.other4 β) = M.par (S.other4 β) / E.X.D (M.par (S.other4 β)) := by simp [GaussianRayAgreement.gen, hBranchMem]
    have hgLift := (hg1 β hn).1
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 hn
    have hx0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hy0 : M.par (S.other4 β) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hDParNe : E.X.D (M.par β) ≠ 0 := fun h => hGenNeZero β (by rw [hgx, h, div_zero])
    have hDParSwapNe : E.X.D (M.par (S.other4 β)) ≠ 0 := fun h => hGenNeZero (S.other4 β) (by rw [hgy, h, div_zero])
    have hrel : M.par β * E.X.D (M.par (S.other4 β)) + M.par (S.other4 β) * E.X.D (M.par β) = 0 := by
      have := congrArg E.X.D hw
      rw [Derivation.leibniz, E.X.D.map_algebraMap] at this
      simpa [smul_eq_mul] using this
    have hA' : ∑ j, E.κ j • lam (S.other4 β) j =
        ∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.other4 β))) := by
      simp only [hF.lam_reflect β, smul_add, Finset.sum_add_distrib]
      congr 1
      simp [hβ, smul_ite]
    have hLift := hc.lift β
    have hL2 := hc.lift (S.other4 β)
    have hParMem : M.par (S.other4 β) ∈ M.CoordPolynomial β := M.local_ring_swap_eq β ▸ (hpre.par (S.other4 β)).1
    have hK := hc.keep β _ hParMem
    rw [hA', hgLift] at hL2
    have v1 := hLift.2.2
    have v2 := hL2.2.1
    have vK := hK.2.2
    have hvParOne : M.v (S.other4 β).1 (M.par (S.other4 β)) = 1 := (hCoord (S.other4 β)).2.2.1
    have hKappaEq : algebraMap Ω F (τ * E.κ (io β)) =
        -(M.par β * M.par (S.other4 β)) * (τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) /
          M.gen E.X β + τ • (∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.other4 β))) -
            E.a (M.par (S.other4 β)) / E.X.D (M.par (S.other4 β))) / -M.gen E.X β) -
          M.par β * τ • (E.a (M.par (S.other4 β)) - E.a (M.par β) / E.X.D (M.par β) * E.X.D (M.par (S.other4 β))) := by
      simp only [Algebra.smul_def, map_mul, hgx]
      linear_combination (norm := skip) (-(algebraMap Ω F τ) * (E.a (M.par β) / E.X.D (M.par β) -
        E.a (M.par (S.other4 β)) / E.X.D (M.par (S.other4 β)))) * hrel
      field_simp
      ring
    rw [← hpre.ext (S.other4 β).1, hKappaEq]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_mul, hvParOne, mul_one]
      exact mul_le_of_le_one_right zero_le ((Valuation.map_add _ _ _).trans (max_le v1 v2))
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le vK
  · set p := M.par β with hp
    set q := E.a p / E.X.D p with hq
    set g := M.gen E.X β with hgd
    set A : F := ∑ j, E.κ j • lam β j with hAConditions
    have hg0 : g ≠ 0 := hGenNeZero β
    set T : Submodule V (F × F) := Submodule.span V (pencilGeneratorSet E d) with hT
    have hPencilSmulMem : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, z • logDerivativePair E.a E.X.D φ ∈ T := by
      rintro φ ⟨j, hj, rfl⟩ z hz
      exact T.smul_mem (⟨z, hz⟩ : V) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hcst : ∀ z ∈ V, (z / algebraMap Ω F τ, (0 : F)) ∈ T := by
      intro z hz
      obtain ⟨j, hj, hjPhiEq⟩ := hd.base
      have := hPencilSmulMem _ ⟨j, hj, hjPhiEq⟩ z hz
      convert this using 1
      rw [hPencilConst]
      simp [div_eq_mul_inv]
    have hw0 := hV _ (hc.lift β)
    have hX : (A / g, 1 / g) ∈ T := by
      have hsplit : (A / g, 1 / g) = (q / g, 1 / g) + ((τ • (A - q) / g) / algebraMap Ω F τ, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Algebra.smul_def]
          field_simp
          ring
        · simp
      rw [hsplit]
      refine T.add_mem ?_ (hcst _ hw0)
      by_cases hn : β ∈ S.nodeSupport2
      · have hgen : g = p / E.X.D p := by simp [hgd, GaussianRayAgreement.gen, hn, hp]
        rcases PencilSpanProperty.pencil_quotient_cases E.a E.X.D   p q hq with h | h
        · rw [hgen, h]
          obtain ⟨j, hj, hjPhiEq⟩ := hd.node β hn
          simpa using hPencilSmulMem _ ⟨j, hj, hjPhiEq⟩ 1 V.one_mem
        · rw [hgen, h]
          exact T.zero_mem
      · obtain ⟨j, hj, hjSpec, hDeriv, -, hinv⟩ := hd.smooth β hn
        have hk := hV _ (hc.keep β j.φ hjSpec)
        have hPhiNe : j.φ ≠ 0 := fun h => hDeriv (by simp [h])
        rw [PencilSpanProperty.quotient_eq_pencil_combination E.a E.X.D j.φ q g (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) hTauNeZero hPhiNe hDeriv
          (Algebra.smul_def _ _)]
        refine T.sub_mem (hPencilSmulMem _ ⟨j, hj, rfl⟩ _ (mul_mem (hV _ hjSpec) (hV _ hinv))) ?_
        exact hcst _ (mul_mem hk (hV _ hinv))
    have hScaleEq : contractPair E.κ (lam β, 1) = g • (A / g, 1 / g) := by
      simp only [contractPair, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [hAConditions]
        field_simp
      · field_simp
    rw [hScaleEq]
    exact smul_mem_of_span_mem g (fun s hs => smul_mem_scaled_span g hs) hX

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
