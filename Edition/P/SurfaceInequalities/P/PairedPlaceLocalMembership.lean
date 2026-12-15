/- Reading edition
Shows that a function lies in the local ring at a place paired with its swap, given
parameter products equal to a nonzero constant, then assembles the local drop statement
using a twisted difference-quotient identity.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace ChartSolutionExistence

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem local_ring_swap_eq {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) : M.CoordPolynomial (S.other4 β) = M.CoordPolynomial β := by
  ext a
  simp only [GaussianRayAgreement.CoordPolynomial, GaussianRayAgreement.Over, S.mapEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem mem_int_image_iff {S : NodalConfiguration L} (β : S.ComponentPlace) : β ∈ S.nodeSupport2 ↔ S.other4 β ≠ β := by
  simp [NodalConfiguration.nodeSupport2]

theorem swap_mem_branches_iff {S : NodalConfiguration L} {β : S.ComponentPlace} (h : β ∈ S.nodeSupport2) : S.other4 β ∈ S.nodeSupport2 := by
  rw [mem_int_image_iff] at h ⊢
  intro e
  rw [S.mapEq] at e
  exact h e.symm

omit [Algebra L Ω] in
theorem mem_localRing_of_mul_pars [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {β : S.ComponentPlace} {c : Ω}
    {q : F} (hp : M.par β ∈ M.CoordPolynomial β) (hp' : M.par (S.other4 β) ∈ M.CoordPolynomial β)
    (hc : M.par β * M.par (S.other4 β) = algebraMap Ω F c) (hc0 : c ≠ 0) (hWitness : M.v β.1 (M.par β) = 1)
    (hv' : M.v (S.other4 β).1 (M.par (S.other4 β)) = 1) (h1 : q * M.par β ∈ M.CoordPolynomial β)
    (h2 : q * M.par (S.other4 β) ∈ M.CoordPolynomial β) : q ∈ M.CoordPolynomial β := by
  have hpq : M.par β * M.par (S.other4 β) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 hc0
  have hpne : M.par β ≠ 0 := left_ne_zero_of_mul hpq
  have hParNe2 : M.par (S.other4 β) ≠ 0 := right_ne_zero_of_mul hpq
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inl hq
    have e := hC.existence3 Ω F x _ _ hpne hParNe2
    rw [hc, hC.valZero Ω F x c hc0] at e
    have a1 := (hp.1 x hx).resolve_left hpne
    have a2 := (hp'.1 x hx).resolve_left hParNe2
    have e2 := hC.existence3 Ω F x q (M.par β) hq hpne
    have a3 := (h1.1 x hx).resolve_left (mul_ne_zero hq hpne)
    exact Or.inr (by omega)
  · have h := h1.2.1
    rwa [map_mul, hWitness, mul_one] at h
  · have h := h2.2.2
    rwa [map_mul, hv', mul_one] at h

theorem twisted_difference_quotient_identity {K : Type} [Field K] {G G' A A' B B' p p' g l σ : K} (hG : G ≠ 0) (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hg : g ≠ 0) (h1 : σ = G * (A * (p / g) + A' * (p' / -g)))
    (h2 : σ = G' * (B * (p' / -g) + B' * (p / g))) :
    (G' * (B * (p' / -g) * (l + g / (p * p')) + B' * (p / g) * l) -
        G * (A * (p / g) * l + A' * (p' / -g) * (l + g / (p * p')))) / G = (A' - G' / G * B) / p ∧
      (A' - G' / G * B) / p * p = A' - G' / G * B ∧ (A' - G' / G * B) / p * p' = A - G' / G * B' := by
  have e : G * (A * p - A' * p') = G' * (B' * p - B * p') := by
    have h := h1.symm.trans h2
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-(l * p)) * e
  · field_simp
  · field_simp
    linear_combination (-1 : K) * e

def branchCombinationCoordinate {ρ : ℕ} {S : NodalConfiguration L} (X : Frame Ω F) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace)
    (lam : S.ComponentPlace → Fin ρ → F) (G a a' : S.ComponentPlace → F) (j : Fin ρ) (β : S.ComponentPlace) : F :=
  G β * (a β * (selectedParameter M P β / M.gen X β) * lam β j +
    a' β * (selectedParameter M P (S.other4 β) / M.gen X (S.other4 β)) * lam (S.other4 β) j)

omit [Algebra L Ω] in
theorem valuation_gen_le_componentSize {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (β : S.ComponentPlace) :
    M.v β.1 (G β) ≤ componentGeneratorSize M G β.1 :=
  le_ciSup (f := fun P => M.v β.1 (G ⟨β.1, P⟩))
    ⟨M.v β.1 (G β), by rintro _ ⟨P', rfl⟩; exact (hG.size β.1 P' β.2).le⟩ β.2

end ChartSolutionExistence

open ChartSolutionExistence in
theorem local_drop_bound_proof : ChartSolutionStep := by
  intro k hData L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w₀ io hP hA f lam hF n G hG σ a a' hσ
  have hpre := hP.model.pre
  have hC := k.saturated_of_lift_base
  have hCoord := k.loc.coord L Ω F t hB E.X b S M hpre
  have hLocProp := k.loc.jetData L Ω F t hB E.X b S M hpre
  have hConeGens := k.loc.coneGenerators L Ω F t hB E.X b S M hpre
  have hSp := k.loc.split L Ω F t hB E.X b S M hpre
  have hgen : ∀ β, M.gen E.X β ≠ 0 := fun β h0 => by
    have h := (hConeGens β).2.1
    simp [GaussianRayAgreement.differentialNorm, h0] at h
  have hEmptyValid : DegreeExceedsGenus M G ∅ :=
    ⟨fun β _ h => by simp at h, fun i hi => by simp at hi, fun i _ => by have := hG.deg i; omega⟩
  have hxx : ∀ β, M.v β.1 (selectedParameter M P β) ≤ 1 := fun β => by
    unfold selectedParameter
    split_ifs
    · exact (hpre.par β).1.2.1
    · simp
  have hxo : ∀ β, M.v β.1 (selectedParameter M P (S.other4 β)) ≤ 1 := fun β => by
    unfold selectedParameter
    split_ifs
    · have h := (hpre.par (S.other4 β)).1.2.2
      rwa [S.mapEq] at h
    · simp
  have key : ∀ j, ∃ φ : F, ∀ β, (φ - branchCombinationCoordinate E.X M P lam G a a' j β) / G β ∈ M.CoordPolynomial β := by
    intro j
    refine hData.exists_common_approximant L Ω F t hB E.X b S M hpre G ∅ hG.coneGenerators hEmptyValid (branchCombinationCoordinate E.X M P lam G a a' j) ?_ ?_ ?_
    ·
      intro β
      obtain ⟨hSigmaMem12, hSigmaBeta, hSigmaDiv⟩ := hσ β
      obtain ⟨hSigmaMem, hSigmaEquiv, hMapEq⟩ := hσ (S.other4 β)
      rw [S.mapEq] at hMapEq
      rw [local_ring_swap_eq] at hSigmaMem hSigmaEquiv
      obtain ⟨R, hR⟩ := (hSp β).1
      have hMemIff : ∀ z, z ∈ M.CoordPolynomial β ↔ z ∈ R := fun z => by rw [← hR]; rfl
      have hCoeffEq44 := hF.lam_reflect β j
      unfold branchCombinationCoordinate
      rw [S.mapEq]
      by_cases hc : (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β
      · rw [ite_eq_left hc] at hCoeffEq44
        have hn : β ∈ S.nodeSupport2 := hc.1.elim (fun h => hP.sub h) fun h => by
          have h' := swap_mem_branches_iff (hP.sub h)
          rwa [S.mapEq] at h'
        have hx : selectedParameter M P β = M.par β := ite_eq_left hc.1
        have hy : selectedParameter M P (S.other4 β) = M.par (S.other4 β) := ite_eq_left (by rw [S.mapEq]; exact hc.1.symm)
        obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
        have hpq : M.par β * M.par (S.other4 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
        rw [hx, hy, (hLocProp β hn).1] at hSigmaDiv hMapEq
        obtain ⟨e1, e2, hFactor⟩ := twisted_difference_quotient_identity (l := lam β j) (hG.coneGenerators.ne β) (left_ne_zero_of_mul hpq)
          (right_ne_zero_of_mul hpq) (hgen β) hSigmaDiv hMapEq
        rw [hCoeffEq44, hx, hy, (hLocProp β hn).1, e1]
        have hu : G (S.other4 β) / G β ∈ R := (hMemIff _).1 (hG.coneGenerators.other4 β)
        refine mem_localRing_of_mul_pars hC (hpre.par β).1 (by rw [← local_ring_swap_eq]; exact (hpre.par (S.other4 β)).1) hpp hc0
          (hCoord β).2.2.1 (hCoord (S.other4 β)).2.2.1 ?_ ?_
        · rw [e2, hMemIff]
          exact R.sub_mem ((hMemIff _).1 hSigmaBeta) (R.mul_mem hu ((hMemIff _).1 hSigmaMem))
        · rw [hFactor, hMemIff]
          exact R.sub_mem ((hMemIff _).1 hSigmaMem12) (R.mul_mem hu ((hMemIff _).1 hSigmaEquiv))
      · rw [ite_eq_right hc, add_zero] at hCoeffEq44
        rw [hCoeffEq44]
        have e : G (S.other4 β) * (a (S.other4 β) * (selectedParameter M P (S.other4 β) / M.gen E.X (S.other4 β)) * lam β j +
            a' (S.other4 β) * (selectedParameter M P β / M.gen E.X β) * lam β j) -
            G β * (a β * (selectedParameter M P β / M.gen E.X β) * lam β j +
              a' β * (selectedParameter M P (S.other4 β) / M.gen E.X (S.other4 β)) * lam β j) = 0 := by
          linear_combination lam β j * hSigmaDiv - lam β j * hMapEq
        rw [e, zero_div, hMemIff]
        exact R.zero_mem
    ·
      have second : ∀ β, M.v β.1 (selectedParameter M P (S.other4 β) * ((lam (S.other4 β) j - f j) / M.gen E.X (S.other4 β))) ≤ 1 := by
        intro β
        by_cases hn : β ∈ S.nodeSupport2
        · have hCoeffEq44 := hF.lam_reflect β j
          rw [(hLocProp β hn).1]
          by_cases hc : (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β
          · rw [ite_eq_left hc] at hCoeffEq44
            have hy : selectedParameter M P (S.other4 β) = M.par (S.other4 β) := ite_eq_left (by rw [S.mapEq]; exact hc.1.symm)
            obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
            have hpq : M.par β * M.par (S.other4 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
            have hp := left_ne_zero_of_mul hpq
            have hp' := right_ne_zero_of_mul hpq
            have hg := hgen β
            have e : selectedParameter M P (S.other4 β) * ((lam (S.other4 β) j - f j) / -M.gen E.X β) =
                -(selectedParameter M P (S.other4 β) * ((lam β j - f j) / M.gen E.X β)) - (M.par β)⁻¹ := by
              rw [hCoeffEq44, hy]
              field_simp
              ring
            rw [e]
            refine ((M.v _).map_sub _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_neg, map_mul]
              exact mul_le_one' (hxo β) (hF.controlled_approx_of_same_point β j)
            · rw [map_inv₀, (hCoord β).2.2.1, inv_one]
          · rw [ite_eq_right hc, add_zero] at hCoeffEq44
            rw [hCoeffEq44, div_neg, mul_neg, Valuation.map_neg, map_mul]
            exact mul_le_one' (hxo β) (hF.controlled_approx_of_same_point β j)
        · have ho : S.other4 β = β := by
            by_contra h
            exact hn ((mem_int_image_iff β).2 h)
          have h := hxo β
          rw [ho] at h ⊢
          rw [map_mul]
          exact mul_le_one' h (hF.controlled_approx_of_same_point β j)
      have hb : ∀ β, M.v β.1 (branchCombinationCoordinate E.X M P lam G a a' j β - σ * f j) ≤ componentGeneratorSize M G β.1 := by
        intro β
        obtain ⟨hSigmaMem12, hSigmaBeta, hSigmaDiv⟩ := hσ β
        have e : branchCombinationCoordinate E.X M P lam G a a' j β - σ * f j = G β * (a β * selectedParameter M P β *
            ((lam β j - f j) / M.gen E.X β) + a' β * (selectedParameter M P (S.other4 β) *
              ((lam (S.other4 β) j - f j) / M.gen E.X (S.other4 β)))) := by
          rw [hSigmaDiv]
          unfold branchCombinationCoordinate
          ring
        rw [e, map_mul]
        refine mul_le_of_le_of_le_one (valuation_gen_le_componentSize hG.coneGenerators β) (((M.v _).map_add _ _).trans (max_le ?_ ?_))
        · rw [map_mul, map_mul]
          exact mul_le_one' (mul_le_one' hSigmaMem12.2.1 (hxx β)) (hF.controlled_approx_of_same_point β j)
        · rw [map_mul]
          exact mul_le_one' hSigmaBeta.2.1 (second β)
      intro i P₁ P₂
      have e : branchCombinationCoordinate E.X M P lam G a a' j ⟨i, P₁⟩ - branchCombinationCoordinate E.X M P lam G a a' j ⟨i, P₂⟩ =
          (branchCombinationCoordinate E.X M P lam G a a' j ⟨i, P₁⟩ - σ * f j) -
            (branchCombinationCoordinate E.X M P lam G a a' j ⟨i, P₂⟩ - σ * f j) := by ring
      rw [e]
      exact ((M.v i).map_sub _ _).trans (max_le (hb ⟨i, P₁⟩) (hb ⟨i, P₂⟩))
    ·
      have hfin : ({x : Place5 Ω F | x.order3 (G (M.sp x)) ≠ 0} ∪
          ({x | E.X.K x ≠ 0} ∪ {x | ¬x.OrderAtLeast3 0 (E.h j)})).Finite := by
        refine hG.coneGenerators.fin.union (E.X.K.hasFiniteSupport.union ?_)
        by_cases h0 : E.h j = 0
        · exact Set.finite_empty.subset fun x hx => hx (Or.inl h0)
        · exact (hC.finiteSupport2 Ω F _ h0).subset fun x hx hx0 => hx (Or.inr (by omega))
      refine hfin.subset fun x hx => ?_
      by_contra hBadCard
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hBadCard
      obtain ⟨hKMem, hK0, hKSpec⟩ := hBadCard
      apply hx
      have hOverSp : M.Over x (M.sp x) := Or.inl rfl
      have hOverOfEquiv : M.Over x (S.other4 (M.sp x)) := Or.inr (S.mapEq _).symm
      have toR : ∀ {z : F} {β'}, z ∈ M.CoordPolynomial β' → M.Over x β' → z ∈ x.R :=
        fun hz h => (hC.hMemIff Ω F x _).2 (hz.1 x h)
      have hInvMemRing : ∀ {z : F}, x.order3 z = 0 → z⁻¹ ∈ x.R := fun {z} hz => by
        by_cases h0 : z = 0
        · rw [h0, inv_zero]
          exact x.R.zero_mem
        · refine (hC.hMemIff Ω F x _).2 (Or.inr ?_)
          rw [x.valuation_order_inv hC.existence3 h0, hz]
          rfl
      have hGenMem : G (M.sp x) ∈ x.R := (hC.hMemIff Ω F x _).2 (Or.inr hKMem.ge)
      have hExtMem : E.localCorrection2 x.R j ∈ x.R := by
        unfold Ext.localCorrection2
        split_ifs
        · exact x.R.zero_mem
        · exact (hC.hMemIff Ω F x _).2 hKSpec
      have hTensorMemRing : ∀ β', M.Over x β' → selectedParameter M P β' ∈ x.R := fun β' h => by
        unfold selectedParameter
        split_ifs
        · exact toR (hpre.par β').1 h
        · exact x.R.one_mem
      have hRatioMem : ∀ β', M.Over x β' → lam β' j / M.gen E.X β' ∈ x.R := fun β' h => by
        have e : lam β' j / M.gen E.X β' = E.localCorrection2 x.R j * (M.gen E.X β')⁻¹ -
            (E.localCorrection2 x.R j - lam β' j) / M.gen E.X β' := by ring
        rw [e]
        exact sub_mem (mul_mem hExtMem (hInvMemRing (by rw [(hConeGens β').1 x h]; exact hK0)))
          ((hC.hMemIff Ω F x _).2 (hF.reg β' x h j))
      have e : branchCombinationCoordinate E.X M P lam G a a' j (M.sp x) = G (M.sp x) * (a (M.sp x) * selectedParameter M P (M.sp x) *
          (lam (M.sp x) j / M.gen E.X (M.sp x)) + a' (M.sp x) * selectedParameter M P (S.other4 (M.sp x)) *
            (lam (S.other4 (M.sp x)) j / M.gen E.X (S.other4 (M.sp x)))) := by
        unfold branchCombinationCoordinate
        ring
      rw [e]
      exact (hC.hMemIff Ω F x _).1 (mul_mem hGenMem (add_mem
        (mul_mem (mul_mem (toR (hσ _).1 hOverSp) (hTensorMemRing _ hOverSp)) (hRatioMem _ hOverSp))
        (mul_mem (mul_mem (toR (hσ _).2.1 hOverSp) (hTensorMemRing _ hOverOfEquiv)) (hRatioMem _ hOverOfEquiv))))
  choose φ hφ using key
  refine ⟨φ, fun β => ⟨fun j => (φ j - branchCombinationCoordinate E.X M P lam G a a' j β) / G β, fun j => hφ j β, ?_⟩⟩
  have hConeNe := hG.coneGenerators.ne β
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [branchGenerator, branchCombinationCoordinate, Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [branchGenerator, Prod.smul_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [(hσ β).2.2]
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
