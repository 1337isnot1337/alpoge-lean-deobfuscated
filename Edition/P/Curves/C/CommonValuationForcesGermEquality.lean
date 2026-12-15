/- Reading edition
Combines valuation composition, local pole equations, and approximation to prove equality
of two component germs satisfying the same residue valuation constraints.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace germ_equality_of_common_valuation

theorem exists_compatible_composite_valuations {K Ω : Type} [Field K] [Field Ω] (C : Subring K) (χ : C →+* Ω)
    (hχ : Function.Surjective χ) (w : ValuationSubring Ω) (hC : Estimates8) :
    ∃ P W : ValuationSubring K, (∀ b : C, b.1 ∈ P) ∧
      (∀ b : C, P.valuation b.1 < 1 ↔ χ b = 0) ∧
      (∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → χ b ∈ w → f ∈ W) ∧
      ∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → w.valuation (χ b) < 1 →
        W.valuation f < 1 := by
  obtain ⟨P, hCP, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker χ)
    (RingHom.ker_ne_top χ)
  have hKer : ∀ b : C, χ b = 0 → P.valuation b.1 < 1 := fun b hb =>
    (ValuationSubring.mem_nonunits_iff P).1 (hI ⟨b, RingHom.mem_ker.2 hb, rfl⟩)
  let residueMap2 : C →+* IsLocalRing.ResidueField P :=
    (IsLocalRing.residue P).comp (Subring.inclusion hCP)
  have hRhoNe : RingHom.ker χ ≤ RingHom.ker residueMap2 := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    simp only [residueMap2, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff P _).2 (hKer b hb)
  let ι : Ω →+* IsLocalRing.ResidueField P := χ.liftOfSurjective hχ ⟨residueMap2, hRhoNe⟩
  have hι : ∀ b : C, ι (χ b) = IsLocalRing.residue P ⟨b.1, hCP b.2⟩ := fun b =>
    χ.liftOfRightInverse_comp_apply _ _ ⟨residueMap2, hRhoNe⟩ b
  obtain ⟨Q, hQ, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp w.subtype)
  obtain ⟨h0, W, -, hW⟩ :=
    hC K _ P (IsLocalRing.residue P) Q IsLocalRing.residue_surjective
  have hres : ∀ f (hf : f ∈ P) (b : C), P.valuation (b.1 - f) < 1 →
      IsLocalRing.residue P ⟨f, hf⟩ = ι (χ b) := by
    intro f hf b hbf
    rw [hι, ← sub_eq_zero, ← map_sub, h0]
    show P.valuation (f - b.1) < 1
    rwa [Valuation.map_sub_swap]
  refine ⟨P, W, fun b => hCP b.2, fun b => ⟨fun h => ?_, hKer b⟩, ?_, ?_⟩
  · have h1 : ι (χ b) = 0 := by
      rw [hι, h0]
      exact h
    exact (map_eq_zero ι).1 h1
  · intro f hf b hbf hb
    refine (hW ⟨f, hf⟩).1.2 ?_
    rw [hres f hf b hbf]
    exact hQ ⟨χ b, hb⟩
  · intro f hf b hbf hb
    have hb' : χ b ∈ w := (ValuationSubring.valuation_le_one_iff w _).1 hb.le
    have hResult3 : f ∈ W := (hW ⟨f, hf⟩).1.2 (by rw [hres f hf b hbf]; exact hQ ⟨χ b, hb'⟩)
    refine lt_of_le_of_ne ((W.valuation_le_one_iff f).2 hResult3) fun h1 => ?_
    have h2 := (hW ⟨f, hf⟩).2.1 h1
    rw [hres f hf b hbf] at h2
    have hu : IsUnit ((ι.comp w.subtype).codRestrict Q.toSubring hQ ⟨χ b, hb'⟩) :=
      (ValuationSubring.valuation_eq_one_iff Q _).2 h2
    have h3 := (ValuationSubring.valuation_eq_one_iff w _).1 (IsLocalHom.map_nonunit _ hu)
    exact (ne_of_lt hb) h3

end germ_equality_of_common_valuation

theorem germ_equality_of_common_valuation : AssemblyOfLocalPoleApproximation := by
  intro _ _ hComp hPairs hLiftAux9 hArithmeticInput M Γ Γ' Q Q' A A' ψ Ω _ χ w hA hA' hψ hχ hResidueZero2 hπ hw hw'
  obtain ⟨P, W, hCP, hKer, hmem, hlt⟩ :=
    germ_equality_of_common_valuation.exists_compatible_composite_valuations (integralClosureAdjoin M.F ψ⁻¹).toSubring χ hχ w hComp
  have hFAuxiliary : ∀ c : M.F, algebraMap M.F M.K c ∈ integralClosureAdjoin M.F ψ⁻¹ := fun c =>
    (integralClosureAdjoin M.F ψ⁻¹).algebraMap_mem c
  have hClosure16 : ∀ a : M.O, algebraMap M.O M.K a ∈ integralClosureAdjoin M.F ψ⁻¹ := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact hFAuxiliary _
  have hFP : Over M.F P := fun c => hCP ⟨_, hFAuxiliary c⟩
  have flagUpperBound : ψ⁻¹ ∈ integralClosureAdjoin M.F ψ⁻¹ := by
    show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
    exact isIntegral_algebraMap (R := Algebra.adjoin M.F {ψ⁻¹}) (A := M.K)
      (x := ⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩)
  have hPsiNonneg : ψ ≠ 0 := fun h => hψ (h ▸ isAlgebraic_zero)
  have hPi : P.valuation ψ⁻¹ < 1 := (hKer ⟨ψ⁻¹, flagUpperBound⟩).2 (hResidueZero2 ⟨ψ⁻¹, flagUpperBound⟩ rfl)
  have hL : ∀ x, ψ * x ∈ P → P.valuation x < 1 := fun x hx => by
    have e : x = ψ⁻¹ * (ψ * x) := by rw [inv_mul_cancel_left₀ hPsiNonneg]
    rw [e, map_mul]
    exact mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 hx)
  have hPsiAux12 : ψ ∉ P := fun h => by
    have h1 := mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 h)
    rw [← map_mul, inv_mul_cancel₀ hPsiNonneg, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hUniformizerMem : ϖ ∈ IsLocalRing.maximalIdeal M.O := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  have hUniformizerMap : algebraMap M.O M.F ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hϖ.ne_zero
  have key : ∀ (Γ₀ : RelativeHeightBounds M) Q₀ (B : Subalgebra M.O M.K), IsComponentGerm Γ₀ Q₀ B →
      (∀ b, ∀ a ∈ B, VanishesAtPoles ψ B (b.1 - a) → χ b ∈ w) →
        InvClosedOnUnits W (B : Set M.K) := by
    intro Γ₀ Q₀ B hB hGramLower
    have hBTau : (B : Set M.K) ⊆ P := by
      intro f hf
      by_contra hfP
      have hsub : ¬ (B : Set M.K) ⊆ P := fun h => hfP (h hf)
      obtain ⟨b, hBAux6, hEvalZero, hout⟩ := (hArithmeticInput M Γ₀ Q₀ B ψ hB hψ).2 0 1
        (algebraMap M.O M.F ϖ)⁻¹ one_ne_zero (by rw [one_smul]; exact B.zero_mem)
      have h1 := hL _ (hout P hFP hsub hPsiAux12)
      have h2 := hGramLower ⟨b, hBAux6⟩ 0 B.zero_mem hEvalZero
      let Y_three_eq_B_C : integralClosureAdjoin M.F ψ⁻¹ := ⟨_, hFAuxiliary (algebraMap M.O M.F ϖ)⁻¹⟩
      let hOrthBox : integralClosureAdjoin M.F ψ⁻¹ := ⟨_, hClosure16 ϖ⟩
      have h3 : χ (⟨b, hBAux6⟩ - Y_three_eq_B_C) = 0 := (hKer (⟨b, hBAux6⟩ - Y_three_eq_B_C)).1 h1
      rw [map_sub, sub_eq_zero] at h3
      have h5 : w.valuation (χ hOrthBox) < 1 := hπ hOrthBox ϖ hUniformizerMem rfl
      have h6 : hOrthBox * Y_three_eq_B_C = 1 := by
        apply Subtype.ext
        show algebraMap M.O M.K ϖ * algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ = 1
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_mul, mul_inv_cancel₀ hUniformizerMap,
          map_one]
      have h7 := mul_lt_one_of_lt_of_le h5 ((w.valuation_le_one_iff _).2 (h3 ▸ h2))
      rw [← map_mul, ← map_mul, h6, map_one, map_one] at h7
      exact lt_irrefl _ h7
    obtain ⟨⟨t, ht⟩, hMapEq20⟩ := hLiftAux9 M Γ₀ Q₀ B ψ hB hψ
    have hWMem : (B : Set M.K) ⊆ W := by
      intro f hf
      obtain ⟨b, hBAux6, hEvalZero, -⟩ := (hArithmeticInput M Γ₀ Q₀ B ψ hB hψ).2 f 1 0 one_ne_zero
        (by rw [one_smul]; exact hf)
      exact hmem f (hBTau hf) ⟨b, hBAux6⟩ (hL _ (hEvalZero P hFP hBTau hPsiAux12)) (hGramLower ⟨b, hBAux6⟩ f hf hEvalZero)
    refine (hMapEq20 t ht).2.2 W hWMem ?_ ?_
    · obtain ⟨c, hc, hB3⟩ := (ht.2 t ht.1).2 ⟨1, B.one_mem, (mul_one t).symm⟩
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hc
      have hPsiMem15 : ψ * t ∈ P := by
        have e : ψ * t = algebraMap M.F M.K (algebraMap M.O M.F c)⁻¹ * c • (t * ψ) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
            ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul, mul_comm]
        rw [e]
        exact P.mul_mem _ _ (hFP _) (hBTau hB3)
      refine hlt t (hBTau ht.1) 0 ?_ ?_
      · show P.valuation (0 - t) < 1
        rw [zero_sub, Valuation.map_neg]
        exact hL t hPsiMem15
      · show w.valuation (χ 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_one
    · intro a ha
      refine hlt _ (hCP ⟨_, hClosure16 a⟩) ⟨_, hClosure16 a⟩ ?_ (hπ ⟨_, hClosure16 a⟩ a ha rfl)
      show P.valuation (algebraMap M.O M.K a - algebraMap M.O M.K a) < 1
      rw [sub_self, map_zero]
      exact zero_lt_one
  exact (hPairs M Γ Γ' Q Q' A A' hA hA').1 W (key Γ Q A hA hw) (key Γ' Q' A' hA' hw')

end ArithmeticCore.SmoothCurveData
