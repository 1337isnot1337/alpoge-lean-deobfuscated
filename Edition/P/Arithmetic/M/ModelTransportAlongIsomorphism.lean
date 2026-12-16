/- Reading edition
Transports projective models, charts, regularity, and bounds along a field isomorphism,
then assembles these transport facts with imported inputs into the main conditional
result.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 NumberField
open scoped ENNReal

namespace ArithmeticCore.PluriformRegularity

variable {L K : Type} [Field L] [Field K] [Algebra L K]

section Transport
variable {K' : Type} [Field K'] [Algebra L K'] (e : K' ≃ₐ[L] K)

theorem IsModelCenter.comap2 {X : ImportedModel L K} {Y : ImportedModel L K'} (h : ∀ b, ∃ c, ∀ a, a ∈ Y.chart2 c ↔ e a ∈ X.chart2 b)
    {O : ValuationSubring K} (hO : IsModelCenter X O) : IsModelCenter Y (O.comap (e : K' →+* K)) := by
  obtain ⟨aWitness, b, q, hq⟩ := hO
  obtain ⟨c, hc⟩ := h b
  let φ : Y.chart2 c →+* X.chart2 b :=
    ((e : K' →+* K).comp (Y.chart2 c).val.toRingHom).codRestrict (X.chart2 b) fun a => (hc a).1 a.2
  refine ⟨fun ht => aWitness (eq_top_iff.2 fun a _ => ?_), c, PrimeSpectrum.comap φ q, Set.ext fun w => ?_⟩
  · have : e.symm a ∈ O.comap (e : K' →+* K) := ht ▸ trivial
    simpa [ValuationSubring.mem_comap] using this
  · change e w ∈ (O : Set K) ↔ _
    rw [hq]
    constructor
    · rintro ⟨s, hs, hw⟩
      refine ⟨⟨e.symm s, (hc _).2 (by simp)⟩, fun hm => hs ?_, (hc _).2 (by simpa using hw)⟩
      have hφ : φ ⟨e.symm s, (hc _).2 (by simp)⟩ = s := Subtype.ext (e.apply_symm_apply s)
      exact hφ ▸ hm
    · rintro ⟨s, hs, hw⟩
      exact ⟨φ s, hs, by have := (hc _).1 hw; rwa [map_mul] at this⟩

def comap4 (X : ImportedModel L K) : ImportedModel L K' where
  M := X.M
  x i := e.symm (X.x i)
  x_zero := by rw [X.x_zero, map_one]
  x_ne b := (map_ne_zero _).2 (X.x_ne b)
  coordinatesGenerateField := by
    have h := IntermediateField.adjoin_map L (Set.range X.x) (e.symm : K →ₐ[L] K')
    rw [X.coordinatesGenerateField, ← Set.range_comp] at h
    exact eq_top_iff.2 fun a _ => h ▸ ⟨e a, trivial, e.symm_apply_apply a⟩

theorem mem_chart_transport_iff (X : ImportedModel L K) (b : Fin (X.M + 1)) (a : K') :
    a ∈ (comap4 e X).chart2 b ↔ e a ∈ X.chart2 b := by
  have h : (comap4 e X).chart2 b = (X.chart2 b).map (e.symm : K →ₐ[L] K') := by
    have h₁ : (fun i => e.symm (X.x i) / e.symm (X.x b)) = (e.symm : K →ₐ[L] K') ∘ fun i => X.x i / X.x b :=
      funext fun i => (map_div₀ e.symm _ _).symm
    change Algebra.adjoin L (Set.range fun i => e.symm (X.x i) / e.symm (X.x b)) = (Algebra.adjoin L _).map _
    rw [AlgHom.map_adjoin, h₁, Set.range_comp]
  rw [h, Subalgebra.mem_map]
  exact ⟨fun ⟨c, hc, hca⟩ => by simpa [← hca] using hc, fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩

theorem IsModelCenter.comap4 {X : ImportedModel L K} {O : ValuationSubring K} (hO : IsModelCenter X O) :
    IsModelCenter (comap4 e X) (O.comap (e : K' →+* K)) :=
  hO.comap2 (Y := PluriformRegularity.comap4 e X) e fun b => ⟨b, mem_chart_transport_iff e X b⟩

end Transport

section FixedEquiv
variable [CharZero L] {E : IntermediateField L K} (e : E ≃ₐ[L] K) (he : ∀ a, e a = a)
include he

theorem regular_transport (differentials : DifferentialBasisAndEvaluation) (chain : WedgeAndJacobianComparison) {n m : ℕ} {τ : Fin n → E} {g : E}
    (hτ : IsTranscendenceBasis L τ) {W : ValuationSubring E} (h : IsRegularOn2 L n m
      (W.comap (e.symm : K →+* E) : Set K) (scaledWedgePower L m (fun i => (τ i : K)) (g : K))) :
    IsRegularOn2 L n m (W : Set E) (scaledWedgePower L m τ g) := by
  obtain ⟨hExistsDeriv, -, hEvalExists⟩ := differentials L K n
  obtain ⟨D, hD⟩ := hExistsDeriv (fun i => (τ i : K)) (hτ.1.map' (f := E.val) Subtype.val_injective)
  obtain ⟨ev, hEvalExists⟩ := hEvalExists m D
  have hDetOne : jacobianDet7 D (fun i => (τ i : K)) = 1 := by
    rw [jacobianDet7, show (Matrix.of fun a i => D a (τ i)) = 1 from Matrix.ext fun a i => by simp [hD, Matrix.one_apply],
      Matrix.det_one]
  obtain ⟨t, c, y, hc, hy, hsum⟩ := h
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  choose j hj hj' using fun s r => chain L K E n τ (fun l => e.symm (y s r l)) hτ
  have hj₁ : ∀ s r, jacobianDet7 D (y s r) = j s r := fun s r => by simpa only [hs, hDetOne, mul_one] using hj' s r D
  have hEvalSum := congrArg ev hsum
  simp only [scaledWedgePower, map_smul, map_sum, hEvalExists, hDetOne, hj₁, smul_eq_mul, Finset.prod_const_one, mul_one] at hEvalSum
  have hgEq : g = ∑ s, e.symm (c s) * ∏ r, j s r := e.injective (by simpa [he, hs] using hEvalSum)
  refine ⟨t, fun s => e.symm (c s), fun s r l => e.symm (y s r l), hc, hy, ?_⟩
  simp only [scaledWedgePower, smul_smul, hj, MultilinearMap.map_smul_univ, hgEq, Finset.sum_smul]

theorem bound_transport (differentials : DifferentialBasisAndEvaluation) (chain : WedgeAndJacobianComparison) {X : ImportedModel L K}
    {μ : ValuationSubring K → ℝ≥0∞} {n m : ℕ} {τ : Fin n → E} {g : E} (hτ : IsTranscendenceBasis L τ)
    (h : IsWeightedBoundedForm X μ (scaledWedgePower L m (fun i => (τ i : K)) (g : K))) :
    IsWeightedBoundedForm (comap4 e X) (ramifiedWeight X μ E) (scaledWedgePower L m τ g) := by
  intro W hW
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨u, a, hu, hle, hreg⟩ := h _ (hW.comap2 e.symm fun b => ⟨b, fun a => by
    rw [mem_chart_transport_iff e X b, e.apply_symm_apply]⟩)
  refine ⟨e.symm u, a, ⟨(map_ne_zero _).2 hu.1, fun w => ?_⟩, le_trans ?_ hle, ?_⟩
  · have := hu.2 (e w)
    rw [comap_valuation_lt_one_iff5, comap_valuation_le_iff7] at this
    simpa using this
  · refine add_le_add le_rfl (ENNReal.div_le_div_left (le_iInf fun O => le_iInf fun r => le_iInf fun h => ?_) _)
    obtain rfl : W.comap (e.symm : K →+* E) = O := by
      ext w
      rw [← h.2.1]
      change (e.symm w : K) ∈ O ↔ _
      rw [hs]
    exact le_mul_of_one_le_left' (by exact_mod_cast h.2.ramification_index_pos3)
  · rw [scaledWedgePower, smul_smul] at hreg ⊢
    refine regular_transport e he differentials chain hτ ?_
    rwa [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]

omit [CharZero L] in
theorem transport_compatible (X : ImportedModel L K) : CentersRestrictToSubfield X (comap4 e X) := fun O hO => Or.inr <| by
  have h : algebraMap E K = (e : E →+* K) := RingHom.ext fun a => (he a).symm
  rw [h]
  exact hO.comap4 e

omit [CharZero L] in
theorem FinitelyManyImagePoints.of_transport {X : ImportedModel L K} {G : MvPolynomial (Fin (X.M + 1)) L} {F : Type} [Field F] [Algebra F L]
    {P : Set (Fin (X.M + 1) → F)} (h : FinitelyManyImagePoints X (comap4 e X) G P) : FinitelyManyProjPoints G P := by
  refine Set.Finite.subset h fun Q hQ => ?_
  obtain ⟨y, hy, c, hc⟩ := hQ.2
  refine ⟨hQ.1, y, hy, 1, fun i : Fin (X.M + 1) => C c * .X i, algebraMap L K c, fun i : Fin (X.M + 1) =>
    ⟨(isHomogeneous_X L i).C_mul c, ?_, ?_⟩⟩
  · rw [map_mul, aeval_C, aeval_X, ← he]
    exact congrArg _ (e.apply_symm_apply _).symm
  · rw [map_mul, aeval_C, aeval_X]
    exact (congrFun hc i).symm

end FixedEquiv

theorem transport_main (differentials : DifferentialBasisAndEvaluation) (chain : WedgeAndJacobianComparison) (orderExpansion : LocalWeightedExpansion)
    (local_global_criteria_agree : LocalGlobalCriteriaAgree) (finite : BoundedFormsImageFinite) (rings : SIntegralImpliesTIntegral) : WeightedSelfFiniteness := by
  intro L K _ _ _ _ X Δ n hn hΔ ⟨m, ω, hω, hreg⟩
  obtain ⟨E, e, he⟩ : ∃ (E : IntermediateField L K) (e : E ≃ₐ[L] K), ∀ a, e a = a :=
    ⟨⊤, IntermediateField.topEquiv, fun _ => rfl⟩
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := hΔ.1
  choose f hf using fun i => ((differentials L K n).2.1 τ hτ).2 m (ω i)
  have hτ' : IsTranscendenceBasis L fun i => e.symm (τ i) := e.symm.isTranscendenceBasis hτ
  have hTransport : HasLocalWeightedForms Δ n m (fun i => (e.symm (τ i) : K)) fun i => (e.symm (f i) : K) :=
    ⟨hn, by simpa only [hs, ← hf] using hω, fun i b q hq => (hΔ.2.2.2 b q hq).imp fun z => Exists.imp fun ι hz =>
      ⟨hz, orderExpansion L K X Δ n n m E _ _ _ b q z ι hΔ (transport_compatible e he X) hτ'
        (bound_transport e he differentials chain hτ' (by simpa only [hs, ← hf] using hreg i)) hq hz⟩⟩
  obtain ⟨G, g, hG, hgProp, hfin⟩ := finite L K X Δ n m E (comap4 e X) _ _ hΔ.2.1 ⟨_, hτ'⟩
    ((local_global_criteria_agree L K X Δ n n m _ _ hΔ).1 hTransport)
  refine ⟨G, g, hG, fun h0 => hgProp ?_, fun F _ _ _ S => ?_, fun F _ _ _ T hF => (hfin F T hF).of_transport e he⟩
  · exact (comp_aeval_apply X.x (e.symm : K →ₐ[L] E) G).symm.trans
      ((congrArg (e.symm : K →ₐ[L] E) h0).trans (map_zero _))
  · obtain ⟨T, -, hT⟩ := rings F S
    exact ((hfin F T (number_field_top_fg F)).of_transport e he).subset fun Q hQ =>
      ⟨hQ.1, hQ.2.imp fun y hy => ⟨hT L K X Δ y hy.1, hy.2⟩⟩

end ArithmeticCore.PluriformRegularity
