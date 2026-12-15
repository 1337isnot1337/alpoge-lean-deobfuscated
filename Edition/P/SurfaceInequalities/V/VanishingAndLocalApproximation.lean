/- Reading edition
Shows spans of sections bounded by divisors are finite dimensional and uses this to prove
a vanishing statement and strict approximation of compatible local data by global
sections.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace vanishing_and_local_approximation

variable {L : Type} [Field L]

theorem finite_span_of_divisor_sections {S : NodalConfiguration L} (hC : FunctionFieldInputs) (E : ∀ i, Divisor2 L (S.K i))
    (A : Set (∀ i, S.K i)) (hA : ∀ q ∈ A, ∀ i, q i ∈ riemannRochSpace2 L (E i)) :
    Module.Finite L (Submodule.span L A) := by
  have : ∀ i, FiniteDimensional L (riemannRochSpace2 L (E i)) := fun i => hC.finiteDim L (S.K i) (E i)
  let f : (∀ i, riemannRochSpace2 L (E i)) →ₗ[L] (∀ i, S.K i) :=
    LinearMap.pi fun i => (riemannRochSpace2 L (E i)).subtype ∘ₗ LinearMap.proj i
  have hle : Submodule.span L A ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro q hq
    exact ⟨fun i => ⟨q i, hA q hq i⟩, by ext i; rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end vanishing_and_local_approximation

theorem vanishing_and_local_approximation : RightInvertibleReduction := by
  intro k hConstruction hAux2 hScoreBound hMul L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hLocalBound
  obtain ⟨-, hAuxSecond, hAuxThird, hRed, -, -⟩ := hAux2 L Ω F t ht X b S M hM G hG
  have hK : M.toReductionData5.GaloisBasis b.1 := k.underlying_model_of_model ht hM
  have hC := k.saturated_of_lift_base
  have hMod : IsAdaptedModel X b.1 M := k.frame_property_of_model ht X hM
  have hV := hM.toIsReductionModel
  have hNormAttained : ∀ i, ∃ c : Ω, b.1 c = componentGeneratorSize M G i := by
    intro i
    have := hC.liftExt L (S.K i)
    obtain ⟨P⟩ := Infinite.nonempty (Place5 L (S.K i))
    obtain ⟨c, hc⟩ := hMod.group i (G ⟨i, P⟩)
    exact ⟨c, by rw [← hc]; exact ((hAuxSecond ⟨i, P⟩).2.2.1).symm⟩
  choose s hs using hNormAttained
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => hAuxThird i (by rw [← hs i, h0, map_zero])
  obtain ⟨sF, hsF⟩ : ∃ sF : S.ι → F, ∀ i, sF i = algebraMap Ω F (s i) := ⟨_, fun _ => rfl⟩
  have hsFNe : ∀ i, sF i ≠ 0 := fun i => by rw [hsF]; exact (map_ne_zero _).mpr (hs0 i)
  have hvs : ∀ i, M.v i (sF i) = componentGeneratorSize M G i := fun i => by rw [hsF, hV.ext, hs]
  have hValMulInv : ∀ i (f : F), M.v i (f * (sF i)⁻¹) = M.v i f / componentGeneratorSize M G i := fun i f => by
    rw [map_mul, map_inv₀, hvs, div_eq_mul_inv]
  have hSmulEq : ∀ i (f : F), (s i)⁻¹ • f = f * (sF i)⁻¹ := fun i f => by
    rw [Algebra.smul_def, map_inv₀, ← hsF, mul_comm]
  have hVEq : ∀ β γ : S.ComponentPlace, (γ = β ∨ γ = S.other4 β) → M.v β.1 (G γ) = componentGeneratorSize M G β.1 := by
    rintro β γ (rfl | rfl)
    · exact ((hAuxSecond _).2.2.1).symm
    · have h := (hAuxSecond (S.other4 β)).2.2.2
      rw [S.mapEq] at h
      exact h.symm
  have hNegVEq : ∀ β γ : S.ComponentPlace, (γ = β ∨ γ = S.other4 β) → componentDivisor M G β.1 β.2 = -M.normalizedReductionOrder Ω β (G γ) := by
    rintro β γ (rfl | rfl)
    · exact (hAuxSecond _).1
    · have h := (hAuxSecond (S.other4 β)).2.1
      rw [S.mapEq] at h
      exact h
  have hu : ∀ β γ : S.ComponentPlace, (γ = β ∨ γ = S.other4 β) → M.v β.1 (G γ * (sF β.1)⁻¹) = 1 := by
    intro β γ hγ
    rw [map_mul, map_inv₀, hVEq β γ hγ, hvs, mul_inv_cancel₀ (hAuxThird _)]
  have hRedNe : ∀ i (f : F), M.v i f = 1 → M.red i f ≠ 0 := fun i f hf h0 => by
    have := (hV.regularMem i f hf.le).mp h0
    rw [hf] at this
    exact lt_irrefl _ this
  have hConjCases : ∀ β γ : S.ComponentPlace, (γ = β ∨ γ = S.other4 β) →
      β.2.order3 (M.red β.1 (G γ * (sF β.1)⁻¹)) = -componentDivisor M G β.1 β.2 := by
    intro β γ hγ
    have h1 : M.v β.1 ((s β.1)⁻¹ • G γ) = 1 := by rw [hSmulEq]; exact hu β γ hγ
    rw [hNegVEq β γ hγ, neg_neg, hK.reduceUnit β (G γ) _ h1, hSmulEq]
  have hBoundedRedTail : ∀ i (f : F), (∀ P, M.v i (f / G ⟨i, P⟩) ≤ 1 ∧ P.OrderAtLeast3 0 (M.red i (f / G ⟨i, P⟩))) →
      M.v i (f * (sF i)⁻¹) ≤ 1 ∧ M.red i (f * (sF i)⁻¹) ∈ riemannRochSpace2 L (componentDivisor M G i) := by
    intro i f hf
    have e : ∀ P, f * (sF i)⁻¹ = f / G ⟨i, P⟩ * (G ⟨i, P⟩ * (sF i)⁻¹) := fun P => by
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hG.ne _)]
    have := hC.liftExt L (S.K i)
    obtain ⟨P0⟩ := Infinite.nonempty (Place5 L (S.K i))
    refine ⟨?_, (hC.spaceMono L (S.K i) _ _).mpr fun P => ?_⟩
    · rw [e P0, map_mul, hu ⟨i, P0⟩ _ (Or.inl rfl), mul_one]
      exact (hf P0).1
    · rw [e P, hV.addLe i _ _ (hf P).1 (hu ⟨i, P⟩ _ (Or.inl rfl)).le]
      have h2 : P.OrderAtLeast3 (-componentDivisor M G i P) (M.red i (G ⟨i, P⟩ * (sF i)⁻¹)) :=
        Or.inr (hConjCases ⟨i, P⟩ _ (Or.inl rfl)).ge
      have := P.bounded_mul67 hC.existence3 (hf P).2 h2
      rwa [zero_add] at this
  have hMemOfLe : ∀ q ∈ riemannRochSpace2 Ω (negativeWeightDivisor M G), (∀ i, M.v i (q * (sF i)⁻¹) ≤ 1) → q ∈ integralSections M G := by
    intro q hq hWitness
    refine (hRed q).mpr ⟨hq, ?_⟩
    unfold normalizedSectionSize
    refine Finset.sup_le fun i _ => ?_
    rw [← hValMulInv]
    exact hWitness i
  let : LinearOrder S.ComponentPlace := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨σ, hσ, hSigmaProp⟩ : ∃ σ : S.ComponentPlace → S.ComponentPlace, (∀ β, σ β = β ∨ σ β = S.other4 β) ∧
      ∀ β, σ (S.other4 β) = σ β :=
    ⟨fun β => min β (S.other4 β), fun β => min_choice _ _, fun β => by
      show min (S.other4 β) (S.other4 (S.other4 β)) = min β (S.other4 β)
      rw [S.mapEq, min_comm]⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ β : S.ComponentPlace, S.K β.1, ∀ β, γ' β = M.red β.1 (sF β.1 / G (σ β)) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : ∀ β : S.ComponentPlace, M.v β.1 (sF β.1 / G (σ β)) = 1 := fun β => by
    rw [map_div₀, hvs, hVEq β _ (hσ β), div_self (hAuxThird _)]
  have hScaledIntegral : ∀ β : S.ComponentPlace, ∀ f : F, M.v β.1 (f * (sF β.1)⁻¹) ≤ 1 →
      M.red β.1 (f * (sF β.1)⁻¹) * γ' β = M.red β.1 (f / G (σ β)) := by
    intro β f hf
    rw [hγ', ← hV.addLe β.1 _ _ hf (hv1 β).le]
    congr 1
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hsFNe _)]
  have hGammaSpec : ∀ β, γ' β ≠ 0 ∧ β.2.order3 (γ' β) = componentDivisor M G β.1 β.2 := by
    intro β
    have e : sF β.1 / G (σ β) = (G (σ β) * (sF β.1)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have h1 := hu β (σ β) (hσ β)
    have hn := hRedNe _ _ h1
    rw [hγ', e, hK.inv β.1 _ h1]
    exact ⟨inv_ne_zero hn, by rw [β.2.valuation_order_inv hC.existence3 hn, hConjCases β _ (hσ β), neg_neg]⟩
  have hgl : ∀ f : S.ι → F, (∀ i, M.v i (f i * (sF i)⁻¹) ≤ 1 ∧
        M.red i (f i * (sF i)⁻¹) ∈ riemannRochSpace2 L (componentDivisor M G i)) →
      (∀ β ∈ S.nodeSupport2, M.ev β (f β.1 / G (σ β)) = M.ev (S.other4 β) (f (S.other4 β).1 / G (σ β))) →
      (fun i => M.red i (f i * (sF i)⁻¹)) ∈ S.Auxiliary3 1 (componentDivisor M G) γ' := by
    intro f hf hSpec86
    refine ⟨fun i => (hf i).2, fun β hβ => ?_⟩
    show β.2.val (M.red β.1 (f β.1 * (sF β.1)⁻¹) * γ' β) =
      1 * (S.other4 β).2.val (M.red (S.other4 β).1 (f (S.other4 β).1 * (sF (S.other4 β).1)⁻¹) * γ' (S.other4 β))
    rw [hScaledIntegral β _ (hf β.1).1, hScaledIntegral (S.other4 β) _ (hf _).1, hSigmaProp, one_mul]
    exact hSpec86 β hβ
  obtain ⟨U, hU⟩ : ∃ U : Submodule L (∀ i, S.K i), U = Submodule.span L (S.Auxiliary3 1 (componentDivisor M G) γ') :=
    ⟨_, rfl⟩
  have hModuleFinite : Module.Finite L U := by
    rw [hU]
    exact vanishing_and_local_approximation.finite_span_of_divisor_sections hC (componentDivisor M G) _ fun q hq => hq.1
  have hFiniteDim : FiniteDimensional Ω (riemannRochSpace2 Ω (negativeWeightDivisor M G)) := hC.finiteDim Ω F _
  have hfin : FiniteDimensional Ω (riemannRochSpace2 Ω (X.K - negativeWeightDivisor M G)) := hC.finiteDim Ω F _
  have hFormBound := k.form.glueing L S 1 (componentDivisor M G) γ' T (one_mul 1) (fun β _ => hGammaSpec β) hLocalBound.1 hLocalBound.2.1
    hLocalBound.2.2
  rw [← hU] at hFormBound
  have hSpaceRed : ∀ q ∈ riemannRochSpace2 Ω (negativeWeightDivisor M G), (∀ i, M.v i (q * (fun i => (sF i)⁻¹) i) ≤ 1) →
      (fun i => M.red i (q * (fun i => (sF i)⁻¹) i)) ∈ U := by
    intro q hq hWitness
    have hms := hMemOfLe q hq hWitness
    have hQuotMem : ∀ β, q / G β ∈ M.CoordPolynomial β := hms
    rw [hU]
    refine Submodule.subset_span (hgl (fun _ => q) (fun i => hBoundedRedTail i q fun P =>
      ⟨(hQuotMem ⟨i, P⟩).2.1, (hMod.value ⟨i, P⟩ _ (hQuotMem ⟨i, P⟩)).1⟩) fun β hβ => ?_)
    have hO : q / G (σ β) ∈ M.CoordPolynomial β := by
      rcases hσ β with e | e <;> rw [e]
      · exact hQuotMem β
      · rw [← M.local_ring_swap_eq]
        exact hQuotMem _
    exact hMod.node_values_agree (fun c hc => b.valuation_algebra_map_eq_one15 hc) hO
  have hsne : (fun i => (sF i)⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := S.pos
    exact inv_ne_zero (hsFNe i) (congrFun h0 i)
  have hR := k.form.reduce L Ω F t ht X b S M hM (fun i => (sF i)⁻¹) (riemannRochSpace2 Ω (negativeWeightDivisor M G)) U hsne
    inferInstance hModuleFinite hSpaceRed
  have hSpaceProp := hC.degreeMul Ω F X (negativeWeightDivisor M G)
  have hScoreFirst := (hScoreBound L Ω F t ht X b S M hM G hG).1
  have hd := k.model.degree L Ω F t ht X b S M hM
  have hsum : ∑ i, (2 * (componentDivisor M G i).indexWeight - S.d i) =
      2 * (negativeWeightDivisor M G).indexWeight - (2 * (genus2 Ω F : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, hScoreFirst]
    rfl
  rw [hsum] at hFormBound
  have h1 := hR.1
  have hK0 : finrank Ω (riemannRochSpace2 Ω (X.K - negativeWeightDivisor M G)) = 0 := by omega
  have hUW : finrank L U ≤ finrank Ω (riemannRochSpace2 Ω (negativeWeightDivisor M G)) := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hK0, fun h hh hSpec86 => ?_⟩
  have hScaledRed : ∀ i, M.v i (h i * (sF i)⁻¹) ≤ 1 ∧ M.red i (h i * (sF i)⁻¹) ∈ riemannRochSpace2 L (componentDivisor M G i) :=
    fun i => hBoundedRedTail i (h i) fun P =>
      (((hConstruction L Ω F t ht X b S M hM).2 ⟨i, P⟩).1 (h i / G ⟨i, P⟩)).mp (hh ⟨i, P⟩)
  have hy : (fun i => M.red i (h i * (sF i)⁻¹)) ∈ U := by
    rw [hU]
    refine Submodule.subset_span (hgl h hScaledRed fun β hβ => ?_)
    rcases hσ β with e | e <;> rw [e]
    · exact hSpec86 β hβ
    · have := hSpec86 (S.other4 β) (S.swap_mem_branches_iff.mpr hβ)
      rw [S.mapEq] at this
      exact this.symm
  obtain ⟨q, hqW, hq⟩ := hR.2 hUW _ hy
  have hq' : ∀ i, M.v i (q * (sF i)⁻¹) ≤ 1 ∧ M.red i (q * (sF i)⁻¹) = M.red i (h i * (sF i)⁻¹) :=
    hq
  refine ⟨q, hMemOfLe q hqW fun i => (hq' i).1, fun i => ?_⟩
  have hr : M.red i ((q - h i) * (sF i)⁻¹) = 0 := by
    rw [sub_mul, hV.red_sub (hq' i).1 (hScaledRed i).1, (hq' i).2, sub_self]
  have hle : M.v i ((q - h i) * (sF i)⁻¹) ≤ 1 := by
    rw [sub_mul]
    exact Valuation.map_sub_le _ (hq' i).1 (hScaledRed i).1
  have hlt := (hV.regularMem i _ hle).mp hr
  rw [hValMulInv] at hlt
  exact (div_lt_one (pos_iff_ne_zero.mpr (hAuxThird i))).mp hlt

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
