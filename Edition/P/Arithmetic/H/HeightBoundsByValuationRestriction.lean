/- Reading edition
Restricts a valuation ring to the base field in deriving a height bound for two families
equipped with approximation data.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

theorem height_bound_of_valuation_restriction (h : WithSizeCriterion) : ExistsGrowthSystem := by
  intro K L _ _ _ _ _ _ Φ Φ' d S S' hO U hU
  let W : ValuationSubring K := U.comap (algebraMap K L)
  have hDef : LiesOver3 W U := fun _ => Iff.rfl
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → ContainsRationals V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ ((hDef _).1 (by rw [map_ratCast]; exact hU q))
  have hW : ContainsRationals W := fun q => (hDef _).1 (by rw [map_ratCast]; exact hU q)
  obtain ⟨j, hj, η, γ, hGammaSpec, eη, up⟩ := h.upperEstimate K L Φ d S W U hW hDef
  obtain ⟨s, γ', sU, ⟨x₀, m₀, d₀⟩, low⟩ := h.lowerEstimate K L Φ' d S' U hU
  have le : ∀ V a a', S.IsAdmissibleLogWidth V a → S'.IsAdmissibleLogWidth V a' → (S.Le S' V ↔ V.valuation a ≤ V.valuation a') :=
    fun V a a' p p' => (h.sizeBound8 L V _ _ _ _ _ a Φ.pos S.hBNeZero4 p).2 _ _ _ _ _ a' Φ'.pos S'.hBNeZero4 p'
  have n' : γ' ≠ 0 := (low U hU sU).1.1
  have mem : ∀ V : ValuationSubring L, η / γ' ^ j ∈ V ↔ V.valuation η ≤ V.valuation γ' ^ j := fun V => by
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using n')) _)]
  rw [le U γ γ' hGammaSpec (low U hU sU).1, ← pow_le_pow_iff_left₀ zero_le zero_le hj.ne', ← eη, ← mem]
  refine h.localCriterion K L W hW U s _ hDef sU ⟨x₀, m₀, fun a => d₀ ?_⟩ (fun O o hValSub => ?_) fun V sV x m mv => ?_
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x₀
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
    exact d.map_algebraMap c
  · obtain ⟨a, haMem36, la⟩ := up O fun a _ => o a
    exact (mem O).2 (la.trans (pow_le_pow_left₀ zero_le
      ((le O a γ' haMem36 (low O (rat O fun a _ => o a) hValSub).1).1 (hO O o)) j))
  · have c : ∀ a ∈ W, algebraMap K L a ∈ V.V := fun a => (V.above a).2
    obtain ⟨a, haMem36, la⟩ := up V.V c
    obtain ⟨b, v, hVal, lb⟩ := h.exists_bound11 K L Φ d S V.V (rat _ c)
    obtain ⟨hDeriv, hDerivVal, -⟩ := h.derive K L W hW d (fun e => d₀ (by simp [e])) V x mv
    have := (V.V.valuation_le_one_iff _).2 (hDerivVal v)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hDeriv))] at this
    refine (mem _).2 (la.trans (pow_le_pow_left₀ zero_le ?_ j))
    exact ((h.sizeBound8 L _ _ _ _ _ _ a Φ.pos S.hBNeZero4 haMem36).1 b hVal).trans_le
      (lb.trans (this.trans ((low _ (rat _ c) sV).2 x m)))

end ArithmeticCore.Pipeline.Localization5
