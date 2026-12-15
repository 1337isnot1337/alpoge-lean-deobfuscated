/- Reading edition
Assembles coordinate, zero, norm and local hypotheses into the atlas finiteness input,
starting from a normalization hypothesis on a function.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem atlas_finiteness_input : AtlasFinitenessInput := by
  intro hC hCMul hCe hZero4 hNO hGEstimate hFAux5 hLocal31
  intro L Ω F _ _ _ _ _ _ b S V hb hV f hN
  have hf := hN.full
  have hCK : V.IsGoodCoordinate b f := hCMul L Ω F b S V hb hV f hf
  obtain ⟨l, hN'⟩ := hFAux5 L Ω F b S V hb hV f hN
  obtain ⟨hf', hEntries, -⟩ := hZero4 L Ω F b S V hb hV f l hf
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap L Ω l := ⟨_, rfl⟩
  have hcst : mapConstant Ω l = algebraMap Ω F u := by rw [hu]
  set g : F := (f - mapConstant Ω l)⁻¹ with hg
  have hVG : V.IsGoodCoordinate b g := hCMul L Ω F b S V hb hV g hf'
  have hbu : b u ≤ 1 := by
    rw [hu]
    exact hb.algebra_map_le_one l
  have hfNeZero2 : f ≠ 0 := fun h => hCK.mem_or_inv_mem3 0 (by simp [h])
  have hSubNe3 : f - algebraMap Ω F u ≠ 0 := fun h => hCK.mem_or_inv_mem3 u (sub_eq_zero.1 h)
  have hInvEq4 : g * (f - algebraMap Ω F u) = 1 := by rw [hg, hcst, inv_mul_cancel₀ hSubNe3]
  have hFixOutside2 : ∀ β, β ∉ S.nodeSupport2 → S.other4 β = β := by
    intro β hβ
    by_contra h
    apply hβ
    unfold NodalConfiguration.nodeSupport2
    rw [Set.Finite.mem_toFinset]
    exact h
  have hGlue : ∀ {h : F}, V.GluingAndGenusBound b h → ∀ β, V.IsRegular3 h β → V.Auxiliary3 Ω h β (S.other4 β) := by
    intro h hNh β hr
    by_cases hβ : β ∈ S.nodeSupport2
    · exact hNh.glue β hβ
    · rw [hFixOutside2 β hβ]
      exact branch_rel_refl V hr
  have hr1 : ∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → b (x.val f) ≤ 1 → x.OrderAtLeast3 0 g → 1 ≤ b (x.val g) := by
    intro x hx1 hx2 hx3
    have hfr : x.OrderAtLeast3 0 (f - algebraMap Ω F u) :=
      x.bounded_sub8 hC.existence3 hC.dualSpan hx1 (x.ordGe_zero_algebraMap hC.valZero u)
    have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
      apply x.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
      have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
        rw [map_sub]
        ring
      rw [e]
      exact x.sub_val_upperTail hC.valMul hx1
    have hProdOne3 : x.val g * (x.val f - u) = 1 := by
      rw [← hv1, ← x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hx3 hfr, hInvEq4,
        ← map_one (algebraMap Ω F), x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
    have hProdOne4 : b (x.val g) * b (x.val f - u) = 1 := by rw [← map_mul, hProdOne3, map_one]
    have hFourth2 : b (x.val f - u) ≤ 1 := b.map_sub_le hx2 hbu
    by_contra h
    rw [not_le] at h
    have h5 : b (x.val g) * b (x.val f - u) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hFourth2 (by positivity)) (by rwa [mul_one])
    rw [hProdOne4] at h5
    exact lt_irrefl _ h5
  have hR5 : ∀ x : Place5 Ω F, ¬(x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1) → x.OrderAtLeast3 0 g ∧ b (x.val g) < 1 := by
    intro x hx
    by_cases hx1 : x.OrderAtLeast3 0 f
    · have hx2 : 1 < b (x.val f) := not_le.1 (fun h => hx ⟨hx1, h⟩)
      have hvu : b (x.val f - u) = b (x.val f) := b.map_sub_eq_of_lt_left (lt_of_le_of_lt hbu hx2)
      have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
        apply x.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
        have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
          rw [map_sub]
          ring
        rw [e]
        exact x.sub_val_upperTail hC.valMul hx1
      have hSubNe5 : x.val f - u ≠ 0 := by
        intro h
        rw [h, map_zero] at hvu
        rw [← hvu] at hx2
        exact absurd hx2 (not_lt.2 zero_le_one)
      have hfr : x.OrderAtLeast3 0 (f - algebraMap Ω F u) :=
        x.bounded_sub8 hC.existence3 hC.dualSpan hx1 (x.ordGe_zero_algebraMap hC.valZero u)
      have hValZero4 : x.order3 (f - algebraMap Ω F u) = 0 := by
        rcases hfr with h | h
        · exact absurd h hSubNe3
        · by_contra hNonzero
          have h1 : x.OrderAtLeast3 1 (f - algebraMap Ω F u - algebraMap Ω F 0) := by
            rw [map_zero, sub_zero]
            right
            omega
          exact hSubNe5 (hv1 ▸ x.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul h1)
      have hgr : x.OrderAtLeast3 0 g := by
        right
        rw [hg, hcst, x.valuation_order_inv hC.existence3 hSubNe3, hValZero4]
        omega
      refine ⟨hgr, ?_⟩
      have hProdOne3 : x.val g * (x.val f - u) = 1 := by
        rw [← hv1, ← x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hgr hfr, hInvEq4,
          ← map_one (algebraMap Ω F), x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
      have hProdOne4 : b (x.val g) * b (x.val f) = 1 := by rw [← hvu, ← map_mul, hProdOne3, map_one]
      by_contra h
      rw [not_lt] at h
      have h5 : b (x.val f) ≤ b (x.val g) * b (x.val f) := le_mul_of_one_le_left (by positivity) h
      rw [hProdOne4] at h5
      exact absurd hx2 (not_lt.2 h5)
    · have hxLower := not_or.1 hx1
      have hneg : x.order3 f < 0 := by
        have h := hxLower.2
        omega
      have hValZero4 : x.order3 (f - algebraMap Ω F u) = x.order3 f := by
        have h1 : x.OrderAtLeast3 (x.order3 f) (f - algebraMap Ω F u) :=
          x.bounded_sub8 hC.existence3 hC.dualSpan (Or.inr le_rfl) (x.bounded_mono232 hneg.le (x.ordGe_zero_algebraMap hC.valZero u))
        rcases h1 with h | h
        · exact absurd h hSubNe3
        · refine le_antisymm ?_ h
          by_contra hlt
          rw [not_le] at hlt
          have h2 : x.OrderAtLeast3 (x.order3 f + 1) ((f - algebraMap Ω F u) + algebraMap Ω F u) :=
            hC.dualSpan Ω F x _ _ _ (Or.inr (by omega)) (x.bounded_mono232 (by omega) (x.ordGe_zero_algebraMap hC.valZero u))
          rw [sub_add_cancel] at h2
          rcases h2 with h2 | h2
          · exact hfNeZero2 h2
          · omega
      have hgp : 1 ≤ x.order3 g := by
        rw [hg, hcst, x.valuation_order_inv hC.existence3 hSubNe3, hValZero4]
        omega
      refine ⟨Or.inr (by omega), ?_⟩
      have hWitness : x.val g = 0 := x.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
        (by rw [map_zero, sub_zero]; exact Or.inr hgp)
      rw [hWitness, map_zero]
      exact zero_lt_one
  haveI : Nonempty S.ComponentPlace := by
    obtain ⟨i⟩ := S.pos
    haveI := hC.liftExt L (S.K i)
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place5 L (S.K i)))
    exact ⟨⟨i, P⟩⟩
  obtain ⟨sp, hSpecialization13⟩ : ∃ sp : Place5 Ω F → S.ComponentPlace, ∀ x, sp x = if x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1 then
      Classical.epsilon (fun β => V.Compatibility2 b f β x) else Classical.epsilon (fun β => V.Compatibility2 b g β x) :=
    ⟨_, fun _ => rfl⟩
  have hCenterEq := hCe L Ω F b S V hb hV f hf
  have hCenterComap2 := hCe L Ω F b S V hb hV g hf'
  have hOrderAux8 : ∀ x, x.OrderAtLeast3 0 f → b (x.val f) ≤ 1 → V.Compatibility2 b f (sp x) x := by
    intro x h1 h2
    rw [hSpecialization13, if_pos ⟨h1, h2⟩]
    exact Classical.epsilon_spec (hCenterEq.1 x h1 h2)
  have hComplement4 : ∀ x, ¬(x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1) → V.Compatibility2 b g (sp x) x := by
    intro x h
    rw [hSpecialization13, if_neg h]
    obtain ⟨h1, h2⟩ := hR5 x h
    exact Classical.epsilon_spec (hCenterComap2.1 x h1 h2.le)
  have hEvalZero3 : ∀ γ x, ¬(x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1) → V.Compatibility2 b g γ x → V.ev γ g = 0 := by
    intro γ x hx hc
    have h1 := hc.2.2 g hVG.self
    have h2 : b (x.val g - algebraMap L Ω 0) < 1 := by
      rw [map_zero, sub_zero]
      exact (hR5 x hx).2
    exact hb.eq_of_sub_algebra_map_lt_one h1 h2
  obtain ⟨-, -, hNoF⟩ := hNO L Ω F b S V hb hV f hN
  obtain ⟨-, -, hNoG⟩ := hNO L Ω F b S V hb hV g hN'
  have hA1 : ∀ β, V.IsRegular3 f β → ∀ x, (sp x = β ∨ sp x = S.other4 β) ↔ V.Compatibility2 b f β x := by
    intro β hr x
    constructor
    · intro hs
      by_cases hx : x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1
      · have hc := hOrderAux8 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hCK.iff_of_mem _ _ x hc).2 (branch_rel_symm (hGlue hN β hr))
      · exfalso
        have hc := hComplement4 x hx
        have hLogEq : V.IsRegular3 f (sp x) := by
          rcases hs with h | h
          · rw [h]
            exact hr
          · rw [h]
            exact (hGlue hN β hr).2.1
        exact ((hEntries (sp x)).2.2 ⟨hc.1, hEvalZero3 _ x hx hc⟩) hLogEq
    · intro hc
      have hx1 : x.OrderAtLeast3 0 f := hc.2.1
      have hx2 : b (x.val f) ≤ 1 := hb.le_one_of_sub_algebra_map_lt_one (hc.2.2 f hCK.self)
      exact (hNoF β (sp x) hr).1 ((hCK.iff_of_mem β (sp x) x hc).1 (hOrderAux8 x hx1 hx2))
  have hA2 : ∀ β, ¬V.IsRegular3 f β → ∀ x, (sp x = β ∨ sp x = S.other4 β) ↔ V.Compatibility2 b g β x := by
    intro β hr x
    have hr' : V.IsRegular3 g β := ((hEntries β).2.1 hr).1
    have hEval86 : V.ev β g = 0 := ((hEntries β).2.1 hr).2
    constructor
    · intro hs
      by_cases hx : x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1
      · exfalso
        have hc := hOrderAux8 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hr hc.1
        · rw [h] at hc
          have h2 := (hGlue hN _ hc.1).2.1
          rw [S.mapEq] at h2
          exact hr h2
      · have hc := hComplement4 x hx
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hVG.iff_of_mem _ _ x hc).2 (branch_rel_symm (hGlue hN' β hr'))
    · intro hc
      have hx : ¬(x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1) := by
        rintro ⟨h1, h2⟩
        have h3 := hr1 x h1 h2 hc.2.1
        have h4 := hc.2.2 g hVG.self
        rw [hEval86, map_zero, sub_zero] at h4
        exact absurd h3 (not_le.2 h4)
      exact (hNoG β (sp x) hr').1 ((hVG.iff_of_mem β (sp x) x hc).1 (hComplement4 x hx))
  have hEBound : ∀ β, V.IsRegular3 f β → (fun x => sp x = β ∨ sp x = S.other4 β) = V.Compatibility2 b f β :=
    fun β hr => funext fun x => propext (hA1 β hr x)
  have hTwoLeE : ∀ β, ¬V.IsRegular3 f β → (fun x => sp x = β ∨ sp x = S.other4 β) = V.Compatibility2 b g β :=
    fun β hr => funext fun x => propext (hA2 β hr x)
  refine ⟨sp, fun β => ?_, fun β hβ x => hA1 β (hN.glue β hβ).1 x, fun w hw => ?_⟩
  · by_cases hr : V.IsRegular3 f β
    · rw [hEBound β hr]
      exact hGEstimate L Ω F b S V hb hV f β hN hr
    · rw [hTwoLeE β hr]
      exact hGEstimate L Ω F b S V hb hV g β hN' ((hEntries β).2.1 hr).1
  · by_cases hwf : w f ≤ 1
    · obtain ⟨β, hr, -, hloc⟩ := hLocal31 L Ω F b S V hb hV f w hN hw hwf
      exact ⟨β, by rw [hEBound β hr]; exact hloc⟩
    · have hwu : w (algebraMap Ω F u) ≤ 1 := by
        rw [hw]
        exact hbu
      have hWFGt : 1 < w f := not_le.1 hwf
      have hGauge : w g < 1 := by
        rw [hg, hcst, map_inv₀, w.map_sub_eq_of_lt_left (lt_of_le_of_lt hwu hWFGt)]
        exact inv_lt_one_of_one_lt₀ hWFGt
      obtain ⟨β, hr, hEval86, hloc⟩ := hLocal31 L Ω F b S V hb hV g w hN' hw hGauge.le
      have hnr : ¬V.IsRegular3 f β := (hEntries β).2.2 ⟨hr, hEval86 hGauge⟩
      exact ⟨β, by rw [hTwoLeE β hnr]; exact hloc⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
