/- Reading edition
Proves an auxiliary local step for reduction models through valuation estimates. It uses
the fact that shifting by base field scalars gives b(l·c − ξ) = max(b(c), b(ξ)) for
cofinitely many l.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

private theorem eventually_valuation_sub_eq_max {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : MeanValueAxioms L t) (b : NormalizedPlace L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.valuation_algebra_map_eq_one15 (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.valuation_algebra_map_le_one12 l)).trans_lt h

theorem valued_local_step_holds : ParametrizedPlacesOfBoundedFactor := by
  intro G hGBound hF L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.saturated_of_lift_base
  have := hB.infinite_base
  have ex : ∀ l : L, ∃ x, l ≠ 0 → M.Over x β ∧ x.val (M.par β) = algebraMap L Ω l * c := fun l => by
    by_cases hl : l = 0
    · exact ⟨(cl.liftExt Ω F).nonempty.some, fun h => absurd hl h⟩
    · obtain ⟨x, hx, -⟩ := (hGBound L Ω F t hB X b S M hM β).2.1 (algebraMap L Ω l * c) (by
        unfold GaussianRayAgreement.IsAdmissibleScale
        rwa [map_mul, b.valuation_algebra_map_eq_one15 hl, one_mul])
      exact ⟨x, fun _ => hx⟩
  choose P hP using ex
  refine ⟨P, hP, fun a ha => ?_⟩
  let goodElem : F → Prop := fun a => a ≠ 0 ∧ ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).order3 a = 0 ∧ b.1 ((P l).val a) = s
  have mk : ∀ a s, s ≠ 0 → (∀ᶠ l in Filter.cofinite, (P l).OrderAtLeast3 0 a ∧ b.1 ((P l).val a) = s) → goodElem a := by
    intro a s hs h
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨l, h1, h2⟩ := h.exists
      rw [((P l).val_eq_zero_iff cl h1).2 (Or.inl rfl), map_zero] at h2
      exact hs h2.symm
    exact ⟨ha, s, hs, h.mono fun l h =>
      ⟨((P l).val_ne_zero_iff2 cl ha h.1).1 fun h0 => hs (by simpa [h0] using h.2.symm),
      h.2⟩⟩
  have mul : ∀ a a', goodElem a → goodElem a' → goodElem (a * a') := by
    rintro a a' ⟨ha, s, hs, h⟩ ⟨ha', s', hs', h'⟩
    refine ⟨mul_ne_zero ha ha', s * s', mul_ne_zero hs hs', ?_⟩
    filter_upwards [h, h'] with l h h'
    rw [cl.existence3 _ _ _ _ _ ha ha', (P l).val_mul50 cl.existence3 cl.dualSpan cl.valZero cl.valMul (Or.inr h.1.ge)
      (Or.inr h'.1.ge), map_mul, h.1, h'.1, h.2, h'.2]
    exact ⟨rfl, rfl⟩
  have pow : ∀ a (n : ℤ), goodElem a → goodElem (a ^ n) := by
    rintro a n ⟨ha, s, hs, h⟩
    refine ⟨zpow_ne_zero _ ha, s ^ n, zpow_ne_zero _ hs, h.mono fun l h => ?_⟩
    rw [(P l).order_zpow2 cl.existence3 ha, (P l).val_zpow cl ha h.1, map_zpow₀, h.1, h.2]
    exact ⟨mul_zero _, rfl⟩
  have const : ∀ e : Ω, e ≠ 0 → goodElem (algebraMap Ω F e) := fun e he => mk _ (b.1 e) (by simpa using he)
    (.of_forall fun l => ⟨(P l).ordGe_zero_algebraMap cl.valZero e,
      by rw [(P l).valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul]⟩)
  have line : ∀ ξ, goodElem (M.par β - algebraMap Ω F ξ) := fun ξ => mk _ (max (b.1 c) (b.1 ξ)) (by simp [hc]) (by
    filter_upwards [eventually_valuation_sub_eq_max (G.degreeSub.mean L Ω t hB) b hc ξ, Filter.eventually_cofinite_ne 0] with l h hl
    have h1 := (hM.par β).1.1 _ (hP l hl).1
    have h2 := (P l).ordGe_zero_algebraMap cl.valZero ξ
    rw [(P l).val_sub18 cl h1 h2, (hP l hl).2, (P l).valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul]
    exact ⟨(P l).bounded_sub8 cl.existence3 cl.dualSpan h1 h2, h⟩)
  obtain ⟨e, k, m, u, he, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  rw [Algebra.smul_def]
  refine (mul _ _ (const e he) (mul _ _ (mul _ _ (pow _ _ (by simpa using line 0))
    (Finset.prod_induction _ goodElem mul (by simpa using const 1 one_ne_zero) fun ξ _ => pow _ _ (line ξ)))
    ⟨hu.ne_zero8, 1, one_ne_zero, ?_⟩)).2
  filter_upwards [Filter.eventually_cofinite_ne 0] with l hl
  exact (hu.1 _ (hP l hl).1).imp_right (ValuationNearOne.apply_eq_one_of_close_one _)

end ArithmeticCore.ValuedFunctionFields.LocalData
