/- Reading edition
Proves each branch of a filtered chart tree has a centre where the shifted coordinate has
nonzero order, using rescaled coordinates (x − e)/c and disk comparison lemmas.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : NodalConfiguration L} {V : ReductionData5 F S} {β : S.ComponentPlace} {x : F}

private def co (x : F) (e c : Ω) : F := (x - algebraMap Ω F e) / algebraMap Ω F c

private theorem coordinate_shift_eq_co (e a a' : Ω) : normalizedCoordinate2 x e (e + a' - a) = co x e (a' - a) := by
  have : e + a' - a - e = a' - a := by ring
  rw [normalizedCoordinate2, this, co]

private theorem rescaled_sub_const (e e' c : Ω) : co x e c - algebraMap Ω F ((e' - e) / c) = co x e' c := by
  simp only [co, map_div₀, map_sub]
  ring

private theorem rescaled_eq_smul (e c : Ω) : co x e c = c⁻¹ • (x - algebraMap Ω F e) := by
  rw [co, Algebra.smul_def, map_inv₀, div_eq_inv_mul]

private theorem val_rescaled (hV : IsReductionModel b V) (i : S.ι) (e c : Ω) :
    V.v i (co x e c) = V.v i (x - algebraMap Ω F e) / b c := by rw [co, map_div₀, hV.ext]

private theorem size {w : Valuation F ℝ≥0} {a c : Ω} (hc : 0 < b c) (h : IsGaussValuation2 b w (co x a c)) (e : Ω) :
    w (x - algebraMap Ω F e) = max (b c) (b (e - a)) := by
  have h1 := (h ((e - a) / c)).2
  rw [rescaled_sub_const, co, map_div₀, (h c).1, div_eq_iff hc.ne', max_mul, one_mul, map_div₀, div_mul_cancel₀ _ hc.ne'] at h1
  exact h1

private theorem vanishes_co_iff_dist_lt (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {e c : Ω} (hc : 0 < b c)
    (h : V.Vanishes β (co x e c)) (e' : Ω) : V.Vanishes β (co x e' c) ↔ b (e' - e) < b c := by
  rw [← div_lt_one₀ hc, ← map_div₀, ← vanishes_algebraMap_iff (β := β) hC hb hV, ← rescaled_sub_const e e']
  exact ⟨fun h2 => by simpa using vanishes_sub hC hV h h2, fun h2 => vanishes_sub hC hV h h2⟩

private theorem vanishes_rescaled_of_lt (hV : IsReductionModel b V) {e c : Ω} (h : V.v β.1 (x - algebraMap Ω F e) < b c) :
    V.Vanishes β (co x e c) :=
  vanishes_of_val_lt_one hV (by rw [val_rescaled hV]; exact (div_lt_one₀ (zero_le.trans_lt h)).2 h)

private theorem order_ne_zero_of_eq_radius (hV : IsReductionModel b V) (k : V.GaloisBasis b) {e c : Ω} (hc : 0 < b c) (h : V.Vanishes β (co x e c))
    (h1 : V.v β.1 (x - algebraMap Ω F e) = b c) : V.normalizedReductionOrder Ω β (x - algebraMap Ω F e) ≠ 0 := by
  have h2 : V.v β.1 (co x e c) = 1 := by rw [val_rescaled hV, h1, div_self hc.ne']
  have h3 := (β.2.upperTail_iff_of_ne_zero ((hV.val_eq_one_iff_reduce_ne_zero h2.le).1 h2)).1 h.2
  rw [rescaled_eq_smul] at h2 h3
  rw [k.reduceUnit β _ _ h2]
  omega

private theorem false_of_inverse_vanishing_in_disk (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {a e c c' : Ω} (hc : 0 < b c)
    (hx : x - algebraMap Ω F a ≠ 0) (h : V.Vanishes β (co x a c)⁻¹) (he : b (e - a) ≤ b c) (hc' : b c' = b c)
    (hr : V.v β.1 (co x e c') ≤ 1 ∧ V.IsRegular3 (co x e c') β) : False := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc1 : c' ≠ 0 := by rintro rfl; simp [← hc'] at hc
  have h1 := bounded_regular_add hC hV (bounded_regular_mul hC hV hr (const_integral_and_weighted (c := c' / c) hC hb hV (by simp [hc', hc.ne'])))
    (const_integral_and_weighted (c := (e - a) / c) hC hb hV (by rw [map_div₀]; exact (div_le_one₀ hc).2 he))
  have e1 : co x e c' * algebraMap Ω F (c' / c) + algebraMap Ω F ((e - a) / c) = co x a c := by
    have : algebraMap Ω F c' ≠ 0 := by simpa using hc1
    simp only [co, map_div₀, map_sub]
    field_simp
    ring
  rw [e1] at h1
  have h2 := vanishes_mul_integral hC hV h h1.1 h1.2
  rw [inv_mul_cancel₀ (show co x a c ≠ 0 from div_ne_zero hx (by simpa using hc0))] at h2
  exact not_vanishes_one hC hb hV h2

private theorem radius_lt_of_inverse_vanishing (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {a a₂ c₂ : Ω}
    (hx : x - algebraMap Ω F a₂ ≠ 0) (h : V.Vanishes β (co x a₂ c₂)⁻¹)
    (h1 : V.v β.1 (x - algebraMap Ω F a) < b (a₂ - a)) : b c₂ < b (a₂ - a) := by
  have h0 : 0 < b (a₂ - a) := zero_le.trans_lt h1
  have h2 := vanishes_rescaled_of_lt hV h1
  have h3 := bounded_regular_add hC hV ⟨h2.1, weighted_of_vanishes h2⟩ (const_integral_and_weighted (c := -((a₂ - a) / (a₂ - a))) hC hb hV (by simp [h0.ne']))
  rw [map_neg, ← sub_eq_add_neg, rescaled_sub_const] at h3
  have h4 := vanishes_mul_integral hC hV h h3.1 h3.2
  have e1 : (co x a₂ c₂)⁻¹ * co x a₂ (a₂ - a) = algebraMap Ω F (c₂ / (a₂ - a)) := by
    simp only [co, map_div₀, inv_div]
    rw [div_mul_div_cancel₀ hx]
  rwa [e1, vanishes_algebraMap_iff hC hb hV, map_div₀, div_lt_one₀ h0] at h4

end

theorem branch_centre_exists2 : BranchCentreStep := by
  intro hC hG hK hKAux hTRpow L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have ch := hKAux L Ω F b S V hb hV f hT.full
  have k := hK L Ω F b S V hb hV
  have tr := hTRpow L Ω F b S V hb hV X B f hT
  simp only [coordinate_shift_eq_co] at tr
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  choose π hπ hz using hT.vert
  have pos : ∀ ρ ∈ B.offDiag, 0 < b (ρ.2 - ρ.1) := fun ρ hρ => by
    simpa [pos_iff_ne_zero] using sub_ne_zero.2 (Finset.mem_offDiag.1 hρ).2.2.symm
  have hg : ∀ i, IsGaussValuation2 b (V.v i) (co X.x (π i).1 ((π i).2 - (π i).1)) := fun i => by
    have := k.parameterCondition i
    rwa [hz i] at this
  have sz := fun i => size (pos _ (hπ i)) (hg i)
  have mem : ∀ i, (π i).1 ∈ B := fun i => (Finset.mem_offDiag.1 (hπ i)).1
  have pair : ∀ a ∈ B, ∀ a' ∈ B, 0 < b (a' - a) → (a, a') ∈ B.offDiag := fun a ha a' ha' h =>
    Finset.mem_offDiag.2 ⟨ha, ha', by rintro (rfl : a = a'); simp at h⟩
  have hNotSmallExists : ∀ γ : S.ComponentPlace, ¬V.Vanishes γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹ → ∃ e,
      b (e - (π γ.1).1) ≤ b ((π γ.1).2 - (π γ.1).1) ∧ V.Vanishes γ (co X.x e ((π γ.1).2 - (π γ.1).1)) := fun γ h => by
    have h1 := ((hG L Ω F b hb _ _).2 (hg γ.1)).1
    have h2 := vanishes_sub_constantLift_eval hC hb hV ⟨h1.le, by_contra fun hh => h (vanishes_inv_of_not_weighted hC hV h1 hh)⟩
    have h0 : (π γ.1).2 - (π γ.1).1 ≠ 0 := by simpa [pos_iff_ne_zero] using pos _ (hπ γ.1)
    generalize V.ev γ _ = l at h2
    refine ⟨(π γ.1).1 + algebraMap L Ω l * ((π γ.1).2 - (π γ.1).1), ?_, ?_⟩
    · rw [add_sub_cancel_left, map_mul]
      exact mul_le_of_le_one_left zero_le (hb.algebra_map_le_one l)
    · rwa [← rescaled_sub_const (π γ.1).1, add_sub_cancel_left, mul_div_cancel_right₀ _ h0]
  by_cases h1 : ∃ y, V.Compatibility2 b f β y ∧ y.OrderAtLeast3 0 X.x ∧ y.val X.x ∈ B
  · obtain ⟨y, hy, hyx, hyUnique⟩ := h1
    refine ⟨y.val X.x, fun γ hγ => ?_, fun y' hy' hyx' hyB => by_contra fun hPairNe => ?_⟩
    · have hy2 := (ch.iff_of_mem β γ y hy).2 hγ
      rcases le_or_gt (b (y.val X.x - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · exact order_ne_zero_of_eq_radius hV k (pos _ (hπ _)) ((tr _ (hπ _) γ).2 y _ hy2 hyx rfl hyUnique h) (by rw [sz, max_eq_left h])
      · have h0 := zero_le.trans_lt h
        have h2 := (tr _ (pair _ (mem _) _ hyUnique h0) γ).2 y _ hy2 hyx rfl hyUnique le_rfl
        exact absurd ((vanishes_co_iff_dist_lt hC hb hV h0 (vanishes_rescaled_of_lt hV (by simpa [sz] using h)) _).1 h2) (lt_irrefl _)
    · have h0 : 0 < b (y'.val X.x - y.val X.x) := by simpa [pos_iff_ne_zero] using sub_ne_zero.2 hPairNe
      have h2 := (tr _ (pair _ hyUnique _ hyB h0) β).2
      exact absurd ((vanishes_co_iff_dist_lt hC hb hV h0 (h2 y _ hy hyx rfl hyUnique (by simp)) _).1 (h2 y' _ hy' hyx' rfl hyB le_rfl))
        (lt_irrefl _)
  suffices ∃ a : Ω, ∀ γ, V.Auxiliary3 Ω f β γ → V.normalizedReductionOrder Ω γ (X.x - algebraMap Ω F a) ≠ 0 from
    this.imp fun a h => ⟨h, fun y h2 h3 h4 => absurd ⟨y, h2, h3, h4⟩ h1⟩
  by_cases h2 : ∃ g, V.Auxiliary3 Ω f β g ∧ V.Vanishes g (co X.x (π g.1).1 ((π g.1).2 - (π g.1).1))⁻¹
  · obtain ⟨g, hg1, hg2⟩ := h2
    refine ⟨(π g.1).1, fun γ hγ => ?_⟩
    have hPairBound := branch_rel_trans (branch_rel_symm hγ) hg1
    have p1 := pos _ (hπ γ.1)
    by_cases h3 : V.Vanishes γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹
    · rcases le_or_gt (b ((π g.1).1 - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · have h4 : V.v γ.1 (co X.x (π g.1).1 ((π γ.1).2 - (π γ.1).1)) = 1 := by
          rw [val_rescaled hV, sz, max_eq_left h, div_self p1.ne']
        intro h5
        refine false_of_inverse_vanishing_in_disk hC hb hV p1 (hx _) h3 h rfl ⟨h4.le, Or.inr ?_⟩
        rw [rescaled_eq_smul] at h4 ⊢
        rw [← k.reduceUnit γ _ _ h4, h5]
      · have h0 := zero_le.trans_lt h
        have h4 : V.v γ.1 (X.x - algebraMap Ω F (π γ.1).1) < b ((π g.1).1 - (π γ.1).1) := by simpa [sz] using h
        have h5 := radius_lt_of_inverse_vanishing hC hb hV (hx _) (((tr _ (hπ g.1) g).1 γ (branch_rel_symm hPairBound)).1 hg2) h4
        have hLt18 := ((tr _ (pair _ (mem _) _ (mem _) h0) γ).1 g hPairBound).2 _ (by simp) (vanishes_rescaled_of_lt hV h4)
        exact absurd ((vanishes_co_iff_dist_lt hC hb hV h0 hLt18 _).1 (vanishes_rescaled_of_lt hV (by simpa [sz] using h5))) (lt_irrefl _)
    · obtain ⟨e, he, hWitness⟩ := hNotSmallExists γ h3
      have h4 := ((tr _ (hπ γ.1) γ).1 g hPairBound).2 e he hWitness
      have h5 := h4.1
      rw [val_rescaled hV, div_le_one₀ p1, sz, max_le_iff] at h5
      have hLt18 : b ((π g.1).1 - e) < b ((π γ.1).2 - (π γ.1).1) := by
        rcases h5.1.lt_or_eq with h | h
        · exact (vanishes_co_iff_dist_lt hC hb hV p1 h4 _).1 (vanishes_rescaled_of_lt hV (by simpa [sz] using h))
        · exact (false_of_inverse_vanishing_in_disk hC hb hV (pos _ (hπ g.1)) (hx _) hg2 (h ▸ h5.2) h.symm ⟨h4.1, weighted_of_vanishes h4⟩).elim
      refine order_ne_zero_of_eq_radius hV k p1 ((vanishes_co_iff_dist_lt hC hb hV p1 hWitness _).2 hLt18) ?_
      rw [sz, max_eq_left]
      simpa using b.map_add_le hLt18.le he
  · obtain ⟨e, he, hWitness⟩ := hNotSmallExists β fun h => h2 ⟨β, branch_rel_refl V hβ, h⟩
    refine ⟨e, fun γ hγ => ?_⟩
    obtain ⟨e', hEMem, hv'⟩ := hNotSmallExists γ fun h => h2 ⟨γ, hγ, h⟩
    have h3 := ((tr _ (hπ β.1) β).1 γ hγ).2 e he hWitness
    have h4 := (((tr _ (hπ γ.1) γ).1 β (branch_rel_symm hγ)).2 e' hEMem hv').1
    have h5 := h3.1
    rw [val_rescaled hV, div_le_one₀ (pos _ (hπ _))] at h4 h5
    refine order_ne_zero_of_eq_radius hV k (pos _ (hπ _)) h3 (le_antisymm h5 ?_)
    rw [sz] at h4 ⊢
    exact ((le_max_left _ _).trans h4).trans (le_max_left _ _)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
