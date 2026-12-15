/- Reading edition
Constructs coefficientwise maps of Laurent series, proves descent for coefficients in the
image field, and computes how normalized evaluations change with the uniformizer.
-/

import P.Arithmetic.P.PlaceEvaluationAndAlgebraLifts

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V WithZero
open scoped LaurentSeries

namespace LaurentCoefficientDescent

theorem algebra_map_eq_C {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

section
variable {E K : Type} [Field E] [Field K] (σ : E →+* K)

theorem exists_compatible_morphism : ∃ ρ : E⸨X⸩ →+* K⸨X⸩, ∀ f n, (ρ f).coeff n = σ (f.coeff n) :=
  ⟨{ toFun f := f.map σ
     map_one' := HahnSeries.map_one σ.toMonoidWithZeroHom
     map_mul' _ _ := HahnSeries.map_mul σ.toNonUnitalRingHom
     map_zero' := HahnSeries.map_zero σ.toZeroHom
     map_add' _ _ := HahnSeries.map_add σ.toAddMonoidHom }, fun _ _ => rfl⟩

theorem order_eq_of_coeff_map {f : E⸨X⸩} {g : K⸨X⸩} (h : ∀ n, g.coeff n = σ (f.coeff n)) : f.order = g.order := by
  by_cases hfNeZero3 : f = 0
  · have : g = 0 := by ext n; simp [h, hfNeZero3]
    simp [hfNeZero3, this]
  have p : g.coeff f.order ≠ 0 := by rw [h, map_ne_zero]; exact mt HahnSeries.coeff_order_eq_zero.1 hfNeZero3
  have hgNeZero : g ≠ 0 := fun e => p (by simp [e])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (HahnSeries.order_le_of_coeff_ne_zero p)
  rw [← map_ne_zero σ, ← h]
  exact mt HahnSeries.coeff_order_eq_zero.1 hgNeZero

theorem exists_preimage_coeffs {g : K⸨X⸩} (h : ∀ n, g.coeff n ∈ σ.fieldRange) : ∃ f : E⸨X⸩, ∀ n, σ (f.coeff n) = g.coeff n := by
  choose c hc using h
  refine ⟨⟨c, g.isPWO_support.mono fun n m e => m (σ.injective ?_)⟩, hc⟩
  exact (hc n).trans (e.trans (map_zero σ).symm)

end

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L]

theorem ev_ne_zero_and_zpow_of_val_one (P : Place2 K L) {w : L} (h : P.1 w = 1) (n : ℤ) : P.ev w ≠ 0 ∧ P.ev (w ^ n) = P.ev w ^ n := by
  have hwNeZero : w ≠ 0 := fun e => by simp [e] at h
  have e0 : P.ev w ≠ 0 := fun e => ((P.ev_eq_zero_iff_lt_one h.le).1 e).ne h
  have s : ∀ n : ℤ, P.ev (w ^ (n + 1)) = P.ev (w ^ n) * P.ev w := fun n => by
    rw [zpow_add_one₀ hwNeZero, P.ev_mul (by simp [h]) h.le]
  refine ⟨e0, ?_⟩
  induction n using Int.induction_on with
  | zero => exact P.ev_eq_of_residue (by simp)
  | succ n ih => rw [s, ih, zpow_add_one₀ e0]
  | pred n ih =>
    refine mul_right_cancel₀ e0 ?_
    rw [← s, ← zpow_add_one₀ e0, sub_add_cancel, ih]

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem abs_le_exp_neg_order (P : Place2 K L) (w : L) : P.1 w ≤ exp (-P.ord2 w) := by
  by_cases e : P.1 w = 0
  · simp [e]
  · rw [Place2.ord2, neg_neg, exp_log e]

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem val_eq_exp_neg_one_of_order_one (P : Place2 K L) {w : L} (h : P.ord2 w = 1) : P.1 w = exp (-1 : ℤ) := by
  have e : P.1 w ≠ 0 := fun e => by simp [Place2.ord2, e] at h
  rw [← h, Place2.ord2, neg_neg, exp_log e]

theorem ev_mul_pow_order (P : Place2 K L) {τ t : L} (hτ : P.ord2 τ = 1) (ht : P.ord2 t = 1) (w : L) : P.ev (τ / t) ≠ 0 ∧
    P.ev (w * t ^ (-P.ord2 w)) = P.ev (τ / t) ^ P.ord2 w * P.ev (w / τ ^ P.ord2 w) := by
  have u : P.1 (τ / t) = 1 := by rw [map_div₀, val_eq_exp_neg_one_of_order_one P hτ, val_eq_exp_neg_one_of_order_one P ht, div_self exp_ne_zero]
  have hTauNeZero : τ ≠ 0 := fun e => by simp [e] at u
  refine ⟨(ev_ne_zero_and_zpow_of_val_one P u 0).1, ?_⟩
  rw [← (ev_ne_zero_and_zpow_of_val_one P u _).2, ← P.ev_mul (by rw [map_zpow₀, u, one_zpow])]
  · congr 1
    have := zpow_ne_zero (P.ord2 w) hTauNeZero
    rw [div_zpow, zpow_neg]
    field_simp
  · rw [map_div₀, map_zpow₀, val_eq_exp_neg_one_of_order_one P hτ, ← exp_zsmul]
    exact div_le_one_of_le₀ (by simpa using abs_le_exp_neg_order P w) zero_le

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem coeff_sum2 {A : Type} (J : L →ₐ[K] K⸨X⸩) (w : A → L) (c : A → K) (s : Finset A) (n : ℤ) :
    (J (∑ a ∈ s, c a • w a)).coeff n = ∑ a ∈ s, c a * (J (w a)).coeff n := by
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, map_mul, J.commutes, algebra_map_eq_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rfl

end LaurentCoefficientDescent
open LaurentCoefficientDescent SinglePolePointSeparation

theorem coefficient_comparison_of_base_change (h : WithPointBounds) : CurveHeightHypotheses.twistedDiskExistence := by
  intro K L _ _ _ _ _ _ F _ _ _ _ A ψ g m x y τ t z R ap ht
  classical
  have ne : ∀ j, y j ≠ x := fun j e => ap.1 ⟨j, e⟩
  obtain ⟨s, hs⟩ := R.finite.out
  obtain ⟨J, hJMem⟩ := (h.hLaw2 K L x t).1.1 ht
  have X := (h.hLaw2 K L x t).2 J hJMem
  choose S hS using h.hExistsSet2 K L x t J hJMem
  have H : ∀ k : ℕ, ∃ c : A →₀ K, z k ∈ combinedStageValue (k • point2 x) → (c.sum fun a e => e • ψ a) = z k := fun k => by
    by_cases p : z k ∈ combinedStageValue (k • point2 x)
    · exact (Finsupp.mem_span_range_iff_exists_finsupp.1 (R.span k p)).imp fun _ e _ => e
    · exact ⟨0, fun q => (p q).elim⟩
  choose c hc using H
  refine ⟨(s.biUnion fun a => S (ψ a)) ∪ (Finset.Icc (2 * g) (4 * g)).biUnion fun k => (c k).support.image (c k),
    fun E _ _ σ χ v μ b hσ hχ hμ hb U => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_compatible_morphism (σ : E →+* K)
  obtain ⟨ι, hι⟩ := nonempty_lift_int (F := F) ((J : L →+* K⸨X⸩).comp ψ) ρ ρ.injective (fun a => by
      change J (ψ _) = _
      ext n
      rw [R.const, J.commutes, hρ, algebra_map_eq_C, algebra_map_eq_C]
      by_cases e : n = 0 <;> simp [e]) hs fun a p => by
    obtain ⟨f, e⟩ := exists_preimage_coeffs (σ : E →+* K) (g := J (ψ a)) fun n => Subfield.closure_le.2
      (fun r q => hσ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, p, q⟩)))) (hS (ψ a) n)
    exact ⟨f, by ext n; exact (hρ f n).trans (e n)⟩
  replace hι : ∀ a n, (J (ψ a)).coeff n = σ ((ι a).coeff n) := fun a n => by
    refine Eq.trans ?_ (hρ _ n); rw [hι]; rfl
  refine ⟨ι, fun e => (ev_mul_pow_order x R.param ht 0).1 (by rw [← hμ, e, map_zero]), fun a => ?_, fun k mk => ?_⟩
  · have o : (ι a).order = x.ord2 (ψ a) := (order_eq_of_coeff_map (σ : E →+* K) (hι a)).trans (hJMem.2 _)
    refine ⟨o.trans (R.lead a).1, σ.injective ?_⟩
    have := (X (ψ a)).2.1 _ (abs_le_exp_neg_order x (ψ a))
    rw [neg_neg, (ev_mul_pow_order x R.param ht _).2, hι, ← hμ] at this
    change σ _ = σ _
    rw [HahnSeries.leadingCoeff_eq, o, this, map_mul, map_zpow₀, σ.commutes, ← (R.lead a).2, (R.lead a).1]
  obtain ⟨hTraceBounds, hTopGram, hThreeTermRatio, hDerivFourthPow⟩ := U J hJMem k mk
  have H : ∀ a, ∃ e, σ e = c k a := fun a => by
    by_cases p : a ∈ (c k).support
    · exact hσ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_Icc.2 mk, Finset.mem_image_of_mem _ p⟩)))
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.1 p]⟩
  choose e he using H
  have q : ∀ n, (J (z k)).coeff n = σ ((∑ a ∈ (c k).support, e a • ι a).coeff n) := fun n => by
    rw [← hc k hTraceBounds, Finsupp.sum, LaurentCoefficientDescent.coeff_sum2, HahnSeries.coeff_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, map_mul, he, hι]
  have o : (∑ a ∈ (c k).support, e a • ι a).order = -(k : ℤ) := by
    rw [order_eq_of_coeff_map (σ : E →+* K) q]
    have z0 : J (z k) ≠ 0 := fun r => by simp [r] at hTopGram
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (hTopGram.trans_ne one_ne_zero)) (not_lt.1 fun l => ?_)
    exact z0 (HahnSeries.coeff_order_eq_zero.1 (((X (z k)).1 k).1 (by simpa using mem_riemann_roch_iff_valuation_le.1 hTraceBounds x) _ l))
  refine ⟨⟨(c k).support, e, fun a => by rw [Finsupp.mem_support_iff, ← he, map_ne_zero]⟩, _, rfl, o,
    σ.injective ?_, fun n => hb _ ?_, fun i => hb _ ?_⟩
  · change σ (∑ a ∈ (c k).support, e a • ι a).leadingCoeff = σ 1
    rw [HahnSeries.leadingCoeff_eq, o, ← q, hTopGram, map_one]
  · exact Set.mem_of_eq_of_mem (q n).symm (hThreeTermRatio n)
  · refine Set.mem_of_eq_of_mem ?_ (hDerivFourthPow i)
    change σ (∑ a ∈ (c k).support, e a * χ i a) = _
    rw [← hc k hTraceBounds, Finsupp.sum, (sum_smul_le_one_and_ev (y i) ψ (fun a => R.reg a _ (ne i)) _ _).2, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, he, hχ]

end ArithmeticCore.Pipeline.CurveHeightHypotheses
