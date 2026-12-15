/- Reading edition
Proves that the label symmetry of any imported Gaussian ray model is transitive, using the
closure toolkit applied to the underlying reduction model.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module
open scoped NNReal Classical

private theorem val_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : FunctionFieldInputs)
    (P : Place5 k F) : P.val 0 = 0 := (P.val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_order_ne_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place5 k F} {a : F} (h : P.order3 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_order_zero

theorem gaussian_model_transitive : GaussianModelTransitiveStep := by
  intro cl hK L Ω F _ _ _ _ _ b hb _ X S M hM s
  have hV := hM.toIsReductionModel
  have K := hK L Ω F b S M.toReductionData5 hb hV
  induction hn : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro ⟨i₁, hi₁⟩ hIndexMem
  by_contra hNonzero
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem s).1 hNonzero
  have side : ∀ x (β : S.ComponentPlace), M.Over x β → ((M.sp x).1 ∈ s ↔ β.1 ∈ s) := fun x β h => by
    rcases h with h | h <;> rw [h]
    exact ⟨fun h => by simpa only [S.mapEq] using hIndexMem _ h, hIndexMem β⟩
  obtain ⟨P₀⟩ := (cl.liftExt L (S.K i₀)).nonempty
  obtain ⟨P₁⟩ := (cl.liftExt L (S.K i₁)).nonempty
  obtain ⟨x₀, hx₀⟩ := hM.exists_gauss_norm_eq_weighted_coeff ⟨i₀, P₀⟩
  obtain ⟨y, hy⟩ := hM.exists_gauss_norm_eq_weighted_coeff ⟨i₁, P₁⟩
  have off : ∀ x (β : S.ComponentPlace), β.1 ∈ s → M.Over x β → x ≠ x₀ := fun x β hβ h e =>
    hi₀ ((side _ _ hx₀).1 (e ▸ (side _ _ h).2 hβ))
  have hp := y.order_uniformizer cl.valNeZero
  obtain ⟨a₀, h1, h2⟩ := cl.weightEnergy Ω F {y} x₀ (fun _ => y.uniformizer5) (fun _ => 2)
    (by simpa using (off y _ hi₁ hy).symm)
  replace h1 := h1 y (by simp)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [zero_sub, y.upperTail_iff_of_ne_zero (neg_ne_zero.2 (y.uniformizer_ne_zero4 cl.valNeZero)), y.order_neg10 cl.existence3] at h1
    omega
  have h3 : y.OrderAtLeast3 1 a₀ := by simpa using cl.dualSpan _ _ y 1 _ _ (y.bounded_mono232 (by norm_num) h1) (Or.inr hp.ge)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image s (fun i => M.v i a₀) s.toFinite ⟨i₁, hi₁⟩
  obtain ⟨c, hc⟩ := K.scale j a₀ ha₀
  have hTailSmul : ∀ (x : Place5 Ω F) m, x.OrderAtLeast3 m a₀ → x.OrderAtLeast3 m (c • a₀) := fun x m h => by
    simpa [Algebra.smul_def] using x.bounded_mul67 cl.existence3 (x.ordGe_zero_algebraMap cl.valZero c) h
  have int : ∀ i ∈ s, M.v i (c • a₀) ≤ 1 := fun i hi => by
    rw [← hc, K.smul, K.smul]
    exact mul_le_mul_right (hmax i hi) _
  have hO : ∀ β : S.ComponentPlace, β.1 ∈ s → c • a₀ ∈ M.CoordPolynomial β := fun β hβ => ⟨fun x hx => hTailSmul x 0 (by
    by_cases h : x = y
    · exact h ▸ y.bounded_mono232 (by norm_num) h3
    · exact h2 x (by simpa using h) (off x β hβ hx)), int _ hβ, int _ (hIndexMem β hβ)⟩
  have unit : ∀ β : S.ComponentPlace, β.1 ∈ s → ∀ x, M.Over x β → (M.v β.1 (c • a₀) = 1 ↔ b (x.val (c • a₀)) = 1) := by
    intro β hβ x hx
    obtain ⟨l, hl⟩ := cl.liftBound2 L _ (M.red β.1 (c • a₀)) fun P => (hM.value ⟨β.1, P⟩ _ (hO _ hβ)).1
    rw [hb.val_eq_one_iff_residue_ne_zero ((hM.value β _ (hO _ hβ)).2 x hx), hV.val_eq_one_iff_reduce_ne_zero (int _ hβ), hl,
      β.2.valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul]
    simp
  have hout : i₁ ∉ {i ∈ s | M.v i (c • a₀) = 1} := fun h => by
    have := (unit ⟨i₁, P₁⟩ hi₁ y hy).1 h.2
    rw [(y.val_eq_zero_iff cl (y.bounded_mono232 (by norm_num) (hTailSmul y 1 h3))).2 (hTailSmul y 1 h3)] at this
    simp at this
  refine hout (Set.eq_univ_iff_forall.1 (ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => hout (h hi₁)⟩
    s.toFinite) {i ∈ s | M.v i (c • a₀) = 1} rfl ⟨j, hj, hc⟩ fun β hβ => ⟨hIndexMem β hβ.1, ?_⟩) i₁)
  obtain ⟨x, hx⟩ := hM.exists_gauss_norm_eq_weighted_coeff β
  have hx' : M.Over x (S.other4 β) := hx.symm.imp id fun h => by rw [S.mapEq, h]
  exact (unit _ (hIndexMem β hβ.1) x hx').2 ((unit β hβ.1 x hx).1 hβ.2)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
