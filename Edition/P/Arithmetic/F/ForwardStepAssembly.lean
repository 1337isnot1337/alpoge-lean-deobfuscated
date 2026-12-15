/- Reading edition
Collects monotonicity lemmas for iterated growth functions, bounds and relations,
restricts specialisation to a summand, and assembles component steps into the forward
step.
-/

module
public import P.Arithmetic.F.FieldForwardStepCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open StatementData NumberField Height MvPolynomial Module
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field

namespace ForwardStepAssembly

theorem iterate_growth_mono3 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have hIdLe : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le hIdLe k b)

theorem iterate_le_of_lift2 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (iterate_growth_mono3 hL.1 hi b).trans (hL.2 b)

theorem bounded_mono124 {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : Bounded2 e H) (he : e ≤ e') : Bounded2 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem exceptional_mono {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono124 hb he, hz⟩

theorem has_small_aux_polynomial_mono_degree {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : HasBoundedRelation e r t) (he : e ≤ e') : HasBoundedRelation e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem specialises_of_sum_elim_right {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises2 (Sum.elim c' x') (Sum.elim c x)) : Specialises2 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end ForwardStepAssembly

open ForwardStepAssembly in
theorem forward_step_of_components : ForwardStepAssembly2 := by
  intro hTU hDet hSize hPAux hTLeG hBalanced hFApplied hExtended hTB G G' hL hEstimates hPowLeT hFiniteFibre hPBound hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT hApprox hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', hXSpec, hCSpec, hSizeAux, hSp, hAuxSpec⟩ := hFiniteFibre g σ ν F ρ S x v c hcard hρ hS hT hApprox
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (exceptional_mono (hSize G hG hEstimates g σ ν F S X c' x' c x hSizeAux hSp hind)
      (iterate_le_of_lift2 hL (by norm_num) g))
  obtain ⟨v', hT', hv', hTorusMulJ⟩ := hTLeG G hG hEstimates hPowLeT g σ ν ρ S X c' x' hcard hρ hSizeAux hAuxSpec
    (hDet σ ν X.K F ρ x' x (specialises_of_sum_elim_right hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, shiftDerivation, x₀, e, hFG, hIotaX, hBaseSpec⟩ := hFApplied hTU hTB σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, hFamilySpec, hEntryMem, hrel⟩ :=
    hExtended G hG hEstimates hSR g σ ν S X c' x' v' hXSpec K₀ ι shiftDerivation x₀ e hcard hCSpec hSizeAux hv' hTorusMulJ hFG hIotaX hBaseSpec
  rcases hPAux G hG hEstimates hPBound g σ ν S X c' x' 𝒢 hSizeAux hFamilySpec F c x hSp with hE | ⟨z, hMem218, hNe82, hzx⟩
  · exact .inr (.inl (exceptional_mono hE (iterate_le_of_lift2 hL (by norm_num) g)))
  have hTransfer := hBalanced hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => hMem218 _ (hEntryMem s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast iterate_le_of_lift2 hL (by norm_num) g'
  refine .inr (.inr (has_small_aux_polynomial_mono_degree (hrel F g' r hg' hr z x v c hMem218 hzx hNe82 hTransfer hV ?_ ?_)
    (iterate_le_of_lift2 hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (one_add_log_abs_discr_nonneg F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (ht_nonneg _)).trans (hc j)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
