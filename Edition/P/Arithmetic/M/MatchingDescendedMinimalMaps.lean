/- Reading edition
Combines preservation of normalized preperiodic points, compatibility of conjugated forms,
and coefficient height scaling to establish the matching condition for descended minimal
maps.
-/

module
public import P.Arithmetic.D.DescentToGeneratedSubfield

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height Module MvPolynomial

variable {F : Type} [Field F] [CharZero F]

private theorem coe_fin_two_pair (E : IntermediateField ℚ F) (a b : E) :
    (fun i => ((![a, b] i : E) : F)) = ![(a : F), (b : F)] := by
  funext i
  fin_cases i <;> rfl

private theorem eval_map_eq_coe_eval (E : IntermediateField ℚ F) (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    eval (fun i => (x i : F)) (p.map (algebraMap E F)) = (eval x p : F) := by
  rw [eval_map]
  have H := eval₂_comp_left (algebraMap E F) (RingHom.id E) x p
  simp only [RingHom.comp_id] at H
  exact H.symm

private theorem normalized_iff_of_descended_forms (hR : PreperiodicUnderDescent) (E : IntermediateField ℚ F) {δ : ℕ}
    (f : HomogeneousMap2 F δ) (h : HomogeneousMap2 E δ) (c : F) (hc : c ≠ 0)
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) : h.PreperiodicAtStandardPoints ↔ f.PreperiodicAtStandardPoints := by
  have H := hR F E δ f h c hc hf
  unfold HomogeneousMap2.PreperiodicAtStandardPoints
  rw [H, H, H, coe_fin_two_pair, coe_fin_two_pair, coe_fin_two_pair]
  simp

private theorem adjoin_preimage_eq_top (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext x
  refine ⟨?_, fun hx => ⟨⟨x, IntermediateField.subset_adjoin ℚ S hx⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

private theorem map_conjugate_form_eq_scaled (E : IntermediateField ℚ F) {δ : ℕ} (f g' : HomogeneousMap2 F δ) (h g : HomogeneousMap2 E δ)
    (c : F) (M : GL (Fin 2) E) (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e)
    (hg : h.IsConjugateBy g M) (hg' : f.IsConjugateBy g' (Matrix.GeneralLinearGroup.map (algebraMap E F) M)) (e : Fin 2) :
    (g.form e).map (algebraMap E F) = C c * g'.form e := by
  have hinf : (Set.range (algebraMap E F)).Infinite :=
    Set.infinite_range_of_injective (algebraMap E F).injective
  refine funext_set (fun _ => Set.range (algebraMap E F)) (fun _ => hinf) fun y hy => ?_
  choose x hx using fun i => hy i (Set.mem_univ i)
  obtain rfl : y = fun i => (x i : F) := funext fun i => (hx i).symm
  set z := ((M⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).mulVec x with hz
  have hxz : x = (M : Matrix (Fin 2) (Fin 2) E).mulVec z := by
    rw [hz, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hh : (fun j => ((h.lift z j : E) : F)) = c • f.lift (fun i => (z i : F)) := by
    funext j
    simp only [HomogeneousMap2.lift, Pi.smul_apply, smul_eq_mul]
    rw [← eval_map_eq_coe_eval, hf, eval_mul, eval_C]
  have hcoe : ∀ v : Fin 2 → E, (fun i => (((M : Matrix (Fin 2) (Fin 2) E).mulVec v i : E) : F)) =
      ((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F).mulVec (fun i => (v i : F)) := by
    intro v
    funext i
    exact RingHom.map_mulVec (algebraMap E F) _ v i
  rw [eval_map_eq_coe_eval, eval_mul, eval_C]
  calc ((eval x (g.form e) : E) : F) = ((g.lift ((M : Matrix (Fin 2) (Fin 2) E).mulVec z) e : E) : F) := by
        rw [← hxz]; rfl
    _ = (((M : Matrix (Fin 2) (Fin 2) E).mulVec (h.lift z) e : E) : F) := by rw [hg z]
    _ = _ := congrFun (hcoe _) e
    _ = c * ((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F).mulVec (f.lift (fun i => (z i : F))) e := by
        rw [hh, Matrix.mulVec_smul]; rfl
    _ = c * g'.lift (((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F).mulVec (fun i => (z i : F))) e := by rw [hg']
    _ = c * eval (fun i => (x i : F)) (g'.form e) := by rw [← hcoe, ← hxz]; rfl

private theorem coeff_log_height_base_change (hL : LogHeightBaseChange) {K : Type} [Field K] [NumberField K]
    (E : IntermediateField ℚ K) {δ : ℕ} (f : HomogeneousMap2 K δ) (h : HomogeneousMap2 E δ) (c : K) (hc : c ≠ 0)
    (hf : ∀ e, (h.form e).map (algebraMap E K) = C c * f.form e) (m : Fin 2 × Fin (δ + 1) → Fin 2 →₀ ℕ) :
    logHeight (fun p => (f.form p.1).coeff (m p)) =
      finrank E K * logHeight (fun p => (h.form p.1).coeff (m p)) := by
  have H : (fun p => (f.form p.1).coeff (m p)) = c⁻¹ • fun p => (((h.form p.1).coeff (m p) : E) : K) := by
    funext p
    have hp := congrArg (fun q => q.coeff (m p)) (hf p.1)
    rw [coeff_map, coeff_C_mul] at hp
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (((h.form p.1).coeff (m p) : E) : K) = algebraMap E K ((h.form p.1).coeff (m p)) from rfl, hp,
      inv_mul_cancel_left₀ hc]
  rw [H, logHeight_smul_eq_logHeight _ (inv_ne_zero hc)]
  exact hL K E _ _

theorem descended_matched_reduction : DescendedMatchedReduction := by
  intro hR hX hL K _ _ δ f c h hAux hc hf
  have hpre := hR K _ δ f h c hc hf
  refine ⟨(normalized_iff_of_descended_forms hR _ f h c hc hf).2 hAux.1, fun g M hg hgf => ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := hX K δ f (Matrix.GeneralLinearGroup.map (algebraMap _ K) M)
    have hgg' := map_conjugate_form_eq_scaled _ f g' h g c M hf hg hg'
    have hle := hAux.2 g' _ hg' ((normalized_iff_of_descended_forms hR _ g' g c hc hgg').1 hgf)
    unfold HomogeneousMap2.size at hle ⊢
    rw [coeff_log_height_base_change hL _ f h c hc hf, coeff_log_height_base_change hL _ g' g c hc hgg'] at hle
    have hpos : (0 : ℝ) < finrank (IntermediateField.adjoin ℚ {t : K | f.isPreperiodic ![t, 1]}) K := by
      exact_mod_cast Module.finrank_pos
    have := le_of_mul_le_mul_left (le_of_add_le_add_right hle) hpos
    linarith
  · have hPreperiodicSet : {t : IntermediateField.adjoin ℚ {t : K | f.isPreperiodic ![t, 1]} | h.isPreperiodic ![t, 1]} =
        (↑) ⁻¹' {t : K | f.isPreperiodic ![t, 1]} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hpre, coe_fin_two_pair, IntermediateField.coe_one]
    rw [hPreperiodicSet]
    exact adjoin_preimage_eq_top _

end ArithmeticCore.UniformDegreeBound2
