/- Reading edition
Studies norms and nonvanishing of theta Wronskian stage coordinates under theta
transformations on a reduction domain, and shows a symmetric tangent direction with
proportional derivatives must vanish.
-/

import P.Periods.T.ThetaStageSlotEstimates

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M} {γ : ThetaCharTransformation (Fin g)}

theorem layered_point_reduces_to_zero (b : LayeredIndex (Fin g) N) : CongruentModLattice N (point2 b) (0 : V (Fin g)) := by
  simpa using add_torsion_point_reduces_to (0 : V (Fin g)) b

theorem ThetaCharTransformation.norm_transformed_jet (γ : ThetaCharTransformation (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.transformedJets Ω a j‖ = ‖jets Ω (γ.map a) j‖ := by
  rw [ThetaCharTransformation.transformedJets, norm_mul, γ.norm_phase, one_mul]

theorem norm_stageSlot_wronskian_entry (I : Option (Fin g) → LayeredIndex (Fin g) N) (b : LayeredIndex (Fin g) M) :
    ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖jetDeterminant Ω fun i => γ.map (a + point2 (I i))‖) ^ fourPowerFactor g * ‖γ.transformedJets Ω (point2 b) none‖ := by
  have e : (of fun i j => ex (sym (point2 (I i)) a) * γ.transformedJets Ω (a + point2 (I i)) j) =
      of fun i j => (ex (sym (point2 (I i)) a) * γ.phase (a + point2 (I i))) * jets Ω (γ.map (a + point2 (I i))) j := by
    ext i j
    simp only [of_apply, ThetaCharTransformation.transformedJets, mul_assoc]
  have p : ‖∏ i, ex (sym (point2 (I i)) a) * γ.phase (a + point2 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_exp_real_eq_one2, γ.norm_phase, one_mul]
  simp only [thetaExpressionValue2]
  rw [e, det_scaled_jets_eq_prod_mul_wronskian, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem ThetaCharTransformation.exists_layered_index_wronskian_norm_eq (hP : ThetaJetTranslationLaws) (γ : ThetaCharTransformation (Fin g)) (hN : N ≠ 0) (hPos22 : CellAssignment Ω) (a : V (Fin g))
    (I : Option (Fin g) → LayeredIndex (Fin g) N) : ∃ J : Option (Fin g) → LayeredIndex (Fin g) N,
      ‖jetDeterminant Ω fun i => γ.map (a + point2 (J i))‖ = ‖jetDeterminant Ω fun i => γ.map a + point2 (I i)‖ := by
  choose J hIndexJ using fun i => γ.exists_point_of_nested_bound a hN (I i)
  exact ⟨J, wronskian_norm_eq_of_reduces_to hP hPos22 hIndexJ⟩

theorem hasDerivAt_proportional_of_weighted {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem ThetaReductionDomain.stageSlot_wronskian_ne_zero (hP : ThetaJetTranslationLaws) (hA : ThetaTransformationAlongForwardSteps) (hC : ThetaNonvanishingModuloHalfLattice) (h : ThetaReductionDomain N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (hPos22 : CellAssignment Ω) : thetaExpressionValue2 N M a χ (γ.transformedJets Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.exists_nonzero_translated_wronskian hP hA hN₀ hPos22 (γ.map a)
  obtain ⟨J, hIndexJ⟩ := γ.exists_layered_index_wronskian_norm_eq hP hN₀ hPos22 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω hPos22 0
  obtain ⟨b, hb⟩ := γ.exists_torsion_preimage_mod_lattice hM h₂ (hq.of_dvd3 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.exists_unit_phase_mul_jets hP
  intro e
  have e' : ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_stageSlot_wronskian_entry, hIndexJ, γ.norm_transformed_jet, hj Ω hPos22, norm_mul, hη, one_mul, (hP g Ω hPos22 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem ThetaReductionDomain.exists_im_trace_bound_of_ratio (hP : ThetaJetTranslationLaws) (hB : JetValueBound) (h : ThetaReductionDomain N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : IsCharacteristicCover2 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω) ∘ .inr ∘ .inr‖ ≤ ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with hBDef
  set A : ℝ := δ * ((M ^ g * c) ^ fourPowerFactor g * (1 / 2)) with hADef
  set K : ℝ := (C * B ^ (Fintype.card (LayeredIndex (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * fourPowerFactor g + 1) with hKDef
  have hMCastPos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have hAPos : 0 < A := by positivity
  have hu : 0 < 4 * t - fourPowerFactor g * s := by
    simp only [fourPowerFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - fourPowerFactor g * s), fun Ω hPos22 b hb => ?_⟩
  have hS := h.siegelProof Ω hPos22
  obtain ⟨hW, q, hq, hT⟩ := hd Ω hPos22
  set T := Ω.trace.im
  have hOmegaInvR : ImaginaryPartLowerBound (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.hReduced17 Ω hPos22 x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hNormGammaLeB : ∀ x, ‖γ.transformedJets Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_transformed_jet]
    exact hB g R Ω hR hOmegaInvR _ _
  have low : A * Real.exp (-(fourPowerFactor g * s) * T) ≤ δ * ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, hIndexJ⟩ := γ.exists_layered_index_wronskian_norm_eq hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.exists_char_norm_transformedJets_ge_half hP hM h₂ hN hPos22 γ
    have e : A * Real.exp (-(fourPowerFactor g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ fourPowerFactor g * (1 / 2)) := by
      rw [show -(fourPowerFactor g * s) * T = fourPowerFactor g * (-s * T) by ring, Real.exp_nat_mul, hADef]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_stageSlot_wronskian_entry, hIndexJ]
    gcongr
  have up : ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : CongruentModLattice 4 (γ.map.symm q) 0 := by
      rw [← γ.reducesTo_map, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.of_dvd3 (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.reducesTo_map, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.transformedJets Ω (point2 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_transformed_jet, (hP g Ω hS _).1]
      exact hT _ hc₀
    have hEraseProductLe : ∏ c ∈ Finset.univ.erase c₀, ‖γ.transformedJets Ω (point2 (χ c)) none‖ ≤ B ^ (Fintype.card (LayeredIndex (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hNormGammaLeB _
    have all : ‖∏ c, γ.transformedJets Ω (point2 (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (LayeredIndex (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small hEraseProductLe (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (LayeredIndex (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * fourPowerFactor g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, hKDef]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [thetaExpressionValue2]
    rw [norm_mul, norm_pow, norm_pow]
    have := hNormGammaLeB (point2 b)
    gcongr
  have key : A * Real.exp ((4 * t - fourPowerFactor g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - fourPowerFactor g * s) * T = -(fourPowerFactor g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ hAPos]
  have := Real.add_one_le_exp ((4 * t - fourPowerFactor g * s) * T)
  nlinarith

theorem ThetaReductionDomain.eq_zero_of_product_deriv_proportional (hP : ThetaJetTranslationLaws) (h : ThetaReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (hPos22 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (hDataZ : Z.IsSymm)
    (controlled_approx_of_same_point : ∀ᶠ t : ℂ in nhds 0, CellAssignment (Ω + t • Z))
    (diff : ∀ b : LayeredIndex (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => thetaChar (Ω + t • Z) (point2 b)) 0)
    (ne : thetaExpressionValue2 N M a χ (γ.transformedJets Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => thetaExpressionValue2 N M a χ (γ.transformedJets (Ω + t • Z)) (.inr (.inr l)))
      (c * thetaExpressionValue2 N M a χ (γ.transformedJets Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, hNeAtIndex⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.transformedJets (Ω + t • Z) (point2 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.transformedJets_eq_rootOfUnity_mul hP hM h₂ (layered_point_reduces_to_zero b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [controlled_approx_of_same_point] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := hasDerivAt_proportional_of_weighted (c := c) (b₀ := b₀)
    (f := fun (b : LayeredIndex (Fin g) M) (t : ℂ) => γ.transformedJets (Ω + t • Z) (point2 b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (point2 (I i)) a) * γ.transformedJets (Ω + t • Z) (a + point2 (I i)) j).det) ^
      fourPowerFactor g)
    (fun b => by simpa only [thetaExpressionValue2, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [thetaExpressionValue2, zero_smul, add_zero, Function.comp, Pi.zero_apply] using hNeAtIndex)
  refine h.hNondegenerate16 Ω hPos22 c' Z hDataZ fun b => ?_
  obtain ⟨b', hb'⟩ := γ.exists_torsion_preimage_mod_lattice hM h₂ ((layered_point_reduces_to_zero b).of_dvd3 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.exists_unit_phase_mul_jets hP
  have hu : γ.phase (point2 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.norm_phase, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', CellAssignment Ω' → thetaChar Ω' (point2 b) = (γ.phase (point2 b') * η)⁻¹ * γ.transformedJets Ω' (point2 b') none := fun Ω' h' => by
    rw [ThetaCharTransformation.transformedJets, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (point2 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => thetaChar (Ω + t • Z) (point2 b)) (by
      filter_upwards [controlled_approx_of_same_point] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.siegelProof Ω hPos22), zero_smul, add_zero]
  ring

end PeriodLatticeRealization
