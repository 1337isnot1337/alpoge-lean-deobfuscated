/- Reading edition
Proves the finite points property from the lift bundle, first noting that a transcendental
function is nonzero and then using its finitely many places.
-/

import P.Arithmetic.P.PolynomialTraceAndFilteredGeneration

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V Polynomial IntermediateField IsLocalRing Module PolynomialTraceGeneration

theorem transcendental_specialization_of_extension (h : HypLift) : IsAdmissibleEmbedding := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have hfNe : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, hClosureProp, hClosureSecond, hClosureThird, -, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, -, hClosureInv, -, hClosureTr, -, -⟩ := h.closure K L ⊤ (fun _ => trivial) f⁻¹ (coordinateData.V.DivisorTheory.IsTranscendentalParameter.mk hf).inv2.tr
  have hTopLift : ∀ x ∈ hScaleBound10 (⊤ : Subring K) f⁻¹, ∃ q : K[X], HasPolynomialTrace f⁻¹ x q := fun x hx =>
    (hClosureTr x hx).imp fun _ hp => hp.1
  obtain ⟨-, -, β, p, i, hβ, hp, hunit, -⟩ := h.frame K L W hW f hf
  have hb := h.basic K L W hW
  have hfc : ∀ V ∈ residualTranscendenceLocus W f, f ∈ V.V := fun V hV => hV.1
  have hTranscendental : ∀ V ∈ residualTranscendenceLocus W f, Transcendental (ResidueField W) (V.reduce2 f) := fun V hV =>
    ((hb.2.2.1 V).2.2.1 f).1 hV
  have hStableMem : ∀ m, ∀ x ∈ integralRiemannRochSpace W f m, x ∈ hScaleBound10 W.toSubring f := fun m x hx => by
    refine (hClosureSecond x).2 ⟨(hClosureProp x).2 fun Q hQ => ?_, hx.2⟩
    have e := exp_pole_divisor_eq_max hfNe Q
    rw [max_eq_left hQ, WithZero.exp_eq_one] at e
    have := (mem_riemann_roch_iff_valuation_le.1 hx.1) Q
    rwa [Finsupp.smul_apply, e, smul_zero, WithZero.exp_zero] at this
  have hPolyLift : ∀ x ∈ hScaleBound10 W.toSubring f, ∀ a, ∃ P : W[X], HasPolynomialTrace f (x * β a) (P.map (algebraMap W K)) :=
    fun x hx a => by
      obtain ⟨q, hq, hqW⟩ := hClosureThird _ (mul_mem hx (hβ a))
      obtain ⟨P, rfl⟩ := exists_valuation_ring_polynomial_lift hqW
      exact ⟨P, hq⟩
  have exists_int_polynomial_encoding : ∀ a a', ∃ P : W[X], P.map (algebraMap W K) = p a a' := fun a a' => by
    obtain ⟨q, hq, hqW⟩ := hClosureThird _ (mul_mem (hβ a) (hβ a'))
    obtain ⟨P, rfl⟩ := exists_valuation_ring_polynomial_lift hqW
    exact ⟨P, has_trace_unique f hf hq (hp a a')⟩
  choose p' hp' using exists_int_polynomial_encoding
  have hpMap : ∀ a a', HasPolynomialTrace f (β a * β a') ((p' a a').map (algebraMap W K)) := fun a a' => (hp' a a').symm ▸ hp a a'
  have hDetMap : (Matrix.of p').det.map (algebraMap W K) = p.det := by
    have := RingHom.map_det (mapRingHom (algebraMap W K)) (Matrix.of p')
    rw [coe_mapRingHom] at this
    rw [this]; congr 1; exact Matrix.ext fun a a' => hp' a a'
  have hD : (Matrix.of p').det.map (residue W) ≠ 0 := by
    obtain ⟨c0, -, inv_mul_eq_of_mul_eq⟩ := hunit
    intro e
    have e1 := congrArg (fun q => q.coeff i) e
    simp only [coeff_map, coeff_zero] at e1
    have e2 : (((Matrix.of p').det.coeff i : W) : K) = p.det.coeff i := by
      rw [← hDetMap, coeff_map]; rfl
    have hu : IsUnit ((Matrix.of p').det.coeff i) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, inv_mul_eq_of_mul_eq⟩, Subtype.ext ?_⟩
      change ((Matrix.of p').det.coeff i : K) * (p.det.coeff i)⁻¹ = 1
      rw [e2, mul_inv_cancel₀ c0]
    exact (IsLocalRing.notMem_maximalIdeal.2 hu) ((IsLocalRing.residue_eq_zero_iff _).1 e1)
  have hBetaMem : ∀ a, ∃ c : ℕ, β a ∈ combinedStageValue (c • (principalDivisorOfFunction K f)⁻) := fun a =>
    exists_multiple_pole_bound hfNe ((hClosureProp _).1 ((hClosureSecond _).1 (hβ a)).1)
  choose c hc using hBetaMem
  set C := Finset.univ.sup c
  have hC : ∀ a, β a ∈ combinedStageValue (C • (principalDivisorOfFunction K f)⁻) := fun a => divisor_space_mono (fun P => by
    have h0 := (pole_divisor_spec (k := K) hfNe).nonneg2 P
    have h1 : c a ≤ C := Finset.le_sup (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0) (hc a)
  obtain ⟨n₀, hn₀⟩ := eventually_eq_add_X_smul (C := C) (T W f β) (fun n v hWitness a => trace_module_degree_le W f β hf hClosureInv hTopLift hC hWitness a)
    (fun n => filtration_le_succ W f β hfNe) (fun n v hWitness => x_smul_mem_trace_module_succ W f β hfNe hfc hWitness)
  have hIndepFamily : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → L),
      LinearIndependent (ResidueField W) (fun i (V : residualTranscendenceLocus W f) => V.1.reduce2 (e i)) ∧
        ∀ x, InSubringSpan W.toSubring e x ↔ x ∈ integralRiemannRochSpace W f n := fun n => by
    obtain ⟨e, -, -, h1, h2⟩ := h.lattice K L W hW f hf (combinedStageValue (n • (principalDivisorOfFunction K f)⁻)) inferInstance
    exact ⟨_, e, h1, fun x => (h2 x).trans (mem_stable_coords_iff W f).symm⟩
  have step : ∀ n, n₀ ≤ n → integralRiemannRochSpace W f (n + 1) ≤ integralRiemannRochSpace W f n ⊔ (integralRiemannRochSpace W f n).map (mulLinearMap2 W f) := fun n hn => by
    obtain ⟨r, e, h1, h2⟩ := hIndepFamily (n + 1)
    refine le_of_residue_approximation h2 (fun x hx => ((mem_stable_coords_iff W f).1 hx).2) h1 fun x hx => ?_
    refine approx β hfNe hfc (fun w hw q hq hqProp V hV => ?_) (hn₀ n hn) hx (hPolyLift x (hStableMem _ x hx))
    exact residue_eq_zero_of_trace_coeffs_vanish β (Matrix.of p') hpMap V (hfc V hV) (hTranscendental V hV) hD
      (fun a => ((hClosureSecond _).1 (hβ a)).2 V hV) (hw V hV) q hq hqProp
  obtain ⟨r, e₀, -, he₀⟩ := hIndepFamily n₀
  refine ⟨Finset.univ.image e₀, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, hjEq⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← hjEq]
    exact hStableMem n₀ _ ((he₀ (e₀ j)).1 (weightedSpanBound_self W e₀ j))
  · obtain ⟨m, hm⟩ := exists_multiple_pole_bound hfNe ((hClosureProp x).1 ((hClosureSecond x).1 hx).1)
    refine filtered_le_of_mul_recurrence (integralRiemannRochSpace W f) (fun n => stable_coords_mono W f hfNe) step (fun x hx => (he₀ x).2 hx) _ (fun j => ?_) m x
      ((mem_stable_coords_iff W f).2 ⟨hm, ((hClosureSecond x).1 hx).2⟩)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e₀ (Finset.mem_univ j)))

end ArithmeticCore.Pipeline
