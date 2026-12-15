/- Reading edition
Shows that an element sent to 1 by a derivation over an algebraically closed field is
transcendental, and uses this in proving the unit trace reduction from scheme hypotheses.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace unit_trace_reduction_proof

theorem transcendental_of_derivation_eq_one2 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (D : Derivation k L L) (y : L) (h : D y = 1) : Transcendental k y := by
  intro halg
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
    (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  rw [← hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

end unit_trace_reduction_proof

theorem unit_trace_reduction_proof : UnitTraceReduction := by
  intro cl sk hCase
  intro E K₁ _ _ _ _ hff K _ _ _ _ _ _ _ _ X d hadj hx hd F _ _ n C σ m φ t hm ht hC hFinal
  intro Y q p i hY hi hp
  have : IsAlgClosed Qbar := IsCurveFunctionField.isAlgClosed2 (k := Qbar) (F := K)
  obtain ⟨t', ht'⟩ := hC _ hY
  have hYX : Y.D = Y.D X.x • X.D := cl.valInv Qbar K X.D Y.D X.x X.hD
  have hdt : d t = 1 := by
    apply (algebraMap K₁ K).injective
    rw [← hd, ht, X.hD, map_one]
  have h1 : Y.D X.x * algebraMap K₁ K (d t') = 1 := by
    have := congrArg (fun D : Derivation Qbar K K => D Y.x) hYX
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    rw [← hd, ht', ← this, Y.hD]
  have hDNeZero3 : d t' ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  set ψ : K₁ := (d t')⁻¹ with hψ
  have hPsiEq : algebraMap K₁ K ψ = Y.D X.x := by
    rw [hψ, map_inv₀]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hd' : ∀ a, Y.D (algebraMap K₁ K a) = algebraMap K₁ K ((ψ • d) a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hPsiEq, ← hd]
    conv_lhs => rw [hYX]
    rfl
  have hYRange : Y.x ∈ Set.range (algebraMap K₁ K) := ⟨t', ht'⟩
  have hTransc : Transcendental E t' := by
    have h := unit_trace_reduction_proof.transcendental_of_derivation_eq_one2 Y.D Y.x Y.hD
    rw [← ht'] at h
    exact (transcendental_algebraMap_iff (algebraMap K₁ K).injective).mp
      (Transcendental.of_tower_top E (L := Qbar) h)
  have hp' : Polynomial.aeval (IntermediateField.AdjoinSimple.gen Qbar Y.x) p =
      Algebra.trace Qbar⟮Y.x⟯ K
        ((algebraMap K₁ K (φ * ψ ^ m) * Polynomial.aeval Y.x q ^ m) ^ i) := by
    rw [hp]
    congr 2
    rw [RingHom.map_mul, RingHom.map_pow, hPsiEq]
    ring
  have hT := hCase E K₁ hff K Y (ψ • d) hadj hYRange hd' σ m i (φ * ψ ^ m) t' q p hm hi ht' hp'
  have hD : KaehlerDifferential.D E K₁ t = ψ • KaehlerDifferential.D E K₁ t' := by
    obtain ⟨-, ⟨s, hs⟩, hbij⟩ := sk.separable2 E K₁ hff.1
    obtain ⟨a, ha⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t)
    obtain ⟨b, hb⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t')
    beta_reduce at ha hb
    have hDa := congrArg d.liftKaehlerDifferential ha
    have hDb := congrArg d.liftKaehlerDifferential hb
    simp only [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at hDa hDb
    have hbNe : b ≠ 0 := by intro h0; rw [h0, zero_mul] at hDb; exact hDNeZero3 hDb.symm
    have haInv : a = (d s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (hDa.trans hdt)
    rw [← ha, ← hb, smul_smul]
    congr 1
    rw [haInv, hψ, ← hDb, mul_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ hbNe, mul_one]
  have hMain := sk.step9 E K₁ hff (σ.comp (algebraMap E Qbar)) m t' t φ ψ (by omega) hTransc hD
  rw [hMain] at hFinal
  exact hT.trans hFinal

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
