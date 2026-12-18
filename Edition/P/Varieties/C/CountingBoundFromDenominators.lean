/- Reading edition
Clears denominators to transfer local chart relations into canonical data over valuation
subrings, then derives a computable counting bound from arithmetic inputs.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.V.ValuativeSpecializationOfProjectivePoints
import P.Varieties.V.ValuationDenominatorClearingPart2
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces2
namespace ProjectiveVarieties2.E
open ValuationDenominatorClearing ValuativeSpecialization

theorem ValuationDenominatorClearing.controlledApprox_of_descent (o : DirectionsIncluded) (fs : CertificateDescentToModel) {N n d a b k e' : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] [Fintype J] (j : A →+* K) (φ : K →+* L) (inj : Function.Injective j)
    {D : A} (D_one_pos : D ≠ 0) {G : J → Poly2 N A} {γ : ChartPolynomialFamily N n a L} {Z : Set L} (nN : n + 1 ≤ N) (hG : ∀ t, (G t).IsHomogeneous d) (hDataZ : ∀ t ∈ Z, ∃ x, φ.comp j x = φ.comp j D * t)
    (hCanonicalCert : IsEffectiveCanonicalCertificate Z n a b k e' (quarterMin (φ.comp j) G) γ) (pc : HasIntegralPointFrame Z k (quarterMin (φ.comp j) G)) (O : ValuationSubring K) (hO : ∀ c, j c ∈ O) : ChartValuationBound n a b O (j D ^ 2) (hom_isSaturated (gen (quarterMin j G))) := by
  have ii : Function.Injective (φ.comp j) := φ.injective.comp inj
  have d0 : j D ≠ 0 := (map_ne_zero_iff j inj).2 D_one_pos
  have hMapComp : quarterMin φ (quarterMin j G) = quarterMin (φ.comp j) G := funext fun t => map_map j φ (G t)
  have hZeroLocus : ∀ (k : Type) [Field k] (χ : K →+* k) (x : Fin N → k), On2 (hom_isSaturated (gen (quarterMin j G))) χ x ↔ x ≠ 0 ∧ ∀ t, eval₂ (χ.comp j) x (G t) = 0 := fun k _ χ x =>
    ((o.sat N K (gen (quarterMin j G))).2.2.2.1 k χ x).1.trans (((o.gen N K J (quarterMin j G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun t => (eval₂_map j x χ (G t)).congr_left)))
  obtain ⟨-, γ₀, hGammaSpec, can⟩ := (fs N n d a b k e' K L J φ Z (quarterMin j G) φ.injective (fun t m => by
    obtain ⟨x, h⟩ := hDataZ t m
    refine ⟨j x / j D, ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero φ).2 d0), mul_comm]
    exact h) fun t => (hG t).map j).2 γ nN (by rw [hMapComp]; exact hCanonicalCert)
  choose γ₁ g1 using fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => ValuationDenominatorClearing.lift (φ.comp j) fun α => hDataZ _ ((hCanonicalCert.1 u.1 u.2).2.2 α)
  have g2 : ∀ l S, map j (γ₁ (l, S)) = C (j D) * γ₀ l S := fun l S => map_injective φ φ.injective (by
    rw [map_map, g1, map_mul, map_C, hGammaSpec]
    rfl)
  have cn : DeterminantChartData n a b e' (gen (quarterMin j G)) fun l S => map j (γ₁ (l, S)) := by
    refine ⟨fun l S => ?_, fun k _ χ x x0 hx => ?_⟩
    · show (map j (γ₁ (l, S))).IsHomogeneous _
      rw [g2]
      exact (can.1 l S).C_mul _
    obtain ⟨w, c, li, s, c0, hc⟩ := can.2 k χ x x0 hx
    refine ⟨w, χ (j D) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 d0) c0, fun l S => ?_⟩
    show eval₂ χ x (map j (γ₁ (l, S))) = _
    rw [g2, eval₂_mul, eval₂_C, hc]
    ring
  refine ⟨⟨e', _, ((o.sat N K _).2.2.2.2.2.1 n a b e' _).2 cn, fun l S α => (coeff_map j _ α).symm ▸ hO _, fun L' _ χ O' x cm hx hxSpec ⟨i, hiSpec⟩ => ?_⟩, fun l _ ⟨i, li⟩ => ?_⟩
  · subst cm
    by_contra! h
    obtain ⟨m, -, q, hq, e⟩ := (hCanonicalCert.2 i).2.1
    have hValPos : 0 < O'.valuation (χ (j D ^ 2)) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 (pow_ne_zero 2 d0)))
    have mem := sq_denominator_mul_mem_span ii D (H := Sum.elim (quarterMin (φ.comp j) G) fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ u.1 u.2) (q := q) (H₁ := Sum.elim (fun t => C D * G t) γ₁) (f := X i ^ m)
      (fun t α => hDataZ _ ((hq t).2 α)) (Sum.forall.2 ⟨fun t => by
        rw [Sum.elim_inl, Sum.elim_inl, map_mul, map_C]
        rfl, g1⟩) (by
        rw [map_pow, map_X]
        exact e)
    have := small (f := χ.comp j) (O := O') hO hxSpec (G := Sum.elim (fun t => C D * G t) γ₁) hValPos (Sum.forall.2 ⟨fun t => by
      rw [Sum.elim_inl, eval₂_mul, ((hZeroLocus L' χ x).1 hx).2 t, mul_zero, map_zero]
      exact hValPos, fun u => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact h u.1 u.2⟩) mem
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow O'.valuation (x i), hiSpec, one_pow, mul_one, RingHom.comp_apply, map_pow j] at this
    exact lt_irrefl _ this
  · obtain ⟨P, P', pp, hP⟩ := pc
    obtain ⟨O', rfl⟩ := up φ O
    have hMulMem : ∀ t, MonomialExponents Z k t → φ (j D) * t ∈ O' := fun t ⟨c, hc, e⟩ => mul_mem_of_integral_equation O' (hO D) (fun m => by
      obtain ⟨x, h⟩ := hDataZ _ (hc m)
      rw [← show φ (j x) = φ (j D) * c m from h]
      exact hO x) e
    have hliNe : l i ≠ 0 := fun z => by
      rw [z, map_zero] at li
      exact zero_ne_one li
    have u : O'.valuation (φ (l i)) = 1 := le_antisymm ((O'.valuation_le_one_iff _).2 (((O'.comap φ).valuation_le_one_iff _).1 li.le)) (by
      have : φ (l i)⁻¹ ∈ O' := ((O'.comap φ).valuation_le_one_iff _).1 (by rw [map_inv₀, li, inv_one])
      rwa [← O'.valuation_le_one_iff, map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero φ).2 hliNe)))] at this)
    obtain ⟨m, x0, le⟩ := row O' ((map_ne_zero φ).2 d0) pp (fun s t => hMulMem _ ((hP s).2 t).2) (l := fun s => φ (l s)) u
    refine ⟨L, inferInstance, φ, O', _, rfl, (hZeroLocus L φ _).2 ⟨x0, fun t => ?_⟩, fun s => hMulMem _ ((hP m).2 s).1, (congrArg O'.valuation (map_pow φ (j D) 2)).trans_le le⟩
    let _ := (φ.comp j).toAlgebra
    have z : aeval (P m) (G t) = 0 := (eval_map (φ.comp j) (P m) (G t)).symm.trans ((hP m).1 t)
    exact (aeval_mul_of_isHomogeneous8 (hG t) (φ (j D)) (P m)).trans (by rw [z, mul_zero])

theorem controlledApproxBound_of_integralModelCertificates : DirectionsIncluded → ArithmeticToolkit → CertificateDescentToModel → IntegralModelCertificates → ControlledApproxBound := by
  intro o e fs ⟨c, cc, hc⟩
  refine ⟨fun σ => c σ + 2, ((e.addClosure c fun _ => 2).2 cc (Computable.const 2)).1, fun σ s N n d a b K _ _ F l a0 hParams H h1 hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, D_one_pos, hShape, nN, hG, eg, -, hDataZ, hCanonicalCert, pc⟩ := hc σ s N n d a b K F l a0 hParams φ H h1 hF
  refine ⟨D ^ 2, pow_pos D_one_pos 2, ?_, fun O => ?_⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg D) hShape 2).trans (e.heightBound19 (c σ) 0 _ 0 2 H H Module.finrank_pos h1).2.2.2.2.1
  have q := ValuationDenominatorClearing.controlledApprox_of_descent o fs (algebraMap (𝓞 K) K) φ RingOfIntegers.coe_injective (D := D) (Nat.cast_ne_zero.2 D_one_pos.ne') nN hG
    (fun t m => (hDataZ t m).imp fun x h => h.trans (by rw [map_natCast])) hCanonicalCert pc O fun x => int O x.isIntegral_coe
  rwa [eg, map_natCast, ← Nat.cast_pow] at q
end ProjectiveVarieties2.E
