/- Reading edition
Shows that generic specializations of a fraction-field family give controlled
approximations after scaling by a nonzero element, and uses a finite prime cover to derive
the controlled denominator bound.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.S.SpreadingOutUniformBounds
import P.Varieties.I.IntegralLiftsAndNondegenerateSpreading
import P.Varieties.V.ValuativeSpecializationOfProjectivePoints
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2
namespace ProjectiveVarieties2
open SpreadingOut2 ValuativeSpecialization

theorem ValuativeSpecialization.good_reduction_of_saturated (o : DirectionsIncluded) {N n d a b : ℕ} {A K J : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype J]
    (G : J → Poly2 N A) (fa : IsSmoothCanonical n d a b (quarterMin (algebraMap A K) G)) (sp : IsNondegenerate3 (gen (quarterMin (algebraMap A K) G))) : ∃ w ≠ (0 : A),
      ∀ (L : Type) [Field L] (φ : A →+* L) (O : ValuationSubring L) (z : L), φ w ≠ 0 → (∀ c, φ c ∈ O) → z ∈ O →
        ChartValuationBound n a b O (φ w * z) (hom_isSaturated (gen (quarterMin φ G))) := by
  have inj := IsFractionRing.injective A K
  have hG : ∀ j, (G j).IsHomogeneous d := fun j => IsHomogeneous.of_map inj (fa.1 j)
  have hQuarterMinComp : ∀ (B C : Type) [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C), quarterMin g (quarterMin f G) = quarterMin (g.comp f) G :=
    fun B C _ _ f g => funext fun j => map_map f g (G j)
  have on : ∀ (L k : Type) [Field L] [Field k] (φ : A →+* L) (χ : L →+* k) (x : Fin N → k),
      On2 (gen (quarterMin φ G)) χ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (χ.comp φ) x (G j) = 0 := fun L k _ _ φ χ x =>
    ((o.gen N L J (quarterMin φ G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun j => (eval₂_map φ x χ (G j)).congr_left))
  obtain ⟨T, f, t⟩ := o.hLocalModel N n d a b K J _ fa
  obtain ⟨u, u0, A', _, j, e, e1, e2, hejApply, hLiftUnit⟩ := exists_spreading_out_localization A T f
  have hCompEq : e.comp j = algebraMap A K := RingHom.ext hejApply
  obtain ⟨-, -, hProp, γ, can⟩ := t A' e (quarterMin j G) e1 e2 (by rw [hQuarterMinComp, hCompEq])
  obtain ⟨v, v0, γ₀, hγ⟩ := den e1 hejApply fun q : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ q.1 q.2
  have hjInj : Function.Injective j := fun x y h => inj (by rw [← hejApply, ← hejApply, h])
  have ho : ∀ q, (γ₀ q).IsHomogeneous (hProp + a * (n + 1) + b) := fun q => IsHomogeneous.of_map hjInj (by
    rw [hγ]
    exact (can.1 _ _).C_mul _)
  have cn : ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → φ v ≠ 0 → DeterminantChartData n a b hProp (gen (quarterMin φ G)) fun l S => map φ (γ₀ (l, S)) := by
    intro L _ φ hu hPhiProp
    obtain ⟨ψ, hψ⟩ := hLiftUnit L φ hu.isUnit
    obtain rfl : φ = ψ.comp j := RingHom.ext fun c => (hψ c).symm
    have c1 := ((o.sat N A' (gen (quarterMin j G))).2.2.2.2.2.2 L ψ).2.2.1 n a b hProp γ can
    rw [← ((o.gen N A' J (quarterMin j G)).2.2.2 L ψ).1, hQuarterMinComp] at c1
    refine ⟨fun l S => (ho _).map _, fun k _ χ x x0 hx => ?_⟩
    obtain ⟨w, c, li, s, c0, hc⟩ := c1.2 k χ x x0 hx
    refine ⟨w, χ (ψ (j v)) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 hPhiProp) c0, fun l S => ?_⟩
    have h : eval₂ χ x (map ψ (γ l S)) = _ := hc l S
    show eval₂ χ x (map (ψ.comp j) (γ₀ (l, S))) = _
    rw [← map_map, hγ, map_mul, map_C, eval₂_mul, eval₂_C, h]
    ring
  obtain ⟨u₁, e₁, u1, h1⟩ := o.hSolutions N A (J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N)) K (Sum.elim G γ₀)
    (Sum.elim (fun _ => d) fun _ => hProp + a * (n + 1) + b) (algebraMap A K) (Sum.forall.2 ⟨hG, ho⟩) fun k _ ψ x hx => by
      have z := ((o.gen N A _ (Sum.elim G γ₀)).1 k _ x).1.1 hx
      have hOn := (on K k _ ψ x).2 ⟨z.1, fun j => z.2 (.inl j)⟩
      have hCn := cn K _ ((map_ne_zero_iff _ inj).2 u0) ((map_ne_zero_iff _ inj).2 v0)
      obtain ⟨w, c, li, s, -, -⟩ := hCn.2 k ψ x hOn.1 hOn.2
      obtain ⟨l, S, h⟩ := ((o.hEvaluationTransfer N n a b hProp K J _ _ fa.2.1 ((((o.gen N K J _).1 k ψ x).2 hOn).2 n w ⟨li, s⟩).1 hCn.1).1 hCn k ψ x hOn).1
      exact h ((eval₂_map _ x ψ _).trans (z.2 (.inr (l, S))))
  have st := IsScalarTower.algebraMap_eq A K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic A (AlgebraicClosure K) := ⟨fun y => (IsFractionRing.isAlgebraic_iff A K _).2 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  have hAlgMapInj : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [st]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  obtain ⟨t, t0, ht⟩ := exists_ne_zero_linear_form_valuation_lower_bound (Ω := AlgebraicClosure K) (fun k _ _ φ => SpreadingOut3.ext (fun x y h => hAlgMapInj (congrArg Subtype.val h)) φ) hG
    fun l h => sp _ (algebraMap K _) l fun x hx => h x fun j => by
      rw [aeval_def, st]
      exact ((on K _ _ _ x).1 hx).2 j
  refine ⟨u * v * u₁ * t, mul_ne_zero (mul_ne_zero (mul_ne_zero u0 v0) fun h => u1 (by rw [h, map_zero])) t0, fun L _ φ O z h0 hφ hz => ?_⟩
  have hNe := h0
  simp only [map_mul, mul_ne_zero_iff] at hNe
  have hSatOn := fun (k : Type) [Field k] (χ : L →+* k) x => ((o.sat N L (gen (quarterMin φ G))).2.2.2.1 k χ x).1.trans (on L k φ χ x)
  refine ⟨⟨hProp, _, ((o.sat N L _).2.2.2.2.2.1 n a b hProp _).2 (cn L φ hNe.1.1.1 hNe.1.1.2), fun l S α => (coeff_map φ _ α).symm ▸ hφ _,
    fun L' _ χ O' x cm hx hSmall37 ⟨i, hi⟩ => ?_⟩, fun l _ li => ?_⟩
  · subst cm
    by_contra! h
    have le : O'.valuation (χ (φ (u * v * u₁ * t) * z)) ≤ O'.valuation (χ.comp φ u₁) :=
      valuation_le_of_eq_mul_mem2 O' (z := χ (φ (u * v * t) * z)) (by simp only [map_mul, RingHom.comp_apply]; ring) (mul_mem (hφ (u * v * t)) hz :)
    have hValPos : 0 < O'.valuation (χ.comp φ u₁) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 hNe.1.2))
    have := small (f := χ.comp φ) (O := O') hφ hSmall37 (G := Sum.elim G γ₀) hValPos (Sum.forall.2 ⟨fun j => by
      rw [Sum.elim_inl, ((hSatOn L' χ x).1 hx).2 j, map_zero]
      exact hValPos, fun q => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact (h q.1 q.2).trans_le le⟩) (h1 i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, hi, one_pow, mul_one] at this
    exact lt_irrefl _ this
  · obtain ⟨L', _, χ, O', x, rfl, x0, hx, hSmall37, le⟩ := ht L φ O l hNe.2 hφ li
    exact ⟨L', inferInstance, χ, O', x, rfl, (hSatOn L' χ x).2 ⟨x0, hx⟩, hSmall37, (valuation_le_of_eq_mul_mem2 O' (z := χ (φ (u * v * u₁) * z))
      (by simp only [map_mul]; ring) (mul_mem (hφ (u * v * u₁)) hz :)).trans le⟩

theorem controlled_approx_denominator_bound_proof : DirectionsIncluded → ControlledApproxDenominatorBound := by
  intro o s N n d a b r
  obtain ⟨c, hc⟩ := o.exists_finite_prime_cover (multiDegreeSupport s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → IsNiceForm n d a b (ofCoeffs2 y) → (∀ α, IntegralSize H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, ChartValuationBound n a b O (D : L) (defectIdeal d (ofCoeffs2 y)))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, hPiSurj, p1, p2⟩ := base_proof x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : multiDegreeSupport s N d → L), (∀ P : MvPolynomial (multiDegreeSupport s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (multiDegreeSupport s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : IsNiceForm n d a b (ofCoeffs2 x)
      swap
      · obtain ⟨u, u0, hu⟩ := o.rightInput s N n d a b A₀ K (ofCoeffs2 fun i : multiDegreeSupport s N d => π (X i)) ((o.linearSubst4 s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := hPiSurj u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← map_ofCoeffs2 φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← map_ofCoeffs2 _ _ x x0]
        exact hu L φ h2 h3
      have hNice := g.nice
      rw [← map_components_ofCoeffs o.components3 (algebraMap A₀ K) (fun i => π (X i)) x x0] at hNice
      obtain ⟨w, hwMem, hw⟩ := good_reduction_of_saturated o _ hNice.1 hNice.2.1
      obtain ⟨P, rfl⟩ := hPiSurj w
      obtain ⟨c, hc⟩ := exists_norm_aeval_le_pow P
      obtain ⟨c', hc'⟩ := exists_bound_polynomial_in_height c r
      refine ⟨_, c', ne P hwMem, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, hBOne, hBBound, hBSpec⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [ringHom_aeval_int2]; exact (hc _ H hH fun i => (h4 i).2 ι).trans hBBound
      obtain ⟨D, hDPos, ⟨z, hTraceBounds, hzSpec⟩, D1⟩ := SmoothHypersurfaces2.AuxInequalities.norm2 hr (int (fun i => (h4 i).1) P) h2 hBOne hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, hDPos, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans hBOne) r))).trans hBSpec, fun O => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (o.heightInput.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
      have := hw L φ O z ((hφ P).trans_ne h2) (hPiSurj.forall.2 fun Q => by
        rw [hφ]
        exact mem _ (int (fun i => (h4 i).1) Q)) (mem z hTraceBounds)
      rw [map_components_ofCoeffs o.components3 φ _ y fun i => (hφ _).trans (aeval_X _ _), hφ, ← hzSpec] at this
      exact this
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((o.linearSubst4 s N L F).2.2.2.1 d h3.isMultihomogeneous_action).2.2.2
  have := hc L (fun α : multiDegreeSupport s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties2
