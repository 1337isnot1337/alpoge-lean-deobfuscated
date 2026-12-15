/- Reading edition
Shows that specializing coordinates commutes with building forms and slices, then combines
generic-to-uniform passage with spreading out to obtain uniform bounds.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.P.PolynomialGrowthAndDenominatorBounds
import P.Varieties.S.SpreadingOutFinitelyGeneratedFields
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2
namespace ProjectiveVarieties2
open SpreadingOut2

theorem SpreadingOut2.map_ofCoeffs2 {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : multiDegreeSupport s N d → A) (y : multiDegreeSupport s N d → B) (h : ∀ i, f (x i) = y i) :
    map f (ofCoeffs2 x) = ofCoeffs2 y := by
  unfold ofCoeffs2
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, h]

theorem SpreadingOut2.map_components_ofCoeffs (k : SlicePolynomialLaws) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : multiDegreeSupport s N d → A) (y : multiDegreeSupport s N d → B)
    (h : ∀ i, f (x i) = y i) : quarterMin f (components3 d (ofCoeffs2 x)) = components3 d (ofCoeffs2 y) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold quarterMin
  rw [coeff_map, he, he, ← map_ofCoeffs2 f x y h, coeff_map]

theorem uniform_constant_of_generic : FormLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → NiceFormGenericDescent → LciImpliesReduction → GenericToUniformConstant → ShiftChainCondition := by
  intro k hkSpec gg hgg st s N n d a b r
  obtain ⟨c, hc⟩ := st (multiDegreeSupport s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → IsNiceForm n d a b (ofCoeffs2 y) → (∀ α, IntegralSize H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → HasGoodSmoothReduction n d a b O (ofCoeffs2 y))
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
      · obtain ⟨u, u0, hu⟩ := gg s N n d a b A₀ K (ofCoeffs2 fun i : multiDegreeSupport s N d => π (X i)) ((k.linearSubst4 s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := hPiSurj u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← map_ofCoeffs2 φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← map_ofCoeffs2 _ _ x x0]
        exact hu L φ h2 h3
      obtain ⟨T₁, f₁, t₁⟩ := k.hLocalModel N n d a b K _ _ g.nice.1
      obtain ⟨T₂, f₂, t₂⟩ := k.hLocalTransfer N K _ _ g.nice.2.1
      obtain ⟨α₀, a0⟩ : ∃ α, x α ≠ 0 := by_contra fun h => g.ne (Finset.sum_eq_zero fun α _ => by
        rw [not_not.1 fun e => h ⟨α, e⟩, monomial_zero])
      obtain ⟨u, u0, A, _, j, e, e1, e2, hUSpec, hInj⟩ := exists_spreading_out_localization A₀ (insert (x α₀)⁻¹ (T₁ ∪ T₂)) ((f₁.union f₂).insert _)
      obtain ⟨P, rfl⟩ := hPiSurj u
      have x1 : ∀ i, e (j (π (X i))) = x i := fun i => (hUSpec _).trans (x0 i)
      have fa := t₁ A e _ e1 (fun t m => e2 (Or.inr (Or.inl m))) (map_components_ofCoeffs k.components3 e _ x x1)
      have sp := t₂ A e _ e1 (fun t m => e2 (Or.inr (Or.inr m))) (map_components_ofCoeffs k.components3 e _ x x1)
      obtain ⟨v, hv⟩ := e2 (Set.mem_insert _ _)
      have un : j (π (X α₀)) * v = 1 := e1 (by rw [map_mul, x1, hv, map_one, mul_inv_cancel₀ a0])
      obtain ⟨c, hc⟩ := exists_norm_aeval_le_pow P
      obtain ⟨c', hc'⟩ := exists_bound_polynomial_in_height c r
      refine ⟨_, c', ne P u0, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, hBOne, hBBound, hBSpec⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [ringHom_aeval_int2]; exact (hc _ H hH fun i => (h4 i).2 ι).trans hBBound
      obtain ⟨D, hDPos, ⟨z, hTraceBounds, hzSpec⟩, D1⟩ := SmoothHypersurfaces2.AuxInequalities.norm2 hr (int (fun i => (h4 i).1) P) h2 hBOne hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, hDPos, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans hBOne) r))).trans hBSpec, fun O hO => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (hkSpec.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨y', hy⟩ : ∃ y' : multiDegreeSupport s N d → O, ∀ i, O.subtype (y' i) = y i := ⟨fun i => ⟨y i, mem _ (h4 i).1⟩, fun _ => rfl⟩
      have ev : ∀ Q : MvPolynomial (multiDegreeSupport s N d) ℤ, O.subtype (aeval y' Q) = aeval y Q := fun Q => by rw [ringHom_aeval_int2, funext hy]
      obtain ⟨φ, hφ⟩ := p2 O y' fun Q q => O.subtype_injective ((ev Q).trans ((rel L y h1 Q q).trans (map_zero _).symm))
      obtain ⟨ψ, hψ⟩ := hInj O φ (by
        rw [hzSpec, ← ev] at hO
        rw [hφ]
        exact isUnit_of_valuation_mul_eq_one O _ ⟨z, mem z hTraceBounds⟩ hO)
      have hPsiEval : ∀ i, ψ (j (π (X i))) = y' i := fun i => (hψ _).trans ((hφ _).trans (aeval_X _ _))
      obtain ⟨g1, -, -, g2⟩ := (k.gen N A _ (components3 d (ofCoeffs2 fun i : multiDegreeSupport s N d => j (π (X i))))).2.2.2 O ψ
      have fa' := g2 n d a b fa
      have hSat := ((k.sat N A _).2.2.2.2.2.2 O ψ).2.2.2.1 sp
      rw [← g1] at hSat
      rw [map_components_ofCoeffs k.components3 ψ _ y' hPsiEval] at fa' hSat
      have om : ∀ t : O, O.subtype t ∈ O ∧ (IsUnit t → O.valuation (O.subtype t) = 1) := fun t => ⟨t.2, (O.valuation_eq_one_iff t).1⟩
      refine ⟨⟨fun α => ?_, α₀.1, ?_⟩, gen (components3 d (ofCoeffs2 y')), ?_, hgg N _ O _ _ fa'.2.1 hSat, fa'.2.2⟩
      · rw [← map_ofCoeffs2 O.subtype y' y hy, coeff_map]
        exact (om _).1
      · rw [((k.linearSubst4 s N L 0).2.2.2.2.1 d y).2, ← hy]
        exact (om _).2 (IsUnit.of_mul_eq_one (ψ v) (by rw [← hPsiEval, ← map_mul, un, map_one]))
      · unfold defectIdeal
        rw [← ((k.gen N O _ (components3 d (ofCoeffs2 y'))).2.2.2 L O.subtype).1, map_components_ofCoeffs k.components3 O.subtype y' y hy]
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((k.linearSubst4 s N L F).2.2.2.1 d h3.isMultihomogeneous_action).2.2.2
  have := hc L (fun α : multiDegreeSupport s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties2
