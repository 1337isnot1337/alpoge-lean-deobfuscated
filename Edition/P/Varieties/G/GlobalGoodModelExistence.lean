/- Reading edition
Assembles form laws, valuation integrality criteria, size height comparison, the main
height statement, nice form invariance, good model rigidity, shift chain conditions and
code size bounds to prove global good models exist.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.V.ValuationUnitsAndLogarithmicBounds

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces2

theorem global_good_model_exists :
    FormLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → SmoothHypersurfaces2.SizeHeightComparison → SmoothHypersurfaces2.BoundedMatrixApproximation → NiceFormInvariance → GoodModelLaws → GoodModelRigidity → ShiftChainCondition → FoundationalBounds → GlobalGoodModelExists := by
  classical
  intro definedOverBounded interleave sh existsGlConj ge coordinateTransforms isFormulaSetEq ta sz s N n d a b r a0
  obtain ⟨c₁, g1⟩ := existsGlConj N r
  obtain ⟨c₂, g2⟩ := existsGlConj 1 r
  obtain ⟨c₃, h3⟩ := ta s N n d a b r
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  refine ⟨c₁ * c₂ + (c₁ + c₂), fun K _ _ hr S F₀ hF₀ hM hBound => ?_⟩
  obtain ⟨-, D1, -⟩ := LocalEquivalenceHeightBounds.norm2 S
  obtain ⟨hPrimaryK, hSecondK⟩ := interleave.2 K
  have comb : ∀ (F : MultiForm s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * linearSubst4 γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * linearSubst4 (g⁻¹ * γ).val (C (u : K) * linearSubst4 g.val F) := fun F u α g γ => by
    rw [(definedOverBounded.linearSubst4 s N K _).2.2.1, (definedOverBounded.linearSubst4 s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, hDPos16, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      HasGoodSmoothReduction n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.isMultihomogeneous_action (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, hRest⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (hRest ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, hDPos16, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) hr.le (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, hDPos16, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM hBound
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * linearSubst4 γ.val F₀ = C (α : K) * linearSubst4 γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(definedOverBounded.linearSubst4 s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM hBound e1
  have hIdAct : C ((1 : Kˣ) : K) * linearSubst4 (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (definedOverBounded.linearSubst4 s N K F).1]
  have hCastIntegral := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have interp := fun u g => (((ge s N n d a b K _).1 (hCastIntegral g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := LocalEquivalenceHeightBounds.exists_finite_exceptional_primes ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → HasGoodModelAt n d a b (v.valuation K).valuationSubring (C (u : K) * linearSubst4 g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := hBound v m'
    obtain ⟨u, hu⟩ := ((coordinateTransforms s N n d a b K (v.valuation K).valuationSubring _ (hCastIntegral g).isMultihomogeneous_action).1 (hCastIntegral g).ne).1
    rw [← (coordinateTransforms s N n d a b K ⊤ F hF.isMultihomogeneous_action).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ (Nat.cast_ne_zero.2 hDPos16.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← hIdAct] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (isFormulaSetEq s N n d a b K _ _ _ _ a0 hF.pos (interp u g).isMultihomogeneous_action ⟨hu, h⟩ w).1
  choose u g hUnitSpec7 three_le_two_pow_I_one using ch
  obtain ⟨σ, hσ⟩ := LocalEquivalenceHeightBounds.exists_units_to_gl_one_with_ratio K
  obtain ⟨γ, t, t0, htSpec, ht⟩ := g1 K hr S₀ g fun v m => (hUnitSpec7 v m).2
  obtain ⟨γ', t', htPrimeNe, tl', ht'⟩ := g2 K hr S₀ (fun v => σ (u v)) fun v m => (congrArg σ (hUnitSpec7 v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 htPrimeNe, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul htSpec tl' (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 le_self_add) (pow_le_pow_right₀ D1 le_add_self) (by positivity) (Nat.cast_nonneg _)
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := hPrimaryK O
  · exact ((coordinateTransforms s N n d a b K ⊤ F hF.isMultihomogeneous_action).2.2 (((coordinateTransforms s N n d a b K ⊤ F hF.isMultihomogeneous_action).1 hF.ne).2 hM)).2.1 _ γ
      (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, hpSpec⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ o
  obtain ⟨p1, p2⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((coordinateTransforms s N n d a b K _ _ (interp (u v) (g v)).isMultihomogeneous_action).2.2 (three_le_two_pow_I_one v fun m => hSecondK S v m hpSpec)).2.1 _ _
    (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ (Units.ne_zero _) (mm _ w.1) (LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ p1 (mm _ (ht v i j).2)

end ProjectiveVarieties2
