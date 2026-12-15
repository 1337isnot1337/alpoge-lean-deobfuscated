/- Reading edition
Proves that a form satisfying the model condition, with good local behaviour at every
prime outside a finite set S, admits a unit scaling and linear change of variables giving
a globally bounded model.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.V.ValuationUnitsAndLogarithmicBounds

set_option autoImplicit false
namespace ProjectiveVarieties2.E
open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces2

theorem exists_global_minimal_model : DirectionsIncluded → ArithmeticToolkit → GoodModelOutsideSet := by
  classical
  intro primary hOptionElim
  have formLaws := primary.toFormLaws
  have interleave := primary.heightInput
  have sh := primary.sizeHeightComparison
  have ge := primary.combineInputs
  have hFieldAux := primary.pointCriterion
  have hSetEq := primary.separationCriterion
  have sz := primary.reductionLemma2
  obtain ⟨c, cc, hcSpec⟩ := hOptionElim.localApproximation
  refine ⟨fun σ₀ => c σ₀ + c σ₀ + 1, Computable.succ.comp ((hOptionElim.addClosure c c).2 cc cc).1,
    fun σ₀ s N n d a b K _ _ F₀ hF0Prop a0 hF₀ S hM hFinal => ?_⟩
  have g1 := hcSpec σ₀ N (by omega) K
  have g2 := hcSpec σ₀ 1 (by omega) K
  obtain ⟨c₃, h3⟩ := primary.eq_one_of_inertia_finite_order s N n d a b (Module.finrank ℚ K)
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  obtain ⟨-, D1, -⟩ := LocalEquivalenceHeightBounds.norm2 S
  obtain ⟨hPrimaryK, hSecondK⟩ := interleave.2 K
  have comb : ∀ (F : MultiForm s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * linearSubst4 γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * linearSubst4 (g⁻¹ * γ).val (C (u : K) * linearSubst4 g.val F) := fun F u α g γ => by
    rw [(formLaws.linearSubst4 s N K _).2.2.1, (formLaws.linearSubst4 s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, D_one_pos, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      HasGoodSmoothReduction n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.isMultihomogeneous_action (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, hRest⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (hRest ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, D_one_pos, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) le_rfl (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, D_one_pos, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM hFinal
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * linearSubst4 γ.val F₀ = C (α : K) * linearSubst4 γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(formLaws.linearSubst4 s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM hFinal e1
  have hIdAct : C ((1 : Kˣ) : K) * linearSubst4 (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (formLaws.linearSubst4 s N K F).1]
  have hCastIntegral := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have interp := fun u g => (((ge s N n d a b K _).1 (hCastIntegral g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := LocalEquivalenceHeightBounds.exists_finite_exceptional_primes ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → HasGoodModelAt n d a b (v.valuation K).valuationSubring (C (u : K) * linearSubst4 g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := hFinal v m'
    obtain ⟨u, hu⟩ := ((hFieldAux s N n d a b K (v.valuation K).valuationSubring _ (hCastIntegral g).isMultihomogeneous_action).1 (hCastIntegral g).ne).1
    rw [← (hFieldAux s N n d a b K ⊤ F hF.isMultihomogeneous_action).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ (Nat.cast_ne_zero.2 D_one_pos.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← hIdAct] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (hSetEq s N n d a b K _ _ _ _ a0 hF.pos (interp u g).isMultihomogeneous_action ⟨hu, h⟩ w).1
  choose u g hUnit19 three_le_two_pow_I_one using ch
  obtain ⟨σ, hσ⟩ := LocalEquivalenceHeightBounds.exists_units_to_gl_one_with_ratio K
  obtain ⟨γ, t, t0, htEq, ht⟩ := g1 S₀ g fun v m => (hUnit19 v m).2
  obtain ⟨γ', t', htNew, tl', ht'⟩ := g2 S₀ (fun v => σ (u v)) fun v m => (congrArg σ (hUnit19 v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 htNew, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul htEq tl' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans htEq)).trans
      (hOptionElim.heightBound19 _ _ _ 0 0 _ 0 Module.finrank_pos D1).2.2.2.1
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := hPrimaryK O
  · exact ((hFieldAux s N n d a b K ⊤ F hF.isMultihomogeneous_action).2.2 (((hFieldAux s N n d a b K ⊤ F hF.isMultihomogeneous_action).1 hF.ne).2 hM)).2.1 _ γ
      (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, hpSpec⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ o
  obtain ⟨p1, p2⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((hFieldAux s N n d a b K _ _ (interp (u v) (g v)).isMultihomogeneous_action).2.2 (three_le_two_pow_I_one v fun m => hSecondK S v m hpSpec)).2.1 _ _
    (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ (Units.ne_zero _) (mm _ w.1) (LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ p1 (mm _ (ht v i j).2)

end ProjectiveVarieties2.E
