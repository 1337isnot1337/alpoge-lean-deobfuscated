/- Reading edition
Gives a lower bound for height growth under maps on sets in general position, finds
bounded layered coefficients for parametrized conics, and transports conic
parametrizations along map steps.
-/

import P.AdditionalResults.L.LayeredBinaryFormCoefficientSystems

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.T
open SupplementaryConditions.K
open ArithmeticBackground (Qbar)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (CoordSpace K N)}

variable [NumberField K] {σ : K →+* Qbar} {U V : ℝ}
theorem height_growth_lower_bound {f : HomogeneousSelfMap K N e} (e1 : 1 ≤ e) (h : f.MapsToProj X Y) (g : GeneralPosition2 (2 * (SupplementaryConditions.X.hMeasB N e + e)) X) (a : ActiveKeysBounded U X)
    (b : ActiveKeysBounded U Y) {z : CoordSpace Qbar N} (z0 : z ≠ 0) : e * absLogHeight2 z ≤ absLogHeight2 ((f.map σ).act2 z) + constantLift N (SupplementaryConditions.X.hMeasB N e + e) * (U + 1) := by
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := exists_numberField_model σ z
  rw [show (f.map (j.comp s)).act2 (j ∘ z) = j ∘ (f.map s).act2 z from funext fun i =>
    (congrArg _ (map_map s j _).symm).trans (eval_map_comp2 _ _ _), SupplementaryConditions.X.absHeight_of_numberField, SupplementaryConditions.X.absHeight_of_numberField]
  exact height_map_lower_bound (fun i => by
      obtain ⟨A, -, w⟩ := SupplementaryConditions.X.finite_span_of_slot_degree_bounds (f.map s) e1 (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s) ((generalPosition_image_iff s).2 g) (a.map s) (b.map s)
    fun w => z0 (by rw [w]; exact funext fun _ => map_zero j)
theorem exists_bounded_layered_coeffs (C : ParametrizedPlaneCurve σ m) {X : Set (CoordSpace K 1)} (hGeneral : GeneralPosition2 (2 * m) X) (a : ActiveKeysBounded V X) (g : GL (Fin 3) Qbar) (topColumn : 0 ≤ U)
    (b : ∀ t ∈ X, absLogHeight2 (g.1 *ᵥ C.point2 (σ ∘ t)) ≤ U) : ∃ (c : LayeredIndex m → Qbar) (r : Qbar), r ≠ 0 ∧
      (∀ t, (fun i => eval t (combinedForm c i)) = r • g.1 *ᵥ C.point2 t) ∧
      absLogHeight2 c ≤ 3 * (m + 1) ^ 2 * (U + m * V) + (3 * (m + 1) ^ 2) ^ 2 := by
  obtain ⟨L, _, _, j, s, G, rfl, hG⟩ := exists_numberField_model σ fun p : _ × _ => g.1 p.1 p.2
  choose c hc using fun i => exists_monomial_expansion2 (IsHomogeneous.sum Finset.univ _ _ fun l _ => ((C.hom.1 l).map s).C_mul (G (i, l)))
  have e : ∀ t i, eval t (combinedForm (j ∘ Function.uncurry c) i) = (g.1 *ᵥ C.point2 t) i := fun t i => by
    rw [← map_layeredForm, show combinedForm (Function.uncurry c) i = _ from hc i]
    simp only [map_sum, map_mul, map_C, eval_C, eval₂_map, show ∀ p, j (G p) = _ from congrFun hG, eval_map]
    rfl
  have ev : ∀ (c : LayeredIndex m → L) (t : CoordSpace K 1) i, eval (j.comp s ∘ t) (combinedForm (j ∘ c) i) =
      j (∑ μ, c (i, μ) * eval (s ∘ t) (combinedGeneratorSystem L 1 m μ)) := fun c t i => by
    rw [← map_layeredForm]; exact (eval_map_comp2 j _ (s ∘ t)).trans (by simp [combinedForm, smul_eval])
  have ne : ∀ t, t ≠ 0 → g.1 *ᵥ C.point2 t ≠ 0 := fun t h => HomogeneousSelfMap.arithmeticAction_of_gl g _ ▸ (HomogeneousSelfMap.ratio_scalar_descends g).arithmeticAction_ne_zero fun z =>
    h (C.hTrivialZero t (congrFun z))
  obtain ⟨v, v1, v2, v3⟩ := small (fun p : X × Fin 3 × Fin 3 => realPeriodCoords (fun i => ∑ μ, c i μ * eval (s ∘ p.1.1) (combinedGeneratorSystem L 1 m μ))
    (fun μ => eval (s ∘ p.1.1) (combinedGeneratorSystem L 1 m μ)) p.2.1 p.2.2) (J := U + m * V) (by have := a.nonneg2 hGeneral; positivity)
    (fun p => (logHouse_cross_le _ _ _ _).trans (add_le_add ((SupplementaryConditions.X.absHeight_of_numberField j _).symm.trans_le ((congrArg absLogHeight2 (funext fun i =>
      (ev (Function.uncurry c) _ i).symm.trans (e _ i))).trans_le (b _ p.1.2))) ((logHouse_monomials_le _ (a.map s _ ⟨_, p.1.2, rfl⟩).1).trans
      (mul_le_mul_of_nonneg_left (a.map s _ ⟨_, p.1.2, rfl⟩).2 m.cast_nonneg))))
    (LinearMap.pi fun i => Fintype.linearCombination L (combinedGeneratorSystem L 1 m) ∘ₗ LinearMap.funLeft L L (Prod.mk i))
    ⟨Function.uncurry c, fun z => ne 1 one_ne_zero (funext fun i => by
      rw [← e, ← map_layeredForm, show combinedForm (Function.uncurry c) i = 0 from congrFun z i, map_zero, map_zero]; rfl),
      fun p => (cross_dotProduct_eq _ _ _ _ _).trans (sub_eq_zero.2 (mul_comm _ _))⟩
  have u := fun i => ((HomogeneousSelfMap.ratio_scalar_descends g⁻¹).hom i).aeval _ (layeredForm_isHomogeneous (j ∘ v))
  rw [mul_one] at u
  have w : ∀ t i, eval t (bind₁ (combinedForm (j ∘ v)) ((HomogeneousSelfMap.ratio_scalar_descends g⁻¹).F i)) = (g⁻¹.1 *ᵥ fun i => eval t (combinedForm (j ∘ v) i)) i :=
    fun t i => (eval_compose _ _ _).trans (congrFun (HomogeneousSelfMap.arithmeticAction_of_gl _ _) i)
  obtain ⟨r, hr⟩ := exists_scalar_of_cross_relations C u fun i l => sub_eq_zero.1 (generalPosition_iff.1 ((generalPosition_image_iff (j.comp s)).2 hGeneral) _ _
    ((((C.hom.1 i).map _).mul (u l)).sub (((C.hom.1 l).map _).mul (u i))) (two_mul m).ge (by
      rintro _ ⟨t, x, rfl⟩
      obtain ⟨n, hn⟩ := Function.ne_iff.1 (HomogeneousSelfMap.arithmeticAction_of_gl g _ ▸ (HomogeneousSelfMap.ratio_scalar_descends g).arithmeticAction_ne_zero (pointToModel_ne_zero2 C (a t x).1))
      have : (fun i => eval (j.comp s ∘ t) (combinedForm (j ∘ v) i)) = (eval (j.comp s ∘ t) (combinedForm (j ∘ v) n) /
          (g.1 *ᵥ C.point2 (j.comp s ∘ t)) n) • g.1 *ᵥ C.point2 (j.comp s ∘ t) := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn, ← e, ← e, ev, ev, ev, ev, ← map_mul, ← map_mul]
        exact congrArg j ((mul_comm _ _).trans ((sub_eq_zero.1 ((cross_dotProduct_eq _ _ _ _ _).symm.trans (v2 (⟨t, x⟩, n, i)))).trans
          (mul_comm _ _)))
      simp only [map_sub, map_mul, aeval_eq_bind₁, w, this, mulVec_smul, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map,
        Pi.smul_apply, smul_eq_mul, ParametrizedPlaneCurve.point2]
      ring))
  have k : ∀ t, (fun i => eval t (combinedForm (j ∘ v) i)) = r • g.1 *ᵥ C.point2 t := fun t => by
    rw [← mulVec_smul, show r • C.point2 t = _ from funext fun i => ((w t i).symm.trans ((congrArg _ (hr i)).trans (by
      rw [map_mul, eval_C, eval_map]; rfl))).symm, mulVec_mulVec, g.mul_inv, one_mulVec]
  refine ⟨j ∘ v, r, fun z => v1 (funext fun i => map_injective j j.injective ((map_layeredForm j v i).trans
    (MvPolynomial.funext fun t => by simpa [z] using congrFun (k t) i))), k, (SupplementaryConditions.X.absHeight_of_numberField j v).trans_le ?_⟩
  simpa [logHouse] using v3
omit [NumberField K] in
theorem q_dvd_of_associated_map {m' : ℕ} (C : ParametrizedPlaneCurve σ m) (C' : ParametrizedPlaneCurve σ m') (h : Associated (map σ C.q) (map σ C'.q)) : C.q ∣ C'.q := by
  obtain ⟨u, h⟩ := h
  obtain ⟨r, -, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  obtain ⟨μ, n⟩ := ne_zero_iff.1 C.prime.ne_zero
  refine ⟨MvPolynomial.C (C'.q.coeff μ / C.q.coeff μ), map_injective σ σ.injective ?_⟩
  rw [map_mul, map_C, map_div₀, ← coeff_map, ← coeff_map, ← h, e, mul_comm _ (MvPolynomial.C r), coeff_C_mul,
    mul_div_cancel_right₀ _ n, mul_comm]
theorem exists_scalar_transport_step {δ b D n J : ℕ} {f : ProjectiveEndomorphism K δ} (C : PreperiodicCurveChain f σ b D n J) {j : ℕ} (h : j < J) (t : CoordSpace Qbar 1) :
    ∃ c : Qbar, (C.C (j + 1)).point2 (((C.φ j).map σ).act2 t) = c • f.up σ ((C.C j).point2 t) :=
  let ⟨c, e⟩ := (C.step j h).2.2.2
  ⟨σ c, funext fun i => by
    have := congrArg (eval₂Hom σ t) (e i)
    simp only [map_mul, eval₂Hom_bind₁, eval₂Hom_C, coe_eval₂Hom] at this
    exact Eq.trans (congrArg (eval₂ σ · _) (funext fun l => eval_map _ _ _)) this⟩

end SupplementaryConditions.T
