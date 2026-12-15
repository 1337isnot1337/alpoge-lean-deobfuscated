/- Reading edition
Shows compatible lifts between theta-embedded covers are determined on the covers and
equivariant under conjugation, and that mutually inverse dense graphs produce a compatible
real linear isomorphism.
-/

import P.Periods.T.ThetaCoverGraphLinearLift

namespace PeriodLatticeRealization

open Transcendence.K Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : ThetaEmbeddedCover g q m C Γ} {Y' : ThetaEmbeddedCover g q m' C' Γ}
  {S : Set (C × C')}

private theorem eventually_eval_ne_zero {Q : MvPolynomial (Fin m) ℂ} (h : eval (Y.coord10 0) Q ≠ 0) :
    ∀ᶠ a in 𝓝 0, eval (Y.coord10 a) Q ≠ 0 := by
  have c : Continuous Y.coord10 := continuous_pi fun i =>
    (IsHolomorphicAtIdentity.continuous2 (Y.coverSpec.isTheta i).1).comp (continuous_const_smul 16)
  exact ((MvPolynomial.continuous_eval Q).comp c).continuousAt.eventually_ne h

private theorem ne_zero_of_eq_mul {ι : Type} {x y : ι → ℂ} {c : ℂ} (h : ∀ i, x i = c * y i) {i} (k : x i ≠ 0) :
    c ≠ 0 := by
  rintro rfl
  exact k (by rw [h, zero_mul])

private theorem exists_galois_twist_eval {σ : Γ} {a b : V (Fin g)} (k : Y.action σ (Y.cover.map a) = Y.cover.map b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d →
      σ.1 (eval (Y.coord10 a) Q) = c * eval (Y.coord10 b) (map (σ.1 : ℂ →+* ℂ) Q) := by
  obtain ⟨c, hc⟩ := ThetaEmbeddedCover.action_eq_iff_proportional.1 k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ThetaEmbeddedCover.point_coordinates_ne_zero (Y := Y) a)
  refine ⟨c ^ d, pow_ne_zero _ (ne_zero_of_eq_mul hc (i := i) ((map_ne_zero σ.1).2 hi)), fun Q hQ => ?_⟩
  rw [← eval_smul_of_isHomogeneous13 (hQ.map _), ← funext hc]
  exact map_eval (σ.1 : ℂ →+* ℂ) (Y.coord10 a) Q

private theorem matchesPackedMasks_map_conj (h : Y.IsGoodCorrespondence Y' d S) {G} (hG : Y.ValuesConjugate Y' d S G) (σ : Γ) :
    Y.ValuesConjugate Y' d S fun i => map (σ.1 : ℂ →+* ℂ) (G i) := by
  refine ⟨fun i => (hG.1 i).map _, ?_, fun a a' ha => ?_⟩
  · obtain ⟨i, hi⟩ := hG.2.1
    obtain ⟨c, -, hc⟩ := exists_galois_twist_eval (Y := Y) (d := d) (σ := σ) (a := 0) (b := 0) (by simp)
    refine ⟨i, fun k => hi ?_⟩
    rw [← map_eq_zero σ.1, hc _ (hG.1 i), k, mul_zero]
  · have hs := h.bounded_images_form_sublattice σ⁻¹ _ ha
    obtain ⟨b, hb⟩ := Y.cover.surjective (Y.action σ⁻¹ (Y.cover.map a))
    obtain ⟨b', hb'⟩ := Y'.cover.surjective (Y'.action σ⁻¹ (Y'.cover.map a'))
    rw [← hb, ← hb'] at hs
    obtain ⟨c, hc⟩ := hG.2.2 b b' hs
    obtain ⟨c₁, h₀, h₁⟩ := exists_galois_twist_eval (Y := Y) (d := d) (σ := σ) (a := b) (b := a)
      (by rw [hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    obtain ⟨c₂, h₂⟩ := (ThetaEmbeddedCover.action_eq_iff_proportional (Y := Y') (σ := σ) (a := b') (b := a')).1
      (by rw [hb', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    refine ⟨c₁⁻¹ * (σ.1 c * c₂), fun i => ?_⟩
    rw [mul_assoc, mul_assoc, ← h₂, ← map_mul, ← hc, h₁ _ (hG.1 i), inv_mul_cancel_left₀ h₀]

private theorem eval_cross_mul_eq (h : Y.IsGoodCorrespondence Y' d S) {G H} (hG : Y.ValuesConjugate Y' d S G) (hH : Y.ValuesConjugate Y' d S H) (a i j) :
    eval (Y.coord10 a) (G i) * eval (Y.coord10 a) (H j) =
      eval (Y.coord10 a) (G j) * eval (Y.coord10 a) (H i) := by
  have := h.dense (d + d) (by unfold densityDegreeBound; omega) (G i * H j - G j * H i)
    (((hG.1 i).mul (hH.1 j)).sub ((hG.1 j).mul (hH.1 i))) (fun b ⟨p, hp, e⟩ => ?_) a
  · simpa only [map_sub, map_mul, sub_eq_zero] using this
  · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
    have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
    obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
    obtain ⟨c', hc'⟩ := hH.2.2 b b' hp'
    simp only [map_sub, map_mul, hc, hc']
    ring

private theorem cover_map_eq_of_graph (h : Y.IsGoodCorrespondence Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.ValuesConjugate Y' d S G) (hH : Y.ValuesConjugate Y' d S H) (hClosure27 : Y.ValuesConjugate Y' d (Y.correspondenceGraph Y' U) G)
    (hInverse11 : Y.ValuesConjugate Y' d (Y.correspondenceGraph Y' W) H) (a) : Y'.cover.map (U a) = Y'.cover.map (W a) := by
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  refine DFunLike.congr_fun (add_hom_eq_of_eventually_eq_near_zero (u := Y'.cover.map.comp U.toAddMonoidHom)
    (v := Y'.cover.map.comp W.toAddMonoidHom) ?_) a
  filter_upwards [eventually_eval_ne_zero hi, eventually_eval_ne_zero hj] with b hb hb'
  change Y'.cover.map (U b) = Y'.cover.map (W b)
  obtain ⟨c, hc⟩ := hClosure27.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hInverse11.2.2 b (W b) ⟨b, rfl⟩
  refine ThetaEmbeddedCover.cover_eq_iff_proportional.2 ((exists_scalar_iff_cross_mul_eq (ThetaEmbeddedCover.point_coordinates_ne_zero _)).2 fun r s => ?_)
  have := eval_cross_mul_eq h hG hH b r s
  rw [hc, hc, hc', hc'] at this
  apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_eq_mul hc hb) (ne_zero_of_eq_mul hc' hb'))
  linear_combination this

theorem ThetaEmbeddedCover.IsGoodCorrespondence.exists_compatible_lift2 (h : Y.IsGoodCorrespondence Y' d S) :
    ∃ U G, Y.IsCompatibleLift2 Y' U ∧ Y.ValuesConjugate Y' d S G ∧ Y.ValuesConjugate Y' d (Y.correspondenceGraph Y' U) G := by
  obtain ⟨G, hG⟩ := h.galoisStable
  obtain ⟨U, lin, ker, hU⟩ := h.exists_linear_period_map hG
  refine ⟨U, G, ⟨lin, ker, fun σ n a a' _ _ k => ?_⟩, hG, hU⟩
  obtain ⟨W, -, -, hW⟩ := h.exists_linear_period_map (matchesPackedMasks_map_conj h hG σ)
  have e := cover_map_eq_of_graph h hG (matchesPackedMasks_map_conj h hG σ) hU hW
  let Φ : C →+ C' := Y.cover.map.liftOfSurjective Y.cover.surjective
    ⟨Y'.cover.map.comp U.toAddMonoidHom, fun x hx => ker x hx⟩
  have hΦ : ∀ x, Φ (Y.cover.map x) = Y'.cover.map (U x) := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  obtain ⟨i, hi⟩ := hG.2.1
  rw [← hΦ a', ← k]
  refine DFunLike.congr_fun (add_hom_eq_of_eventually_eq_near_zero
    (u := (Y'.action σ).toAddMonoidHom.comp (Y'.cover.map.comp U.toAddMonoidHom))
    (v := Φ.comp ((Y.action σ).toAddMonoidHom.comp Y.cover.map)) ?_) a
  filter_upwards [eventually_eval_ne_zero hi] with b hb
  obtain ⟨b', hb'⟩ := Y.cover.surjective (Y.action σ (Y.cover.map b))
  change Y'.action σ (Y'.cover.map (U b)) = Φ (Y.action σ (Y.cover.map b))
  rw [← hb', hΦ, e b']
  obtain ⟨c, hc⟩ := hU.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hW.2.2 b' (W b') ⟨b', rfl⟩
  obtain ⟨c₁, -, h₁⟩ := exists_galois_twist_eval (d := d) hb'.symm
  have c₀ : σ.1 c ≠ 0 := (map_ne_zero σ.1).2 (ne_zero_of_eq_mul hc hb)
  refine ThetaEmbeddedCover.action_eq_iff_proportional.2 ⟨(σ.1 c)⁻¹ * (c₁ * c'), fun j => ?_⟩
  rw [mul_assoc, mul_assoc, ← hc', ← h₁ _ (hG.1 j), hc, map_mul, inv_mul_cancel_left₀ c₀]

private theorem eq_zero_of_cover_map_zero {W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ a, Y.cover.map (W a) = 0) :
    W = 0 := by
  have key : ∀ x : ℝ, (∀ t : ℝ, ∃ z : ℤ, t * x = z) → x = 0 := by
    intro x hx
    by_contra x₀
    obtain ⟨z, hz⟩ := hx (2 * x)⁻¹
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℝ) = 1 := by rw [← hz]; field_simp
      exact_mod_cast this
    omega
  refine LinearMap.ext fun a => Prod.ext (funext fun i => key _ fun t => ?_) (funext fun i => key _ fun t => ?_)
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.1 i, by simpa [localShiftPoint] using congrArg (fun v => v.1 i) hl⟩
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.2 i, by simpa [localShiftPoint] using congrArg (fun v => v.2 i) hl⟩

private theorem comp_eq_id_of_graph (h : Y.IsGoodCorrespondence Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.ValuesConjugate Y' d S G) (hH : Y'.ValuesConjugate Y d (Prod.swap ⁻¹' S) H) (hClosure27 : Y.ValuesConjugate Y' d (Y.correspondenceGraph Y' U) G)
    (hInverse11 : Y'.ValuesConjugate Y d (Y'.correspondenceGraph Y W) H) : W ∘ₗ U = LinearMap.id := by
  have ev : ∀ (x : Fin m → ℂ) i, eval x (aeval G (H i)) = eval (fun j => eval x (G j)) (H i) := fun x i => by
    rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact aeval_bind₁ ..
  have minor : ∀ a i j, eval (Y.coord10 a) (aeval G (H i)) * Y.coord10 a j =
      eval (Y.coord10 a) (aeval G (H j)) * Y.coord10 a i := fun a i j => by
    have := h.dense (d * d + 1) (by unfold densityDegreeBound; omega) (aeval G (H i) * X j - aeval G (H j) * X i)
      ((((hH.1 i).aeval G hG.1).mul (isHomogeneous_X _ j)).sub (((hH.1 j).aeval G hG.1).mul (isHomogeneous_X _ i)))
      (fun b ⟨p, hp, e⟩ => ?_) a
    · simpa only [map_sub, map_mul, sub_eq_zero, eval_X] using this
    · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
      have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
      obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
      obtain ⟨c', hc'⟩ := hH.2.2 b' b hp'
      simp only [map_sub, map_mul, eval_X, ev, hc, eval_smul_of_isHomogeneous13 (hH.1 _), hc']
      ring
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  have h₀ : eval (Y.coord10 0) (aeval G (H j)) ≠ 0 := by
    obtain ⟨c, hc⟩ := hClosure27.2.2 0 (U 0) ⟨0, rfl⟩
    simp only [ev, hc, eval_smul_of_isHomogeneous13 (hH.1 _), map_zero]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_eq_mul hc hi)) hj
  have e : Y.cover.map.comp (W ∘ₗ U).toAddMonoidHom = Y.cover.map := by
    refine add_hom_eq_of_eventually_eq_near_zero ?_
    filter_upwards [eventually_eval_ne_zero h₀] with b hb
    obtain ⟨c, hc⟩ := hClosure27.2.2 b (U b) ⟨b, rfl⟩
    obtain ⟨c', hc'⟩ := hInverse11.2.2 (U b) (W (U b)) ⟨U b, rfl⟩
    have hEvalComp : ∀ r, eval (Y.coord10 b) (aeval G (H r)) = c ^ d * c' * Y.coord10 (W (U b)) r := fun r => by
      simp only [ev, hc, eval_smul_of_isHomogeneous13 (hH.1 _), hc', mul_assoc]
    refine ThetaEmbeddedCover.cover_eq_iff_proportional.2 ((exists_scalar_iff_cross_mul_eq (ThetaEmbeddedCover.point_coordinates_ne_zero _)).2 fun r s => ?_)
    have := minor b r s
    rw [hEvalComp, hEvalComp, mul_assoc, mul_assoc _ _ (Y.coord10 b r)] at this
    exact mul_left_cancel₀ (ne_zero_of_eq_mul hEvalComp hb) this
  rw [← sub_eq_zero]
  refine eq_zero_of_cover_map_zero (Y := Y) fun a => ?_
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun e a

theorem ThetaEmbeddedCover.IsGoodCorrespondence.exists_differential_equiv_rat (h : Y.IsGoodCorrespondence Y' d S) (h' : Y'.IsGoodCorrespondence Y d (Prod.swap ⁻¹' S)) :
    ∃ U : V (Fin g) ≃ₗ[ℝ] V (Fin g), Y.IsCompatibleLift2 Y' U ∧ Y'.IsCompatibleLift2 Y U.symm := by
  obtain ⟨U, G, hU, hG, hClosure27⟩ := h.exists_compatible_lift2
  obtain ⟨W, H, hW, hH, hInverse11⟩ := h'.exists_compatible_lift2
  exact ⟨LinearEquiv.ofLinearMap U W (comp_eq_id_of_graph h' hH hG hInverse11 hClosure27) (comp_eq_id_of_graph h hG hH hClosure27 hInverse11), hU, hW⟩

end PeriodLatticeRealization
