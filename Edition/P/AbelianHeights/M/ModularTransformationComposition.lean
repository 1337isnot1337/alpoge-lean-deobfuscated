/- Reading edition
Defines the composition of modular transformation data on the frame domain, and shows the
induced pullback is functorial, injective, preserves homogeneity, and preserves norms of
level-eight theta constants.
-/

module
public import P.AbelianHeights.S.ScaleGradingOfSiegelChartJacobians
public import P.AbelianHeights.T.ThetaChartTransformationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def ThetaChartTransformation.comp5 {M : ℕ} (Γ Γ' : ThetaChartTransformation g M) : ThetaChartTransformation g M :=
  have hact : ∀ τ, sourceSiegel τ → sourceSiegel (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := exists_siegelChart_point hτ 1
    rw [← hy, ← Γ'.map_eq2 y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    map_eq2 := fun x => by
      rw [Function.comp_apply, Γ.map_eq2 ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.map_eq2 x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.map_eq2 x, mul_assoc]
    hNeZero40 := fun τ hτ => mul_ne_zero (Γ'.hNeZero40 τ hτ) (Γ.hNeZero40 _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    perm3 := Γ'.perm3.trans Γ.perm3
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    slope2 := Γ'.slope2 + Γ.slope2
    offset3 := Γ'.offset3 + Γ.offset3
    preservesMembership := fun a s h => Γ.preservesMembership _ _ (Γ'.preservesMembership a s h)
    preservesRelation := fun a b h => Γ.preservesRelation _ _ (Γ'.preservesRelation a b h)
    hPerm3 := fun τ hτ a => by
      rw [Γ'.hPerm3 τ hτ a, Γ.hPerm3 _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    gradientDet_eq_det_mul := fun τ hτ E => by
      rw [Γ'.gradientDet_eq_det_mul τ hτ E, Γ.gradientDet_eq_det_mul _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    fderiv_eq2 := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((siegelChartOpen g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((siegelChartOpen g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.fderiv_eq2 x,
        Γ.fderiv_eq2 ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.map_eq2 x, pow_add, mul_pow]
      ring }

theorem ThetaChartTransformation.comp_liftLaurent {M : ℕ} (Γ Γ' : ThetaChartTransformation g M) (F : SiegelChartAlgebra g) :
    (Γ.comp5 Γ').comap7 F = Γ'.comap7 (Γ.comap7 F) :=
  rfl

private theorem twistRoot_ne_zero (M : ℕ) : thetaRootOfUnity M ≠ 0 := exp_ne_zero _

theorem ThetaChartTransformation.liftLaurent_injective {M : ℕ} (Γ : ThetaChartTransformation g M) : Function.Injective Γ.comap7 := by
  refine (injective_iff_map_eq_zero Γ.comap7).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  let x : siegelChartOpen g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ) ≠ 0
    rw [Γ.fderiv_eq2 x]
    exact mul_ne_zero (pow_ne_zero _ (twistRoot_ne_zero M)) (pow_ne_zero _ (Γ.hNeZero40 _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((siegelChartOpen g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, holomorphicAlgebra.extend2 G (Γ.map y) = 0 := by
    filter_upwards [(siegelChartOpen g).isOpen.mem_nhds x.2] with y hy
    rw [holomorphicAlgebra.extend_apply2 G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : SiegelChartAlgebra g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), holomorphicAlgebra.extend2 G z = 0 := by
    rw [← hn]
    exact hz
  refine holomorphicAlgebra.eq_zero_of_eventually_zero
    (fun y hy z hz a b ha hb hab => convex_siegel_coords hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← holomorphicAlgebra.extend_apply2 G y, hy]
  exact hz

theorem ThetaChartTransformation.liftLaurent_homogeneous {M d : ℕ} (Γ : ThetaChartTransformation g M) {F : SiegelChartAlgebra g}
    (hF : isHomogeneousInScale d F) : isHomogeneousInScale d (Γ.comap7 F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.map_eq2 x, mul_pow, mul_assoc]

theorem ThetaChartTransformation.norm_thetaLevelEight_map {M : ℕ} (Γ : ThetaChartTransformation g M) (x : siegelChartOpen g) :
    ‖fun a => (thetaGenerator M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (thetaGenerator M a).1 x‖ := by
  have hr : ‖thetaRootOfUnity M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [thetaRootOfUnity, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(thetaGenerator M a).1 x‖ =
      ‖(thetaGenerator M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : SiegelChartAlgebra g => H.1 x) (Γ.theta_constants_transform a)
    change (thetaGenerator M a).1 x =
      thetaRootOfUnity M ^ Γ.exponent a * (thetaGenerator M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (thetaGenerator M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (thetaGenerator M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end ArithmeticCore.AbelianHeights2
