import RationalAbc.Lifts.OrthogonalCones
import RationalAbc.ProfilePlane

/-!
# Realizing the two profile directions from pairings

In one direction the cone pairing is the integral of the product of
the profiles. Two different directions pair to zero. We deduce the
distance formula from these facts, including closure of each direction
under scaling and box addition. The directions themselves and the
splitting of the interpolant remain geometric inputs.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p : ℕ} {a b : ℝ → ℝ≥0}

-- Project 11 · P.M13756 · lines 81–82
theorem ValidProfile.add (ha : ValidProfile p a) (hb : ValidProfile p b) : ValidProfile p (a + b) := by
  obtain ⟨A, hA⟩ := ha.2
  obtain ⟨B, hB⟩ := hb.2
  refine ⟨ha.1.add hb.1, A + B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hA ⟨μ, hμ, rfl⟩) (hB ⟨μ, hμ, rfl⟩)

-- Project 11 · P.M08575 · lines 94–100
/-- On the support of the measure, the density is at most one. -/
theorem ValidProfile.integrable_product (ha : ValidProfile p a) (hb : ValidProfile p b) :
    Integrable (fun μ => (a μ * b μ : ℝ)) (logMeasure p) := by
  obtain ⟨A, hA⟩ := ha.2
  obtain ⟨B, hB⟩ := hb.2
  have ma := ha.1
  have mb := hb.1
  rw [logMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine Integrable.of_bound (C := (A * B : ℝ)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Set.Ico 1 (p : ℝ)) from measurableSet_Ico)] with μ hμ
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans hμ.1)), smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (zero_le_one.trans hμ.1)) (by positivity))]
  refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hμ.1)).trans ?_
  exact mul_le_mul (NNReal.coe_le_coe.mpr (hA ⟨μ, hμ, rfl⟩))
    (NNReal.coe_le_coe.mpr (hB ⟨μ, hμ, rfl⟩)) (by positivity) (by positivity)

-- Project 11 · P.M13756 · lines 156–158
/-- One fixed nonzero direction, with the archived measure specialized
to the logarithmic measure used by the level construction. -/
structure ProfileDirection (p : ℕ) (Z : Type) [MetricSpace Z] [MetricCone Z] where
  point : (ℝ → ℝ≥0) → Z
  pairing : ∀ {a b}, ValidProfile p a → ValidProfile p b →
    coneInner (point a) (point b) = ∫ μ, (a μ * b μ : ℝ) ∂logMeasure p

namespace ProfileDirection

variable {Z : Type} [MetricSpace Z] [MetricCone Z] (D : ProfileDirection p Z)

-- Project 11 · P.M08575 · lines 104–105
theorem point_zero : D.point 0 = 0 := by
  have h0 : ValidProfile p 0 := ValidProfile.const 0
  have h := D.pairing h0 h0
  rw [coneInner_self, coneNorm] at h
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp (by simpa using h))

-- Project 11 · P.M08575 · lines 106–112
theorem dist_sq (ha : ValidProfile p a) (hb : ValidProfile p b) :
    dist (D.point a) (D.point b) ^ 2 = ∫ μ, ((a μ : ℝ) - b μ) ^ 2 ∂logMeasure p := by
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, D.pairing ha ha, D.pairing hb hb, D.pairing ha hb,
    ← integral_add (ha.integrable_product ha) (hb.integrable_product hb), ← integral_const_mul]
  exact (integral_sub ((ha.integrable_product ha).add (hb.integrable_product hb))
    ((ha.integrable_product hb).const_mul 2)).symm.trans
      (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))

variable [HadamardSpace Z]

-- Project 11 · P.M13756 · lines 137–139
-- Here homogeneity follows by testing the squared distance against the Gram formula.
theorem point_smul (ha : ValidProfile p a) (c : ℝ≥0) : D.point (c • a) = c • D.point a := by
  have lin {u : ℝ → ℝ≥0} (hu : ValidProfile p u) :
      coneInner (D.point (c • a)) (D.point u) = c * coneInner (D.point a) (D.point u) := by
    rw [D.pairing (ha.smul c) hu, D.pairing ha hu, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun μ => by simp [mul_assoc])
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, coneNorm_smul, ← coneInner_self, lin (ha.smul c),
    coneInner_comm (D.point a) (D.point (c • a)), lin ha, coneInner_smul_right, lin ha, coneInner_self]
  ring

-- Project 11 · P.M13756 · lines 150–152
-- Testing against the proposed sum and both summands identifies the box sum.
theorem point_add (ha : ValidProfile p a) (hb : ValidProfile p b) :
    D.point (a + b) = D.point a ⊞₂ D.point b := by
  have lin {u : ℝ → ℝ≥0} (hu : ValidProfile p u) :
      coneInner (D.point u) (D.point (a + b)) = coneInner (D.point u) (D.point a) + coneInner (D.point u) (D.point b) := by
    rw [D.pairing hu (ha.add hb), D.pairing hu ha, D.pairing hu hb,
      ← integral_add (hu.integrable_product ha) (hu.integrable_product hb)]
    exact integral_congr_ae (.of_forall fun μ => by simp [mul_add])
  have sq : coneNorm (D.point (a + b)) ^ 2 = coneNorm (D.point a ⊞₂ D.point b) ^ 2 := by
    rw [← coneInner_self, lin (ha.add hb), coneInner_comm (D.point (a + b)) (D.point a),
      coneInner_comm (D.point (a + b)) (D.point b),
      lin ha, lin hb, coneInner_self, coneInner_self, coneInner_comm (D.point b) (D.point a), coneNorm_box_sq]
    ring
  refine eq_box_of_coneNorm_le_of_coneInner ((sq_eq_sq₀ (coneNorm_nonneg _) (coneNorm_nonneg _)).mp sq).le ?_
  rw [← sq, ← coneInner_self, lin (ha.add hb)]

-- Project 11 · P.M08575 · lines 113–116
theorem range_cone : BoxCone {x | ∃ a, ValidProfile p a ∧ D.point a = x} where
  zero := ⟨0, ValidProfile.const 0, D.point_zero⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, D.point_smul ha c⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, D.point_add ha hb⟩

-- Project 11 · P.M13756 · lines 159–161
-- Project 11 · P.M08575 · lines 117–122
/-- Two orthogonal directions supply the entire metric law for ProfilePlane. -/
def plane (E : ProfileDirection p Z)
    (orth : ∀ {a b}, ValidProfile p a → ValidProfile p b → coneInner (D.point a) (E.point b) = 0) :
    ProfilePlane p Z where
  point a b := D.point a ⊞₂ E.point b
  zero := by rw [D.point_zero, E.point_zero, box_zero]
  distance := by
    intro a b a' b' ha hb ha' hb'
    rw [D.range_cone.product_dist_sq E.range_cone
      (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact orth hu hv)
      ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩, D.dist_sq ha ha', E.dist_sq hb hb']

end ProfileDirection

end RationalAbcReading.Preliminary.Exchange
