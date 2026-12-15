import RationalAbc.ProfileSplit
import RationalAbc.LevelSegments

/-!
# From two independent directions to the segment estimates

The input and the interpolant share a base contribution, scaled by the
node count in the second case. Subtracting the scaled input cancels
this part. Two independent directions remain. Their squared distances
are the sums of two scalar energies, computed here from the log measure.

The two-direction model and the splitting of the interpolant are
geometric hypotheses. Neither the segment formulas nor any of the
three moment identities are assumed.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

-- Project 11 · P.M08575 · lines 104–112
-- Project 11 · P.M08575 · lines 117–122
/-- The point with coordinates a,b along two independent directions.
The metric law is the two-direction Pythagorean identity with the
single-direction distances written as integrals. -/
structure ProfilePlane (p : ℕ) (Z : Type) [MetricSpace Z] [MetricCone Z] where
  point : (ℝ → ℝ≥0) → (ℝ → ℝ≥0) → Z
  zero : point 0 0 = 0
  distance : ∀ {a b a' b'}, ValidProfile p a → ValidProfile p b → ValidProfile p a' → ValidProfile p b' →
    dist (point a b) (point a' b') ^ 2 =
      (∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂logMeasure p) + ∫ μ, ((b μ : ℝ) - b' μ) ^ 2 ∂logMeasure p

variable {p k : ℕ} {η l : ℝ} {X Z : Type} [MetricSpace X] [MetricCone X] [MetricSpace Z] [MetricCone Z]

theorem ProfilePlane.norm_sq (B : ProfilePlane p Z) {a b : ℝ → ℝ≥0}
    (ha : ValidProfile p a) (hb : ValidProfile p b) :
    coneNorm (B.point a b) ^ 2 = (∫ μ, (a μ : ℝ) ^ 2 ∂logMeasure p) + ∫ μ, (b μ : ℝ) ^ 2 ∂logMeasure p := by
  have h0 : ValidProfile p 0 := ValidProfile.const 0
  simpa [B.zero, coneNorm] using B.distance ha hb h0 h0

-- Project 11 · P.M52519 · lines 121–141
-- Project 11 · P.M47456 · lines 87–91
-- Project 11 · P.M68397 · lines 159–175
/-- A piece of the geometry at one evaluation point. In the archive
`base` is twice the squared scale times j logRatio. We only need its
scaling. The residual lives in an auxiliary cone, possibly different
from the fibre containing x and h. -/
def HasProfileSplit (p k : ℕ) (γ : ℝ → ℝ≥0) (x h : X) : Prop :=
  ∃ (Z : Type) (_ : MetricSpace Z) (_ : MetricCone Z) (B : ProfilePlane p Z) (z : Z) (base : ℝ),
    coneNorm x ^ 2 = base + coneNorm (B.point γ 0) ^ 2 ∧
    coneNorm h ^ 2 = k ^ 2 * base + coneNorm z ^ 2 ∧
    dist h ((k : ℝ≥0) • x) = dist z (B.point ((k : ℝ≥0) • γ) 0) ∧
    ((∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) →
      z = B.point (onProfile k γ) (offProfile γ))

-- Project 11 · P.M47456 · lines 93–126
theorem HasProfileSplit.estimates {α : ℝ≥0} {x h : X} (hη : 0 < η) (hη' : η < 1 / 4) (hl : 0 < l)
    (hw : levelInterval η l ⊆ Set.Ico 1 (p : ℝ)) (hα : α ≤ 1)
    (hk : 2 * Real.exp (logRatio η) ≤ k * α)
    (model : HasProfileSplit p k ((levelLo η l).toNNReal • α • windowProfile η l) x h) :
    coneNorm h ^ 2 = k ^ 2 * coneNorm x ^ 2 - 2 * k * α * levelLo η l * (levelHi η l - levelLo η l) +
      (levelHi η l ^ 2 - levelLo η l ^ 2) ∧
    dist h ((k : ℝ≥0) • x) ^ 2 = levelHi η l ^ 2 - levelLo η l ^ 2 := by
  set γ := (levelLo η l).toNNReal • α • windowProfile η l
  have valid : ValidProfile p γ := ((valid_windowProfile η l).smul α).smul _
  have h0 : ValidProfile p 0 := ValidProfile.const 0
  have e (μ : ℝ) : (γ μ : ℝ) = levelLo η l * α * windowProfile η l μ := by
    simp [γ, Real.coe_toNNReal _ (levelLo_pos hη' hl).le, mul_assoc]
  have split := split_window hη hη' hl hα hk e
  obtain ⟨Z', m, cone, B, z, base, hx, hh, hd, hz⟩ := model
  rw [hz fun μ _ => (split μ).1] at hh hd
  have off := affine_energy hη hη' hl hw (fun μ => (offProfile γ μ : ℝ)) 0 1
    fun μ _ => by rw [(split μ).2.2]; ring
  constructor
  · rw [hh, hx, B.norm_sq (valid.on_profile k) valid.off_profile, B.norm_sq valid h0,
      off, affine_energy hη hη' hl hw (fun μ => (onProfile k γ μ : ℝ)) (k * α * levelLo η l) (-1)
        (fun μ _ => by rw [(split μ).2.1]; ring),
      affine_energy hη hη' hl hw (fun μ => (γ μ : ℝ)) (levelLo η l * α) 0 (fun μ _ => by rw [e]; ring)]
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
    ring
  · rw [hd, B.distance (valid.on_profile k) valid.off_profile (valid.smul k) h0]
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [off, affine_energy hη hη' hl hw
      (fun μ => (onProfile k γ μ : ℝ) - ((k : ℝ≥0) • γ) μ) 0 (-1) (fun μ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, (split μ).2.1, e]
        ring)]
    ring

namespace ProjectiveInterpolation

variable {A : ArithmeticData} {P : Nat.Primes} [Fact (P : ℕ).Prime]
  [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
  {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation (AlgebraicClosure (ZMod (P : ℕ))) (A.Fibre P) Y) {n : ℕ}

-- Project 11 · P.M69044 · lines 52–74
-- Project 11 · P.M26719 · lines 139–149
/-- The geometric input after transport to the actual rows and modulus.
The original proof uses equivariance and reduction of the modulus for
this transport. -/
def SegmentGeometry (η l : ℝ) (T : ℕ → LevelOperator A.Ω (A.Fibre P) P n) : Prop :=
  ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod (P : ℕ))))
    (E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n)) (s : OnePoint (ZMod (P : ℕ))),
    A.uniform (fun ω => (E₁ ω, E₂ ω)) → 2 * Real.exp (logRatio η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (levelLo η l).toNNReal
    let x := fun v => c • linePair (segment (T j) (T (j + 1)) α) (T j) E₁ E₂ v
    HasProfileSplit P C.card (c • α • windowProfile η l) (x s) (J.atPrimeField C x s)

theorem segment_estimates_of_geometry (T : ℕ → LevelOperator A.Ω (A.Fibre P) P n)
    (hη : 0 < η) (hη' : η < 1 / 4) (hl : 0 < l) (hw : levelInterval η l ⊆ Set.Ico 1 ((P : ℕ) : ℝ))
    (model : J.SegmentGeometry η l T) : J.SegmentEstimates η l T := by
  intro j hj α hα C E₁ E₂ s hE hk
  exact HasProfileSplit.estimates hη hη' hl hw hα hk (model j hj α hα C E₁ E₂ s hE hk)

end ProjectiveInterpolation

end RationalAbcReading.Preliminary.Exchange
