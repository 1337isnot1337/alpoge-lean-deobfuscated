import RationalAbc.LocalEstimate.FrameTransfer

/-!
# Why the first column determines the direction

The elementary shears act by triangular arrays of blocks in the
weight decomposition. A background subspace stable under the shear coefficients
and projections is stable under the entire action. For directions
there is a stronger fact. An upper triangular change of frame preserves
each upper cut P.atLeast k, so the transported direction depends only
on the line of the first column.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open ProjectiveScore GapFrame

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M33961 · lines 16–28, 33–37
/-- Block identities for both shears and the torus diag(t⁻¹,t).
The equality of sheared tails and divided-power laws will be derived. -/
structure WeightAction (P : IntegerResolution M)
    (ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ) where
  down : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  up : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  lowerBlock : ∀ (α : K) (i : ℤ) (l : ℕ),
    P.π i * (ρ (lower α)).1 * P.π (i + l) = α ^ l • (down l * P.π (i + l))
  lowerZero : ∀ (α : K) (i j : ℤ), j < i → P.π i * (ρ (lower α)).1 * P.π j = 0
  upperBlock : ∀ (β : K) (i : ℤ) (l : ℕ),
    P.π (i + l) * (ρ (upper β)).1 * P.π i = β ^ l • (up l * P.π i)
  upperZero : ∀ (β : K) (i j : ℤ), i < j → P.π i * (ρ (upper β)).1 * P.π j = 0
  scale : ∀ t : Kˣ, (ρ (torus t)).1 = P.diagonal (fun i => (t : K) ^ (-2 * i - 1))

namespace WeightAction

variable {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

-- Project 11 · P.M33961 · line 32
def Admissible (T : M.Sub Unit) : Prop :=
  (∀ i, Stabilizes (P.π i) T) ∧ ∀ l, Stabilizes (A.down l) T ∧ Stabilizes (A.up l) T

-- Project 11 · P.M01480 · lines 45–53
private theorem shear_product (g : SpecialLinearGroup (Fin 2) K) (c : K) (hc : g 1 0 * c = 1) :
    g = upper ((g 0 0 - 1) * c) * lower (g 1 0) * upper ((g 1 1 - 1) * c) := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have eq := g.det_coe
    rwa [det_fin_two] at eq
  ext i j
  change g.1 i j = ((upper ((g 0 0 - 1) * c)).1 * (lower (g 1 0)).1 *
    (upper ((g 1 1 - 1) * c)).1) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, upper, lower]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c) * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c) * hc
  · linear_combination (1 - g 1 1) * hc

-- Project 11 · P.M83922 · lines 30–40
/-- Split into an upper triangular matrix or a product of three
shears, using the lower left entry as the pivot in the latter case. -/
theorem stable (T : M.Sub Unit) (hT : A.Admissible T) (g : SpecialLinearGroup (Fin 2) K) :
    Stabilizes (ρ g).1 T := by
  have lo (α : K) : Stabilizes (ρ (lower α)).1 T := by
    refine P.stable_of_blocks fun i j => ?_
    rcases lt_or_ge j i with h | h
    · rw [A.lowerZero α i j h]
      exact Stabilizes.zero T
    obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [A.lowerBlock]
    exact Stabilizes.smul (M := M) ((hT.2 l).1.mul (hT.1 _)) _
  have hi (β : K) : Stabilizes (ρ (upper β)).1 T := by
    refine P.stable_of_blocks fun i j => ?_
    rcases lt_or_ge i j with h | h
    · rw [A.upperZero β i j h]
      exact Stabilizes.zero T
    obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [A.upperBlock]
    exact Stabilizes.smul (M := M) ((hT.2 l).2.mul (hT.1 _)) _
  rcases eq_or_ne (g 1 0) 0 with zero | nz
  · obtain ⟨t, β, rfl⟩ := upper_factor g zero
    rw [map_mul, Units.val_mul, A.scale]
    refine Stabilizes.mul ?_ (hi β)
    refine P.stable_of_blocks fun i j => ?_
    rw [P.mul_diagonal]
    exact (Stabilizes.smul (M := M) (hT.1 i) _).mul (hT.1 j)
  rw [shear_product g _ (mul_inv_cancel₀ nz), map_mul, map_mul, Units.val_mul, Units.val_mul]
  exact ((hi _).mul (lo _)).mul (hi _)

-- Project 11 · P.M83922 · lines 54–57
include A in
private theorem upper_stable (g : SpecialLinearGroup (Fin 2) K) (hg : g 1 0 = 0) (k : ℤ) :
    Stabilizes (ρ g).1 (P.atLeast k) := by
  obtain ⟨t, β, rfl⟩ := upper_factor g hg
  rw [map_mul, Units.val_mul, A.scale]
  have stable_of_triangular (f : M.toSubmoduleModel.endomorphismAlgebra)
      (h : ∀ i j, i < j → P.π i * f * P.π j = 0) : Stabilizes f (P.atLeast k) := by
    refine P.stable_of_blocks fun i j => ?_
    rcases le_or_gt k i with above | below
    · unfold Stabilizes
      rw [mul_assoc, Sub.mapEnd_mul]
      exact (Sub.mapEnd_mono _ le_top).trans
        (le_iSup₂ (f := fun l (_ : l ≥ k) => operatorImage (P.π l)) i above)
    unfold Stabilizes IntegerResolution.atLeast
    rw [mapEnd_iSup (M := M)]
    refine iSup_le fun l => ?_
    rw [mapEnd_iSup (M := M)]
    refine iSup_le fun hl => ?_
    rw [operatorImage, ← Sub.mapEnd_mul, mul_assoc (P.π i * f), P.proj_mul]
    split_ifs with e
    · rw [h i j (by omega), Sub.mapEnd_zero]
      exact bot_le
    · rw [mul_zero, Sub.mapEnd_zero]
      exact bot_le
  refine Stabilizes.mul (stable_of_triangular _ ?_) (stable_of_triangular _ (A.upperZero β))
  intro i j h
  rw [P.mul_diagonal, smul_mul_assoc, P.orthogonal _ _ h.ne, _root_.smul_zero]

-- Project 11 · P.M59765 · lines 22–25
private theorem first_column (g : SpecialLinearGroup (Fin 2) K) :
    ((targetFrame (ratio (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  rw [mul_entry, (inverse_entries _).2.2.1, (inverse_entries _).2.2.2]
  unfold ratio
  split_ifs with h
  · change -1 * g 0 0 + 0 * g 1 0 = 0
    simp [h]
  · change -(g 1 0 / g 0 0) * g 0 0 + 1 * g 1 0 = 0
    rw [neg_mul, div_mul_cancel₀ _ h, one_mul, neg_add_cancel]

-- Project 11 · P.M33961 · lines 38–39 and P.M83922 · lines 53–58
include A in
theorem direction (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (definition : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1)
    (g : SpecialLinearGroup (Fin 2) K) (a : ℝ) :
    (L (ratio (g 0 0) (g 1 0))).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ g).1 := by
  let q := targetFrame (ratio (g 0 0) (g 1 0))
  let r := q⁻¹ * g
  have hr : r 1 0 = 0 := first_column g
  have hr' : r⁻¹ 1 0 = 0 := by rw [(inverse_entries r).2.2.1, hr, neg_zero]
  have fix := Stabilizes.eq_of_inverse (u := ρ r) (A.upper_stable r hr ⌈a - 1 / 2⌉)
    (by rw [← map_inv]; exact A.upper_stable _ hr' _)
  have act : ρ g = ρ q * ρ r := by rw [← map_mul, show q * r = g from mul_inv_cancel_left _ _]
  rw [definition, act, Units.val_mul, Sub.mapEnd_mul, fix]

/-- For the affine gap law we use the projected transfer of FrameTransfer.
It describes how the individual weight projections shift integer levels. -/
theorem affine_gap {Y : Type} [MetricSpace Y] [MetricCone Y]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    {p m : ℕ} [Fact p.Prime]
    (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (integral : J.IntegralJetSteps) (center : ∀ v, (L v).firstMoment = 0)
    (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)
    (definition : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1)
    (move : ProjectedTransfer P ρ L A.Admissible) :
    AffineGapLaw p L A.Admissible :=
  affineGapLaw_of_projected_transfer P ρ L A.Admissible integral center bound A.stable
    (A.direction L definition) move

end WeightAction
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
