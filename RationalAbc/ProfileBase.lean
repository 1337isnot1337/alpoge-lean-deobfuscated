import RationalAbc.InterpolationShift
import RationalAbc.ProfileDirections

/-!
# Cancelling two common directions

The base is the box sum of two points u and v. Each has an opposite,
but the sum need not have a supplied opposite. Translate by v first
and then by u. The condition on v keeps the intermediate point in
the set where translation by u is isometric.

This removes the common base from the interpolated data. Construction
of the auxiliary cone, transport to it and the split of the residual
interpolant are separate inputs.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {Z : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  {u u' v v' x y : Z}

-- Project 11 · P.M08575 · lines 43–46
structure BaseDirections (u u' v v' : Z) : Prop where
  first : u ⊞₂ u' = 0
  second : v ⊞₂ v' = 0
  keep : IsConeOrthogonal u u' v

-- Project 11 · P.M08575 · line 47
/-- Each pair of signs cancels. Individual pairings can be nonzero. -/
def InBoth (u u' v v' x : Z) : Prop :=
  IsConeOrthogonal u u' x ∧ IsConeOrthogonal v v' x

namespace BaseDirections

variable (T : BaseDirections u u' v v')
include T

-- Project 11 · P.M08575 · lines 52–53
theorem box (hx : InBoth u u' v v' x) (hy : InBoth u u' v v' y) : InBoth u u' v v' (x ⊞₂ y) :=
  ⟨hx.1.box T.first hy.1, hx.2.box T.second hy.2⟩

-- Project 11 · P.M08575 · lines 57–60
private theorem keep_shift (hx : IsConeOrthogonal u u' x) (c : ℝ≥0) :
    IsConeOrthogonal u u' (x ⊞₂ c • v) :=
  hx.box T.first (T.keep.smul_right c)

theorem shift (hx : IsConeOrthogonal u u' x) (c : ℝ≥0) :
    x ⊞₂ c • (u ⊞₂ v) = x ⊞₂ c • v ⊞₂ c • u := by
  rw [smul_box, box_comm (c • u),
    (hx.smul_left c).box_assoc (opposite_smul T.first c) ((T.keep.smul_right c).smul_left c)]

-- Project 11 · P.M08575 · lines 61–64
theorem box_assoc (hx : InBoth u u' v v' x) (hy : InBoth u u' v v' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (u ⊞₂ v) = x ⊞₂ (y ⊞₂ c • (u ⊞₂ v)) := by
  rw [T.shift (T.box hx hy).1, T.shift hy.1,
    (hx.2.smul_left c).box_assoc (opposite_smul T.second c) (hy.2.smul_left c),
    (hx.1.smul_left c).box_assoc (opposite_smul T.first c) ((T.keep_shift hy.1 c).smul_left c)]

-- Project 11 · P.M08575 · lines 65–69
theorem dist_shift (hx : InBoth u u' v v' x) (hy : InBoth u u' v v' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (u ⊞₂ v)) (y ⊞₂ c • (u ⊞₂ v)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    ((T.keep_shift hx.1 c).smul_left c).dist_box_right (opposite_smul T.first c)
      ((T.keep_shift hy.1 c).smul_left c),
    (hx.2.smul_left c).dist_box_right (opposite_smul T.second c) (hy.2.smul_left c)]

-- Project 11 · P.M08575 · lines 70–75
theorem combine (hx : InBoth u u' v v' x) (hy : InBoth u u' v v' y) (c : ℝ≥0) :
    (c • u ⊞₂ x) ⊞₂ (c • v ⊞₂ y) = x ⊞₂ y ⊞₂ c • (u ⊞₂ v) := by
  rw [T.shift (T.box hx hy).1,
    (hx.2.smul_left c).box_assoc (opposite_smul T.second c) (hy.2.smul_left c),
    box_comm x (y ⊞₂ c • v),
    ((T.keep_shift hy.1 c).smul_left c).box_assoc (opposite_smul T.first c) (hx.1.smul_left c),
    box_comm (c • u) x, box_comm (c • v) y, box_comm]

-- Project 11 · P.M08575 · lines 76–77
theorem pair_base (hx : IsConeOrthogonal u u' x) :
    coneInner x (u ⊞₂ v) = coneInner x u + coneInner x v := by
  rw [box_comm, T.keep.pair_shift T.first hx, add_comm]

-- Project 11 · P.M52519 · lines 112–118
/-- The common term can be left as a squared norm, since it cancels. -/
theorem norm_shift (hx : InBoth u u' v v' x) (hu : coneInner x u = 0)
    (hv : coneInner x v = 0) (c : ℝ≥0) :
    coneNorm (x ⊞₂ c • (u ⊞₂ v)) ^ 2 = coneNorm (c • (u ⊞₂ v)) ^ 2 + coneNorm x ^ 2 := by
  rw [coneNorm_box_sq, coneInner_smul_right, T.pair_base hx.1, hu, hv]
  ring

variable {K Y : Type} [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y)
  (N : Finset (OnePoint K)) (z : OnePoint K → Z) (s : OnePoint K)

-- Project 11 · P.M08575 · lines 54–56
theorem interpolate_mem (hz : ∀ i ∈ N, InBoth u u' v v' (z i)) :
    InBoth u u' v v' (J.interpolate N z s) :=
  ⟨J.interpolate_orthogonal N z s T.first fun i hi => (hz i hi).1,
   J.interpolate_orthogonal N z s T.second fun i hi => (hz i hi).2⟩

-- Project 11 · P.M08575 · lines 36–40, 78–82
theorem interpolate_shift (hz : ∀ i ∈ N, InBoth u u' v v' (z i)) (c : ℝ≥0) :
    J.interpolate N (fun i => z i ⊞₂ c • (u ⊞₂ v)) s =
      J.interpolate N z s ⊞₂ ((N.card : ℝ≥0) * c) • (u ⊞₂ v) := by
  rw [J.interpolate_congr N (fun i => z i ⊞₂ c • (u ⊞₂ v)) (fun i => z i ⊞₂ c • v ⊞₂ c • u) s
        (fun i hi => T.shift (hz i hi).1 c),
    J.interpolate_shift N (fun i => z i ⊞₂ c • v) s T.first (fun i hi => T.keep_shift (hz i hi).1 c) (fun _ => c),
    J.interpolate_shift N z s T.second (fun i hi => (hz i hi).2) (fun _ => c),
    T.shift (T.interpolate_mem J N z s hz).1, Finset.sum_const, nsmul_eq_mul]

end BaseDirections

variable {X K Y : Type} [MetricSpace X] [MetricCone X] [MetricSpace Y] [MetricCone Y]
  {p : ℕ} {γ : ℝ → ℝ≥0} {a h : X}

-- Project 11 · P.M52519 · lines 71–86, 119–141
-- Project 11 · P.M47456 · lines 87–91
/-- The map φ only needs to preserve the indicated norms, scaling and
distance, since in the archive it is isometric on a specified subcone.
The shifted input and the transport of interpolation are identified
before splitting the residual profile. -/
theorem HasProfileSplit.of_base (J : ProjectiveInterpolation K Z Y)
    (N : Finset (OnePoint K)) (z : OnePoint K → Z) (s : OnePoint K)
    (T : BaseDirections u u' v v') (θ : ℝ≥0) (D E : ProfileDirection p Z)
    (orth : ∀ {b d}, ValidProfile p b → ValidProfile p d → coneInner (D.point b) (E.point d) = 0)
    (hγ : ValidProfile p γ) (hs : z s = D.point γ)
    (hz : ∀ i, InBoth u u' v v' (z i)) (hu : ∀ i, coneInner (z i) u = 0)
    (hv : ∀ i, coneInner (z i) v = 0)
    (φ : X → Z) (ha : coneNorm (φ a) = coneNorm a) (hh : coneNorm (φ h) = coneNorm h)
    (dist_eq : dist (φ h) (φ ((N.card : ℝ≥0) • a)) = dist h ((N.card : ℝ≥0) • a))
    (scale : φ ((N.card : ℝ≥0) • a) = (N.card : ℝ≥0) • φ a)
    (input : φ a = z s ⊞₂ θ • (u ⊞₂ v))
    (output : φ h = J.interpolate N (fun i => z i ⊞₂ θ • (u ⊞₂ v)) s)
    (split : (∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) →
      J.interpolate N z s = D.point (onProfile N.card γ) ⊞₂ E.point (offProfile γ)) :
    HasProfileSplit p N.card γ a h := by
  have mem := T.interpolate_mem J N z s (fun i _ => hz i)
  have moved := output.trans (T.interpolate_shift J N z s (fun i _ => hz i) θ)
  refine ⟨Z, inferInstance, inferInstance, D.plane E orth, J.interpolate N z s,
    coneNorm (θ • (u ⊞₂ v)) ^ 2, ?_, ?_, ?_, split⟩
  · change coneNorm a ^ 2 = _ + coneNorm (D.point γ ⊞₂ E.point 0) ^ 2
    rw [← ha, input, T.norm_shift (hz s) (hu s) (hv s), hs, E.point_zero, box_zero]
  · have hu' : coneInner (J.interpolate N z s) u = 0 := by
      rw [J.inner_eq_of_opposite N z s T.first (fun i _ => (hz i).1)]
      exact Finset.sum_eq_zero fun i _ => hu i
    have hv' : coneInner (J.interpolate N z s) v = 0 := by
      rw [J.inner_eq_of_opposite N z s T.second (fun i _ => (hz i).2)]
      exact Finset.sum_eq_zero fun i _ => hv i
    rw [← hh, moved, T.norm_shift mem hu' hv', mul_smul, coneNorm_smul (N.card : ℝ≥0),
      NNReal.coe_natCast, mul_pow]
  · change dist h _ = dist (J.interpolate N z s) (D.point ((N.card : ℝ≥0) • γ) ⊞₂ E.point 0)
    have scaled : InBoth u u' v v' ((N.card : ℝ≥0) • z s) :=
      ⟨(hz s).1.smul_right _, (hz s).2.smul_right _⟩
    rw [← dist_eq, scale, input, moved, smul_box _ (z s), smul_smul, T.dist_shift mem scaled,
      E.point_zero, box_zero, D.point_smul hγ, hs]

end RationalAbcReading.Preliminary.Exchange
