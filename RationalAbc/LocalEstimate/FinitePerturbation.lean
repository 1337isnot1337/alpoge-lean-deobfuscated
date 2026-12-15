import RationalAbc.LocalEstimate.HalfFrame

/-!
# Iterating the two-point perturbation

The available error budget after n steps is the first scale minus
the nth scale. Adding half the nth scale stays within the next budget
because the scales decrease by a factor of at least two. To control
the tails we shift an old bounded approximant by exactly the same
half-indicator as the filtration itself. The nth scale is precisely
`noiseScale p i₀ n`, the reciprocal of p raised to i₀ + n.

The iteration assumes `step` on each model of total value one. Given
any opposite family fixed by interpolation and any exponent i, it
must supply a half-frame whose shift by the reciprocal of p^i still
satisfies the three-node equations.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration
open scoped NNReal Measure

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  {J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M)}
  {e : OnePoint (ZMod p) ↪ OnePoint K}
  {M : ValuedSpace.{0} K}

namespace Perturbation
variable {D : OnePoint (ZMod p) → M.UnitFiltration}

-- Project 11 · P.M70192 · lines 95–105
def initial (mass : M.totalValue = 1) (opp : ∀ s t, s ≠ t → IsOpposite (D s) (D t))
    (fixed : (J M).ThreeNodeFixed e D) : Perturbation J e D 0 (Measure.dirac 0) where
  N := M
  mass := mass
  φ := SubmoduleModel.Hom.id2 _
  length _ := rfl
  T := D
  opposite := opp
  fixed := fixed
  cancel _ _ _ _ k := k
  close s := (dist_self (D s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ boundedLevels_truncate (D s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

-- Project 11 · P.M70192 · lines 71–78 and 107–130
variable {r r' : ℝ} {ν : Measure ℝ} (S : Perturbation J e D r ν) (F : HalfFrame p S.N)

private theorem length_comp (A : M.Sub Unit) :
    subspaceLength (M := F.N) ((F.φ.comp S.φ).app Unit A) = subspaceLength A :=
  (F.length _).trans (S.length A)

private theorem map_comp (x : M.UnitFiltration) :
    mapUnitFiltration (F.φ.comp S.φ) (S.length_comp F) x =
      mapUnitFiltration F.φ F.length (mapUnitFiltration S.φ S.length x) :=
  LatticeFiltration.ext rfl

def extend [SFinite ν] {c : ℝ≥0} (hc : c ≠ 0)
    (fixed : (J F.N).ThreeNodeFixed e (F.shift c S.T)) (budget : r + c * (1 / 2) ≤ r') :
    Perturbation J e D r' (ν ∗ twoPoint (c * (1 / 2))) where
  N := F.N
  mass := F.mass
  φ := F.φ.comp S.φ
  length := S.length_comp F
  T := F.shift c S.T
  opposite s t ne := F.opposite c S.T ne (S.opposite s t ne)
  fixed := fixed
  cancel s t y ne k := by
    rw [S.map_comp F]
    exact F.cancel c S.T ne (S.opposite s t ne) (S.cancel s t y ne k)
  close s := by
    rw [S.map_comp F]
    refine (dist_triangle_left _ _ (mapUnitFiltration F.φ F.length (S.T s))).trans ?_
    have iso := (isometry_mapUnitFiltration F.φ F.length).dist_eq
      (S.T s) (mapUnitFiltration S.φ S.length (D s))
    exact (add_le_add (F.displacement c S.T s).le (iso.trans_le (S.close s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, close⟩ := S.tail s A
    have moved : BoundedLevels (mapUnitFiltration F.φ F.length y) (A + r) :=
      bounded_mapPreserving _ _ _ hy
    refine ⟨mapUnitFiltration F.φ F.length y ⊞₂ c • halfIndicator (F.line s),
      (bounded_box moved ((bounded_halfIndicator _).smul _)).mono (by linarith),
      (dist_box_le ..).trans ?_⟩
    rwa [dist_self, add_zero, (isometry_mapUnitFiltration F.φ F.length).dist_eq]
  law s := by rw [F.law c S.T hc, S.law, Measure.conv_assoc]

end Perturbation

-- Project 11 · P.M70192 · lines 149–156
theorem finite_perturbations
    (step : ∀ (A : ValuedSpace.{0} K), A.totalValue = 1 →
      ∀ T : OnePoint (ZMod p) → A.UnitFiltration,
        (∀ s t, s ≠ t → IsOpposite (T s) (T t)) → (J A).ThreeNodeFixed e T →
        ∀ i : ℕ, ∃ F : HalfFrame p A, (J F.N).ThreeNodeFixed e (F.shift ((p : ℝ≥0) ^ i)⁻¹ T))
    (mass : M.totalValue = 1) (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ s t, s ≠ t → IsOpposite (D s) (D t)) (fixed : (J M).ThreeNodeFixed e D)
    (i₀ n : ℕ) : Nonempty (Perturbation J e D
      (noiseScale p i₀ 0 - noiseScale p i₀ n) (noise (noiseScale p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨Perturbation.initial mass opp fixed⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    obtain ⟨F, hF⟩ := step S.N S.mass S.T S.opposite S.fixed (i₀ + n)
    refine ⟨S.extend F (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))) hF ?_⟩
    change _ + noiseScale p i₀ n * _ ≤ _
    linarith [noiseScale_decay (p := p) i₀ n]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
