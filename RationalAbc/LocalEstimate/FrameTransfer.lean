import RationalAbc.LocalEstimate.OddProjections
import RationalAbc.LocalEstimate.RationalFrame

/-!
# From a transfer of rational sections to the affine gap law

The finite node set is enumerated once. Its interpolation conditions,
total weight and determinant then agree with the inputs of rational_frame.
The Bézout specialization recovers the requested projective value from
the first column. All use of rational sections is isolated in the
projected transfer, before conjugating the resolution at the query.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid Matrix
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open ProjectiveScore GapFrame

variable {K Y : Type} [Field K] {M : ValuedSpace.{0} K}
  (P : IntegerResolution M) (ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ)
  (L : OnePoint K → LatticeFiltration (M.Sub Unit)) (U : M.Sub Unit → Prop)

-- Project 11 · P.M96181 · lines 16–37
/-- Transfer just one weight projection. The field-valued matrix h
specializes the corrected rational matrix at s. The node set is
listed without repetitions and the two radii may differ. -/
def ProjectedTransfer : Prop :=
  ∀ {k : ℕ} (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (N : Finset (OnePoint K)), Function.Injective b →
    (∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v) →
    ∀ (z z' : OnePoint K → LatticeFiltration (M.Sub Unit)) (R R' : ℕ),
    (∀ j, IntegralLevels (z (b j)) R) → (∀ j, IntegralLevels (z' (b j)) R') →
    (∀ j a, U ((z (b j)).step a)) →
    (∀ j, z' (b j) = ((2 * n j : ℕ) : ℝ≥0) • L (l j) ⊞₂ z (b j)) →
    ∀ (G : ℕ) (g : SpecialLinearGroup (Fin 2) (RatFunc K)),
    PrescribedFrame b (fun j => targetFrame (l j)) n G g →
    ∀ (t : (RatFunc K)ˣ) (β : RatFunc K) (h : SpecialLinearGroup (Fin 2) K) (s : K),
    (∀ i j, regularAt (s : OnePoint K) ((g * (torus t * upper β)) i j) ∧
      h i j = RatFunc.eval (RingHom.id K) s ((g * (torus t * upper β)) i j)) →
    ∀ (i c : ℤ),
      (JetSteps.output N id R ⊥ (fun v => (z v).step) s c).mapEnd ((ρ h).1 * P.π i) ≤
        JetSteps.output N id R' ⊥ (fun v => (z' v).step) s (c + G * (2 * i + 1) : ℤ)

-- Project 11 · P.M96181 · lines 59–75
-- Project 11 · P.M83922 · lines 30–40, 53–58 supply the stability
-- and direction laws for the representation in the archive.
theorem affineGapLaw_of_projected_transfer [MetricSpace Y] [MetricCone Y]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    {p m : ℕ} [Fact p.Prime]
    (integral : J.IntegralJetSteps) (center : ∀ v, (L v).firstMoment = 0)
    (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)
    (stable : ∀ T, U T → ∀ h, T.mapEnd (ρ h).1 ≤ T)
    (direction : ∀ (h : SpecialLinearGroup (Fin 2) K) a, (L (ratio (h 0 0) (h 1 0))).step a =
      (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ h).1)
    (move : ProjectedTransfer P ρ L U) :
    AffineGapLaw p L U := by
  refine affineGapLaw_of_shifts L U integral center ?_
  intro C n b l finite z z' R R' hz hz' adm add s G u v u' v' hG h h' det f g co same
  let e := C.equivFin.symm
  choose a ha using fun j : Fin C.card => OnePoint.ne_infty_iff_exists.1 (finite (e j))
  have inj : Function.Injective a := by
    intro i j eq
    exact e.injective (Subtype.ext (b.injective ((ha i).symm.trans
      ((congrArg (fun t : K => (t : OnePoint K)) eq).trans (ha j)))))
  have cover (w : OnePoint K) : w ∈ C.map b ↔ ∃ j, (a j : OnePoint K) = w := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      exact ⟨j, (ha j).trans (congrArg (fun t : ↥C => b t) hj)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (e j).property, (ha j).symm⟩
  let n₀ := fun j => n (e j)
  let l₀ := fun j => l (e j)
  have weight : ∑ j, n₀ j = ∑ i ∈ C, n i := by
    rw [← Finset.sum_coe_sort C, ← e.sum_comp]
  have modulus : finiteModulus n₀ Finset.univ (fun j => (a j : OnePoint K)) = finiteModulus n C b := by
    rw [finiteModulus, finiteModulus, ← Finset.prod_coe_sort C, ← e.prod_comp]
    exact Finset.prod_congr rfl fun j _ => by rw [ha j]
  have orders {D : ℕ} {x y : Polynomial K} (q : MeetsOrders n C b l D x y) :
      MeetsOrders n₀ Finset.univ (fun j => (a j : OnePoint K)) l₀ D x y := by
    refine ⟨q.1, q.2.1, fun j _ => ?_⟩
    simpa only [ha j, n₀, l₀] using q.2.2 (e j) (e j).property
  obtain ⟨A, frame, first, second⟩ := rational_frame (n := n₀) (l := l₀)
    (G := G) (x := u) (y := v) (x' := u') (y' := v') inj
    (by rw [weight]; exact hG) (by rw [weight]; exact orders h)
    (by rw [weight]; exact orders h') (det.trans modulus.symm)
  obtain ⟨t, β, B, top, bottom, spec⟩ := specialize_frame (g := A) co
    (by rw [first, second, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, same]) s
  refine oddShifts_of_projected_transfer P (ρ B) bound ?_ ?_ ?_
  · intro r
    have d := direction B r
    rw [top, bottom] at d
    exact d
  · intro w hw r
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hw
    rw [← map_inv]
    exact stable _ (adm i hi r) _
  · exact move a l₀ n₀ _ inj cover z z' R R'
      (fun j => by rw [ha j]; exact hz _ (e j).property)
      (fun j => by rw [ha j]; exact hz' _ (e j).property)
      (fun j => by rw [ha j]; exact adm _ (e j).property)
      (fun j => by rw [ha j]; exact add _ (e j).property)
      G A frame t β B s spec

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
