import RationalAbc.LocalEstimate.GapFibre
import RationalAbc.LocalEstimate.RelativeImages

/-!
# Reassembling a split from the odd integer shifts

On weight space i the transfer shifts the integer level by G(2i+1).
To estimate the intersection of two steps, use the resolution of the
identity. If the first cutoff exceeds this shift the corresponding
summand vanishes. Otherwise the integer transfer puts the second step
at least as high as the sum of the cutoffs. This gives an inclusion.
Equality then follows from the first moment.

The resolution is phrased in the final coordinates at the query.
Constructing the endomorphisms and proving the integer transfer remain
geometric inputs from P.M96181 lines 16–37 and 72–75.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open ProjectiveScore

variable {K Y : Type} [Field K] {M : ValuedSpace.{0} K} [MetricSpace Y] [MetricCone Y]
  {N : Finset (OnePoint K)} {z z' : OnePoint K → LatticeFiltration (M.Sub Unit)}
  {R R' : ℕ} {s : OnePoint K} {x y : LatticeFiltration (M.Sub Unit)}

/-- The finite output only sees the ceiling of a real level. -/
theorem ReadsJet.ceil (hx : ReadsJet N z s R x) (a : ℝ) : x.step a = x.step (⌈a⌉ : ℤ) := by
  rw [hx a, hx _, JetSteps.output, JetSteps.output, Int.ceil_intCast]

-- Project 11 · P.M07097 · lines 51–55 via P.M12300 lines 62–64
theorem ReadsJet.firstMoment (hx : ReadsJet N z s R x)
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    (integral : J.IntegralJetSteps) (hz : ∀ v ∈ N, IntegralLevels (z v) R) :
    x.firstMoment = ∑ v ∈ N, (z v).firstMoment := by
  have eq : J.interpolate N z s = x :=
    LatticeFiltration.ext (funext fun a => (integral N z s R hz a).trans (hx a).symm)
  rw [← eq, J.interpolate_firstMoment]

-- Project 11 · P.M96181 · lines 26–37 and 44–57
/-- The weight projections have been conjugated into the coordinates
of the query. Only their sum and two level bounds will be used. -/
def OddShifts (N : Finset (OnePoint K))
    (z z' : OnePoint K → LatticeFiltration (M.Sub Unit)) (R R' : ℕ)
    (s : OnePoint K) (G : ℕ) (d : LatticeFiltration (M.Sub Unit)) : Prop :=
  ∃ (I : Finset ℤ) (T : ℤ → M.toSubmoduleModel.endomorphismAlgebra), (∑ i ∈ I, T i) = 1 ∧
    (∀ i ∈ I, ∀ a : ℝ, G * (2 * i + 1 : ℝ) < a →
      ((((2 * G : ℕ) : ℝ≥0) • d).step a).mapEnd (T i) ≤ ⊥) ∧
    ∀ i ∈ I, ∀ c : ℤ,
      (JetSteps.output N id R ⊥ (fun v => (z v).step) s c).mapEnd (T i) ≤
        JetSteps.output N id R' ⊥ (fun v => (z' v).step) s (c + G * (2 * i + 1) : ℤ)

-- Project 11 · P.M96181 · lines 39–57
theorem OddShifts.incidence {G : ℕ} {d : LatticeFiltration (M.Sub Unit)}
    (shift : OddShifts N z z' R R' s G d)
    (hx : ReadsJet N z s R x) (hy : ReadsJet N z' s R' y) (a b : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • d).step a ⊓ x.step b ≤ y.step (a + b) := by
  obtain ⟨I, T, one, high, transfer⟩ := shift
  refine (Sub.mapEnd_one _).ge.trans ?_
  rw [← one]
  refine Sub.mapEnd_sum_le fun i hi => ?_
  have mono := (Sub.gc_mapEnd_comapEnd (M := M.toSubmoduleModel) (ι := Unit) (T i)).monotone_l
  by_cases h : G * (2 * i + 1 : ℝ) < a
  · exact (mono inf_le_left).trans ((high i hi a h).trans bot_le)
  · refine (mono inf_le_right).trans ?_
    rw [hx.ceil b, hx _]
    refine (transfer i hi ⌈b⌉).trans ?_
    rw [← hy _]
    apply y.anti
    push_cast
    linarith [Int.le_ceil b]

-- Project 11 · P.M96181 · lines 59–75
/-- For each primitive representative of the first basis column the
remaining input is an integer-level shift, with the output direction
computed by that representative at the query. -/
theorem affineGapLaw_of_shifts {p : ℕ} [Fact p.Prime]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    (L : OnePoint K → LatticeFiltration (M.Sub Unit)) (U : M.Sub Unit → Prop)
    (integral : J.IntegralJetSteps) (center : ∀ v, (L v).firstMoment = 0)
    (shifts : ∀ (C : Finset (OnePoint (ZMod p))) (n : OnePoint (ZMod p) → ℕ)
      (b : OnePoint (ZMod p) ↪ OnePoint K) (l : OnePoint (ZMod p) → OnePoint K),
      (∀ v, b v ≠ OnePoint.infty) →
      ∀ (z z' : OnePoint K → LatticeFiltration (M.Sub Unit)) (R R' : ℕ),
      (∀ v ∈ C, IntegralLevels (z (b v)) R) → (∀ v ∈ C, IntegralLevels (z' (b v)) R') →
      (∀ v ∈ C, ∀ a, U ((z (b v)).step a)) →
      (∀ v ∈ C, z' (b v) = ((2 * n v : ℕ) : ℝ≥0) • L (l v) ⊞₂ z (b v)) →
      ∀ (s : K) (G : ℕ) (u v u' v' : Polynomial K), G ≤ ∑ i ∈ C, n i →
      MeetsOrders n C b l (∑ i ∈ C, n i - G) u v →
      MeetsOrders n C b l (∑ i ∈ C, n i + G) u' v' →
      u * v' - v * u' = finiteModulus n C b →
      ∀ f g, IsCoprime f g → f * v = g * u →
      OddShifts (C.map b) z z' R R' s G (L (projectiveMap f g s))) :
    AffineGapLaw p L U := by
  intro C n b l finite z z' R R' hz hz' adm sum s x y hx hy G u v u' v' hG h h' det f g co same
  have shift := shifts C n b l finite z z' R R' hz hz' adm sum s G u v u' v' hG h h' det f g co same
  refine (box_eq_of_steps_and_firstMoment (shift.incidence hx hy) ?_).symm
  have before := hx.firstMoment integral (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ht
    exact hz i hi)
  have after := hy.firstMoment integral (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ht
    exact hz' i hi)
  rw [firstMoment_smul, center, mul_zero, zero_add, before, after, Finset.sum_map, Finset.sum_map]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [sum i hi, firstMoment_box, firstMoment_smul, center, mul_zero, zero_add]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
