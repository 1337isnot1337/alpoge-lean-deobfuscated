import RationalAbc.ScoreCharts
import RationalAbc.LocalEstimate.PrimeScaling
import RationalAbc.LocalEstimate.IntegralClosure

/-!
# From a finite affine splitting to the even-weight law

A gap basis consists of two pairs of polynomials satisfying the
prescribed orders, at degrees sum(n) − G and sum(n) + G. The geometric
calculation concerns a primitive representative of the first column.
The score argument below shows why that suffices for any maximizer.

The finite geometric identity remains an input. It involves only
the explicit coefficient spaces at integral levels. We also need
the integral formula, coordinate covariance, and integrality of the
doubled directions. Keep the original node labels instead of enumerating
them by Fin C.card, using the score convention of P.M78635 lines 51–54.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone RationalAbcReading.LocalGeometry.LinearSystems
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open ProjectiveScore

variable {K A ι : Type} [Field K] [CompleteValuedLattice A]

-- Project 11 · P.M96181 · lines 65–71
/-- At a fixed affine query, x and y are the two outputs before and
after adding the weighted directions. The first basis column has
quotient v/u. Only its primitive representatives are tested. -/
def BasisSplit (C : Finset ι) (n : ι → ℕ) (b l : ι → OnePoint K)
    (L : OnePoint K → LatticeFiltration A) (s : OnePoint K) (x y : LatticeFiltration A) : Prop :=
  ∀ (G : ℕ) (u v u' v' : Polynomial K), G ≤ ∑ i ∈ C, n i →
    MeetsOrders n C b l (∑ i ∈ C, n i - G) u v →
    MeetsOrders n C b l (∑ i ∈ C, n i + G) u' v' →
    u * v' - v * u' = finiteModulus n C b →
    ∀ f g, IsCoprime f g → f * v = g * u →
    y = ((2 * G : ℕ) : ℝ≥0) • L (projectiveMap f g s) ⊞₂ x

-- Project 11 · P.M89266 · lines 17–43
/-- A maximizing pair off the first line forces G = 0. Then the
selected direction disappears on both sides. -/
theorem BasisSplit.of_maximizer {C : Finset ι} {n : ι → ℕ} {b l : ι → OnePoint K}
    {L : OnePoint K → LatticeFiltration A} {s : OnePoint K} {x y : LatticeFiltration A}
    (split : BasisSplit C n b l L s x y) (hb : Set.InjOn b C)
    {f g : Polynomial K} (co : IsCoprime f g)
    (best : ∀ f' g', IsCoprime f' g' →
      totalScore (fun i => 2 * n i) C b l f' g' ≤ totalScore (fun i => 2 * n i) C b l f g) :
    y = ((totalScore (fun i => 2 * n i) C b l f g).toNat : ℝ≥0) • L (projectiveMap f g s) ⊞₂ x := by
  obtain ⟨G, u, v, u', v', hG, h, h', det⟩ := exists_gap_basis n C b l hb
  have first := split G u v u' v' hG h h' det
  have compare := score_dichotomy hb hG h h' det co
  by_cases line : f * v = g * u
  · rw [compare.1 line, first f g co line,
      show (2 * (G : ℤ)).toNat = 2 * G by omega]
  · obtain ⟨f', g', coprime, same⟩ := primitive_pair u v
    have lower := best f' g' coprime
    rw [(score_dichotomy hb hG h h' det coprime).1 same] at lower
    have upper := compare.2 line
    obtain rfl : G = 0 := by omega
    rw [first f' g' coprime same, Int.toNat_eq_zero.2 (by omega)]
    simp

variable {M : ValuedSpace.{0} K} {Y : Type} [MetricSpace Y] [MetricCone Y]
  {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M67832 · lines 32–33 and P.M49581 · line 285
/-- The finite output is specified by all its steps. -/
def ReadsJet (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (s : OnePoint K) (R : ℕ) (x : LatticeFiltration (M.Sub Unit)) : Prop :=
  ∀ a, x.step a = JetSteps.output N id R ⊥ (fun v => (z v).step) s a

-- Project 11 · P.M96181 · lines 65–71
/-- The remaining geometric identity, specialized to integral inputs
and explicitly read at an affine query. The two radii can differ. -/
def AffineGapLaw (p : ℕ) [Fact p.Prime] (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (U : M.Sub Unit → Prop) : Prop :=
  ∀ (C : Finset (OnePoint (ZMod p))) (n : OnePoint (ZMod p) → ℕ)
    (b : OnePoint (ZMod p) ↪ OnePoint K) (l : OnePoint (ZMod p) → OnePoint K),
    (∀ v, b v ≠ OnePoint.infty) →
    ∀ (z z' : OnePoint K → LatticeFiltration (M.Sub Unit)) (R R' : ℕ),
    (∀ v ∈ C, IntegralLevels (z (b v)) R) → (∀ v ∈ C, IntegralLevels (z' (b v)) R') →
    (∀ v ∈ C, ∀ a, U ((z (b v)).step a)) →
    (∀ v ∈ C, z' (b v) = ((2 * n v : ℕ) : ℝ≥0) • L (l v) ⊞₂ z (b v)) →
    ∀ (s : K) (x y : LatticeFiltration (M.Sub Unit)),
    ReadsJet (C.map b) z (s : OnePoint K) R x → ReadsJet (C.map b) z' (s : OnePoint K) R' y →
    BasisSplit C n b l L (s : OnePoint K) x y

variable [DecidableEq K] [DecidableEq (OnePoint K)]
  {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}

-- Project 11 · P.M12300 · lines 102–106
def ProjectiveCovariance (J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y) : Prop :=
  ∀ (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (s : OnePoint K) (γ : GL (Fin 2) K),
    J.interpolate (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = J.interpolate N z s

-- Project 11 · P.M14438 · lines 32–58
omit [Fact p.Prime] in
/-- Read the same integral output after moving the nodes into one
affine chart. Any sufficiently large common radius works. -/
theorem readsJet_chart (integral : J.IntegralJetSteps) (cov : J.ProjectiveCovariance)
    (C : Finset (OnePoint (ZMod p))) (e b : OnePoint (ZMod p) ↪ OnePoint K)
    (γ : GL (Fin 2) K) (hb : ∀ v, γ • b v = e v)
    (z : OnePoint K → LatticeFiltration (M.Sub Unit)) (s : OnePoint (ZMod p)) (R : ℕ)
    (hz : ∀ v ∈ C, IntegralLevels (z (e v)) R) :
    ReadsJet (C.map b) (fun v => z (γ • v)) (b s) R (J.interpolate (C.map e) z (e s)) := by
  have nodes : (C.map b).image (γ • ·) = C.map e := by
    rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image]
    exact Finset.image_congr fun v _ => hb v
  have same := cov (C.map b) (fun v => z (γ • v)) (b s) γ
  simp only [nodes, hb, smul_inv_smul] at same
  rw [same]
  refine integral _ _ _ _ ?_
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
  rw [hb]
  exact hz u hu

variable [Infinite K] [Algebra (ZMod p) K]

-- Project 11 · P.M14438 · lines 60–82
theorem evenFibre_of_affine_gap (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (U : M.Sub Unit → Prop) (integral : J.IntegralJetSteps) (cov : J.ProjectiveCovariance)
    (directions : ∀ v, ∃ R, IntegralLevels ((2 : ℝ≥0) • L v) R)
    (gap : AffineGapLaw p L U) : J.EvenFibre (primeNodes K p) L U := by
  intro C n f g best z z' hz admissible sum s
  let e := primeNodes K p
  obtain ⟨γ, a, ha⟩ := Charts.exists_finite_chart (algebraMap (ZMod p) K)
  have inj : Function.Injective (fun v => (a v : OnePoint K)) := by
    intro v w eq
    apply e.injective
    exact (ha v).symm.trans ((congrArg (γ • ·) eq).trans (ha w))
  let b : OnePoint (ZMod p) ↪ OnePoint K := ⟨_, inj⟩
  have hb : ∀ v, γ • b v = e v := ha
  obtain ⟨F, G, co, score_eq, values, maximum⟩ :=
    Charts.exists_chart_maximizer (algebraMap (ZMod p) K) best γ b ha
  obtain ⟨R, hR⟩ := common_radius C (fun v => z (e v)) hz
  obtain ⟨R', hR'⟩ := common_radius C (fun v => z' (e v)) fun v hv => by
    obtain ⟨r, hr⟩ := directions (e v)
    have weighted := hr.smul (n v)
    rw [← mul_smul, mul_comm] at weighted
    rw [sum v hv]
    exact ⟨_, (show IntegralLevels (((2 * n v : ℕ) : ℝ≥0) • L (e v)) (n v * r) by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using weighted).box (hR v hv)⟩
  have split := gap C n b e (fun v => OnePoint.coe_ne_infty (a v)) (fun v => z (γ • v))
    (fun v => z' (γ • v)) R R' (fun v hv => by rw [hb]; exact hR v hv)
    (fun v hv => by rw [hb]; exact hR' v hv)
    (fun v hv => by rw [hb]; exact admissible v hv)
    (fun v hv => by rw [hb]; exact sum v hv) (a s) _ _
    (readsJet_chart integral cov C e b γ hb z s R hR)
    (readsJet_chart integral cov C e b γ hb z' s R' hR')
  have result := split.of_maximizer b.injective.injOn co
    (fun F' G' h => (maximum F' G' h).trans score_eq.ge)
  change J.interpolate (C.map e) z' (e s) =
    ((totalScore (fun v => 2 * n v) C b e F G).toNat : ℝ≥0) • L (projectiveMap F G (b s)) ⊞₂
      J.interpolate (C.map e) z (e s) at result
  rw [show totalScore (fun v => 2 * n v) C b e F G = score (fun v => 2 * n v) C f g from score_eq,
    values] at result
  exact result

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
