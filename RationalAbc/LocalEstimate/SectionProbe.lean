import RationalAbc.LocalEstimate.SectionShift

/-!
# Testing a shifted section against a filtration

On generators, shifting a sample changes the finite probe by a factor
of p. For a general section choose a generator at distance at most ε.
The error on either side is bounded by a constant times √ε. Thus the
identity extends to the completion.

The input probe is specified by its normalized values on generators
and by a continuity estimate. The finite pullback formula remains an
input, as does existence of a probe with the required estimates.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace ValuedLattice Coordinates.GaussianGrid
open scoped NNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K} {L : Type} [CompleteValuedLattice L] {C : Type}
  (D : SectionModel p M L C)

private theorem generates (f : ℕ) (c : C) :
    ∃ x, ∀ s, D.read s x = D.sample c (fieldShift K p f s) :=
  (D.realize _).2 fun ε hε => ⟨f, c, fun s => by simp [latticeDistance, hε.le]⟩

def generator (f : ℕ) (c : C) : L := (D.generates f c).choose

theorem read_generator (f : ℕ) (c : C) (s : OnePoint K) :
    D.read s (D.generator f c) = D.sample c (fieldShift K p f s) :=
  (D.generates f c).choose_spec s

-- Project 11 · P.M14359 · lines 99–101
theorem shift_generator (f : ℕ) (c : C) :
    D.shift.1 (D.generator f c) = D.generator f (D.pull c) := by
  apply D.ext
  intro t
  obtain ⟨s, rfl⟩ := fieldShift_onto (p := p) t
  rw [D.read_shift, D.read_generator, D.read_generator, fieldShift_comm, D.pulled]

-- Project 11 · P.M75643 · lines 137–148
theorem compare_generators {d d' : L → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x y, d x - d y ≤ a * √(latticeDistance x y))
    (h' : ∀ x y, d' x - d' y ≤ b * √(latticeDistance x y))
    (gen : ∀ f c, d (D.generator f c) ≤ d' (D.generator f c)) (x : L) : d x ≤ d' x := by
  have lim : Tendsto (fun ε : ℝ => d' x + (a + b) * √ε) (𝓝[>] 0) (𝓝 (d' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, c, close⟩ := D.dense x hε
  have bound : √(latticeDistance x (D.generator f c)) ≤ √ε := by
    refine Real.sqrt_le_sqrt ((D.uniform _ _ _).2 fun s => ?_)
    rw [D.read_generator]
    exact close s
  have rev : latticeDistance (D.generator f c) x = latticeDistance x (D.generator f c) := by
    rw [latticeDistance, latticeDistance, sup_comm, inf_comm]
  have left := (h x _).trans (mul_le_mul_of_nonneg_left bound ha)
  rw [← rev] at bound
  have right := (h' _ x).trans (mul_le_mul_of_nonneg_left bound hb)
  linarith [gen f c]

-- Project 11 · P.M75643 · lines 108–110,149–161 and P.M14359 · lines 102–104
theorem probe_shift (probe : OnePoint K → M.UnitFiltration → L → ℝ)
    (finite : C → OnePoint K → M.UnitFiltration → ℝ)
    (readGen : ∀ f c v z, probe v z (D.generator f c) =
      finite c (fieldShift K p f v) ((p : ℝ≥0) ^ f • z) / (p : ℝ) ^ f)
    (control : ∀ v z x y, probe v z x - probe v z y ≤ coneNorm z * √(latticeDistance x y))
    (pullProbe : ∀ c v z, finite (D.pull c) (fieldShift K p 1 v) ((p : ℝ≥0) • z) =
      (p : ℝ) * finite c v z)
    (v : OnePoint K) (z : M.UnitFiltration) (x : L) :
    probe (fieldShift K p 1 v) ((p : ℝ≥0) • z) (D.shift.1 x) = (p : ℝ) * probe v z x := by
  let d := fun y => probe (fieldShift K p 1 v) ((p : ℝ≥0) • z) (D.shift.1 y)
  let d' := fun y => (p : ℝ) * probe v z y
  have gen (f c) : d (D.generator f c) = d' (D.generator f c) := by
    unfold d d'
    rw [D.shift_generator, readGen, readGen, fieldShift_comm,
      ← mul_smul, mul_comm ((p : ℝ≥0) ^ f), mul_smul, pullProbe, mul_div_assoc]
  have val_eq : ∀ y, val (D.shift.1 y) = val y := D.shift.2
  have left (y w) : d y - d w ≤ coneNorm ((p : ℝ≥0) • z) * √(latticeDistance y w) := by
    have iso : latticeDistance (D.shift.1 y) (D.shift.1 w) = latticeDistance y w := by
      rw [latticeDistance, latticeDistance, ← D.shift.1.map_sup, ← D.shift.1.map_inf, val_eq, val_eq]
    rw [← iso]
    exact control _ _ _ _
  have right (y w) : d' y - d' w ≤ (p : ℝ) * coneNorm z * √(latticeDistance y w) := by
    unfold d'
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (control _ _ _ _) p.cast_nonneg
  have hz := mul_nonneg (p.cast_nonneg : (0 : ℝ) ≤ p) (coneNorm_nonneg z)
  exact le_antisymm
    (D.compare_generators (coneNorm_nonneg _) hz left right (fun f c => (gen f c).le) x)
    (D.compare_generators hz (coneNorm_nonneg _) right left (fun f c => (gen f c).ge) x)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel
