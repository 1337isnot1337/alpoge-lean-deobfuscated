import RationalAbc.LocalEstimate.WeightAction
import RationalAbc.LocalEstimate.RationalAction

/-!
# Reading a projected rational section at the query

We assume JetSectionFormula, which identifies the section span
with the finite output of the integer-level test. At the input
this hypothesis supplies a representative.
After the rational action and specialization it lets us read the
output. The change of the integer cutoff comes from transfer_section.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open GapFrame

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}

-- Project 11 · P.M77634 · line 146 (also P.M52795 line 17)
def slotSubspace (T : M.Sub Unit) : Submodule K M.W :=
  T.1.comap (LinearMap.pi fun _ => LinearMap.id)

-- Project 11 · P.M83111 · lines 17–18
private theorem mem_stable {T : M.Sub Unit} {f : M.toSubmoduleModel.endomorphismAlgebra}
    (h : Stabilizes f T) : ∀ x ∈ slotSubspace T, f.1 x ∈ slotSubspace T :=
  fun _ hx => h ⟨_, hx, rfl⟩

-- Project 11 · P.M76080 · lines 15, 114–129
/-- A remaining comparison with the coefficient construction. Both
directions include queries at nodes and all integer levels. -/
def JetSectionFormula (M : ValuedSpace.{0} K) : Prop :=
  ∀ {k : ℕ} (b : Fin k → K) (N : Finset (OnePoint K)), Function.Injective b →
    (∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v) →
    ∀ (z : OnePoint K → LatticeFiltration (M.Sub Unit)) (R : ℕ),
    (∀ j, IntegralLevels (z (b j)) R) → ∀ (s : K) (c : ℤ) (x : M.W),
    x ∈ slotSubspace (JetSteps.output N id R ⊥ (fun v => (z v).step) s c) ↔
      ∃ w ∈ sectionSpan b (fun j a => slotSubspace ((z (b j)).step a)) c, HasValue s w x

-- Project 11 · P.M83111 · lines 53–59, 127–132
/-- In target coordinates the weight-i projection of a vector at level a
of y lies at level a + n(2i+1) of the new filtration (2n) • L v ⊞₂ y. -/
theorem WeightAction.node_step (A : WeightAction P ρ)
    (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (direction : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1)
    (v : OnePoint K) (n : ℕ) (y : LatticeFiltration (M.Sub Unit)) (a : ℝ)
    (hy : A.Admissible (y.step a)) (i : ℤ) {x : M.W} (hx : x ∈ slotSubspace (y.step a)) :
    (ρ (targetFrame v)).1.1 ((P.π i).1 x) ∈ slotSubspace
      ((((2 * n : ℕ) : ℝ≥0) • L v ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have back := mem_stable (A.stable _ hy (targetFrame v)) _ (mem_stable (hy.1 i) x hx)
  refine Sub.le_iff_mem.1 (inf_le_step_box (((2 * n : ℕ) : ℝ≥0) • L v) y (n * (2 * i + 1)) a)
    (fun _ => (ρ (targetFrame v)).1.1 ((P.π i).1 x)) ⟨?_, back⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LatticeFiltration.step_zero]
  have eq : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
  rw [step_smul_of_ne_zero (by positivity), direction]
  push_cast
  rw [eq, Int.ceil_intCast]
  have le : operatorImage (P.π i) ≤ P.atLeast i :=
    le_iSup₂ (f := fun j (_ : j ≥ i) => operatorImage (P.π j)) i le_rfl
  exact ⟨fun _ => (P.π i).1 x, le ⟨fun _ => x, trivial, rfl⟩, rfl⟩

-- Project 11 · P.M83111 · lines 108–125
-- Project 11 · P.M96181 · lines 16–37
/-- The action over the function field must agree with the given
field action and its weight and shear coefficients. We take this
action and the formula for reading a jet as separate hypotheses. -/
theorem WeightAction.projected_transfer (A : WeightAction P ρ)
    (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (direction : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1)
    (formula : JetSectionFormula M) {m : ℕ} (E : RationalAction K M.W m)
    (proj : ∀ i, E.π i = (P.π i).1)
    (down : ∀ l, E.U l = (A.down l).1) (up : ∀ l, E.V l = (A.up l).1)
    (act : ∀ g, (E.ρ g).1 = (ρ g).1.1) :
    ProjectedTransfer P ρ L A.Admissible := by
  intro k b l n N injective cover z z' R R' hz hz' adm add G g frame t β h s spec i c
  refine Sub.mapEnd_le_iff.2 fun x hx => ?_
  obtain ⟨w, hw, value⟩ := (formula b N injective cover z R hz s c (x ())).1 hx
  have atQuery := E.specialize_value s _ h spec _ _ (value_baseChange (E.π i) value)
  rw [act, proj] at atQuery
  apply (formula b N injective cover z' R' hz' s (c + G * (2 * i + 1))
    ((ρ h).1.1 ((P.π i).1 (x ())))).2
  refine ⟨_, ?_, atQuery⟩
  rw [← proj i]
  refine RationalAction.transfer_section (R := E) (z := fun j a => slotSubspace ((z (b j)).step a))
    (z' := fun j a => slotSubspace ((z' (b j)).step a))
    frame (fun j a k => ?_) (fun j a k => ?_) (fun j a k u hu => ?_) t β i hw
  · rw [down, up]
    exact ⟨mem_stable ((adm j a).2 k).1, mem_stable ((adm j a).2 k).2⟩
  · rw [proj]
    exact mem_stable ((adm j a).1 k)
  · rw [act, proj, add, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
    exact A.node_step L direction (l j) (n j) _ _ (adm j a) k hu

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
