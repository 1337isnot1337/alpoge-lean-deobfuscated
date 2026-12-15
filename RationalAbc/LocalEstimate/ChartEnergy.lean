import RationalAbc.LocalEstimate.AffineWindow
import RationalAbc.LocalEstimate.WindowChart
import RationalAbc.LocalEstimate.WindowSum

/-!
# Reading the energy in a convenient chart

The norm of an evaluated section is independent of the query. Move
the nodes off zero and infinity, compute the integral step dimensions
at zero, and carry their upper bound back by substitution. Only the
integer jet formula is used here. The change of query does not identify
the two filtrations, whose actual subspaces may differ.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Matrix RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open SubmoduleModel ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open JetSteps

variable {K : Type} [Field K] [DecidableEq K] [DecidableEq (OnePoint K)]
  {M : ValuedSpace.{0} K} {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y)

-- Project 11 · P.M07097 · lines 35–55, using the one-sided count
-- in an affine chart and the constant tests of P.M12300 lines 62–64.
theorem integral_chart [Infinite K] (integral : J.IntegralJetSteps)
    {N : Finset (OnePoint K)} (z : OnePoint K → M.UnitFiltration)
    (s : OnePoint K) {R k : ℕ} (size : N.card = k)
    (levels : ∀ v ∈ N, IntegralLevels (z v) R) :
    ∃ y : M.UnitFiltration, IntegralLevels y (k * R) ∧
      y.firstMoment = ∑ v ∈ N, (z v).firstMoment ∧
      coneNorm y = coneNorm (J.interpolate N z s) ∧
      ∀ e : ℕ, ∑ j ∈ Finset.range e, subspaceLength (y.step ((k * R : ℕ) - j)) ≤
        subspaceLength (constraints N id R ⊥ (fun v => (z v).step) e) := by
  obtain ⟨γ, b, inj, cover, away⟩ := chart_avoiding_zero size
  let q := γ⁻¹ • ((0 : K) : OnePoint K)
  let y := J.interpolate N z q
  let z' := fun v => z (γ⁻¹ • v)
  have ints : ∀ i, IntegralLevels (z' (b i)) R := by
    intro i
    obtain ⟨w, hw, eq⟩ := Finset.mem_image.1 ((cover _).2 ⟨i, rfl⟩)
    unfold z'
    rw [← eq, inv_smul_smul]
    exact levels w hw
  have jet : ReadsJet (N.image (γ • ·)) z' (0 : K) R y := by
    intro a
    rw [show y = J.interpolate N z q from rfl, integral N z q R levels]
    have idmap : OnePoint.map (RingHom.id K) = id := by funext x; cases x <;> rfl
    have moved := output_move γ (RingHom.id K) N R z q a
    rw [idmap, show γ • q = ((0 : K) : OnePoint K) from smul_inv_smul γ _] at moved
    exact moved.symm
  refine ⟨y, finite_levels inj cover ints jet, J.interpolate_firstMoment N z q, ?_, fun e => ?_⟩
  · simp only [y, interpolate, J.eval_norm]
  · exact (dimension_at_zero_le inj cover ints away jet e).trans (chart_length_le γ N z R e)

namespace IntegralTriple

-- The second chart in P.M17080 line 58 swaps the coordinates.
-- The node matrix at infinity also changes a sign in the second row.
-- A triangular factor keeps the column inside the jet test.
omit [DecidableEq K] [DecidableEq (OnePoint K)] in
theorem constraints_le_jets (T : IntegralTriple M) {N : Finset (OnePoint K)}
    (z : OnePoint K → M.UnitFiltration) (nodes : Fin 3 → OnePoint K)
    (mem : ∀ v, nodes v ∈ N) (hz : ∀ v, z (nodes v) = ![T.x₀, T.x', T.x₁] v)
    (atZero : nodes 0 = ((0 : K) : OnePoint K))
    (atInf : nodes 1 = OnePoint.infty) (atOne : nodes 2 = ((1 : K) : OnePoint K)) (e : ℕ) :
    constraints N id T.R ⊥ (fun v => (z v).step) e ≤ T.jets e := by
  simp only [constraints, id_eq, Sub.pow_bot, sup_bot_eq, jets]
  refine le_iInf fun v => iInf_le_of_le (⟨nodes v, mem v⟩ : ↥N) ?_
  change (productSpace (fun j : Fin e => (z (nodes v)).step (T.R - j))).map
    (changeMatrix (nodeMatrix (nodes v)) e) ≤ _
  rw [hz]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
  · simp only [atZero, show nodeMatrix ((0 : K) : OnePoint K) = charts K 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nodeMatrix, charts], le_refl]
  · rw [atInf]
    let H : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]
    have flip : nodeMatrix (OnePoint.infty : OnePoint K) = H * charts K 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [nodeMatrix, H, charts, Matrix.mul_apply, Fin.sum_univ_two]
    rw [flip, changeMatrix_mul, ← Sub.map_map]
    exact Sub.map_mono2 _ (triangular_product _ (fun i j hij =>
      T.x'.anti (sub_le_sub_left (Nat.cast_le.2 hij) _)) (show H 0 1 = 0 from rfl))
  · simp only [atOne, show nodeMatrix ((1 : K) : OnePoint K) = charts K 2 from rfl, le_refl]

end IntegralTriple
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
