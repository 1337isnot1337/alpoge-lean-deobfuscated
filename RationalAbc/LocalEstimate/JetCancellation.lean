import RationalAbc.LocalEstimate.JetNodeTests

/-!
# Cancelling a linear factor from the coefficient family

Assume the cleared vector D w times X − s belongs to the shifted
span. Division gives a short remainder u and a shifted quotient v.
The difference D w − v is regular at s and (X − s)(D w − v) = u,
so it has a short polynomial representative. Both D w and v pass
the node tests. Their difference does too, hence its representative
already belongs to the short constraint space. Add v back.

An alternative proof for the affine parameter in P.M49581 lines
154–171 and 200–211, with D = Q² and common radius R.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {k : ℕ} {b : Fin k → K} {N : Finset (OnePoint K)}
  {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {R e f : ℕ}
  (hb : Function.Injective b) (cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v)
  (levels : ∀ j, IntegralLevels (z (b j)) R)

include hb cover in
theorem denominator_degree (R : ℕ) :
    (denominator N id R).natDegree ≤ 2 * (N.card * R) := by
  simp [jet_denominator hb cover, degree_halfModulus, node_count hb cover, mul_left_comm]

include hb cover in
theorem family_test {x : Fin f → M.W} :
    x ∈ (coefficientFamily N R z e f).1 ↔
      embedPolynomial (denominator N id R) • vectorPolynomial K f x ∈
        polynomials (JetSteps.span N id R ⊥ (fun a => (z a).step)
          (min e (2 * (N.card * R) + 1)) (f + 2 * (N.card * R))) := by
  rw [coefficientFamily, Sub.mem_comap2, ← mem_polynomials,
    vectorPolynomial_multiply (Nat.add_le_add_left (denominator_degree hb cover R) f)]

variable [IsAlgClosed K]
include hb cover levels

private theorem short_remainder (le : e ≤ f) (s : K)
    {w} (hw : w ∈ regularVectors (s : OnePoint K) (⊤ : Submodule K M.W))
    (pass : ∀ j, w ∈ nodeCut b z R j)
    (short : parameter s • w ∈ polynomials (constraints N id R ⊥ (fun a => (z a).step) e)) :
    w ∈ polynomials (JetSteps.span N id R ⊥ (fun a => (z a).step) e f) := by
  obtain ⟨u, _, eq⟩ := short
  have eq' : parameter s • w =
      vectorPolynomial K (e + 1) (matrixAction M.W (multiply (1 : K[X]) e (e + 1)) u) := by
    rw [vectorPolynomial_multiply (by simp), map_one, one_smul, eq]
  obtain ⟨x, rfl, -⟩ := cancel_parameter hw _ eq'
  have hx := constraints_of_tests hb cover levels pass
  have bound : e + (1 : K[X]).natDegree ≤ f := by simpa using le
  simpa only [map_one, one_smul] using polynomial_multiply bound
    (polynomial_of_monomials (shift_mem (N := N) (R := R) (z := z)) bound) (mem_polynomials.2 hx)

theorem family_cancel (length : ℕ) : CancelsParameter (coefficientFamily N R z length) := by
  intro s f x hx
  rcases eq_or_ne f 0 with rfl | hf
  · rw [show x = 0 from Subsingleton.elim _ _]
    exact zero_mem _
  let d := N.card * R
  let D := embedPolynomial (denominator N id R)
  let w := vectorPolynomial K f x
  let m := min length (2 * d + 1)
  let l := f + 2 * d
  have le : m ≤ l := by unfold m l; omega
  have h := (family_test hb cover).1 (Sub.mem_comap2.1 hx)
  rw [vectorPolynomial_multiply (by rw [natDegree_X_sub_C]), embed_parameter,
    smul_comm, add_right_comm f 1] at h
  obtain ⟨u, hu, v, hv, eq⟩ := divide_shifts s le h
  have reg : D • w - v ∈ regularVectors (s : OnePoint K) (⊤ : Submodule K M.W) := by
    obtain ⟨y, _, rfl⟩ := hv
    exact sub_mem (regular_smul (regular_polynomial _ _)
      (value_regular (vectorPolynomial_value s f x))) (value_regular (vectorPolynomial_value s _ y))
  have tests (j : Fin k) : D • w - v ∈ nodeCut b z R j :=
    sub_mem (cleared_pass hb cover levels j x) (shifts_pass hb cover le j hv)
  have short : parameter s • (D • w - v) ∈ polynomials (constraints N id R ⊥ (fun a => (z a).step) m) := by
    change parameter s • (embedPolynomial (denominator N id R) • vectorPolynomial K f x - v) ∈ _
    rwa [smul_sub, eq, add_sub_cancel_right]
  have rem := short_remainder hb cover levels le s reg tests short
  apply (family_test hb cover).2
  simpa only [sub_add_cancel] using add_mem rem hv

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
