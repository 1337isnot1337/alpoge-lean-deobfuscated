import RationalAbc.LocalEstimate.JetDivision

/-!
# Keeping track of the local tests during division

Assume distinct finite nodes and integral jumps of radius R.
A numerator w passes at a node if w/Q lies in its lattice. Over an
algebraically closed field the tests recover the constraints at any
length representing w. For any polynomial vector y, Q²y passes since
Qy vanishes to order at least R and step −R is the whole space.

New lemmas for the affine case of P.M49581 lines 154–171, 200–211,
using P.M76080 lines 34–53 and 94–112.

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

def nodeCut (b : Fin k → K) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (R : ℕ) (j : Fin k) : Submodule K (RatFunc K ⊗[K] M.W) :=
  (localLattice (b j) (nodeLevels b z j)).comap
    ((embedPolynomial (halfModulus b (fun _ => R)))⁻¹ • LinearMap.id)

private theorem lattice_mul {c : K} {Z : ℤ → Submodule K M.W} (p : K[X])
    {w} (hw : w ∈ localLattice c Z) : embedPolynomial p • w ∈ localLattice c Z := by
  refine lattice_induction (embedPolynomial p • LinearMap.id) _ ?_ hw
  intro a r hr x hx
  change parameter c ^ (-a) • (embedPolynomial p • (r ⊗ₜ[K] x)) ∈ _
  rw [smul_tmul', smul_eq_mul]
  exact lattice_generator a (mul_mem (regular_polynomial _ p) hr) hx

include hb cover in
theorem shifts_pass (le : e ≤ f) (j : Fin k) :
    polynomials (JetSteps.span N id R ⊥ (fun v => (z v).step) e f) ≤ nodeCut b z R j := by
  refine span_induction le _ ?_
  rintro i _ _ ⟨x, hx, rfl⟩
  have sec := section_of_constraints hb cover hx (c := -(e : ℤ)) (by omega)
  change (embedPolynomial (halfModulus b (fun _ => R)))⁻¹ •
    (embedPolynomial (X ^ i : K[X]) • vectorPolynomial K e x) ∈ localLattice _ _
  rw [smul_comm]
  exact lattice_mul (M := M) _ (sec.node j)

include hb cover levels

theorem cleared_pass (j : Fin k) (x : Fin f → M.W) :
    embedPolynomial (denominator N id R) • vectorPolynomial K f x ∈ nodeCut b z R j := by
  let Q := halfModulus b (fun _ => R)
  have sq : denominator N id R = Q * Q := by
    rw [jet_denominator hb cover]
    simp only [Q, halfModulus, two_mul, pow_add, Finset.prod_mul_distrib]
  change (embedPolynomial Q)⁻¹ • (embedPolynomial (denominator N id R) •
    vectorPolynomial K f x) ∈ localLattice _ _
  rw [sq, map_mul, mul_smul, inv_smul_smul₀ (embed_ne_zero (halfModulus_ne_zero _ _))]
  obtain ⟨q, -, eq⟩ := factor_at (fun _ => R) hb j
  unfold Q
  rw [eq, map_mul, map_pow, embed_parameter, mul_smul]
  have low : nodeLevels b z j (-(R : ℤ)) = ⊤ := by
    unfold nodeLevels
    rw [Int.cast_neg, Int.cast_natCast, (levels j).2.1]
    exact top_unique fun _ _ => trivial
  have reg := regular_smul (s := (b j : OnePoint K)) (regular_polynomial _ q)
    (value_regular (vectorPolynomial_value (b j) f x))
  rw [← low] at reg
  simpa only [neg_neg, zpow_natCast] using lattice_regular (-(R : ℤ)) reg

theorem constraints_of_tests [IsAlgClosed K] {x : Fin e → M.W}
    (tests : ∀ j, vectorPolynomial K e x ∈ nodeCut b z R j) :
    x ∈ (constraints N id R ⊥ (fun v => (z v).step) e).1 := by
  let Q := halfModulus b (fun _ => R)
  let c := ((N.card * R : ℕ) : ℤ) - e + 1
  have sec : SectionAt b (nodeLevels b z) c ((embedPolynomial Q)⁻¹ • vectorPolynomial K e x) := by
    refine ⟨tests, fun s hs => ?_, ?_⟩
    · refine regular_smul ?_ (value_regular (vectorPolynomial_value s e x))
      rw [mem_regularAlgebra]
      simpa only [map_one, one_div] using regular_quotient 1 (nonzero_away (fun _ => R) hs)
    rw [vectorPolynomial_sum, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine regular_tensor (regular_at_infty c (halfModulus_ne_zero _ _) ?_) trivial
    have deg : Q.natDegree = N.card * R := by simp [Q, degree_halfModulus, node_count hb cover]
    rw [natDegree_X_pow, deg]
    unfold c
    omega
  obtain ⟨y, hy, eq⟩ := constraints_of_section hb cover levels sec (e := e) (by unfold c; omega)
  rw [smul_inv_smul₀ (embed_ne_zero (halfModulus_ne_zero _ _))] at eq
  rwa [← vectorPolynomial_injective K _ eq]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
