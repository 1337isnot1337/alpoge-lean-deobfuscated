import RationalAbc.LocalEstimate.JetMultiples

/-!
# When the rational sections compute a jet

Take distinct finite nodes with integral jumps over an algebraically
closed field. At short lengths every constrained polynomial belongs to
the coefficient family because its multiple by the denominator is in
the shifted span. At long lengths level −R is the whole space.

We use two properties of the shifted coefficient spaces. For every
finite s, including each node, we need cancellation of X − s and
control of all values by the diagonal length.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {k : ℕ} {b : Fin k → K} {N : Finset (OnePoint K)}
  {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {R : ℕ}

-- Project 11 · P.M49581 · lines 200–211, 267, 285–292.
-- Only the parameter X − s is needed for cancellation. The comparison of
-- values is one inequality from the supremum identity at p = (s, 1).
def JetSaturation (M : ValuedSpace.{0} K) : Prop :=
  ∀ (N : Finset (OnePoint K)) (R : ℕ) (z : OnePoint K → LatticeFiltration (M.Sub Unit)),
    (∀ v ∈ N, v ≠ OnePoint.infty) → (∀ v ∈ N, IntegralLevels (z v) R) →
    ∀ e,
      let a := coefficientFamily N R z e
      CancelsParameter a ∧ ∀ (s : K) f, (a f).map (evaluation (s, 1) f) ≤
        (a e).map (evaluation (s, 1) e)

-- The small-length case of P.M49581 lines 229–236.
theorem short_inclusion {e : ℕ} (short : e ≤ 2 * (N.card * R) + 1)
    (deg : (denominator N id R).natDegree ≤ 2 * (N.card * R)) :
    constraints N id R ⊥ (fun v => (z v).step) e ≤ coefficientFamily N R z e e := by
  rw [coefficientFamily, min_eq_left short, ← Sub.map_le_iff_le_comap3]
  exact polynomial_of_monomials shift_mem (Nat.add_le_add_left deg _)

variable [IsAlgClosed K]
  (hb : Function.Injective b) (cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v)
  (levels : ∀ j, IntegralLevels (z (b j)) R)
include hb cover levels

-- New direct proof of the constant-vector case of P.M49581 lines 224–227.
-- Q is the half modulus. The section Q ⊗ x at level −d has numerator
-- Q² ⊗ x, so after dividing by the common denominator it represents x.
theorem constant_at_long_length {e : ℕ} (long : 2 * (N.card * R) + 1 ≤ e) (x : M.W) :
    (fun _ : Fin 1 => x) ∈ (coefficientFamily N R z e 1).1 := by
  let d := N.card * R
  let Q := halfModulus b (fun _ => R)
  have deg : Q.natDegree = d := by simp [Q, d, degree_halfModulus, node_count hb cover]
  have sectionQ : SectionAt b (nodeLevels b z) (-(d : ℤ)) (embedPolynomial Q ⊗ₜ x) := by
    refine ⟨fun v => ?_, fun s _ => regular_tensor (regular_polynomial s _) trivial, ?_⟩
    · obtain ⟨q, -, eq⟩ := factor_at (fun _ => R) hb v
      have hx : x ∈ nodeLevels b z v (-(R : ℤ)) := by
        unfold nodeLevels
        rw [Int.cast_neg, Int.cast_natCast, (levels v).2.1]
        exact (show (fun _ : Unit => x) ∈ (⊤ : M.Sub Unit).1 from trivial)
      have h := lattice_generator (c := b v) _ (regular_polynomial (b v) q) hx
      rw [neg_neg, zpow_natCast, smul_tmul', smul_eq_mul] at h
      unfold Q
      rw [eq, map_mul, map_pow, embed_parameter]
      exact h
    · rw [smul_tmul', smul_eq_mul]
      refine regular_tensor ?_ trivial
      rw [mem_regularAlgebra]
      simpa only [map_one, div_one] using
        regular_at_infty (-(d : ℤ)) (p := Q) (q := 1) one_ne_zero (by rw [deg]; omega)
  obtain ⟨y, hy, eq⟩ := constraints_of_section hb cover levels sectionQ
    (e := 2 * d + 1) (by unfold d; omega)
  have sq : denominator N id R = Q * Q := by
    rw [jet_denominator hb cover]
    simp only [Q, halfModulus, two_mul, pow_add, Finset.prod_mul_distrib]
  have deg₂ : (denominator N id R).natDegree ≤ 2 * d := by
    rw [sq]
    exact (natDegree_mul_le.trans (by rw [deg, two_mul]))
  rw [coefficientFamily, min_eq_right long]
  apply Sub.mem_comap2.2
  apply shift_mem 0 (by omega)
  refine ⟨y, hy, vectorPolynomial_injective K _ ?_⟩
  rw [vectorPolynomial_multiply (by rw [natDegree_X_pow]; omega),
    vectorPolynomial_multiply (Nat.add_le_add_left deg₂ 1), eq, sq]
  simp only [Q, vectorPolynomial_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero, map_one, map_mul, one_smul, smul_tmul', smul_eq_mul, mul_one]

-- Project 11 · P.M76080 · lines 114–118, with the long case above.
theorem jet_of_representative (sat : JetSaturation M) {c : ℤ} {s : K} {x : M.W}
    {w} (hw : w ∈ sectionSpan b (nodeLevels b z) c) (val : HasValue s w x) :
    x ∈ slotSubspace (JetSteps.output N id R ⊥ (fun v => (z v).step) s c) := by
  let e := (((N.card * R : ℕ) : ℤ) - c + 1).toNat
  have finite : ∀ v ∈ N, v ≠ OnePoint.infty := by
    intro v hv
    obtain ⟨j, rfl⟩ := (cover v).1 hv
    simp
  have int : ∀ v ∈ N, IntegralLevels (z v) R := by
    intro v hv
    obtain ⟨j, rfl⟩ := (cover v).1 hv
    exact levels j
  obtain ⟨cancel, read⟩ := sat N R z finite int e
  rw [JetSteps.output, Int.ceil_intCast, sup_bot_eq]
  rcases le_total e (2 * (N.card * R) + 1) with short | long
  · have deg : (denominator N id R).natDegree ≤ 2 * (N.card * R) := by
      simp [jet_denominator hb cover, degree_halfModulus, node_count hb cover, mul_left_comm]
    have closed : AdmitsMultiples (coefficientFamily N R z e) := coefficient_multiples z e deg
    refine value_in_image closed cancel s _ (read s) ?_ val
    refine (Submodule.span_le (p := clearedSpace closed)).2 (fun u hu => ?_) hw
    obtain ⟨y, hy, eq⟩ := constraints_of_section hb cover levels hu (e := e)
      (by unfold e; omega)
    exact ⟨_, halfModulus_ne_zero b (fun _ => R), e, y, short_inclusion short deg hy, eq.symm⟩
  · apply read s 1
    refine ⟨_, constant_at_long_length hb cover levels long x, ?_⟩
    funext i
    change matrixAction M.W (evaluation (s, 1) 1) (fun _ => x) i = x
    simp [matrixAction_apply, evaluation]

omit hb cover levels in
theorem jetSectionFormula_of_saturation (sat : JetSaturation M) : JetSectionFormula M := by
  intro k b N hb cover z R levels s c x
  exact ⟨representative_of_jet hb cover,
    fun ⟨_, hw, val⟩ => jet_of_representative hb cover levels sat hw val⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
