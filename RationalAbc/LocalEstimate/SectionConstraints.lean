import RationalAbc.LocalEstimate.JetRepresentatives
import RationalAbc.LocalEstimate.PolynomialReconstruction
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The pole test recovers the jet constraints

For a section w, steps above R vanish, so the half modulus Q clears
its finite poles. At level c with deg Q < c + e, reconstruction gives
a column of length e for Qw. At bᵥ a functional killing step R − j
sees pole order at most R − j − 1 in w, with a negative bound forcing
vanishing. On Qw this gives divisibility by (X − bᵥ)^(j+1). Hence
every such functional kills the j-th local coefficient.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M27062 · lines 18–20, 101–114
theorem clear_reduced (r : RatFunc K) : embedPolynomial r.denom * r = embedPolynomial r.num := by
  have h := embed_ne_zero r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem factor_of_regular {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K}
    (hr : r ∈ regularAlgebra (c : OnePoint K)) (h : embedPolynomial p = parameter c ^ j * r) :
    (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, embed_parameter, h, ← clear_reduced r]
  ring

private theorem local_coeff_zero {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C,
    add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

-- New proof of the invertibility needed at P.M76080 lines 107–111.
private theorem invertible_translate (c : K) (e : ℕ) :
    IsUnit (changeMatrix (nodeMatrix (c : OnePoint K)) e).det := by
  let t := changeMatrix (nodeMatrix (c : OnePoint K)) e
  have coeff (i j : Fin e) : t i j = ((X - C c) ^ (j : ℕ)).coeff i := by
    simp [t, changeMatrix, linearForm, nodeMatrix, sub_eq_add_neg]
  have tri : t.IsUpperTriangular := by
    intro i j h
    rw [coeff]
    exact coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_pow] using (show j.val < i.val from h))
  have diag (i : Fin e) : t i i = 1 := by
    rw [coeff]
    simpa [natDegree_pow] using ((monic_X_sub_C c).pow (i : ℕ)).coeff_natDegree
  change IsUnit t.det
  rw [Matrix.det_of_isUpperTriangular tri, Finset.prod_eq_one fun i _ => diag i]
  exact isUnit_one

variable {k : ℕ} {b : Fin k → K} {N : Finset (OnePoint K)}
  {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {R : ℕ}

-- Project 11 · P.M76080 · lines 18–21, 79–91
theorem node_coefficient (hb : Function.Injective b) {e : ℕ} (v : Fin k)
    {u : Fin e → M.W} {w} (hw : w ∈ localLattice (b v) (nodeLevels b z v))
    (h : ∑ j : Fin e, embedPolynomial ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j =
      embedPolynomial (halfModulus b (fun _ => R)) • w) (j : Fin e) :
    u j ∈ nodeLevels b z v (R - (j : ℕ) : ℤ) := by
  have anti : Antitone (nodeLevels b z v) :=
    fun _ _ le => Submodule.comap_mono ((z (b v)).anti (Int.cast_le.2 le))
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, eq⟩ := factor_at (fun _ => R) hb v
  have hr := regular_of_annihilator anti ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine local_coeff_zero (c := b v) (fun j => φ (u j)) j
    (factor_of_regular (mul_mem (regular_polynomial (b v) q) hr) ?_)
  have power : parameter (b v) ^ R = parameter (b v) ^ ((j : ℕ) + 1) *
      parameter (b v) ^ ((R : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (parameter_ne_zero _)]
    congr 1
    push_cast
    ring
  rw [← extendFunctional_sum, h, map_smul, eq, map_mul, map_pow, embed_parameter, power, smul_eq_mul]
  ring

-- The final step of P.M76080 lines 107–112 uses only the local tests
-- when a polynomial representative of the required length is already given.
theorem constraints_of_polynomial (hb : Function.Injective b)
    (cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v) {e : ℕ} {x : Fin e → M.W} {w}
    (tests : ∀ v, w ∈ localLattice (b v) (nodeLevels b z v))
    (hx : vectorPolynomial K e x = embedPolynomial (halfModulus b (fun _ => R)) • w) :
    x ∈ (constraints N id R ⊥ (fun v => (z v).step) e).1 := by
  refine (constraint_test cover).2 fun v => ?_
  let t := changeMatrix (nodeMatrix (b v : OnePoint K)) e
  have hu : matrixAction M.W t (matrixAction M.W t⁻¹ x) = x := by
    rw [← matrixAction_mul_apply, Matrix.mul_nonsing_inv _ (invertible_translate _ _), matrixAction_one_apply]
  exact ⟨_, node_coefficient hb v (tests v) (by rw [← vectorPolynomial_translate, hu, hx]), hu⟩

-- Project 11 · P.M76080 · lines 94–112
theorem constraints_of_section [IsAlgClosed K]
    (hb : Function.Injective b) (cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v)
    (levels : ∀ v, IntegralLevels (z (b v)) R)
    {c : ℤ} {w} (hw : SectionAt b (nodeLevels b z) c w) {e : ℕ}
    (he : ((N.card * R : ℕ) : ℤ) < c + e) :
    ∃ x ∈ (constraints N id R ⊥ (fun v => (z v).step) e).1,
      vectorPolynomial K e x = embedPolynomial (halfModulus b (fun _ => R)) • w := by
  have high (v : Fin k) (a : ℤ) (ha : (R : ℤ) < a) : nodeLevels b z v a = ⊥ := by
    have h : (z (b v)).step a ≤ ⊥ := (levels v).2.2 ▸ (z (b v)).anti (by exact_mod_cast ha)
    exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()
  have hQ := embed_ne_zero (halfModulus_ne_zero b (fun _ => R))
  have regular (s : K) : embedPolynomial (halfModulus b (fun _ => R)) • w ∈
      regularVectors (s : OnePoint K) (⊤ : Submodule K M.W) := by
    by_cases hs : ∀ v, s ≠ b v
    · exact regular_smul (regular_polynomial s _) (hw.off s hs)
    obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
    obtain ⟨q, -, eq⟩ := factor_at (fun _ => R) hb v
    rw [eq, mul_comm, map_mul, mul_smul, map_pow, embed_parameter]
    exact regular_smul (regular_polynomial _ q) (clear_poles (high v) (hw.node v))
  obtain ⟨x, hx⟩ := polynomial_reconstruction _ regular (halfModulus_ne_zero b (fun _ => R))
    (c := c) (e := e) (by simpa [degree_halfModulus, node_count hb cover] using he)
    (by rw [mul_smul, inv_smul_smul₀ hQ]; exact hw.infty)
  exact ⟨x, constraints_of_polynomial hb cover hw.node hx, hx⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
