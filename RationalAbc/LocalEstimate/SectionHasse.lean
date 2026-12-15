import RationalAbc.LocalEstimate.SectionHeight
import Mathlib.Algebra.Polynomial.Div

/-!
# Clearing Hasse derivatives at all affine nodes

Project 11, P.M90125:17–44 and P.M66005:10–40. A Hasse derivative
of order j can lower the order of vanishing at a node by j. Multiply
by j copies of the entire node polynomial to restore every condition.
For k affine nodes we allow the length to grow by jk. The archived
projective argument obtains the sharper j(k−2) after a change of
coordinates. Only jk is needed for the shifted local comparison.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open Polynomial
open Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K : Type} [Field K] {k e : ℕ}

-- P.M90125:17–44.
theorem hasse_X_mul (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem hasse_linear_mul (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasse_X_mul,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem clear_linear_factor (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasse_linear_mul, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

/-- P.M90125:46–50 with every node retained. -/
def clearHasse (b : Fin k → K) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (halfModulus b (fun _ => j)) ∘ₗ hasseDeriv j

theorem clearHasse_apply (b : Fin k → K) (j : ℕ) (p : K[X]) :
    clearHasse b j p = halfModulus b (fun _ => j) * hasseDeriv j p := rfl

theorem clearHasse_degree (b : Fin k → K) (j : ℕ) {p : K[X]} (low : p.natDegree < e) :
    (clearHasse b j p).natDegree < e + j * k := by
  rw [clearHasse_apply]
  refine natDegree_mul_le.trans_lt ?_
  rw [degree_halfModulus]
  have h := natDegree_hasseDeriv_le p j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm k j]
  omega

/-- The cleared transformation is triangular in each node's local basis. -/
theorem clearHasse_zero (b : Fin k → K) (v : Fin k) (j i r : ℕ) (hr : r < i) :
    (taylor (b v) (clearHasse b j ((X - C (b v)) ^ i))).coeff r = 0 := by
  have factor : (X - C (b v)) ^ j ∣ halfModulus b (fun _ => j) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  have atNode : (X - C (b v)) ^ i ∣ clearHasse b j ((X - C (b v)) ^ i) := by
    rw [clearHasse_apply]
    refine dvd_trans ?_ (mul_dvd_mul_right factor (hasseDeriv j ((X - C (b v)) ^ i)))
    simpa only [map_one, one_mul, map_neg, ← sub_eq_add_neg, mul_one]
      using clear_linear_factor (1 : K) (-(b v)) i j 1
  obtain ⟨g, hg⟩ := atNode
  refine X_pow_dvd_iff.mp ?_ r hr
  rw [hg, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  exact dvd_mul_right _ _

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
