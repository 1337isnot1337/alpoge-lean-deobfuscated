import RationalAbc.LocalEstimate.ReductionCost
import RationalAbc.LocalEstimate.CongruenceDegrees

/-!
# Why coefficient 90 suffices for the arithmetic loss

Project 11, P.M66684:81–115 and P.M40518:13–38,66–74,88–94.
The graph matrix [t | −1] acts from e+2R coordinates to 2R. Thus
the height error uses their sum e+4R. Projecting the kernel on the
product of the full first factor and Λ gives the section space.

We assume the finite-prime degree inequality for this map, its
rank and matrix height bounds, and the projection estimate. The
calculation below combines them with no correction primes and
equal node degrees. It also gives the terminal estimate used by
WordDegrees when there are no primes in the sum.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
namespace SectionCosts

-- P.M40518:13–38. The three errors use two arguments, both at most 7m.
private theorem log_dimension {e m H : ℕ} (he : e ≤ 7 * m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    wordError e ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have grow : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have pos : 0 ≤ Real.log (2 * H * m) := Real.log_nonneg (by linarith)
  have bound : (e : ℝ) ≤ 7 * m := by exact_mod_cast he
  rcases e.eq_zero_or_pos with rfl | h
  · simp only [wordError, Nat.cast_zero, zero_mul]
    positivity
  have log : Real.log (2 * e) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) grow 4))
    rw [mul_pow]
    linarith [le_self_pow₀ hm' four_ne_zero]
  have first := mul_le_mul_of_nonneg_left log (Nat.cast_nonneg e)
  have second := mul_le_mul_of_nonneg_right bound pos
  have third := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) pos
  unfold wordError
  linarith

/-- For one scalar loss and a nonpositive image degree, bound the
combined errors. In of_graph the loss is a sum over a finite set. -/
theorem graph_estimate {R H e : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) (he : e ≤ 3 * R)
    {input kernel image sectionDegree localLoss overhead rank : ℝ}
    (degree : input - kernel - image + localLoss ≤ overhead)
    (height : overhead ≤ rank * Real.log ((2 * (H : ℝ)) ^ (e - 1)) +
      2 * wordError (e + 2 * (2 * R)))
    (project : kernel ≤ sectionDegree + wordError (e + 2 * R))
    (size : rank ≤ (2 * R : ℕ)) (nonpos : image ≤ 0) :
    input + localLoss - 90 * R ^ 2 * Real.log (2 * H * R) ≤ sectionDegree := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have log : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have up : Real.log (2 * H) ≤ Real.log (2 * H * R) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have amount : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * R ^ 2 := by
    have num : 2 * R * (e - 1) ≤ 2 * R * (3 * R) := Nat.mul_le_mul_left _ (by omega)
    exact (by exact_mod_cast num : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * R * (3 * R)).trans_eq (by ring)
  have leading := mul_le_mul amount up log (by positivity)
  have large : 1 ≤ (2 * (H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have scale := mul_le_mul_of_nonneg_right size (Real.log_nonneg large)
  rw [Real.log_pow, ← mul_assoc] at scale height
  linarith only [degree, height, project, nonpos, leading, scale,
    log_dimension (e := e + 2 * R) (by omega) hR hH,
    log_dimension (e := e + 2 * (2 * R)) (by omega) hR hH]

/-- Apply the graph argument at e = j + 1. In the application, input
degree −kd comes from the product of the k node conditions. -/
def of_graph {k ρ H : ℕ} {d : ℝ} (hH : 1 ≤ H) (penalty : ℕ → Nat.Primes → ℝ)
    (degree : ℕ → ℝ) (nonneg : ∀ e P, 0 ≤ penalty e P) (nonpos : ∀ e, degree e ≤ 0)
    (graph : ∀ e, 1 ≤ e → e ≤ 2 * (k * ρ) → ∃ kernel image overhead rank : ℝ,
      (∀ F : Finset Nat.Primes, -(k * d) - kernel - image +
        ∑ P ∈ F, penalty e P * Real.log (P : ℕ) ≤ overhead) ∧
      overhead ≤ rank * Real.log ((2 * (H : ℝ)) ^ (e - 1)) + 2 * wordError (e + 2 * (2 * (k * ρ))) ∧
      kernel ≤ degree e + wordError (e + 2 * (k * ρ)) ∧ rank ≤ (2 * (k * ρ) : ℕ) ∧ image ≤ 0) :
    SectionCosts k ρ H d where
  penalty := penalty
  degree := degree
  nonneg := nonneg
  nonpos := nonpos
  bound j hj F := by
    obtain ⟨kernel, image, overhead, rank, loss, matrix, project, size, low⟩ :=
      graph (j + 1) (by omega) (by omega)
    have law := graph_estimate (R := k * ρ) (e := j + 1) (by omega) hH (by omega)
      (loss F) matrix project size low
    simpa only [Nat.cast_mul] using law

/-- The case of an empty set of primes, H = k and e = 2R supplies
the terminal inequality of WordDegrees when its word degrees are D.degree. -/
theorem terminal {k ρ : ℕ} {d : ℝ} (D : SectionCosts k ρ k d) (h : 0 < k * ρ) :
    -(k * d) - 90 * ((k * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((k * ρ : ℕ) : ℝ)) ≤
      D.degree (2 * (k * ρ)) := by
  have law := D.bound (2 * (k * ρ) - 1) (by omega) ∅
  rw [show 2 * (k * ρ) - 1 + 1 = 2 * (k * ρ) by omega, Finset.sum_empty, add_zero] at law
  simpa only [Nat.cast_mul] using law

end SectionCosts
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
