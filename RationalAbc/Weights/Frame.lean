import RationalAbc.Weights.LevelBound

/-!
# How a Witt matrix changes monomial weights

The degree of a variable in level j is pʲ. Apply the filtration estimate
first with weights pʲ, then with weights −pʲ. Together they force equality
of total degrees for every surviving term. For the second weight j pʲ,
the level bound in characteristic p gives the one inequality we need.

This argument requires no inverse matrix. Cancellation may remove terms,
but every monomial left in the support satisfies the same bounds.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.WeightedCount.Support

namespace Coord

-- Project 11 · P.M14500 · lines 10–22
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def index (l : ι) (i : ℕ) (h : i < dep l) : WittCoordIdx dep := ⟨(l, i), h⟩

theorem ext {u v : WittCoordIdx dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem coeff_lt_depth {l : ι} {i : ℕ} (h : i < dep l) : (wittVariables p dep K l).coeff i = X (index l i h) := by
  simp only [wittVariables, WittVector.coeff_mk, h, dite_true]
  rfl

theorem coeff_index (v : WittCoordIdx dep) : (wittVariables p dep K v.1.1).coeff v.1.2 = X v :=
  coeff_lt_depth v.2

end Coord

-- Project 11 · P.M90144 · lines 76–76
def totalDegree (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : WittCoordIdx dep => p ^ v.1.2) I

-- Project 11 · P.M09440 · lines 7–39
theorem weight_scale {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

-- Each coordinate belongs to exactly one slot.
theorem sum_slotDegree (p : ℕ) {m : ℕ} (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    slotDegree p b 0 + slotDegree p b 1 = totalDegree p b := by
  simp only [slotDegree, totalDegree, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

-- An estimate on every substituted variable extends to each output monomial.
theorem weight_of_evaluation {u ω : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ}
    {z : WittFamily p (Fin 2) (WittCoordinatePolynomial K (constantDepth 2 (m + 1)))}
    (hz : ∀ v : WittCoordIdx (constantDepth 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (weightFiltration K u).F (ω v))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (evalWitt K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine mem_weightFiltration.1 (Filtration.aeval_of_equal_weight _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact constant_mem u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

-- The head of the unit vector is 1. Higher coefficients are variables or zero.
theorem unitVector_coeff_mem {ι : Type} {dep : ι → ℕ} (l : ι) {u : WittCoordIdx dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (unitVector p (wittVariables p dep K l).coeff).coeff j ∈ (weightFiltration K u).F (c j) := by
  simp only [unitVector, wittVariables, WittVector.coeff_mk]
  split_ifs with hj0 hj
  · subst hj0
    exact weightFiltration_mono u hc (weightFiltration K u).one
  · exact weightFiltration_mono u (hle j hj (Nat.pos_of_ne_zero hj0)) (variable_mem u _)
  · exact zero_mem _

-- Project 11 · P.M48633 · lines 7–37
section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem variable_coeff_mem (g : ℕ → ℤ) {u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ}
    (hu : ∀ v : WittCoordIdx (constantDepth 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (wittVariables p (constantDepth 2 (m + 1)) K l).coeff j ∈ (weightFiltration K u).F (g j) := by
  rw [Coord.coeff_lt_depth (dep := constantDepth 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert variable_mem (R := K) u (Coord.index l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (Coord.index l j (Nat.lt_succ_of_le hj))).symm

-- Constant matrix entries have weight zero for any integer scale γ.
private theorem frame_degree_bound [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : WittCoordIdx (constantDepth 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2)
    (v : WittCoordIdx (constantDepth 2 (m + 1))) :
    (applyFrame B' (wittVariables p (constantDepth 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (weightFiltration K u).F (u v) := by
  rw [hu v]
  exact DegreeBound.applyFrame (fun c => constant_mem u c) B'
    (fun l j hj => variable_coeff_mem (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

-- For the level weight j pʲ, take γ = 0 in the level bound.
private theorem frame_level_bound [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ)
    (hu : ∀ v : WittCoordIdx (constantDepth 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : WittCoordIdx (constantDepth 2 (m + 1))) :
    (applyFrame B' (wittVariables p (constantDepth 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (weightFiltration K u).F (u v) := by
  have h := LevelBound.applyFrame (S := WittCoordinatePolynomial K (constantDepth 2 (m + 1)))
    (γ := 0) (weightFiltration_mono u)
    (fun c => constant_mem u c) B'
    (fun l j hj => by simpa only [zero_add] using
      variable_coeff_mem (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

-- Project 11 · P.M48633 · lines 39–56
theorem frame_weights : FrameWeights := by
  intro p _ K _ _ m B' a b hb
  have hle (u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : WittCoordIdx (constantDepth 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    weight_of_evaluation (frame_degree_bound B' u γ hu) a b hb
  -- The choices γ = 1 and γ = −1 give opposite inequalities for the same degree.
  have hUpper := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have hLower := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [weight_cast (w := fun v : WittCoordIdx (constantDepth 2 (m + 1)) => p ^ v.1.2),
    weight_cast (w := fun v : WittCoordIdx (constantDepth 2 (m + 1)) => p ^ v.1.2)] at hUpper
  rw [weight_scale, weight_scale] at hLower
  refine ⟨?_, ?_⟩
  · rw [sum_slotDegree, sum_slotDegree, totalDegree, totalDegree]
    omega
  · have hu (v : WittCoordIdx (constantDepth 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := weight_of_evaluation (frame_level_bound B' _ hu) a b hb
    rwa [weight_cast, weight_cast, Nat.cast_le] at h

end RationalAbcReading.WeightedCount.Support
