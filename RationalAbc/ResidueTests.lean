import RationalAbc.LiftScales

/-!
# From the integer box test to local residue samples

Reading edition of Alpöge–Anonymous–Claude, project 11.
P.M84161:204–220 asks for a choice at every prime, with mismatch at
most 2 J⁻⁵. The approximation to the box law consumes one J⁻⁵. The
incomplete residue block consumes the other. At the scales used here
this is enough to pass the J⁻⁴ test in P.M40786:60–64.
-/

open MeasureTheory
noncomputable section
namespace RationalAbcReading.Preliminary
open ResidueSampling Levels

variable {n : ℕ} {J t l z : ℝ}

-- P.M50171:119–143, P.M84161:208–212. The exponential box is large
-- compared with the full prime power, uniformly over the prime interval.
theorem Levels.Admissible.boundary_error (s : Admissible n J t l)
    (hz : threshold n J ≤ z) {p : ℕ} (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 5 := by
  obtain ⟨ht, _, hl, hJ, _⟩ := s.basic
  have h2 : 2 ≤ J := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have low := s.threshold_bounds.2.2.trans ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
  have hq : 2 * ((p ^ n : ℕ) : ℝ) ≤ (2 * J ^ 10) ^ (n + 3) := by
    rw [Nat.cast_pow, pow_add, mul_comm 2]
    have ha : 2 ≤ 2 * J ^ 10 := by linarith [one_le_pow₀ (show 1 ≤ J by linarith) (n := 10)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp _)
      (ha.trans (le_self_pow₀ (by linarith) (by norm_num))) (by norm_num) (by positivity)
  rw [inv_pow, ← one_div, div_le_div_iff₀ (Real.exp_pos z) (by positivity), one_mul]
  exact (mul_le_mul hq (pow_le_pow_right₀ (by linarith) (by norm_num : 5 ≤ 20))
    (by positivity) (by positivity)).trans low

namespace ResidueSampling

-- P.M84161:24–25, with the two inequalities of prime membership explicit.
def Experiment.ResidueChoices (X : Experiment) (n : ℕ) (J : ℝ) (L : X.Ω → ℤ) : Prop :=
  X.localMap L ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    ∃ E : X.Ω → ZMod ((P : ℕ) ^ n), X.uniform E ∧
      X.probability (fun ω => E ω ≠ (L ω : ZMod _)) ≤ 2 * J⁻¹ ^ 5

namespace Coordinates

theorem box_variation {L : Outcome → ℤ} (test : experiment.BoxTest J z L) :
    variation (measure.map L) (boxLaw z) ≤ J⁻¹ ^ 5 := by
  refine ciSup_le fun S => ?_
  rw [map_measureReal_apply (IsLocal.measurable test.1) MeasurableSet.of_discrete, boxLaw_event]
  exact test.2 S

-- P.M84161:204–220. Couple the actual remainder to a uniform residue
-- directly on the product space, using P.M43777's alignment result.
theorem choices_of_box (s : Admissible n J t l) (hz : threshold n J ≤ z)
    {L : Outcome → ℤ} (test : experiment.BoxTest J z L) :
    experiment.ResidueChoices n J L := by
  refine ⟨test.1, fun P _ hP => ?_⟩
  let q := (P : ℕ) ^ n
  have : NeZero q := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := remainderLaw_probability (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, close⟩ := couple_integer laws (q := q) (Z := L) test.1
  refine ⟨E, hE, close.trans ?_⟩
  refine (variation_triangle _ ((boxLaw z).map (· % (q : ℤ))) _).trans ?_
  rw [two_mul]
  exact add_le_add ((variation_after_local test.1 (· % (q : ℤ)) (boxLaw z)).trans (box_variation test))
    ((variation_remainder_le z hq).trans (s.boundary_error hz hP))

end Coordinates

-- View a map on the identified product experiment. No identification
-- between a general arithmetic sample space and Outcome is assumed silently.
def Experiment.view {X : Experiment} (h : X = Coordinates.experiment) {Γ : Type}
    (f : X.Ω → Γ) : Coordinates.Outcome → Γ := (congrArg (fun Y : Experiment => Y.Ω → Γ) h).mp f

def Experiment.FiniteMismatch {X : Experiment} (h : X = Coordinates.experiment)
    {q : ℕ} (E : X.Ω → ZMod q) (L : X.Ω → ℤ) (ε : ℝ) : Prop :=
  ∃ I : Finset Coordinates.Index, DependsOn (Experiment.view h E) (I : Set Coordinates.Index) ∧
    DependsOn (Experiment.view h L) (I : Set Coordinates.Index) ∧
    Coordinates.countOn I (fun ω => Experiment.view h E ω ≠ ((Experiment.view h L ω : ℤ) : ZMod q)) ≤ ε

-- P.M27798:68–78 and P.M28597:105–111. The forward implication uses
-- a given support. The reverse implication constructs a common one.
theorem Experiment.finite_mismatch_iff {X : Experiment} (h : X = Coordinates.experiment)
    {q : ℕ} {E : X.Ω → ZMod q} {L : X.Ω → ℤ} {ε : ℝ} (hE : X.localMap E) (hL : X.localMap L) :
    Experiment.FiniteMismatch h E L ε ↔ X.probability (fun ω => E ω ≠ (L ω : ZMod q)) ≤ ε := by
  subst X
  constructor
  · rintro ⟨I, e, f, count⟩
    have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod q)) (I : Set Coordinates.Index) := by
      change DependsOn E _ at e
      change DependsOn L _ at f
      exact fun _ _ eq => by simp only [e eq, f eq]
    exact (Coordinates.probability_eq_countOn dep).trans_le count
  · intro p
    obtain ⟨I, e, f, eq⟩ := Coordinates.finite_mismatch hE hL
    exact ⟨I, e, f, eq.trans_le p⟩

theorem Experiment.choices_of_box {X : Experiment} (h : X = Coordinates.experiment)
    (s : Admissible n J t l) (hz : threshold n J ≤ z)
    {L : X.Ω → ℤ} (test : X.BoxTest J z L) : X.ResidueChoices n J L := by
  subst X
  exact Coordinates.choices_of_box s hz test

theorem Experiment.ResidueChoices.support {X : Experiment} (h : X = Coordinates.experiment)
    {L : X.Ω → ℤ} (choices : X.ResidueChoices n J L) (hJ : 2 ≤ J)
    (P : Nat.Primes) (h₁ : J ^ 10 ≤ (P : ℕ)) (h₂ : (P : ℕ) ≤ 2 * J ^ 10) :
    ∃ E : X.Ω → ZMod ((P : ℕ) ^ n), X.uniform E ∧ Experiment.FiniteMismatch h E L (J⁻¹ ^ 4) := by
  obtain ⟨E, uniform, error⟩ := choices.2 P h₁ h₂
  refine ⟨E, uniform, (Experiment.finite_mismatch_iff h uniform.1 choices.1).2 (error.trans ?_)⟩
  calc 2 * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := by gcongr
    _ = J⁻¹ ^ 4 := by field_simp

end ResidueSampling
end RationalAbcReading.Preliminary
