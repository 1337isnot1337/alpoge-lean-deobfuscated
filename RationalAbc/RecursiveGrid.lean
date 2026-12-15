import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Combinatorics.Nullstellensatz
import RationalAbc.Elimination.GridVanishingTransport
import RationalAbc.Elimination.TranslatedDerivative
import RationalAbc.Membership.Weights
import RationalAbc.PreliminaryBounds
import RationalAbc.PreliminaryRules

/-!
# Vanishing on the recursive grid

Reading of Alpöge–Anonymous–Claude, project 11, Q.M62093, P.M19792 and P.M81580.

Elimination produces a nonzero polynomial H of weighted degree at most B.
The inequality B < p does two jobs. Every digit beyond the first costs at
least p, so H only uses first digits. Also 0, …, B remain distinct in K,
so ordinary interpolation rules out such an H vanishing on the box.

The substitution lemmas give evaluation, upper-weight control and strict
vanishing transport. RecursiveGrid/Assembly.lean supplies the elimination witness.
The proof keeps the upper bound N separate from Mθ until the rounding step.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.LocalEstimate (translateWitt translatedWeightAbove
  mem_weightAbove_iff mem_translatedWeightAbove_iff mem_translatedWeightAbove_iff_vanish)
open RationalAbcReading.Elimination (grid_substitution_vanishing derivative_vanishingAt
  grid_digit_weight_sum grid_substitution_eval grid_substitution_weight)

noncomputable section

namespace RationalAbcReading.Preliminary

namespace RecursiveGrid

-- Q.M32042, lines 11–30, 41–49 and 63–65. Elimination uses all digits.
abbrev Digit (d : ℕ) := Fin d × ℕ

variable {d n p : ℕ} {K : Type} [Field K]

def cost (p : ℕ) (v : Digit d) := p ^ v.2

def rank (v : Digit d) := v.2 * d + v.1

def DegreeLE {k : Type*} [Field k] (p D : ℕ) (P : MvPolynomial (Digit d) k) : Prop :=
  ∀ a ∈ P.support, Finsupp.weight (cost p) a ≤ D

def OrderGE (p s : ℕ) (P : MvPolynomial (Digit d) K) : Prop :=
  ∀ a ∈ P.support, s ≤ Finsupp.weight (cost p) a

def allVariables (p : ℕ) (K : Type) [Field K] (i : Fin d) : WittVector p (MvPolynomial (Digit d) K) :=
  WittVector.mk p fun j => X (i, j)

def translate [Fact p.Prime] (z : WittFamily p (Fin d) K) :
    MvPolynomial (Digit d) K →ₐ[K] MvPolynomial (Digit d) K :=
  aeval fun v => (WittVector.map (algebraMap K (MvPolynomial (Digit d) K)) (z v.1) +
    allVariables p K v.1).coeff v.2

/-- P.M81580, lines 39–44, specialized to Witt shifts and translations.
The specialization includes the shift and translation properties of Q.M63624
(lines 59, 86 and 248) and evaluates the translated constant term (line 43).
The same witness works for every translation satisfying the order test. -/
def EliminationWitness : Prop :=
  ∀ (d n M p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (P : MvPolynomial (Digit d) K) (D s : ℕ), P ≠ 0 →
    P ∈ supported K {v : Digit d | rank v < n * d} → DegreeLE p D P →
    0 < s → D ≤ M * s →
    ∃ H : MvPolynomial (Digit d) K, H ≠ 0 ∧ DegreeLE p (gridRecurrence (n * d) M) H ∧
      ∀ z : WittFamily p (Fin d) K, OrderGE p s (translate z P) →
        aeval (fun v : Digit d => (z v.1).coeff v.2) H = 0

-- P.M19792, lines 13–45 and 56–67. Forgetting the depth proof is injective.
def digit (v : WittCoordIdx (constantDepth d n)) : Digit d := v.1

private theorem digit_inj :
    Function.Injective (digit : WittCoordIdx (constantDepth d n) → Digit d) :=
  Subtype.val_injective

private theorem supported_digits (Q : WittCoordinatePolynomial K (constantDepth d n)) :
    rename digit Q ∈ supported K {v : Digit d | rank v < n * d} := by
  classical
  rw [mem_supported]
  intro v hv
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename digit Q (Finset.mem_coe.1 hv))
  have hj : u.1.2 + 1 ≤ n := u.2
  have hi := u.1.1.2
  have h := Nat.mul_le_mul_right d hj
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h
  omega

theorem support_lift {Q : WittCoordinatePolynomial K (constantDepth d n)}
    {b : Digit d →₀ ℕ} (hb : b ∈ (rename digit Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain digit := by
  classical
  rw [support_rename_of_injective digit_inj, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem rescale {p : ℕ} [Fact p.Prime] {d n : ℕ} (a : WittMultiIndex (constantDepth d n)) :
    (Finsupp.weight (cost p) (a.mapDomain digit) : ℝ) =
      indexWeight p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := grid_digit_weight_sum (p := p) a
  have e : Finsupp.weight (cost p) (a.mapDomain digit) =
      Finsupp.weight (digitWeight p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj digit_inj]
    simp [digitWeight, cost, digit, constantDepth]
  rw [e, ← mul_div_assoc, ← h, mul_div_cancel_right₀ _ hp]

-- P.M19792, lines 69–84. Only the first n coefficients in each slot matter.
private theorem translate_rename {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [Field K] (z : WittFamily p (Fin d) K)
    (Q : WittCoordinatePolynomial K (constantDepth d n)) :
    translate z (rename digit Q) = rename digit (translateWitt _ K z Q) := by
  have e : translate z (rename digit Q) = evalWitt K (constantDepth d n)
      (fun i => WittVector.map (algebraMap K (MvPolynomial (Digit d) K)) (z i) +
        allVariables p K i) Q := by
    rw [translate, aeval_rename]
    rfl
  rw [e, translateWitt, map_evalWitt, mapFamily_add]
  refine DFunLike.congr_fun (evalWitt_congr fun i => ?_) Q
  rw [Pi.add_apply, map_add, map_add]
  congr 1
  · refine truncate_eq_iff_lt.2 fun j _ => ?_
    simp [mapFamily]
  · refine truncate_eq_iff_lt.2 fun j hj => ?_
    rw [mapFamily, WittVector.map_coeff, Coord.coeff_lt_depth hj]
    exact (rename_X (R := K) digit (⟨(i, j), hj⟩ : WittCoordIdx (constantDepth d n))).symm

-- Q.M62093, lines 17–34. Every noninitial digit would exhaust the budget.
private theorem first_digits {p d D : ℕ} (hp : D < p) {K : Type*} [Field K] {H : MvPolynomial (Digit d) K}
    (hH : DegreeLE p D H) : ∃ H₀ : MvPolynomial (Fin d) K,
      rename (fun i => ((i, 0) : Digit d)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin d => ((i, 0) : Digit d)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v hv
    obtain ⟨a, ha, hva⟩ := (mem_vars_iff_mem_support v).1 hv
    have h := (Finsupp.le_weight_of_ne_zero' (cost p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra hj
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun he => hj he.symm) p
    simp only [cost] at h
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : Digit d))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [cost] using this

-- P.M19792, lines 87–103. There are D + 1 distinct samples per variable.
private theorem box_zero {p d : ℕ} {K : Type} [Field K] [CharP K p] {D : ℕ} (hp : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H
    (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K)) (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

-- P.M81580, lines 84–109, with the support tests of P.M19792, lines 39–54.
theorem zero_of_grid (eliminate : EliminationWitness) (d n M p : ℕ) [Fact p.Prime]
    (hp : recursiveGridBound d n M < p) (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (N θ : ℝ) (Q : WittCoordinatePolynomial K (constantDepth d n))
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ weightAtMost p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ recursiveGridBound d n M) →
      Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) : Q = 0 := by
  by_contra hne
  have hprime : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hscale : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  -- The lower test is strict, so its integer threshold gains one.
  have hround : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N * ((p : ℝ) ^ n / p) ≤ M * (θ * ((p : ℝ) ^ n / p)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hN hscale
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  have hdegree : DegreeLE p ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename digit Q) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := support_lift hb
    refine Nat.le_floor ?_
    rw [rescale]
    exact mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 hQ a ha) hscale
  obtain ⟨H, hH, hbound, hvanish⟩ := eliminate d n M p K (rename digit Q) _ _
    (fun h => hne (rename_injective digit digit_inj (by simpa using h)))
    (supported_digits Q) hdegree (Nat.succ_pos _) hround
  obtain ⟨H₀, rfl, htotal⟩ := first_digits hp hbound
  refine hH ?_
  rw [box_zero hp htotal fun ω h => ?_, map_zero]
  have hev := hvanish (integerWittPoint p K ω) (by
    rw [translate_rename]
    intro b hb
    obtain ⟨a, ha, rfl⟩ := support_lift hb
    refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
    rw [rescale]
    have ha' := mem_weightAbove_iff.1 (mem_translatedWeightAbove_iff.1 (hω ω h)) a ha
    exact mul_lt_mul_of_pos_right ha' (by positivity))
  rw [aeval_rename] at hev
  simpa [Function.comp_def, integerWittPoint_coeff_zero, aeval_eq_eval] using hev

end RecursiveGrid

-- P.M81580, lines 111–124. A derivative of weight at most θ' leaves
-- strict order above θ on the box. The preceding theorem kills its pullback.
theorem recursive_grid_extension (eliminate : RecursiveGrid.EliminationWitness) :
    GridExtension recursiveGridBound := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hΞ hθ hN hQ hω z
  refine mem_translatedWeightAbove_iff_vanish.2 fun I hI => ?_
  have hUpper : wittDerivative p K I Q ∈ weightAtMost p dep K 1 N :=
    mem_weightAtMost_iff.2 fun a ha =>
      (mem_weightAtMost_iff.1 (derivative_weightAtMost I hQ) a ha).trans
        (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hind (ω : Fin d → ℤ) (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ recursiveGridBound d n M) :
      wittDerivative p K I Q ∈ translatedWeightAbove dep K
        (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ := by
    refine mem_translatedWeightAbove_iff.2 (mem_weightAbove_iff.2 fun a ha => ?_)
    have h₁ := mem_weightAbove_iff.1
      (mem_translatedWeightAbove_iff.1 (derivative_vanishingAt I (hω ω h))) a ha
    have h₂ : indexWeight p (indicatorWeight T) a ≤ indexWeight p 1 a :=
      RationalAbcReading.Membership.indexWeight_mono (fun l => by unfold indicatorWeight; split_ifs <;> simp) a
    linarith
  have hzero := RecursiveGrid.zero_of_grid eliminate d n M p hp K _ θ _ hθ hN
    (grid_substitution_weight (Ξ := Ξ) hn hΞ hUpper) fun ω h =>
      grid_substitution_vanishing (Ξ := Ξ) hn ω (hind ω h)
  rw [← grid_substitution_eval (Ξ := Ξ) hn z, hzero, map_zero]

end RationalAbcReading.Preliminary
