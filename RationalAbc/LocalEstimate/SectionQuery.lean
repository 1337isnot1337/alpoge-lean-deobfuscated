import RationalAbc.LocalEstimate.SectionArithmetic

/-!
# One cut of a moving query

The application in P.M04019:148–166 asks for a bound on each cut.
P.M94647:41–62 uses a global estimate for the output from the law
P.M69642:90–91. Here the affine cut is an image under a single row,
so the matrix height law bounds each integer step directly. A bound
on the degree of the whole filtration requires a separate argument.

Put R = kρ. At level R−j, the row has entries 1,q,…,q^j, height at
most jh when |q| ≤ exp h and h ≥ 0, and image length at most one.
For 0 ≤ j < 2R we have j ≤ R² and 2 wordError(j+2) ≤ 64R².
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.ValuedSpace Preliminary

variable {G : ValuedSpace.{0} ℚ} {D : DegreeData G} {k ρ H : ℕ} {N : Fin k → ℤ}
  {A : ArithmeticData} {n : ℕ} {q : ℤ} {h d : ℝ}

private theorem row_error {j R : ℕ} (hj : j < 2 * R) :
    2 * wordError (j + 1 + 1) ≤ 64 * (R : ℝ) ^ 2 := by
  let x := ((j + 1 + 1 : ℕ) : ℝ)
  have pos : 0 < x := by unfold x; positivity
  have up : x ≤ 4 * R := by unfold x; exact_mod_cast (show j + 1 + 1 ≤ 4 * R by omega)
  calc
    2 * (x * Real.log (2 * x)) ≤ 2 * (x * (2 * x)) := by
      gcongr
      exact Real.log_le_self (by positivity)
    _ = 4 * x ^ 2 := by ring
    _ ≤ 4 * (4 * R : ℝ) ^ 2 := by gcongr
    _ = 64 * (R : ℝ) ^ 2 := by ring

/-- Use finite_bound at the empty prime set for the evaluation row,
then use the nonpositive sign of the kernel degree. -/
theorem DegreeData.row_degree (law : D.Laws) {j R : ℕ} (hj : j < 2 * R)
    (hn : 0 ≤ h) (hq : |(q : ℝ)| ≤ Real.exp h)
    {W : G.Sub (Fin (j + 1))} (adm : D.admissible W) :
    -D.degree (W.map ((valueRow q (j + 1)).map (Int.castRingHom ℚ))) ≤
      -D.degree W + (R : ℝ) ^ 2 * h + 64 * (R : ℝ) ^ 2 := by
  let t := valueRow q (j + 1)
  have entries : ∀ i a, |(t i a : ℝ)| ≤ Real.exp h ^ j := by
    intro i a
    simp only [t, valueRow, Int.cast_pow, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hq a.val).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hn) (Nat.le_of_lt_succ a.isLt))
  have cap := (DegreeData.finite_bound law t adm ∅).trans
    (law.height t W adm (Real.exp h ^ j) (by positivity) entries)
  rw [Finset.sum_empty, add_zero, Fintype.card_fin, Fintype.card_unit,
    Real.log_pow, Real.log_exp] at cap
  have dim : subspaceLength (M := G) (W.map (t.map (Int.castRingHom ℚ))) ≤ 1 := by
    refine ((length_strictMono (M := G)).monotone
      (show (W.map (t.map (Int.castRingHom ℚ)) : G.Sub Unit) ≤ ⊤ from le_top)).trans_eq ?_
    rw [length_top, law.mass, Fintype.card_unit, Nat.cast_one, one_mul]
  have square : (j : ℝ) ≤ (R : ℝ) ^ 2 := by
    have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast (show j + 1 ≤ 2 * R by omega)
    linarith [sq_nonneg ((R : ℝ) - 1)]
  have estimate := mul_le_mul dim (mul_le_mul_of_nonneg_right square hn)
    (by positivity : 0 ≤ (j : ℝ) * h) zero_le_one
  change -D.degree (W.map (t.map (Int.castRingHom ℚ))) ≤ _
  linarith only [cap, law.nonpos _ (law.kernel t W adm), estimate, row_error hj]

/-- All integer levels, including the two constant tails. The
numerical ceiling can come from normalized_budget. -/
theorem AffineJet.query_degree (E : AffineJet G N ρ q)
    (law : D.Laws) (prod : D.Products) (S : SizeWitness A n) (cost : 90 ≤ S.c₀)
    (hH : 1 ≤ H) (bound : ∀ v, |N v| ≤ H)
    (inj : Function.Injective (fun v => (N v : ℚ))) (away : ∀ v, (q : ℚ) ≠ (N v : ℚ))
    (adm : ∀ i a, D.admissible ((E.z (N i : ℚ)).step a))
    (same : ∀ i, D.nodeDegree (E.z (N i : ℚ)) = d)
    (hn : 0 ≤ h) (hq : |(q : ℝ)| ≤ Real.exp h) {J : ℝ}
    (cap : nodeBudget S k ρ H d + ((k : ℝ) * ρ) ^ 2 * h + 64 * ((k : ℝ) * ρ) ^ 2 ≤ J ^ 2)
    (c : ℤ) : -D.degree (E.x.step c) ≤ J ^ 2 := by
  have levels := (finite_levels inj E.cover E.levels E.read).bounded
  let R := k * ρ
  by_cases lo : c ≤ -(R : ℤ)
  · rw [levels.low _ (by exact_mod_cast lo), prod.top, neg_zero]
    exact sq_nonneg _
  by_cases hi : (R : ℤ) < c
  · rw [levels.high _ (by exact_mod_cast hi), law.bottom, neg_zero]
    exact sq_nonneg _
  let j := ((R : ℤ) - c).toNat
  have hj : j < 2 * R := by unfold j; omega
  have eq : (c : ℝ) = (R : ℝ) - j := by
    exact_mod_cast (show c = (R : ℤ) - j by unfold j; omega)
  obtain ⟨box, input⟩ := DegreeData.common_degree law prod N E.z E.levels adm same
  let C := DegreeData.section_costs law hH bound box input
  have graph := C.bound j hj ∅
  rw [Finset.sum_empty, add_zero] at graph
  have lg : 0 ≤ Real.log (2 * H * ((k : ℝ) * ρ)) :=
    by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))
  have budget : -C.degree (j + 1) ≤ nodeBudget S k ρ H d := by
    unfold nodeBudget
    linarith only [graph, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cost (sq_nonneg ((k : ℝ) * ρ))) lg]
  rw [eq, output_cut N ρ q inj E.cover E.levels away E.read]
  refine (DegreeData.row_degree law hj hn hq
    (DegreeData.projection_bound law (rows N ρ (j + 1)) box).1).trans ?_
  dsimp only [R]
  rw [Nat.cast_mul]
  exact (add_le_add (add_le_add budget le_rfl) le_rfl).trans cap

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
