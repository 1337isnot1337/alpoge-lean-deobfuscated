import RationalAbc.LocalEstimate.ScaledCongruence

/-!
# From a path to the two congruence windows

Project 11, P.M40186:14–54,68–98,123–132,173–203. At a slot of depth
one the entire shear on that slot is undone by changing one label.
All the remaining shears leave the weighted residue family unchanged.
Thus the path gives the two local comparisons at its endpoints.

The path, its selection law and its global degree estimates are inputs.
The sampled tuple may differ from the intended shear with probability
at most the original tolerance.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support Preliminary.ResidueSampling
open Preliminary.Selection.IntegerFrame
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {L : Levels.Geometry A.arithmetic}
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J}

-- P.M63113:31–32 and P.M40186:14–25, specialized to the path shear.
def undo {σ Ω : Type} [DecidableEq σ] (Z : σ → Ω → ℤ) (α γ : σ) (w : ℤ) : σ → Ω → ℤ :=
  Function.update Z α fun ω => Z α ω - w * Z γ ω

private theorem undo_agrees {σ : Type} [DecidableEq σ]
    {Z Z' : σ → A.arithmetic.Ω → ℤ} {p : ℝ}
    (agree : Agrees A.arithmetic Z Z' p) (α γ : σ) (w : ℤ) :
    Agrees A.arithmetic (undo Z α γ w) (undo Z' α γ w) p := by
  refine le_trans ?_ agree
  apply Coordinates.probability_mono
  rintro ω ⟨i, bad⟩
  by_contra good
  have same : ∀ j, Z j ω = Z' j ω := fun j => of_not_not fun hn => good ⟨j, hn⟩
  apply bad
  by_cases hi : i = α <;> simp [undo, hi, same]

-- P.M40186:29–53. A depth-one slot has no other digit to repair.
theorem undo_slot {ι Ω : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : Label dep → Ω → ℤ)
    (z : ι → ℤ) (l : ι) (hl : dep l = 1) (β₀ : WittCoordIdx dep)
    (hb : slotOf β₀ = l) :
    undo (shearInteger z Z) (β₀, false) (β₀, true) (z l) =
      shearInteger (Function.update z l 0) Z := by
  have unique : ∀ β : WittCoordIdx dep, slotOf β = l → β = β₀ := by
    rintro ⟨⟨i, j⟩, hj⟩ hi
    rcases β₀ with ⟨⟨i₀, j₀⟩, hj₀⟩
    change i = l at hi
    change i₀ = l at hb
    subst i
    subst i₀
    change j < dep l at hj
    change j₀ < dep l at hj₀
    have eq : j = j₀ := by omega
    subst j
    rfl
  funext ⟨β, e⟩ ω
  cases e with
  | true => simp [undo, shearInteger]
  | false =>
    by_cases h : β = β₀
    · subst β
      simp [undo, shearInteger, hb]
    · have ne : slotOf β ≠ l := fun he => h (unique β he)
      simp [undo, shearInteger, h, ne]

/-- P.M14276:119–127 at the chosen labels. Regularity and the step-degree
bounds use P.M96521:154–156. The reference value comes from the
representative inequalities in P.M97351:233–238 and P.M70656:15–19,
after using invariance under the motion and its inverse. -/
structure Path (U : UnitModel A) (B : IntegerFrame (T := T) S J) (Q : ℕ)
    (z : T.ι → ℤ) (l : T.ι) (s : WittCoordIdx T.dep → ℝ≥0) where
  k : ℕ
  positive : 0 < k
  digit : WittCoordIdx T.dep
  slot : slotOf digit = l
  tuple : Label T.dep → A.arithmetic.Ω → ℤ
  agrees : Agrees A.arithmetic tuple (shearInteger z B.Z) (tolerance J)
  source : A.Global
  path : ℕ → A.Global
  reference : ℝ
  upper : A.degree source ≤ reference + (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J
  lower : (k : ℝ) * (reference - 3 * ((S.lam : ℝ) / (Q : ℝ) ^ 9) * S.lam * J) ≤
    A.degree (path 0)
  regular : ∀ n : ℕ, (n : ℝ) ≤ Real.exp (3 * J) → ∀ c : ℤ, U.P.regular (U.step (path n) c)
  degree : ∀ n : ℕ, (n : ℝ) ≤ Real.exp (3 * J) → ∀ c : ℤ, -U.d.deg (U.step (path n) c) ≤ 2 * J ^ 2
  close : ∀ n : ℕ, (n : ℝ) ≤ Real.exp (3 * J) →
    CloseOn S (undo tuple (digit, false) (digit, true) n)
      ((k : ℝ≥0) • weights T.dep s 0) (path n)
      (k * (2 * ((S.lam : ℝ) / (Q : ℝ) ^ 60))) (98 * tolerance J) (2 * J ^ 6)
  select : ∀ (n u G m : ℕ) (a₀ : ℤ), 0 < n → u ∣ n → 0 < m →
    ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + m ∧
      (m : ℝ) * cost U.P u G (U.step (path 0) c) (U.step (path n) ((c : ℝ) - G * k)) ≤
        k * A.degree source - A.degree (path 0) + J

variable {z : T.ι → ℤ} {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0}

-- P.M40186:128–132,173–177,185–198.
theorem Path.changed (D : Path U B Q z l s) (pre : Preconditions S b C J t Q)
    (n : ℕ) (hn : (n : ℝ) ≤ Real.exp (3 * J)) :
    CloseOn S (undo (shearInteger z B.Z) (D.digit, false) (D.digit, true) n)
      ((D.k : ℝ≥0) • weights T.dep s 0) (D.path n)
      (D.k * ((S.lam : ℝ) / (Q : ℝ) ^ 52)) (90 * tolerance J) (2 * J ^ 6) := by
  apply (D.close n hn).change_frame A.experiment_eq (undo_agrees (A := A) D.agrees _ _ n)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
    have pos : (0 : ℝ) < Q := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have le : 2 * (Q : ℝ) ^ 52 ≤ (Q : ℝ) ^ 60 := by
      apply (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Q by linarith)
        (by positivity : 0 ≤ (Q : ℝ) ^ 52)).trans
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith) (by decide)
    linarith only [mul_le_mul_of_nonneg_left le S.lam.coe_nonneg]
  · have hJ : 0 < J := by linarith [pre.scale.J_large]
    linarith [show 0 ≤ tolerance J by unfold tolerance; positivity]

/-- The first end sees the full shear. The last end differs from the
base only by shears on slots of zero weight. -/
def Path.toWindow (D : Path U B Q z l s) (pre : Preconditions S b C J t Q)
    (bounds : FrameBounds T Q) (normal : A.GaussianLaws) (model : Levels.LocalModel L)
    (rescale : ∀ (k : ℕ), 0 < k → ∀ (y : A.Global) (c : ℤ),
      U.step y c = U.step (L.scale (k : ℝ≥0)⁻¹ y) ((c : ℝ) / k))
    (cap : ∀ i, (B.cap i : ℝ) * Real.log (B.q : ℕ) ≤ 2 * J)
    (hz : InBox B.q B.cap J Q z) (hl : T.dep l = 1) (pos : 0 < z l)
    (hs : ∀ β, s β = if slotOf β = l then 1 else 0) :
    Window U B Q z s (z l).toNat := by
  let n := (z l).toNat
  have hn : (n : ℤ) = z l := Int.toNat_of_nonneg pos.le
  have range : (n : ℝ) ≤ Real.exp (3 * J) := by
    have positive : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (Real.log_le_iff_le_exp positive).mp (divisor_log pre cap hz pos (by rw [hn]))
  have zero : ((0 : ℕ) : ℝ) ≤ Real.exp (3 * J) := by rw [Nat.cast_zero]; exact (Real.exp_pos _).le
  have ha : B.admissible Q ⟨z, s, 0, 0⟩ := by
    refine ⟨hz, ?_, D.digit, Or.inl ?_⟩
    · intro β
      change s β ≤ 1 ∧ (0 : ℝ≥0) ≤ 1
      rw [hs]
      split_ifs <;> simp
    · change (1 : ℝ≥0) / 2 ≤ s D.digit
      rw [hs, ite_eq_left D.slot]
      norm_num
  have hb : B.admissible Q ⟨0, s, 0, 0⟩ := by
    refine ⟨?_, ha.2⟩
    intro i
    change |((0 : ℤ) : ℝ)| ≤ _
    rw [Int.cast_zero, abs_zero]
    positivity
  refine {
    k := D.k
    positive := D.positive
    first := fun c => U.step (D.path 0) c
    last := fun c => U.step (D.path n) c
    first_cuts := ?_
    last_cuts := ?_
    degree := A.degree D.source
    initialDegree := A.degree (D.path 0)
    reference := D.reference
    upper := D.upper
    lower := D.lower
    select := ?_ }
  · apply scaled_cuts pre bounds normal model D.positive ha (D.path 0)
      (rescale D.k D.positive _) (D.regular 0 zero) (D.degree 0 zero)
    simpa [undo] using D.changed pre 0 zero
  · have moved := D.changed pre n range
    rw [hn, undo_slot B.Z z l hl D.digit D.slot] at moved
    have inv := divide_close model (a := weights (n := T.n) T.dep s 0) D.positive moved
    let x : IntegerAtom T := ⟨Function.update z l 0, s, 0, 0⟩
    have support : ∀ β, x.s β ≤ x.t β ∨ x.y (slotOf β) = 0 := by
      intro β
      by_cases eq : slotOf β = l
      · right; simp [x, eq]
      · left; simp [x, hs, eq]
    have base := CloseOn.neutral_on_support (B := B) (x := x) A.experiment_eq model support inv
    intro c u δ hd
    refine approximation_of_reduction (D := U.units.reduction) (H := A.cuts normal U.units.steps)
      (X := U.step (D.path n) c) (y := L.scale (D.k : ℝ≥0)⁻¹ (D.path n)) A.experiment_eq pre bounds hb
      ((c : ℝ) / D.k) 2 (rescale D.k D.positive _ _) (D.regular n range c) ?_ ?_ u δ hd
    · change -U.d.deg (U.step (D.path n) c) ≤ ((2 : ℕ) : ℝ) * J ^ 2
      simpa using D.degree n range c
    · simpa [CloseOn, x] using base
  · intro u G m a hn' hu hm
    obtain ⟨c, lo, hi, bound⟩ := D.select n u G m a hn' hu hm
    refine ⟨c, lo, hi, ?_⟩
    push_cast
    exact bound

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
