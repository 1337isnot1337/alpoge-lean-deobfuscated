import RationalAbc.RankEvaluation

/-!
# From rounded cuts to the discrepancy in a rank test

The integer level lies at most 2λ/Q⁴ above the desired threshold.
Its shift therefore costs at most 4/Q⁴. The original approximation
at that level contributes a further Q⁻³². Combining these bounds
and evaluating the tree proves the per-expression estimate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {A : ArithmeticData} {G : ResidueGeometry A} {T : RuleSystem}
  {S : SizeWitness A T.n} {J t : ℝ} {b C Q : ℕ}

namespace IntegerFrame
variable (B : IntegerFrame (T := T) S J) (D : RankReduction G)

-- Project 11 · P.M97351 · lines 218–219, 239–240, 246–250
def atLevel {G : ResidueGeometry A} (x : IntegerAtom T) (l : ℝ) : LocalValues G T :=
  fun P E => G.step P (S.ζ' P (frame B.q B.cap x.y E) (weights T.dep x.s x.t)) l

-- Project 11 · P.M88351 · lines 67–72, specialized to N = c = 1
-- Project 11 · P.M72146 · lines 201–215
-- The local estimate uses an integer cut l for a real target b.
-- A change by at most δ costs 2δ/λ in rank distance.
def AtomicSteps (Q : ℕ) (f : IntegerAtom T → D.carrier) : Prop :=
  ∀ x, B.admissible Q x →
    ∃ l : ℤ, x.β * √S.κ' ≤ l ∧
      (l : ℝ) ≤ x.β * √S.κ' + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4) ∧
      ∀ u δ : ℝ, |(l : ℝ) - u| ≤ δ →
        B.Approximates D (f x) (B.atLevel (G := G) x u)
          (1 / (Q : ℝ) ^ 32 + 2 * δ / S.lam) 3

variable {B D}

-- Project 11 · P.M72146 · lines 201–223
theorem AtomicSteps.atom (pre : Preconditions S b C J t Q)
    {f : IntegerAtom T → D.carrier} (h : B.AtomicSteps D Q f)
    (x : IntegerAtom T) (hx : B.admissible Q x) :
    B.Approximates D (f x) (fun P E => B.localAtom G P E x) (5 / (Q : ℝ) ^ 4) 3 := by
  obtain ⟨l, hlo, hhi, hcut⟩ := h x hx
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have hlam : 0 < (S.lam : ℝ) := by linarith [pre.ranges.2.1]
  have hl : |(l : ℝ) - x.β * √S.κ'| ≤ 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4) := by
    rw [abs_of_nonneg (sub_nonneg.2 hlo)]
    linarith
  refine (hcut _ _ hl).mono ?_ le_rfl
  have e : 2 * (2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4)) / S.lam = 4 / (Q : ℝ) ^ 4 := by
    field_simp
    ring
  have h32 : 1 / (Q : ℝ) ^ 32 ≤ 1 / (Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rw [e]
  linarith [show 1 / (Q : ℝ) ^ 4 + 4 / (Q : ℝ) ^ 4 = 5 / (Q : ℝ) ^ 4 by ring]

-- Project 11 · P.M99090 · lines 158–171, 199–202
theorem compares_of_atoms (pre : Preconditions S b C J t Q)
    (f : IntegerAtom T → D.carrier) (hf : ∀ x, B.value x = D.rank (x.eval f))
    (atom : ∀ x, B.admissible Q x →
      B.Approximates D (f x) (fun P E => B.localAtom G P E x) (5 / (Q : ℝ) ^ 4) 3) :
    B.Compares G Q := by
  intro x hx hw
  have cap : leafCount x * (3 + 1) ≤ Q ^ 9 :=
    calc
      _ ≤ Q * Q := Nat.mul_le_mul hw (by have := pre.large; omega)
      _ = Q ^ 2 := (sq _).symm
      _ ≤ Q ^ 9 := Nat.pow_le_pow_right (by have := pre.large; omega) (by norm_num)
  have h := Approximates.eval (B := B) (D := D) pre f
    (fun i P E => B.localAtom G P E i) (5 / (Q : ℝ) ^ 4) 3 x (all_mono hx atom) cap
  refine exception_mono S _ _ _ _ h.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP =>
    ⟨hP.1, fun E hE => ?_⟩
  unfold discrepancy
  rw [hf, ← D.rank_red P]
  exact ((D.localRank P).abs_sub _ _).trans (hP.2 E hE)

theorem AtomicSteps.compares (pre : Preconditions S b C J t Q)
    {f : IntegerAtom T → D.carrier} (h : B.AtomicSteps D Q f)
    (hf : ∀ x, B.value x = D.rank (x.eval f)) : B.Compares G Q :=
  compares_of_atoms (B := B) (D := D) pre f hf (h.atom pre)

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
