import RationalAbc.RankReduction

/-!
# From atomic comparisons to one lattice expression

At each join or meet, discard the primes where the reduction defect
exceeds Q⁻⁶⁰. The degree estimate pays for that set. Every other
prime pays at most Q⁻⁶⁰ in rank distance in addition to the child
errors. The exact induction counts leaves and internal nodes separately.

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

-- Project 11 · P.M14276 · lines 147–152, 160–168
theorem Preconditions.power_le_J {n : ℕ} {W : SizeWitness A n}
    (pre : Preconditions W b C J t Q) {i : ℕ} (hi : i ≤ 200) : (Q : ℝ) ^ i ≤ J := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have ht : 1 ≤ t := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Q)).trans pre.power
  exact ((pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Q) hi).trans pre.power).trans
    ((le_self_pow₀ ht (by omega : 10 * (b + 30) ≠ 0)).trans pre.scale.short_power_le)

-- Project 11 · P.M72146 · lines 27–41
-- The allowance at an internal node is J⁶. Use Q⁷⁰ ≤ J directly.
theorem Preconditions.node_room {n : ℕ} {W : SizeWitness A n} (pre : Preconditions W b C J t Q)
    {c c' : ℕ} (hc : c + c' ≤ Q ^ 9) :
    2 * (((c : ℝ) + c') * J ^ 2) / (1 / (Q : ℝ) ^ 60) ≤ J ^ 6 := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hc' : (c : ℝ) + c' ≤ (Q : ℝ) ^ 9 := by exact_mod_cast hc
  have hJ : 1 ≤ J := by linarith [pre.scale.J_large]
  have hsmall : 2 * ((c : ℝ) + c') * (Q : ℝ) ^ 60 ≤ J :=
    calc
      _ ≤ (Q : ℝ) * (Q : ℝ) ^ 9 * (Q : ℝ) ^ 60 := by
        gcongr
        linarith
      _ = (Q : ℝ) ^ 70 := by ring
      _ ≤ J := pre.power_le_J (by norm_num)
  rw [div_div_eq_mul_div, div_one]
  calc
    _ = (2 * ((c : ℝ) + c') * (Q : ℝ) ^ 60) * J ^ 2 := by ring
    _ ≤ J * J ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
    _ = J ^ 3 := by ring
    _ ≤ J ^ 6 := pow_le_pow_right₀ hJ (by norm_num)

namespace IntegerFrame
variable {B : IntegerFrame (T := T) S J} {D : RankReduction G}

abbrev LocalValues (G : ResidueGeometry A) (T : RuleSystem) :=
  ∀ P : Nat.Primes, (Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n)) → G.Space P

-- Project 11 · P.M97351 · lines 197–198, 221–223
-- c controls two quantities at once. The global degree must not
-- fall below 4 − cJ², and at most cJ⁶ primes may fail the estimate.
def Approximates (B : IntegerFrame (T := T) S J) (D : RankReduction G)
    (X : D.carrier) (U : LocalValues G T) (ρ : ℝ) (c : ℕ) : Prop :=
  D.regular X ∧ -D.degree X + 4 ≤ c * J ^ 2 ∧ S.exceptAtMost (c * J ^ 6) fun P => P ≠ B.q ∧
    ∀ E, A.coupled ((P : ℕ) ^ T.n) B.Z E (90 * tolerance J) →
      rankGap (G.rank P) (D.red P X) (U P E) ≤ ρ

namespace Approximates
variable {X Y : D.carrier} {U V : LocalValues G T} {ρ ρ' : ℝ} {c c' : ℕ}

-- Project 11 · P.M72146 · lines 47–55
theorem mono (hX : B.Approximates D X U ρ c) (hρ : ρ ≤ ρ') (hc : c ≤ c') :
    B.Approximates D X U ρ' c' := by
  obtain ⟨reg, deg, test⟩ := hX
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨reg, deg.trans (mul_le_mul_of_nonneg_right hc' (by positivity)),
    exception_mono S _ _ _ _ test (mul_le_mul_of_nonneg_right hc' (by positivity))
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hρ⟩⟩

-- Project 11 · P.M72146 · lines 57–108
theorem combine (hX : B.Approximates D X U ρ c)
    (pre : Preconditions S b C J t Q) (hY : B.Approximates D Y V ρ' c')
    (hc : c + c' ≤ Q ^ 9) :
    B.Approximates D (X ⊔ Y) (fun P E => U P E ⊔ V P E)
      (ρ + ρ' + 1 / (Q : ℝ) ^ 60) (c + c' + 1) ∧
    B.Approximates D (X ⊓ Y) (fun P E => U P E ⊓ V P E)
      (ρ + ρ' + 1 / (Q : ℝ) ^ 60) (c + c' + 1) := by
  obtain ⟨rx, dx, tx⟩ := hX
  obtain ⟨ry, dy, ty⟩ := hY
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have total : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, D.defect P X Y * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * J ^ 2 := by
    intro s
    linarith [D.sum_le X Y rx ry s]
  have hp : 0 < (Q : ℝ) := by linarith
  have hd := exception_large S (fun P => D.defect P X Y) _ (1 / (Q : ℝ) ^ 60)
    (fun P => D.nonneg P X Y) (by positivity) total
  have both := exception_and S _ _ _ _ (exception_and S _ _ _ _ tx ty) hd
  have count : (c : ℝ) * J ^ 6 + c' * J ^ 6 + 2 * (((c : ℝ) + c') * J ^ 2) / (1 / (Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * J ^ 6 := by
    push_cast
    linarith [pre.node_room hc]
  refine ⟨⟨D.regular_sup X Y rx ry, ?_, exception_mono S _ _ _ _ both count
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨D.regular_inf X Y rx ry, ?_, exception_mono S _ _ _ _ both count
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast
    linarith [D.degree_sup X Y rx ry, sq_nonneg J]
  · have r := D.localRank P
    linarith [D.gap_sup P X Y rx ry, r.sup_gap (D.red P X) (D.red P Y) (U P E) (V P E),
      r.triangle (D.red P (X ⊔ Y)) (D.red P X ⊔ D.red P Y) (U P E ⊔ V P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast
    linarith [D.degree_inf X Y rx ry, sq_nonneg J]
  · have r := D.localRank P
    linarith [D.gap_inf P X Y rx ry, r.inf_gap (D.red P X) (D.red P Y) (U P E) (V P E),
      r.triangle (D.red P (X ⊓ Y)) (D.red P X ⊓ D.red P Y) (U P E ⊓ V P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

-- Project 11 · P.M72146 · lines 110–127
-- A binary tree with r leaves contains r−1 internal nodes.
theorem eval_exact (pre : Preconditions S b C J t Q) {α : Type}
    (f : α → D.carrier) (U : α → LocalValues G T) (ρ : ℝ) (c : ℕ) (x : LatticeExpression α)
    (hx : x.All fun i => B.Approximates D (f i) (U i) ρ c) (hw : leafCount x * (c + 1) ≤ Q ^ 9) :
    B.Approximates D (x.eval f) (fun P E => x.eval fun i => U i P E)
      (leafCount x * ρ + ((leafCount x : ℝ) - 1) * (1 / (Q : ℝ) ^ 60))
      (leafCount x * (c + 1) - 1) := by
  induction x with
  | atom i => exact mono hx (by simp [leafCount]) (by simp [leafCount])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (leaves_pos x)
    have hwy := Nat.mul_le_mul_right (c + 1) (leaves_pos y)
    change (leafCount x + leafCount y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hxy := (ihx hx.1 (by omega)).combine pre (ihy hx.2 (by omega)) (by omega)
    first
    | refine hxy.1.mono (le_of_eq ?_) (le_of_eq ?_)
    | refine hxy.2.mono (le_of_eq ?_) (le_of_eq ?_)
    · simp only [leafCount]; push_cast; ring
    · simp only [leafCount]; rw [add_mul]; omega

-- Project 11 · P.M72146 · lines 129–137
theorem eval (pre : Preconditions S b C J t Q) {α : Type}
    (f : α → D.carrier) (U : α → LocalValues G T) (ρ : ℝ) (c : ℕ) (x : LatticeExpression α)
    (hx : x.All fun i => B.Approximates D (f i) (U i) ρ c) (hw : leafCount x * (c + 1) ≤ Q ^ 9) :
    B.Approximates D (x.eval f) (fun P E => x.eval fun i => U i P E)
      (leafCount x * (ρ + 1 / (Q : ℝ) ^ 60)) (leafCount x * (c + 1)) := by
  refine (eval_exact pre f U ρ c x hx hw).mono ?_ (Nat.sub_le _ _)
  linarith [show (0 : ℝ) ≤ 1 / (Q : ℝ) ^ 60 by positivity]

end Approximates
end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
