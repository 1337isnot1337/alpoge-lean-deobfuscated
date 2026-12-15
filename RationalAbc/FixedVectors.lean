import RationalAbc.MovingCuts

/-!
# From close ranks to fixed residue vectors

Every symmetry fixing the residue tuple fixes its sheared and
scaled version. Equivariance makes each local cut fixed. The join
and meet laws carry this through an expression. Passing from a
space to its unit filtration takes the square root of the rank
distance, turning the leaf estimate into an error of at most Q⁻¹⁵.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

namespace IntegerFrame

open ResidueSampling
variable {A : ArithmeticData} {G : ResidueGeometry A} {D : RankReduction G}
  {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J} {H : CutGeometry D}
  {f : IntegerAtom T → D.carrier}

-- Project 11 · P.M15248 · lines 123–149
-- Project 11 · P.M86149 · lines 20–27, 139–145
-- Only the action on a labelled tuple, filtration and cut is used.
structure UnitFiltrations (D : RankReduction G) where
  globalUnit : D.carrier → A.Global
  fibreUnit : ∀ P, G.Space P → A.Fibre P
  distance_sq : ∀ P X Y,
    A.distance P (A.reduce P (globalUnit X)) (fibreUnit P Y) ^ 2 =
      rankGap (G.rank P) (D.red P X) Y
  Symmetry : Type
  reindex : Symmetry → A.Ω → A.Ω
  act : ∀ P, Symmetry → A.Fibre P → A.Fibre P
  onSpace : ∀ P, Symmetry → G.Space P → G.Space P
  sup : ∀ P g X Y, onSpace P g (X ⊔ Y) = onSpace P g X ⊔ onSpace P g Y
  inf : ∀ P g X Y, onSpace P g (X ⊓ Y) = onSpace P g X ⊓ onSpace P g Y
  unit_eq : ∀ P g X, act P g (fibreUnit P X) = fibreUnit P (onSpace P g X)
  step_eq : ∀ P g y l, onSpace P g (G.step P y l) = G.step P (act P g y) l
  equivariant : ∀ P (g : Symmetry) {n : ℕ} (ζ : ResidueFamily A.Ω (A.Fibre P) P n)
    (κ : ℝ), A.exactFamily P ζ κ →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a,
      A.uniform (fun ω α => E α ω) → act P g (ζ E a) = ζ (fun α => E α ∘ reindex g) a

namespace UnitFiltrations

variable (U : UnitFiltrations D)

-- Project 11 · P.M38825 · lines 16–20
def NearFixed (B : IntegerFrame (T := T) S J) (y : A.Global) (e p m : ℝ) : Prop :=
  S.exceptAtMost m fun P => ∀ E, A.coupled ((P : ℕ) ^ T.n) B.Z E p →
    ∃ w : A.Fibre P, (∀ g, (∀ α, E α ∘ U.reindex g = E α) → U.act P g w = w) ∧
      A.distance P (A.reduce P y) w ≤ e

-- Project 11 · P.M15248 · lines 123–149
theorem fixed_eval (h : fromArithmetic A = Coordinates.experiment)
    {P : Nat.Primes} (hP : P ∈ S.primes) (hne : P ≠ B.q)
    (E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n)) (hu : A.uniform (fun ω α => E α ω))
    (levels : IntegerAtom T → ℤ) (x : LatticeExpression (IntegerAtom T))
    (g : U.Symmetry) (hg : ∀ α, E α ∘ U.reindex g = E α) :
    U.act P g (U.fibreUnit P (x.eval fun i => B.atLevel (G := G) i (levels i) P E)) =
      U.fibreUnit P (x.eval fun i => B.atLevel (G := G) i (levels i) P E) := by
  rw [U.unit_eq]
  apply congrArg (U.fibreUnit P)
  induction x with
  | atom a =>
    have hq : IsUnit ((B.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
      (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
        (Nat.coprime_primes B.q.2 P.2).2 fun e => hne (Subtype.ext e.symm)
    let F := frame B.q B.cap a.y E
    have hf := frame_uniform (localComposition_of_coordinates h) B.cap a.y E hq hu
    have fixed : (fun α => F α ∘ U.reindex g) = F := by
      funext ⟨β, b⟩ ω
      have he (α : Label T.dep) : E α (U.reindex g ω) = E α ω := congrFun (hg α) ω
      cases b <;> simp [F, frame, he]
    change U.onSpace P g (G.step P (S.ζ' P F _) _) = _
    rw [U.step_eq, U.equivariant P g _ _ (S.isExact P hP) F _ hf, fixed]
    rfl
  | sup _ _ ih ih' => exact (U.sup _ _ _ _).trans (congrArg₂ (· ⊔ ·) ih ih')
  | inf _ _ ih ih' => exact (U.inf _ _ _ _).trans (congrArg₂ (· ⊓ ·) ih ih')

-- Project 11 · P.M86149 · lines 29–41
theorem rank_to_distance {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by rw [h₂, h₃]; gcongr

-- Project 11 · P.M86149 · lines 122–147, at N = 1
theorem fixed_unit (M : MovingCuts B H Q f) (h : fromArithmetic A = Coordinates.experiment)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    (x : LatticeExpression (IntegerAtom T)) (hx : x.All (B.admissible Q)) (hw : leafCount x ≤ Q) :
    D.regular (x.eval f) ∧ -D.degree (x.eval f) ≤ (Q : ℝ) ^ 9 * J ^ 2 ∧
      U.NearFixed B (U.globalUnit (x.eval f)) (1 / (Q : ℝ) ^ 15) (90 * tolerance J)
        ((Q : ℝ) ^ 9 * J ^ 6) := by
  have cap : leafCount x * (3 + 1) ≤ Q ^ 9 :=
    calc
      _ ≤ Q * Q := Nat.mul_le_mul hw (by have := pre.large; omega)
      _ = Q ^ 2 := (sq _).symm
      _ ≤ Q ^ 9 := Nat.pow_le_pow_right (by have := pre.large; omega) (by norm_num)
  have bound : ((leafCount x * (3 + 1) : ℕ) : ℝ) ≤ (Q : ℝ) ^ 9 := by exact_mod_cast cap
  have step : ∀ a, B.admissible Q a →
      B.Approximates D (f a) (B.atLevel (G := G) a (M.level a)) (1 / (Q : ℝ) ^ 32) 3 := by
    intro a ha
    rw [M.value a]
    exact M.compares h pre bounds ha ha.1 (M.close h pre ha (M.agrees a.y ha.1))
  obtain ⟨reg, deg, bad, count, test⟩ := Approximates.eval (B := B) (D := D) pre f
    (fun a => B.atLevel (G := G) a (M.level a)) _ _ x (all_mono hx step) cap
  refine ⟨reg, ?_, bad, count.trans (mul_le_mul_of_nonneg_right bound (by positivity)),
    fun P hP out E hE => ?_⟩
  · linarith only [deg, mul_le_mul_of_nonneg_right bound (sq_nonneg J)]
  · obtain ⟨hne, gap⟩ := test P hP out
    refine ⟨_, U.fixed_eval h hP hne E hE.1 M.level x, ?_⟩
    have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
    have hdist := (gap E hE).trans (rank_to_distance (by linarith) (by exact_mod_cast hw))
    rw [← U.distance_sq] at hdist
    exact le_of_sq_le_sq hdist (by positivity)

end UnitFiltrations

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
