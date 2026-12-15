import RationalAbc.LocalEstimate.CongruenceBudget

/-!
# Selecting and comparing integer cuts

Project 11, P.M40186:60–76,100–172,199–293. For a slot of depth one,
take a window immediately below k times the first integer level. Its
chosen cut and the cut translated down by k⌈g√κ′⌉ approximate the
desired two levels with errors 2λ/Q⁴ and 5λ/Q⁴ after division by k.

Inputs include both degree bounds, selection and scaled comparisons.
The selected levels, rank distances, and final bound on the prime cost
are consequences. The result supplies the congruence argument of
`UnitModel.frame_of_directions` in DirectionEstimate.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support ValuedLattice
open Preliminary.Selection.IntegerFrame
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {normal : A.GaussianLaws}
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J} {f : IntegerAtom T → U.P.space}

/-- P.M88351:67–72 with N = k and c = 2 for both the degree bound and
the exceptional set. The two end cuts use c + 2 = 4 in P.M40186:199–203. -/
def ScaledCuts (U : UnitModel A) (B : IntegerFrame (T := T) S J)
    (Q k : ℕ) (X : ℤ → U.P.space) (z : T.ι → ℤ) (s : WittCoordIdx T.dep → ℝ≥0) : Prop :=
  ∀ (c : ℤ) (u δ : ℝ), |(c : ℝ) / k - u| ≤ δ →
    B.Approximates U.units.reduction (X c)
      (B.atLevel (G := A.geometry) ⟨z, s, 0, 0⟩ u)
      (1 / (Q : ℝ) ^ 32 + 2 * δ / S.lam) 4

/-- The end cuts of the path at indices 0 and n. The degree inequalities
come from P.M97351:233–238 and P.M70656:15–19 after transporting degrees.
The window property is the projection of P.M14276:125–127 at n.
The path may depend on z and s, but it precedes the divisor and threshold. -/
structure Window (U : UnitModel A) (B : IntegerFrame (T := T) S J)
    (Q : ℕ) (z : T.ι → ℤ) (s : WittCoordIdx T.dep → ℝ≥0) (n : ℕ) where
  k : ℕ
  positive : 0 < k
  first : ℤ → U.P.space
  last : ℤ → U.P.space
  first_cuts : ScaledCuts U B Q k first z s
  last_cuts : ScaledCuts U B Q k last 0 s
  degree : ℝ
  initialDegree : ℝ
  reference : ℝ
  upper : degree ≤ reference + (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J
  lower : (k : ℝ) * (reference - 3 * ((S.lam : ℝ) / (Q : ℝ) ^ 9) * S.lam * J) ≤ initialDegree
  select : ∀ (u G L : ℕ) (a₀ : ℤ), 0 < n → u ∣ n → 0 < L →
    ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      (L : ℝ) * cost U.P u G (first c) (last (c - G * k)) ≤ k * degree - initialDegree + J

private theorem level_bounds {k G : ℕ} {c x y : ℤ} {δ φ a : ℝ}
    (hk : 0 < k) (big : 1 ≤ δ)
    (hc : (k : ℤ) * x - (k * ⌈δ⌉₊ : ℕ) < c)
    (hc' : c ≤ (k : ℤ) * x - (k * ⌈δ⌉₊ : ℕ) + (k * ⌈δ⌉₊ : ℕ))
    (hx : a ≤ x ∧ (x : ℝ) ≤ a + 2 * δ)
    (hy : a - φ ≤ y ∧ (y : ℝ) ≤ a - φ + 2 * δ)
    (round : φ ≤ G ∧ (G : ℝ) < φ + 1) :
    |(c : ℝ) / k - x| ≤ 2 * δ ∧
    |((c - G * k : ℤ) : ℝ) / k - y| ≤ 5 * δ := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have fromLeft : (k : ℝ) * x - k * ⌈δ⌉₊ < c := by
    push_cast at hc
    exact_mod_cast hc
  have toRight : (c : ℝ) ≤ k * (x : ℝ) := by
    have aux : c ≤ (k : ℤ) * x := by omega
    exact_mod_cast aux
  have lo : (x : ℝ) - ⌈δ⌉₊ ≤ c / k := by rw [le_div_iff₀ kp]; linarith
  have hi : (c : ℝ) / k ≤ x := by rw [div_le_iff₀ kp]; linarith
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ δ by linarith)
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · push_cast
    rw [sub_div, mul_div_cancel_right₀ _ kp.ne', abs_le]
    constructor <;> linarith

private theorem ordinary
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    (M : MovingCuts B (A.cuts normal U.units.steps) Q f)
    (x : IntegerAtom T) (hx : B.admissible Q x) :
    B.Approximates U.units.reduction (f x) (B.atLevel (G := A.geometry) x (M.level x))
      (1 / (Q : ℝ) ^ 32) 3 := by
  rw [M.value x]
  exact M.compares A.experiment_eq pre bounds hx hx.1
    (M.close A.experiment_eq pre hx (M.agrees x.y hx.1))

theorem cost_of_window
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q) (samples : B.HasSamples)
    (M : MovingCuts B (A.cuts normal U.units.steps) Q f)
    (cap : ∀ l, (B.cap l : ℝ) * Real.log (B.q : ℕ) ≤ 2 * J)
    (windows : ∀ z l (s : WittCoordIdx T.dep → ℝ≥0),
      InBox B.q B.cap J Q z → T.dep l = 1 → 0 < z l →
      (∀ β, s β = if slotOf β = l then 1 else 0) →
      Nonempty (Window U B Q z s (z l).toNat)) :
    ∀ z l (u : ℕ) (g v : ℝ) (s : WittCoordIdx T.dep → ℝ≥0),
      InBox B.q B.cap J Q z → T.dep l = 1 → 0 < z l → (u : ℤ) ∣ z l → 0 ≤ g → g ≤ Q →
      (∀ β, s β = if slotOf β = l then 1 else 0) →
      cost U.P u (g * √S.κ') (f ⟨z, s, 0, v⟩) (f ⟨0, s, 0, v - g⟩) ≤
        3 * ((S.lam : ℝ) / (Q : ℝ) ^ 2) * J := by
  intro z l u g v s hz hl pos dvd hg gle hs
  obtain ⟨W⟩ := windows z l s hz hl pos hs
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have qp : 0 < (Q : ℝ) := by linarith
  have one : (1 : ℝ) ≤ Q := by linarith
  have hp : 0 < (S.lam : ℝ) := by linarith [pre.ranges.2.1]
  have big : 1 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    rw [one_le_div (by positivity), pre.num.lam]
    have ht : 1 ≤ t := (one_le_pow₀ one).trans pre.power
    have hb := pre.scale.b_large
    exact (pow_le_pow_right₀ one (by norm_num : 60 ≤ 200)).trans
      (pre.power.trans ((le_self_pow₀ ht (by omega : b ≠ 0)).trans (Nat.le_ceil _)))
  let δ := (S.lam : ℝ) / (Q : ℝ) ^ 4
  have large : 1 ≤ δ := big.trans (div_le_div_of_nonneg_left hp.le (by positivity)
    (pow_le_pow_right₀ one (by decide)))
  let φ := g * √S.κ'
  have nonneg : 0 ≤ φ := mul_nonneg hg (Real.sqrt_nonneg _)
  let x : IntegerAtom T := ⟨z, s, 0, v⟩
  let y : IntegerAtom T := ⟨0, s, 0, v - g⟩
  have nz : 0 < (z l).toNat := by omega
  have divides : u ∣ (z l).toNat := by
    rw [← Int.toNat_of_nonneg pos.le] at dvd
    exact_mod_cast dvd
  obtain ⟨c, hc, hc', selected⟩ := W.select u ⌈φ⌉₊ (W.k * ⌈δ⌉₊)
    (W.k * M.level x - (W.k * ⌈δ⌉₊ : ℕ)) nz divides
    (Nat.mul_pos W.positive (Nat.ceil_pos.2 (by linarith)))
  have hy : v * √S.κ' - φ ≤ M.level y ∧
      (M.level y : ℝ) ≤ v * √S.κ' - φ + 2 * δ := by
    rw [show v * √S.κ' - φ = (v - g) * √S.κ' from (sub_mul _ _ _).symm]
    exact M.level_bounds y
  obtain ⟨left, right⟩ := level_bounds (G := ⌈φ⌉₊) W.positive large hc hc' (M.level_bounds x) hy
    ⟨Nat.le_ceil φ, Nat.ceil_lt_add_one nonneg⟩
  let e : ℤ := c - ⌈φ⌉₊ * W.k
  have leftCut := W.first_cuts c (M.level x) (2 * δ) left
  have rightCut := W.last_cuts e (M.level y) (5 * δ) right
  have hx : B.admissible Q x := by
    let β₀ : WittCoordIdx T.dep := ⟨(l, 0), by change 0 < T.dep l; omega⟩
    refine ⟨hz, ?_, β₀, Or.inl ?_⟩
    · intro β
      change s β ≤ 1 ∧ (0 : ℝ≥0) ≤ 1
      rw [hs]
      split_ifs <;> simp
    · change (1 : ℝ≥0) / 2 ≤ s β₀
      rw [hs, ite_eq_left (show slotOf β₀ = l from rfl)]
      norm_num
  have hy' : B.admissible Q y := by
    refine ⟨?_, hx.2⟩
    intro i
    change |((0 : ℤ) : ℝ)| ≤ _
    rw [Int.cast_zero, abs_zero]
    positivity
  have room : 7 ≤ Q ^ 9 := le_trans (show 7 ≤ Q by have := pre.large; omega)
    (Nat.le_self_pow (by decide) Q)
  have dX := Approximates.same_local pre samples (ordinary pre bounds M x hx) leftCut
    (show 3 + 4 ≤ Q ^ 9 from room)
  have dY := Approximates.same_local pre samples rightCut (ordinary pre bounds M y hy')
    (show 4 + 3 ≤ Q ^ 9 from room)
  have hJ : 0 ≤ J := by linarith [pre.scale.J_large]
  have scale : √S.κ' ≤ (S.lam : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hp.le, by nlinarith [pre.num.mass.2.2.2]⟩
  exact sandwich U.P U.d B.q (f x) (W.first c) (W.last e) (f y) hQ hJ hp
    (divisor_log pre cap hz pos dvd) nonneg (mul_le_mul gle scale (Real.sqrt_nonneg _) qp.le)
    leftCut.1 rightCut.1 (outer_rel hQ hp dX dY)
    (average hQ hJ W.positive big
      (cost_bound U.P u ⌈φ⌉₊ (W.first c) (W.last e) (Nat.cast_nonneg _)).1
      W.upper W.lower selected)

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
