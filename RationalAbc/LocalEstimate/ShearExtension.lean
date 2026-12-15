import RationalAbc.LocalEstimate.LiftedAction

/-!
# Recovering the local properties of the extended action

Over infinite K we use the lift determined by GenericAction’s Realizes.unique.
Factor over the local ring at any s to preserve regular vectors in
every shear-stable subspace, even at infinity. At finite c the same
factorization also determines the value after specialization.
Both arguments use the polynomial formulas for the two shears.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Matrix TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame.ShearAction

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {n : ℕ}
  [Infinite K] (R : ShearAction K W n)

-- Project 11 · P.M28492 · lines 155–156, 162–175
theorem lift_preserve (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : regularMatrix s g) (S : Submodule K W) (hs : R.Stable S) :
    ∀ w ∈ regularVectors s S, (R.liftAction g).1 w ∈ regularVectors s S := by
  obtain ⟨g, rfl⟩ := lift_regular g hg
  clear hg
  induction g using shear_induction with
  | hl a =>
    intro w hw
    rw [map_lower, R.lift_lower]
    exact regular_sum_action a.2 _ (fun l => (hs l).1) hw
  | hu a =>
    intro w hw
    rw [map_upper, R.lift_upper]
    exact regular_sum_action a.2 _ (fun l => (hs l).2) hw
  | hm g h hg hh =>
    intro w hw
    rw [map_mul, map_mul]
    exact hg _ (hh w hw)

-- Project 11 · P.M28492 · lines 157–159, 176–194
theorem lift_specialize (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (g₀ : SpecialLinearGroup (Fin 2) K)
    (hg : ∀ i j, regularAt (c : OnePoint K) (g i j) ∧
      g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) :
    ∀ w x, HasValue c w x → HasValue c ((R.liftAction g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨g, rfl⟩ := lift_regular (s := (c : OnePoint K)) g fun i j => (hg i j).1
  obtain rfl : g₀ = SpecialLinearGroup.map (specializeAt c) g := by
    ext i j
    exact (hg i j).2
  clear hg
  induction g using shear_induction with
  | hl a =>
    intro w x hw
    rw [map_lower, map_lower, R.lift_lower, R.lower_sum]
    exact value_sum_action a _ _ hw
  | hu a =>
    intro w x hw
    rw [map_upper, map_upper, R.lift_upper, R.upper_sum]
    exact value_sum_action a _ _ hw
  | hm g h hg hh =>
    intro w x hw
    rw [map_mul, map_mul, map_mul, map_mul]
    exact hg _ _ (hh w x hw)

-- Project 11 · P.M83111 · lines 118–122
/-- Over infinite K, extend a shear action with the four weight laws
required in the rational action record. -/
def extendAction (idem : ∀ i, R.π i * R.π i = R.π i)
    (orthogonal : ∀ i j, i ≠ j → R.π i * R.π j = 0)
    (out : ∀ i ∉ Finset.Ico (-(n : ℤ)) n, R.π i = 0)
    (raise_weight : ∀ i (l : ℕ), R.π (i + l) * R.V l = R.V l * R.π i) :
    RationalAction K W n where
  toShearAction := R
  idem := idem
  orthogonal := orthogonal
  out := out
  raise_weight := raise_weight
  ϱ := R.liftAction
  constant_action := R.lift_constant
  upper_action := R.lift_upper
  torus_action := R.lift_torus
  preserve := R.lift_preserve
  specialize_value := R.lift_specialize

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame.ShearAction
