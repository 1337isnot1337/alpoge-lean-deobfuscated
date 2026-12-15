/- Reading edition
Combines reductions from natural abc with torsion and height estimates to obtain
conditional bounds for central derivatives, generators and uniform curve invariants.
-/

module
public import P.Consequences.E.ExplicitEllipticCurveBoundStatements
public import P.Consequences.M.ModularAndHeightAssemblyTheorems

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open scoped Classical in
def NaturalAbcDerivativeAndGeneratorBounds : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → ∀ m : ℕ, 5 ≤ m →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), isCompatibleModularCurveData W L f → IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G →
      CentralDerivativeBoundChoice f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (torsionCardConstant (K 49) : ℝ) ^ 2 * (4 / 3) ^ (k * k) *
            (2 / heightConstant (K 49)) ^ k * B *
            importedSizeRoot (1 / ((m : ℝ) + 1)) (K m) (curveWeightedRadical W) *
            realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            canonicalHeight5 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / heightConstant (K 49)) ^ (k - 1) * heightPairingDet2 (W.baseChange ℚ) P

def NaturalAbcUniformCurveBounds : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    UniformTorsionAndHeightBounds (heightConstant (K 49) / 2) (torsionCardConstant (K 49))

theorem derivative_generator_bounds_of_abc (hGenHeight : ConditionalGeneratorHeightBound) (hHeightLower : HeightLowerBoundStatement)
    (hTorsionCard : TorsionCardStatement) (hInt : AbcBoundImpliesGcdScaledBound) (hGcdRadical : GcdScaledAbcImpliesRadicalPowerBound) :
    NaturalAbcDerivativeAndGeneratorBounds := by
  intro K hK m hm W L M f G r k B hD hG hB P hP
  have hS := primitive_radical_power_bound_one_fiftieth hInt hGcdRadical hK
  obtain ⟨hc, hL⟩ := hHeightLower _ hS
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hInvLt : 1 / ((m : ℝ) + 1) < 1 / 5 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact hGenHeight _ _ _ _ (by positivity) hInvLt (one_le_of_natural_inequality_at (hK m)) (hK m) hc hL (hTorsionCard _ hS)
    W L M f G r k B hD hG hB P hP

theorem uniform_curve_bounds_of_natural_abc (hRankAssembly : ShortCurveBoundsImplyUniformBounds) (hHeightLower : HeightLowerBoundStatement)
    (hTorsionCard : TorsionCardStatement) (hInt : AbcBoundImpliesGcdScaledBound) (hGcdRadical : GcdScaledAbcImpliesRadicalPowerBound) :
    NaturalAbcUniformCurveBounds := by
  intro K hK
  have hS := primitive_radical_power_bound_one_fiftieth hInt hGcdRadical hK
  obtain ⟨hc, hL⟩ := hHeightLower _ hS
  exact hRankAssembly _ _ hc hL (hTorsionCard _ hS)

end ArithmeticResults
