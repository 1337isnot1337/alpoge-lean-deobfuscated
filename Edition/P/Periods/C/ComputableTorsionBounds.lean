/- Reading edition
Proves computability of the auxiliary bound functions and their bounded double sums,
assembling them to show the torsion bound function is computable in two arguments.
-/

import P.Periods.I.IteratedTorsionBoundSpecification

namespace PeriodLatticeRealization

open Finset HeightConstants Computable2

private theorem computable_combinedSystemBound :
    Computable fun p : ℕ × ℕ => combinedSystemBound (combinedDimensionLevelBound p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable factorialPowerBound := by
    unfold factorialPowerBound
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => combinedDimensionLevelBound (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (hWitness : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold combinedDimensionLevelBound
    generalize factorialPowerBound = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => combinedSystemBound (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold combinedSystemBound
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

private theorem computable_double_range_sum {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map (f g)).sum).sum from
    tailComplementSum.list_nat_sum (tailComplementSum.map (by fun_prop) (tailComplementSum.list_nat_sum (tailComplementSum.map (by fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_separation_and_class_bounds (he : Computable e) (hC : Computable₂ C) :
    Computable (uniformSeparationMultiple e) ∧ Computable (uniformFixedClassBound e C) := by
  obtain ⟨N, hN, hCancel3⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * reductionConstant x.1 :=
    ⟨_, by unfold reductionConstant; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, productNorm⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = fixedClassDegreeFactorial x.1 x.2 (N x) :=
    ⟨_, by unfold fixedClassDegreeFactorial; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = fixedClassDimensionBound x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold fixedClassDimensionBound relationDegree2; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, hsEq⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = dimensionGrowthFactor (n x) :=
    ⟨_, by unfold dimensionGrowthFactor; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, hIdentity5⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = iteratedDegreeCutoff e (n x) (s x * d x + 1) :=
    ⟨_, (Bound3.computable_bound6 he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, huEq⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      tailComplementSum.list_nat_sum (tailComplementSum.map (tailComplementSum.computable_list_range4 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, hwEq⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = thetaLogHeightComparisonBound x.1 (N x) :=
    ⟨_, Computable₂.comp (f := thetaLogHeightComparisonBound) (computable_log_height_comparison.comp computable_combinedSystemBound) .fst hN, fun _ => rfl⟩
  refine ⟨tailComplementSum.mul (.const 2) (tailComplementSum.factorial2 (computable_double_range_sum ?_)), computable_double_range_sum ?_⟩
  · simp only [← hCancel3, ← productNorm, ← en, separationFactorialArgument, ← hsEq, ← hIdentity5]
    fun_prop
  · simp only [← hCancel3, ← productNorm, ← en, fixedClassHeightExponent, quadraticFactorialBound, ← hsEq, ← hIdentity5, ← huEq, ← hwEq]
    fun_prop

attribute [local irreducible] Computable uniformSeparationMultiple uniformFixedClassBound in
theorem computable_two (he : Computable e) (hC : Computable₂ C) : Computable₂ (torsionDimBound e C) := by
  obtain ⟨hr, hB⟩ := computable_separation_and_class_bounds he hC
  have hz : Computable relationSquareBound := by
    unfold relationSquareBound relationDegree2
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := tailComplementSum.toPaired .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := tailComplementSum.add .fst k
  have a := tailComplementSum.factorial2 (hz.comp (tailComplementSum.add t (hr.comp t)))
  have p := tailComplementSum.pow (tailComplementSum.mul a k) .fst
  have step : Computable fun G => ((boundStep e C G)^[G + 1] (1, 1)).2 := tailComplementSum.snd (tailComplementSum.iterate (h := boundStep e C)
    ((tailComplementSum.mul (tailComplementSum.mul k k) a).pair (tailComplementSum.mul (tailComplementSum.snd .snd) (tailComplementSum.add (tailComplementSum.add (hB.comp t) (tailComplementSum.mul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * levelEightFactorialBound (x.1 + x.2)) (by unfold levelEightFactorialBound; fun_prop)

end PeriodLatticeRealization
