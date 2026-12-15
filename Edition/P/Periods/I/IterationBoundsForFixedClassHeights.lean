/- Reading edition
Establishes explicit iteration bounds for coordinate heights, dimension growth, separation
multiples, and uniform fixed class estimates by unfolding their defining expressions.
-/

import P.Periods.G.GrowthIterationBoundCalculus

namespace PeriodLatticeRealization.Closed2

open FieldOfDefinitionBounds HeightConstants Independence4 WeilHeight

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [IterateBound H s x i] [IterateBound H s y j]
  [IterateBound H s z k] [IterateBound H s u l] [IterateBound H s v m] [IterateBound H s w n] [BoundedEstimate H fun _ => e] [BoundedEstimate H E] [BoundedBy H C]

instance : IterateBound H s (torsionFieldDegreeBound x) (i + 8) := .hTransport2 x fun _ => by
  unfold torsionFieldDegreeBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (selfPowerBound x) (i + 7) := .hTransport2 x fun _ => by
  unfold selfPowerBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (degreeDiscriminantBound x) (i + 16) := .hTransport2 x fun _ => by
  unfold degreeDiscriminantBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (jetCountBound x y z) (max i (max j k) + 5) := .lift₃ x y z fun _ => by
  unfold jetCountBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (replicate2 x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold replicate2
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (size x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold size
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (relationDegree2 x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold relationDegree2
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (projectionBoundConstant x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold projectionBoundConstant
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (reductionConstant x) (i + 5) := .hTransport2 x fun _ => by
  unfold reductionConstant
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (systemBound e x) (i + 30) := .hTransport2 x fun _ => by
  unfold systemBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (algebraic_dependence_degree x) (i + 9) := .hTransport2 x fun _ => by
  unfold algebraic_dependence_degree
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (relationMonomialCountBound x) (i + 11) := .hTransport2 x fun _ => by
  unfold relationMonomialCountBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (dependenceHeightBound x) (i + 15) := .hTransport2 x fun _ => by
  unfold dependenceHeightBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (logHeightComparisonConstant x) (i + 17) := .hTransport2 x fun _ => by
  unfold logHeightComparisonConstant
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (symplecticClassCountBound x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold symplecticClassCountBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (fourPowerFactor x) (i + 4) := .hTransport2 x fun _ => by
  unfold fourPowerFactor
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (coordinateHeightExponent x) (i + 6) := .hTransport2 x fun _ => by
  unfold coordinateHeightExponent
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (coordinateFactorialTerm x) (i + 7) := .hTransport2 x fun _ => by
  unfold coordinateFactorialTerm
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaValueBound x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold thetaValueBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (combinedCoordinateBound x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold combinedCoordinateBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (parameterizedHeightSumBound e C x y z) (max i (max j k) + 39) := .lift₃ x y z fun _ => by
  unfold parameterizedHeightSumBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (degree3 e x y z) (max i (max j k) + 16) := .lift₃ x y z fun _ => by
  unfold degree3
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (scaledDegreeFactorial e x) (i + 34) := .hTransport2 x fun _ => by
  unfold scaledDegreeFactorial
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (specializedHeightSumBound e C x y) (max i j + 73) := .lift₂ x y fun _ => by
  unfold specializedHeightSumBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (discriminantWeightedHeightSum e C x y) (max i j + 93) := .lift₂ x y fun _ => by
  unfold discriminantWeightedHeightSum
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (pairedDimensionHeightBound e C (x, y, z)) (max i (max j k) + 133) := .lift₃ x y z fun _ => by
  unfold pairedDimensionHeightBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (levelEightFactorialBound x) (i + 6) := .hTransport2 x fun _ => by
  unfold levelEightFactorialBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (relationSquareBound x) (i + 10) := .hTransport2 x fun _ => by
  unfold relationSquareBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (fixedClassDegreeFactorial x y z) (max i (max j k) + 9) := .lift₃ x y z fun _ => by
  unfold fixedClassDegreeFactorial
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (iteratedDegreeCutoff e x y) (max i j + 10) := .lift₂ x y fun _ => by
  unfold iteratedDegreeCutoff
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (dimensionGrowthFactor x) (i + 9) := .hTransport2 x fun _ => by
  unfold dimensionGrowthFactor
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (separationFactorialArgument e x y z) (max i (max j k) + 23) := .lift₃ x y z fun _ => by
  unfold separationFactorialArgument
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (fixedClassDimensionBound x y z u) (max i (max j (max k l)) + 13) := .lift_four x y z u fun _ => by
  unfold fixedClassDimensionBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (uniformSeparationMultiple e x) (i + 58) := .hTransport2 x fun _ => by
  unfold uniformSeparationMultiple
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (quadraticFactorialBound x) (i + 6) := .hTransport2 x fun _ => by
  unfold quadraticFactorialBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (fixedClassHeightExponent x y z u v) (max i (max j (max k (max l m))) + 16) := .lift_five x y z u v fun _ => by
  unfold fixedClassHeightExponent
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (combinedSystemBound x y z u) (max i (max j (max k l)) + 6) := .lift_four x y z u fun _ => by
  unfold combinedSystemBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (factorialPowerBound x) (i + 11) := .hTransport2 x fun _ => by
  unfold factorialPowerBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (combinedDimensionLevelBound x y) (max i j + 20) := .lift₂ x y fun _ => by
  unfold combinedDimensionLevelBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaLogHeightComparisonBound x y) (max i j + 43) := .lift₂ x y fun _ => by
  unfold thetaLogHeightComparisonBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (uniformFixedClassBound e C x) (i + 78) := .hTransport2 x fun t => by
  unfold uniformFixedClassBound
  exact .mono35 (.sum2 (b := fun _ => .sum2 (b := fun _ => by
    extract_lets N d n
    have : IterateBound H t d _ := inferInstance
    have : IterateBound H t n _ := inferInstance
    infer_instance))) (by decide)

end PeriodLatticeRealization.Closed2
