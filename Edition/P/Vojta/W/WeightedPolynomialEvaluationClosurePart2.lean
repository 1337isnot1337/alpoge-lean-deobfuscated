/- Reading edition
Combines local ring closure under integer polynomial evaluation with an assumed size
estimate to bound evaluated germ elements at an increased level.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements
public import P.Vojta.E.EndpointWeightAndGermBasicsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly

theorem weighted_evaluation_of_size_bounds : WeightedEvaluationFromSizeBounds := by
  intro hS F _ 𝒢 a X L ι _ y P hs ha hX hι hy hP
  exact ⟨(aeval_mem_and_val_aeval12 𝒢.z y (fun l => (hy l).1) P).1,
    (hS a X L 𝒢.s 𝒢.K ι 𝒢.T y 𝒢.basis hs ha hX hι fun l => (hy l).2).1 P hP⟩

end ArithmeticCore.V.AtlasAssembly
