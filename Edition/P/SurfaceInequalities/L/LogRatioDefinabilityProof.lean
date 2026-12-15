/- Reading edition
Proves that the threshold and the logarithmic discriminant quantity of Laurent coefficient
data are generically logarithms of ratios of finite set suprema over a subfield.
-/

import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem log_ratio_definability_holds : LogRatioDefinabilityStep := by
  intro hTensorMap S K _ A z ν ω ⟨m1, hRhoInv, hCanonHeight, hMul, hStep, hKeyAux, hMemPow⟩ hω
  have al := hTensorMap.alg K A
  have hMon := hTensorMap.mon K A
  have a0 : IsRegularFamily2 A fun _ => 0 := by simpa using al.nat 0
  have a1 : IsRegularFamily2 A fun _ => 1 := by simpa using al.nat 1
  have h1 (i t) : IsRegularFamily2 A fun τ => (z.map τ.φ).coneGenerators ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (hCanonHeight _ _).1) (al.atom _ (hCanonHeight _ _).2))
        (al.mul _ _ (al.atom _ (hCanonHeight _ _).1) (al.atom _ (hCanonHeight _ _).2))) (al.atom _ (hMul _ _))
    · simp only [LaurentFiltrations.coneGenerators, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (hRhoInv _ _)) (al.atom _ (hStep _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (hKeyAux _ _))
  have h2 (i t) : IsRegularFamily2 A fun τ => (z.map τ.φ).augmentedMinorMatrix2 ν i t := by
    rcases t with t | t
    · simp only [LaurentFiltrations.augmentedMinorMatrix2, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      exacts [a1, a0]
    · refine al.det _ _ fun j l => ?_
      simp only [Matrix.updateCol_apply]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (hRhoInv _ _)) (al.atom _ (hStep _ _)), h1 _ _]
  have h3 (t) : IsRatioOfValuationSuprema A fun τ => (z.map τ.φ).diagramColumnWeight τ.v ν t := by
    rcases t with t | t
    exacts [hMon.one, hMon.inv _ (hTensorMap.mat K _ A _ _ (fun _ => 1) h1 fun _ => hMon.one).1]
  have h4 {r} (M : Matrix (Fin r) (Fin S.M) K) (h : ∀ i j, M i j ∈ (A : Set K)) (w) :
      IsRatioOfValuationSuprema A fun τ => distortionFactor τ.v (M.map τ.φ) (ω τ w) :=
    (hTensorMap.mat K _ A _ (fun τ => M.map τ.φ) (fun τ => ω τ w) (fun i j => al.atom _ (h i j)) (hω w)).2.1
  exact ⟨(hTensorMap.trop K A).log _ (hMon.max _ _ hMon.one (hMon.sup _ _ fun a =>
      (hTensorMap.mat K _ A _ _ _ h2 h3).2.2 (fun τ => (z.map τ.φ).p a) fun i => al.atom _ (hMemPow a i))),
    (hTensorMap.trop K A).log _ (hMon.mul _ _ (hMon.mul _ _ (hMon.mul _ _ (hMon.mul _ _ (h4 _ hRhoInv _) (h4 _ (fun i j => (hCanonHeight i j).1) _))
      (h4 _ hMul _)) (h4 _ hStep _)) (h4 _ hKeyAux _))⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
