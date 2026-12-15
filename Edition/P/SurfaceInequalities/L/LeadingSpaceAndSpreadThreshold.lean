/- Reading edition
Shows generated elements lie in the expected frame space with the required leading
coefficients. Uses this to prove the leading-space description and the spread-threshold
characterization for well-formed data.
-/

import P.SurfaceInequalities.P.ParameterSetWeightsAndVolume
import P.SurfaceInequalities.I.IntegralSpanAndLeadingSpaceStep

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem generator_mem_and_has_value (cl : FunctionFieldInputs) (re : LocalAlgebraProperties) {S : AuxiliaryParameters2} {k K : Type} [Field k] [Field K] [Algebra k K]
    [IsCurveFunctionField k K] {D : AuxiliaryFrameData k K S} (hD : D.IsWellFormed) (ν : Fin S.g) (n : ℕ) (t : GeneratorData S) :
    D.gen ν n t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, HasWitness (D.Q (S.σ j)) (D.gen ν n t) ((D.branchCoordinates ν).coneGenerators n j t) := by
  obtain ⟨m1, hMemZero3, hMemOne, hMemTwo, hMemLast2⟩ := mem_three_point_weights S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := IsSectionBasis.mem_of_inputs (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ progressionPlaces D.X D.b S.L := hD.progressionPlaces.1.le ⟨j, rfl⟩
  have hasVal {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : HasWitness (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have hasDerivVal {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : HasWitness (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  rcases t with t | t | t
  · exact ⟨mul ((re _ _ (mem _ hMemZero3 _)).2.1 _ (mem _ hMemZero3 _)) (mem _ hMemOne _) (by omega), fun j =>
      (((hasVal (mem _ hMemZero3 _) _).mul cl (hasDerivVal (mem _ hMemZero3 _) _)).sub2 cl
        ((hasVal (mem _ hMemZero3 _) _).mul cl (hasDerivVal (mem _ hMemZero3 _) _))).mul cl (hasVal (mem _ hMemOne _) _)⟩
  · simp only [AuxiliaryFrameData.gen, LaurentFiltrations.coneGenerators, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact ⟨mul (mem _ m1 _) (mem _ hMemTwo _) e2, fun j => (hasVal (mem _ m1 _) _).mul cl (hasVal (mem _ hMemTwo _) _)⟩
    · exact ⟨zero_mem _, fun j => by simpa using HasWitness.const cl (y := D.Q (S.σ j)) 0⟩
  · exact ⟨Submodule.smul_mem _ _ (mem _ hMemLast2 _), fun j => (hasVal (mem _ hMemLast2 _) _).smul cl _⟩

theorem leading_space_description_holds (cl : FunctionFieldInputs) (hBoxEst3 : HasDefinableGraph.BoxEstimates) (re : LocalAlgebraProperties) : LeadingSpaceDescription := by
  intro S k K _ _ _ _ D hD v hv ν n
  let g := D.gen ν n
  have g1 := generator_mem_and_has_value cl re hD ν n
  obtain ⟨m1, hMemZero3, hMemOne, hMemTwo, hMemLast2⟩ := mem_three_point_weights S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := IsSectionBasis.mem_of_inputs (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ progressionPlaces D.X D.b S.L := hD.progressionPlaces.1.le ⟨j, rfl⟩
  have hasVal {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : HasWitness (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have hasDerivVal {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : HasWitness (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ hMemLast2).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (HasWitness.sum2 cl Finset.univ fun i _ => (hasVal (mem _ hMemLast2 i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((hasVal h _).sub2 cl (hasVal h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < weightedMaxMinor v ((D.branchCoordinates ν).coneGenerators n) 1 := by
    refine lt_of_lt_of_le ?_ (((hBoxEst3.augmentedJacobian4 k _ _ ((D.branchCoordinates ν).coneGenerators n)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.branchCoordinates ν).coneGenerators n).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.branchCoordinates ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : GeneratorData S) : ∃ c, (1 : GeneratorData S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.branchCoordinates ν).diagramColumnWeight v n t = v c := by
    obtain ⟨c, hc⟩ := (hBoxEst3.approximation4 k _ _ v ((D.branchCoordinates ν).coneGenerators n) 1 hv one).1
    rcases t with t | t
    exacts [⟨1, by simp [LaurentFiltrations.diagramColumnWeight]⟩, ⟨c⁻¹, by simp [LaurentFiltrations.diagramColumnWeight, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((hBoxEst3.augmentedJacobian4 k _ _ ((D.branchCoordinates ν).augmentedMinorMatrix2 n)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.branchCoordinates ν).augmentedMinorMatrix2 n).submatrix id Sum.inl = 1 := by
      ext i j
      simp [LaurentFiltrations.augmentedMinorMatrix2, Matrix.one_apply]
    simp [this, LaurentFiltrations.diagramColumnWeight]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : GeneratorData S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.branchCoordinates ν).augmentedMinorMatrix2 n l (.inr (j, σ, i))) * (D.branchCoordinates ν).diagramColumnWeight v n (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((HasWitness.sum2 cl Finset.univ fun i _ => (hasVal (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (hasVal (mem _ hMemTwo j) _)).2
    have h2 (c : GeneratorData S → k) (l) := (HasWitness.sum2 cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : GeneratorData S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.branchCoordinates ν).A i (S.σ l) * (D.branchCoordinates ν).D j (S.σ l)) =
          ((D.branchCoordinates ν).coneGenerators n).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ hMemTwo j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((hBoxEst3.span k _ _ v _ 1 hv one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, LaurentFiltrations.diagramColumnWeight, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have hIffBound (a : Fin (dim S.g 2) → k) : norm2 v ((D.branchCoordinates ν).augmentedMinorMatrix2 n) ((D.branchCoordinates ν).diagramColumnWeight v n) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.branchCoordinates ν).augmentedMinorMatrix2 n l (.inr (j, σ, i))) * (D.branchCoordinates ν).diagramColumnWeight v n (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [LaurentFiltrations.augmentedMinorMatrix2, LaurentFiltrations.diagramColumnWeight]
    · simp only [Prod.forall]
  have hPhi (φ) := mem_integral_span_iff_bounded_coeffs hv (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), n ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : n ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have hGTwo := mem_integral_span_iff_bounded_coeffs hv (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (hGTwo η).mp h1
    exact ⟨a, (hIffBound a).mpr ⟨ha, fun j => (key a j).mp ((hPhi _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hGTwo _).mpr ⟨a, ((hIffBound a).mp ha).1, rfl⟩, fun j => (hPhi _).mpr ((key a j).mpr (((hIffBound a).mp ha).2 j))⟩

theorem spread_threshold_characterization_holds (cl : FunctionFieldInputs) (re : LocalAlgebraProperties) : SpreadThresholdCharacterization := by
  intro S k K _ _ _ _ D hD v ν n m
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  replace bas := bas _ (mem_three_point_weights S.n₀ S.n₁).2.2.2.2
  have hg (j) : D.Q j ∈ progressionPlaces D.X D.b S.L := hD.progressionPlaces.1.le ⟨j, rfl⟩
  have co (t) (c : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → k) (h : D.gen ν n t = ∑ j, c j • D.G ν _ j) (j) :
      (D.branchCoordinates ν).coordinates4 n t j = c j := by
    have : (fun l => (D.branchCoordinates ν).coneGenerators n l t) = ∑ i, c i • (D.branchCoordinates ν).E.submatrix id S.σ i := funext fun l => by
      rw [← ((generator_mem_and_has_value cl re hD ν n t).2 l).2, h, Finset.sum_apply]
      exact (HasWitness.sum2 cl Finset.univ fun i _ => HasWitness.smul cl ⟨((re k K D.X S.s D.b hD.branch _ _
        (IsSectionBasis.mem_of_inputs bas i)).2.2.2 _ (hg _).1 (hg _).2.1).1, rfl⟩ (c i)).2
    rw [LaurentFiltrations.coordinates4, this, Matrix.det_updateRow_sum, smul_eq_mul, mul_div_cancel_right₀ _ hE]
  have key (t) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j) (δ : ℝ) :
      CoordinateConditions v (D.G ν (2 * S.n₀ + S.n₁ + 1)) n (fun j => Real.exp δ * ρ j) (D.gen ν n t) ↔
        ∀ j : {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < n},
          v ((D.branchCoordinates ν).coordinates4 n t j) * (ρ j.1)⁻¹ ≤ Real.exp δ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (bas.2.ge (generator_mem_and_has_value cl re hD ν n t).1)
    simp only [mul_inv_le_iff₀ (hρ _)]
    exact ⟨fun ⟨c, h1, h2⟩ j => by rw [co t c h1]; exact h2 j j.2,
      fun h => ⟨c, hc.symm, fun j hj => by rw [← co t c hc.symm]; exact h ⟨j, hj⟩⟩⟩
  have hKeyInl (t) := key (.inl t) _ fun j => pow_pos (v.pos q0) (m j)
  have hKeyInr (t) := key (.inr (.inl t)) _ fun _ => v.pos q0
  refine ⟨Real.log_nonneg (le_max_left _ _), fun δ hδ => ?_⟩
  rw [LaurentFiltrations.squareThickening, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos), max_le_iff, and_iff_right (Real.one_le_exp hδ)]
  refine ⟨fun h => ?_, fun h => Real.iSup_le (fun ⟨t, j⟩ => ?_) (Real.exp_pos δ).le⟩
  · have h' (t j) := (le_ciSup (Finite.bddAbove_range _) (t, j)).trans h
    refine ⟨fun i i' l => (hKeyInl (i, i', l) δ).mpr (h' (.inl _)), fun i l hi => ?_⟩
    have := (hKeyInr (i, l) δ).mpr (h' (.inr (.inl _)))
    rwa [show D.gen ν n (.inr (.inl (i, l))) = _ from if_pos hi] at this
  rcases t with t | t | t
  · exact (hKeyInl t δ).mp (h.wr _ _ _) j
  · refine (hKeyInr t δ).mp ?_ j
    by_cases hi : n ≤ t.1.1
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_pos hi]
      exact h.sq _ _ hi
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_neg hi]
      exact ⟨0, by simp, fun _ _ => (map_zero v).trans_le (mul_pos (Real.exp_pos δ) (v.pos q0)).le⟩
  · exact (mul_zero _).trans_le (Real.exp_pos δ).le

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9
