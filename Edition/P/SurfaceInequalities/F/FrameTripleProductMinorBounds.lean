/- Reading edition
Expands a trilinear form of frame sections over linear combinations and bounds the
weighted maximal minor of products of normalized sections by a nonnegative constant, using
nonarchimedean coefficient estimates.
-/

import P.SurfaceInequalities.W.WeightedMinorAdjugateEstimates
import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities

open Module ValuedFunctionFields HasDefinableGraph HasBoundedFibers CyclicGraphData

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g s M N : ℕ} {D : FrameEvaluationData k K g s M}

theorem sum_comb_smul_eq_comb_sum {I : Type} [Fintype I] {r : ℕ} (x : I → k) (α : I → Fin r → k) (p : Fin r → K) :
    ∑ l, (∑ i, x i • α i) l • p l = ∑ i, x i • ∑ l, α i l • p l := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem FrameEvaluationData.tripleForm_sum_expand {I J : Type} [Fintype I] [Fintype J] (x y : I → k) (z : J → k) (α α' : I → Fin (dim g 7) → k)
    (γ : J → Fin (dim g 17) → k) : D.wronskian7 (∑ i, x i • α i) (∑ i, y i • α' i) (∑ i, z i • γ i) =
      ∑ t : I × I × J, (x t.1 * y t.2.1 * z t.2.2) • D.wronskian7 (α t.1) (α' t.2.1) (γ t.2.2) := by
  have h1 (a' c) : D.wronskian7 (∑ i, x i • α i) a' c = ∑ i, x i • D.wronskian7 (α i) a' c := by
    rw [wronskian7, sum_comb_smul_eq_comb_sum, map_sum D.X.D (fun i => x i • _), Finset.sum_mul, Finset.mul_sum _ _ (∑ i, a' i • D.p i),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [wronskian7, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h2 (a c) : D.wronskian7 a (∑ i, y i • α' i) c = ∑ i, y i • D.wronskian7 a (α' i) c := by
    rw [wronskian7, sum_comb_smul_eq_comb_sum, map_sum D.X.D (fun i => y i • _), Finset.mul_sum _ _ (∑ i, a i • D.p i),
      Finset.sum_mul _ _ (D.X.D _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [wronskian7, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h3 (a a') : D.wronskian7 a a' (∑ i, z i • γ i) = ∑ i, z i • D.wronskian7 a a' (γ i) := by
    rw [wronskian7, sum_comb_smul_eq_comb_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [wronskian7, mul_smul_comm]
  rw [h1]
  simp only [h2]
  simp only [h3, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]

theorem FrameEvaluationData.wronskian_mul_smul (x y z : k) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) :
    D.wronskian7 (x • a) (y • a') (z • c) = (x * y * z) • D.wronskian7 a a' c := by
  simpa using D.tripleForm_sum_expand (fun _ : Unit => x) (fun _ => y) (fun _ : Unit => z) (fun _ => a) (fun _ => a') fun _ => c

theorem sum_smul_mem_frame_space {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : IsSectionBasis X w f) (a : Fin r → k) :
    ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (IsSectionBasis.mem_of_inputs h i)

theorem exists_coeffs_of_mem {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : IsSectionBasis X w f) {φ : K} (hφ : φ ∈ X.R w 0) :
    ∃ a : Fin r → k, ∑ i, a i • f i = φ := (Submodule.mem_span_range_iff_exists_fun k).mp (h.2 ▸ hφ)

variable [IsCurveFunctionField k K] (h : D.IsWellFormed N) (v : AbsoluteValue k ℝ)
include h

namespace FrameEvaluationData.IsWellFormed

theorem exists_wt_eq_abs_nonzero (pointBounds5 : PointBounds2) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) :
    ∃ c, c ≠ 0 ∧ wt v D.evaluationMatrices.b D.evaluationMatrices.ξ w j = v c :=
  ((pointBounds5 k K D.X s D.b h.branch N w M D.Q 0 Fin.elim0 h0 (h.vanishing_weights.mono h1) h.progressionPlaces fun i => i.elim0).2.2 v).1 j

theorem wt_pos (pointBounds5 : PointBounds2) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) : 0 < wt v D.evaluationMatrices.b D.evaluationMatrices.ξ w j := by
  obtain ⟨c, h2, h3⟩ := h.exists_wt_eq_abs_nonzero v pointBounds5 h0 h1 j
  exact h3 ▸ v.pos h2

theorem wronskian_mul_mem_frame_space (re : LocalAlgebraProperties) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : D.wronskian7 a a' c ∈ D.X.R (32 : ℕ) 0 :=
  (re k K D.X s D.b h.branch (2 * 7 + 1) _
    ((re k K D.X s D.b h.branch 7 _ (sum_smul_mem_frame_space h.p a)).2.1 _ (sum_smul_mem_frame_space h.p a'))).1 17 _ (sum_smul_mem_frame_space h.q c)

theorem has_expansion_sum_and_deriv (cl : FunctionFieldInputs) (re : LocalAlgebraProperties) {w r : ℕ} {f : Fin r → K} (hf : IsSectionBasis D.X w f) (a : Fin r → k)
    (j : Fin M) : HasWitness (D.Q j) (∑ i, a i • f i) (∑ i, a i * evaluationMatrix3 D.Q f i j) ∧
      HasWitness (D.Q j) (D.X.D (∑ i, a i • f i)) (∑ i, a i * evaluationMatrix3 D.Q (fun i => D.X.D (f i)) i j) := by
  have hj : D.Q j ∈ HasBoundedFibers.progressionPlaces D.X D.b N := h.progressionPlaces ▸ ⟨j, rfl⟩
  have h1 (i) := (re k K D.X s D.b h.branch w _ (IsSectionBasis.mem_of_inputs hf i)).2.2.2 _ hj.1 hj.2.1
  simp only [map_sum, Derivation.map_smul]
  exact ⟨HasWitness.sum2 cl _ fun i _ => HasWitness.smul cl ⟨(h1 i).1, rfl⟩ _, HasWitness.sum2 cl _ fun i _ => HasWitness.smul cl ⟨(h1 i).2, rfl⟩ _⟩

theorem has_expansion_gen_row (cl : FunctionFieldInputs) (re : LocalAlgebraProperties) (t : TripleMinorIndex g M) (j : Fin M) : HasWitness (D.Q j) (D.gen t) (D.evaluationMatrices.row t j) := by
  simp only [FrameEvaluationMatrices.row, Matrix.of_apply, coords_apply_eq_sum]
  exact (((h.has_expansion_sum_and_deriv cl re h.p _ j).1.mul cl (h.has_expansion_sum_and_deriv cl re h.p _ j).2).sub2 cl
    ((h.has_expansion_sum_and_deriv cl re h.p _ j).1.mul cl (h.has_expansion_sum_and_deriv cl re h.p _ j).2)).mul cl (h.has_expansion_sum_and_deriv cl re h.q _ j).1

theorem triple_weight_nonneg (pointBounds5 : PointBounds2) (t : TripleMinorIndex g M) : 0 ≤ D.evaluationMatrices.tripleWeight v t := by
  obtain ⟨_, h1, -⟩ := exists_scaled_adjugate_bound v D.evaluationMatrices.B (h.exists_wt_eq_abs_nonzero v pointBounds5 (w := 7) (by omega) (by omega)) t.1
  obtain ⟨_, h2, -⟩ := exists_scaled_adjugate_bound v D.evaluationMatrices.B (h.exists_wt_eq_abs_nonzero v pointBounds5 (w := 7) (by omega) (by omega)) t.2.1
  obtain ⟨_, h3, -⟩ := exists_scaled_adjugate_bound v D.evaluationMatrices.C (h.exists_wt_eq_abs_nonzero v pointBounds5 (w := 17) (by omega) (by omega)) t.2.2
  rw [FrameEvaluationMatrices.tripleWeight, h1, h2, h3]
  positivity

theorem lam_nonneg2 (pointBounds5 : PointBounds2) : 0 ≤ D.evaluationMatrices.weightedGeneratorSup v :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _)
    (Finset.prod_nonneg fun _ _ => (h.wt_pos v pointBounds5 (by omega) le_rfl _).le))
    (Finset.prod_nonneg fun _ _ => h.triple_weight_nonneg v pointBounds5 _)

variable (cl : FunctionFieldInputs) (re : LocalAlgebraProperties) (pointBounds5 : PointBounds2) (jetIndex : WeightedMinorProperties)
include cl re pointBounds5

theorem eval_volume_le_pow_mul_generator_sup (hWitness : IsNonarchimedean v) {T : Type} [Fintype T] (ι : T → TripleMinorIndex g M) (c : Fin (dim g 32) → T → k) {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i a, v (c i a) ≤ t * D.evaluationMatrices.tripleWeight v (ι a)) :
    weightedMaxMinor v (evaluationMatrix3 D.Q fun i => ∑ a, c i a • D.gen (ι a)) (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 32) ≤ t ^ dim g 32 * D.evaluationMatrices.weightedGeneratorSup v := by
  have e : (evaluationMatrix3 D.Q fun i => ∑ a, c i a • D.gen (ι a)) = Matrix.of c * D.evaluationMatrices.row.submatrix ι id := by
    ext i j
    exact (HasWitness.sum2 cl _ fun a _ => (h.has_expansion_gen_row cl re (ι a) j).smul cl _).2
  rw [e]
  exact weightedMaxMinor_mul_le v hWitness (h.wt_pos v pointBounds5 (by omega) le_rfl) _ _ (fun a => D.evaluationMatrices.tripleWeight v (ι a)) ht (h.lam_nonneg2 v pointBounds5) hc
    fun a => le_ciSup (f := fun a : Fin (dim g 32) → TripleMinorIndex g M => weightedMaxMinor v (D.evaluationMatrices.row.submatrix a id)
      (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 32) * ∏ i, D.evaluationMatrices.tripleWeight v (a i)) (Set.finite_range _).bddAbove fun i => ι (a i)

include jetIndex

omit cl re in
theorem exists_weighted_generator_expansion : ∃ ι : Fin (dim g 7) × Fin (dim g 7) × Fin (dim g 17) → TripleMinorIndex g M, (∀ t, 0 < D.evaluationMatrices.tripleWeight v (ι t)) ∧
    ∀ a a' c, ∃ x : _ → k, D.wronskian7 a a' c = ∑ t, x t • D.gen (ι t) ∧ (norm2 v D.evaluationMatrices.B (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 7) a ≤ 1 →
      norm2 v D.evaluationMatrices.B (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 7) a' ≤ 1 → norm2 v D.evaluationMatrices.C (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 17) c ≤ 1 →
        ∀ t, v (x t) ≤ D.evaluationMatrices.tripleWeight v (ι t)) := by
  obtain ⟨σ, p1, p2⟩ := exists_adjugate_basis_with_coeff_bounds v D.evaluationMatrices.B jetIndex (h.wt_pos v pointBounds5 (w := 7) (by omega) (by omega))
    ((pointBounds5 k K D.X s D.b h.branch N 7 M D.Q _ D.p (by omega) (h.vanishing_weights.mono (by omega)) h.progressionPlaces (IsSectionBasis.mem_of_inputs h.p)).1 h.p.1)
  obtain ⟨σ', hSigma, hScalars⟩ := exists_adjugate_basis_with_coeff_bounds v D.evaluationMatrices.C jetIndex (h.wt_pos v pointBounds5 (w := 17) (by omega) (by omega))
    ((pointBounds5 k K D.X s D.b h.branch N 17 M D.Q _ D.q (by omega) (h.vanishing_weights.mono (by omega)) h.progressionPlaces (IsSectionBasis.mem_of_inputs h.q)).1 h.q.1)
  refine ⟨fun t => ((σ, t.1), (σ, t.2.1), (σ', t.2.2)), fun t => mul_pos (mul_pos (p1 _) (p1 _)) (hSigma _),
    fun a a' c => ?_⟩
  obtain ⟨x, x1, hBound100⟩ := p2 a
  obtain ⟨y, hy, y2⟩ := p2 a'
  obtain ⟨z, hTrace, hGram⟩ := hScalars c
  refine ⟨fun t => x t.1 * y t.2.1 * z t.2.2, ?_, fun h1 h2 h3 t => ?_⟩
  · rw [x1, hy, hTrace, tripleForm_sum_expand]
    rfl
  · rw [map_mul, map_mul]
    exact mul_le_mul (mul_le_mul (hBound100 h1 _) (y2 h2 _) (v.nonneg _) (p1 _).le) (hGram h3 _) (v.nonneg _)
      (mul_pos (p1 _) (p1 _)).le

theorem eval_volume_le_weighted_generator_sup (hWitness : IsNonarchimedean v) (φ : Fin (dim g 32) → K) (hφ : ∀ i, φ i ∈ linearCombinations v {ψ | ∃ a a' c,
    norm2 v D.evaluationMatrices.B (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 7) a ≤ 1 ∧ norm2 v D.evaluationMatrices.B (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 7) a' ≤ 1 ∧
      norm2 v D.evaluationMatrices.C (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 17) c ≤ 1 ∧ ψ = D.wronskian7 a a' c}) :
    weightedMaxMinor v (evaluationMatrix3 D.Q φ) (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ 32) ≤ D.evaluationMatrices.weightedGeneratorSup v := by
  obtain ⟨ι, h1, h2⟩ := h.exists_weighted_generator_expansion v pointBounds5 jetIndex
  have key (i) : ∃ c : _ → k, (∀ a, v (c a) ≤ 1 * D.evaluationMatrices.tripleWeight v (ι a)) ∧ φ i = ∑ a, c a • D.gen (ι a) := by
    obtain ⟨n, c, q, h3, h4⟩ := hφ i
    choose a a' c' n1 hFirstBound4 sampleDegrees e using fun l => (h3 l).1
    choose x x1 hBound100 using fun l => h2 (a l) (a' l) (c' l)
    refine ⟨fun t => ∑ l, c l * x l t, fun t => WeightedDetBound.abs_value_sum_le_of_nonarchimedean3 hWitness _ _ (by simpa using (h1 t).le) fun l _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_mul (h3 l).2 (hBound100 l (n1 l) (hFirstBound4 l) (sampleDegrees l) t) (v.nonneg _) zero_le_one
    · simp only [h4, e, x1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  choose c c1 c2 using key
  simpa [← c2] using h.eval_volume_le_pow_mul_generator_sup v cl re pointBounds5 hWitness ι c zero_le_one c1

theorem weighted_generator_sup_pos (sp : HasBoundedFibers.BoxEstimates) (wronskian8 : WronskianCondition) (hWitness : IsNonarchimedean v) : 0 < D.evaluationMatrices.weightedGeneratorSup v := by
  obtain ⟨ι, h1, h2⟩ := h.exists_weighted_generator_expansion v pointBounds5 jetIndex
  obtain ⟨e, he⟩ := (exists_section_bases_of_genus_ge_two sp D.X h.genus2 h.two).2 32 (by omega)
  have key (i) : ∃ c : _ → k, ∑ a, c a • D.gen (ι a) = e i := by
    refine (Submodule.mem_span_range_iff_exists_fun k).mp (Submodule.span_le.mpr ?_
      (wronskian8 k K D.X (h.genus2 ▸ h.two) (IsSectionBasis.mem_of_inputs he i)))
    rintro _ ⟨a, ha, a', ha', c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := exists_coeffs_of_mem h.p ha
    obtain ⟨a', rfl⟩ := exists_coeffs_of_mem h.p ha'
    obtain ⟨c, rfl⟩ := exists_coeffs_of_mem h.q hc
    obtain ⟨x, hx, -⟩ := h2 a a' c
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨x, hx.symm⟩
  choose c hc using key
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : _ × _ => v (c x.1 x.2) / D.evaluationMatrices.tripleWeight v (ι x.2)).bddAbove
  have h3 := h.eval_volume_le_pow_mul_generator_sup v cl re pointBounds5 hWitness ι c (le_max_left 0 t) fun i a =>
    (div_le_iff₀ (h1 a)).mp ((ht ⟨(i, a), rfl⟩).trans (le_max_right _ _))
  simp only [hc] at h3
  have h4 := ((jetIndex k _ _ (evaluationMatrix3 D.Q e)).2 v _ fun j => (h.wt_pos v pointBounds5 (by omega) le_rfl j).le).2.2.2.2
    ((pointBounds5 k K D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.vanishing_weights h.progressionPlaces (IsSectionBasis.mem_of_inputs he)).1 he.1)
    (h.wt_pos v pointBounds5 (by omega) le_rfl)
  exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)

end FrameEvaluationData.IsWellFormed

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities
