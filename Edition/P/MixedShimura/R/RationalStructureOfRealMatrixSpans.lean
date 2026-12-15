/- Reading edition
Decomposes real matrices into rational pieces via ℚ-linear functionals, represents
functionals by trace pairings, characterises real spans of rational subspaces, and derives
shift, duality and degree statements from inputs.
-/

import Mathlib
import P.MixedShimura.R.RationalFunctionalsOnRealMatrices
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n]
theorem real_matrix_rational_decomposition (x : Matrix m n ℝ) : ∃ (ι : Type) (s : Finset ι) (b : ι → ℝ) (l : ι → ℝ →ₗ[ℚ] ℚ),
    x = ∑ k ∈ s, b k • realMatrix (x.map (l k)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨_, Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support, b, b.coord, ?_⟩
  ext i j
  conv_lhs => rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (x i j))
    (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (i, j)))
    (fun k a => a • b k) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, realMatrix, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
    mul_comm]
theorem trace_transpose_mul_comm {R : Type} [CommRing R] (a b : Matrix m n R) : (aᵀ * b).trace = (bᵀ * a).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]
theorem exists_trace_representative2 {R : Type} [Field R] (ν : Matrix m n R →ₗ[R] R) : ∃ μ : Matrix m n R, ∀ x, ν x = (μᵀ * x).trace := by
  classical
  refine ⟨of fun i j => ν (single i j 1), fun x => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, trace, diag, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem trace_cast (μ x : Matrix m n ℚ) : ((realMatrix μ)ᵀ * realMatrix x).trace = ((μᵀ * x).trace : ℚ) := by
  simp [trace, realMatrix, Matrix.mul_apply]
omit [Fintype m] [Fintype n] in
theorem exists_rational_retraction : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ A : Matrix m n ℚ, (realMatrix A).map l = A := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  refine ⟨l, fun A => ?_⟩
  ext i j
  have := map_rat_mul2 l (A i j) 1
  rwa [mul_one, hl, mul_one] at this
def hRange5 {R : Type} [CommRing R] (μ : Matrix m n R) : Matrix m n R →ₗ[R] R :=
  traceLinearMap _ R R ∘ₗ mulLeftLinearMap _ R μᵀ
omit [Fintype m] [Fintype n] in
theorem analytic_sub_and_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → Matrix m n ℝ} {u : E}
    (h : matrixAnalyticOn ℝ f {u}) (h' : matrixAnalyticOn ℝ f' {u}) :
    matrixAnalyticOn ℝ (fun z => f z - f' z) {u} ∧ ∀ w, hNoPrimeFactor ℝ (fun z => f z - f' z) u w = hNoPrimeFactor ℝ f u w - hNoPrimeFactor ℝ f' u w := by
  refine ⟨fun i j => (h i j).sub (h' i j), fun w => ?_⟩
  ext i j
  simp only [hNoPrimeFactor, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl
end

theorem bounded_descended_sections : BoundedDescendedSections := by
  intro m n _ _
  have h1 : ∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), (∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) → x ∈ baseChangeSubmodule ℝ K :=
    fun K x h => by
      obtain ⟨ι, s, b, l, e⟩ := real_matrix_rational_decomposition x
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (real_matrix_mem_rational_span (h _))
  refine ⟨fun K x => ⟨fun hx => ?_, h1 K x⟩, fun N hN => ⟨(N.restrictScalars ℚ).comap (ratToRealLinear2 m n), le_antisymm
    (map_mem_of_span N LinearMap.id fun _ h => h) fun x hx => h1 _ x fun l => mem_of_annihilators_vanish N (realMatrix (x.map l)) fun φ hφ => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      refine fun l => Set.mem_of_eq_of_mem ?_ (K.smul_mem (l 1) hA)
      ext i j
      exact (congrArg l (mul_one _).symm).trans ((map_rat_mul2 l (A i j) 1).trans (mul_comm _ _))
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ K.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ K.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · obtain ⟨μ, hμ⟩ := exists_trace_representative2 φ
    obtain ⟨ι, s, b, l', e⟩ := real_matrix_rational_decomposition μ
    rw [hμ, trace_transpose_mul_comm, e, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, trace_pairing_map, trace_transpose_mul_comm, hN μ (fun y hy => (hμ y).symm.trans (hφ y hy)) _ x hx, map_zero,
      Rat.cast_zero, smul_zero]

theorem shift_exists_from_inputs : ShiftExistsFromInputs := by
  intro hUpper hLower G g r d e _ _ h S Γ hc hconn X v₀
  have z : ∀ {R : Type} [Field R] (u : IsPowerProductForm g r R), pairingBilin R u u = 0 := fun u => sub_self _
  have hAnalytic := fun p hp => analytic_sub_and_deriv (f' := fun _ => realMatrix v₀) (X.ran p hp).1 fun _ _ => analyticOnNhd_const
  have hb := fun p hp => analytic_linear_map_comp ((2 : ℝ)⁻¹ • pairingBilin ℝ (realMatrix v₀)) (X.ran p hp).1
  have hs := fun p hp => analytic_sub_and_deriv (X.ran p hp).2.1 (hb p hp).1
  refine ⟨⟨X.toPeriodicAnalyticData, fun x => X.v x - realMatrix v₀, fun x => X.s₁ x - (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix v₀) (X.v x), X.s₂,
    fun γ => X.b γ + repMatrix ℚ (X.π γ) * v₀ - v₀, fun γ => X.c γ + (2 : ℚ)⁻¹ • scaledBoxBudget (X.b γ) (repMatrix ℚ (X.π γ) * v₀) -
      (2 : ℚ)⁻¹ • scaledBoxBudget v₀ (X.b γ + repMatrix ℚ (X.π γ) * v₀), ⟨fun γ => ?_, fun γ δ => ?_, fun γ δ => ?_⟩,
    fun p hp => ⟨(hAnalytic p hp).1, (hs p hp).1, (X.ran p hp).2.2.1,
      (X.ran p hp).2.2.2.1.sub (IsSymm.smul (pairing_transpose _ _) _), (X.ran p hp).2.2.2.2⟩, fun γ p hp => ?_,
    fun p hp w => ?_, fun β hβ => ?_⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ((X.spliceComm.hyPolar γ).add (IsSymm.smul (pairing_transpose _ _) _)).sub (IsSymm.smul (pairing_transpose _ _) _)
  · simp only [X.spliceComm.entriesBounded_mul, map_mul, cast_matrix_mul2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [← pairing_invariant (X.π γ) (X.b δ), ← pairing_invariant (X.π γ) v₀ (X.b δ + _)]
    simp only [X.spliceComm.entriesBounded_mul, X.spliceComm.computable_nat_mul, map_mul, cast_matrix_mul2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, pairing_eq_bilin,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
    module
  · obtain ⟨h1, h2, h3⟩ := X.law γ p hp
    refine ⟨?_, h2, ?_⟩
    · rw [h1, real_matrix_sub, real_matrix_add, real_matrix_cast_mul, Matrix.mul_sub]
      abel
    · rw [h1, h3, ← pairing_invariant (X.π γ) (realMatrix v₀) (X.v p.2.1)]
      simp only [real_matrix_sub, real_matrix_add, cast_smul4, realMatrix_heisenbergForm, real_matrix_cast_mul, Rat.cast_inv, Rat.cast_ofNat]
      simp only [Matrix.mul_sub, pairing_eq_bilin, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
      module
  · have h0 : ∀ w, hNoPrimeFactor ℝ (fun x => X.v x - realMatrix v₀) p.2.1 w = hNoPrimeFactor ℝ X.v p.2.1 w := fun w => by
      rw [(hAnalytic p hp).2]
      ext i j
      simp [hNoPrimeFactor]
    rw [h0, h0]
    refine ⟨(X.cr p hp w).1, ?_⟩
    rw [(X.cr p hp w).2, show hNoPrimeFactor ℝ (fun x => X.s₁ x - (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix v₀) (X.v x)) p.2.1 w = _ from (hs p hp).2 w,
      (hb p hp).2 _ rfl]
    simp only [pairing_eq_bilin, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · obtain ⟨C, hC⟩ := X.tagCoordMap β hβ
    obtain ⟨C', hC'⟩ := hLower g (fun u => X.pr (β u).2.1)
      (fun u hu => AnalyticAt.comp (f := β) (pr_analyticAt X.toPeriodicAnalyticData (hβ.mem u hu)) (hβ.hAnalytic2 u hu))
      fun u hu => (X.hAnalytic2 _ (hβ.mem u hu)).2
    let l : MatrixFamily g ℝ →ₗ[ℝ] ℝ := hRange5 (realMatrix v₀) ∘ₗ mulRightLinearMap _ ℝ (realMatrix v₀) ∘ₗ
      (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ))
    refine ⟨max C (2 * C + 2 * (C' * ∑ i, ∑ j, |l (single i j 1)|)), fun u hu => ⟨le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (one_le_half_plane_factor hu))), fun i j => ((hC u hu).2 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have h1 : ((realMatrix v₀)ᵀ * (hodgeMatrix (X.pr (β u).2.1) * realMatrix v₀)).trace ≤ (C' * ∑ i, ∑ j, |l (single i j 1)|) * ackermannBound2 u := by
      refine (linearFunctional_eq_sum_entries l (imagPartMatrix (X.pr (β u).2.1))).trans_le ?_
      rw [mul_right_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC' u hu).2 i j) (abs_nonneg _)
    have h2 := (trace_form_nonneg_definite (M := hodgeMatrix (X.pr (β u).2.1)) (hUpper g _ (X.hAnalytic2 _ (hβ.mem u hu)).2).2.1.2.2
      (X.v (β u).2.1 + realMatrix v₀)).1
    have h3 := (hC u hu).1
    simp only [hodge_trace_pairing_eq_trace, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub] at h2 h3 ⊢
    linarith

theorem rational_duality_from_inputs : RationalDualityFromInputs := by
  intro co mean coboundary_modulo_submodule_proof hExistsY2 hExistsKer G g r d e _ _ h S Γ hc hconn X
  refine ⟨fun μ hμ p hp q hq => ?_, fun μ hμ l => ?_⟩
  · let L : Γ → IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ := fun γ => hRange5 μ ∘ₗ mulLeftLinearMap _ ℚ (repMatrix ℚ (X.π γ))
    have hK : ∀ x, x ∈ ⨅ γ, LinearMap.ker (L γ) ↔ ∀ γ, hRange5 μ (repMatrix ℚ (X.π γ) * x) = 0 := fun x => Submodule.mem_iInf _
    obtain ⟨v₀, h0⟩ := coboundary_modulo_submodule_proof g r Γ X.π X.b (⨅ γ, LinearMap.ker (L γ)) (mean G d e h S Γ hc hconn g X.toPeriodicAnalyticData) X.spliceComm.entriesBounded_mul
      fun ν hν => by
        have h1 := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := ν) hν
        clear hν
        induction h1 using Submodule.span_induction with
        | mem ν hν =>
          obtain ⟨γ, rfl⟩ := hν
          refine Set.mem_of_eq_of_mem (funext fun δ => ?_)
            ((coordinateAlgebra X.π).sub_mem ((co g Γ X.π _ hμ).2.1 γ 1) ((coordinateAlgebra X.π).algebraMap_mem (hRange5 μ (X.b γ))))
          show hRange5 μ _ = hRange5 μ _ - hRange5 μ _
          rw [mul_one, X.spliceComm.entriesBounded_mul, map_add, add_sub_cancel_left]
          rfl
        | zero => exact (coordinateAlgebra X.π).zero_mem
        | add x y _ _ hx hy => exact (coordinateAlgebra X.π).add_mem hx hy
        | smul c x _ hx => exact (coordinateAlgebra X.π).smul_mem hx c
    obtain ⟨Y, t1, t2, hEstimate13⟩ := hExistsY2 G g r d e h S Γ hc hconn X v₀
    obtain ⟨y, -, hy⟩ := hExistsKer G g r d e h S Γ hc hconn Y (⨅ γ, LinearMap.ker (L γ)) (fun δ x hx => (hK _).2 fun γ => by
      rw [show Y.π = X.π from congrArg PeriodicAnalyticData.π t1, ← Matrix.mul_assoc, ← cast_matrix_mul2, ← map_mul]
      exact (hK _).1 hx _) fun γ => (hEstimate13 γ).1 ▸ h0 γ
    have h1 := Submodule.sub_mem _ (hy p hp) (hy q hq)
    rw [(t2 _).1, (t2 _).1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    refine map_mem_of_span ⊥ (hRange5 (realMatrix μ)) (fun x hx => (trace_cast μ x).trans (Rat.cast_eq_zero.2 ?_)) _ h1
    have := (hK _).1 hx 1
    rwa [map_one, cast_matrix_one2, Matrix.one_mul] at this
  · obtain ⟨p, hp⟩ := hconn.nonempty
    refine Set.mem_of_eq_of_mem (funext fun γ => ?_) ((coordinateAlgebra X.π).sub_mem ((coordinateAlgebra X.π).algebraMap_mem
      (l (hRange5 μ (X.v p.2.1)))) (mem_coordinateAlgebra X.π (l ∘ₗ (hRange5 μ ∘ₗ mulRightLinearMap _ ℝ (X.v p.2.1)).restrictScalars ℚ ∘ₗ ratToRealLinear2 _ _)))
    have h1 : hRange5 μ (X.v (act5 γ.1 p.2.1) - _) = 0 := hμ _ (hc.exists_stabilize_of_monotone γ.1 γ.2 p hp) p hp
    have h2 : realMatrix (repMatrix ℚ (X.π γ)) = repMatrix ℝ (X.π γ) := by
      ext i j
      simp [realMatrix, repMatrix]
    have h3 := (trace_cast _ _).symm.trans (trace_pairing_map l μ (X.b γ))
    rw [(X.law γ p hp).1, map_sub, map_add] at h1
    refine (Rat.cast_injective h3).trans ?_
    show l (hRange5 μ _) = l _ - l (hRange5 μ (realMatrix (repMatrix ℚ (X.π γ)) * X.v p.2.1))
    rw [← map_sub, h2]
    exact congrArg l (by linarith)

theorem difference_span_stable_from_inputs : DifferenceSpanStableFromInputs := by
  intro hBase hStep G g r d e _ _ h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ N := fun p hp q hq => Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  have hSpanInvariant : ∀ A : MatrixFamily g ℝ, (∀ p ∈ S, ∀ q ∈ S, A * (X.v p.2.1 - X.v q.2.1) ∈ N) → ∀ x ∈ N, A * x ∈ N := fun A hA x hx =>
    Submodule.span_le (p := N.comap (mulLeftLinearMap _ ℝ A)) |>.2 (by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hA p hp q hq) hx
  have hMaxEq := fun γ : Γ => hSpanInvariant (repMatrix ℝ (X.π γ)) fun p hp q hq => by
    have : X.v (act5 γ.1 p.2.1) - X.v (act5 γ.1 q.2.1) ∈ N := n1 _ (hc.exists_stabilize_of_monotone γ.1 γ.2 p hp) _ (hc.exists_stabilize_of_monotone γ.1 γ.2 q hq)
    rwa [(X.law γ p hp).1, (X.law γ q hq).1, add_sub_add_right_eq_sub, ← Matrix.mul_sub] at this
  have hSpec := (v_s_analytic_on X).1
  refine fun x hx => ⟨fun γ => hMaxEq γ x hx, fun p0 hp0 => hSpanInvariant _ (fun p hp q hq => mem_of_annihilators_vanish N _ fun l hl => ?_) x hx⟩
  rw [Matrix.mul_sub, map_sub, sub_eq_zero]
  refine hBase G d e h S Γ hc hconn.isPreconnected (fun p => (l ∘ₗ mulLeftLinearMap _ ℝ (imagPartMatrix (X.pr p0.2.1))) (X.v p.2.1))
    (fun p hp => analyticAt_linearFunctional_comp _ fun i j => hSpec i j p hp) (fun β hβ hS => ?_) p hp q hq
  have hu := hS.self_of_nhds
  have hd := fun i j => (analytic_comp_holomorphic hSpec hβ hu i j 0 rfl).differentiableAt
  have hz := matrixDeriv_mem_of_eventually_sub_mem N hd _ (hS.mono fun t ht => n1 _ ht _ hu)
  have h1 := monodromy_span_kills_invariant ((hStep G d e h S Γ hc hconn g X.toPeriodicAnalyticData).1 p0 hp0 _ hu) l fun γ =>
    (hl _ (hMaxEq γ _ (hz 1))).trans (hl _ (hz 1)).symm
  have h2 := hl _ (hz (I * 1))
  rw [(deriv_I_direction_relations X hβ hu 1).1, map_neg, neg_eq_zero] at h2
  rw [Matrix.sub_mul, map_sub, h2, sub_zero] at h1
  exact (fderiv_linearFunctional_comp _ hd 1).trans h1

theorem eval_degree_from_pair_bounds : evalDegreeFromPairBounds := by
  intro mean hMean coboundary_modulo_submodule_proof hExistsY2 hExistsKer d0 hGeometricEstimate G g r d e _ _ h S Γ hc hconn X
  have hj := hGeometricEstimate G g r d e h S Γ hc hconn X
  obtain ⟨d1, d2⟩ := d0 G g r d e h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ μ : IsPowerProductForm g r ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) ↔
      ∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0 := fun μ =>
    ⟨fun h p hp q hq => h _ (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩), fun h x hx =>
      Submodule.span_le (p := LinearMap.ker (hRange5 μ)) |>.2 (by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact h p hp q hq) hx⟩
  obtain ⟨B, hB⟩ := (hMean _ _).2 N fun μ hμ l => (n1 _).2 (d1 _ (d2 μ ((n1 μ).1 hμ) l))
  obtain ⟨indexEquiv, hEquivSpec⟩ := exists_rational_retraction (m := SymplecticIndex g) (n := Fin r)
  have hst : Stab X.π B := fun γ x hx => by
    have := ((hMean _ _).1 B _).1 (hB.ge ((hj _ (hB.le (real_matrix_mem_rational_span hx))).1 γ)) indexEquiv
    rwa [← real_matrix_cast_mul, hEquivSpec] at this
  obtain ⟨v₀, h0⟩ := coboundary_modulo_submodule_proof g r Γ X.π X.b B (mean G d e h S Γ hc hconn g X.toPeriodicAnalyticData) X.spliceComm.entriesBounded_mul fun ν hν => by
    obtain ⟨μ, hμ⟩ := exists_trace_representative2 ν
    have := d2 (realMatrix μ) ((n1 _).1 (hB ▸ map_mem_of_span ⊥ (hRange5 (realMatrix μ)) fun x hx =>
      (trace_cast μ x).trans (Rat.cast_eq_zero.2 ((hμ x).symm.trans (hν x hx))))) indexEquiv
    simpa only [hEquivSpec, hμ] using this
  obtain ⟨Y, t1, t2, hEstimate13⟩ := hExistsY2 G g r d e h S Γ hc hconn X v₀
  have hPiEq : Y.π = X.π := congrArg PeriodicAnalyticData.π t1
  have f670928 : Y.pr = X.pr := congrArg PeriodicAnalyticData.pr t1
  obtain ⟨y, hyMem, y2⟩ := hExistsKer G g r d e h S Γ hc hconn Y B (hPiEq ▸ hst) fun γ => (hEstimate13 γ).1 ▸ h0 γ
  refine ⟨v₀, Y, B, y, ⟨t1, t2, hEstimate13⟩, hPiEq ▸ hst, fun γ => (hEstimate13 γ).1 ▸ h0 γ, fun ν hν x hx => ?_, hyMem,
    fun p hp => ⟨y2 p hp, fun x hx => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := exists_trace_representative2 ν
    have h1 := (d0 G g r d e h S Γ hc hconn Y).1 μ (by simpa only [hμ] using hν)
    simp only [fun x => (t2 x).1, sub_sub_sub_cancel_right] at h1
    have h2 := (n1 _).2 h1 _ (hB ▸ real_matrix_mem_rational_span hx)
    rwa [trace_cast, Rat.cast_eq_zero, ← hμ] at h2
  · rw [hB] at hx ⊢
    exact f670928 ▸ (hj x hx).2 p hp

end MixedShimura2.AnalyticUniformization
