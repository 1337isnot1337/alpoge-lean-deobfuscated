/- Reading edition
Develops closure lemmas for bounded functions and their differences, finiteness of
pulled-back masses and of root sets along generic lines, and combines them into a tower
genus step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Core
open Hyperbolic2 (ComplexVec normSq2)

variable {X X' : Type} {n : ℕ}

private lemma mass_mono (U : BranchedDomain X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass2 g ≤ U.mass2 g' := by
  unfold BranchedDomain.mass2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma bounded_log_normSq {U : BranchedDomain X n} {f : X → ℂ} (hf : U.IsRegularFunction f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.IsLogSumOfSquares fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma bounded_finset_sum3 (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.IsLogSumOfSquares (B i)) : U.IsLogSumOfSquares (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, hAddRelation, -⟩ := l.hData27 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hAddRelation _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma bounded_independent_derivations_nat_smul (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ} (h : U.IsLogSumOfSquares B)
    (k : ℕ) : U.IsLogSumOfSquares ((k : ℝ) • B) := by
  have := bounded_finset_sum3 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma difference_of_bounded (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ} (h : U.IsLogSumOfSquares B) :
    U.IsDifferenceOfLogWeights B :=
  ⟨B, 0, h, (l.hData27 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma difference_add (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ ψ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ)
    (hψ : U.IsDifferenceOfLogWeights ψ) : U.IsDifferenceOfLogWeights (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, hAddRelation, -⟩ := l.hData27 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', hAddRelation _ _ hB hC, hAddRelation _ _ hB' hC', by abel⟩

private lemma difference_sub (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ ψ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ)
    (hψ : U.IsDifferenceOfLogWeights ψ) : U.IsDifferenceOfLogWeights (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, hAddRelation, -⟩ := l.hData27 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, hAddRelation _ _ hB hC', hAddRelation _ _ hB' hC, by abel⟩

private lemma nonvanishing_near_cusp_of_difference {U : BranchedDomain X n} {φ : X → ℝ} (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma difference_mono_cover {n' : ℕ} {U : BranchedDomain X n} {U' : BranchedDomain X n'} (hBoundedImp : ∀ B, U.IsLogSumOfSquares B → U'.IsLogSumOfSquares B) {φ : X → ℝ}
    (h : U.IsDifferenceOfLogWeights φ) : U'.IsDifferenceOfLogWeights φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', hBoundedImp B hB, hBoundedImp B' hB', rfl⟩

private lemma bounded_restrict {U U' : BranchedDomain X n} (hPos22 : U'.Ω ⊆ U.Ω) (hImp4 : ∀ f, U.IsRegularFunction f → U'.IsRegularFunction f)
    {B : X → ℝ} (h : U.IsLogSumOfSquares B) : U'.IsLogSumOfSquares B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => hImp4 _ (hW i), fun x hx => hpos x (hPos22 hx)⟩


private lemma pull_mass_finite (l : BoxEstimates) {e : ℕ} {U V : BranchedDomain X n} {J : X → ℂ} {π : X' → X}
    (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V J) (hπ : U.IsCoveringOfDegree π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (hIntegrable33 : U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (hThetaCondition : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).mass2 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, hCovSpec, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, hPullSpec, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [hCovSpec _ hg]
  calc (U.pull π).mass2 (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).mass2 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine mass_mono _ fun z hz => ?_
        by_cases hIndexJ : J (π z) = 0
        · simp [hIndexJ]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 hIndexJ) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [hThetaCondition z hz])
    _ = U.mass2 (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := hPullSpec _
    _ ≤ U.mass2 (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine mass_mono _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold BranchedDomain.mass2
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hIntegrable33


private lemma finite_roots_one_var {D : MvPolynomial (Fin 1) ℂ} (hD : D ≠ 0) :
    {t : ℂ | MvPolynomial.eval (fun _ => t) D = 0}.Finite := by
  set D' : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) D with hD'
  have hcomp : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Subsingleton.elim i 0]
  have hinv : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) D' = D := by
    rw [hD', ← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
  have hDNe : D' ≠ 0 := by
    intro h0
    apply hD
    rw [← hinv, h0, map_zero]
  refine (Polynomial.finite_setOfPred_isRoot hDNe).subset fun t ht => ?_
  have heval : Polynomial.eval t D' = MvPolynomial.eval (fun _ => t) D := by
    rw [hD', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    simp
  show Polynomial.IsRoot D' t
  rw [Polynomial.IsRoot.def, heval]
  exact ht

private lemma exists_poly_vanishing_on_zeros (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsConnectedFiniteCover) {h : X → ℂ}
    (hh : U.IsRegularFunction h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ x ∈ U.Ω, h x = 0 → MvPolynomial.eval (U.p x) Q = 0 := by
  obtain ⟨-, -, -, hnorm, -⟩ := l.hData27 n X U hU.1
  obtain ⟨a, P, hP⟩ := hnorm h hh
  have hQ : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → MvPolynomial.eval ξ (P.coeff 0) =
      ∏ i ∈ (hU.1.2.2.2 ξ).toFinset, (0 - MvPolynomial.eval ξ U.Δ ^ a * h i) := by
    intro ξ hξ
    rw [← Polynomial.eval₂_at_zero, hP ξ hξ 0, finprod_mem_eq_finite_toFinset_prod _ (hU.1.2.2.2 ξ)]
  refine ⟨P.coeff 0, fun hQNeZero20 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, hHarmonic4, -⟩ := l.hAddition3 n X U hU.1
    have hPreconn := (hHarmonic4 hU.2.isPreconnected h hh.1 h0).2
    obtain ⟨x₀, hx₀, -⟩ := h0
    have hopen : IsOpen {ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
    have hpos := hopen.measure_pos volume ⟨U.p x₀, hU.1.2.1 x₀ hx₀⟩
    obtain ⟨ξ, hξ, hXiNotImage⟩ : ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ξ ∉ U.p '' {x ∈ U.Ω | h x = 0} := by
      by_contra hc
      refine hpos.ne' (measure_mono_null (fun ξ hξ => ?_) hPreconn)
      by_contra hXiNotImage
      exact hc ⟨ξ, hξ, hXiNotImage⟩
    have h1 := hQ ξ hξ
    rw [hQNeZero20, map_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    rw [Set.Finite.mem_toFinset] at hx
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hx0
    rcases hx0 with hx0 | hx0
    · exact pow_ne_zero a hξ hx0
    · exact hXiNotImage ⟨x, ⟨hx.1, hx0⟩, hx.2⟩
  · have hξ := hU.1.2.1 x hx
    rw [hQ _ hξ]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hx, rfl⟩) ?_
    rw [hx0, mul_zero, sub_zero]

private lemma exists_nonzero_after_auto (l : BoxEstimates) {U V : BranchedDomain X n} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hUV : U.IsLeadingScaledAuto V J) {h : X → ℂ} (hh : U.IsRegularFunction h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ V.Ω, h x ≠ 0 := by
  obtain ⟨-, ⟨v, hvMem⟩, ⟨g, hg, hgEq, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, hHarmonic4, -⟩ := l.hAddition3 n X U hU.1
  have hEqOn := (hHarmonic4 hU.2.isPreconnected h hh.1 h0).1
  rw [hgEq] at hvMem ⊢
  obtain ⟨W, hWOpen, hWEq⟩ := continuousOn_iff'.1 (hcont g hg.1) {0}ᶜ isOpen_compl_singleton
  have hvMemInter : v ∈ W ∩ U.Ω := by
    rw [← hWEq]
    exact ⟨hvMem.2, hvMem.1⟩
  obtain ⟨x, hxW, hxU, hx⟩ := mem_closure_iff.1 (hEqOn hvMem.1) W hWOpen hvMemInter.1
  have hxg : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := by
    rw [hWEq]
    exact ⟨hxW, hxU⟩
  exact ⟨x, ⟨hxU, hxg.1⟩, hx⟩

private lemma eventually_line_roots_finite (l : BoxEstimates) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ L in genericFlagFilter n, {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}.Finite := by
  let E : BranchedDomain (ComplexVec (n + 1)) (n + 1) := ⟨∅, id, Q⟩
  have hE : E.IsFiniteCover := ⟨hQ, fun x hx => hx.elim, IsCoveringMapOn.of_isEmpty _ _,
    fun ξ => Set.finite_empty.subset inter_subset_left⟩
  filter_upwards [(l.line n).2.2.2.2.2 _ E hE] with L hL
  refine (finite_roots_one_var hL.1.1).subset fun t ht => ?_
  show MvPolynomial.eval (fun _ => t) (MvPolynomial.aeval
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q) = 0
  have key := MvPolynomial.aeval_bind₁ (fun _ : Fin 1 => t)
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q
  rw [← MvPolynomial.aeval_eq_bind₁] at key
  erw [key]
  show MvPolynomial.eval (fun i => (MvPolynomial.aeval (fun _ : Fin 1 => t))
    (MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0)) Q = 0
  have ht' : MvPolynomial.eval (L.1 + t • L.2) Q = 0 := ht
  convert ht' using 3
  funext i
  simp [mul_comm]

theorem tower_genus_step : TowerGenusStep := by
  intro l c E hPowLeLam al hAux2 n X _ A U V J κ θ hU hκ hθ hRam hIntegrable33 hUV η hη
  have hUs : U.IsFiniteCover := hU.1
  have hVs : V.IsFiniteCover := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, hPos22, -⟩ := hUV.2.2.1
    rw [hPos22]
    exact fun x hx => hx.1
  have hJProp : V.IsRegularFunction J := hUV.2.2.2.2.1
  have hJNe : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨hV, -, hNonvanish, hcov⟩ := l.change (n + 1) X U V J hU hUV
  have hUp : ∀ i, U.IsRegularFunction fun x => U.p x i := fun i => by
    simpa using (l.hData27 (n + 1) X U hUs).1 (MvPolynomial.X i)
  obtain ⟨m, hm, hmBound⟩ : ∃ m : ℝ, 0 < m ∧ 2 * V.genericLineDegree θ / m ≤ η := by
    refine ⟨2 * |V.genericLineDegree θ| / η + 1, add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos, ?_⟩
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos)]
    have h1 : 2 * |V.genericLineDegree θ| / η * η = 2 * |V.genericLineDegree θ| := div_mul_cancel₀ _ hη.ne'
    nlinarith [le_abs_self (V.genericLineDegree θ)]
  obtain ⟨h, hhProperty, hFormHeight, hEvalEventually⟩ := hRam
  obtain ⟨Q, hQNeZero20, hQ⟩ := exists_poly_vanishing_on_zeros l hV (hUV.2.2.2.1 h hhProperty)
    (exists_nonzero_after_auto l hU hUV hhProperty hFormHeight)
  filter_upwards [hEvalEventually m] with j hj
  obtain ⟨-, hProjSpec, -⟩ := hPowLeLam X A j
  set π := A.proj j
  set e := (A.N j).index
  have hπ : U.IsCoveringOfDegree π e := hProjSpec (n + 1) U
  obtain ⟨hCovFirst, -, hCovThird, -, -⟩ := hcov (A.recursiveStep j) π e hπ
  obtain ⟨hUsCover, -, -, hPullU, hCoverFifth, -, -, -, -, -⟩ := l.cover (n + 1) X (A.recursiveStep j) U π e hUs hπ
  obtain ⟨hWs, -, -, hWsSpec, -, -, -, -, -, -⟩ := l.cover (n + 1) X (A.recursiveStep j) V π e hVs hCovFirst
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  have hPullWeights : ∀ φ, U.IsDifferenceOfLogWeights φ → (V.pull π).IsDifferenceOfLogWeights (φ ∘ π) := by
    intro φ hφ
    obtain ⟨B, B', hB, hB', hPhiDecomp2⟩ := hφ
    refine ⟨B ∘ π, B' ∘ π, bounded_restrict hWU hCovThird (hCoverFifth B hB),
      bounded_restrict hWU hCovThird (hCoverFifth B' hB'), ?_⟩
    rw [hPhiDecomp2]
    rfl
  have hKappaPull : (V.pull π).IsDifferenceOfLogWeights (κ ∘ π) := hPullWeights κ hκ
  have hThetaPull : (V.pull π).IsDifferenceOfLogWeights (θ ∘ π) := hPullWeights θ hθ
  have hLogJPull : (V.pull π).IsLogSumOfSquares fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    bounded_log_normSq (hWsSpec J hJProp) fun z hz => hJNe _ hz
  have hDiffNonvanish : (V.pull π).IsAdmissibleFunction fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m := by
    have h1 := nonvanishing_near_cusp_of_difference (difference_sub l hWs hKappaPull (difference_of_bounded l hWs hLogJPull))
    have h2 := Submodule.smul_mem _ (1 / m) (nonvanishing_near_cusp_of_difference hThetaPull)
    have heq : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) =
        (κ ∘ π - fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) - (1 / m) • (θ ∘ π) := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have hContOn : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) (V.pull π).Ω :=
    ((l.hData27 (n + 1) _ (V.pull π) hWs).2.2.2.2.2.2.2.2 _ hDiffNonvanish).1
  have hPullBound := pull_mass_finite l hU hUV hπ (hIntegrable33 (1 / m) (one_div_pos.2 hm))
    (θ' := fun z => θ (π z) / m) (fun z _ => (one_div_mul_eq_div m (θ (π z))).le) hContOn
  have hKappaNonvan : V.IsAdmissibleFunction κ := hNonvanish κ (nonvanishing_near_cusp_of_difference hκ)
  have hThetaNonvan : V.IsAdmissibleFunction θ := hNonvanish θ (nonvanishing_near_cusp_of_difference hθ)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 _ (V.pull π) hWs,
    ((E.closing_estimate n X V hVs).1 κ hKappaNonvan).1, ((E.closing_estimate n X V hVs).1 θ hThetaNonvan).1,
    c.levelEstimate n _ (V.pull π) _ hWs hContOn hPullBound, eventually_line_roots_finite l hQNeZero20]
    with L hPullData2 hCurveData5 hThetaEq19 hLogEq12 hIntegralEq9 hRankMul2
  obtain ⟨hLocFst, hLocSnd, -, -, -, hNonvanishPull, -, -⟩ := hPullData2
  obtain ⟨hCs, -, -, hJoinedAux, hJoinedSpec, -, -, -⟩ := hCurveData5
  have hC : (V.pull π).joinedRays L = (V.joinedRays L).pull π := rfl
  have hJoinedCover : (V.joinedRays L).IsCoveringOfDegree π e := ⟨fun x hx => hCovFirst.1 x hx.1, fun x hx => hCovFirst.2 x hx.1⟩
  obtain ⟨-, hRaysSpec, -, -, -, hRaysNonvan, -, -, -, -⟩ := l.cover 1 X _ (V.joinedRays L) π e hLocFst hJoinedCover
  obtain ⟨-, -, -, -, hJoinedDegree⟩ := l.degree X (V.joinedRays L) hLocFst
  obtain ⟨-, hDegFirst, hDegSecond, -, hDegLast⟩ := l.degree _ ((V.pull π).joinedRays L) hCs
  obtain ⟨-, -, -, -, -, -, hRegFn, -, -⟩ := l.hData27 1 _ ((V.pull π).joinedRays L) hCs
  set C := (V.pull π).joinedRays L
  have hKappaPullNonvanish : C.IsAdmissibleFunction (κ ∘ π) := by rw [hC]; exact hRaysNonvan κ (hNonvanishPull κ hKappaNonvan)
  have hThetaNonvanC : C.IsAdmissibleFunction (θ ∘ π) := by rw [hC]; exact hRaysNonvan θ (hNonvanishPull θ hThetaNonvan)
  have hJC : C.IsLogSumOfSquares fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := hJoinedSpec _ hLogJPull
  have hSumDiff : C.IsDifferenceOfLogWeights fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    difference_add l hCs (difference_sub l hCs (difference_mono_cover hJoinedSpec hKappaPull)
      (difference_of_bounded l hCs hJC)) (difference_of_bounded l hCs (bounded_independent_derivations_nat_smul l hCs hRegFn n))
  have hDegKappa : C.degree3 (κ ∘ π) = e * V.genericLineDegree κ := by
    rw [hC, (hJoinedDegree κ (hNonvanishPull κ hKappaNonvan)).2.2.2 _ π e hJoinedCover, hThetaEq19]
  have hDegTheta : C.degree3 (θ ∘ π) = e * V.genericLineDegree θ := by
    rw [hC, (hJoinedDegree θ (hNonvanishPull θ hThetaNonvan)).2.2.2 _ π e hJoinedCover, hLogEq12]
  have hLogJDegree : C.degree3 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    hDegSecond (J ∘ π) (hJoinedAux _ (hWsSpec J hJProp)) fun z hz => hJNe _ hz.1
  have hAlphaDegree : C.degree3 C.α = e * V.indexWeight := by
    rw [hDegFirst, hC, hRaysSpec, hLocSnd]
    push_cast
    ring
  have hJt : C.IsAdmissibleFunction fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := nonvanishing_near_cusp_of_difference (difference_of_bounded l hCs hJC)
  have hαt : C.IsAdmissibleFunction ((n : ℝ) • C.α) :=
    nonvanishing_near_cusp_of_difference (difference_of_bounded l hCs (bounded_independent_derivations_nat_smul l hCs hRegFn n))
  have hCombinedDegree : C.degree3 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.genericLineDegree κ + e * n * V.indexWeight := by
    have h1 := ((hDegLast _ (Submodule.sub_mem _ hKappaPullNonvanish hJt)).2.2.1 _ hJt).1
    have h2 := ((hDegLast _ (Submodule.sub_mem _ hKappaPullNonvanish hJt)).2.2.1 _ hαt).1
    have h3 := (hDegLast _ (nonvanishing_near_cusp_of_difference (difference_of_bounded l hCs hRegFn))).2.1 n
    rw [sub_add_cancel, hDegKappa, hLogJDegree] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, hAlphaDegree]
    linarith
  have hAdaptedBound : ∀ σ a, C.IsMeromorphicPuncturedDisk σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) → HasLogGrowth σ (θ ∘ π) a →
      a = 0 ∨ a ≤ -m := by
    intro σ a hσ hNotConst hWeightCond
    have hAdaptedPull : (U.pull π).IsMeromorphicPuncturedDisk σ := by
      refine ⟨hσ.1.mono fun s hs => ⟨hs.1, hWU hs.2.1⟩, fun i => ?_⟩
      have hCoordPull : C.IsRegularFunction fun z => U.p (π z) i := hJoinedAux _ (hCovThird _ (hPullU _ (hUp i)))
      exact ((al 1 _ C hCs).1 σ hσ).1 _ hCoordPull
    refine hj σ a hAdaptedPull ?_ hWeightCond
    by_contra hc
    rw [Filter.not_frequently] at hc
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        C.p (σ s) 0 ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0} := by
      filter_upwards [hc, hσ.1] with s hs hs'
      have hz := hs'.2
      have h0 := hQ (π (σ s)) hz.1 (not_not.1 hs)
      have hp : V.p (π (σ s)) = L.1 + C.p (σ s) 0 • L.2 := hz.2
      rw [hp] at h0
      exact h0
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        ∀ t ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}, C.p (σ s) 0 ≠ t :=
      (Filter.eventually_all_finite hRankMul2).2 fun t _ =>
        (hNotConst fun _ => t).mono fun s hs ht => hs (funext fun _ => ht)
    obtain ⟨s, hs1, hsSpec⟩ := (h1.and h2).exists
    exact hsSpec _ hs1 rfl
  have hIntegralFinite : C.mass2 (fun x => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) x - (θ ∘ π) x / m))) < ⊤ := by
    convert hIntegralEq9 using 4 with z
    simp only [Function.comp_apply]
    ring_nf
  have hadj := hAux2 _ C _ (θ ∘ π) m hCs hSumDiff hThetaNonvanC hm hAdaptedBound hIntegralFinite
  rw [hCombinedDegree, hDegTheta] at hadj
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hScaledLe : (e : ℝ) * (2 * V.genericLineDegree θ / m) ≤ e * η := mul_le_mul_of_nonneg_left hmBound he
  have hsplit : 2 * (e * V.genericLineDegree θ) / m = (e : ℝ) * (2 * V.genericLineDegree θ / m) := by ring
  rw [hsplit] at hadj
  nlinarith

end ArithmeticCore.MilnorWood2.Core
