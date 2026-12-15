/- Reading edition
Develops closure of bounded and difference-of-log weights, approximates the threshold
weight divided by m by a difference weight, and shows pulled-back masses stay finite,
assembling the tower genus step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

variable {X X' : Type} {n : ℕ}

private lemma mass_mono (U : BranchedDomain X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass2 g ≤ U.mass2 g' := by
  unfold BranchedDomain.mass2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma bounded_weight_log_norm_sq {U : BranchedDomain X n} {f : X → ℂ} (hf : U.IsRegularFunction f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.IsLogSumOfSquares fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma bounded_weight_finset_sum2 (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.IsLogSumOfSquares (B i)) : U.IsLogSumOfSquares (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, hPull4, -⟩ := l.hData27 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hPull4 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma bounded_weight_nat_smul (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ} (h : U.IsLogSumOfSquares B)
    (k : ℕ) : U.IsLogSumOfSquares ((k : ℝ) • B) := by
  have := bounded_weight_finset_sum2 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma weight_difference_of_bounded_weight (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ} (h : U.IsLogSumOfSquares B) :
    U.IsDifferenceOfLogWeights B :=
  ⟨B, 0, h, (l.hData27 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma weight_difference_add (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ ψ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ)
    (hψ : U.IsDifferenceOfLogWeights ψ) : U.IsDifferenceOfLogWeights (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, hPull4, -⟩ := l.hData27 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', hPull4 _ _ hB hC, hPull4 _ _ hB' hC', by abel⟩

private lemma weight_difference_sub (l : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ ψ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ)
    (hψ : U.IsDifferenceOfLogWeights ψ) : U.IsDifferenceOfLogWeights (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, hPull4, -⟩ := l.hData27 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, hPull4 _ _ hB hC', hPull4 _ _ hB' hC, by abel⟩

private lemma mem_weight_span_of_weight_difference2 {U : BranchedDomain X n} {φ : X → ℝ} (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma weight_difference_of_bounded_weight_imp {n' : ℕ} {U : BranchedDomain X n} {U' : BranchedDomain X n'} (hBoundedImp : ∀ B, U.IsLogSumOfSquares B → U'.IsLogSumOfSquares B) {φ : X → ℝ}
    (h : U.IsDifferenceOfLogWeights φ) : U'.IsDifferenceOfLogWeights φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', hBoundedImp B hB, hBoundedImp B' hB', rfl⟩

private lemma bounded_weight_restrict {U U' : BranchedDomain X n} (hDomainSubset2 : U'.Ω ⊆ U.Ω) (hImp4 : ∀ f, U.IsRegularFunction f → U'.IsRegularFunction f)
    {B : X → ℝ} (h : U.IsLogSumOfSquares B) : U'.IsLogSumOfSquares B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => hImp4 _ (hW i), fun x hx => hpos x (hDomainSubset2 hx)⟩

private lemma exists_root_weight_approx (l : BoxEstimates) {d m : ℕ} (W : BranchedDomain X' n) (hW : W.IsFiniteCover)
    (z : X' → ComplexVec (d + 2)) (hz : ∀ x, Function.Injective (z x) ∧ z x 0 = 0 ∧ z x 1 = 1) (hm : 0 < m)
    (hr : HasRegularDifferenceRoots W z m) : ∃ θ' : X' → ℝ, W.IsDifferenceOfLogWeights θ' ∧ ∃ K : ℝ, ∀ x ∈ W.Ω,
      logSeparationSum z x / m ≤ θ' x ∧ θ' x ≤ logSeparationSum z x / m + K := by
  classical
  choose! r hRegular63 hPair12 using hr
  have hMPos : (0 : ℝ) < m := by exact_mod_cast hm
  have hRNonzero : ∀ i j, i ≠ j → ∀ x ∈ W.Ω, r i j x ≠ 0 := by
    intro i j hij x hx h0
    have h := hPair12 i j hij x hx
    rw [h0, zero_pow hm.ne'] at h
    exact hij ((hz x).1 (sub_eq_zero.1 h.symm))
  have hQ : ∀ i j, i ≠ j → ∀ x ∈ W.Ω,
      Real.log (‖r i j x‖ ^ 2) = Real.log (‖z x i - z x j‖ ^ 2) / m := by
    intro i j hij x hx
    have h : ‖z x i - z x j‖ ^ 2 = (‖r i j x‖ ^ 2) ^ m := by
      rw [← hPair12 i j hij x hx, norm_pow]
      ring
    rw [h, Real.log_pow (‖r i j x‖ ^ 2) m]
    field_simp
  set a : Fin (d + 1) → X' → ℂ := fun k => r k.succ 0 with ha
  have hAk : ∀ k, W.IsRegularFunction (a k) := fun k => hRegular63 _ _ (Fin.succ_ne_zero k)
  have hSumPowEq : ∀ x ∈ W.Ω, normSq2 (z x) = ∑ k, (‖a k x‖ ^ 2) ^ m := by
    intro x hx
    have hA : ∀ k : Fin (d + 1), ‖z x k.succ‖ ^ 2 = (‖a k x‖ ^ 2) ^ m := by
      intro k
      have h := hPair12 k.succ 0 (Fin.succ_ne_zero k) x hx
      rw [(hz x).2.1, sub_zero] at h
      rw [← h, norm_pow]
      ring
    unfold normSq2
    rw [Fin.sum_univ_succ, (hz x).2.1, norm_zero]
    simp [hA]
  have hMassPos : ∀ x ∈ W.Ω, 0 < ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x := by
    intro x hx
    have h0 : a 0 x ≠ 0 := hRNonzero _ _ (Fin.succ_ne_zero 0) x hx
    unfold ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization normSq2
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h0) 2)
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖a k x‖) (Finset.mem_univ 0))
  have hP : ∀ x ∈ W.Ω, energy z x / m ≤ Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) ∧
      Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) ≤ energy z x / m + Real.log (d + 1) := by
    intro x hx
    have hS := hMassPos x hx
    have hMassEq : ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x = ∑ k, ‖a k x‖ ^ 2 := rfl
    have hSqNonneg : ∀ k, 0 ≤ ‖a k x‖ ^ 2 := fun k => sq_nonneg _
    have hSqLeMass : ∀ k, ‖a k x‖ ^ 2 ≤ ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x := fun k => by
      rw [hMassEq]; exact Finset.single_le_sum (fun j _ => hSqNonneg j) (Finset.mem_univ k)
    have hEnergyEq : energy z x = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by rw [energy, hSumPowEq x hx]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hT : 0 < ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h0 : a 0 x ≠ 0 := hRNonzero _ _ (Fin.succ_ne_zero 0) x hx
      exact lt_of_lt_of_le (pow_pos (pow_pos (norm_pos_iff.2 h0) 2) m)
        (Finset.single_le_sum (fun k _ => pow_nonneg (hSqNonneg k) m) (Finset.mem_univ 0))
    have hSumLePow : ∑ k, (‖a k x‖ ^ 2) ^ m ≤ ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x ^ m := by
      rw [hm']
      calc ∑ k, (‖a k x‖ ^ 2) ^ (m' + 1) = ∑ k, (‖a k x‖ ^ 2) ^ m' * ‖a k x‖ ^ 2 := by
            simp only [pow_succ]
        _ ≤ ∑ k, ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x ^ m' * ‖a k x‖ ^ 2 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hSqNonneg k) (hSqLeMass k) m') (hSqNonneg k)
        _ = ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x ^ (m' + 1) := by rw [← Finset.mul_sum, ← hMassEq, pow_succ]
    have hPowDivLeSum : ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x ^ m / ((d : ℝ) + 1) ^ m' ≤ ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k => ‖a k x‖ ^ 2)
        (fun k _ => hSqNonneg k) m'
      rw [Finset.card_univ, Fintype.card_fin, ← hMassEq] at h
      rw [hm']
      push_cast at h
      exact h
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hL : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h1 : Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) ≤ m * Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hT hSumLePow
    have h2 : m * Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) - m' * Real.log ((d : ℝ) + 1) ≤
        Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by
      have h := Real.log_le_log (by positivity) hPowDivLeSum
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      exact h
    have hmm : (m' : ℝ) ≤ m := by rw [hm']; push_cast; linarith
    rw [hEnergyEq]
    constructor
    · rw [div_le_iff₀ hMPos]
      linarith
    · have h3 : m * Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) ≤
          Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1) := by nlinarith
      calc Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) = m * Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) / m := by
            field_simp
        _ ≤ (Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1)) / m := by gcongr
        _ = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) / m + Real.log ((d : ℝ) + 1) := by field_simp
  have hLogIndep : W.IsLogSumOfSquares fun x => Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) :=
    ⟨d + 1, a, hAk, fun x hx => ⟨hMassPos x hx, rfl⟩⟩
  refine ⟨fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) - Real.log (‖r i j x‖ ^ 2)), ?_,
    ∑ _i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase _i, Real.log ((d : ℝ) + 1), ?_⟩
  · refine ⟨∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, fun x => Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x),
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, fun x => Real.log (‖r i j x‖ ^ 2), ?_, ?_, ?_⟩
    · exact bounded_weight_finset_sum2 l hW _ fun i _ => bounded_weight_finset_sum2 l hW _ fun j _ => hLogIndep
    · exact bounded_weight_finset_sum2 l hW _ fun i _ => bounded_weight_finset_sum2 l hW _ fun j hj =>
        bounded_weight_log_norm_sq (hRegular63 i j (Finset.ne_of_mem_erase hj).symm) (hRNonzero i j (Finset.ne_of_mem_erase hj).symm)
    · funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
  · intro x hx
    dsimp only
    have hLogSumEq : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) - Real.log (‖r i j x‖ ^ 2))) = logSeparationSum z x / m +
        ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, (Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) - energy z x / m) := by
      rw [logSeparationSum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ i j (Finset.ne_of_mem_erase hj).symm x hx]
      ring
    rw [hLogSumEq]
    constructor
    · have h := Finset.sum_nonneg fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ.erase i) => sub_nonneg.2 (hP x hx).1
      linarith
    · have h := Finset.sum_le_sum fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ.erase i) => (by linarith [(hP x hx).2] :
          Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization a x) - energy z x / m ≤ Real.log ((d : ℝ) + 1))
      linarith

private lemma pullback_exp_mass_lt_top (l : BoxEstimates) {e : ℕ} {U V : BranchedDomain X n} {J : X → ℂ} {π : X' → X}
    (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V J) (hπ : U.IsCoveringOfDegree π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (hIntegralFinite : U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (hLower39 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).mass2 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, hCovSpec2, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, hPullSpec, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [hCovSpec2 _ hg]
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
          exact Real.exp_le_exp.2 (by linarith [hLower39 z hz])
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
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hIntegralFinite

theorem tower_genus_step : TowerGenusStep := by
  intro l c hAux hCoordFamily n d m e X X' _ _ U V J y κ π hU hy hκ hIntegralFinite hUV hπ hm hroots
  have hUs : U.IsFiniteCover := hU.1
  have hVs : V.IsFiniteCover := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, hDomainSubset2, -⟩ := hUV.2.2.1
    rw [hDomainSubset2]
    exact fun x hx => hx.1
  have hJProp : V.IsRegularFunction J := hUV.2.2.2.2.1
  have hJNonzero : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨-, -, hNonvanish, hcov⟩ := l.change (n + 1) X U V J hU hUV
  obtain ⟨hCover, -, hCovSpec, -, -⟩ := hcov X' π e hπ
  obtain ⟨hPullCover, -, -, -, hPullB, -, -, -, -, -⟩ := l.cover (n + 1) X X' U π e hUs hπ
  obtain ⟨hWs, -, -, hVPullSpec, -, -, -, -, -, -⟩ := l.cover (n + 1) X X' V π e hVs hCover
  obtain ⟨-, hThetaInt, hThetaSpec, -, -, -⟩ := hCoordFamily (n + 1) d X U y hUs hy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  obtain ⟨θ', hThetaPrime2, K, hLower39⟩ := exists_root_weight_approx l (U.pull π) hPullCover (y ∘ π)
    (fun x => hy.2.1 (π x)) hm hroots
  have hPullTheta : (V.pull π).IsDifferenceOfLogWeights θ' :=
    weight_difference_of_bounded_weight_imp (fun B hB => bounded_weight_restrict hWU hCovSpec hB) hThetaPrime2
  have hKappaPullDiff : (V.pull π).IsDifferenceOfLogWeights (κ ∘ π) := by
    obtain ⟨B, B', hB, hB', hBBPrime⟩ := hκ
    refine ⟨B ∘ π, B' ∘ π, bounded_weight_restrict hWU hCovSpec (hPullB B hB),
      bounded_weight_restrict hWU hCovSpec (hPullB B' hB'), ?_⟩
    rw [hBBPrime]
    rfl
  have hLogJPull : (V.pull π).IsLogSumOfSquares fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    bounded_weight_log_norm_sq (hVPullSpec J hJProp) fun z hz => hJNonzero _ hz
  have hCombinedDiff : (V.pull π).IsDifferenceOfLogWeights fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z :=
    weight_difference_sub l hWs (weight_difference_sub l hWs hKappaPullDiff (weight_difference_of_bounded_weight l hWs hLogJPull)) hPullTheta
  have hCombinedCont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (V.pull π).Ω :=
    ((l.hData27 (n + 1) X' (V.pull π) hWs).2.2.2.2.2.2.2.2 _ (mem_weight_span_of_weight_difference2 hCombinedDiff)).1
  have hTransfer := pullback_exp_mass_lt_top l hU hUV hπ (hIntegralFinite (1 / m) (by positivity)) (θ' := θ')
    (fun z hz => by
      have h : logSeparationSum y (π z) / m ≤ θ' z := (hLower39 z hz).1
      calc 1 / (m : ℝ) * logSeparationSum y (π z) = logSeparationSum y (π z) / m := by ring
        _ ≤ θ' z := h) hCombinedCont
  have hVKappa : V.IsAdmissibleFunction κ := hNonvanish κ (mem_weight_span_of_weight_difference2 hκ)
  have hThetaNonvanish : V.IsAdmissibleFunction (logSeparationSum y) := hNonvanish _ (mem_weight_span_of_weight_difference2 hThetaInt)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 X' (V.pull π) hWs,
    ((hAux n X V hVs).1 κ hVKappa).1, ((hAux n X V hVs).1 _ hThetaNonvanish).1,
    c.levelEstimate n X' (V.pull π) _ hWs hCombinedCont hTransfer] with L hBaseProps hPullProps hThresholdDegree hLogDegree2 hLocAux
  obtain ⟨hLocFst, hLocSnd, -, -, -, hNonvanishPull, -, -⟩ := hBaseProps
  obtain ⟨hCs, -, -, hJoinedAux, hJoinedSpec, -, -, -⟩ := hPullProps
  have hC : (V.pull π).joinedRays L = (V.joinedRays L).pull π := rfl
  have hJoinedCover : (V.joinedRays L).IsCoveringOfDegree π e := ⟨fun x hx => hCover.1 x hx.1, fun x hx => hCover.2 x hx.1⟩
  obtain ⟨-, hDegreeAux2, -, -, -, hJoinedPullNonvanish, -, -, -, -⟩ := l.cover 1 X X' (V.joinedRays L) π e hLocFst hJoinedCover
  obtain ⟨-, -, -, -, hJoinedDegree⟩ := l.degree X (V.joinedRays L) hLocFst
  obtain ⟨-, hDegreeAux, hCSpec, -, hDegreeSpec⟩ := l.degree X' ((V.pull π).joinedRays L) hCs
  obtain ⟨-, -, -, -, -, -, hCPullProp, -, -⟩ := l.hData27 1 X' ((V.pull π).joinedRays L) hCs
  set C := (V.pull π).joinedRays L with hCEq
  have hKappaPullNonvanish : C.IsAdmissibleFunction (κ ∘ π) := by rw [hC]; exact hJoinedPullNonvanish κ (hNonvanishPull κ hVKappa)
  have hThetaPullNonvanish : C.IsAdmissibleFunction (logSeparationSum y ∘ π) := by rw [hC]; exact hJoinedPullNonvanish _ (hNonvanishPull _ hThetaNonvanish)
  have hCTheta : C.IsDifferenceOfLogWeights θ' := weight_difference_of_bounded_weight_imp hJoinedSpec hPullTheta
  have hJC : C.IsLogSumOfSquares fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := hJoinedSpec _ hLogJPull
  have hSumDiff : C.IsDifferenceOfLogWeights fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    weight_difference_add l hCs (weight_difference_sub l hCs (weight_difference_of_bounded_weight_imp hJoinedSpec hKappaPullDiff)
      (weight_difference_of_bounded_weight l hCs hJC)) (weight_difference_of_bounded_weight l hCs (bounded_weight_nat_smul l hCs hCPullProp n))
  have hKappaDegree : C.degree3 (κ ∘ π) = e * V.genericLineDegree κ := by
    rw [hC, (hJoinedDegree κ (hNonvanishPull κ hVKappa)).2.2.2 X' π e hJoinedCover, hThresholdDegree]
  have hThetaDegree : C.degree3 (logSeparationSum y ∘ π) = e * V.genericLineDegree (logSeparationSum y) := by
    rw [hC, (hJoinedDegree _ (hNonvanishPull _ hThetaNonvanish)).2.2.2 X' π e hJoinedCover, hLogDegree2]
  have hLogJDegree : C.degree3 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    hCSpec (J ∘ π) (hJoinedAux _ (hVPullSpec J hJProp)) fun z hz => hJNonzero _ hz.1
  have hAlphaDegree : C.degree3 C.α = e * V.indexWeight := by
    rw [hDegreeAux, hC, hDegreeAux2, hLocSnd]
    push_cast
    ring
  have hJt : C.IsAdmissibleFunction fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := mem_weight_span_of_weight_difference2 (weight_difference_of_bounded_weight l hCs hJC)
  have hαt : C.IsAdmissibleFunction ((n : ℝ) • C.α) :=
    mem_weight_span_of_weight_difference2 (weight_difference_of_bounded_weight l hCs (bounded_weight_nat_smul l hCs hCPullProp n))
  have hCombinedDegree : C.degree3 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.genericLineDegree κ + e * n * V.indexWeight := by
    have h1 := ((hDegreeSpec _ (Submodule.sub_mem _ hKappaPullNonvanish hJt)).2.2.1 _ hJt).1
    have h2 := ((hDegreeSpec _ (Submodule.sub_mem _ hKappaPullNonvanish hJt)).2.2.1 _ hαt).1
    have h3 := (hDegreeSpec _ (mem_weight_span_of_weight_difference2 (weight_difference_of_bounded_weight l hCs hCPullProp))).2.1 n
    rw [sub_add_cancel, hKappaDegree, hLogJDegree] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, hAlphaDegree]
    linarith
  have hThetaLe : C.Le θ' ((1 / (m : ℝ)) • (logSeparationSum y ∘ π)) := ⟨K, fun z hz => by
    have h : θ' z ≤ logSeparationSum y (π z) / m + K := (hLower39 z (hWU hz.1)).2
    calc θ' z ≤ logSeparationSum y (π z) / m + K := h
      _ = ((1 / (m : ℝ)) • (logSeparationSum y ∘ π)) z + K := by simp [div_eq_inv_mul]⟩
  have hDegTheta : C.degree3 θ' ≤ e * V.genericLineDegree (logSeparationSum y) / m := by
    have h1 := ((hDegreeSpec _ (mem_weight_span_of_weight_difference2 hCTheta)).2.2.1 _ (Submodule.smul_mem _ (1 / (m : ℝ)) hThetaPullNonvanish)).2 hThetaLe
    rw [(hDegreeSpec _ hThetaPullNonvanish).2.1, hThetaDegree] at h1
    calc C.degree3 θ' ≤ 1 / (m : ℝ) * (e * V.genericLineDegree (logSeparationSum y)) := h1
      _ = e * V.genericLineDegree (logSeparationSum y) / m := by ring
  have hThetaNonneg10 : C.Le 0 θ' := by
    obtain ⟨K₀, hK₀⟩ := hThetaSpec
    refine ⟨K₀ / m, fun z hz => ?_⟩
    have h1 : logSeparationSum y (π z) / m ≤ θ' z := (hLower39 z (hWU hz.1)).1
    have h2 : 0 ≤ (logSeparationSum y (π z) + K₀) / m := div_nonneg (hK₀ _ (hVU hz.1)) (Nat.cast_nonneg m)
    rw [add_div] at h2
    show (0 : ℝ) ≤ θ' z + K₀ / m
    linarith
  have hIntegralFinite2 : C.mass2 (fun z => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) z - 1 * θ' z))) < ⊤ := by
    convert hLocAux using 4 with z
    ring_nf
  have hadj := c.adjunction X' C _ θ' 1 hCs hSumDiff hCTheta hThetaNonneg10 zero_le_one hIntegralFinite2
  rw [hCombinedDegree] at hadj
  have key : (e : ℝ) * (n * V.indexWeight + (V.genericLineDegree κ - 2 * V.genericLineDegree (logSeparationSum y) / m)) =
      e * V.genericLineDegree κ + e * n * V.indexWeight - 2 * (e * V.genericLineDegree (logSeparationSum y) / m) := by ring
  rw [key]
  linarith

end ArithmeticCore.MilnorWood2.Normalization2
