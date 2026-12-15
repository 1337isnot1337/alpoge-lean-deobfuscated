/- Reading edition
Combines local envelope estimates with vanishing approximation errors to bound a finite
prime-weighted sum of shifted chain costs by transport entropy plus an arbitrary positive
error.
-/

module

public import P.Auxiliary.S.ShiftedChainsAndLocalEnvelopes
public import P.Auxiliary.T.TransportEntropyPolytope

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalEnvelopeEstimates
open SubmoduleModel SubmoduleModel.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def rankStructure (x : ρ → PartitionPath CoordSlot) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : Scheme2 CoordSlot ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).scale_transfer_props ξ) fun _ => PartitionPath.topPath, importedMixedShimuraHeightsProof n b ξ ϑ⟩

def expNNReal (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem expNNReal_ne_zero (t : ℝ) : expNNReal t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : Full2} {x : ρ → PartitionPath CoordSlot} (hx : ∀ j, (x j).IsAdapted2) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : ColumnChain (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (hComparisonStep : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem scaledScheme_isStandard (t : ℝ) : (rankStructure x b v (Real.exp t) ϑ).IsStandard PartitionPath.IsAdapted2 := by
  refine ⟨?_, fromCols_one_has_basis_columns v⟩
  rintro (j | i)
  · exact finite_support_chain_closure.scale (hx j) (Real.exp_pos t)
  · exact finite_support_chain_closure.zero

omit [Fintype ρ] in
include hx in
theorem scaledScheme_filtrations_eq (t : ℝ) :
    (fun i => Z.F ((rankStructure x b v (Real.exp t) ϑ).x i)) = scaledExtendedFiltrations n (fun j => Z.F (x j)) (expNNReal t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.scale_eq_smul finite_support_chain_closure Z.model (hx j) (expNNReal_ne_zero t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)

def shiftedChainCost (D : Z.Local2 ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.placeEmbedding.transferMap (S (i + 1)))
    (D.R.T.joinShiftedUnit ϑ (D.placeEmbedding.transferMap (S i) ⊔ mapVector (fun j => v j i) D.R.T.o))

def localApproxError (D : Z.Local2 ℓ) (x : ρ → PartitionPath CoordSlot) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.truncatedScaledSub (x j) (b j) t) (D.R.T.joinShiftedUnit φ (D.R.upperRay (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_localApproxError_zero (φ : ℝ) : Tendsto (localApproxError D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.truncatedScaledSub (x j) (b j) t) (D.R.T.joinShiftedUnit φ (D.R.upperRay (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (Closed2.closedInf_antitone_tendsto (fun t => (D.R.T.C Unit).inf_mem base_pow_mem_closed (D.R.T.tensorPow_mem _ _
      (D.R.T.baseLe _ (D.R.U_mem_lattice (finite_support_chain_closure.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitone_ray_approx finite_support_chain_closure (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem tendsto_shiftedChainCost : Tendsto (shiftedChainCost D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.placeEmbedding.transferMap (S (i + 1)))
    (D.placeEmbedding.transferMap (S i) ⊔ mapVector (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (Closed2.tendsto_rel_joinShiftedUnit (D.placeEmbedding.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.placeEmbedding.pure (S i)).1.1 (mapVector_mem _ base_pow_mem_closed))).congr fun φ => ?_
  rw [Closed2.joinShiftedUnit, sup_comm]
  exact D.R.T.toMeasuredSystem.rel_sup_eq_right_of_le le_sup_right _

include hx h in
theorem rel_inf_unit_low_le_localApproxError (hComparisonStep : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((span_bounded_elements_eq_top (rankStructure x b v (Real.exp t) ϑ).v fun i => D.R.T.scale2 (-(rankStructure x b v (Real.exp t) ϑ).β i)
        (D.R.U ((rankStructure x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.placeEmbedding.transferMap (S 0)) (fun i : Fin n => mapVector (fun j => v j i) D.R.T.o) ϑ) ≤ localApproxError D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.scale2 (ϑ * ((i : ℕ) + 1)) (mapVector (fun j => v j i) D.R.T.o) with hY
  have hYLePow : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.pow_le_pow_of_le _ (by positivity) _ (mapVector_mem _ base_pow_mem_closed)).trans (mapVector_le_pow _ _)
  have e : (span_bounded_elements_eq_top (rankStructure x b v (Real.exp t) ϑ).v fun i => D.R.T.scale2 (-(rankStructure x b v (Real.exp t) ϑ).β i)
      (D.R.U ((rankStructure x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ span_bounded_elements_eq_top 1 fun j => D.R.truncatedScaledSub (x j) (b j) t := by
    simp only [rankStructure, columnSpan_fromCols, importedMixedShimuraHeightsProof, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have hTensorEqY : (span_bounded_elements_eq_top v fun i : Fin n => D.R.T.scale2 (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, tensorPow_mapVector _ _ base_pow_mem_closed, span_bounded_elements_eq_top]
    rw [hTensorEqY, sup_comm, sup_inf_assoc_of_le _ hYLePow, columnSpan_one_inf_pow]
    rfl
  have hYLeLow : Y ≤ low (D.placeEmbedding.transferMap (S 0)) (fun i : Fin n => mapVector (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toMeasuredSystem.rel_sup_eq_right_of_le hYLeLow]
  refine (rel_columnSpan_le_sum _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toMeasuredSystem.rel_anti_right _ ?_) (D.R.T.toMeasuredSystem.rel_map_le _ _ _)
  rw [Closed2.joinShiftedUnit, SubmoduleModel.Sub.map_sup2, pow_unit]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.hFrobStep _ _ (hx j)]
    refine (mapVector_frobeniusLift_le D.placeEmbedding _ _).trans (D.placeEmbedding.transferMap.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (mapVector_le_columnSpan (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (mapVector · _) (fromCols_one_cast_left v j)
  · rw [Closed2.shift_pow _ base_pow_mem_closed]
    exact mapVector_le_pow _ _

include hx h hComparisonStep hℓ in
theorem shiftedChainCost_le_gap_add_error (t : ℝ) : shiftedChainCost D v S ϑ ≤
    ENNReal.ofReal (Z.J (rankStructure x b v (Real.exp t) ϑ) - Z.Δ ℓ (rankStructure x b v (Real.exp t) ϑ)) +
      localApproxError D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := exists_tower_bound_with_rel_eq hℓ D (scaledScheme_isStandard hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [scaledScheme_filtrations_eq hx] at hB
  have hpure := fun k => (D.placeEmbedding.pure (S k)).1
  have h₁ := sum_rel_le_rel_low (P := fun k => D.placeEmbedding.transferMap (S k))
    (V := fun i : Fin n => mapVector (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.placeEmbedding.transferMap.monotone (h.mono hik hk)) (fun i => mapVector_mem _ base_pow_mem_closed) (fun i => ?_) hComparisonStep.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toMeasuredSystem.rel_triangle _ _ _).trans (add_le_add ?_ (rel_inf_unit_low_le_localApproxError hx h D hComparisonStep.le t)))
    exact (D.R.T.toMeasuredSystem.rel_inf_le _ _ _).trans hrel.le
  · have ho : D.placeEmbedding.transferMap (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.placeEmbedding.lift_top2 Z.rep.mass).trans (pow_unit _)
    rw [← ho]
    exact (mapVector_frobeniusLift_le D.placeEmbedding _ _).trans (D.placeEmbedding.transferMap.monotone (h.column_le_succ i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((Closed2.shift_le_shift_iff _ (hpure k).1 (D.placeEmbedding.pure _).1.1).2
      (D.placeEmbedding.transferMap.monotone (h.chain_le_shifted_span (expNNReal_ne_zero t) hComparisonStep hk le_rfl))).trans h₂
  · exact (D.R.T.pow_le_pow_of_le _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h hComparisonStep in
theorem exists_transportEntropy_bound (D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ transportPolytope (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FiniteRankModel.size2 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * shiftedChainCost (D ℓ) v S ϑ ≤
        ENNReal.ofReal (transportEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have hEventuallyStepLe : ∀ᶠ t in atTop, ∀ j, FiniteRankModel.size2 ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      FiniteRankModel.size2 ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendsto_dim_step_sub_div_exp _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have hEventuallySumLe : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * localApproxError (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendsto_localApproxError_zero hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (hEventuallyStepLe.and hEventuallySumLe).exists
  have hs := scaledScheme_isStandard hx (b := b) (v := v) (ϑ := ϑ) t
  set s := rankStructure x b v (Real.exp t) ϑ with hsDef
  obtain ⟨sh, w, hShift, hw, hle⟩ := Z.model.transfer_prime_family_laws.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have hBetaBound : ∀ β', integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n (fun j => Z.F (x j)) (expNNReal t)) (importedMixedShimuraHeightsProof n b (expNNReal t) ϑ) +
      ∑ i, sh i * (β' i - importedMixedShimuraHeightsProof n b (expNNReal t) ϑ i) ≤
      integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n (fun j => Z.F (x j)) (expNNReal t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.withShifts β') := hShift β'
    rw [J_eq_integratedStepDimension hs, J_eq_integratedStepDimension (s := s.withShifts β') hs] at this
    rw [← scaledScheme_filtrations_eq hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, mem_transportPolytope_of_transport hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.left_subgradient_le_shifted_dim (expNNReal_ne_zero t) hComparisonStep Z.rep.mass hBetaBound j).trans (h₁ j)
    · exact (h.right_subgradient_le_dim_increment (expNNReal_ne_zero t) hComparisonStep Z.rep.mass hBetaBound i).trans (le_add_of_nonneg_right hε.le)
  · have hLogPrimeNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have hJSubDeltaNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.transfer_prime_family_laws.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * localApproxError (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (hLogPrimeNonneg ℓ), ← mul_add]
          exact mul_le_mul_right (shiftedChainCost_le_gap_add_error hx h hComparisonStep ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (transportEntropy s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (hLogPrimeNonneg ℓ) (hJSubDeltaNonneg ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end LocalEnvelopeEstimates
end AuxiliaryTheory
