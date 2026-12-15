/- Reading edition
Compares relative values of Frobenius lifts with distances of least upper bound points,
bounds prime-weighted logarithmic sums by a square-root estimate, and combines these to
show residue counts are nonpositive.
-/

module

public import P.Auxiliary.W.WeightedShiftedRelationEstimates
import P.Auxiliary.P.PlaceFrobeniusLiftBounds
import P.Auxiliary.W.WeightedPrimeProductSpace
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem lift_rel_le_dist_smul {y y' : Filtration2 𝔏} (hy : (Set.range y.step).Finite)
    (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.placeImage (y.step a)) (v.T.joinShiftedUnit (g * q) (v.placeImage (y'.step (a - g))))).toReal ≤
      dist (v.lubMap (q • y)) (v.lubMap (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key := StepBounds4.lift_rel_le_dist_smul v (Filtration2.finite_range_smul hy q) (Filtration2.finite_range_smul hy' q)
    (q * a) (φ := g * q) (mul_nonneg hg q.2)
  rwa [Filtration2.smul_step_of_ne_zero hq, Filtration2.smul_step_of_ne_zero hq, mul_div_cancel_left₀ _ hq',
    show (q : ℝ) * a - g * q = q * (a - g) by ring, mul_div_cancel_left₀ _ hq'] at key

end AuxiliaryTheory.IndexSet

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}

private theorem prime_log_sum_le_weighted_rms {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) :
    ∑ ℓ ∈ supportFunction m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ supportFunction m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hWitness : ∀ ℓ ∈ supportFunction m, (0 : ℝ) < m.factorization ℓ := fun ℓ h => weightData2.factorization_pos ⟨ℓ, h⟩
  have hl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
  have hsum : ∑ ℓ ∈ supportFunction m, Real.log ℓ * m.factorization ℓ = Real.log m := by
    have h1 := weightData2.sum_logWeight_mul_factorization hm
    rw [Finset.sum_coe_sort (supportFunction m) (fun ℓ => weightData2.logRatio m ℓ * m.factorization ℓ)] at h1
    simp only [weightData2.logRatio, div_mul_eq_mul_div, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hL.ne').1 h1
  calc ∑ ℓ ∈ supportFunction m, Real.log ℓ * d ℓ
      = ∑ ℓ ∈ supportFunction m, √(Real.log ℓ * m.factorization ℓ) *
          (√(Real.log ℓ / m.factorization ℓ) * d ℓ) := by
        refine Finset.sum_congr rfl fun ℓ h => ?_
        have e : Real.log ℓ * m.factorization ℓ * (Real.log ℓ / m.factorization ℓ) =
            Real.log ℓ * Real.log ℓ := by field_simp [(hWitness ℓ h).ne']
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hl ℓ) (hWitness ℓ h).le), e,
          Real.sqrt_mul_self (hl ℓ)]
    _ ≤ √(∑ ℓ ∈ supportFunction m, √(Real.log ℓ * m.factorization ℓ) ^ 2) *
          √(∑ ℓ ∈ supportFunction m, (√(Real.log ℓ / m.factorization ℓ) * d ℓ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(Real.log m) * √(∑ ℓ ∈ supportFunction m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) := by
        rw [← hsum]
        congr 2 <;> refine Finset.sum_congr rfl fun ℓ h => ?_
        · exact Real.sq_sqrt (mul_nonneg (hl ℓ) (hWitness ℓ h).le)
        · rw [mul_pow, Real.sq_sqrt (div_nonneg (hl ℓ) (hWitness ℓ h).le)]
    _ = _ := by
        rw [Real.sqrt_div' _ hL.le, mul_div_assoc', eq_div_iff (Real.sqrt_pos.2 hL).ne',
          mul_right_comm, Real.mul_self_sqrt hL.le]

private theorem weighted_shifted_rel_le_sum_dist (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.weightedShiftedRelation m φ (w.center2.step a) (w'.center2.step (a - φ)) ≤ ∑ ℓ ∈ supportFunction m, Real.log ℓ *
      dist ((S.A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w))
        ((S.A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ h => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hWitness : (m.factorization ℓ : ℝ≥0) ≠ 0 := by
    exact_mod_cast (weightData2.factorization_pos ⟨ℓ, h⟩).ne'
  have hc : (Set.range w.center2.step).Finite := Filtration2.finite_range_shift hw _
  have hc' : (Set.range w'.center2.step).Finite := Filtration2.finite_range_shift hw' _
  have key := (S.A.pl ℓ).lift_rel_le_dist_smul hc hc' hWitness a hφ
  rw [S.A.embeddingEq, S.A.embeddingEq, IndexSet.nu2, IndexSet.nu2, Filtration2.truncation_smul, Filtration2.truncation_smul]
  simpa only [NNReal.coe_natCast] using key

private theorem DegreeCompatible.centered_step_rel_nonpos {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.exists_geometric_base_change.ν (.fin u) x = S.exists_geometric_base_change.ν (.fin u) x') (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1)
    (b : ℝ) : S.residueCount u g (fun i => (y i).center2.step (b * S.lam i))
      (fun i => (y' i).center2.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  have fl := S.finite_stage_factor_spec hu
  obtain ⟨hb, hx⟩ := fl.hBounded18 x y h
  obtain ⟨hb', hx'⟩ := fl.hBounded18 x' y' h'
  have hw := fl.hDistTendsto _ _ hb hb'
  rw [← hx, ← hx', show (S.stageFactor (.fin u)).ν x = (S.stageFactor (.fin u)).ν x' from e, dist_self,
    zero_pow two_ne_zero] at hw
  set W := S.weightedDistSq u (fun j ℓ => (S.A.pl ℓ).nu2 (((u j).factorization ℓ : ℝ≥0) • y j))
    (fun j ℓ => (S.A.pl ℓ).nu2 (((u j).factorization ℓ : ℝ≥0) • y' j)) with hW
  obtain ⟨C, hC⟩ := hu.2.1
  have hlim := hw.sqrt.const_mul (max C 0)
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (S.tendsto_localRelSum_div hu hg _ _) hlim ?_
  filter_upwards [hu.1, hC, FiltrationApproximation.eventually_one_le_J R, FiltrationApproximation.eventually_one_le_lam S]
    with i h2 hOneLeC10 hIndexJ hl
  have h2 : 2 ≤ u i := h2
  have hL : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hLamPos : (0 : ℝ) < S.lam i := by linarith
  have hLogULe : Real.log (u i) ≤ max C 0 * R.J i := by
    have hULeExp : (u i : ℝ) ≤ Real.exp (C * R.J i) := by simpa [Place2.u, constantLift] using hOneLeC10
    refine ((Real.log_le_iff_le_exp (by positivity)).2 hULeExp).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  set d : Nat.Primes → ℝ := fun ℓ => dist ((S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y i))
    ((S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y' i))
  have key := (weighted_shifted_rel_le_sum_dist (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i)
    (φ := g * S.lam i)
    (mul_nonneg hg (Nat.cast_nonneg _))).trans (prime_log_sum_le_weighted_rms h2 d)
  have hX : √((∑ ℓ ∈ supportFunction (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i)) =
      S.lam i * √(W i) := by
    have e2 : (∑ ℓ ∈ supportFunction (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i) =
        (S.lam i : ℝ) ^ 2 * W i := by
      rw [hW, FinitePlace2.weightedDistSq]
      field_simp
      rfl
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLamPos.le]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log (u i) * (S.lam i * √(W i)) := hX ▸ key
    _ ≤ max C 0 * R.J i * (S.lam i * √(W i)) := by gcongr
    _ = _ := by ring

private theorem DegreeCompatible.tendsto_scaled_sub_div (h : S.DegreeCompatible y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mean2) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have hlim := tendsto_const_nhds (x := b) |>.add h.1.mean.tendsto_div_nhds_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [FiltrationApproximation.eventually_one_le_lam S] with i hl
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem shifted_rel_nonpos_of_nu_eq {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.exists_geometric_base_change.ν (.fin u) x = S.exists_geometric_base_change.ν (.fin u) x') (h : S.weightLevelSet T ≤ (S.copyIndex x).step β)
    (h' : (S.copyIndex x').step (β - g) ≤ S.weightLevelSet T') : S.residueCount u g T T' ≤ 0 := by
  have hR := S.rep_spec2 x
  have hR' := S.rep_spec2 x'
  have hResidueNonposOfLe : ∀ {V V' : S.SubmoduleSequence}, S.weightLevelSet V ≤ S.weightLevelSet V' → S.residueCount u g V V' ≤ 0 := fun hV =>
    (stage_sequence_length_le hu hg _ _).trans (by rw [rel_eq_zero_of_le hV, mul_zero])
  have key : ∀ b < β, S.residueCount u g T T' ≤
      (Place2.fin u).depth R * g * (val ((S.copyIndex x').step (b - g)) - val ((S.copyIndex x').step (β - g))) := by
    intro b hb
    have eY' : (fun i => (S.rep x' i).center2.step (b * S.lam i - g * S.lam i)) =
        fun i => (S.rep x' i).step ((b - g) * S.lam i - -(S.rep x' i).mean2) := by
      funext i; simp [Filtration2.center2, sub_mul]
    have hY : S.weightLevelSet T ≤ S.weightLevelSet fun i => (S.rep x i).center2.step (b * S.lam i) := by
      exact h.trans (hR.copy_step_le_of_limit_lt (hR.tendsto_scaled_sub_div b) hb)
    have hY' : S.weightLevelSet (fun i => (S.rep x' i).center2.step (b * S.lam i - g * S.lam i)) ≤
        S.weightLevelSet (S.outputMatrix ((S.copyIndex x').step (b - g))) := by
      rw [eY', class_representative]; exact hR'.scaled_step_le_class_of_lt (hR'.tendsto_scaled_sub_div (b - g)) le_rfl
    have hE : (S.copyIndex x').step (β - g) ≤ (S.copyIndex x').step (b - g) := (S.copyIndex x').anti (by linarith)
    have h12 : S.residueCount u g (S.outputMatrix ((S.copyIndex x').step (b - g))) (S.outputMatrix ((S.copyIndex x').step (β - g))) ≤
        (Place2.fin u).depth R * g *
          (val ((S.copyIndex x').step (b - g)) - val ((S.copyIndex x').step (β - g))) := by
      refine (stage_sequence_length_le hu hg _ _).trans_eq ?_
      rw [class_representative, class_representative, rel, inf_eq_right.2 hE]
    have hStepResidueNonpos : S.residueCount u g (S.outputMatrix ((S.copyIndex x').step (β - g))) T' ≤ 0 := hResidueNonposOfLe (by rwa [class_representative])
    linarith [limLocalRel_triangle hu hg T (fun i => (S.rep x i).center2.step (b * S.lam i)) T', hResidueNonposOfLe hY,
      limLocalRel_triangle hu hg (fun i => (S.rep x i).center2.step (b * S.lam i))
        (fun i => (S.rep x' i).center2.step (b * S.lam i - g * S.lam i)) T',
      DegreeCompatible.centered_step_rel_nonpos hu hg e hR hR' b, hResidueNonposOfLe hY',
      limLocalRel_triangle hu hg (fun i => (S.rep x' i).center2.step (b * S.lam i - g * S.lam i))
        (S.outputMatrix ((S.copyIndex x').step (b - g))) T',
      limLocalRel_triangle hu hg (S.outputMatrix ((S.copyIndex x').step (b - g))) (S.outputMatrix ((S.copyIndex x').step (β - g))) T']
  have hsub : Tendsto (fun b => b - g) (𝓝[<] β) (𝓝[<] (β - g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right g).tendsto β).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b hb => sub_lt_sub_right hb g)
  have ht := (((Filtration2.tendsto_val_step_left (S.copyIndex x') (β - g)).comp hsub).sub_const
    (val ((S.copyIndex x').step (β - g)))).const_mul ((Place2.fin u).depth R * g)
  rw [sub_self, mul_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
