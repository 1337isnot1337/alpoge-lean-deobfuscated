/- Reading edition
Studies the prime support of an integer and a log-weighted squared distance between local
point families, proving nonnegativity, a quasi-triangle inequality, coprime gluing of
local data, and normalized Busemann-sum limits along an ultrafilter.
-/

module
public import P.Auxiliary.S.ScaleGrowthEventualBounds
import P.Auxiliary.W.WeightedFixedPointsInCATZeroProducts

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R) {u : ℕ → ℕ}

theorem mem_support_iff_mem_primeFactors {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ supportFunction m ↔ (ℓ : ℕ) ∈ m.primeFactors := by
  unfold supportFunction
  exact Finset.mem_subtype

private theorem factorization_pos_of_mem_support {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ supportFunction m) :
    (0 : ℝ) < m.factorization ℓ := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.1 (mem_support_iff_mem_primeFactors.1 h)
  exact_mod_cast hp.factorization_pos_of_dvd hm hd

theorem weight_pos {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ supportFunction m) : 0 < Real.log ℓ / m.factorization ℓ :=
  div_pos (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)) (factorization_pos_of_mem_support h)

theorem sum_factorization_mul_log (m : ℕ) : ∑ ℓ ∈ supportFunction m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold supportFunction
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

private theorem log_div_factorization_nonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ / m.factorization ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_mul_lam_sq_nonneg (i : ℕ) : 0 ≤ Real.log (u i) * (S.lam i : ℝ) ^ 2 :=
  mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem weightedDistSq_nonneg (n n' : S.LocalSequence) (i : ℕ) : 0 ≤ S.weightedDistSq u n n' i :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (log_div_factorization_nonneg _ ℓ) (sq_nonneg _))
    (S.log_mul_lam_sq_nonneg i)

theorem weightedDistSq_triangle (n n' n'' : S.LocalSequence) (i : ℕ) : S.weightedDistSq u n n'' i ≤ 2 * S.weightedDistSq u n n' i + 2 * S.weightedDistSq u n' n'' i := by
  unfold weightedDistSq
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ _ => ?_) (S.log_mul_lam_sq_nonneg i)
  have hw := log_div_factorization_nonneg (u i) ℓ
  have ht := dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)
  have h₀ := dist_nonneg (x := n i ℓ) (y := n'' i ℓ)
  have h2 : dist (n i ℓ) (n'' i ℓ) ^ 2 ≤
      2 * dist (n i ℓ) (n' i ℓ) ^ 2 + 2 * dist (n' i ℓ) (n'' i ℓ) ^ 2 := by
    nlinarith [sq_nonneg (dist (n i ℓ) (n' i ℓ) - dist (n' i ℓ) (n'' i ℓ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem sq_sum_dist_log_le (n n' : S.LocalSequence) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ supportFunction (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.weightedDistSq u n n' i := by
  have hLogUPos : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (supportFunction (u i))
    (fun ℓ => dist (n i ℓ) (n' i ℓ) * Real.log ℓ)
    (g := fun ℓ : Nat.Primes => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    fun ℓ hℓ => mul_pos (factorization_pos_of_mem_support hℓ) (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))
  rw [sum_factorization_mul_log, div_le_iff₀ hLogUPos] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ ℓ ∈ supportFunction (u i), (dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 /
      (((u i).factorization ℓ : ℝ) * Real.log ℓ) =
      ∑ ℓ ∈ supportFunction (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)).ne'
    have hWitness := (factorization_pos_of_mem_support hℓ).ne'
    field_simp
  unfold weightedDistSq
  rw [hsum]
  field_simp

private theorem false_of_mem_primeSupport_coprime {a b : ℕ} (h : Nat.Coprime a b) {ℓ : Nat.Primes} (ha : ℓ ∈ supportFunction a)
    (hb : ℓ ∈ supportFunction b) : False :=
  ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors (mem_support_iff_mem_primeFactors.1 ha))
    (Nat.dvd_of_mem_primeFactors (mem_support_iff_mem_primeFactors.1 hb)))

theorem _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm.exists_local_data_of_coprime_blocks {A : ArithmeticModel} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).volume3 (n k ℓ) = 0) :
    ∃ (ν : ArithmeticModel.LocalPointData A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ supportFunction (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ supportFunction (v k), f ℓ (n k ℓ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → Fin m, ∀ ℓ k, ℓ ∈ supportFunction (v k) → ℓ ∈ supportFunction (v (c ℓ)) :=
    ⟨fun ℓ => if h : ∃ k, ℓ ∈ supportFunction (v k) then h.choose else ⟨0, hm⟩, fun ℓ k hk => by
      have h : ∃ k, ℓ ∈ supportFunction (v k) := ⟨k, hk⟩
      simpa only [h, ↓reduceDIte] using h.choose_spec⟩
  refine ⟨⟨Finset.univ.biUnion fun k => supportFunction (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c,
    fun ℓ hℓ => ?_, fun _ => rfl, fun hWitness f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have key : ∀ k, ∀ ℓ ∈ supportFunction (v k), c ℓ = k := fun k ℓ hℓ => by
      by_contra hNonzero
      exact false_of_mem_primeSupport_coprime (hWitness hNonzero) (hc ℓ k hℓ) hℓ
    rw [Finset.sum_biUnion fun k _ k' _ hkk' =>
      Finset.disjoint_left.2 fun ℓ h h' => false_of_mem_primeSupport_coprime (hWitness hkk') h h']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => by
      dsimp only
      rw [key k ℓ hℓ]

variable (hu : (Place2.fin u).withinBounds R)
include hu

theorem tendsto_log_div_J :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((Place2.fin u).depth R)) :=
  (GrowthScale.ExpBounded.tendsto_log_div hu.2.1).1

theorem origin_family_and_model_zero : S.IsBoundedVolumeZeroFamily u (fun _ _ => ImportedChain.o) ∧ (S.stageFactor (.fin u)).ν 0 = S.point2 u fun _ _ => ImportedChain.o := by
  refine ⟨⟨fun _ ℓ => IndexSet.height_origin _, 0, .of_forall fun i => by simp [weightedDistSq]⟩, ?_⟩
  have h := ((S.finite_stage_factor_spec hu).hBounded18 0 _ S.zero_represents_zero).2
  simpa [IndexSet.center_zero] using h

theorem exists_fixed_representative (Γ : ℕ → Subgroup finiteRenamingGroup) (p : (S.stageFactor (.fin u)).B)
    (hp : ∀ h : ProjectiveVarieties2, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IsBoundedVolumeZeroFamily u n ∧ S.point2 u n = p ∧ ∀ i, ∀ ℓ ∈ supportFunction (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  obtain ⟨n₀, hn₀, rfl⟩ := (S.finite_stage_factor_spec hu).surj p
  have step : ∀ i, ∃ (q : ∀ ℓ, S.A.X ℓ) (g₀ : Γ i), (∀ ℓ, (S.A.pl ℓ).volume3 (q ℓ) = 0) ∧
      (∀ ℓ ∈ supportFunction (u i), ∀ h ∈ Γ i, h • q ℓ = q ℓ) ∧
      ∑ ℓ ∈ supportFunction (u i), Real.log ℓ / (u i).factorization ℓ * dist (q ℓ) (n₀ i ℓ) ^ 2 ≤
        2 * ∑ ℓ ∈ supportFunction (u i),
          Real.log ℓ / (u i).factorization ℓ * dist ((g₀ : finiteRenamingGroup) • n₀ i ℓ) (n₀ i ℓ) ^ 2 := by
    intro i
    have : ∀ ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun ℓ =>
      ⟨fun g => isometry_smul (S.A.X ℓ) (g : finiteRenamingGroup)⟩
    obtain ⟨q, g₀, hK, hfix, hle⟩ := CompleteCATZeroSpace.exists_fixedPoint_finset_dist_le (G := Γ i) (supportFunction (u i))
      (w := fun ℓ => Real.log ℓ / (u i).factorization ℓ) (fun ℓ hℓ => weight_pos hℓ)
      (K := fun ℓ => {n | n ∈ (S.A.pl ℓ).B ∧ (S.A.pl ℓ).volume3 n = 0}) (fun ℓ => IndexSet.volume_level_set_convex _)
      (fun _ => ImportedChain.o) (fun g ℓ => (S.A.height_smul_origin_fixed ℓ g ImportedChain.o).2) (n₀ i)
      (fun g ℓ => ⟨by rw [S.A.shiftEq]; trivial, (S.A.height_smul_origin_fixed ℓ g _).1.trans (hn₀.1 i ℓ)⟩)
    exact ⟨q, g₀, fun ℓ => (hK ℓ).2, fun ℓ hℓ h hh => hfix ⟨h, hh⟩ ℓ hℓ, hle⟩
  choose q g₀ hq hfix hle using step
  let h : ProjectiveVarieties2 := fun i => (g₀ i : finiteRenamingGroup)
  obtain ⟨hStageMem, hStageEq⟩ := (S.finite_stage_factor_spec hu).equivariant h n₀ hn₀
  rw [hp h fun i => (g₀ i).2] at hStageEq
  have hStageDistBound := (S.finite_stage_factor_spec hu).hDistTendsto _ _ hStageMem hn₀
  rw [← hStageEq, dist_self, sq, zero_mul] at hStageDistBound
  have hTendstoZero : Tendsto (S.weightedDistSq u q n₀) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hStageDistBound.const_mul 2) (fun i => S.weightedDistSq_nonneg _ _ i) fun i => ?_
    unfold weightedDistSq
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle i) (S.log_mul_lam_sq_nonneg i)
  have hq' : S.IsBoundedVolumeZeroFamily u q := by
    obtain ⟨C, hC⟩ := hn₀.2
    refine ⟨hq, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, hTendstoZero.eventually (ge_mem_nhds one_pos)] with i hi hi'
    exact (S.weightedDistSq_triangle q n₀ _ i).trans (by linarith)
  refine ⟨q, hq', ?_, hfix⟩
  have hd := (S.finite_stage_factor_spec hu).hDistTendsto q n₀ hq' hn₀
  have h0 := tendsto_nhds_unique hd hTendstoZero
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem tendsto_normalized_busemann_sum {x : S.X} {y} {n : S.LocalSequence} (hy : S.DegreeCompatible y x.1) (hn : S.IsBoundedVolumeZeroFamily u n) :
    Tendsto (fun i => (∑ ℓ ∈ supportFunction (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((Place2.fin u).depth R * (S.stageFactor (.fin u)).busemannSlope x (S.point2 u n))) := by
  refine ((tendsto_log_div_J hu).mul ((S.finite_stage_factor_spec hu).hTendsto15 x y n hy hn)).congr' ?_
  filter_upwards [hu.1, S.eventually_pos_lam_sq_mul_J] with i hi hs
  have hL : Real.log (u i) ≠ 0 := (Real.log_pos (by exact_mod_cast hi)).ne'
  obtain ⟨hl, hIndexJ⟩ := mul_ne_zero_iff.1 hs.ne'
  field_simp

theorem weighted_dist_sum_le {n : S.LocalSequence} (hn : S.IsBoundedVolumeZeroFamily u n) {a : ℝ}
    (ha : (Place2.fin u).depth R * dist (S.point2 u n) ((S.stageFactor (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ supportFunction (u i), dist (n i ℓ) ImportedChain.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  obtain ⟨ho, hν⟩ := S.origin_family_and_model_zero hu
  have hw := (S.finite_stage_factor_spec hu).hDistTendsto n _ hn ho
  rw [← hν] at hw
  have hlim := (tendsto_log_div_J hu).mul (hw.sqrt)
  rw [Real.sqrt_sq dist_nonneg] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds ha), hu.1, S.eventually_pos_lam_sq_mul_J] with i hi h2 hs
  obtain ⟨hl, hIndexJ⟩ := mul_ne_zero_iff.1 hs.ne'
  have hLamPos : 0 < (S.lam i : ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 hl)
  have hJ' : 0 < R.J i := by
    have := hs
    rw [mul_comm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hcs := S.sq_sum_dist_log_le n (fun _ _ => ImportedChain.o) h2 hLamPos
  have hX : 0 ≤ Real.log (u i) * S.lam i := mul_nonneg (Real.log_natCast_nonneg _) hLamPos.le
  have hle : ∑ ℓ ∈ supportFunction (u i), dist (n i ℓ) ImportedChain.o * Real.log ℓ ≤
      Real.log (u i) * S.lam i * √(S.weightedDistSq u n (fun _ _ => ImportedChain.o) i) := by
    rw [← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  refine hle.trans ?_
  have : Real.log (u i) * S.lam i * √(S.weightedDistSq u n (fun _ _ => ImportedChain.o) i) =
      Real.log (u i) / R.J i * √(S.weightedDistSq u n (fun _ _ => ImportedChain.o) i) * (S.lam i * R.J i) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hi.le (by positivity)

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
