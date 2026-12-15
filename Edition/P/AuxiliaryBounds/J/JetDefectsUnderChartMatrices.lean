/- Reading edition
Studies symmetric power chart matrices and truncations over algebraically closed residue
fields, defining a jet span defect and proving it is nonnegative, monotone in order,
vanishes on constant families and integrates.
-/

module

public import P.AuxiliaryBounds.R.ReducedSaturatedFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

section Approximation3
open Polynomial
variable {K : Type} [Field K]

theorem trunc_mul_trunc {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem point_matrix_coe (a : K) : chartMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl

theorem symPowMatrix_chartMatrix_apply (a : K) (e : ℕ) (i j : Fin e) :
    symPowMatrix (chartMatrix (a : OnePoint K)) e i j = ((X - C a) ^ (j : ℕ)).coeff i := by
  rw [point_matrix_coe]
  simp [symPowMatrix, linearForm, sub_eq_add_neg]

theorem symPowMatrix_succ_mul_trunc (a : K) (e : ℕ) :
    symPowMatrix (chartMatrix (a : OnePoint K)) (e + 1) * trunc K (e + 1) e =
      trunc K (e + 1) e * symPowMatrix (chartMatrix (a : OnePoint K)) e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · rw [symPowMatrix_chartMatrix_apply]
    by_cases hi : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [symPowMatrix_chartMatrix_apply]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [Fin.coe_castSucc, if_true, mul_one]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc ((X - C a) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
              simpa using Polynomial.natDegree_pow_le_of_le (j : ℕ) (Polynomial.natDegree_X_sub_C_le a)
          _ < i := by omega
      · intro k _
        have : (i : ℕ) ≠ k := by omega
        simp [this]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
    simp [this]
  · simp

theorem isUnit_det_symPowMatrix (s : OnePoint K) (e : ℕ) : IsUnit (symPowMatrix (chartMatrix s) e).det :=
  isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero (by rw [det_chartMatrix]; exact one_ne_zero) e)

theorem truncInvSymPow_succ_mul_trunc (a : K) (q e : ℕ) :
    truncInvSymPow (chartMatrix (a : OnePoint K)) q (e + 1) * trunc K (e + 1) e = truncInvSymPow (chartMatrix (a : OnePoint K)) q e := by
  have h1 := isUnit_det_symPowMatrix (a : OnePoint K) (e + 1)
  have h0 := isUnit_det_symPowMatrix (a : OnePoint K) e
  have key : (symPowMatrix (chartMatrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e =
      trunc K (e + 1) e * (symPowMatrix (chartMatrix (a : OnePoint K)) e)⁻¹ := by
    calc (symPowMatrix (chartMatrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e
        = (symPowMatrix (chartMatrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e *
            (symPowMatrix (chartMatrix (a : OnePoint K)) e * (symPowMatrix (chartMatrix (a : OnePoint K)) e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (symPowMatrix (chartMatrix (a : OnePoint K)) (e + 1))⁻¹ *
            (symPowMatrix (chartMatrix (a : OnePoint K)) (e + 1) * trunc K (e + 1) e) *
            (symPowMatrix (chartMatrix (a : OnePoint K)) e)⁻¹ := by
          rw [symPowMatrix_succ_mul_trunc]; simp only [Matrix.mul_assoc]
      _ = trunc K (e + 1) e * (symPowMatrix (chartMatrix (a : OnePoint K)) e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold truncInvSymPow
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, trunc_mul_trunc (Or.inr (Nat.le_succ e))]

end Approximation3

def zmodToAlgClosure (v : ZMod P) : algClosureZMod P := ((v.val : ℕ) : algClosureZMod P)

def selectedOnePoint (v : ZMod P) : OnePoint (algClosureZMod P) := (zmodToAlgClosure P v : OnePoint (algClosureZMod P))

def jetSpanSup (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) : (A.res P).M.Sub (Fin q) :=
  ⨆ e, (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q e)

def localDefect2 (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) : ℝ := q * 𝔟.growthRate - FiniteRankModel.size2 (jetSpanSup P 𝔟 v q)

theorem shiftMatrix_zero_one {K : Type} [Field K] (e : ℕ) : shiftMatrix (0 : K) 1 e = trunc K (e + 1) e := by
  ext i j
  simp [shiftMatrix, trunc]

theorem monotone_mapped_jets (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) :
    Monotone fun e => (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := reducedGradedFamily_shiftStable P 𝔟 0 1 e
  rw [shiftMatrix_zero_one] at hmul
  calc (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q e)
      = ((reducedGradedFamily P 𝔟 e).map (trunc (algClosureZMod P) (e + 1) e)).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q (e + 1)) := by
        rw [SubmoduleModel.Sub.map_map2, selectedOnePoint, truncInvSymPow_succ_mul_trunc]
    _ ≤ (reducedGradedFamily P 𝔟 (e + 1)).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q (e + 1)) := SubmoduleModel.Sub.map_mono2 _ hmul

theorem map_truncInvSymPow_eq {K : Type} [Field K] {M : FiniteRankModel.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (truncInvSymPow (chartMatrix s) q e) = (S.comap2 (symPowMatrix (chartMatrix s) e)).map (trunc K q e) := by
  have hu := isUnit_det_symPowMatrix s e
  unfold truncInvSymPow
  rw [← SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

theorem jetSpanSup_le_jets {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ZMod P) (q : ℕ) :
    jetSpanSup P 𝔟 v q ≤ (reducedSaturatedFamily P 𝔟).jets (chartMatrix (selectedOnePoint P v)) q := by
  refine iSup_le fun e => ?_
  rw [map_truncInvSymPow_eq]
  unfold SaturatedFamily.jets
  exact le_iSup_of_le e (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.comap_mono2 _ ((reducedSaturated_finiteDegree P h).2.2.2 e)))

theorem dim_mono7 {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} [Fintype ι] {S T : M.Sub ι} (h : S ≤ T) :
    FiniteRankModel.size2 S ≤ FiniteRankModel.size2 T :=
  FiniteRankModel.dim_strictMono.monotone h

theorem tendsto_dim_mapped_jets (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) :
    Filter.Tendsto (fun e => FiniteRankModel.size2 (M := (A.res P).M) ((reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q e)))
      Filter.atTop (nhds (FiniteRankModel.size2 (jetSpanSup P 𝔟 v q))) := by
  have hmono := monotone_mapped_jets P 𝔟 v q
  have hle : ∀ e, (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q e) ≤ jetSpanSup P 𝔟 v q :=
    fun e => le_iSup (fun e => (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) q e)) e
  obtain ⟨b, hb, ht⟩ := FiniteRankModel.exists_limit_of_monotone _ hmono ⟨FiniteRankModel.size2 (jetSpanSup P 𝔟 v q), by
    rintro _ ⟨e, rfl⟩; exact dim_mono7 (hle e)⟩
  have h1 : FiniteRankModel.size2 (jetSpanSup P 𝔟 v q) ≤ FiniteRankModel.size2 b := dim_mono7 (iSup_le hb)
  have h2 : FiniteRankModel.size2 b ≤ FiniteRankModel.size2 (jetSpanSup P 𝔟 v q) :=
    le_of_tendsto' ht fun e => dim_mono7 (hle e)
  rwa [le_antisymm h2 h1] at ht

theorem local_defect_nonneg {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ZMod P) (q : ℕ) : 0 ≤ localDefect2 P 𝔟 v q := by
  have hg : (chartMatrix (selectedOnePoint P v)).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have h1 := dim_mono7 (jetSpanSup_le_jets P h v q)
  rw [(reducedSaturatedFamily P 𝔟).val_jet hg q, (reducedSaturated_finiteDegree P h).2.1] at h1
  unfold localDefect2
  linarith

theorem map_trunc_jetSpanSup_succ (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) :
    (jetSpanSup P 𝔟 v (q + 1)).map (trunc (algClosureZMod P) q (q + 1)) = jetSpanSup P 𝔟 v q := by
  unfold jetSpanSup
  rw [FiniteRankModel.map_iSup2]
  refine iSup_congr fun e => ?_
  rw [SubmoduleModel.Sub.map_map2]
  unfold truncInvSymPow
  rw [← Matrix.mul_assoc, trunc_mul_trunc (Or.inl (Nat.le_succ q))]

theorem monotone_jetDefect {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ZMod P) : Monotone fun q => localDefect2 P 𝔟 v q := by
  have hg : (chartMatrix (selectedOnePoint P v)).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := FiniteRankModel.dim_eq_map_add_ker (trunc (algClosureZMod P) q (q + 1)) (jetSpanSup P 𝔟 v (q + 1))
  rw [map_trunc_jetSpanSup_succ] at hsplit
  have hIndexJ := FiniteRankModel.dim_eq_map_add_ker (trunc (algClosureZMod P) q (q + 1)) ((reducedSaturatedFamily P 𝔟).jets (chartMatrix (selectedOnePoint P v)) (q + 1))
  rw [(reducedSaturatedFamily P 𝔟).map_trunc_jets hg (Nat.le_succ q), (reducedSaturatedFamily P 𝔟).val_jet hg, (reducedSaturatedFamily P 𝔟).val_jet hg,
    (reducedSaturated_finiteDegree P h).2.1] at hIndexJ
  have hk := dim_mono7 (inf_le_inf_right (SubmoduleModel.Sub.comap2 (trunc (algClosureZMod P) q (q + 1)) ⊥) (jetSpanSup_le_jets P h v (q + 1)))
  push_cast at hIndexJ
  show localDefect2 P 𝔟 v q ≤ localDefect2 P 𝔟 v (q + 1)
  unfold localDefect2
  push_cast
  linarith

theorem res_mass_eq_one : (A.res P).M.mass2 = 1 := by
  have h1 : A.M.mass2 = 1 := by rw [← FiniteRankModel.lattice_unitDim_eq]; exact PrimeCoordinates.mass_sub_eq_one A
  show FiniteRankModel.size2 (⊤ : (A.res P).M.Sub Unit) = 1
  rw [← A.reduction_top P, A.dim_red P]
  exact h1

theorem red_top (e : ℕ) : A.red P (⊤ : A.M.Sub (Fin e)) = ⊤ := by
  have h1 : A.M.mass2 = 1 := by rw [← FiniteRankModel.lattice_unitDim_eq]; exact PrimeCoordinates.mass_sub_eq_one A
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := FiniteRankModel.dim_strictMono hlt
  rw [A.dim_red P, FiniteRankModel.dim_top, FiniteRankModel.dim_top, res_mass_eq_one P, h1] at h
  exact lt_irrefl _ h

theorem red_bot (e : ℕ) : A.red P (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := FiniteRankModel.dim_strictMono hlt
  rw [A.dim_red P, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot] at h
  exact lt_irrefl _ h

theorem trunc_self_eq_one {K : Type} [Field K] (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem jetDefect_const_top (v : ZMod P) (q : ℕ) : localDefect2 P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) v q = 0 := by
  have h1 : A.M.mass2 = 1 := by rw [← FiniteRankModel.lattice_unitDim_eq]; exact PrimeCoordinates.mass_sub_eq_one A
  have hF : reducedGradedFamily P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) q = ⊤ := by
    simp only [reducedGradedFamily, SaturatedFamily.const_top_apply, red_top]
  have hIndexJ : jetSpanSup P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) v q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF, map_truncInvSymPow_eq, SubmoduleModel.Sub.comap_top2, trunc_self_eq_one, SubmoduleModel.Sub.map_one2]
  unfold localDefect2
  rw [hIndexJ, FiniteRankModel.dim_top, res_mass_eq_one P, SaturatedFamily.growthRate_const, FiniteRankModel.dim_top, h1]
  simp

theorem jetDefect_const_bot (v : ZMod P) (q : ℕ) : localDefect2 P (SaturatedFamily.const (⊥ : A.M.Sub Unit)) v q = 0 := by
  have hIndexJ : jetSpanSup P (SaturatedFamily.const (⊥ : A.M.Sub Unit)) v q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [reducedGradedFamily, SaturatedFamily.const_bot_apply, red_bot, SubmoduleModel.Sub.map_bot2]
  unfold localDefect2
  rw [hIndexJ, SaturatedFamily.growthRate_const]
  simp [FiniteRankModel.dim_bot]

theorem integrable_of_const_endpoints (c : SaturatedFiltration A.M) (f : SaturatedFamily A.M → ℝ) (htop : f (SaturatedFamily.const ⊤) = 0)
    (hbot : f (SaturatedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have hLeConstTop : ∀ 𝔟 : SaturatedFamily A.M, 𝔟 ≤ SaturatedFamily.const ⊤ := fun 𝔟 =>
    SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_top_apply]; exact le_top
  have hConstBotLe : ∀ 𝔟 : SaturatedFamily A.M, SaturatedFamily.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_bot_apply]; exact bot_le
  have hStepZeroOutside : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = SaturatedFamily.const ⊤ :=
        le_antisymm (hLeConstTop _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = SaturatedFamily.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (hConstBotLe _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, hStepZeroOutside a ha, norm_zero]

def filtrationDefect (c : SaturatedFiltration A.M) (v : ZMod P) (q : ℕ) : ℝ := ∫ a, localDefect2 P (c.step a) v q

theorem integrable_jetDefect (c : SaturatedFiltration A.M) (v : ZMod P) (q : ℕ) :
    MeasureTheory.Integrable fun a => localDefect2 P (c.step a) v q :=
  integrable_of_const_endpoints c (fun 𝔟 => localDefect2 P 𝔟 v q) (jetDefect_const_top P v q) (jetDefect_const_bot P v q)

theorem integratedDefect_nonneg (c : SaturatedFiltration A.M) (v : ZMod P) (q : ℕ) : 0 ≤ filtrationDefect P c v q :=
  MeasureTheory.integral_nonneg fun a => local_defect_nonneg P (c.deg a) v q

theorem monotone_integratedDefect (c : SaturatedFiltration A.M) (v : ZMod P) : Monotone fun q => filtrationDefect P c v q := fun _ _ hQLe =>
  MeasureTheory.integral_mono (integrable_jetDefect P c v _) (integrable_jetDefect P c v _)
    fun a => monotone_jetDefect P (c.deg a) v hQLe

end ZeroEstimates
