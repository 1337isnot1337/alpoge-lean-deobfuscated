/- Reading edition
Combines regrouping of independent box sums with parameter inequalities to show family
sums admit a path approximation with explicit radius, budget and error parameters.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.C.CombinedApproximantPathApproximation
public import P.ZeroEstimates.D.DisjointSupportBoxSumApproximation
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.R.RationalApproximationOfFiniteBoxSums
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FamilySumApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem towerSandwich_mono {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {S z : ℝ}
    (h : TowerSandwichBounds c' sc g S z) : TowerSandwichBounds c sc g S z := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) (h.logBound2.trans h.valLeOne)
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) h.width_params_exist.2.2.2.1
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact ⟨ScaleConditions2.mono hcc h.width_params_exist, h.logBound2, h.valLeOne, le_trans (pow_le_pow_right₀ hS1 hcc) h.hSPowLeT3, h.scaled_linear_term_le_fourth_pow,
    h.depthBound2, h.hKLe12, h.scaled_bound_le, h.etaLe, le_trans (pow_le_pow_right₀ hOneLeBetaT hcc) h.scaleCondition⟩

private theorem finsetBoxSum_prod_split (w : Setup2) {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {Γ : σ × ι → Type} {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).mean2 = 0 ∧ Invariant2 (Z k) (u k)) :
    coneSum Finset.univ u = coneSum Finset.univ fun i => coneSum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hDataZ (x := u) fun k => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod (hu k).1, (hu k).2⟩
  exact boxSum_prod hK u hmem

private theorem first_moment_zero_closed_under_smul (A : ArithmeticModel) : IsBoxCone {x : A.M.F | x.mean2 = 0} :=
  ⟨Filtration2.first_moment_eq_zero2, fun c u hu => by
    show (c • u).mean2 = 0
    rw [Filtration2.degree_smul, show u.mean2 = 0 from hu, mul_zero], fun u hu v hWitness => by
    show (u ⊞₂ v).mean2 = 0
    rw [Filtration2.degree_box, show u.mean2 = 0 from hu, show v.mean2 = 0 from hWitness, add_zero]⟩

private theorem tower_parameter_inequalities {T S β : ℝ} {N c₁ c₂ c : ℕ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hST : S ^ c ≤ T)
    (hβ : T ^ c ≤ β) (hcc : c₁ + c₂ + 8 ≤ c) (hN1 : 1 ≤ N) (hNLeT : (N : ℝ) ≤ T) :
    0 < (T ^ 2)⁻¹ / 4 ∧ (T ^ 2)⁻¹ / 4 ≤ 1 ∧ 4 * N * ((T ^ 2)⁻¹ / 4) ≤ √N * (S ^ c₁)⁻¹ ∧
      2 * (N * (S ^ c₂ + 2)) ≤ 2 * N * S ^ (c₂ + 1) ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
        Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 2 * N * β * S ^ (c₂ + 1) := by
  have hTPos : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNPos : (0 : ℝ) < N := by linarith
  have hc1 : 1 ≤ c := by omega
  have hSLeT : S ≤ T := le_trans (by simpa using pow_le_pow_right₀ hS1 hc1) hST
  have hSPowLeT : S ^ c₁ ≤ T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hST
  have hSPowPos : 0 < S ^ c₁ := pow_pos hS0 _
  have hSPowOne : 1 ≤ S ^ c₂ := one_le_pow₀ hS1
  have hSPowSucc : S ^ c₂ + 2 ≤ S ^ (c₂ + 1) := by
    rw [pow_succ]
    nlinarith
  have hTSqPos : 0 < T ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  · have h1 : 4 * N * ((T ^ 2)⁻¹ / 4) = N / T ^ 2 := by ring
    have h2 : (N : ℝ) / T ^ 2 ≤ T⁻¹ := by
      rw [div_le_iff₀ hTSqPos, pow_two, ← mul_assoc, inv_mul_cancel₀ hTPos.ne', one_mul]
      exact hNLeT
    have h3 : T⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ hSPowPos hSPowLeT
    have h4 : (S ^ c₁)⁻¹ ≤ √N * (S ^ c₁)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hN)
    rw [h1]
    linarith
  · nlinarith
  ·
    have hA : 0 < 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) := by positivity
    have hA' : 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) = 8 * N * (S ^ c₂ + 2) * T ^ 2 := by
      field_simp
      ring
    have hSc : S ^ (c₂ + 1) ≤ T ^ (c₂ + 1) := pow_le_pow_left₀ hS0.le hSLeT _
    have hLogLeTPow : Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 8 * T ^ (c₂ + 4) := by
      have h1 := Real.log_le_sub_one_of_pos hA
      rw [hA'] at h1 ⊢
      have h2 : 8 * N * (S ^ c₂ + 2) * T ^ 2 ≤ 8 * T * T ^ (c₂ + 1) * T ^ 2 := by
        have := mul_le_mul hNLeT (hSPowSucc.trans hSc) (by positivity) hTPos.le
        nlinarith [pow_pos hTPos 2]
      have h3 : 8 * T * T ^ (c₂ + 1) * T ^ 2 = 8 * T ^ (c₂ + 4) := by ring
      linarith
    have hPowLe35 : 16000 * T ^ (c₂ + 5) ≤ T ^ c := by
      have h1 : T ^ (c₂ + 8) ≤ T ^ c := pow_le_pow_right₀ hOneLeT5 (by omega)
      have h2 : T ^ (c₂ + 8) = T ^ (c₂ + 5) * T ^ 3 := by ring
      have h3 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have h4 : 0 < T ^ (c₂ + 5) := by positivity
      nlinarith
    have hScaledLogLeBeta : 2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ β := by
      have h5 : 2000 * (N : ℝ) * (8 * T ^ (c₂ + 4)) ≤ 16000 * T ^ (c₂ + 5) := by
        have : T ^ (c₂ + 5) = T * T ^ (c₂ + 4) := by ring
        rw [this]
        nlinarith [pow_pos hTPos (c₂ + 4)]
      have hScaledLogBound : 2000 * (N : ℝ) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
          2000 * N * (8 * T ^ (c₂ + 4)) := mul_le_mul_of_nonneg_left hLogLeTPow (by positivity)
      linarith
    have hBetaNonneg : 0 ≤ β := le_trans (by positivity) hβ
    have e1 : N * (β * S ^ c₂) ≤ N * β * S ^ (c₂ + 1) := by
      have : S ^ c₂ ≤ S ^ (c₂ + 1) := pow_le_pow_right₀ hS1 (by omega)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hNPos.le hBetaNonneg)
      nlinarith
    have e2 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
        N * β * S ^ (c₂ + 1) := by
      have h7 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) =
          (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) := by ring
      rw [h7]
      have hNMulPowAddTwoBound : (N : ℝ) * (S ^ c₂ + 2) ≤ N * S ^ (c₂ + 1) := mul_le_mul_of_nonneg_left hSPowSucc hNPos.le
      calc (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)))
          ≤ (N * S ^ (c₂ + 1)) * β := by
            rcases le_or_gt 0 (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) with h | h
            · exact mul_le_mul hNMulPowAddTwoBound hScaledLogLeBeta h (by positivity)
            · nlinarith [mul_pos hNPos (by positivity : (0:ℝ) < S ^ c₂ + 2)]
        _ = N * β * S ^ (c₂ + 1) := by ring
    linarith

theorem familySum_pathApproximation (hH : BandApproximantExists) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ),
    TowerSandwichBounds c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.IsBandConstant (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ sc.T →
    ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
      w.PathApproximation (w.stackedOutput N J X) (2 * N * S ^ c₂) (2 * N * g.β * S ^ c₂) (2 * Real.sqrt N * (S ^ c₁)⁻¹) := by
  intro c₁
  obtain ⟨c₂, c₀, hC⟩ := ZetaTheory.combinedApproximant_pathApproximation hH c₁
  refine ⟨c₂ + 1, max c₀ (c₁ + c₂ + 8), ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hqz J N hN1 hNLeT X hX
  have hc0 : c₀ ≤ max c₀ (c₁ + c₂ + 8) := le_max_left _ _
  have hcc : c₁ + c₂ + 8 ≤ max c₀ (c₁ + c₂ + 8) := le_max_right _ _
  have hScaleCondition : TowerSandwichBounds c₀ sc g S z := towerSandwich_mono hc0 hM
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeS : (100 : ℝ) ≤ S := hM.logBound2.trans hM.valLeOne
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hTPowMaxLeBeta : sc.T ^ max c₀ (c₁ + c₂ + 8) ≤ g.β := hM.width_params_exist.2.2.2.1
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hTPowMaxLeBeta
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hProductLeQ : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    have hPowLe35 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ (c₁ + c₂ + 8) := pow_le_pow_right₀ hOneLeBetaT hc0
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hPowLe35 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  let familyMap : (SampleDomain → ∀ α : σ, ZMod (q α)) → w.A.M.F := fun E => w.combinedApproximant J fun α ω => E ω α
  have hFamilyMapEqv : Eqv familyMap := by
    intro g' E hE
    show g' • coneSum Finset.univ _ = coneSum Finset.univ _
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) (nondegenerate_component3 (X := fun α ω => E ω α) hE α)]
    rfl
  have hFamilyMapMomentZero : ∀ E, Uniform2 E → (familyMap E).mean2 = 0 := fun E hE =>
    (first_moment_zero_closed_under_smul w.A).coneSum fun α _ => (J α).mean _ (nondegenerate_component3 (X := fun α ω => E ω α) hE α)
  have hy₀ : ∀ E, Uniform2 E → ∃ y₀, IsRat w.d y₀ (S ^ c₂) (g.β * S ^ c₂) ∧ dist y₀ (familyMap E) ≤ (S ^ c₁)⁻¹ :=
    fun E hE => hC w sc g S z hScaleCondition σ hσ a ha q hProductLeQ hqz J (fun α ω => E ω α) hE
  have hXEachNondegenerate : ∀ k, Uniform2 (X k) := (nondegenerate_family_iff.mp hX).1
  have hXI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  let equiv_refl : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → ∀ α : σ, ZMod (q α)) :=
    { toFun := fun F i α => F (α, i), invFun := fun G k => G k.2 k.1,
      left_inv := fun F => rfl, right_inv := fun G => rfl }
  let xSlices : Fin N → SampleDomain → ∀ α : σ, ZMod (q α) := fun i ω α => X (α, i) ω
  have hXs : Uniform2 fun ω i => xSlices i ω := hX.comp (uniform_fibers_equiv equiv_refl)
  have hSlicesNondegenerate : ∀ i, Uniform2 (xSlices i) := (nondegenerate_family_iff.mp hXs).1
  obtain ⟨indexFamily, I, hId, hDepends⟩ := mutuallyIndep.exists_injective_variable_code (nondegenerate_family_iff.mp hXs).2
  let renamedX : Fin N → SampleDomain → ∀ α : σ, ZMod (q α) := fun i => rename2 indexFamily (xSlices i)
  let unitFamily : Fin N → SampleDomain → Unit := fun _ _ => ()
  let unitProductEquiv : (Fin N → ∀ α : σ, ZMod (q α)) ≃ (Fin N → (∀ α : σ, ZMod (q α)) × Unit) :=
    { toFun := fun G i => (G i, ()), invFun := fun G i => (G i).1,
      left_inv := fun G => rfl, right_inv := fun G => rfl }
  have hRenamedNondeg : Uniform2 fun ω i => renamedX i ω := hXs.rename2 indexFamily
  have hU : Uniform2 fun ω i => (renamedX i ω, unitFamily i ω) := hRenamedNondeg.comp (uniform_fibers_equiv unitProductEquiv)
  have hIn : ∀ i, DependsOn (pair2 (renamedX i) (unitFamily i)) (I i : Set CoordSlot) := fun i ω ω' h =>
    Prod.ext (hDepends i h) rfl
  obtain ⟨y, hyR, -, hyAux, -⟩ := exists_orthogonal_approximants w familyMap hFamilyMapEqv hFamilyMapMomentZero hy₀ hN1 renamedX unitFamily hU I hIn hId
  have hFamilySumEq : w.stackedOutput N J X = coneSum Finset.univ fun i => familyMap (xSlices i) :=
    finsetBoxSum_prod_split w hXI (fun k => (J k.1).Y (X k))
      (fun k => ⟨(J k.1).mean _ (hXEachNondegenerate k), (J k.1).fix _ (hXEachNondegenerate k)⟩)
  have hg : (coneSum Finset.univ fun i => familyMap (renamedX i)) = indexFamily • coneSum Finset.univ fun i => familyMap (xSlices i) := by
    rw [smul_finset_box_sum]
    congr 1
    funext i
    exact (hFamilyMapEqv indexFamily (xSlices i) (hSlicesNondegenerate i)).symm
  have hST : S ^ max c₀ (c₁ + c₂ + 8) ≤ sc.T := hM.hSPowLeT3
  obtain ⟨hDeltaNonneg, hδ1, hdist, hrange, hScaleBound⟩ :=
    tower_parameter_inequalities (N := N) (c₁ := c₁) (c₂ := c₂) hHundredLeT hHundredLeS hST hTPowMaxLeBeta hcc hN1 hNLeT
  have hR1 : (1 : ℝ) ≤ S ^ c₂ := one_le_pow₀ hS1
  obtain ⟨v, hWitness, hvAux, -⟩ := exists_rat_approx_finset_box_sum w (Finset.univ : Finset (Fin N)) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (fun _ => g.β * S ^ c₂) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) hDeltaNonneg hδ1 hR1 rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add] at hWitness hvAux
  refine ⟨indexFamily⁻¹ • v, (IsRat.g w.additionLawsExistIff hWitness indexFamily⁻¹).mono hrange hScaleBound, ?_⟩
  rw [hFamilySumEq]
  calc dist (indexFamily⁻¹ • v) (coneSum Finset.univ fun i => familyMap (xSlices i))
      = dist v (indexFamily • coneSum Finset.univ fun i => familyMap (xSlices i)) := by
        rw [← dist_smul indexFamily, smul_inv_smul]
    _ = dist v (coneSum Finset.univ fun i => familyMap (renamedX i)) := by rw [hg]
    _ ≤ dist v (coneSum Finset.univ y) + dist (coneSum Finset.univ y) (coneSum Finset.univ fun i => familyMap (renamedX i)) :=
        dist_triangle _ _ _
    _ ≤ √N * (S ^ c₁)⁻¹ + √N * (S ^ c₁)⁻¹ := add_le_add (hvAux.trans hdist) hyAux
    _ = 2 * √N * (S ^ c₁)⁻¹ := by ring

end ZetaTheory.FamilySumApprox

end
