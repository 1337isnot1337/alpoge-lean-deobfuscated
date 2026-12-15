/- Reading edition
Establishes a per-copy lower bound on the Gram pairing between gathered base and shifted
profiles by the squared norm of the base gathered term minus an inverse-power error.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopyFrameProfileBounds
public import P.Zeta.R.ReducedModulusAdmissibility
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.G.GatheredProfileGeometry
public import P.ZeroEstimates.R.RenamedLevelPlaceEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.AuxiliaryBounds12.ExponentBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem index_lt_site_depth {E : ZeroDensityData2 L} (F : E.CopyFrame) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  have hq : 0 < (E.index7 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.hIndexLt4; omega) hm
  show F.i < F.i + (E.index7 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.index7 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem single_copy_gram_ge_sq_norm (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, ∀ j : Fin F.M,
      norm2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) ^ 2 - (E.Z ^ k)⁻¹ ≤
        pairing2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) := by
  intro k
  obtain ⟨c₁, hc₁⟩ := CopyFramePrelims.exists_bound_admissible_extension (L := L)
  refine ⟨c₁ + k + 6, ?_⟩
  intro E hE F j
  classical
  have hcR : c₁ + k + 6 ≤ E.depth6 := hE.1
  have hZc : E.Z ^ (c₁ + k + 6) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.hOneLeM6
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ZetaTheory.IsAdmissibleExtension E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXs : Uniform2 (fun ω k' => F.coords3 k' ω) :=
    Locality.nondegenerate_snd_of_pair (E := F.X) (E' := fun ω k' => F.coords3 k' ω) F.exists_uniform_multiplier_of_lifts
  have hNondegCoords : Uniform2 (F.coords3 j) := ((nondegenerate_family_iff (E := F.coords3)).mp hXs).1 j
  have hProfileResult : ∀ a : GaloisWeightFamily L, GaloisWeightFamily.On2 E.g F.m a → ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, h⟩
  set a' : GaloisWeightFamily L := E.weightLevelSet (singleDepth F.V.1 F.V.2 F.r) with ha'
  have hAlgebraicCondition : GaloisWeightFamily.On2 E.g F.m a' := SliceDecomposition.hMapLevels E fun τ' j' => by
    simp only [singleDepth]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  have hsum : F.s = F.y + a' := by
    have hV := index_lt_site_depth F
    funext τ' k' μ
    simp only [CopyFrame.s, CopyFrame.y, ha', ZeroDensityData2.weightLevelSet, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [singleDepth]
    split_ifs <;> simp_all <;> omega
  have hPairModelF := hProfileResult _ (CopyFramePrelims.bounded_profile_on_y F)
  have hPairModelShift := hProfileResult _ hAlgebraicCondition
  have hTs : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m (F.y + a') := hsum ▸ hProfileResult _ (CopyFramePrelims.bounded_profile_on_s F)
  set u := E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j) with hu
  set v := E.ℛ.evalOrZero a' F.q₁ (F.coords3 j) with hWitness
  set s' := E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j) with hs'
  have hd : dist (u ⊞₂ v) s' ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm, hs', hsum]
    exact ZetaTheory.RealizationSystem.dist_gather_add_box_le E.ℛ (by omega) hPairModelF hPairModelShift hTs hq₁ hNondegCoords
  have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 u v :=
    ZetaTheory.RealizationSystem.gram_gather_gather_lower_bound E.ℛ (by omega) hPairModelF hPairModelShift hq₁ hq₁ hNondegCoords hNondegCoords
  have hInnerBoxLeft := inner_box_left_of_compatible u u v
  have hInnerSelf := inner_self u
  have hlip := inner_sub_le_norm_mul_dist u (u ⊞₂ v) s'
  have hNormUSqBound : norm2 u ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T :=
    ZetaTheory.RealizationSystem.norm_gather_sq_le2 E.ℛ (by omega) (by omega) hPairModelF hq₁ hNondegCoords
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega : c₁ + k + 6 ≠ 0)).trans hZc
  have hCardDLeZ : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
    have h1 : (Fintype.card E.w.D : ℝ) ≤ 5 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 5)).le
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le)
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
  have hNormUNonneg : 0 ≤ norm2 u := normOf_nonneg u
  have hNormUBound : norm2 u ≤ 1 + 2 * E.sc.T ^ 2 := by
    have h1 : norm2 u ^ 2 ≤ 2 * E.sc.T ^ 2 := hNormUSqBound.trans (by nlinarith [hCardDLeZ, hZT])
    nlinarith
  have hETSqNonneg : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0 (sq_nonneg _)
  have hErrorLeInvZPow : E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have hZPowPos : 0 < E.Z ^ k := pow_pos (by linarith) k
    rw [inv_eq_one_div, le_div_iff₀ hZPowPos]
    have h1 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT k
    have h2 : 2 + 2 * E.sc.T ^ 2 ≤ 4 * E.sc.T ^ 2 := by nlinarith
    have h3 : 4 * E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.depth6 := by
      calc 4 * E.sc.T ^ (k + 4) ≤ E.sc.T * E.sc.T ^ (k + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = E.sc.T ^ (k + 5) := by ring
        _ ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : E.sc.e * E.sc.T ^ E.depth6 ≤ 1 := by
      rw [← le_div_iff₀ (pow_pos (by linarith) _), one_div]
      exact he
    calc E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) * E.Z ^ k
        ≤ E.sc.e * E.sc.T ^ 2 * (4 * E.sc.T ^ 2) * E.sc.T ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hETSqNonneg) h1 hZPowPos.le (mul_nonneg hETSqNonneg (by positivity))
      _ = E.sc.e * (4 * E.sc.T ^ (k + 4)) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.depth6 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := h4
  have hNormMulDistBound : norm2 u * dist (u ⊞₂ v) s' ≤ (1 + 2 * E.sc.T ^ 2) * (E.sc.e * E.sc.T ^ 2) :=
    mul_le_mul hNormUBound hd dist_nonneg (by positivity)
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameShift.AuxiliaryBounds12.ExponentBounds

end
