/- Reading edition
Bounds successive moduli by the initial modulus and logarithmic copy space cardinalities
by Z⁸, then establishes smallness of every augmented tail.
-/

module

public import P.Zeta.G.GatheredUTails
public import P.Zeta.G.GatheredUAndPartitionFlatSubcone
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Zeta.G.GatherConcentrationEstimates
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms.UniformBounds4
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem modulus_le_initial {E : ZeroDensityData2 L} (F : E.DescentStepData) : ∀ k ≤ F.S.r, F.S.N k ≤ F.S.N 0 := by
  have hP0 : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    rw [Local2.ModularCascade.ScaleConditions.matrix_agree F.S k (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.pow_pos hP0))

theorem log_card_digit_space_le (E : ZeroDensityData2 L) (F : E.DescentStepData) (k : ℕ) (hk : k ≤ F.S.r) :
    Real.log (Fintype.card (ResidueVector E.w.D (F.S.N k))) ≤ E.Z ^ 8 := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have hPowLeZ : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hNLeTop : F.S.N k ≤ E.top :=
    (modulus_le_initial F k hk).trans ((Nat.le_mul_of_pos_right _ hOneLeUpsilon).trans F.top_le)
  have hNPos : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (F.S.N k))
  have hcard : (Fintype.card (ResidueVector E.w.D (F.S.N k)) : ℝ) = (F.S.N k : ℝ) ^ Fintype.card E.w.D := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rw [hcard, Real.log_pow]
  have hLogNLe : Real.log (F.S.N k) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    rw [← Real.log_pow]
    apply Real.log_le_log hNPos
    calc (F.S.N k : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hNLeTop
      _ = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [ZeroDensityData2.top]
  have hCardLogLe : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) hPowLeZ).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLogPNonneg : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have hZLeZPowSix : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hOneLeZ (by norm_num)
  have hTwoZ6Le : 2 * E.Z ^ 6 ≤ E.Z ^ 8 := by
    have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.hundred_le]
    have hZ6Nonneg : 0 ≤ E.Z ^ 6 := by positivity
    have : E.Z ^ 8 = E.Z ^ 6 * E.Z ^ 2 := by ring
    rw [this]
    nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k)
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) := by gcongr
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by gcongr
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 8 := by linarith

theorem augmented_tail_small (hH : Quantitative2.BandApproximantExists L) : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    ∀ j < F.S.r, Small2 E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := BoundaryTerms.flat (L := L) hH
  obtain ⟨c₂, h₂⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) 8
  refine ⟨max c₁ c₂, fun E hE F j hj => ?_⟩
  obtain ⟨𝒦, hKSpec, hR, -⟩ := h₁ E (hE.mono (le_max_left _ _)) F
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hRLeZ8 : (F.S.r : ℝ) ≤ E.Z ^ 8 := by
    have : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.hMPrimeLeZ
    exact this.trans (le_self_pow₀ hOneLeZ (by norm_num))
  have hu := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  have hNondeg10 : Uniform2 fun ω (i : Fin F.S.r) => F.X.X' i ω := Locality.nondegenerate_fst_of_pair hu
  have hUV := Locality.nondegenerate_snd_of_pair hu
  have hU : Uniform2 fun ω => F.X.U ω := Locality.nondegenerate_snd_of_pair hUV
  have hidx : ∀ i : Fin (F.S.r - (j + 1)), (i : ℕ) + (j + 1) < F.S.r := fun i => by
    have := i.isLt
    omega
  have hSigmaLe : ∀ k : Fin F.S.r, (E.A)⁻¹ * (F.σ k).toNNReal ≤ 1 := by
    intro k
    have hσ : (F.σ k).toNNReal ≤ E.A := Real.toNNReal_le_toNNReal (F.sigma_le k)
    rcases eq_or_ne E.A 0 with h0 | h0
    · simp [h0]
    · calc (E.A)⁻¹ * (F.σ k).toNNReal ≤ (E.A)⁻¹ * E.A := by gcongr
        _ = 1 := inv_mul_cancel₀ h0
  have ht := h₂ E (hE.mono (le_max_right _ _)) (ν := Fin (F.S.r - (j + 1))) (μ := Fin F.S.r) F.m'
    (fun i => F.e ((i : ℕ) + (j + 1))) (fun _ => F.S.sizeBound3)
    (fun i ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)
    (fun k => ResidueVector E.w.D (F.S.N k)) (fun k ω => F.X.X' k ω)
    (fun _ => 1) (fun k => (E.A)⁻¹ * (F.σ k).toNNReal)
    (by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) hRLeZ8)
    (by rw [Fintype.card_fin]; exact hRLeZ8)
    (fun i => ⟨le_trans F.hOneLeM6 F.mLeN, F.hMPrimeLeN, F.hMPrimeLeZ, Auxiliary28.AdjacentStep.profile_on_grid F _, F.hUpperAdmissible⟩)
    (fun i => ((nondegenerate_family_iff (E := fun (i : Fin F.S.r) ω => F.X.U ω i)).1 hU).1 ⟨_, hidx i⟩)
    (fun k => ((nondegenerate_family_iff (E := fun (i : Fin F.S.r) ω => F.X.X' i ω)).1 hNondeg10).1 k)
    (fun k => log_card_digit_space_le E F k k.isLt.le) (fun _ => le_rfl) hSigmaLe
  have heq : wt F j = (coneSum Finset.univ fun i : Fin (F.S.r - (j + 1)) =>
        (1 : ℝ≥0) • E.ℛ.evalOrZero (F.e ((i : ℕ) + (j + 1))) F.S.sizeBound3 (fun ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)) ⊞₂
      coneSum Finset.univ fun k : Fin F.S.r => ((E.A)⁻¹ * (F.σ k).toNNReal) • partitionValue E.w.W (F.X.X' k) := by
    unfold wt hTLeL
    congr 1
    · rw [DigitPartitionGeometry.box_sum_range_eq_fin hKSpec (fun i hi => hR _ (by omega))]
      refine DigitPartitionGeometry.finsetBoxSum_congr (fun i _ => ?_)
      rw [one_smul, gatheredUTerm, dif_pos (hidx i)]
    · rw [DescentStepData.profileTower, DigitPartitionGeometry.smul_box_sum]
      refine DigitPartitionGeometry.finsetBoxSum_congr (fun k _ => ?_)
      rw [smul_smul]
  rw [heq]
  exact ht.1

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms.UniformBounds4

end
