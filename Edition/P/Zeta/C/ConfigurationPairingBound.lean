/- Reading edition
Bounds a configuration's squared norm by the state count times a tolerance, and lower
bounds its target pairing by the configuration's value minus small error.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.H.HybridAdjacentStepDistanceBound
public import P.Zeta.H.HybridInitialLowerBound
public import P.Zeta.G.GatheredProfileGeometry
public import P.Auxiliary.B.BoundedLevelsAndHeightEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem DescentStepData.norm_sq_le_card_mul_tolerance {E : ZeroDensityData2 L} (F : E.DescentStepData) (hc : 2 ≤ E.depth6) :
    norm2 F.B ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T := by
  have hFAux := F.initialSizeParams
  have hU := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
  have h3 := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair hU)
  have hX : Uniform2 (F.X.X 0) := (nondegenerate_family_iff.1 h3).1 ⟨0, by omega⟩
  exact RealizationSystem.norm_gather_sq_le2 E.ℛ (by omega) hc
    ⟨hFAux.1, hFAux.2.1, E.g, E.width_params_exist, E.hAdmit, hFAux.2.2.2.1⟩ hFAux.2.2.2.2 hX

theorem gamma_le_configuration_pairing (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 F.u) := by
  intro k
  obtain ⟨c₁, hFirstConstant⟩ := Auxiliary28.dist_nu_mixRows_succ_le hH
  obtain ⟨c₂, hSecondConstant⟩ := Auxiliary28.le_b_nu_mixRows_zero hH (k + 1)
  refine ⟨0, max (max c₁ c₂) (2 * k + 8), ?_⟩
  intro E hE F _
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hEWithinBounds : E.withinBounds (2 * k + 8) := hE.mono (le_max_right _ _)
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hZPowLeT : E.Z ^ (2 * k + 8) ≤ E.sc.T := hEWithinBounds.2.1
  have hTPos : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hZPowLeT
  have hβ : 0 < E.g.β := E.g.betaPos
  have hchain : ∀ n : ℕ, n ≤ F.r → dist (E.S.nu2 (E.A • Auxiliary28.mixRows F n)) (E.S.nu2 (E.A • Auxiliary28.mixRows F 0)) ≤
      n * (E.g.β / E.sc.T) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (E.S.nu2 (E.A • Auxiliary28.mixRows F (n + 1))) (E.S.nu2 (E.A • Auxiliary28.mixRows F 0))
          ≤ dist (E.S.nu2 (E.A • Auxiliary28.mixRows F (n + 1))) (E.S.nu2 (E.A • Auxiliary28.mixRows F n)) +
            dist (E.S.nu2 (E.A • Auxiliary28.mixRows F n)) (E.S.nu2 (E.A • Auxiliary28.mixRows F 0)) := dist_triangle _ _ _
        _ ≤ E.g.β / E.sc.T + n * (E.g.β / E.sc.T) := add_le_add (hFirstConstant E hBoundsFirst F n (by omega)) (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (E.g.β / E.sc.T) := by push_cast; ring
  have hd := hchain F.r le_rfl
  rw [Auxiliary28.u_eq_smul_mixRows_r]
  have hvol : ∀ y, E.S.volume3 (E.S.nu2 y) = 0 := fun y => (E.S.stageFactor.center_properties y y).2.1
  have hlip : |E.S.b F.B (E.S.nu2 (E.A • Auxiliary28.mixRows F F.r)) - E.S.b F.B (E.S.nu2 (E.A • Auxiliary28.mixRows F 0))| ≤
      2 * norm2 F.B * dist (E.S.nu2 (E.A • Auxiliary28.mixRows F F.r)) (E.S.nu2 (E.A • Auxiliary28.mixRows F 0)) :=
    E.S.stageFactor.abs_pairing_sub_le_norm F.B (hvol (E.A • Auxiliary28.mixRows F F.r)) (hvol (E.A • Auxiliary28.mixRows F 0))
  have hg := hSecondConstant E hBoundsSecond F
  set b := norm2 F.B with hBEq4
  set rr : ℝ := (F.r : ℝ) with hrrDef
  set d : ℝ := (Fintype.card E.w.D : ℝ) with hdDef
  have hBNonneg : 0 ≤ b := normOf_nonneg _
  have hb2 : b ^ 2 ≤ 2 * d * E.sc.T := F.norm_sq_le_card_mul_tolerance (le_trans (by omega) hEWithinBounds.1)
  have hr0 : 0 ≤ rr := Nat.cast_nonneg _
  have hRrLeZ : rr ≤ E.Z := le_trans (Nat.cast_le.2 F.r_le) F.hMPrimeLeZ
  have hDLeZ : d ≤ E.Z := by
    have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
      one_add_mul_le_pow (by norm_num) _
    have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.primeBound
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP _
    have h3 := E.pow_le
    norm_num at h1
    linarith
  have e1 : b ^ 2 * rr ^ 2 ≤ 2 * E.sc.T * E.Z ^ 3 := by
    have hRrSqLeZSq : rr ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ hr0 hRrLeZ 2
    calc b ^ 2 * rr ^ 2 ≤ (2 * d * E.sc.T) * E.Z ^ 2 := mul_le_mul hb2 hRrSqLeZSq (sq_nonneg _) (by positivity)
      _ ≤ (2 * E.Z * E.sc.T) * E.Z ^ 2 := by gcongr
      _ = 2 * E.sc.T * E.Z ^ 3 := by ring
  have e2 : 32 * E.Z ^ (2 * k + 3) ≤ E.sc.T := by
    have h5 : (32 : ℝ) ≤ E.Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hHundredLeZ 5
      norm_num at this ⊢
      linarith
    calc 32 * E.Z ^ (2 * k + 3) ≤ E.Z ^ 5 * E.Z ^ (2 * k + 3) := by gcongr
      _ = E.Z ^ (2 * k + 8) := by ring
      _ ≤ E.sc.T := hZPowLeT
  have hProductSqLeTSq : (4 * b * rr * E.Z ^ k) ^ 2 ≤ E.sc.T ^ 2 := by
    calc (4 * b * rr * E.Z ^ k) ^ 2 = 16 * (b ^ 2 * rr ^ 2) * E.Z ^ (2 * k) := by ring
      _ ≤ 16 * (2 * E.sc.T * E.Z ^ 3) * E.Z ^ (2 * k) := by gcongr
      _ = E.sc.T * (32 * E.Z ^ (2 * k + 3)) := by ring
      _ ≤ E.sc.T * E.sc.T := by gcongr
      _ = E.sc.T ^ 2 := by ring
  have hProductLeT : 4 * b * rr * E.Z ^ k ≤ E.sc.T := by
    have h0 : 0 ≤ 4 * b * rr * E.Z ^ k := by positivity
    nlinarith
  have hZPowPos : 0 < E.Z ^ k := pow_pos hZPos k
  have h1 : 2 * b * (rr * (E.g.β / E.sc.T)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [show 2 * b * (rr * (E.g.β / E.sc.T)) = E.g.β * (2 * b * rr) / E.sc.T by ring, div_le_iff₀ hTPos]
    calc E.g.β * (2 * b * rr) = E.g.β * (E.Z ^ k)⁻¹ * (2 * b * rr * E.Z ^ k) := by field_simp
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ * (E.sc.T / 2) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 * E.sc.T := by ring
  have h2 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have hZInvLeHalf : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hZPos (by norm_num)]; linarith
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (1 / 2)) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hl := (abs_le.1 hlip).1
  have hScaledDistBound : 2 * b * dist (E.S.nu2 (E.A • Auxiliary28.mixRows F F.r)) (E.S.nu2 (E.A • Auxiliary28.mixRows F 0)) ≤
      2 * b * (rr * (E.g.β / E.sc.T)) := by gcongr
  have hg' : F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.B (E.S.nu2 (E.A • Auxiliary28.mixRows F 0)) := hg
  linarith

end ZetaTheory.ZeroDensityData2

end
