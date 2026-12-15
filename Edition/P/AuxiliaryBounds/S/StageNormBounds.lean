/- Reading edition
Bounds norms of stage combinations and partition elements by square roots of card times
logarithmic sizes, using norm subadditivity and log moduli bounds. It includes a card
scaling inequality.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldFactorizationScales
public import P.AuxiliaryBounds.W.WeightedRowMixturesInFixedPolar
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.B.BandConstantProfileIntegrals
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds


@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.StageNormBounds
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

theorem norm_from_zero_box_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem le_of_card_mul_le (w : Setup2 L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  nlinarith


theorem one_le_log_size (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeH2 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ (by linarith)).trans ST.hTPowLe15
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have hTCubeLower : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
  have hTPowLarge2 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (100 : ℝ) ≤ q α := by
    have := ST.hScaledDLeQ2 α
    have hProductLower : (1 : ℝ) * 1 * 1 * 100 ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem self_pairing_add_error_le_two_log (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    crossEnergy ST.scale10.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
        (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.scale10.e * ST.scale10.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hspec := scaledTowerProfile_props sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.scale10.n = sc.n := ST.hFieldsEq.2.1
  have hg : crossEnergy ST.scale10.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.scale10.n * (g.K * g.η) := selfPairing_le hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.hLogQ6 α
  have he : 100 * ST.scale10.e * ST.scale10.T ≤ 1 := by
    rw [ST.e'', ST.hFieldsEq.2.2.2.2]
    have hTCubeLower : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact hTCubeLower
  have := one_le_log_size ST α
  linarith

theorem norm_weighted_realization_le (w : Setup2 L) {sc₁ : InfiniteDepthScaling} {qq : σ → ℕ} [∀ α, NeZero (qq α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (hVanishing9 : ∀ α, w.VanishingWeights sc₁ component2 (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s' α ≤ s₀) {z : ℝ} (hg : ∀ α, crossEnergy sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z)
    (Y : ∀ α, SampleDomain → ResidueVector w.D (qq α)) (hY : Uniform2 fun ω α => Y α ω) :
    norm2 (w.weightedVanishingSum hVanishing9 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := Setup2.norm_weightedVanishingSum_sq_le w hVanishing9 hs hY
  have hsum : ∑ α, (crossEnergy sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (crossEnergy sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm2 (w.weightedVanishingSum hVanishing9 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc norm2 (w.weightedVanishingSum hVanishing9 s' Y) = √(norm2 (w.weightedVanishingSum hVanishing9 s' Y) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem norm_residue_partition_le (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) {G : SampleDomain → ST.ResidueSpace} (hG : Loc G) :
    norm2 (partitionValue w.W G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hpos : ∀ α, (0 : ℝ) < (ST.hU2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) := fun α => by
    have hQuotPos3 : (0 : ℝ) < ST.hU2 α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hHPos6 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hD0 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hloc : ∀ α, Real.log ((ST.hU2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ≤
      4 * Real.log (q α) := by
    intro α
    have hT40GeOne : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have hTPowLarge2 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hTCubeLower : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have hHPos6 : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have hQuotPos3 : (0 : ℝ) ≤ ST.hU2 α := Nat.cast_nonneg _
    have hIndexLeQ : (ST.hU2 α : ℝ) ≤ q α := by nlinarith [ST.hFloorMul α]
    have hHDLeQ : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.hScaledDLeQ2 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    have hle : (ST.hU2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ (q α : ℝ) ^ 4 := by
      calc (ST.hU2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
            gcongr
        _ = (q α : ℝ) ^ 4 := by ring
    calc _ ≤ Real.log ((q α : ℝ) ^ 4) := Real.log_le_log (hpos α) hle
      _ = 4 * Real.log (q α) := by rw [Real.log_pow]; norm_num
  have hcard : (Fintype.card ST.ResidueSpace : ℝ) =
      ∏ α, ((ST.hU2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ^ Fintype.card w.D := by
    simp only [FactorizationScaleData.ResidueSpace, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.ResidueSpace) := entropy_le_log_card hG
      _ = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.hU2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) := by
          rw [hcard, Real.log_prod fun α _ => (pow_pos (hpos α) _).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by nlinarith [hq α, hloc α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm2 (partitionValue w.W G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [normFromZero_partitionElement_sq hG]; exact hH
  calc norm2 (partitionValue w.W G) = √(norm2 (partitionValue w.W G) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem norm_weighted_partition_sum_le (w : Setup2 L) {z : ℝ} {fiber3 : σ → Type} [∀ α, Fintype (fiber3 α)]
    [∀ α, Nonempty (fiber3 α)] [∀ α, DecidableEq (fiber3 α)] (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hWitness : ∀ α, Real.log (Fintype.card (fiber3 α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, ResidueVector w.D (q α) × fiber3 α → Γ α) (X : SampleDomain → ∀ α, ResidueVector w.D (q α))
    (Rx : SampleDomain → ∀ α, fiber3 α) (hU : Uniform2 (pair2 X Rx)) :
    norm2 (coneSum Finset.univ fun α => s' α • partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, SampleDomain → ResidueVector w.D (q α) × fiber3 α := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ResidueVector w.D (q α)) × (∀ α, fiber3 α)) ≃ (∀ α, ResidueVector w.D (q α) × fiber3 α) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hZNondegenerate : Uniform2 fun ω α => Z α ω := Locality.nondegenerate_comp_equiv hU e
  have hI : mutuallyIndep Z := (nondegenerate_family_iff.mp hZNondegenerate).2
  have hL : ∀ α, Loc (Z α) := fun α => ((nondegenerate_family_iff.mp hZNondegenerate).1 α).1
  have hFDeterminedByZ : ∀ α, determinedBy (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have hFLocal : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.of_determined (hL α) (hFDeterminedByZ α)
  have hC := w.toLocalExpansionData.toExt.polar_weighted_box
  have hc : ∀ α, InFixedPolar (s' α • partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ∧
      Invariant2 (Z α) (s' α • partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) := fun α =>
    ⟨hC.2.2 _ _ (polar_partitionElement (hFLocal α)), (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer (hFLocal α)).mono (hFDeterminedByZ α))⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates (h := w.toLocalExpansionData) hI hc hc
  have hper : ∀ α, norm2 (s' α • partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have hEntropyFLeZ : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := entropy_le_of_measurable (hL α) (hFDeterminedByZ α)
    have hEntropyZLeLogCard : H (Z α) ≤ Real.log (Fintype.card (ResidueVector w.D (q α) × fiber3 α)) := entropy_le_log_card (hL α)
    have hQAlphaPos : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hCardThetaPos : (0 : ℝ) < Fintype.card (fiber3 α) := by exact_mod_cast Fintype.card_pos
    have hLogProdCardEq : Real.log (Fintype.card (ResidueVector w.D (q α) × fiber3 α)) =
        (Fintype.card w.D : ℝ) * Real.log (q α) + Real.log (Fintype.card (fiber3 α)) := by
      rw [Fintype.card_prod, w.card_copy_sum, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_pos hQAlphaPos _).ne' hCardThetaPos.ne', Real.log_pow]
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have hSPrimeSqLe : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have hPartitionSqLe : norm2 (partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [normFromZero_partitionElement_sq (hFLocal α)]; linarith [hq α, hWitness α]
    rw [normOf_smul, mul_pow]
    have h0 : 0 ≤ norm2 (partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * norm2 (partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * norm2 (partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right hSPrimeSqLe h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left hPartitionSqLe (sq_nonneg _)
  have h2 : norm2 (coneSum Finset.univ fun α => s' α • partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(norm2 (coneSum Finset.univ fun α => s' α • partitionValue w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

end ZeroEstimates.Field.Quantitative2.StageNormBounds
