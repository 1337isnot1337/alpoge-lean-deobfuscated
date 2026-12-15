/- Reading edition
Combines scale-parameter ratio bounds to lift a nondegenerate residue sample to the top
modulus with low-digit mismatch probability at most τ/16 and inverse-power distance
between gathered elements.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.M.MixedRadixLiftApproximationDescent
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.Zeta.G.GatheredPointLiftStability
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ModulusLiftHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ModulusAssembly

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem card_and_scale_bounds (E : ZeroDensityData2 L) (hcR : 2 ≤ E.depth6) (hZT : E.Z ≤ E.sc.T) :
    16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ ∧ (100 : ℝ) ≤ E.Υ ∧ E.sc.lo ≤ (E.Υ : ℝ) ∧ 1 ≤ E.sc.lo := by
  have hOneLeT13 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hW := E.width_params_exist.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT13) hW.2.2.1
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT13
  have hBetaTSqLeLo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ hOneLeBetaT hcR).trans hW.2.2.2.1
  have hOneLeLo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ hOneLeBetaT) hBetaTSqLeLo
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [ZeroDensityData2.Υ, Nat.cast_pow]; exact E.hLoLower
  have hLoLeUpsilon : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ hOneLeLo (by norm_num)).trans hLoSqLeUpsilon
  have hsq : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ 2 := le_self_pow₀ hOneLeBetaT (by norm_num)
  have hTLeBetaT : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.primeBound) _
    exact_mod_cast (h1.le.trans h2)
  have hCardDLeT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hBetaPos : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul hInvBetaLeTau (hBetaTSqLeLo.trans hLoLeUpsilon) (by positivity) E.sc.tauPos.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.hundred_le_T]) (by linarith)
  exact ⟨by linarith, by linarith [E.sc.hundred_le_T], hLoLeUpsilon, hOneLeLo⟩

theorem ratio_sub_omega_le_tau_div_16 {d τ Υ q Ω p : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (hTauRatio : 16 * d ≤ τ * Υ) (hUpsilonLarge : 1 ≤ Υ)
    (hq : 0 < q) (hQLt2 : q - Ω ≤ p) (hp : 0 ≤ p) (hOmegaEstimate : p * Υ ^ 2 ≤ q) : d * (q - Ω) / q ≤ τ / 16 := by
  rw [div_le_iff₀ hq]
  have e1 : d * (q - Ω) ≤ d * p := mul_le_mul_of_nonneg_left hQLt2 hd
  have e2 : 16 * d * p ≤ τ * Υ * p := mul_le_mul_of_nonneg_right hTauRatio hp
  have hTauPUpsilonProdNonneg : 0 ≤ τ * p * (Υ * (Υ - 1)) := mul_nonneg (mul_nonneg hτ.le hp) (mul_nonneg (by linarith) (by linarith))
  have hMulLe51 : τ * (p * Υ ^ 2) ≤ τ * q := mul_le_mul_of_nonneg_left hOmegaEstimate hτ.le
  linear_combination e1 + e2 / 16 + hTauPUpsilonProdNonneg / 16 + hMulLe51 / 16

theorem ratio_sub_top_le_tau_div_16 {d τ Υ q t s : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (hTauRatio : 16 * d ≤ τ * Υ) (hq : 0 ≤ q)
    (ht : 0 < t) (htSpec : t - s ≤ q) (hqt : q * Υ ≤ t) : d * (t - s) / t ≤ τ / 16 := by
  rw [div_le_iff₀ ht]
  have e1 : d * (t - s) ≤ d * q := mul_le_mul_of_nonneg_left htSpec hd
  have e2 : 16 * d * q ≤ τ * Υ * q := mul_le_mul_of_nonneg_right hTauRatio hq
  have hMulLe51 : τ * (q * Υ) ≤ τ * t := mul_le_mul_of_nonneg_left hqt hτ.le
  linear_combination e1 + e2 / 16 + hMulLe51 / 16

theorem low_le {y lo Υ q Ω p : ℝ} (hlo : lo ≤ Υ) (hLoNonneg : 0 ≤ lo) (hUpsilonLarge : 100 ≤ Υ) (hYLeQ : y * Υ ^ 2 ≤ q)
    (hQLt2 : q - Ω ≤ p) (hOmegaEstimate : p * Υ ^ 2 ≤ q) (hq : 0 < q) (hOmegaNonneg : 0 ≤ Ω) : y * lo ≤ Ω := by
  rcases le_or_gt 0 y with hy | hy
  · have hUpsilonNonneg : 0 ≤ Υ := by linarith
    have hYLoUpsilonLeQ : y * lo * Υ ≤ q := by
      have : y * lo * Υ ≤ y     * Υ ^ 2 := by
        rw [mul_assoc, sq];     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo hUpsilonNonneg) hy
      exact this.trans hYLeQ
    have hUpsilonSqPos : 0 < Υ ^ 2 := by positivity
    have e1 : y * lo * Υ ^ 2    ≤ q * Υ := by
      rw [sq, ← mul_assoc];     exact mul_le_mul_of_nonneg_right hYLoUpsilonLeQ hUpsilonNonneg
    have f1 : (q - Ω) * Υ ^     2 ≤ p * Υ ^ 2 := mul_le_mul_of_nonneg_right hQLt2 (sq_nonneg _)
    have f2 : 0 ≤ q * (Υ ^ 2    - Υ - 1) := mul_nonneg hq.le (by nlinarith)
    have e2 : q * Υ ≤ Ω * Υ     ^ 2 := by linear_combination f1 + hOmegaEstimate + f2
    exact le_of_mul_le_mul_right (e1.trans e2) hUpsilonSqPos
  · have : y * lo ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hy.le, hLoNonneg⟩)
    linarith

end ZetaTheory.ZeroDensityData2.ModulusLiftHelpers

namespace ZetaTheory.ZeroDensityData2.LiftToTopModulus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ModulusAssembly ModulusLiftHelpers

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_top_lift_close_gathered : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.highDigitStable m r (E.Z ^ k')⁻¹ a → ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q), E.AdmissibleModulus m r q →
        q * E.Υ ≤ E.top → Uniform2 X →
        ∃ Y : SampleDomain → ResidueVector E.w.D E.top, Uniform2 Y ∧ prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r X o) ≤ E.sc.τ / 16 ∧
          dist (E.restrictedGather a q X) (E.restrictedGather a E.top Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k₁, c₁, hC⟩ := MixedRadixDescent.field_point_ext_of_base_change (L := L) (k + 1)
  refine ⟨k₁ + 1, c₁ + k + k₁ + 10, ?_⟩
  intro E hE m r a hm hMoment hmn ha hr hRT q _ X hs hUpsilonBound hX
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeT13 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega : c₁ + k + k₁ + 10 ≠ 0)).trans hE.2.1
  have hcR : c₁ + k + k₁ + 10 ≤ E.depth6 := hE.1
  have hWithinBoundsSeven : E.withinBounds 7 := hE.mono (by omega)
  have hPPowPos : 0 < E.P ^ r := pow_pos (lt_of_lt_of_le (by norm_num) E.primeBound) r
  haveI : NeZero (E.P ^ r) := ⟨hPPowPos.ne'⟩
  have hrLeCeilZFifth : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have hZCubeLeFifth : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    exact_mod_cast hr.trans (hZCubeLeFifth.trans (Nat.le_ceil _))
  obtain ⟨hTauRatio, hParamBound7, hLoLeUpsilon, hOneLeLo⟩ := card_and_scale_bounds E (by omega) hZT
  have hOneLeUpsilon : 1 ≤ E.Υ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ E.Υ)
  have hPPowLeQ : E.P ^ r ≤ q := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)) hs.2.1
  have hQLeTop : q ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hUpsilonBound
  obtain ⟨Ω, hOmegaDef⟩ : ∃ Ω, Ω = E.P ^ r * (q / E.P ^ r) := ⟨_, rfl⟩
  have hOmegaLeQ : Ω ≤ q := hOmegaDef ▸ Nat.mul_div_le q _
  have hQLt2 : q < Ω + E.P ^ r := by
    have h1 := Nat.div_add_mod q (E.P ^ r)
    have h2 := Nat.mod_lt q hPPowPos
    rw [hOmegaDef]; linarith
  have hOmegaNonneg : 0 < Ω := hOmegaDef ▸ Nat.mul_pos hPPowPos (Nat.div_pos hPPowLeQ hPPowPos)
  have hPPowDvdOmega : E.P ^ r ∣ Ω := hOmegaDef ▸ Dvd.intro _ rfl
  have hOmegaLeTop : Ω ≤ E.top := hOmegaLeQ.trans hQLeTop
  obtain ⟨M, hMDef⟩ : ∃ M, M = E.top / Ω := ⟨_, rfl⟩
  have hOmegaMulMLeTop : Ω * M ≤ E.top := hMDef ▸ Nat.mul_div_le _ _
  have hTopLtNextMultiple : E.top < Ω * M + Ω := by
    have h1 := Nat.div_add_mod E.top Ω
    have h2 := Nat.mod_lt E.top hOmegaNonneg
    rw [hMDef]; linarith
  have hMPos : 0 < M := hMDef ▸ Nat.div_pos hOmegaLeTop hOmegaNonneg
  haveI : NeZero Ω := ⟨hOmegaNonneg.ne'⟩
  haveI : NeZero M := ⟨hMPos.ne'⟩
  haveI : NeZero (Ω * M) := ⟨(Nat.mul_pos hOmegaNonneg hMPos).ne'⟩
  have hPPowDvdTop : E.P ^ r ∣ E.top := pow_dvd_pow _ hrLeCeilZFifth
  have hqr : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hQSubOmegaLe : (q : ℝ) - Ω ≤ ((E.P ^ r : ℕ) : ℝ) := by
    have : (q : ℝ) < Ω + ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast hQLt2
    linarith
  have hPPowMulUpsilonSqLeQ : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have hQMulUpsilonLeTop : (q : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hUpsilonBound
  have hRealOmegaLeQ : (Ω : ℝ) ≤ q := by exact_mod_cast hOmegaLeQ
  have hTopSubProductLeOmega : (E.top : ℝ) - ((Ω * M : ℕ) : ℝ) ≤ Ω := by
    have : (E.top : ℝ) < ((Ω * M : ℕ) : ℝ) + Ω := by exact_mod_cast hTopLtNextMultiple
    linarith
  have hRealTopPos : (0 : ℝ) < E.top := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne E.top))
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hUpsilonNonneg : (0 : ℝ) ≤ E.Υ := Nat.cast_nonneg _
  have hCastPPowNonneg : (0 : ℝ) ≤ ((E.P ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (Fintype.card E.w.D : ℝ) * ((q : ℝ) - Ω) / q ≤ E.sc.τ / 16 :=
    ratio_sub_omega_le_tau_div_16 hCardNonneg E.sc.tauPos hTauRatio (by linarith) hqr hQSubOmegaLe hCastPPowNonneg hPPowMulUpsilonSqLeQ
  have hB : (Fintype.card E.w.D : ℝ) * ((E.top : ℝ) - ((Ω * M : ℕ) : ℝ)) / E.top ≤ E.sc.τ / 16 :=
    ratio_sub_top_le_tau_div_16 hCardNonneg E.sc.tauPos hTauRatio hqr.le hRealTopPos (hTopSubProductLeOmega.trans hRealOmegaLeQ) hQMulUpsilonLeTop
  have hYPowMulLoLeOmega : E.sc.Y ^ m * E.sc.lo ≤ (Ω : ℝ) :=
    low_le hLoLeUpsilon (by linarith) hParamBound7 hs.1 hQSubOmegaLe hPPowMulUpsilonSqLeQ hqr (Nat.cast_nonneg _)
  have hQAdmissible : IsAdmissibleExtension E.w E.sc m q :=
    isAdmissibleExtension_of_bounds E hWithinBoundsSeven (Nat.pos_of_ne_zero (NeZero.ne q)) hQLeTop (hYPowMulLoLeOmega.trans hRealOmegaLeQ)
  have hOmegaAdmissible : IsAdmissibleExtension E.w E.sc m Ω := isAdmissibleExtension_of_bounds E hWithinBoundsSeven hOmegaNonneg hOmegaLeTop hYPowMulLoLeOmega
  have hOmegaLeProduct : Ω ≤ Ω * M := Nat.le_mul_of_pos_right _ hMPos
  have hProductAdmissible : IsAdmissibleExtension E.w E.sc m (Ω * M) :=
    isAdmissibleExtension_of_bounds E hWithinBoundsSeven (Nat.mul_pos hOmegaNonneg hMPos) hOmegaMulMLeTop (hYPowMulLoLeOmega.trans (by exact_mod_cast hOmegaLeProduct))
  have hTopAdmissible : IsAdmissibleExtension E.w E.sc m E.top :=
    isAdmissibleExtension_of_bounds E hWithinBoundsSeven (Nat.pos_of_ne_zero (NeZero.ne _)) le_rfl (hYPowMulLoLeOmega.trans (by exact_mod_cast hOmegaLeTop))
  obtain ⟨firstLift, _, _, f₁, hf₁⟩ := RealizationSystem.exists_smaller_modulus_coupling_map (D := E.w.D) hOmegaLeQ
  obtain ⟨secondLift, _, _, f₂, hf₂⟩ := RealizationSystem.exists_larger_modulus_coupling_map (D := E.w.D) hOmegaMulMLeTop
  obtain ⟨G, hG, hind⟩ := RealizationSystem.exists_nondegenerate_indep_family (fun _ : Fin 1 => X) (fun _ => hX.1)
    (firstLift × (ResidueVector E.w.D M × (secondLift × ResidueVector E.w.D (E.complementModulus r))))
  have hXGPairNondeg : Uniform2 (pair2 X G) :=
    TowerApproximation.nondegenerate_pair_linear_forms hX hG (Indep.mono hind (fun ω ω' h => congrFun h 0) (TowerApproximation.factors_through_self G))
  have hXGNondeg : Uniform2 (pair2 (pair2 X (fun o => (G o).1)) (fun o => (G o).2)) :=
    Locality.nondegenerate_comp_equiv hXGPairNondeg (Equiv.prodAssoc _ _ _).symm
  obtain ⟨hFirstPairNondeg, hFirstLiftSpec⟩ := hf₁ X (fun o => (G o).1) (fun o => (G o).2) hXGNondeg
  set digitsOf : SampleDomain → ResidueVector E.w.D Ω := fun o => f₁ (X o) (G o).1 with hXAux2
  set V : SampleDomain → ResidueVector E.w.D M := fun o => (G o).2.1 with hV
  set H : SampleDomain → ResidueVector E.w.D (E.complementModulus r) := fun o => (G o).2.2.2 with hH
  have hLiftTripleNondeg : Uniform2 (pair2 (pair2 (MixedRadixDescent.lift digitsOf V) (fun o => (G o).2.2.1)) H) :=
    Locality.nondegenerate_comp_equiv hFirstPairNondeg ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (copySumJoinEquiv E.w.D Ω M) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨hSecondPairNondeg, hSecondLiftSpec⟩ := hf₂ (MixedRadixDescent.lift digitsOf V) (fun o => (G o).2.2.1) H hLiftTripleNondeg
  set liftedCopy : SampleDomain → ResidueVector E.w.D E.top := fun o => f₂ (MixedRadixDescent.lift digitsOf V o) (G o).2.2.1 with hCAgreement
  have hVPairNondeg2 : Uniform2 (pair2 V (pair2 digitsOf H)) := by
    let e : ResidueVector E.w.D Ω × (ResidueVector E.w.D M × (secondLift × ResidueVector E.w.D (E.complementModulus r))) ≃
        (ResidueVector E.w.D M × (ResidueVector E.w.D Ω × ResidueVector E.w.D (E.complementModulus r))) × secondLift :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2)), x.2.2.1)
        invFun := fun y => (y.1.2.1, (y.1.1, (y.2, y.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Locality.nondegenerate_fst_of_pair (E' := fun o => (G o).2.2.1) (Locality.nondegenerate_comp_equiv hFirstPairNondeg e)
  have hPairHNondeg : Uniform2 (pair2 digitsOf H) := Locality.nondegenerate_snd_of_pair hVPairNondeg2
  have hBaseNondeg2 : Uniform2 digitsOf := Locality.nondegenerate_fst_of_pair hPairHNondeg
  have hLU : Uniform2 (MixedRadixDescent.lift digitsOf V) := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_fst_of_pair hLiftTripleNondeg)
  have hLiftNondeg : Uniform2 liftedCopy := Locality.nondegenerate_fst_of_pair hSecondPairNondeg
  set topCopy : SampleDomain → ResidueVector E.w.D E.top := E.liftWithHighMod r digitsOf H E.top with hXs
  have hTopCopyNondeg : Uniform2 topCopy := nondegenerate_top_lift E r hrLeCeilZFifth hPPowDvdOmega digitsOf H hPairHNondeg
  have hReducedDetermined : determinedBy topCopy (pair2 digitsOf H) := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hres : ∀ j, E.upper_companion r digitsOf ω j = E.upper_companion r digitsOf ω' j := fun j => by rw [upper_companion_eq, upper_companion_eq, h1]
    funext j
    simp only [topCopy, ZeroDensityData2.liftWithHighMod, hres j, h2]
  have hres : prob (fun o => E.upper_companion r topCopy o ≠ E.upper_companion r X o) ≤ E.sc.τ / 16 := by
    refine (TowerApproximation.prob_mono (fun o hNonzero => ?_)).trans (hFirstLiftSpec.trans hA)
    by_contra hc
    push_neg at hc
    exact hNonzero ((reduce_assembled_copy E r hrLeCeilZFifth digitsOf H o).trans (reduce_congr_val E r digitsOf X o hc))
  have hAdmissible : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hm, hmn, E.g, E.width_params_exist, E.hAdmit, ha⟩
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hcR
  have hτ2 : E.sc.τ / 16 ≤ E.sc.τ / 2 := by linarith [E.sc.tauPos]
  have near_identity_det_bounds : dist (E.restrictedGather a q X) (E.restrictedGather a Ω digitsOf) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.reduceFiltration_dist_le _ _).trans (E.ℛ.dist_gather_le_of_lifts_close hc1 hAdmissible hQAdmissible hOmegaAdmissible hX hBaseNondeg2 ?_)
    refine (TowerApproximation.prob_mono (fun o hNonzero => ?_)).trans (hFirstLiftSpec.trans (hA.trans hτ2))
    by_contra hc
    push_neg at hc
    exact hNonzero (galoisIntegerLift_congr_val E X digitsOf o (fun j => (hc j).symm))
  have exists_aut_indep_conjugate : dist (E.restrictedGather a (Ω * M) (MixedRadixDescent.lift digitsOf V)) (E.restrictedGather a E.top liftedCopy) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.reduceFiltration_dist_le _ _).trans (E.ℛ.dist_gather_le_of_lifts_close hc1 hAdmissible hProductAdmissible hTopAdmissible hLU hLiftNondeg ?_)
    refine (TowerApproximation.prob_mono (fun o hNonzero => ?_)).trans (hSecondLiftSpec.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    exact hNonzero (galoisIntegerLift_congr_val E _ liftedCopy o (fun j => (hc j).symm))
  have hstop : E.AdmissibleModulus m r E.top := ⟨hs.1.trans (by exact_mod_cast hQLeTop), hs.2.1.trans hQLeTop, Or.inr rfl⟩
  have hRTAtTop := hRT hstop liftedCopy H hSecondPairNondeg
  have hShiftedCopyNondeg : Uniform2 (E.liftWithHigh r liftedCopy H) := nondegenerate_top_lift E r hrLeCeilZFifth hPPowDvdTop liftedCopy H hSecondPairNondeg
  have hTaggedRowsDist : dist (E.restrictedGather a E.top (E.liftWithHigh r liftedCopy H)) (E.restrictedGather a E.top topCopy) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.reduceFiltration_dist_le _ _).trans (E.ℛ.dist_gather_le_of_lifts_close hc1 hAdmissible hTopAdmissible hTopAdmissible hShiftedCopyNondeg hTopCopyNondeg ?_)
    refine (TowerApproximation.prob_mono (fun o hNonzero => ?_)).trans (hSecondLiftSpec.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    have hr' : E.upper_companion r liftedCopy o = E.upper_companion r digitsOf o :=
      (reduce_congr_val E r liftedCopy (MixedRadixDescent.lift digitsOf V) o hc).trans (reduce_mixed_radix_lift E r hPPowDvdOmega digitsOf V o)
    have hCopyEqAtPoint : E.liftWithHigh r liftedCopy H o = topCopy o := by
      funext j
      simp only [topCopy, ZeroDensityData2.liftWithHigh, ZeroDensityData2.liftWithHighMod, hr']
    exact hNonzero (by simp only [Quantitative2.Setup2.galoisIntegerLift, hCopyEqAtPoint])
  have he1 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k₁ + 1))⁻¹ := err_mul_T_sq_le_inv_Z_pow E (by omega) hZT
  have hETSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 1))⁻¹ := err_mul_T_sq_le_inv_Z_pow E (by omega) hZT
  have hThreeLeZ : (3 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hTaggedRowsDistLe : dist (E.restrictedGather a (Ω * M) (MixedRadixDescent.lift digitsOf V)) (E.restrictedGather a E.top topCopy) ≤ (E.Z ^ k₁)⁻¹ := by
    calc dist (E.restrictedGather a (Ω * M) (MixedRadixDescent.lift digitsOf V)) (E.restrictedGather a E.top topCopy)
        ≤ dist (E.restrictedGather a (Ω * M) (MixedRadixDescent.lift digitsOf V)) (E.restrictedGather a E.top liftedCopy) +
            dist (E.restrictedGather a E.top liftedCopy) (E.restrictedGather a E.top (E.liftWithHigh r liftedCopy H)) +
            dist (E.restrictedGather a E.top (E.liftWithHigh r liftedCopy H)) (E.restrictedGather a E.top topCopy) := dist_triangle4 _ _ _ _
      _ ≤ 3 * (E.Z ^ (k₁ + 1))⁻¹ := by linarith
      _ ≤ (E.Z ^ k₁)⁻¹ := three_mul_inv_pow_succ_le hThreeLeZ k₁
  have hcan := hC E (hE.mono (by omega)) m a hm hMoment hmn ha Ω M E.top hOmegaAdmissible hProductAdmissible hTopAdmissible hOmegaMulMLeTop digitsOf V H topCopy hVPairNondeg2 hReducedDetermined
    hTopCopyNondeg hTaggedRowsDistLe
  refine ⟨topCopy, hTopCopyNondeg, hres, ?_⟩
  have h3 := three_mul_inv_pow_succ_le hThreeLeZ k
  have hpos : 0 ≤ (E.Z ^ (k + 1))⁻¹ := by positivity
  calc dist (E.restrictedGather a q X) (E.restrictedGather a E.top topCopy) ≤ dist (E.restrictedGather a q X) (E.restrictedGather a Ω digitsOf) + dist (E.restrictedGather a Ω digitsOf) (E.restrictedGather a E.top topCopy) :=
        dist_triangle _ _ _
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ZetaTheory.ZeroDensityData2.LiftToTopModulus

end
