/- Reading edition
Establishes balancedness of residue addition maps and derives explicit changes in
approximation parameters under restriction and change of modulus.
-/

module
public import P.Zeta.R.RationalPerturbationPathEstimates
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.ModulusTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}
variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem balanced_residue_add (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    isBalancedMap fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => liftAdd a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // liftAdd a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [liftAdd]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [liftAdd] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem balanced_residue_add_swap (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    isBalancedMap fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => liftAdd a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // liftAdd a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [liftAdd]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [liftAdd] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem card_pi_zmod_eq_prod (q : σ' → ℕ) [∀ α, NeZero (q α)] :
    (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp [ZMod.card]

omit [DecidableEq σ'] in
theorem one_le_prod_moduli (q : σ' → ℕ) [∀ α, NeZero (q α)] : (1 : ℝ) ≤ ∏ α, (q α : ℝ) := by
  have h : 0 < ∏ α, q α := Finset.prod_pos fun α _ => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have : (1 : ℝ) ≤ ((∏ α, q α : ℕ) : ℝ) := by exact_mod_cast h
  simpa using this

namespace ScaleConditions2

variable {S S₁ δ : ℝ}

theorem scaled_quartic_log_le_sixth (hr : ScaleConditions2 S S₁ δ) : 2 * 10 ^ 9 * (2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, hOneLe23, -⟩ := hr.exists_generated_comparable
  have hS₁ := hr.hBase3
  have h2 : 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 6 := by
    have : (2 * 10 ^ 9 * (2 * 10 ^ 6) : ℝ) ≤ S₁ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
      _ = S₁ ^ 6 := by ring
  have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.log S by linarith)
  linarith

theorem scaled_quintic_log_le_sixth (hr : ScaleConditions2 S S₁ δ) : 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, hOneLe23, -⟩ := hr.exists_generated_comparable
  have hS₁ := hr.hBase3
  have h2 : 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ S₁ by linarith)
      (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
    calc 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
      _ = S₁ ^ 6 := by ring
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end ScaleConditions2

theorem witt_inputs_restrict {S S₁ δ : ℝ} (hr : ScaleConditions2 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁)
    (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2) {y : StructuralData w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (restrict2 ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) hX.1
  have hPairNondeg20 : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hind.symm⟩
  rw [show restrict2 ρ q' y = push (swapLiftModulusFamily ρ q' y) from rfl, push_apply_of_nondegenerate_pair _ X U hPairNondeg20]
  obtain ⟨h1, hDerivAux11, hS, hDeltaLower3, hinv, hOneLe23, -⟩ := hr.exists_generated_comparable
  have hδ1 := hr.hInvLeOne
  have hLogBound28 := hr.four_mul_pow_six_mul_log_le_half
  have h4 := hr.scaled_quartic_log_le_sixth
  have h5 := hr.scaled_quintic_log_le_sixth
  have hS₁ := hr.hBase3
  have hShiftLift2 := nondegenerate_comp_balanced (balanced_residue_add_swap (q := q) q') (pair2 X U) hPairNondeg20
  have hSndLoc : Loc fun o => (pair2 X U o).2 := hPairNondeg20.1.comp Prod.snd
  have hEntropyLe4 : H (fun o => (pair2 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [Uniform2.H hU, card_pi_zmod_eq_prod]
    exact hH
  have hη : 1 / (8 * S₁) ≤ δ := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hδ
  have hA := approx_add_smul_partition hr (h _ hShiftLift2) hR (by linarith) ρ hρ hSndLoc hσ hSigmaLeSOne hEntropyLe4 hinv hδ1
  have hLogNonneg16 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaLower3]; linarith)
  have hRhoNonneg : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hRhoSigma : 0 ≤ (ρ : ℝ) * σ := mul_nonneg hRhoNonneg (by linarith)
  have hRhoTermNonneg : 0 ≤ (ρ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg hRhoSigma hLogNonneg16
  have hRhoDelta : 0 ≤ (ρ : ℝ) * δ := mul_nonneg hRhoNonneg hDeltaLower3.le
  have h6 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hP := approx_stabilizer_proj hr hA (by linarith) (by linarith) hX.1 hη hδ1
  exact Setup2.PathApproximation.mono _ hP (by linarith) (by linarith) (by linarith)

theorem witt_inputs_change_modulus {S S₁ δ : ℝ} (hr : ScaleConditions2 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : StructuralData w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (changeModulus θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_nondegenerate_indep (∀ α, ZMod (q' α)) hX.1
  have hPairNondeg20 : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hind.symm⟩
  rw [show changeModulus θ q' y = push (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y)) from rfl, push_apply_of_nondegenerate_pair _ X U hPairNondeg20]
  obtain ⟨h1, hDerivAux11, hS, hDeltaLower3, hinv, hOneLe23, -⟩ := hr.exists_generated_comparable
  have hδ1 := hr.hInvLeOne
  have hLogBound28 := hr.four_mul_pow_six_mul_log_le_half
  have h4 := hr.scaled_quartic_log_le_sixth
  have h5 := hr.scaled_quintic_log_le_sixth
  have hS₁ := hr.hBase3
  have hShiftLift2 := nondegenerate_comp_balanced (balanced_residue_add (q := q) q') (pair2 X U) hPairNondeg20
  have hLogQ := one_le_prod_moduli q
  have hLogQPrime := one_le_prod_moduli q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have hLogProdQNonneg : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg hLogQ
  have hLogProdQPrimeNonneg : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg hLogQPrime
  have hFstLoc : Loc fun o => (pair2 X U o).1 := hPairNondeg20.1.comp Prod.fst
  have hZ2 : Loc fun o => (pair2 X U o).2 := hPairNondeg20.1.comp Prod.snd
  have hFstEntropy : H (fun o => (pair2 X U o).1) ≤ σ ^ 2 := by
    show H X ≤ σ ^ 2
    rw [Uniform2.H hX, card_pi_zmod_eq_prod]
    linarith
  have hEntropyLe4 : H (fun o => (pair2 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [Uniform2.H hU, card_pi_zmod_eq_prod]
    linarith
  have hLogCardLe : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ σ ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, card_pi_zmod_eq_prod, card_pi_zmod_eq_prod]
    exact hH
  have hLogNonneg16 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaLower3]; linarith)
  have hThetaNonneg : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hThetaSigma : 0 ≤ (θ : ℝ) * σ := mul_nonneg hThetaNonneg (by linarith)
  have hThetaLogNonneg : 0 ≤ (θ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg hThetaSigma hLogNonneg16
  have hSigmaLogNonneg : 0 ≤ σ * Real.log (σ / δ) := mul_nonneg (by linarith) hLogNonneg16
  have hThetaDeltaNonneg : 0 ≤ (θ : ℝ) * δ := mul_nonneg hThetaNonneg hDeltaLower3.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hDeltaEighthLeOne : δ / 8 ≤ 1 := by linarith
  have hInvSLeDeltaEighth : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) hDerivAux11) hη
  have h6 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hTwoLeS1 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := approx_add_smul_partition hr (h _ hShiftLift2) hR (by linarith) θ hθ hZ2 hσ hSigmaLeSOne hEntropyLe4 hInvSLeDeltaEighth hDeltaEighthLeOne
  have hA2 := approx_add_smul_partition hr hA1 (by linarith) (by linarith) 2 hTwoLeS1 hFstLoc hσ hSigmaLeSOne hFstEntropy hInvSLeDeltaEighth hDeltaEighthLeOne
  rw [h2] at hA2
  have hMain := approx_add_smul_partition hr hA2 (by linarith) (by linarith) 2 hTwoLeS1 hZ2 hσ hSigmaLeSOne hEntropyLe4 hInvSLeDeltaEighth hDeltaEighthLeOne
  rw [h2] at hMain
  have hfix := (reweight 2 Prod.snd (reweight 2 Prod.fst (liftModulusFamily θ q' y))).fix (pair2 X U) hPairNondeg20
  have hSecond := approx_cut_out_in_weight hr hη hDeltaEighthLeOne hPairNondeg20 hfix 2 hTwoLeS1 hσ hSigmaLeSOne hLogCardLe hMain (by rw [h2]; linarith) (by linarith)
  rw [h2] at hSecond
  have hThird := approx_stabilizer_proj hr hSecond (by linarith) (by linarith) hX.1 hη hDeltaEighthLeOne
  exact Setup2.PathApproximation.mono _ hThird (by linarith) (by linarith) (by linarith)

end ZetaTheory.TransferCertificate.ModulusTransfer
