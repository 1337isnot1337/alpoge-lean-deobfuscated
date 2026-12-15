/- Reading edition
Combines valuation estimates for tensor products and grid embeddings to show flat
valuations of near-integral approximating tensors on large alphabets are at least (4 − ε)
log of the alphabet size.
-/

module

public import P.Auxiliary.T.TensorWordAndGridValuationBoundsPart2
public import P.Auxiliary.W.WeightedEdgeTensorEntropyBoundsPart2
public import P.Auxiliary.A.AsymptoticRestrictionValuationCriterion
public import P.Auxiliary.G.GridDiagonalTensorLowerBoundsPart2
import P.Auxiliary.S.SecondaryExponentGrowthBoundPart2
import P.Auxiliary.I.IndeterminateValueTensorBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion AuxiliaryBounds9

private theorem val_le_of_asympRestricts_tensorPow {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y₁ Y₂ : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} {F : TensorValuation Λ} (hF : F.asympMonotoneAll)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) {a β : ℕ}
    (h : AsympRestricts GrowthClass.allFunctions S (tensor2 (scale2 a T₁) (scale2 β T₂))) :
    F.val (mkLabeled S id) ≤ a * F.val (mkLabeled T₁ id) + β * F.val (mkLabeled T₂ id) := by
  refine (TensorValuation.AsympMonotone.le' hF ((h₁.1.scale2 a).tensor2 (h₂.1.scale2 β))
    (tensor_ne_zero (tensorPow_ne_zero h₁.2 a) (tensorPow_ne_zero h₂.2 β)) h id).trans ?_
  exact (F.val_prod_le_add _ _ id).trans_eq (by rw [F.pow, F.pow])

private theorem split_flat_val_lower_bound {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ}
    {ε e b c : ℝ} {L : Fin 3 → (CellSide → Q) → ℚ} (hL : Split2 L e b)
    (hProductLeHalf : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hb : GluingValuationBound ε m q) (hm : 0 < m) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (hβ : secondaryExponentRate ε m q (ρ + 2) + 1 ≤ β) (F : Flat)
    (hF : F.asympMonotoneAll)
    (hc₁ : ∀ D : (CellSide → Q) → ℚ,
      (F.comap2 extendedGridEmbedding).val (mkLabeled (gradedFamily m D) id) ≤ F.val (mkLabeled D signedBasisVector) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u →
      (F.comap2 extendedGridEmbedding).val (mkLabeled (edgeSigmaTensor (offDiagonalPairs m) pairDist u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (mkLabeled (L 0) signedBasisVector) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hDIntegral, hD0, hDEquiv⟩ := exists_integral_nonzero_equiv (L 0)
  have h₁ : Integral (gradedFamily m D) ∧ gradedFamily m D ≠ 0 := ⟨integral_gridSum hDIntegral, gridSum_ne_zero hm hD0⟩
  have h := val_le_of_asympRestricts_tensorPow (TensorValuation.AsympMonotone.comap2 hF extendedGridEmbedding) h₁
    ⟨integral_weighted_edge_tensor, weighted_edge_tensor_ne_zero (offDiagonalPairs_nonempty hm)⟩ (asympRestricts_of_cone_bounds hL hProductLeHalf
      (fun _ _ hh p G => glued_val_le_of_comparison hb hm hh hε hu L (fun G y => (hDEquiv _ G y).ge) p G) h₁
      ⟨integral_weighted_edge_tensor, weighted_edge_tensor_ne_zero (offDiagonalPairs_nonempty hm)⟩ hε hm hβ)
  have h0 := lineDiagonal_lower_bound (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h0
  have h3 :=
    mul_le_mul_of_nonneg_left ((hc₁ D).trans_eq (by rw [hDEquiv])) (Nat.cast_nonneg (2 * m + 1))
  have h4 :=
    mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) (Nat.cast_nonneg β)
  push_cast at h h0 h3 ⊢
  linarith

theorem flat_val_approx_oppositeSideDelta_ge (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ,
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.asympMonotoneAll →
      ∀ (D : (CellSide → Q) → ℚ) (Z : (CellSide → Q) → ℤ),
      (∀ z, |(oppositeSideDelta Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (mkLabeled D signedBasisVector) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set ε' := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hMAux⟩ := ((eventually_val_glued_tensor_le hε'0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := exists_uniform_grid_bounds hm
  have hr := secondaryExponentRate_nonneg (m := m) (q := q) hε'0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈secondaryExponentRate ε' m q (ρ + 2) + 1⌉₊
  have hBetaLeRateAddTwo : (β : ℝ) ≤ secondaryExponentRate ε' m q (ρ + 2) + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ secondaryExponentRate ε' m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / ε') ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  have hTwoLeCardQ : 2 ≤ Fintype.card Q :=
    le_trans (by have := Nat.one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hOneLeCardQ : (1 : ℝ) ≤ Fintype.card Q := Nat.one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hOneLeCardQ)).2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hε'0).1 ((le_max_left _ _).trans hML)
  have hS := split_satisfies_bounds hTwoLeCardQ hE fun z => (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hOneLeCardQ (Nat.le_ceil K))
  have hV := split_flat_val_lower_bound (ρ := ρ) (β := β) hS (power_constant_le_half (by exact_mod_cast le_of_max_le_left hQ))
    hb hm hε'0.le hu (Nat.le_ceil _) F hF (fun D => (hc F).1 Q D) (hc F).2
  rw [indeterminateValues2, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hε).1 (Nat.ceil_le.1 hMAux)
  set L := Real.log (Fintype.card Q)
  have hLNonneg : 0 ≤ L := Real.log_natCast_nonneg _
  have hEpsScaleEq : 10 * ε' * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hε']; field_simp
  have hBetaMulLe := mul_le_mul_of_nonneg_right hBetaLeRateAddTwo hLNonneg
  unfold secondaryExponentRate at hBetaMulLe
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) hLNonneg, mul_nonneg hε.le hLNonneg]

end AuxiliaryTheory
