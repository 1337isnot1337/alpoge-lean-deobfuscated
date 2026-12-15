/- Reading edition
Defines a hypothesis bounding valuations of glued tensors and a gluing error term, then
combines multiplicity counts and binomial entropy estimates to bound the valuation of
boundary tensors with diagonal factors.
-/

module

public import P.Auxiliary.G.GridDiagonalTensorLowerBoundsPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace AuxiliaryBounds9

def GluingValuationBound (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellSide → Q) → ℚ) (τ : CountingAndHeightBounds (2 * m * h) k)
    (μ : ImportedHeightTransferSite (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (ExtendedGridPoint m)) (σ : ℝ), BoundedOffDiagonals F.d →
    (∀ α, F.val (mkLabeled (L 0) (target α)) ≤ σ) →
    F.val (mkLabeled (glue2 L τ) fun e => boundaryTarget (coarsenBoundary e)) +
        h * k * q * Real.log (Fintype.card Q) * diagonalCost F.d ≤
      ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev StepBounds (g k : ℕ) := {p : CountingAndHeightBounds g k × (ImportedHeightTransferSite g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def totalMultiplicity {g k : ℕ} (p : StepBounds g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_sites (g : ℕ) : Fintype.card (ImportedHeightTransferSite g) = g ^ 2 := by
  simp

theorem totalMultiplicity_le {g k : ℕ} (p : StepBounds g k) : totalMultiplicity p ≤ k * g ^ 2 := by
  refine (sum_le_card_nsmul _ _ k fun s _ => Nat.le_of_lt_succ (p.1.2 s).2).trans ?_
  rw [card_univ, card_sites, smul_eq_mul, mul_comm]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def boundaryTensorWithDiagonal (q : ℕ) (B : (Compatibility (2 * m * h) → Fin k → Q) → ℚ) :
    (ExtendedGridPoint m → (Compatibility (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensor2 (push (fun e => boundaryTarget (coarsenBoundary e)) B) (diagonal2 m (Fin (h * k * q) → Q))

noncomputable def gluingError (ε : ℝ) (q : ℕ) (p : StepBounds (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - totalMultiplicity p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem gluingError_nonneg (hε : 0 ≤ ε) (p : StepBounds (2 * m * h) k) : 0 ≤ gluingError ε q p := by
  have : (totalMultiplicity p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 := by exact_mod_cast totalMultiplicity_le p
  exact add_nonneg (div_nonneg (by nlinarith) (Nat.cast_nonneg _)) (by positivity)

theorem boundaryTensorWithDiagonal_val_le [Nonempty Q] (F : TensorValuation (ExtendedGridPoint m)) (B : (Compatibility (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (mkLabeled (boundaryTensorWithDiagonal q B) id) ≤
      F.val (mkLabeled B fun e => boundaryTarget (coarsenBoundary e)) +
        h * k * q * Real.log (Fintype.card Q) * diagonalCost F.d := by
  refine (F.val_prod_le_add _ _ id).trans (le_of_eq ?_)
  rw [F.push', val_diagonal, Function.id_comp, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow]
  push_cast
  ring

theorem sum_log_choose_le {g : ℕ} (μ : ImportedHeightTransferSite g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  refine (sum_le_card_nsmul _ _ (k * Real.log 2) fun s _ => ?_).trans (by simp)
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s))
    (by exact_mod_cast Nat.choose_le_two_pow k (μ s))

theorem glued_val_le_of_uniform_bound [Nonempty Q] (hb : GluingValuationBound ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (CellSide → Q) → ℚ)
    (p : StepBounds (2 * m * h) k) (F : TensorValuation (ExtendedGridPoint m)) (σ : ℝ) (hF : BoundedOffDiagonals F.d)
    (hσ : ∀ α, F.val (mkLabeled (L 0) (target α)) ≤ σ) :
    F.val (mkLabeled (boundaryTensorWithDiagonal q (glue2 L p.1.1)) id) ≤
      totalMultiplicity p / (2 * m * h : ℕ) * σ + gluingError ε q p * Real.log (Fintype.card Q) := by
  have hb' := hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ
  have hd := boundaryTensorWithDiagonal_val_le (q := q) F (glue2 L p.1.1)
  have hc := sum_log_choose_le (k := k) (fun s => (p.1.2 s : ℕ)) fun s =>
    Nat.le_of_lt_succ (p.1.2 s).2
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos two_pos hm) hh)
  have h4 : 4 * (∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) ≤
      4 * (ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q)) := by
    rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * k)]
  simp only [gluingError, totalMultiplicity, Nat.cast_sum]
  linear_combination hd + hb' + h4

theorem glued_val_le_of_comparison [Nonempty Q] (hb : GluingValuationBound ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (CellSide → Q) → ℚ)
    {D : (CellSide → Q) → ℚ} (hD : ∀ (F : TensorValuation (ExtendedGridPoint m)) y, F.val (mkLabeled (L 0) y) ≤ F.val (mkLabeled D y))
    (p : StepBounds (2 * m * h) k)
    (F : TensorValuation (ExtendedGridPoint m)) :
    F.val (mkLabeled (boundaryTensorWithDiagonal q (glue2 L p.1.1)) id) ≤
      totalMultiplicity p / (2 * m * h : ℕ) * F.val (mkLabeled (gradedFamily m D) id) +
      gluingError ε q p * F.val (mkLabeled (edgeSigmaTensor (offDiagonalPairs m) pairDist (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs0, hSBound, hsg⟩ := F.exists_edge_slope_lower_bound (pairDist_pos hm)
  have hU := Real.log_natCast_nonneg (Fintype.card Q)
  have key : ∀ s' > s, F.val (mkLabeled (boundaryTensorWithDiagonal q (glue2 L p.1.1)) id) ≤ totalMultiplicity p / (2 * m * h : ℕ) *
      F.val (mkLabeled (gradedFamily m D) id) + gluingError ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs0.trans_lt hs'
    have hi : 0 ≤ s'⁻¹ := inv_nonneg.2 h0.le
    have hoff := scaled_bounded_of_pair_le F h0 fun e he =>
      (hSBound e he).trans (mul_le_mul_of_nonneg_right hs'.le (pairDist_pos hm e he).le)
    have := glued_val_le_of_uniform_bound hb hm hh hu L p (F.scale_transfer_props s'⁻¹ hi)
      (s'⁻¹ * F.val (mkLabeled (gradedFamily m D) id)) hoff
      fun α => by
        rw [TensorValuation.scale_val]
        exact mul_le_mul_of_nonneg_left ((hD F _).trans (val_le_gridSum F D α)) hi
    rw [TensorValuation.scale_val, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
      mul_inv_cancel_left₀ h0.ne'] at this
    linarith
  refine (ge_of_tendsto (x := 𝓝[>] s)
    ((Continuous.tendsto (f := fun s' : ℝ => _ + _ * s') (by fun_prop) s).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s' hs' => key s' hs')).trans ?_
  have := mul_le_mul_of_nonneg_left (hsg _ hU) (gluingError_nonneg (q := q) hε p)
  linarith

end AuxiliaryBounds9

end AuxiliaryTheory
