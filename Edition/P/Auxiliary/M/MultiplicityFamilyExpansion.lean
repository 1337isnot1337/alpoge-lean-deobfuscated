/- Reading edition
Combines evaluations of diagonal and line tensors, counting bounds for admissible
multiplicity families and step-bound extensions to approximate scaled tensor powers by
bounded multiplicity sums. Also reduces tensor powers between grid sizes.
-/

module

public import P.Auxiliary.G.GluedTensorValuationBounds
public import P.Auxiliary.B.BoundedExpansionCriteria

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace ThreeStepRestriction

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem bigTensor_ruleAtom_eq (B : Fin j → (Compatibility (2 * m * h) → Fin k → Q) → ℚ)
    (z : ExtendedGridPoint m → Fin j → (Compatibility (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    bigTensor (X := fun _ _ => _) (fun i => boundaryTensorWithDiagonal q (B i)) z =
      bigTensor (X := fun _ _ => Fin k → Q) B (fun e i => (z (boundaryTarget (coarsenBoundary e)) i).1 e) *
        scale2 j (diagonal2 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem tensorPow_diagonal2 {A : Type} [DecidableEq A] (z : ExtendedGridPoint m → Fin j → Bool → A) :
    scale2 j (diagonal2 m A) z = if ∀ e, (fun i => z (diagonalCorner m e false) i e) = fun i => z (diagonalCorner m e true) i e then 1
      else 0 := by
  simp only [scale2, diagonal2, edgeDiagonal, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem exists_approx_sum_multiplicity {L : Fin 3 → (CellSide → Q) → ℚ} {e b : ℝ} (hL : Split2 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (ExtendedGridPoint m → Fin j → (Compatibility (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * scale2 j (boundaryTensorWithDiagonal q (line_estimates (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ admissibleMultiplicityFamilies (2 * m * h) k j A A',
        (bigTensor (X := fun _ _ => _) (fun i => boundaryTensorWithDiagonal q (glue2 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, hThetaZSpec⟩ := exists_common_frame_coordinates L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if scale2 j (diagonal2 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (boundaryTarget (coarsenBoundary e)) i).1 e else 0, fun z => ?_⟩
  have hz := hThetaZSpec fun e i => (z (boundaryTarget (coarsenBoundary e)) i).1 e
  simp only [tensorPow_eq_bigTensor j (boundaryTensorWithDiagonal q _), bigTensor_ruleAtom_eq, ← tensorPow_eq_bigTensor]
  by_cases h1 : scale2 j (diagonal2 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : scale2 j (diagonal2 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [tensorPow_diagonal2] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem exists_step_bounds_extension {g A A' M : ℕ} {τ : Fin j → CountingAndHeightBounds g k} (hτ : τ ∈ admissibleMultiplicityFamilies g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → StepBounds g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, totalMultiplicity (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have hTauSumEq : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_sites, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := exists_le_with_sum_eq (M := M) (fun p : Fin j × ImportedHeightTransferSite g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem card_admissibleMultiplicity_le (g k j A A' : ℕ) : (#(admissibleMultiplicityFamilies g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(admissibleMultiplicityFamilies g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem lineEstimates_comp_injective {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : Compatibility g → A) : line_estimates g B (fun e => f (x e)) = line_estimates g A x := by
  simp only [line_estimates, hf.eq_iff]

theorem exists_tensorPow_reduction [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (Compatibility (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (Compatibility (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, scale2 n (lineDiagonalTensor m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        scale2 j (boundaryTensorWithDiagonal q (line_estimates (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := exists_tensorPow_grid_refinement (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (coarsenBoundary e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : scale2 n (lineDiagonalTensor m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      scale2 n (line_estimates (2 * m) (Fin ϱ → Q)) (fun e t => (x (boundaryTarget e) t).1 e) *
        scale2 n (diagonal2 m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, tensorPow_eq_bigTensor j, bigTensor_ruleAtom_eq, hr, tensorPow_diagonal2, tensorPow_diagonal2]
  congr 1
  · exact prod_congr rfl fun i _ => (lineEstimates_comp_injective f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end ThreeStepRestriction

end AuxiliaryTheory
