/- Reading edition
Reduces tensor powers on extended grids to boundary tensors with diagonal, bounding the
number of admissible multiplicity families and producing approximations with prescribed
total multiplicity.
-/

module

public import P.Auxiliary.G.GluingErrorValuationBoundsPart2
public import P.Auxiliary.T.ThreeStepRestrictionExpansionsPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace AuxiliaryBounds9

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem bigTensor_ruleAtom_eq (B : Fin j → (Compatibility (2 * m * h) → Fin k → Q) → ℚ)
    (z : ExtendedGridPoint m → Fin j → (Compatibility (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    bigTensor (X := fun _ _ => _) (fun i => boundaryTensorWithDiagonal q (B i)) z =
      bigTensor (X := fun _ _ => Fin k → Q) B (fun e i => (z (boundaryTarget (coarsenBoundary e)) i).1 e) *
        scale2 j (diagonal2 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 := by
  simp only [bigTensor, boundaryTensorWithDiagonal, tensor2, push, scale2, prod_mul_distrib]

theorem tensorPow_diagonal2 {A : Type} [DecidableEq A] (z : ExtendedGridPoint m → Fin j → Bool → A) :
    scale2 j (diagonal2 m A) z =
      if ∀ e, (fun i => z (diagonalCorner m e false) i e) = fun i => z (diagonalCorner m e true) i e then 1
      else 0 := by
  simp only [scale2, diagonal2, edgeDiagonal, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

theorem exists_approx_sum_multiplicity {L : Fin 3 → (CellSide → Q) → ℚ} {e b : ℝ} (hL : Split2 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ)
      (Z : (ExtendedGridPoint m → Fin j → (Compatibility (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * scale2 j (boundaryTensorWithDiagonal q (line_estimates (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ admissibleMultiplicityFamilies (2 * m * h) k j A A',
        (bigTensor (X := fun _ _ => _) (fun i => boundaryTensorWithDiagonal q (glue2 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, hZSpec⟩ := TensorWordExpansion.exists_tensor_power_approximation _ hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if scale2 j (diagonal2 m _) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (boundaryTarget (coarsenBoundary e)) i).1 e else 0, fun z => ?_⟩
  have := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [tensorPow_eq_bigTensor j (boundaryTensorWithDiagonal _ _), bigTensor_ruleAtom_eq, tensorPow_diagonal2]
  split_ifs <;> simp_all [← sum_mul, tensorPow_eq_bigTensor]
  positivity

theorem exists_step_bounds_extension {g A A' M : ℕ} {τ : Fin j → CountingAndHeightBounds g k} (hτ : τ ∈ admissibleMultiplicityFamilies g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → StepBounds g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, totalMultiplicity (ω i) = M := by
  simp only [admissibleMultiplicityFamilies, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hτ
  obtain ⟨hk, h2, h1⟩ := hτ
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hμ, hM'⟩ := exists_le_with_sum_eq (fun p : Fin j × ImportedHeightTransferSite g => (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), by have := hμ (i, s); have := (τ i s 0).2; omega⟩),
    fun s => hμ (i, s)⟩, fun _ => rfl, ?_⟩
  simpa [totalMultiplicity, Fintype.sum_prod_type] using hM'

theorem card_admissibleMultiplicity_le (g k j A A' : ℕ) :
    (#(admissibleMultiplicityFamilies g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  calc (#(admissibleMultiplicityFamilies g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem lineEstimates_comp_injective {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f)
    (x : Compatibility g → A) : line_estimates g B (fun e => f (x e)) = line_estimates g A x := by
  simp only [line_estimates, hf.eq_iff]

theorem exists_tensorPow_reduction [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (Compatibility (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (Compatibility (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, scale2 n (lineDiagonalTensor m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        scale2 j (boundaryTensorWithDiagonal q (line_estimates (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r₀, hr⟩ := exists_tensorPow_grid_refinement (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i => (fun e => f (r₀ e (fun a => (y a).1 (coarsenBoundary e)) i),
    fun b t =>
      Function.extend φ (fun p => (y p.1).2 b p.2) (fun _ => Classical.arbitrary Q) (i, t)),
    fun x => ?_⟩
  simp only [tensorPow_eq_bigTensor j (boundaryTensorWithDiagonal _ _), bigTensor_ruleAtom_eq]
  rw [show scale2 n _ x =
      scale2 n (line_estimates (2 * m) _) (fun e a => (x (boundaryTarget e) a).1 e) * scale2 n (diagonal2 m _) fun v a => (x v a).2
    by simp only [scale2, lineDiagonalTensor, tensor2, push, prod_mul_distrib]]
  congr 1
  · simp only [scale2, bigTensor, lineEstimates_comp_injective f.injective] at hr ⊢
    exact hr _
  · rw [tensorPow_diagonal2, tensorPow_diagonal2]
    refine if_congr ⟨fun H e => funext fun i => funext fun t => ?_,
      fun H e => funext fun a => funext fun s => ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [Function.extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end AuxiliaryBounds9

end AuxiliaryTheory
