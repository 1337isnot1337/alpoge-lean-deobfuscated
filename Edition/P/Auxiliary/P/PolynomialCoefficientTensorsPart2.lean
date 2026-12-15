/- Reading edition
Extracts a fixed coefficient from integer polynomial kernels applied to a tensor, bounds
the valuation increase by a logarithm of the degree, and shows degeneration persists after
tensoring with auxiliary tensors.
-/

module

public import P.Auxiliary.S.StabilizedPadicCostBoundsPart2
import P.Auxiliary.W.WeightedValueSliceBoundsPart2
import P.Auxiliary.P.PolynomialInterpolationOfTensorPowers

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def coefficientTensor (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (polynomialLocalApply A t x).coeff k

private theorem coefficient_tensor_apply (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    coefficientTensor A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [coefficientTensor, polynomialLocalApply, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem coefficient_tensor_val_le (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (mkLabeled (coefficientTensor A k t) y) ≤ F.val (mkLabeled t y) + F.g y * Real.log (N + 1) := by
  have hMulLogNonneg : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.g_nonneg2 y) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.preservesRelation2 _ y isEmptyElim, F.preservesRelation2 t y isEmptyElim, zero_add]
    exact hMulLogNonneg
  by_cases h0 : coefficientTensor A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg2 _) hMulLogNonneg
  have he : coefficientTensor A k t =
      ∑ ρ : Fin (N + 1), (Interpolation2.lagrangeBasis ρ).coeff k • fun x => (polynomialLocalApply A t x).eval (Interpolation2.branchSpace ρ) := by
    funext x
    rw [Finset.sum_apply, coefficientTensor, Interpolation2.coeff_eq_sum_lagrange_evals (polynomialLocalApply A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.val_sum_le_log_card _ y (s := F.val (mkLabeled t y)) (fun ρ _ => F.upper_companion ((RatRestricts.smul _ _).trans
    ⟨_, fun x => Interpolation2.eval_polynomial_local_apply (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

variable (hG : F.g y ≤ G) (hGPos3 : 0 < G)
include hG hGPos3

private theorem PadicDecompBound.coefficientTensor (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : PadicDecompBound F ℓ G y T r) :
    PadicDecompBound F ℓ G y (coefficientTensor A k T) (r + G * Real.log (N + 1)) := by
  simpa using PadicDecompBound.map hGPos3 (AuxiliaryTheory.PlanarValuation.coefficientTensor A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [coefficient_tensor_apply, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm)
    (fun m s hs => by simpa using hs.of_integer_linear_combination _ (coefficient_tensor_apply A k s))
    (fun t => (coefficient_tensor_val_le A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))) _)) h

theorem PadicDecompBound.asymptotic_cost_le_of_degeneration {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IntDegeneratesWith A e S T)
    (h0 : S ≠ 0) (h : PadicDecompBound F ℓ G y T r) : valClosure F ℓ G S y ≤ r := by
  set D := ∑ v, Finset.univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine le_of_mul_le_mul_add_log (C := G) (n := D) fun m _ => PadicDecompBound.mul_asymptotic_cost_le hGPos3 ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : AuxiliaryTheory.PlanarValuation.coefficientTensor B (e * m) (scale2 m T) = scale2 m S := by
    funext x
    obtain ⟨q, hq, hQNonneg2⟩ := degeneration_iff_factorization.1 (hA.scale2 m) x
    rw [AuxiliaryTheory.PlanarValuation.coefficientTensor, hq, Polynomial.coeff_X_pow_mul']
    simp [hQNonneg2]
  rw [← hS]
  refine PadicDecompBound.coefficientTensor hG hGPos3 B (e * m) (fun a b => ?_) (h.scale2 hGPos3 m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (Finset.mem_univ (a v i, b v i))).trans ?_
  simp

omit hG hGPos3 in
theorem IntDegeneratesWith.tensor_right {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IntDegeneratesWith A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, IntDegeneratesWith B e (tensor2 S U) (tensor2 T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, degeneration_iff_factorization.2 fun x => ?_⟩
  obtain ⟨q, hq, hQNonneg2⟩ := degeneration_iff_factorization.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, hQNonneg2]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [polynomialLocalApply, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [tensor2, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, hvNe⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvNe]), zero_mul]

end AuxiliaryTheory.PlanarValuation
