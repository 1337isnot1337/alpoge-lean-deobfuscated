/- Reading edition
Defines absolute coefficient sums of rational tensors, shows they are multiplicative under
tensor powers, relates iterated and product tensor powers, and gives criteria for
asymptotic restriction through bounded expansions.
-/

module

public import P.Auxiliary.S.SignedDyadicExpansionOfApproximations
public import P.Auxiliary.S.SignedDyadicApproxTransfer
public import P.Auxiliary.G.GrowthThresholdsAndExponentialEstimates

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace AuxiliaryResults10

noncomputable def coeffAbsSum2 (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem coeffAbsSum_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ coeffAbsSum2 T :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coeff_le_coeffAbsSum (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ coeffAbsSum2 T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem coeffAbsSum_tensorPow (n : ℕ) (T : (∀ v, Y v) → ℚ) : coeffAbsSum2 (scale2 n T) = coeffAbsSum2 T ^ n := by
  simp only [coeffAbsSum2, scale2, Rat.cast_prod, abs_prod, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem coeffAbsSum_tensorPow_le_exp (n : ℕ) (T : (∀ v, Y v) → ℚ) : coeffAbsSum2 (scale2 n T) ≤ Real.exp (coeffAbsSum2 T * n) :=
  (coeffAbsSum_tensorPow n T).le.trans (pow_le_exp_mul (coeffAbsSum_nonneg T) n)

theorem card_pi_fin_arrow (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def flattenFinEquiv (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem tensorPow_tensorPow (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    scale2 l (scale2 m T) z = scale2 (l * m) T fun v => flattenFinEquiv l m _ (z v) := by
  simp only [scale2]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [flattenFinEquiv]

theorem exists_tensorPow_mul_add_split (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v)
      (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, scale2 (l * m + r) S x =
        scale2 r S (fun v => g₀ v (x v)) * scale2 l (scale2 m S) fun v => g₁ v (x v) := by
  refine ⟨fun _ x i => x (Fin.natAdd (l * m) i),
    fun _ x i j => x (Fin.castAdd r (finProdFinEquiv (i, j))), fun x => ?_⟩
  simp only [scale2, Fin.prod_univ_add]
  refine (mul_comm _ _).trans (congrArg (_ * ·) ?_)
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]

theorem tensorPow_tensor2 (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ)
    (z : ∀ v, Fin n → X v × Y v) :
    scale2 n (tensor2 S T) z =
      tensor2 (scale2 n S) (scale2 n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [scale2, tensor2, prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

theorem tensorPow_diagonalIndicator {A : Type} [DecidableEq A] (n : ℕ) :
    scale2 n (diagonalIndicator (A := A) (univ : Finset V)) = diagonalIndicator (A := Fin n → A) univ := by
  funext z
  simp only [scale2, diagonalIndicator, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end AuxiliaryResults10

open AuxiliaryResults10

variable {O : GrowthClass} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

theorem SignedDyadicApprox.mono {θ acc acc' : ℝ} {J : ℕ} (h : SignedDyadicApprox θ acc J S T)
    (ha : acc ≤ acc') :
    SignedDyadicApprox θ acc' J S T :=
  h.imp fun _ ⟨e, W, hx⟩ => ⟨e, W, fun x => (hx x).trans ha⟩

theorem AsympRestricts.of_double_exp_approx (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (scale2 n S) (scale2 n T)) :
    AsympRestricts O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with hHalf
  have h0 : 0 < η' := by positivity
  obtain ⟨n₀, hn₀, hh⟩ :=
    (GrowthClass.HoldsAbove.scale_same_index (h η' h0) one_le_two).conj2 (O.holdsAbove_const_le ((9 + 4 / η' ^ 2) / η'))
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨⟨h2C, hA⟩, hl⟩ := hh C hC n hn
  obtain ⟨a, ha, hd⟩ := exists_pow_two_decay_bound h0 hC (by linarith) hl
  obtain ⟨J, hIndexJ, hap⟩ := (hA θ).exists_signed_dyadic_approx (hT.scale2 n) a
  refine ⟨J, hIndexJ.trans ?_, hap.mono ?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.cast_nonneg ha _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, hHalf]
    congr 1
    field_simp
    push_cast
    ring
  · simp only [neg_mul]
    linarith [exp_neg_add_exp_neg_le (a := 2 * C * n) (b := C * n) (by nlinarith) le_rfl]

theorem AsympRestricts.of_exp_approx (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.HoldsAbove fun C n => ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (scale2 n S) (scale2 n T)) :
    AsympRestricts O S T :=
  AsympRestricts.of_double_exp_approx hT fun η hη =>
    ((h η hη).conj2 (GrowthClass.holdsAbove_const_le O (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
      (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (linear_le_exp_of_large hη hn.2))

theorem AsympRestricts.approx (h : AsympRestricts O S T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (scale2 n S) (scale2 n T) := by
  exact ⟨coeffAbsSum2 T, coeffAbsSum_nonneg T, fun η hη => GrowthClass.HoldsAbove.mono (h η hη) fun _ _ n hn θ =>
    let ⟨_, hIndexJ, hA⟩ := hn θ
    (hA.to_boundedExpansion (Real.one_le_exp (mul_nonneg (coeffAbsSum_nonneg T) n.cast_nonneg))
      (coeffAbsSum_tensorPow_le_exp n T)).mono le_rfl hIndexJ le_rfl⟩

end AuxiliaryTheory
