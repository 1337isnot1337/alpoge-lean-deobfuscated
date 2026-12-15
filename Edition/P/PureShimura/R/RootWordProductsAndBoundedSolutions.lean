/- Reading edition
Defines products of root-group elements along a word and polynomial equations encoding
weight-lower-triangularity, then shows products with entries in a subring stay in that
subring's group and solutions have bounded height.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.P.PolynomialGridVanishingAndHeights
import P.PureShimura.C.ComplexEmbeddingsAndHeightBounds
import P.PureShimura.L.LocalFieldDecompositionAssembly
import P.PureShimura.S.SmallHeightSolutionsInSmallFields
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix PureShimura2.LatticeModel GeometricPointStabilizers.HasBoundedProjectiveCoords PowerSeriesSolutionHeights

theorem PowerSeriesSolutionHeights.lead : RootHeightBound4 := fun _ _ _ hPolyNeZero z h =>
  ⟨_, Polynomial.leadingCoeff_ne_zero.2 hPolyNeZero, integral_bound_leadingCoeff hPolyNeZero z h _ (.inl rfl), integral_bound_leadingCoeff hPolyNeZero z h _ (.inr rfl)⟩

theorem presentedSubmodule : BoundedSolutions := fun κ κ' _ _ 𝓡 => (exists_small_height_solution_in_small_field PowerSeriesSolutionHeights.lead κ κ' 𝓡).elim fun c h => ⟨c + 1, fun x k X fd hX hx s => by
  obtain ⟨z, k', a, b, d, e, f⟩ := h x k X.exp fd (two_le_exp_of_two_le2 hX) hx s
  exact ⟨z, k', a, b, d.trans (Nat.mul_le_mul_right _ c.le_succ), fun i => ⟨(e i).1, (e i).2.mono (exp_pow_le_exp_pow_succ hX _ c)⟩, f⟩⟩

namespace WordAction
variable {n l c : ℕ} (H : Transfer4.WeightedLieData n l) (μ : Fin l → ℤ) (w : List (Fin n × Fin c)) (J : Set (Fin n))
def dyadicScale {A : Type} [CommRing A] (z : Fin c → A) : SquareMatrix n A := (w.map fun p => FiniteGrowthAlgebra.x H p.1 (z p.2)).prod
def UniformPowerComparison : Set (MvPolynomial ((Fin n × Fin n) ⊕ Fin c) ℚ) := {f | ∃ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ ∧ f = dyadicScale H w (fun r => MvPolynomial.X (.inr r)) i j ∨
  i ∈ J ∧ f = (dyadicScale H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j)) : SquareMatrix n (MvPolynomial _ ℚ)) i j}
theorem aeval_eq_zero_iff_weightTriangular (M : SquareMatrix n ℂ) (z : Fin c → ℂ) : (∀ f ∈ UniformPowerComparison H μ w J, MvPolynomial.aeval (Sum.elim (fun q : _ × _ => M q.1 q.2) z) f = 0) ↔
    isWeightTriangular H μ (dyadicScale H w z) ∧ ∀ i ∈ J, ∀ j, (dyadicScale H w z * M) i j = 0 := by
  let φ := (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun q : _ × _ => M q.1 q.2) z)).toRingHom
  have a : φ.mapMatrix (dyadicScale H w fun r => MvPolynomial.X (.inr r)) = dyadicScale H w z := by
    rw [dyadicScale, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => (FiniteGrowthAlgebra.mapMatrix_root φ ((two_ne_zero' ℚ).isUnit.map (algebraMap ℚ _))
      _ _).trans (congrArg _ (MvPolynomial.aeval_X _ _)))
  have b : φ.mapMatrix (dyadicScale H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j))) = dyadicScale H w z * M := by
    rw [map_mul, a]
    exact congrArg _ (Matrix.ext fun i j => MvPolynomial.aeval_X _ _)
  rw [← b, ← a]
  refine ⟨fun h => ⟨fun i j k => h _ ⟨i, j, .inl ⟨k, rfl⟩⟩, fun i k j => h _ ⟨i, j, .inr ⟨k, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ _ ⟨i, j, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  exacts [h i j k, h' i k j]
theorem word_product_mem_group_of_subring (h : ∀ p ∈ w, H.wt p.1 ≠ 0) (A : Subring ℂ) (z : Fin c → ℂ) (m : ∀ i, z i ∈ A) : dyadicScale H w z ∈ FiniteGrowthAlgebra.G H ⊤ A :=
  Submonoid.mem_sup_right (list_prod_mem fun _ k => by
    obtain ⟨p, k', rfl⟩ := List.mem_map.1 k
    exact Submonoid.subset_closure ⟨p.1, h p k', trivial, _, m _, rfl⟩)

theorem tor (R : ∀ i, H.wt i ≠ 0 → ∀ ν (u : ℂˣ) (a : ℂ), H.scale2 ν u * FiniteGrowthAlgebra.x H i a = FiniteGrowthAlgebra.x H i ((u ^ (H.wt i ⬝ᵥ ν) : ℂˣ) * a) * H.scale2 ν u)
    {t : SquareMatrix n ℂ} (m : t ∈ FiniteGrowthAlgebra.T H ⊤) : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ s : List (Fin n × ℂ), (∀ p ∈ s, H.wt p.1 ≠ 0) →
      ∃ s' : List (Fin n × ℂ), s'.length = s.length ∧ (∀ p ∈ s', H.wt p.1 ≠ 0) ∧
        (s.map fun p => FiniteGrowthAlgebra.x H p.1 p.2).prod * t = t * (s'.map fun p => FiniteGrowthAlgebra.x H p.1 p.2).prod := by
  have : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ i a, H.wt i ≠ 0 → ∃ a', FiniteGrowthAlgebra.x H i a * t = t * FiniteGrowthAlgebra.x H i a' := by
    unfold FiniteGrowthAlgebra.T at m
    induction m using Submonoid.closure_induction with
    | mem g k =>
      obtain ⟨ν, u, -, -, rfl⟩ := k
      exact ⟨⟨_, fun i => Units.ne_zero _, rfl⟩, fun i a k => ⟨(u ^ (H.wt i ⬝ᵥ ν))⁻¹.1 * a, by rw [R i k, Units.mul_inv_cancel_left]⟩⟩
    | one => exact ⟨⟨1, fun _ => one_ne_zero, rfl⟩, fun i a _ => ⟨a, by rw [mul_one, one_mul]⟩⟩
    | mul g g' _ _ a b =>
      obtain ⟨⟨d, d0, e⟩, a⟩ := a
      obtain ⟨⟨d', hDiagPrimeNeZero, e'⟩, b⟩ := b
      refine ⟨⟨_, fun i => mul_ne_zero (d0 i) (hDiagPrimeNeZero i), by rw [e, e', diagonal_mul_diagonal]⟩, fun i x k => ?_⟩
      obtain ⟨x, a⟩ := a i x k
      obtain ⟨x, b⟩ := b i x k
      exact ⟨x, by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]⟩
  refine ⟨this.1, fun s h => ?_⟩
  induction s with
  | nil => exact ⟨[], rfl, h, by simp⟩
  | cons p s ih =>
    obtain ⟨s', a, b, e⟩ := ih fun q k => h q (List.mem_cons_of_mem _ k)
    obtain ⟨x, e'⟩ := this.2 p.1 p.2 (h p List.mem_cons_self)
    exact ⟨(p.1, x) :: s', congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h p List.mem_cons_self, b⟩, by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
end WordAction

open WordAction in
theorem exists_integral_conjugate : CartanConjugacy := fun s => by
  classical
  obtain ⟨c₀, -, hGrowthBound⟩ := FiniteGrowthAlgebra.SecondAuxIndex.iwahori_factorization_holds _ _ s.H s.hH.1
  obtain ⟨c₁, -, hAlgebraBound⟩ := FiniteGrowthAlgebra.kernel_generators _ _ s.H s.hH.1
  have ok : ∀ c, FiniteGrowthAlgebra.withinBounds c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (hAlgebraBound ⊤ ℂ ⊤ (ok _)).2
  obtain ⟨c₂, pj⟩ := proj PowerSeriesSolutionHeights.lead (fun L _ _ => exists_complex_auto_extending) (Fin 2) (Fin s.s.N)
  choose c hc using fun (w : List (Fin s.s.N × Fin c₀)) J => exists_small_height_solution_in_small_field PowerSeriesSolutionHeights.lead _ _ (UniformPowerComparison s.H s.μ w J)
  refine ⟨(c₂ + 1) * ((List.finite_length_le _ c₀).toFinset ×ˢ Finset.univ).sup c.uncurry + 1, c₀, fun k X L Λ q m fd hX hL g f e => ?_⟩
  obtain ⟨M, m1, hMAux, hMBound⟩ := pj k _ L fd (two_le_exp_of_two_le2 hX) hL g
  obtain ⟨u, u1, hUProperty, t, hTProperty, u4⟩ := hGrowthBound ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [FiniteGrowthAlgebra.tensorPow_one, FiniteGrowthAlgebra.tensorPow_one, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) hTProperty
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (hUProperty p k).1
  obtain ⟨w, z, rfl⟩ := stepIndex u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have hWtNeZero : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have hMemIff : ∀ a, a ∈ perm2 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', hBProperty, hKPrimeBound, hLowerBound, hFirstTerm, hMulLe⟩ := hc w {i | s.H.wt i ∉ Λ} (fun q => M q.1 q.2) k _ fd
    ((two_le_exp_of_two_le2 hX).trans (le_self_pow₀ (by linarith [two_le_exp_of_two_le2 hX]) c₂.succ_ne_zero)) (fun q => m1 _ _) ⟨z, (aeval_eq_zero_iff_weightTriangular _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * dyadicScale s.H w z = q from u4.symm]
          exact (hMemIff _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (hMAux l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [aeval_eq_zero_iff_weightTriangular] at hMulLe
  have cl := Finset.le_sup (f := c.uncurry) (Finset.mk_mem_product ((List.finite_length_le _ c₀).mem_toFinset.2 (v1.trans_le u1))
    (Finset.mem_univ {i | s.H.wt i ∉ Λ}))
  have hMulVecMem : ∀ v, (∀ l, L l *ᵥ v = 0) → dyadicScale s.H w b *ᵥ v ∈ perm2 s Λ := fun v h => (hMemIff _).2 fun i a => by
    rw [← hMBound v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (hMulLe.2 i a j) (v j))
  refine ⟨k', b, hBProperty, hKPrimeBound, hLowerBound.trans (Nat.mul_le_mul_right _ (cl.trans ((Nat.le_mul_of_pos_left _ c₂.succ_pos).trans (Nat.le_succ _)))),
    fun i => ⟨(hFirstTerm i).1, HasBoundedDenominator3.mono (HasBoundedDenominator3.up (two_le_exp_of_two_le2 hX) (Nat.mul_le_mul_left _ cl) (by rw [pow_mul]; exact (hFirstTerm i).2)) (exp_pow_le_exp_pow_succ hX _ _)⟩,
    _, word_product_mem_group_of_subring _ w hWtNeZero _ b fun i => Subring.subset_closure ⟨i, rfl⟩, hMulLe.1, fun v => ⟨fun h => (e v).1 ((hMemIff _).2 (mul_vec_mem_of_reverse_inclusion (R.1 q m).1.1
      (R.1 _ (word_product_mem_group_of_subring _ w hWtNeZero ⊤ b fun _ => trivial)).1.1 _ (fun v a => (hMemIff _).1 (hMulVecMem v ((e v).1 ((hMemIff _).2 a)))) v ((hMemIff _).1 h))), hMulVecMem v⟩⟩
end PureShimura2.TangentSymplecticCorrespondence
