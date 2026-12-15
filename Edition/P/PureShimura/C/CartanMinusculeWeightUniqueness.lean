/- Reading edition
Proves that for a Cartan matrix not symmetric of rank at least two, all nonzero minuscule
weights are related to a single reference weight, using a nonnegativity normalization.
-/

import P.PureShimura.G.GaloisOrbitTorusClosureFramework
import P.PureShimura.M.MinusculeWeightsClassicalTypes
import P.PureShimura.C.CartanGeneratorsAndSimplicity
import P.PureShimura.W.WeightRelocationAndAffineLift

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
open Lie Top Top.U

theorem jet_row_reconstruction_of_inputs : jetRowReconstruction := fun r A c n => by
  obtain ⟨μ₀, u⟩ : ∃ μ₀, ∀ μ, isMinuscule A μ → μ ≠ 0 → 0 ≤ μ → μ = μ₀ := by
    have k : ∀ {s} {X : Matrix (Fin s) (Fin s) ℤ} (θ : Fin s → ℤ) i, Is A X → LocalChartData3 X θ → θ i = 1 → (∀ j, j ≠ i → θ j = 2) →
        ∃ μ₀, ∀ μ, isMinuscule A μ → μ ≠ 0 → 0 ≤ μ → μ = μ₀ := fun θ i ⟨e, x⟩ a b d => ⟨Pi.single (e.symm i) 1, fun μ m z p => by
      have l : ∀ j, θ (e j) * μ j ≤ 1 := fun j => (Finset.single_le_sum (f := fun j => θ (e j) * μ j) (fun j _ => mul_nonneg
        ((eq_or_ne (e j) i).elim (fun h => by simp [h, b]) fun h => by simp [d _ h]) (p j)) (Finset.mem_univ j)).trans
          (le_of_abs_le (m _ (root_reindex e.symm (fun s t => congrFun₂ x s t) a)))
      have o : ∀ j, j ≠ e.symm i → μ j = 0 := fun j h => by
        have := l j; have : 0 ≤ μ j := p j; rw [d _ (mt e.eq_symm_apply.2 h)] at *; omega
      refine funext fun j => (eq_or_ne j (e.symm i)).elim (fun h => ?_) fun h => by simp [o j h, h]
      have := l j
      have q : μ j ≠ 0 := fun q => z (funext fun s => (eq_or_ne s j).elim (· ▸ q) fun t => o s (h ▸ t))
      have : 0 ≤ μ j := p j
      simp only [h, e.apply_symm_apply, b, Pi.single_eq_same] at *
      omega⟩
    have v : ∀ {s} {X : Matrix (Fin s) (Fin s) ℤ}, Is A X → (∀ μ, isMinuscule X μ → μ = 0) → ∃ μ₀, ∀ μ, isMinuscule A μ → μ ≠ 0 → 0 ≤ μ → μ = μ₀ :=
      fun ⟨e, x⟩ h => ⟨0, fun μ m _ _ => funext fun j => by
        simpa using congrFun (h _ (minuscule_reindex e.symm (fun s t => congrFun₂ x s t) m)) (e j)⟩
    rcases r with _ | _ | r
    · exact ⟨0, fun _ _ _ _ => Subsingleton.elim _ _⟩
    · exact k _ 0 ⟨.refl _, rfl⟩ (root_single A 0) rfl fun j h => (h (Fin.eq_zero j)).elim
    have s : ∀ {s} {X : Matrix (Fin s) (Fin s) ℤ}, Is A X → ¬ X.IsSymm := fun h b => n ⟨(symm_and_size_of_equiv h b).1, by omega⟩
    rcases LT.cartan_matrix_classification _ A c with h | h | h | ⟨-, h⟩ | h | h | h | h | h
    exacts [(s h (CartanMatrix.A_isSymm _)).elim, k _ 0 h (typeB_double_tail_root 0 1 one_pos (by omega)) (by simp [doubleTailIndicator, intervalIndicator2]) fun j h => by
      have := j.2; have := Fin.val_ne_of_ne h; simp only [doubleTailIndicator, intervalIndicator2, Fin.val_zero] at *; omega,
      k _ (.last _) h (typeC_long_root 0 0 (by omega) (by omega)) (by simp [typeCLongProfile]) fun j h => by
        have := Fin.val_lt_last h; simp only [typeCLongProfile]; omega, (s h (CartanMatrix.D_isSymm _)).elim,
      (s h (CartanMatrix.E_isSymm 6)).elim, (s h (CartanMatrix.E_isSymm 7)).elim, (s h (CartanMatrix.E_isSymm 8)).elim,
      v h minuscule_F4_eq_zero, v h minuscule_G2_eq_zero]
  refine ⟨μ₀, fun μ m z => ?_⟩
  have k : ∀ s, IsInvariantFamily Aᵀ μ s → isMinuscule A (μ - A *ᵥ s) ∧ μ - A *ᵥ s ≠ 0 := fun s o => by
    induction o with
    | z => simpa using ⟨m, z⟩
    | s s i _ h =>
      rw [vecMul_transpose, mulVec_add, ← sub_sub]
      generalize μ - A *ᵥ s = ν at h
      refine ⟨fun v a => (congrArg abs ?_).trans_le (h.1 _ (root_reflect a i)), fun e => h.2 ?_⟩
      · rw [dotProduct_sub, sub_dotProduct, dotProduct_mulVec, dotProduct_single, single_dotProduct]
      have : ν i - ν i * 2 = 0 := by simpa [c.two, mul_comm] using congrFun e i
      rwa [show ν i = 0 by omega, Pi.single_zero, mulVec_zero, sub_zero] at e
  obtain ⟨s, o, l⟩ := Set.exists_min_image {s | IsInvariantFamily Aᵀ μ s} (∑ i, · i) (.of_finite_image (f := (μ - A *ᵥ ·))
    ((Set.finite_Icc (-1) 1).subset (Set.forall_mem_image.2 fun s o => forall_and.1 fun i => abs_le.1 (by
      simpa using (k s o).1 _ (root_single A i)))) fun a _ b _ e => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (det_ne_zero_of_cartan c)
        ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (sub_right_injective e))))) ⟨0, .z⟩
  exact ⟨s, o, (u _ (k s o).1 (k s o).2 fun i => by simpa [Finset.sum_add_distrib, vecMul_transpose] using l _ (o.s s i)).symm⟩

end PureShimura2.HasPairedFlagTransfer.K
