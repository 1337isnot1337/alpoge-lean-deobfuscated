/- Reading edition
Shows that bases of type E6 or E7 admit weight-system root data with matching numerical
invariants, and uses this to discharge two bounded Lie-theoretic statements.
-/

import P.PureShimura.C.ChevalleyBasisReindexAndGrading
import P.PureShimura.C.CongruenceChecksSmallTypes
import P.PureShimura.C.CartanWeightBasesAndKillingForm
import P.PureShimura.C.CartanMatrixClassificationCases
import P.PureShimura.E.ExceptionalCartanInputStatements

set_option autoImplicit false
namespace PureShimura2.LT.R
open Matrix PureShimura2.Lie LieAlgebra Finset

theorem exceptional_root_data_exists : ForAllSystems fun {_ _ _ H r} b => Is b.A CartanMatrix.E₆ ∨ Is b.A CartanMatrix.E₇ → ∃ (κ : Type) (_ : Fintype κ)
    (R : firstRadius H (Fin r) κ) (g d : ℤ), ExponentVector R.ω g d ∧ (r = 6 ∧ g = 24 ∧ d = 16 ∨ r = 7 ∧ g = 36 ∧ d = 27) ∧
      ∀ 𝔲, ∀ μ ∈ realizedDominantWeights b 𝔲, μ ∈ R.T 𝔲 ∧ IsBoundedVector R.ω μ := fun 𝔤 _ _ _ _ H r b ty => by
  obtain ⟨κ, _, B, w, W⟩ := exists_weightBasis b
  obtain ⟨R, rfl, va⟩ := exists_root_realization_of_basis b B W.norm_charpoly_root_le W.tor W.inj (fun i => W.ex (isRoot_single i)) (exists_cartan_with_root_values b) fun _ => W.model_hom_ext_of_projection
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → HasRootRealization M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ExponentVector R.ω g d ∧ r = n := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, hNEq⟩ := exists_dualPairing (eligible_cartanMatrix b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨exponent_vector_of_e6_e7_data (ρ := LocalChartData3 b.A) t e (by rw [← q']; exact ⟨hNEq.isActiveSlot.two, hNEq.pos, ⟨hNEq.norm_eq_two_of_isRoot, hNEq.isRoot_of_norm_eq_two⟩⟩)
      (by rw [← q']; exact fun P a c v => isRoot_induction a c) W.mem_roots_map_of_eval_eq_zero (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  have hWeightMem9 : ∀ 𝔲, ∀ μ ∈ realizedDominantWeights b 𝔲, μ ∈ R.T 𝔲 ∧ IsBoundedVector R.ω μ := fun 𝔲 μ ⟨m, z, a, p⟩ =>
    ⟨show R.cartanEmbedding μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1, (family_iff_of_roots_eq_range W.mem_roots_map_of_eval_eq_zero fun _ => W.ex).2 m⟩
  rcases ty with q | q
  · have := is q (by decide) e6_weight_system.1 (.inl ⟨rfl, rfl, by rw [e6_weight_system.2]⟩)
    exact ⟨κ, _, R, _, _, this.1, .inl ⟨this.2, rfl, rfl⟩, hWeightMem9⟩
  have := is q (by decide) e7_weight_system.1 (.inr ⟨rfl, rfl, by rw [e7_weight_system.2]⟩)
  exact ⟨κ, _, R, _, _, this.1, .inr ⟨this.2, rfl, rfl⟩, hWeightMem9⟩
theorem statement_holds3 : BinaryPolynomial2.ExceptionalOrthogonality := fun 𝔤 _ _ _ _ H r b ty _ a _ c =>
  let ⟨_, _, _, _, _, E, _⟩ := exceptional_root_data_exists 𝔤 H r b ty; kernel_iff_of_simple_factors E a c
theorem statement_holds_rank : BinaryPolynomial2.GramDeterminantAndGenerationBounds := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, m, m0⟩ nm => by
  obtain ⟨κ, _, R, g, d, E, num, hWeightMem9⟩ := exceptional_root_data_exists 𝔤 H r b ty
  have sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H := fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]
  obtain ⟨n, ⟨b'⟩⟩ := right_independent_of_basis_change (R := R) red.1 sc
  obtain ⟨s, l⟩ := sym red.1 sc E nm b'
  refine (lt_or_ge _ _).imp (submodule_le_of_centralizer_test red.1 sc E nm b') fun l' => ?_
  simp only [Fintype.card_fin] at l l'
  have k : ∀ {j} {X : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ}, Is b'.A X → (n = j + 1 → Xᵀ = X → SmallVectorGluingCondition X g d) → _ := fun ⟨e, q⟩ t =>
    exists_cartan_element_half_grading red.1 sc E nm (reindexBasis b' e.symm) (q ▸ t (Fin.equiv_iff_eq.1 ⟨e⟩) (q ▸ congrArg (submatrix · e.symm e.symm) s) :)
      ⟨(hWeightMem9 𝔲 μ m).1, (hWeightMem9 𝔲 μ m).2, m0⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : j = 4 ∧ g = 24 ∧ d = 16 ∨ j = 5 ∧ g = 24 ∧ d = 16 ∨
    j = 5 ∧ g = 36 ∧ d = 27 ∨ j = 6 ∧ g = 36 ∧ d = 27 := by omega
  all_goals
    rcases cartan_matrix_classification _ b'.A (eligible_cartanMatrix b') with q | q | q | ⟨-, q⟩ | q | q | q | q | q <;> refine k q fun o s => ?_ <;>
      first | omega | exact absurd s (by decide) | skip
  exacts [congruence_A5, congruence_D5, congruence_A6.1, congruence_D6.1, congruence_E6.1, congruence_A6.2, congruence_D6.2, congruence_E6.2, congruence_A7, congruence_D7, congruence_E7]

end PureShimura2.LT.R
