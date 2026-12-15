/- Reading edition
Combines a weight basis, root data, and simple subalgebra reduction to prove that the
trivial-submodule centralizer of a non-normalizing simple subalgebra has dimension at
least four.
-/

import P.PureShimura.M.MinusculeWeightsExceptionalRealization
import P.PureShimura.C.CartanWeightBasesAndKillingForm
import P.PureShimura.E.ExceptionalCentralizerRankBound

set_option autoImplicit false
namespace PureShimura2.LT.R
open Matrix PureShimura2.Lie LieAlgebra Finset

theorem centralizer_rank_bound_holds : BinaryPolynomial2.ExceptionalCentralizerRankBound := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, ⟨m, z, a, p⟩, m0⟩ n => by
  obtain ⟨κ, _, B, w, W⟩ := exists_weightBasis b
  obtain ⟨R, rfl, va⟩ := exists_root_realization_of_basis b B W.norm_charpoly_root_le W.tor W.inj (fun i => W.ex (isRoot_single i)) (exists_cartan_with_root_values b) fun _ => W.model_hom_ext_of_projection
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → HasRootRealization M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ∃ g d, ExponentVector R.ω g d := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, hNEq⟩ := exists_dualPairing (eligible_cartanMatrix b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨_, _, exponent_vector_of_e6_e7_data (ρ := LocalChartData3 b.A) t e (by rw [← q']; exact ⟨hNEq.isActiveSlot.two, hNEq.pos, ⟨hNEq.norm_eq_two_of_isRoot, hNEq.isRoot_of_norm_eq_two⟩⟩)
      (by rw [← q']; exact fun P a c v => isRoot_induction a c) W.mem_roots_map_of_eval_eq_zero (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c⟩
  obtain ⟨g, d, E⟩ := ty.elim (is · (by decide) e6_weight_system.1 (.inl ⟨rfl, rfl, by rw [e6_weight_system.2]⟩))
    (is · (by decide) e7_weight_system.1 (.inr ⟨rfl, rfl, by rw [e7_weight_system.2]⟩))
  exact firstRadius.hundred_le_lam red.1 (fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]) E
    ⟨show R.cartanEmbedding μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1,
      (family_iff_of_roots_eq_range W.mem_roots_map_of_eval_eq_zero fun _ => W.ex).2 m, m0⟩ n

end PureShimura2.LT.R
