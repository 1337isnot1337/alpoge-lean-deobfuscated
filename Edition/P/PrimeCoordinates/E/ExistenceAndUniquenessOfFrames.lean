/- Reading edition
Builds frames by adjoining independent vectors and uses Gram bounds and a dimension
formula for squared norms to prove uniqueness under the support hypothesis.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperations
public import P.PrimeCoordinates.C.CoordinateSubspacesAndStabilizers

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]
theorem eq_of_norm_sq_le_gram2 {x y : X} (hx : norm2 x ^ 2 ≤ pairing2 x y) (hy : norm2 y ^ 2 ≤ pairing2 x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq_norm_sq_sub_inner]
  linarith
variable [CompleteCATZeroSpace X]
theorem gram_self_box (x y : X) : pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := by
  rw [pairing2, normOf_box_sq, dist_self_box]; ring
theorem box_left_comm_of_gram_le {x y z : X} (hx : pairing2 x (y ⊞₂ z) ≤ pairing2 x y + pairing2 x z) (hy : pairing2 y (x ⊞₂ z) ≤ pairing2 y x + pairing2 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, pairing2 w x + pairing2 w y + pairing2 w z ≤ pairing2 (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [inner_box_left_of_compatible w x (y ⊞₂ z), inner_box_left_of_compatible w y z, inner_comm w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [inner_self] at h₁ h₂ h₃
  have h₄ := inner_box_left_of_compatible (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := inner_box_left_of_compatible (x ⊞₂ (y ⊞₂ z)) x z
  refine eq_of_norm_sq_le_gram2 ?_ ?_ <;> rw [normOf_box_sq, normOf_box_sq] <;> linarith [inner_comm y x, inner_comm z x, inner_comm z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (Q : VectorFiltrationSystem a)

def exists_lattice_matrix_factorization : ℝ := norm2 (Q.F (e p 0)) ^ 2
theorem norm_F_eq {d : CoordSpace p} (hd : d ≠ 0) : norm2 (Q.F d) ^ 2 = exists_lattice_matrix_factorization Q := by
  obtain ⟨g, hg, -⟩ := exists_doubling_element (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.F_equivariant g _ (e_ne_zero2 0), GroupAction2.toFiltration3, norm_mapFiltration, exists_lattice_matrix_factorization]
theorem gram_vectors_nonneg {u v : CoordSpace p} (hu : u ≠ 0) (hWitness : v ≠ 0) : 0 ≤ pairing2 (Q.F u) (Q.F v) := by
  by_cases h : u ∈ joinedRays v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.F_smul_weight r v (left_ne_zero_of_smul hu), inner_self]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := exists_jointly_surjective_system hWitness h
    rw [← Q.F_equivariant g _ (e_ne_zero2 0), ← Q.F_equivariant g _ (e_ne_zero2 1), GroupAction2.toFiltration3, GroupAction2.toFiltration3, gram_mapFiltration, Q.inner_zero_left3]
theorem flat {u v : CoordSpace p} (hWitness : v ≠ 0) (hu : u ∉ joinedRays v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := exists_jointly_surjective_system hWitness hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 0) h
  rw [← map_add, ← Q.F_equivariant g _ ne, ← Q.F_equivariant g _ (e_ne_zero2 0), ← Q.F_equivariant g _ (e_ne_zero2 1), GroupAction2.toFiltration3, GroupAction2.toFiltration3, GroupAction2.toFiltration3,
    ← isoTransfer_add, ← isoTransfer_add, Q.F_add_box_eq]

inductive PrimePowerCombination : SubFamily p → M.F → Prop
  | bot : PrimePowerCombination ⊥ 0
  | step {B x d} : PrimePowerCombination B x → d ∉ B → PrimePowerCombination (joinedRays d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : SubFamily p} {x y ξ : M.F} {d : CoordSpace p}
theorem ne_zero_of_notMem (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem exists_frame (Q : VectorFiltrationSystem a) (B : SubFamily p) [FiniteDimensional (ZMod p) B] : ∃ x, PrimePowerCombination Q B x :=
  induction_by_adjoining_lines (P := fun B => ∃ x, PrimePowerCombination Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace PrimePowerCombination
theorem fin (h : PrimePowerCombination Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : PrimePowerCombination Q B x) (g : finitaryGL p) : PrimePowerCombination Q (B.map g.1.toLinearMap) (a.toFiltration3 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, GroupAction2.toFiltration3, isoTransfer_zero]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, GroupAction2.toFiltration3, isoTransfer_add]
    change PrimePowerCombination Q _ (a.toFiltration3 g _ ⊞₂ a.toFiltration3 g _)
    rw [Q.F_equivariant g _ (ne_zero_of_notMem hd)]
    exact ih.step (by simpa using hd)
theorem fix_target_keys (h : PrimePowerCombination Q B x) {g : finitaryGL p} (hg : ∀ v ∈ B, g.1 v = v) : a.toFiltration3 g x = x := by
  induction h with
  | bot => exact isoTransfer_zero _ _
  | step _ hd ih =>
    rw [GroupAction2.toFiltration3, isoTransfer_add]
    change a.toFiltration3 g _ ⊞₂ a.toFiltration3 g _ = _
    rw [Q.F_equivariant g _ (ne_zero_of_notMem hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v hWitness => hg v (mem_sup_right hWitness)]
theorem mul_finrank_le_gram (h : PrimePowerCombination Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ pairing2 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ pairing2 ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrank_sup_line_of_notMem hd]
    linarith [inner_box_left_of_compatible ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (ne_zero_of_notMem hd)]
theorem gram_vector_frame_nonneg (h : PrimePowerCombination Q B x) (hd : d ≠ 0) : 0 ≤ pairing2 (Q.F d) x := by
  simpa using h.mul_finrank_le_gram fun u _ hu => gram_vectors_nonneg Q hd hu

variable (hQ : Q.AvoidsZeroDirection)
include hQ
theorem trace_zero_on_real_span (h : PrimePowerCombination Q B x) (hd : d ∉ B) : pairing2 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.gram_vector_frame_nonneg (ne_zero_of_notMem hd))
  obtain ⟨g, rfl, hPred⟩ := exists_doubling_element hd
  have := hQ _ (hPred.mono fun n hn => (h.map g⁻¹).fix_target_keys hn)
  rwa [← gram_mapFiltration (a.hom g) (a.size2 g Unit), ← GroupAction2.toFiltration3, ← GroupAction2.toFiltration3, ← GroupAction2.act_mul, mul_inv_cancel, GroupAction2.act_one,
    Q.F_equivariant g _ (e_ne_zero2 0)] at this
theorem norm_sq_eq_weighted_step_sum (h : PrimePowerCombination Q B x) : norm2 x ^ 2 = exists_lattice_matrix_factorization Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [normOf_box_sq, finrank_sup_line_of_notMem hd, ih, h.trace_zero_on_real_span hQ hd, norm_F_eq Q (ne_zero_of_notMem hd)]
    ring
theorem swap {u v : CoordSpace p} (h : PrimePowerCombination Q C x) (hu : u ∉ C) (hWitness : v ∉ joinedRays u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => hWitness (mem_sup_right h)
  have u0 := ne_zero_of_notMem hu
  have v0 := ne_zero_of_notMem hWitness
  refine box_left_comm_of_gram_le ?_ ?_
  · rw [(h.step hu).trace_zero_on_real_span hQ hWitness]
    exact add_nonneg (gram_vectors_nonneg Q v0 u0) (h.gram_vector_frame_nonneg v0)
  · rw [(h.step hv').trace_zero_on_real_span hQ (notMem_sup_line_swap hu hWitness)]
    exact add_nonneg (gram_vectors_nonneg Q u0 v0) (h.gram_vector_frame_nonneg u0)
private theorem eq_of_line_gram_bounds (h : PrimePowerCombination Q B x) (lines : ∀ u ∈ B, u ≠ 0 → exists_lattice_matrix_factorization Q ≤ pairing2 x (Q.F u)) (h' : PrimePowerCombination Q B y) :
    x = y := eq_of_norm_sq_le_gram2 (h.norm_sq_eq_weighted_step_sum hQ ▸ h'.mul_finrank_le_gram lines) (h'.norm_sq_eq_weighted_step_sum hQ ▸ h'.mul_finrank_le_gram lines)
theorem line_weight_le_gram (h : PrimePowerCombination Q B x) : ∀ d ∈ B, d ≠ 0 → exists_lattice_matrix_factorization Q ≤ pairing2 x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, hWitness⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrank_sup_line_of_notMem hWitness).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := ne_zero_of_notMem hWitness
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [inner_comm]
  obtain rfl | hLowerPos := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [inner_box_left_of_compatible (Q.F u) (Q.F v) x, gram_vectors_nonneg Q d0 v0, lines u hu d0, inner_comm x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.F_smul_weight r v hLowerPos, gram_self_box, norm_F_eq Q v0, h.trace_zero_on_real_span hQ hWitness, add_zero]
  by_cases hB : B ≤ joinedRays u
  · obtain rfl : B = joinedRays u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.eq_of_line_gram_bounds hQ lines (PrimePowerCombination.bot.step (by simpa using u0)), box_zero, ← Q.F_smul_weight r v hLowerPos,
      ← flat Q u0 (by simpa [smul_mem_iff _ hLowerPos] using hWitness), gram_self_box, norm_F_eq Q d0]
    exact le_add_of_nonneg_right (gram_vectors_nonneg Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, hPhiWOne, hPhiProp⟩ := exists_homogeneous_chart_numerator hwu
    have split := line_sup_inf_ker_eq hw (hPhiWOne ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := exists_frame Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [hPhiWOne] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => hWitness h.1
    have dim' : finrank (ZMod p) ↥(joinedRays v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(joinedRays v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrank_sup_line_of_notMem hv', finrank_eq_finrank_inf_ker_add_one hw (hPhiWOne ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, hPhiProp u (mem_span_singleton_self u)⟩)) d0
    rw [h.eq_of_line_gram_bounds hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ hWitness)]
    linarith [inner_box_left_of_compatible (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), gram_vectors_nonneg Q d0 (ne_zero_of_notMem hw'),
      inner_comm (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem unique2 (h : PrimePowerCombination Q B x) (h' : PrimePowerCombination Q B y) : x = y := h.eq_of_line_gram_bounds hQ (h.line_weight_le_gram hQ) h'
end PrimePowerCombination

end AuxiliaryTheory.PrimeCoordinates.Top
