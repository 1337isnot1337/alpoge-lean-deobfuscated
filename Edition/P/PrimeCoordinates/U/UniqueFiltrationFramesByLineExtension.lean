/- Reading edition
Constructs filtration frames by successively adjoining independent lines and proves
uniqueness using Gram bounds and a squared norm formula proportional to dimension.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperationsPart2
public import P.PrimeCoordinates.C.CoordinateSubspacesAndFinitaryActions

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]
theorem eq_of_norm_sq_le_gram2 {x y : X} (hx : norm2 x ^ 2 ≤ pairing2 x y) (hy : norm2 y ^ 2 ≤ pairing2 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [MetricCone.dist_sq_eq_norm_sq_sub_inner x y, dist_nonneg (x := x) (y := y)])

variable [CompleteCATZeroSpace X]
theorem gram_self_box (x y : X) : pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := by
  have h := MetricCone.dist_sq_eq_norm_sq_sub_inner x (x ⊞₂ y)
  rw [MetricCone.dist_self_box, MetricCone.normOf_box_sq] at h
  linarith

theorem box_left_comm_of_gram_le {x y z : X} (hx : pairing2 x (y ⊞₂ z) ≤ pairing2 x y + pairing2 x z)
    (hy : pairing2 y (x ⊞₂ z) ≤ pairing2 y x + pairing2 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine eq_of_norm_sq_le_gram2 ?_ ?_ <;> linarith [inner_box_left_of_compatible (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), inner_box_left_of_compatible x y z,
    inner_box_left_of_compatible (x ⊞₂ (y ⊞₂ z)) x z, gram_self_box x (y ⊞₂ z), inner_box_left_of_compatible y x (y ⊞₂ z), gram_self_box y z,
    inner_box_left_of_compatible z x (y ⊞₂ z), inner_box_left_of_compatible z y z, inner_self z, normOf_box_sq x (y ⊞₂ z), normOf_box_sq y z,
    normOf_box_sq y (x ⊞₂ z), normOf_box_sq x z,
    inner_comm x y, inner_comm x z, inner_comm y z, inner_comm (x ⊞₂ (y ⊞₂ z)) x, inner_comm (x ⊞₂ (y ⊞₂ z)) y,
    inner_comm (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
  (Q : VectorFiltrationSystem a)

def exists_lattice_matrix_factorization : ℝ := norm2 (Q.F (e p 0)) ^ 2

private theorem to_filtration_box (g : finitaryGL p) (z w : M.F) : a.toFiltration3 g (z ⊞₂ w) = a.toFiltration3 g z ⊞₂ a.toFiltration3 g w :=
  isoTransfer_add _ _ z w


theorem norm_from_zero_filtration_eq {d : CoordSpace p} (hd : d ≠ 0) : norm2 (Q.F d) ^ 2 = exists_lattice_matrix_factorization Q := by
  obtain ⟨g, hg, -⟩ := exists_doubling_element (B := ⊥) (d := d) (by simpa using hd)
  rw [exists_lattice_matrix_factorization, ← hg, ← Q.F_equivariant2 g _ (e_ne_zero2 0)]
  exact congrArg (· ^ 2) (norm_mapFiltration _ _ _)

theorem gram_vectors_nonneg {u v : CoordSpace p} (hu : u ≠ 0) (hWitness : v ≠ 0) : 0 ≤ pairing2 (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ joinedRays u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.F_smul_weight c u fun hc => hWitness (by simp [hc]), MetricCone.inner_self]
    positivity
  obtain ⟨g, h0, h1⟩ := exists_jointly_surjective_system hu huv
  rw [← h0, ← h1, ← Q.F_equivariant2 g _ (e_ne_zero2 0), ← Q.F_equivariant2 g _ (e_ne_zero2 1), inner_comm]
  exact ((gram_mapFiltration _ _ _ _).trans Q.gram_F_F_eq_zero).ge

theorem flat {u v : CoordSpace p} (hWitness : v ≠ 0) (hu : u ∉ joinedRays v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := exists_jointly_surjective_system hWitness hu
  have := congrArg (a.toFiltration3 g) Q.F_add_box_eq
  rwa [to_filtration_box, to_filtration_box, Q.F_equivariant2 g _ fun h => by simpa using congrArg (coordForm2 p 0) h,
    Q.F_equivariant2 g _ (e_ne_zero2 1), Q.F_equivariant2 g _ (e_ne_zero2 0),
    map_add, h0, h1] at this

inductive PrimePowerCombination : SubFamily p → M.F → Prop
  | bot : PrimePowerCombination ⊥ 0
  | step {B x d} : PrimePowerCombination B x → d ∉ B → PrimePowerCombination (joinedRays d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : SubFamily p} {x y ξ : M.F} {d : CoordSpace p}
theorem ne_zero_of_notMem (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem exists_frame (Q : VectorFiltrationSystem a) (B : SubFamily p) [FiniteDimensional (ZMod p) B] : ∃ x, PrimePowerCombination Q B x :=
  induction_by_adjoining_lines (P := fun D => ∃ x, PrimePowerCombination Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ =>
    ⟨_, hx.step hd⟩

namespace PrimePowerCombination
theorem fin (h : PrimePowerCombination Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact Submodule.finiteDimensional_sup _ _

theorem map (h : PrimePowerCombination Q B x) (g : finitaryGL p) : PrimePowerCombination Q (B.map g.1.toLinearMap) (a.toFiltration3 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.toFiltration3 g 0 = 0 from isoTransfer_zero _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, to_filtration_box,
      Q.F_equivariant2 g d (ne_zero_of_notMem hd)]
    exact ih.step fun hm => hd (by obtain ⟨w, hw, hMapEq⟩ := mem_map.1 hm; rwa [← g.1.injective hMapEq])

theorem fixed_of_fixing_vectors (h : PrimePowerCombination Q B x) {g : finitaryGL p} (hg : ∀ v ∈ B, g.1 v = v) : a.toFiltration3 g x = x := by
  induction h with
  | bot => exact isoTransfer_zero _ _
  | @step B x d h hd ih =>
    rw [to_filtration_box, Q.F_equivariant2 g d (ne_zero_of_notMem hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw => hg w (mem_sup_right hw)]

theorem mul_finrank_le_gram (h : PrimePowerCombination Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ pairing2 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ pairing2 ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [finrank_sup_line_of_notMem hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (ne_zero_of_notMem hd),
      ih fun w hw => ht w (mem_sup_right hw), inner_box_left_of_compatible ξ (Q.F d) x]

theorem gram_vector_frame_nonneg (h : PrimePowerCombination Q B x) (hd : d ≠ 0) : 0 ≤ pairing2 (Q.F d) x := by
  simpa using h.mul_finrank_le_gram fun w _ hw => gram_vectors_nonneg Q hd hw

variable (hQ : Q.AvoidsZeroDirection)
include hQ
theorem trace_zero_on_real_span (h : PrimePowerCombination Q B x) (hd : d ∉ B) : pairing2 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.gram_vector_frame_nonneg (ne_zero_of_notMem hd))
  obtain ⟨g, hg, hGSpec⟩ := exists_doubling_element hd
  rw [← hg, ← Q.F_equivariant2 g _ (e_ne_zero2 0), ← GroupAction2.act_one (a := a) (x := x), ← mul_inv_cancel g,
    GroupAction2.act_mul]
  exact (gram_mapFiltration _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [hGSpec] with n hn using (h.map g⁻¹).fixed_of_fixing_vectors hn

theorem norm_sq_eq_weighted_step_sum (h : PrimePowerCombination Q B x) : norm2 x ^ 2 = exists_lattice_matrix_factorization Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [normOf_box_sq, ih, norm_from_zero_filtration_eq Q (ne_zero_of_notMem hd), h.trace_zero_on_real_span hQ hd, finrank_sup_line_of_notMem hd]
    ring

theorem swap {u v : CoordSpace p} (h : PrimePowerCombination Q C x) (hu : u ∉ C) (hWitness : v ∉ joinedRays u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := ne_zero_of_notMem hu
  have hNz2 := ne_zero_of_notMem hWitness
  apply box_left_comm_of_gram_le
  · rw [(h.step hu).trace_zero_on_real_span hQ hWitness]
    linarith [gram_vectors_nonneg Q hNz2 hu0, h.gram_vector_frame_nonneg hNz2]
  · rw [(h.step fun hMemRight => hWitness (mem_sup_right hMemRight)).trace_zero_on_real_span hQ (notMem_sup_line_swap hu hWitness)]
    linarith [gram_vectors_nonneg Q hu0 hNz2, h.gram_vector_frame_nonneg hu0]

private theorem eq_of_line_gram_bounds (h : PrimePowerCombination Q B x) (lines : ∀ u ∈ B, u ≠ 0 → exists_lattice_matrix_factorization Q ≤ pairing2 x (Q.F u))
    (h' : PrimePowerCombination Q B y) :
    x = y := by
  have := h'.mul_finrank_le_gram lines
  exact eq_of_norm_sq_le_gram2 (by rwa [h.norm_sq_eq_weighted_step_sum hQ]) (by rwa [h'.norm_sq_eq_weighted_step_sum hQ])

theorem line_weight_le_gram (h : PrimePowerCombination Q B x) : ∀ d ∈ B, d ≠ 0 → exists_lattice_matrix_factorization Q ≤ pairing2 x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, PrimePowerCombination Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      exists_lattice_matrix_factorization Q ≤ pairing2 x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h hWitness =>
  have := h.fin
  have hNz2 := ne_zero_of_notMem hWitness
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrank_sup_line_of_notMem hWitness]
    linarith
  have hGramLowerAdd : ∀ u Y, u ≠ 0 → exists_lattice_matrix_factorization Q ≤ pairing2 Y (Q.F w) → exists_lattice_matrix_factorization Q ≤ pairing2 (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY => by
    rw [inner_comm] at hY ⊢
    linarith [inner_box_left_of_compatible (Q.F w) (Q.F u) Y, gram_vectors_nonneg Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact hGramLowerAdd v x hNz2 (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 => hwB (by simpa [h0] using ht)
  by_cases hScalarCondition : t = 0
  · rw [hScalarCondition, add_zero, Q.F_smul_weight r v hr, inner_comm, gram_self_box, norm_from_zero_filtration_eq Q hNz2]
    linarith [h.gram_vector_frame_nonneg hNz2]
  by_cases hle : B ≤ joinedRays t
  · have hB : B = joinedRays t := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx : x = Q.F t := eq_of_line_gram_bounds hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [box_zero] using PrimePowerCombination.bot.step (Q := Q) (d := t) (by simpa using hScalarCondition))
    rw [hx, ← Q.F_smul_weight r v hr,
      ← flat Q hScalarCondition fun hm => hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      inner_comm, gram_self_box, norm_from_zero_filtration_eq Q hw0]
    linarith [gram_vectors_nonneg Q hw0 hScalarCondition]
  obtain ⟨w', hwMem2, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := exists_homogeneous_chart_numerator hwt
  have hPhiNeZero : φ w' ≠ 0 := hφ ▸ one_ne_zero
  have hsup := line_sup_inf_ker_eq hwMem2 hPhiNeZero
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := Submodule.finiteDimensional_of_le inf_le_left
  have hWNotMemD : w' ∉ D := fun hm => hPhiNeZero (mem_inf.1 hm).2
  have hVNotMemD : v ∉ D := fun hm => hWitness (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := exists_frame Q D
  rw [eq_of_line_gram_bounds hQ h (ih _ hlt h rfl) (hsup ▸ hz.step hWNotMemD), hz.swap hQ hWNotMemD (by rwa [hsup])]
  refine hGramLowerAdd w' _ (ne_zero_of_notMem hWNotMemD) (ih _ ?_ (hz.step hVNotMemD) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrank_sup_line_of_notMem hVNotMemD, ← finrank_eq_finrank_inf_ker_add_one hwMem2 hPhiNeZero]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem unique2 (h : PrimePowerCombination Q B x) (h' : PrimePowerCombination Q B y) : x = y :=
  eq_of_line_gram_bounds hQ h (h.line_weight_le_gram hQ) h'

end PrimePowerCombination

end AuxiliaryTheory.PrimeCoordinates.Top
