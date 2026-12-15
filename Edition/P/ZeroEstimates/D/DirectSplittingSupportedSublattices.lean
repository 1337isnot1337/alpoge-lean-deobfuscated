/- Reading edition
Proves a pullback formula for matrix retractions, defines sublattices of closed and
finite-relative-index submodules supported on a direct splitting, and verifies
compatibility of the induced scaling operator with embeddings and powers.
-/

module
public import P.ZeroEstimates.D.DirectSplittingTransfer

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem comap_of_left_inv {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.comap2 s = (A ⊓ (⊥ : M.Sub ι).comap2 (1 - s * t)).map t := by
  ext y
  simp only [SubmoduleModel.Sub.val_comap, SubmoduleModel.Sub.val_map, SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_bot2, Submodule.mem_comap,
    Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · intro hy
    refine ⟨act2 M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [arithmeticAction_sub_apply, arithmeticAction_one_apply, ← arithmeticAction_comp_apply, arithmeticAction_comp_apply t s, h, arithmeticAction_one_apply, sub_self]
    · rw [arithmeticAction_comp_apply, h, arithmeticAction_one_apply]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [arithmeticAction_sub_apply, arithmeticAction_one_apply, sub_eq_zero] at hx0
    rw [arithmeticAction_comp_apply, ← hx0]
    exact hx

theorem DirectSplitting.rel_ne_top_of_supportedOn {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (B : DirectSplitting T ω f) {κ : Type}
    [Fintype κ] {X : T.Sub (κ × D)} (h : B.Support2 X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, hPhiNonneg⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.scale2 (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    have e := Closed2.rel_tensor_self φ (T.tensorPow_mem (-φ) _ (B.u_mem_class (κ := κ))) (B.u_mem_class (κ := κ))
    rw [← Closed2.shift_add5 _ _ B.u_mem_class, add_neg_cancel, Closed2.shift_zero B.u_mem_class] at e
    rw [← e, (B.pure κ).rel_tensor_self hPhiNonneg]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.rel_triangle _ _ _)

namespace SplittingSublattice
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (actionData2 : ScalarInvariantTransfer T ω f) (B : DirectSplitting T ω f)

def supportedSublattice (κ : Type) [Fintype κ] : Sublattice (actionData2.Q.toSubmoduleModel.Sub κ) where
  carrier := {A | actionData2.J κ A ∈ T.C (κ × D) ∧ B.Support2 (actionData2.J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [actionData2.J_sup]
    exacts [(T.C _).sup_mem hA.1 hA'.1, DirectSplitting.Support2.sup2 B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [actionData2.J_inf]
    exacts [(T.C _).inf_mem hA.1 hA'.1, DirectSplitting.Support2.mono B hA.2 inf_le_left]

def finiteRelSublattice (κ : Type) [Fintype κ] : Sublattice (actionData2.Q.toSubmoduleModel.Sub κ) where
  carrier := {A | A ∈ supportedSublattice actionData2 B κ ∧ T.rel (B.u κ) (actionData2.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(supportedSublattice actionData2 B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [actionData2.J_sup]
    exact ne_top_of_le_ne_top hA.2 (rel_anti_right2 _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(supportedSublattice actionData2 B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [actionData2.J_inf]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (rel_inf_right_le3 _ _ _)

def tensorPowShift (r : ℝ) {κ : Type} [Fintype κ] (A : actionData2.Q.toSubmoduleModel.Sub κ) : actionData2.Q.toSubmoduleModel.Sub κ := actionData2.invJ (T.scale2 r (actionData2.J κ A))

variable {actionData2 B}

theorem embed_scale_eq_tensorPow {κ : Type} [Fintype κ] {A : actionData2.Q.toSubmoduleModel.Sub κ} (hA : A ∈ supportedSublattice actionData2 B κ) (r : ℝ) :
    actionData2.J κ (tensorPowShift actionData2 r A) = T.scale2 r (actionData2.J κ A) := by
  classical
  exact actionData2.J_invJ (ring_invariant_shift hA.1 (actionData2.isScalarInvariant_J A) r)

theorem scale_mem_supportedSublattice {κ : Type} [Fintype κ] {A : actionData2.Q.toSubmoduleModel.Sub κ} (hA : A ∈ supportedSublattice actionData2 B κ) (r : ℝ) :
    tensorPowShift actionData2 r A ∈ supportedSublattice actionData2 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [embed_scale_eq_tensorPow hA]
  exacts [T.tensorPow_mem _ _ hA.1, DirectSplitting.Support2.scale2 B hA.1 hA.2 r]

theorem pow_mem_supportedSublattice (κ : Type) [Fintype κ] : (actionData2.unitSubmodule2 B).pow κ ∈ supportedSublattice actionData2 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [actionData2.J_directSplitting_pow]
  exacts [B.u_mem_class, DirectSplitting.supported_on_u B]

theorem pow_mem_finiteRelSublattice (κ : Type) [Fintype κ] : (actionData2.unitSubmodule2 B).pow κ ∈ finiteRelSublattice actionData2 B κ :=
  ⟨pow_mem_supportedSublattice κ, by rw [actionData2.J_directSplitting_pow, T.rel_eq_zero_of_le le_rfl]; exact ENNReal.zero_ne_top⟩

theorem embed_scale_pow_eq_tensorPow_u (κ : Type) [Fintype κ] (r : ℝ) :
    actionData2.J κ (tensorPowShift actionData2 r ((actionData2.unitSubmodule2 B).pow κ)) = T.scale2 r (B.u κ) := by
  rw [embed_scale_eq_tensorPow (pow_mem_supportedSublattice κ), actionData2.J_directSplitting_pow]

end SplittingSublattice

end ZeroEstimates.Field
