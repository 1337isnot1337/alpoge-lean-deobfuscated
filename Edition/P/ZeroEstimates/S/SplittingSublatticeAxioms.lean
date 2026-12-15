/- Reading edition
Verifies closure, matrix map and comap stability, scaling commutation, and shift
invariance axioms for the supported and finite-distance sublattices induced by a direct
splitting.
-/

module
public import P.ZeroEstimates.S.SplittingSublatticeScaling

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SplittingSublattice
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {actionData2 : ScalarInvariantTransfer T ω f} {B : DirectSplitting T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem J_origin_pow (κ : Type) [Fintype κ] : actionData2.J κ ((actionData2.unitSubmodule2 B).pow κ) = B.u κ := actionData2.J_directSplitting_pow B κ

theorem J_map_intMatrix (t : Matrix κ ι ℤ) (A : actionData2.Q.toSubmoduleModel.Sub ι) :
    actionData2.J κ (A.map t) = (actionData2.J ι A).map (reg2 ω (toCoordPolynomial t)) := actionData2.actOn2 t A

theorem J_comap_intMatrix (t : Matrix κ ι ℤ) (A : actionData2.Q.toSubmoduleModel.Sub κ) :
    actionData2.J ι (A.comap2 t) = (actionData2.J κ A).comap2 (reg2 ω (toCoordPolynomial t)) := actionData2.mapAct t A

theorem J_scale_of_mem_closed {A : actionData2.Q.toSubmoduleModel.Sub κ} (hA : actionData2.J κ A ∈ T.C (κ × D)) (r : ℝ) :
    actionData2.J κ (tensorPowShift actionData2 r A) = T.scale2 r (actionData2.J κ A) := by
  classical
  exact actionData2.J_invJ (ring_invariant_shift hA (actionData2.isScalarInvariant_J A) r)

theorem u_le_comap_u (t : Matrix κ ι ℤ) : B.u ι ≤ (B.u κ).comap2 (reg2 ω (toCoordPolynomial t)) :=
  SubmoduleModel.Sub.map_le_iff_le_comap2.1 (B.op (toCoordPolynomial t))

theorem bot_mem_closedSupported : (⊥ : actionData2.Q.toSubmoduleModel.Sub κ) ∈ supportedSublattice actionData2 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [actionData2.J_bot]
  exacts [T.bot_mem' _, DirectSplitting.supported_on_bot B]

theorem map_mem_closedSupported (t : Matrix κ ι ℤ) : ∀ S ∈ supportedSublattice actionData2 B ι, S.map t ∈ supportedSublattice actionData2 B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [J_map_intMatrix]
  exacts [T.mapMem _ _ hS.1, DirectSplitting.Support2.map25 B hS.2 (toCoordPolynomial t)]

theorem inf_comap_mem_closedSupported (t : Matrix κ ι ℤ) : ∀ S ∈ supportedSublattice actionData2 B ι, ∀ S' ∈ supportedSublattice actionData2 B κ, S ⊓ S'.comap2 t ∈ supportedSublattice actionData2 B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [actionData2.J_inf, J_comap_intMatrix]
  exacts [T.inf_comap _ _ hS.1 _ hS'.1, DirectSplitting.Support2.mono B hS.2 inf_le_left]

theorem rel_origin_pow_ne_top (hf : 0 < f) : ∀ A ∈ finiteRelSublattice actionData2 B κ,
    actionData2.Q.rel A ((actionData2.unitSubmodule2 B).pow κ) ≠ ∞ ∧ actionData2.Q.rel ((actionData2.unitSubmodule2 B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [actionData2.rel_ne_top_iff hf, actionData2.rel_ne_top_iff hf, J_origin_pow]
  exact ⟨B.rel_ne_top_of_supportedOn hA.1.2, hA.2⟩

theorem inf_comap_mem_finiteRelSublattice (t : Matrix κ ι ℤ) : ∀ A ∈ finiteRelSublattice actionData2 B ι, ∀ A' ∈ finiteRelSublattice actionData2 B κ, A ⊓ A'.comap2 t ∈ finiteRelSublattice actionData2 B ι := by
  intro A hA A' hA'
  refine ⟨inf_comap_mem_closedSupported t A hA.1 A' hA'.1, ?_⟩
  rw [actionData2.J_inf, J_comap_intMatrix]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (rel_inf_right_le3 _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((rel_mono_left2 (u_le_comap_u t) _).trans (MeasuredSystem.rel_comap_le _ _ _ _))

theorem map_sup_mem_finiteRelSublattice (t : Matrix κ ι ℤ) : ∀ A ∈ finiteRelSublattice actionData2 B ι, ∀ A' ∈ finiteRelSublattice actionData2 B κ, A.map t ⊔ A' ∈ finiteRelSublattice actionData2 B κ := by
  intro A hA A' hA'
  refine ⟨(supportedSublattice actionData2 B κ).sup_mem (map_mem_closedSupported t A hA.1) hA'.1, ?_⟩
  rw [actionData2.J_sup]
  exact ne_top_of_le_ne_top hA'.2 (rel_anti_right2 _ le_sup_right)

theorem map_and_comap_mem_finiteRelSublattice [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ finiteRelSublattice actionData2 B ι, A.map t ∈ finiteRelSublattice actionData2 B κ) ∧ ∀ A ∈ finiteRelSublattice actionData2 B ι, A.comap2 s ∈ finiteRelSublattice actionData2 B κ := by
  refine ⟨fun A hA => ⟨map_mem_closedSupported t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
  · have hle : (actionData2.unitSubmodule2 B).pow κ ≤ ((actionData2.unitSubmodule2 B).pow ι).map t := by
      calc (actionData2.unitSubmodule2 B).pow κ = ((actionData2.unitSubmodule2 B).pow κ).map (t * s) := by rw [h, SubmoduleModel.Sub.map_one2]
        _ = (((actionData2.unitSubmodule2 B).pow κ).map s).map t := (SubmoduleModel.Sub.map_map2 _ _ _).symm
        _ ≤ ((actionData2.unitSubmodule2 B).pow ι).map t := SubmoduleModel.Sub.map_mono2 _ (by
          rw [← (actionData2.J ι).le_iff_le, J_map_intMatrix, J_origin_pow, J_origin_pow]
          exact B.op (toCoordPolynomial s))
    have h1 := rel_mono_left2 ((actionData2.J κ).monotone hle) (actionData2.J κ (A.map t))
    rw [J_origin_pow, J_map_intMatrix, J_map_intMatrix, J_origin_pow] at h1
    rw [J_map_intMatrix]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (MeasuredSystem.rel_map_le _ _ _ _))
  · rw [comap_of_left_inv h]
    exact map_mem_closedSupported t _ (inf_comap_mem_closedSupported _ A hA.1 ⊥ bot_mem_closedSupported)
  · rw [J_comap_intMatrix]
    exact ne_top_of_le_ne_top hA.2 ((rel_mono_left2 (u_le_comap_u s) _).trans (MeasuredSystem.rel_comap_le _ _ _ _))

theorem finiteRel_le_closedSupported (κ : Type) [Fintype κ] : finiteRelSublattice actionData2 B κ ≤ supportedSublattice actionData2 B κ := fun _ hA => hA.1

theorem scale_le_self_of_nonneg (t : ℝ) (ht : 0 ≤ t) : ∀ S ∈ supportedSublattice actionData2 B κ, tensorPowShift actionData2 t S ≤ S := by
  intro S hS
  rw [← (actionData2.J κ).le_iff_le, embed_scale_eq_tensorPow hS]
  exact T.pow_le_pow_of_le t ht _ hS.1

theorem scale_sup_scale_origin_pow (t φ : ℝ) : ∀ S ∈ supportedSublattice actionData2 B κ, tensorPowShift actionData2 t S ⊔ tensorPowShift actionData2 φ ((actionData2.unitSubmodule2 B).pow κ) =
    tensorPowShift actionData2 t (S ⊔ tensorPowShift actionData2 (φ - t) ((actionData2.unitSubmodule2 B).pow κ)) := by
  intro S hS
  have ho := pow_mem_supportedSublattice (actionData2 := actionData2) (B := B) κ
  have hs : S ⊔ tensorPowShift actionData2 (φ - t) ((actionData2.unitSubmodule2 B).pow κ) ∈ supportedSublattice actionData2 B κ := (supportedSublattice actionData2 B κ).sup_mem hS (scale_mem_supportedSublattice ho _)
  apply (actionData2.J κ).injective
  rw [actionData2.J_sup, embed_scale_eq_tensorPow hS, embed_scale_eq_tensorPow ho, embed_scale_eq_tensorPow hs, actionData2.J_sup, embed_scale_eq_tensorPow ho, J_origin_pow,
    Closed2.shift_sup _ hS.1 (T.tensorPow_mem _ _ B.u_mem_class), ← Closed2.shift_add5 _ _ B.u_mem_class, add_sub_cancel]

theorem sup_scale_origin_pow_mem_finiteRel (φ : ℝ) : ∀ S ∈ supportedSublattice actionData2 B κ, S ⊔ tensorPowShift actionData2 φ ((actionData2.unitSubmodule2 B).pow κ) ∈ finiteRelSublattice actionData2 B κ := by
  intro S hS
  refine ⟨(supportedSublattice actionData2 B κ).sup_mem hS (scale_mem_supportedSublattice (pow_mem_supportedSublattice κ) _), ?_⟩
  rw [actionData2.J_sup, embed_scale_pow_eq_tensorPow_u]
  exact ne_top_of_le_ne_top (rel_u_tensorPow_ne_top φ) (rel_anti_right2 _ le_sup_right)

theorem scale_sup (r : ℝ) {A A' : actionData2.Q.toSubmoduleModel.Sub κ} (hA : A ∈ supportedSublattice actionData2 B κ) (hA' : A' ∈ supportedSublattice actionData2 B κ) :
    tensorPowShift actionData2 r (A ⊔ A') = tensorPowShift actionData2 r A ⊔ tensorPowShift actionData2 r A' := by
  apply (actionData2.J κ).injective
  rw [embed_scale_eq_tensorPow ((supportedSublattice actionData2 B κ).sup_mem hA hA'), actionData2.J_sup, actionData2.J_sup, embed_scale_eq_tensorPow hA, embed_scale_eq_tensorPow hA', Closed2.shift_sup _ hA.1 hA'.1]

theorem scale_map2 (r : ℝ) (t : Matrix κ ι ℤ) {A : actionData2.Q.toSubmoduleModel.Sub ι} (hA : A ∈ supportedSublattice actionData2 B ι) :
    tensorPowShift actionData2 r (A.map t) = (tensorPowShift actionData2 r A).map t := by
  apply (actionData2.J κ).injective
  rw [embed_scale_eq_tensorPow (map_mem_closedSupported t A hA), J_map_intMatrix, J_map_intMatrix, embed_scale_eq_tensorPow hA, Closed2.shift_map _ _ hA.1]

theorem scale_inf_comap (r : ℝ) (t : Matrix κ ι ℤ) {A : actionData2.Q.toSubmoduleModel.Sub ι} (hA : A ∈ supportedSublattice actionData2 B ι)
    {A' : actionData2.Q.toSubmoduleModel.Sub κ} (hA' : A' ∈ supportedSublattice actionData2 B κ) :
    tensorPowShift actionData2 r (A ⊓ A'.comap2 t) = tensorPowShift actionData2 r A ⊓ (tensorPowShift actionData2 r A').comap2 t := by
  apply (actionData2.J ι).injective
  rw [embed_scale_eq_tensorPow (inf_comap_mem_closedSupported t A hA A' hA'), actionData2.J_inf, actionData2.J_inf, J_comap_intMatrix, J_comap_intMatrix, embed_scale_eq_tensorPow hA, embed_scale_eq_tensorPow hA',
    Closed2.shift_inf_comap _ _ hA.1 hA'.1]

theorem scale_bot (r : ℝ) : tensorPowShift actionData2 r (⊥ : actionData2.Q.toSubmoduleModel.Sub κ) = ⊥ := by
  apply (actionData2.J κ).injective
  rw [J_scale_of_mem_closed (by rw [actionData2.J_bot]; exact T.bot_mem' _), actionData2.J_bot, Closed2.shift_bot]

theorem scale_comap_of_mul_eq_one [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : actionData2.Q.toSubmoduleModel.Sub ι} (hA : A ∈ supportedSublattice actionData2 B ι) :
    tensorPowShift actionData2 r (A.comap2 s) = (tensorPowShift actionData2 r A).comap2 s := by
  rw [comap_of_left_inv h, comap_of_left_inv h, scale_map2 r t (inf_comap_mem_closedSupported _ A hA ⊥ bot_mem_closedSupported),
    scale_inf_comap r _ hA bot_mem_closedSupported, scale_bot]

theorem scale_blockSum (r : ℝ) {A : actionData2.Q.toSubmoduleModel.Sub ι} (hA : A ∈ supportedSublattice actionData2 B ι) {A' : actionData2.Q.toSubmoduleModel.Sub κ}
    (hA' : A' ∈ supportedSublattice actionData2 B κ) : tensorPowShift actionData2 r (A.blockSum A') = (tensorPowShift actionData2 r A).blockSum (tensorPowShift actionData2 r A') := by
  classical
  have hC : actionData2.J (ι ⊕ κ) (A.blockSum A') ∈ T.C ((ι ⊕ κ) × D) := by
    rw [actionData2.mapUnion]
    exact T.mapMem _ _ (T.sumMem _ hA.1 _ hA'.1)
  apply (actionData2.J (ι ⊕ κ)).injective
  rw [J_scale_of_mem_closed hC, actionData2.mapUnion, actionData2.mapUnion, embed_scale_eq_tensorPow hA, embed_scale_eq_tensorPow hA',
    Closed2.shift_map _ _ (T.sumMem _ hA.1 _ hA'.1), Closed2.shift_blockSum _ hA.1 hA'.1]

theorem imageShift_add (s t : ℝ) (κ : Type) [Fintype κ] (A : finiteRelSublattice actionData2 B κ) :
    shiftOrderIso actionData2 B (s + t) κ A = shiftOrderIso actionData2 B s κ (shiftOrderIso actionData2 B t κ A) := by
  apply Subtype.ext
  rw [imageShift_val, imageShift_val, imageShift_val, neg_add, scale_add2 _ _ A.2.1]

theorem rel_imageShift (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (A A' : finiteRelSublattice actionData2 B κ) :
    actionData2.Q.rel (shiftOrderIso actionData2 B s κ A).1 (shiftOrderIso actionData2 B s κ A').1 = actionData2.Q.rel A.1 A'.1 := by
  rw [imageShift_val, imageShift_val, actionData2.rel_eq_scaled_rel hf, actionData2.rel_eq_scaled_rel hf, embed_scale_eq_tensorPow A.2.1, embed_scale_eq_tensorPow A'.2.1,
    Closed2.rel_tensor_self _ A.2.1.1 A'.2.1.1]

theorem origin_pow_le_and_rel_imageShift (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (hs : 0 ≤ s) :
    (actionData2.unitSubmodule2 B).pow κ ≤ (shiftOrderIso actionData2 B s κ ⟨_, pow_mem_finiteRelSublattice κ⟩).1 ∧
    actionData2.Q.rel (shiftOrderIso actionData2 B s κ ⟨_, pow_mem_finiteRelSublattice κ⟩).1 ((actionData2.unitSubmodule2 B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [imageShift_val]
  have hm : T.scale2 (-s) (B.u κ) ∈ T.C (κ × D) := T.tensorPow_mem _ _ B.u_mem_class
  have e : B.u κ = T.scale2 s (T.scale2 (-s) (B.u κ)) := by
    rw [← Closed2.shift_add5 _ _ B.u_mem_class, add_neg_cancel, Closed2.shift_zero B.u_mem_class]
  refine ⟨?_, ?_⟩
  · rw [← (actionData2.J κ).le_iff_le, embed_scale_pow_eq_tensorPow_u, J_origin_pow]
    calc B.u κ = T.scale2 s (T.scale2 (-s) (B.u κ)) := e
      _ ≤ T.scale2 (-s) (B.u κ) := T.pow_le_pow_of_le s hs _ hm
  · rw [actionData2.rel_eq_scaled_rel hf, embed_scale_pow_eq_tensorPow_u, J_origin_pow]
    have e2 : T.rel (T.scale2 (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.scale2 s (B.u κ)) := by
      rw [← Closed2.rel_tensor_self s hm B.u_mem_class, ← e]
    rw [e2, (B.pure κ).rel_tensor_self hs, B.rk]
    have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

end SplittingSublattice

end ZeroEstimates.Field
