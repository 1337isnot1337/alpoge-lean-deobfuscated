/- Reading edition
Establishes that closed and finite-distance sublattices are closed under symmetric
relative-distance limits and constructs a limit element matching every stage of a
compatible truncated sequence.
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


namespace ClosedLimit

theorem mem_closed_of_tendsto_rel {T : Closed2} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := Closed2.base_pow_mem_closed
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P => by
    rw [rel_sup_eq_of_le A (le_sup_right : P ≤ A' ⊔ P)]
    exact rel_anti_right2 A le_sup_left
  have hSupTensorPowMemL : ∀ N : ℕ, Y ⊔ T.scale2 N (T.o.pow ι) ∈ T.L ι := by
    intro N
    refine T.closed (fun n => X n ⊔ T.scale2 N (T.o.pow ι)) _ (fun n => T.supShiftedOriginMem N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun n => add_le_add (hw _ _ _) (hw _ _ _))
  have hcomp : ∀ n : ℕ, Y ⊔ T.scale2 n (T.o.pow ι) =
      (Y ⊔ T.scale2 (n + 1 : ℕ) (T.o.pow ι)) ⊔ T.scale2 n (T.o.pow ι) := by
    intro n
    rw [sup_assoc, sup_eq_right.2 (Closed2.shift_antitone (by exact_mod_cast Nat.le_succ n) ho)]
  obtain ⟨Y', hY', hLimitJoinEq⟩ := T.limit (fun n => Y ⊔ T.scale2 n (T.o.pow ι)) hSupTensorPowMemL hcomp
  have hYPrimeJoinEq : ∀ n : ℕ, Y' ⊔ T.scale2 n (T.o.pow ι) = Y ⊔ T.scale2 n (T.o.pow ι) := hLimitJoinEq
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n => by
    rw [T.rel_span_sup_level_pow Y' hY' (X n) (hX n)]
    refine iSup_le fun φ => ?_
    rw [sup_right_comm, hYPrimeJoinEq φ, sup_right_comm, sup_assoc, rel_sup_right2]
    exact rel_anti_right2 Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n => by
    rw [T.rel_span_sup_level_pow (X n) (hX n) Y' hY']
    refine iSup_le fun φ => ?_
    rw [sup_assoc, hYPrimeJoinEq φ, rel_sup_right2]
    exact rel_anti_right2 (X n) le_sup_left
  have h1 : T.rel Y' Y ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.rel_triangle _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add (hb1 n) le_rfl
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have h2 : T.rel Y Y' ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.rel_triangle _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add le_rfl (hb2 n)
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e : Y = Y' := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm h1 bot_le))
  rw [e]
  exact hY'

end ClosedLimit

namespace SplittingSublattice
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {actionData2 : ScalarInvariantTransfer T ω f} {B : DirectSplitting T ω f}

theorem mem_finiteSublattice_of_tendsto_rel (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → actionData2.Q.toSubmoduleModel.Sub ι) (A' : actionData2.Q.toSubmoduleModel.Sub ι)
    (hA : ∀ n, A n ∈ finiteRelSublattice actionData2 B ι)
    (h : Tendsto (fun n => actionData2.Q.rel (A n) A' + actionData2.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ finiteRelSublattice actionData2 B ι := by
  have hT : Tendsto (fun n => T.rel (actionData2.J ι (A n)) (actionData2.J ι A') + T.rel (actionData2.J ι A') (actionData2.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [actionData2.mapInter, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : actionData2.J ι A' ∈ T.C (ι × D) := ClosedLimit.mem_closed_of_tendsto_rel _ _ (fun n => (hA n).1.1) hT
  have hIn : B.Support2 (actionData2.J ι A') := by
    show Tendsto (fun φ : ℝ => T.rel (actionData2.J ι A') (T.scale2 (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (actionData2.J ι A') (T.scale2 (-φ) (B.u ι))
        ≤ T.rel (actionData2.J ι A') (actionData2.J ι (A n)) + T.rel (actionData2.J ι (A n)) (T.scale2 (-φ) (B.u ι)) := T.rel_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := ENNReal.add_halves ε
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.rel_triangle _ (actionData2.J ι (A n)) _)⟩
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hn)

theorem exists_proj_limit_of_trunc_eq (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → actionData2.Q.toSubmoduleModel.Sub ι) (hS : ∀ n, S n ∈ finiteRelSublattice actionData2 B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ tensorPowShift actionData2 (n : ℝ) ((actionData2.unitSubmodule2 B).pow ι)) :
    ∃ S' ∈ supportedSublattice actionData2 B ι, ∀ n : ℕ, S' ⊔ tensorPowShift actionData2 (n : ℝ) ((actionData2.unitSubmodule2 B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := Closed2.base_pow_mem_closed
  have hu := B.u_mem_class (κ := ι)
  have hu' := B.u_prime_mem_C (κ := ι)
  have hUPrimeLePow : B.u' ι ≤ T.o.pow (ι × D) := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC : ∀ n, actionData2.J ι (S n) ∈ T.C (ι × D) := fun n => (hS n).1.1
  have hSupportedJ : ∀ n, B.Support2 (actionData2.J ι (S n)) := fun n => (hS n).1.2
  have hX : ∀ n : ℕ, actionData2.J ι (S n) = actionData2.J ι (S (n + 1)) ⊔ T.scale2 n (B.u ι) := fun n => by
    rw [h n, actionData2.J_sup, embed_scale_pow_eq_tensorPow_u]
  have hanti : ∀ n, actionData2.J ι (S n) ≤ actionData2.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  have hSupJTensorPowMemL : ∀ N : ℕ, actionData2.J ι (S N) ⊔ T.scale2 N (B.u' ι) ∈ T.L (ι × D) := by
    intro N
    have hSupJTensorPowMemC : actionData2.J ι (S N) ⊔ T.scale2 N (B.u' ι) ∈ T.C (ι × D) := (T.C _).sup_mem (hXC N) (T.tensorPow_mem _ _ hu')
    refine (Closed2.mem_lattice_iff_rel_ne_top hSupJTensorPowMemC).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (rel_sup_left_le3 _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (rel_anti_right2 _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (rel_anti_right2 _ le_sup_right)
      rw [(B.pure' ι).rel_tensor_self (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top
  have hcomp : ∀ n : ℕ, actionData2.J ι (S n) ⊔ T.scale2 n (B.u' ι) =
      (actionData2.J ι (S (n + 1)) ⊔ T.scale2 (n + 1 : ℕ) (B.u' ι)) ⊔ T.scale2 n (T.o.pow (ι × D)) := by
    intro n
    rw [B.app_tensorPow_base, hX n]
    have hle : T.scale2 ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.scale2 n (B.u' ι) :=
      Closed2.shift_antitone (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  obtain ⟨U, hUMemC, hULimit⟩ := T.limit (fun N => actionData2.J ι (S N) ⊔ T.scale2 N (B.u' ι)) hSupJTensorPowMemL hcomp
  have hUJoinEq : ∀ n : ℕ, U ⊔ T.scale2 n (T.o.pow (ι × D)) = actionData2.J ι (S n) ⊔ T.scale2 n (B.u' ι) := hULimit
  have hULeJZero : U ≤ actionData2.J ι (S 0) := by
    refine Closed2.le_of_le_joinShiftedUnit hUMemC (hXC 0) fun φ => ?_
    calc U ≤ U ⊔ T.scale2 φ (T.o.pow (ι × D)) := le_sup_left
      _ = actionData2.J ι (S φ) ⊔ T.scale2 φ (B.u' ι) := hUJoinEq φ
      _ ≤ actionData2.J ι (S 0) ⊔ T.scale2 φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((Closed2.shift_le_shift_iff _ hu' ho).2 hUPrimeLePow)
  have hSupportedU : B.Support2 U := DirectSplitting.Support2.mono B (hSupportedJ 0) hULeJZero
  have hUProperty : IsScalarInvariant T ω U := fun a => by
    have hJoinProperty : ∀ φ : ℕ, IsScalarInvariant T ω (actionData2.J ι (S φ) ⊔ T.scale2 φ (B.u' ι)) := fun φ =>
      isScalarInvariant_sup T ω (actionData2.isScalarInvariant_J _) (ring_invariant_shift hu' (B.uniformSpec ι) _)
    refine Closed2.le_of_le_joinShiftedUnit (T.mapMem _ _ hUMemC) hUMemC fun φ => ?_
    calc regSmul T ω a U ≤ regSmul T ω a (actionData2.J ι (S φ) ⊔ T.scale2 φ (B.u' ι)) :=
          SubmoduleModel.Sub.map_mono2 _ (le_sup_left.trans (hUJoinEq φ).le)
      _ ≤ actionData2.J ι (S φ) ⊔ T.scale2 φ (B.u' ι) := hJoinProperty φ a
      _ = U ⊔ T.scale2 φ (T.o.pow (ι × D)) := (hUJoinEq φ).symm
  have hUSupTensorPowEqJ : ∀ n : ℕ, U ⊔ T.scale2 n (B.u ι) = actionData2.J ι (S n) := by
    intro n
    have hSupportedJoin : B.Support2 (U ⊔ T.scale2 n (B.u ι)) :=
      DirectSplitting.Support2.sup2 B hSupportedU (DirectSplitting.Support2.scale2 B hu (DirectSplitting.supported_on_u B) _)
    have he : U ⊔ T.scale2 n (B.u ι) ⊔ T.scale2 n (B.u' ι) = actionData2.J ι (S n) ⊔ T.scale2 n (B.u' ι) := by
      rw [sup_assoc, ← B.app_tensorPow_base, hUJoinEq]
    have h1 := DirectSplitting.rel_sup_shift_u_prime B hSupportedJoin (hSupportedJ n) (n : ℝ)
    have h2 := DirectSplitting.rel_sup_shift_u_prime B (hSupportedJ n) hSupportedJoin (n : ℝ)
    rw [he, T.rel_eq_zero_of_le (le_refl (actionData2.J ι (S n) ⊔ T.scale2 n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have hJRecoverU : actionData2.J ι (actionData2.invJ U) = U := actionData2.J_invJ hUProperty
  refine ⟨actionData2.invJ U, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [hJRecoverU]
    exacts [hUMemC, hSupportedU]
  · apply (actionData2.J ι).injective
    rw [actionData2.J_sup, embed_scale_pow_eq_tensorPow_u, hJRecoverU, hUSupTensorPowEqJ n]

end SplittingSublattice

end ZeroEstimates.Field
