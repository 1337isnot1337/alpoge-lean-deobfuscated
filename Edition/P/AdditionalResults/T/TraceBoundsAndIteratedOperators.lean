/- Reading edition
Develops trace identities, degree bounds and multiplication formulas for iterated
operators, including the existence of bounded multipliers giving nonzero images.
-/

import P.AdditionalResults.D.DerivationFramesAndCartierReduction
set_option autoImplicit false

namespace DerivationHeights.Frame2
open Submodule MvPolynomial Matrix
noncomputable section
variable {ν : IsPlaneNorm} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : FrameSetup2 ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
theorem prod_mem2 {ι : Type} {s : Finset ι} {M : Submodule Ω R} {f : ι → R} {d : ι → ℕ} (h : ∀ i, f i ∈ M ^ d i) :
    ∏ i ∈ s, f i ∈ M ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty => exact one_le.1 (pow_zero M).ge
  | insert a s n ih => rw [Finset.prod_insert n, Finset.sum_insert n, pow_add]; exact mul_mem_mul (h a) ih
theorem trace_along_algebraMap : traceAlong (algebraMap Y R) g = Algebra.trace Y R g :=
  congrArg (fun a : Algebra Y R => @Algebra.trace Y R _ _ a g) toAlgebra_algebraMap
theorem trace_along_map_mul (α : Y →+* R) (a : Y) (g : R) : traceAlong α (α a * g) = a * traceAlong α g :=
  letI := α.toAlgebra; map_smul (Algebra.trace Y R) a g
theorem inv_mul_mem_of_trace_ne_zero (α : Y →+* R) (h : traceAlong α g ≠ 0) (Z : AddSubmonoid R) (s : ∀ a, ∀ z ∈ Z, α a * z ∈ Z) {b : R} (t : ∀ z ∈ Z, b * z ∈ Z) :
    ∀ z ∈ Z, b⁻¹ * z ∈ Z := fun z m => by
  letI := α.toAlgebra
  have : Module.Finite Y R := by_contra fun f => h (DFunLike.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis Y
    fun ⟨_, ⟨b⟩⟩ => f (.of_basis b)) g)
  obtain rfl | n := eq_or_ne b 0
  · simp
  obtain ⟨w, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft Y b).restrict (p := ⟨Z, fun a => s a _⟩)
    (q := ⟨Z, fun a => s a _⟩) t) (fun _ _ e => Subtype.ext (mul_left_cancel₀ n (congrArg Subtype.val e))) ⟨z, m⟩
  rw [← show b * w = z from congrArg Subtype.val e, inv_mul_cancel_left₀ n]
  exact w.2
variable (Y) in
def hTauInv (g : R) : R := algebraMap Y R (Algebra.trace Y R g)
namespace FrameSetup2
theorem y_mem_P (i) : algebraMap Y R (S.y i) ∈ S.P := subset_span (.inr ⟨i, rfl⟩)
theorem pow_mono3 (h : i ≤ j) : S.P ^ i ≤ S.P ^ j := pow_le_pow_right' (one_le.2 (subset_span (.inl rfl))) h
theorem exists_aeval_of_mem_P_pow (h : g ∈ S.P ^ j) : ∃ Q : MvPolynomial (Fin ν.κ) Ω, Q.totalDegree ≤ j ∧ aeval (algebraMap Y R ∘ S.y) Q = g := by
  have a : ∀ j, S.P ^ j ≤ (restrictTotalDegree _ Ω j).map (aeval (algebraMap Y R ∘ S.y)).toLinearMap := fun j => by
    induction j with
    | zero => exact (pow_zero _).trans_le (one_le.2 ⟨1, (mem_restrictTotalDegree _ _ _).2 totalDegree_one.le, map_one (aeval _)⟩)
    | succ j ih =>
      refine (pow_succ _ _).trans_le ((mul_le_mul' ih (span_le.2 ?_ : _ ≤ (restrictTotalDegree _ Ω 1).map
        (aeval (algebraMap Y R ∘ S.y)).toLinearMap)).trans (mul_le.2 ?_))
      · rintro _ (rfl | ⟨i, rfl⟩)
        exacts [⟨1, (mem_restrictTotalDegree _ _ _).2 (totalDegree_one.trans_le zero_le_one), map_one (aeval _)⟩,
          ⟨X i, (mem_restrictTotalDegree _ _ _).2 (totalDegree_X i).le, aeval_X _ i⟩]
      · rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
        exact ⟨P * Q, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul P Q).trans (add_le_add
          ((mem_restrictTotalDegree _ _ _).1 p) ((mem_restrictTotalDegree _ _ _).1 q))), map_mul (aeval _) P Q⟩
  exact (a j h).imp fun Q q => ⟨(mem_restrictTotalDegree _ _ _).1 q.1, q.2⟩
theorem scaled_image_eq_map : S.FiniteHeightLogJacobianCondition = S.V.map (LinearMap.mulLeft Ω S.lam ∘ₗ S.φ.toLinearMap) := by
  rw [V, Submodule.map_span, ← Set.range_comp]; rfl
variable (S) in
def iteratedOperator : ℕ → ℕ → R →ₗ[Ω] R
  | 0, _ => .id
  | n + 1, a => S.T a ∘ₗ iteratedOperator n (a * ν.δ)
variable (S) in
def twistedIterate : ℕ → ℕ → R → R
  | 0, _, g => g
  | n + 1, j, g => twistedIterate n (j * ν.δ) (S.lam ^ j * S.φ g)
theorem V_pow_le_E : S.V ^ (a - (ν.κ + 1)) ≤ S.E n a := by cases n; exacts [le_rfl, le_sup_left]
namespace withinBounds
variable (h : S.withinBounds k)
include h
theorem slotDegree : IsScalarTower k Ω R := by
  obtain ⟨_, _, _⟩ := h.tow
  exact .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k Y R, IsScalarTower.algebraMap_apply k Ω Y, IsScalarTower.algebraMap_apply Ω Y R]
theorem P_le_V : S.P ≤ S.V := have := h.slotDegree; span_le.2 (h.lin.trans (span_le_restrictScalars k Ω _))
theorem mono (l : i ≤ j) : S.V ^ i ≤ S.V ^ j := pow_le_pow_right' (one_le.2 (h.P_le_V (subset_span (.inl rfl)))) l
theorem mul {g' : R} (m : g ∈ S.V ^ i) (m' : g' ∈ S.V ^ j) (l : i + j ≤ n) : g * g' ∈ S.V ^ n :=
  h.mono l ((pow_add S.V _ _).ge (mul_mem_mul m m'))
theorem translateWitt (m : g ∈ S.V ^ j) : hTauInv Y g ∈ S.P ^ j := by
  have := h.tow.1
  induction j generalizing g with
  | zero => exact h.int.2 0 (Nat.zero_le _) g m
  | succ j ih =>
    obtain l | l := le_or_gt (j + 1) ν.c
    · exact h.int.2 _ l g m
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 l)
    rw [add_right_comm, pow_add] at m
    replace m := mul_le_mul_left h.int.1 _ m
    rw [mul_assoc, ← pow_add] at m
    refine Submodule.mul_induction_on m (fun a p b q => ?_) fun a b p q => by simpa only [hTauInv, map_add] using add_mem p q
    obtain ⟨Q, -, e⟩ := exists_aeval_of_mem_P_pow ((pow_one S.P).ge p)
    rw [← (aeval_algebraMap_apply R S.y Q).symm.trans e, hTauInv, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul,
      (aeval_algebraMap_apply R S.y Q).symm.trans e, pow_succ']
    exact mul_mem_mul p (ih q)
theorem auxNode (z : ∀ l, Algebra.trace Y R (g * S.m l) = 0) : g = 0 := by
  obtain ⟨_, _, _⟩ := h.tow
  obtain ⟨D, f, -⟩ := h.fr.2.2
  have := f.sep
  have l : IntermediateField.adjoin k (Set.range S.z) ≤ (IsScalarTower.toAlgHom k Y R).fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  letI := ((IsScalarTower.toAlgHom k Y R).equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion l)).toAlgebra
  have : IsScalarTower (IntermediateField.adjoin k (Set.range S.z)) Y R := .of_algebraMap_eq fun x => (congrArg Subtype.val
    ((IsScalarTower.toAlgHom k Y R).equivFieldRange.apply_symm_apply (IntermediateField.inclusion l x))).symm
  have := Algebra.isSeparable_tower_top_of_isSeparable (IntermediateField.adjoin k (Set.range S.z)) Y R
  have : Module.Finite Y R := ⟨h.bas.2.1 ▸ fg_span (Set.finite_range _)⟩
  exact (traceForm_nondegenerate Y R).1 g fun b => (h.bas.2.1.ge.trans (span_le.2 (Set.range_subset_iff.2 z) :
    _ ≤ LinearMap.ker (Algebra.traceForm Y R g))) trivial
theorem realPeriodCoords (m : ρ ∈ S.V ^ i) (n : ρ ≠ 0) : ∃ N ∈ S.P ^ (ν.D * (i + 2 * ν.d)), N ≠ 0 ∧ ∀ η s, (∀ l, hTauInv Y (η * S.m l) ∈ S.P ^ (s + ν.d)) →
    ∃ θ ∈ S.V ^ (ν.D * (i + 2 * ν.d) + s), N * η = ρ * θ := by
  have dt : ∀ (A : Matrix (Fin ν.D) (Fin ν.D) Y) (d : Fin ν.D → ℕ), (∀ a b, algebraMap Y R (A a b) ∈ S.P ^ d b) →
      algebraMap Y R A.det ∈ S.P ^ ∑ b, d b := fun A d a => by
    rw [RingHom.map_det, det_apply]
    exact sum_mem fun σ _ => zsmul_mem (prod_mem2 fun b => a _ b) _
  let A := of fun a b => Algebra.trace Y R (ρ * S.m b * S.m a)
  have a : ∀ a b, algebraMap Y R (A a b) ∈ S.P ^ (i + 2 * ν.d) := fun a b =>
    h.translateWitt (h.mul (h.mul m (h.bas.2.2 b) le_rfl) (h.bas.2.2 a) (by omega))
  have v : ∀ c l, Algebra.trace Y R ((ρ * ∑ b, c b • S.m b) * S.m l) = (A *ᵥ c) l := fun c l => by
    simp [A, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_comm (c _)]
  refine ⟨_, by simpa using dt A _ a, (_root_.map_ne_zero _).2 fun z => ?_, fun η s t => ⟨∑ b, cramer A
    (fun l => Algebra.trace Y R (η * S.m l)) b • S.m b, sum_mem fun b _ => ?_, sub_eq_zero.1 (h.auxNode fun l => ?_)⟩⟩
  · obtain ⟨c, c0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact c0 (funext (Fintype.linearIndependent_iff.1 h.bas.1 c ((mul_eq_zero.1 (h.auxNode fun l =>
      (v c l).trans (congrFun e l))).resolve_left n)))
  · rw [Algebra.smul_def]
    refine h.mul (pow_le_pow_left' h.P_le_V _ (dt _ (fun l => if l = b then s + ν.d else i + 2 * ν.d) fun l l' => by
      rw [updateCol_apply]; split_ifs; exacts [t l, a l l'])) (h.bas.2.2 b) ?_
    have : 2 * ν.d ≤ i + 2 * ν.d := by omega
    generalize i + 2 * ν.d = e at this
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      using Finset.sum_le_sum (s := .univ) (f := fun l => (if l = b then s + ν.d else e) + if l = b then ν.d else 0)
        (g := fun l => e + if l = b then s else 0) fun l _ => by split_ifs <;> omega
  · rw [sub_mul, map_sub, v, mulVec_cramer, mul_assoc, ← Algebra.smul_def, map_smul]
    exact sub_self _
theorem lam_pow_mul_phi_mem_pow (m : g ∈ S.V ^ j) : S.lam ^ j * S.φ g ∈ S.V ^ (j * ν.δ) := by
  induction m using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i _ _ a b => simpa only [map_add, mul_add] using add_mem a b
  | mem_mul x p i y _ a =>
    rw [map_mul, pow_succ', mul_mul_mul_comm]
    exact h.mul (h.right_base_of_compatible_forms.2.2.1 (scaled_image_eq_map.ge ⟨x, p, rfl⟩)) a ((add_comm _ _).trans (Nat.succ_mul _ _).symm).le
theorem tau2 (a g : R) : S.τ (S.φ a * g) = a * S.τ g := by
  obtain ⟨D, -, -, e⟩ := h.fr.2.2
  rw [e, e, mul_div_assoc]
  exact trace_along_map_mul _ _ _
theorem T_scaled_phi_mul (a j : ℕ) (g g' : R) : S.T (a + j) (S.lam ^ j * S.φ g * g') = g * S.T a g' := by
  have := h.right_base_of_compatible_forms.1
  refine Eq.trans (congrArg S.τ ?_) (h.tau2 _ _)
  simp only [LinearMap.mulLeft_apply, pow_add, inv_pow]
  field_simp
theorem iterated_T_scaled_phi_mul (n a j : ℕ) (g g' : R) : S.iteratedOperator n (a + j) (S.twistedIterate n j g * g') = g * S.iteratedOperator n a g' := by
  induction n generalizing a j g with
  | zero => rfl
  | succ n ih => simp only [iteratedOperator, twistedIterate, LinearMap.comp_apply, add_mul, ih, h.T_scaled_phi_mul]
theorem iterated_scaled_phi_mem_V_pow (m : g ∈ S.V ^ j) : S.twistedIterate n j g ∈ S.V ^ (j * ν.δ ^ n) := by
  induction n generalizing j g with
  | zero => rwa [pow_zero, mul_one]
  | succ n ih => rw [pow_succ', ← mul_assoc]; exact ih (h.lam_pow_mul_phi_mem_pow m)
theorem T_mem_V_pow_mul_E (f : S.Full2 a n e) (l : a ≤ j) (m : g ∈ S.V ^ (j * ν.δ - a) * S.E n a) : S.T j g ∈ S.V ^ (j - a) * S.E n a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left]
  clear l
  induction j generalizing g with
  | zero => exact f.diagonal_equalizer_stable 0 (Nat.zero_le _) ⟨g, m, rfl⟩
  | succ j ih =>
    obtain l | l := le_or_gt (j + 1) ν.c
    · exact f.diagonal_equalizer_stable _ l ⟨g, m, rfl⟩
    obtain ⟨i, q⟩ := Nat.exists_eq_add_of_le (show a + ν.c ≤ (a + j) * ν.δ by nlinarith [h.two])
    rw [q, add_assoc, Nat.add_sub_cancel_left] at ih
    rw [← add_assoc, Nat.succ_mul, q, show a + ν.c + i + ν.δ - a = ν.c + ν.δ + i by omega, pow_add, mul_assoc] at m
    replace m := mul_le_mul_left h.right_base_of_compatible_forms.2.2.2 _ m
    rw [mul_assoc, ← mul_assoc (S.V ^ _), ← pow_add, scaled_image_eq_map] at m
    refine Submodule.mul_induction_on m ?_ fun a b p q => by simpa only [map_add] using add_mem p q
    rintro _ ⟨x, p, rfl⟩ b q
    have := h.T_scaled_phi_mul (a + j) 1 x b
    rw [pow_one] at this
    rw [pow_succ', mul_assoc S.V]
    exact (congrArg (· ∈ _) this).mpr (mul_mem_mul p (ih q))
theorem V_pow_le_V_pow_mul_E (f : S.Full2 a n e) (l : a ≤ j) (l' : i + (ν.κ + 1) ≤ j) : S.V ^ i ≤ S.V ^ (j - a) * S.E n a :=
  (h.mono (by have := f.le; omega)).trans ((pow_add _ _ _).trans_le (mul_le_mul_right V_pow_le_E _))
theorem iterated_T_mem_V_pow_mul_E (f : S.Full2 a n e) (l : a ≤ j) {r : ℕ} (l' : i + (ν.κ + 1) ≤ j * ν.δ ^ r) (m : g ∈ S.V ^ i) :
    S.iteratedOperator r j g ∈ S.V ^ (j - a) * S.E n a := by
  induction r generalizing j with
  | zero => exact h.V_pow_le_V_pow_mul_E f l (by rwa [pow_zero, mul_one] at l') m
  | succ r ih => exact h.T_mem_V_pow_mul_E f l (ih (by nlinarith [h.two]) (by rwa [mul_assoc, ← pow_succ']))
theorem exists_mem_pow_trace_mul_ne_zero (z : g ≠ 0) : ∃ u ∈ S.V ^ ν.c, S.τ (g * u) ≠ 0 := by
  by_contra! c
  obtain ⟨g₀, hGZero⟩ := DFunLike.ne_iff.1 h.right_base_of_compatible_forms.2.1
  obtain ⟨D, -, -, e⟩ := h.fr.2.2
  have := h.tow.1
  let Z : AddSubgroup R := ⟨⟨⟨{w | ∀ u ∈ S.V ^ ν.c, S.τ (w * u) = 0}, fun a b u m => by rw [add_mul, map_add, a u m, b u m, add_zero]⟩,
    fun u _ => by rw [zero_mul, map_zero]⟩, fun a u m => by rw [neg_mul, map_neg, a u m, neg_zero]⟩
  have s : ∀ a, ∀ z ∈ Z, S.φ a * z ∈ Z := fun a z m u q => by rw [mul_assoc, h.tau2, m u q, mul_zero]
  let K : IntermediateField Ω R := ⟨⟨⟨⟨⟨{r | ∀ z ∈ Z, r * z ∈ Z}, fun a b z m => (mul_assoc _ _ z).symm ▸ a _ (b z m)⟩,
    fun z m => (one_mul z).symm ▸ m⟩, fun a b z m => (add_mul _ _ z).symm ▸ add_mem (a z m) (b z m),
      fun z _ => (zero_mul z).symm ▸ zero_mem Z⟩, fun r => S.φ.commutes r ▸ s _⟩,
        fun b => inv_mul_mem_of_trace_ne_zero (S.φ : R →+* R) ((e g₀).symm.trans_ne hGZero) Z.toAddSubmonoid s⟩
  have b : ∀ v ∈ S.V ^ ν.δ, S.lam⁻¹ * v ∈ K := fun v p w m u q => by
    have := h.right_base_of_compatible_forms.2.2.2 ((pow_add S.V _ _).ge (mul_mem_mul q p))
    rw [scaled_image_eq_map] at this
    rw [show S.lam⁻¹ * v * w * u = S.lam⁻¹ * w * (u * v) by ring]
    refine Submodule.mul_induction_on this ?_ fun a b p q => by rw [mul_add, map_add, p, q, add_zero]
    rintro _ ⟨x, -, rfl⟩ u q
    refine Eq.trans (congrArg _ ?_) (s x w m u q)
    have := h.right_base_of_compatible_forms.1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    field_simp
  have o : ∀ j, 1 ∈ S.V ^ j := fun j => h.mono j.zero_le (one_le.1 (pow_zero _).ge)
  have v : ∀ x ∈ S.V, x ∈ K := fun x p => by
    simpa [h.right_base_of_compatible_forms.1] using mul_mem (inv_mem (b 1 (o _))) (b x (h.mono (one_le_two.trans h.two) ((pow_one S.V).ge p)))
  have y : ∀ a, algebraMap Y R a ∈ K := fun a => (h.top.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2
    fun i => v _ (h.P_le_V (y_mem_P i))) : _ ≤ K.comap (IsScalarTower.toAlgHom Ω Y R))) trivial
  obtain ⟨r, q⟩ := (mem_span_range_iff_exists_fun Y).1 (h.bas.2.1.ge (mem_top (x := g₀ / g)))
  have t : g₀ / g ∈ K := q ▸ sum_mem fun l _ => (Algebra.smul_def (r l) (S.m l)).symm ▸ mul_mem (y _)
    (Submodule.pow_induction_on_left _ K.algebraMap_mem (fun _ _ => add_mem) (fun x p _ => mul_mem (v x p)) (h.bas.2.2 l))
  exact hGZero (by simpa [z] using t g c 1 (o _))
theorem exists_mul_iterated_T_ne_zero (z : g ≠ 0) (l : ν.c ≤ j) : ∃ u ∈ S.V ^ (ν.c * ν.δ ^ n), S.iteratedOperator n j (g * u) ≠ 0 := by
  induction n generalizing j with
  | zero => exact ⟨1, h.mono (Nat.zero_le _) (one_le.1 (pow_zero _).ge), by rwa [mul_one]⟩
  | succ n ih =>
    have := Nat.mul_le_mul l h.two
    obtain ⟨b, q⟩ := Nat.exists_eq_add_of_le' (show ν.c ≤ j * ν.δ by omega)
    obtain ⟨u, m, z⟩ := ih (j := b) (by omega)
    obtain ⟨u', m', z⟩ := h.exists_mem_pow_trace_mul_ne_zero (mul_ne_zero (pow_ne_zero j (inv_ne_zero h.right_base_of_compatible_forms.1)) z)
    refine ⟨S.twistedIterate n ν.c u' * u, h.mul (h.iterated_scaled_phi_mem_V_pow m') m (by rw [pow_succ, ← mul_assoc, ← mul_two]; exact Nat.mul_le_mul_left _ h.two), ?_⟩
    rwa [iteratedOperator, LinearMap.comp_apply, q, mul_left_comm, h.iterated_T_scaled_phi_mul, mul_comm u', T, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
end withinBounds
end FrameSetup2
end
end DerivationHeights.Frame2
