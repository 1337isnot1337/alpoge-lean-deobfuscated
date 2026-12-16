/- Reading edition
Builds the subfield of quotients of equal-weight functions with nonvanishing denominators,
finds common denominators for finite sets, and proves weighted homogeneous scaling
identities used for linear dependence.
-/

import P.PureShimura.I.IntegralityOverHomogeneousCoordinates

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.HodgeDecomposition
open MvPolynomial
open scoped Polynomial

variable {A F : Type} [Field F] [Algebra ℂ F] {𝓕 : ℕ → Set (A → ℂ)} (G : IsGradedFunctionAlgebra 𝓕) (Γ : (A → ℂ) →ₐ[ℂ] F) (w : ℕ)
def ratioSubfield : Subfield F where
  carrier := {u | ∃ k, ∃ g ∈ 𝓕 (w * k), ∃ h ∈ 𝓕 (w * k), Γ h ≠ 0 ∧ Γ g = u * Γ h}
  mul_mem' := fun ⟨j, g, a, h, b, c, d⟩ ⟨k, g', a', h', b', c', d'⟩ => ⟨j + k, g * g', mul_add w j k ▸ G.mul _ _ _ a _ a',
    h * h', mul_add w j k ▸ G.mul _ _ _ b _ b', by simp [c, c'], by rw [map_mul, map_mul, d, d']; ring⟩
  add_mem' := fun ⟨j, g, a, h, b, c, d⟩ ⟨k, g', a', h', b', c', d'⟩ => ⟨j + k, g * h' + h * g', mul_add w j k ▸ G.add _ _
    (G.mul _ _ _ a _ b') _ (G.mul _ _ _ b _ a'), h * h', mul_add w j k ▸ G.mul _ _ _ b _ b', by simp [c, c'], by
      simp only [map_mul, map_add, d, d']; ring⟩
  one_mem' := ⟨0, 1, G.constantLift 1, 1, G.constantLift 1, by simp, by simp⟩
  zero_mem' := ⟨0, 0, G.constantLift 0, 1, G.constantLift 1, by simp, by simp⟩
  neg_mem' := fun ⟨j, g, a, h, b, c, d⟩ => ⟨j, -g, (sub2 G _).neg_mem a, h, b, c, by rw [map_neg, d, neg_mul]⟩
  inv_mem' u := fun ⟨j, g, a, h, b, c, d⟩ => (eq_or_ne u 0).elim (fun z => ⟨j, g, a, h, b, c, by rw [d, z, inv_zero]⟩)
    fun z => ⟨j, h, b, g, a, d.trans_ne (mul_ne_zero z c), by rw [d, inv_mul_cancel_left₀ z]⟩
theorem den (s : Finset F) (h : ∀ u ∈ s, u ∈ ratioSubfield G Γ w) :
    ∃ k, ∃ h ∈ 𝓕 (w * k), Γ h ≠ 0 ∧ ∀ u ∈ s, ∃ g ∈ 𝓕 (w * k), Γ g = u * Γ h := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, G.constantLift 1, by simp, by simp⟩
  | cons u s n ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨⟨j, g, a, h, b, c, d⟩, h'⟩ := h
    obtain ⟨k, h', b', c', d'⟩ := ih h'
    refine ⟨j + k, h * h', ?_⟩
    rw [mul_add, map_mul, Finset.forall_mem_cons]
    exact ⟨G.mul _ _ _ b _ b', mul_ne_zero c c', ⟨_, G.mul _ _ _ a _ b', by rw [map_mul, d, mul_assoc]⟩, fun v m =>
      let ⟨_, p, q⟩ := d' v m; ⟨_, G.mul _ _ _ b _ p, by rw [map_mul, q, mul_left_comm]⟩⟩
theorem eval2_homogeneous_scale {ι : Type} {P : (MvPolynomial ι ℂ)[X]} {k : ℕ} (q : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (z : ι → ℂ) (x s : ℂ) : P.eval₂ (eval (s • z)) (s ^ k * x / 1) = P.eval₂ (eval z) x * s ^ (P.natDegree * k) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i l => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 l)
  rw [show eval (s • z) (P.coeff i) = eval z (P.coeff i) * _ from (congrArg (aeval · (P.coeff i)) (funext fun j => mul_comm s (z j))).trans
    (scaleChain (q i) z s), hd, Nat.add_sub_cancel_left]
  ring

theorem indexWeight : BoundedDegreeAlgebraicRelations := fun A ι _ 𝓕 Z z w e δ₀ C₀ G ir hW hz int ⟨I, hI⟩ hBound => by
  classical
  obtain ⟨F, _, _, Γ, t, T, v1, v2⟩ := gen G ir
  have hMinimal : ∀ {n} (π : Fin n → A → ℂ), (∀ i, π i ∈ 𝓕 w) → IsHomogeneouslyDense Z (fun y i => π i y) →
      AlgebraicIndependent ℂ fun i => Γ (π i) * t := fun π a b => algebraicIndependent_iff.2 fun P z => by
    rw [← sum_homogeneousComponent P]
    exact Finset.sum_eq_zero fun d _ => b d _ (homogeneousComponent_isHomogeneous _ _) fun y m => (ev π _ y).symm.trans (v2 _ _
      (mem_hom_iff_intertwines G a (homogeneousComponent_isHomogeneous _ _)) (co π P d ▸ (T _).1 ((aevalTower_aeval_C_mul_X Γ t π P).trans z) d) y m)
  obtain ⟨n, ⟨π, p1, p2⟩, hMin⟩ := wellFounded_lt.has_min {n | ∃ π : Fin n → A → ℂ, (∀ i, π i ∈ 𝓕 w) ∧
    ∀ i, IsIntegralOverEval (fun i => Γ (π i) * t) (Γ (z · i) * t)} ⟨_, fun i => (z · ((Fintype.equivFin ι).symm i)), fun _ => hz _,
      fun i => isIntegralOver_of_aeval _ (X (Fintype.equivFin ι i)) (by simp)⟩
  have l := algebraicIndependent_of_aeval (hMinimal (fun i => (z · (I i))) (fun _ => hz _) hI) fun i => p2 (I i)
  obtain _ | n := n
  · omega
  have hDep : IsHomogeneouslyDense Z fun y i => π i y := fun d P a b => by_contra fun P0 => by
    obtain ⟨c, hc⟩ := exists_noether_normalization4 (fun i => Γ (π i) * t) a P0 (by rw [aeval_homogeneous_mul_pow Γ t π a, v1 _ fun y m => (ev π P y).trans (b y m), zero_mul])
    refine hMin n ⟨fun j => π j.succ - c j • π 0, fun j => (sub2 G w).sub_mem (p1 _) ((sub2 G w).smul_mem _ (p1 _)), fun i => ?_⟩
      n.lt_succ_self
    simp only [map_sub, map_smul, sub_mul, smul_mul_assoc]
    exact .translateWitt hc (p2 i)
  have pa := hMinimal π p1 hDep
  obtain ⟨hLeftNe, t0⟩ := mul_ne_zero_iff.1 (pa.ne_zero 0)
  obtain ⟨existsTuple, hIn⟩ : ∃ existsTuple : ℕ → Prop, ∀ N, existsTuple N ↔ ∃ x : Fin N → F, (∀ i, x i ∈ ratioSubfield G Γ w) ∧
    ∀ a : Fin N → MvPolynomial (Fin (n + 1)) ℂ, ∑ i, aeval (fun i => Γ (π i) * t) (a i) * x i = 0 → a = 0 := ⟨_, fun _ => .rfl⟩
  have lo : ∀ N, existsTuple N → ∃ C, ∀ k, hControl4 (𝓕 (w * k + w * C)) Z (N * (k + n).choose n) := fun N h => by
    obtain ⟨x, a, b⟩ := (hIn N).1 h
    obtain ⟨C, h, -, h0, c⟩ := den G Γ w (Finset.univ.image x) (Finset.forall_mem_image.2 fun i _ => a i)
    choose g g1 g2 using fun i => c _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
    refine ⟨C, fun k => indep_of_no_homogeneous_relation G p1 g1 fun a u v => b a (mul_right_cancel₀ h0 (.trans ?_
      ((mul_eq_zero_of_left (v1 _ v) (t ^ k)).trans (zero_mul _).symm)))⟩
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [aeval_homogeneous_mul_pow Γ t π (u i), map_mul, g2]; ring
  have up : ∀ N, existsTuple N → ∃ c, ∀ k, N * (k + 1) ^ n ≤ n.factorial * δ₀ * (w * k + c) ^ e := fun N h => (lo N h).elim fun C h =>
    ⟨w * C + C₀, fun k => (selectCoordinateBlock N k n).trans (by rw [mul_assoc, ← add_assoc]; exact Nat.mul_le_mul_left _ (indep_card_le_of_dependent (h k) (hBound _)))⟩
  have hOne : existsTuple 1 := (hIn 1).2 ⟨1, fun _ => one_mem _, fun a z => funext (Fin.forall_fin_one.2
    (pa.eq_zero_of_aeval_eq_zero _ (by simpa using z)))⟩
  obtain rfl : e = n := (Nat.le_of_succ_le_succ l).eq_of_not_lt fun l => by
    obtain ⟨c, h⟩ := up 1 hOne
    refine (Nat.lt_succ_self _).not_ge (Nat.le_of_mul_le_mul_right (a := n.factorial * δ₀ * (w + c) ^ e + 1)
      (((pow_succ' _ e).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) l)).trans ((one_mul _).ge.trans ((h _).trans ?_))) (by positivity))
    rw [mul_assoc _ (_ ^ e), ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans_eq (add_mul _ _ _).symm) _)
  have b : ∀ N, existsTuple N → N ≤ e.factorial * w ^ e * δ₀ := fun N h => (up N h).elim fun c h => (ultralimitFiltration h).trans_eq (mul_right_comm _ _ _)
  obtain ⟨δ, d1, d2, d3⟩ : ∃ δ, 0 < δ ∧ existsTuple δ ∧ ¬ existsTuple (δ + 1) := ⟨_, Nat.le_findGreatest (b 1 hOne) hOne, Nat.findGreatest_spec (b 1 hOne) hOne,
    fun h => Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (b _ h) h⟩
  obtain ⟨C, hC⟩ := lo δ d2
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hW.ne'
  have hAlgMem : ∀ c : ℂ, algebraMap ℂ F c ∈ ratioSubfield G Γ (w + 1) := fun c =>
    ⟨0, _, G.constantLift c, 1, G.constantLift 1, by simp, (Γ.commutes c).trans (by simp)⟩
  refine ⟨δ, C, d1, b δ d2, (fun (last : _) => ⟨fun k f a => ?_, fun k => mul_add (w + 1) k C ▸ hC k, last⟩)
    fun k j g h a ⟨y, m, u⟩ hg => by_contra fun n => ?_⟩
  · by_cases hAtZero3 : Γ (f 0) = 0
    · exact ⟨Pi.single 0 1, by simp, fun y m => by simpa [Pi.single_apply] using v2 _ _ (a 0) hAtZero3 y m⟩
    have g1 : ∀ i, f 0 ^ w * f i ∈ 𝓕 ((w + 1) * k) := fun i => by
      rw [mul_comm, mul_add_one]; exact G.mul _ _ _ (scale2 G (a 0) w) _ (a i)
    obtain ⟨c, c0, hc⟩ := last k 0 (fun i => f 0 ^ w * f i) 1 (G.constantLift 1) (ir.1.imp fun _ m => ⟨m, one_ne_zero⟩) fun i =>
      ⟨by rw [zero_add]; exact g1 i, (int k _ (g1 i)).imp fun P ⟨p, q, r⟩ => ⟨p, fun y m s _ =>
        (eval2_homogeneous_scale q _ _ s).trans (mul_eq_zero_of_left (r y m) _)⟩⟩
    have := v1 (f 0 ^ w * ∑ i, c i • f i) fun y m => .trans (by simp [Finset.mul_sum, mul_left_comm]) (hc y m)
    rw [map_mul, map_pow, mul_eq_zero_iff_left (pow_ne_zero _ hAtZero3)] at this
    exact ⟨c, c0, fun y m => (Finset.sum_apply y _ fun i => c i • f i).symm.trans
      (v2 k _ ((sub2 G k).sum_mem fun i _ => (sub2 G k).smul_mem _ (a i)) this y m)⟩
  have h0 : Γ h ≠ 0 := fun z => u (v2 _ _ a z y m)
  have v3 : ∀ f, (∀ y ∈ Z, h y ≠ 0 → f y = 0) → Γ f = 0 := fun f z => (mul_eq_zero.1 ((map_mul Γ h f).symm.trans
    (v1 _ fun y m => mul_eq_zero.2 (or_iff_not_imp_left.2 (z y m))))).resolve_left h0
  have q : ∀ i, Γ (g i) = Γ (g i / h) * Γ h := fun i => by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    exact v3 _ fun y _ u => sub_eq_zero.2 (div_mul_cancel₀ _ u).symm
  have li : LinearIndependent ℂ fun i => Γ (g i / h) * t ^ k := Fintype.linearIndependent_iff.2 fun c z => congrFun (by_contra
    fun c0 => n ⟨c, c0, fun y m => (Finset.sum_apply y _ fun i => c i • g i).symm.trans (v2 _ _ ((sub2 G _).sum_mem fun i _ =>
      (sub2 G _).smul_mem _ (hg i).1) (by
        simp only [← smul_mul_assoc, ← Finset.sum_mul, mul_eq_zero_iff_right (pow_ne_zero k t0)] at z
        simp only [map_sum, map_smul, q, ← smul_mul_assoc, ← Finset.sum_mul, z, zero_mul]) y m)⟩)
  have := (linearIndependent_span li).cardinal_le_rank.trans (E.projective_height_properties e k δ F (aeval fun i => Γ (π i) * t) (ratioSubfield G Γ (w + 1)) _ pa
    (fun x m => ?_) (fun x a => by_contra fun c => d3 ((hIn _).2 ⟨x, a, fun a z => by_contra fun u => c ⟨a, u, z⟩⟩))
    (fun i => ⟨1, π i, by rw [mul_one]; exact p1 i, π 0, by rw [mul_one]; exact p1 0, hLeftNe, by
      rw [aeval_X, aeval_X, mul_div_mul_right _ _ t0, div_mul_cancel₀ _ hLeftNe]⟩) hAlgMem)
  · rw [Cardinal.mk_fin, Nat.cast_le] at this
    omega
  rw [aeval_X]
  suffices IsIntegralOverEval (fun i => Γ (π i) * t) x ∧ (∃ u, Γ u * t ^ k = x) ∧ x / (Γ (π 0) * t) ^ k ∈ ratioSubfield G Γ (w + 1) by
    obtain ⟨a, ⟨u, rfl⟩, b⟩ := this
    exact ⟨wt T a, b⟩
  induction m using Submodule.span_induction with
  | zero => exact ⟨isIntegralOver_of_aeval _ 0 (map_zero _), ⟨0, by simp⟩, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨⟨a, ⟨u, rfl⟩, a'⟩, b, ⟨v, rfl⟩, b'⟩ := And.intro a b
    exact ⟨a.add _ b, ⟨u + v, by rw [map_add, add_mul]⟩, by rw [add_div]; exact add_mem a' b'⟩
  | smul c x _ a =>
    obtain ⟨a, ⟨u, rfl⟩, a'⟩ := a
    exact ⟨by rw [Algebra.smul_def]; exact (isIntegralOver_of_aeval _ (.C c) (aeval_C _ _)).mul _ a, ⟨c • u, by rw [map_smul, smul_mul_assoc]⟩,
      by rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (hAlgMem c) a'⟩
  | mem x m =>
    obtain ⟨i, rfl⟩ := m
    obtain ⟨g1, P, p, r⟩ := hg i
    refine ⟨.translateWitt p2 ⟨P, p, .trans ?_ ((T (P.eval₂ (aeval fun i => Polynomial.C (z · i) * Polynomial.X).toRingHom
      (Polynomial.C (g i / h) * Polynomial.X ^ k))).2 fun d => v3 _ fun y m u => ?_)⟩, ⟨_, rfl⟩, j + k, h ^ w * g i, ?_,
        h ^ (w + 1) * π 0 ^ k, ?_, by simp [h0, hLeftNe], ?_⟩
    · simp only [exists_aux_bound_of_ack_estimates, map_mul, map_pow, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
    · refine (Polynomial.coeff_map (Pi.evalRingHom (fun _ => ℂ) y) d).symm.trans (congrArg (·.coeff d) (Polynomial.funext fun s =>
        (Polynomial.eval_map _ s).trans ((exists_aux_bound_of_ack_estimates (Polynomial.aevalTower (Pi.evalAlgHom ℂ (fun _ => ℂ) y) s) _ _ P).trans
          (.trans ?_ ((r y m s u).trans Polynomial.eval_zero.symm)))))
      simp only [map_mul, map_pow, Polynomial.aevalTower_C, Polynomial.aevalTower_X, mul_comm _ s, mul_comm _ (s ^ k), mul_div_assoc]
      rfl
    · exact (show j * w + (j + (w + 1) * k) = (w + 1) * (j + k) by ring) ▸ G.mul _ _ _ (scale2 G a w) _ g1
    · exact (show j * (w + 1) + (w + 1) * k = (w + 1) * (j + k) by ring) ▸ G.mul _ _ _ (scale2 G a _) _ (scale2 G (p1 0) k)
    · simp only [map_mul, map_pow, q i]
      field_simp
      ring

end PureShimura2.GeometricPointStabilizers.HodgeDecomposition
