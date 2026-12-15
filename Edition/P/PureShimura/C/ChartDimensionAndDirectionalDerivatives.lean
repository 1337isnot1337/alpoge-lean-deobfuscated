/- Reading edition
Shows the local chart size equals the complex dimension via a trace computation, and
expands directional derivations along chart vectors as linear combinations of basis
directions.
-/

import P.PureShimura.S.SpecializationOfMatrixEntriesAndFrames
import P.PureShimura.P.ProjectionRankAndKernelExistence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.FinitenessStatement
open Matrix Finset Complex Filter Topology PureShimura2.matrixSubring2.P
open scaleFactor5 (LocalAlgebraicChart)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents Is)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {T : AuxiliaryBounds} {o : TorsionExponents T D} {C : D.ThetaFamilyData} {m : T.termModel} {ψ : T.F →+* μ.M}

theorem realPeriodCoords {F M : Type} [Field F] [Field M] [Algebra ℂ M] (ψ : F →+* M) {n : ℕ} {t : Fin n → F} {d : Fin n → Derivation ℤ F F}
    (h : ∀ (e : Derivation ℤ F F) a, e a = ∑ j, e (t j) * d j a) (δ : Derivation ℂ M M) (a : F) :
    δ (ψ a) = ∑ j, δ (ψ (t j)) * ψ (d j a) := by
  let _ := ψ.toAlgebra
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff F _).1 fun l => ?_)
  have := h (Derivation.mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => l (δ (ψ a))) fun a b => by simp)) fun a b => by
    show l (δ (ψ (a * b))) = a • l (δ (ψ b)) + b • l (δ (ψ a))
    rw [map_mul, Derivation.leibniz, map_add, ← map_smul l, ← map_smul l]; rfl) a
  rw [map_sub, sub_eq_zero, map_sum]
  exact this.trans (sum_congr rfl fun j _ => by
    rw [mul_comm, mul_comm (δ _)]; exact (map_smul l (d j a) (δ (ψ (t j)))).symm)
theorem derivation_finset_sum_apply6 {M ι : Type} [Field M] [Algebra ℂ M] (s : Finset ι) (d : ι → Derivation ℂ M M) (a : M) :
    (∑ i ∈ s, d i) a = ∑ i ∈ s, d i a := by
  induction s using Finset.cons_induction <;> simp_all
theorem chart_dim_eq_complexDimension (K : LocalAlgebraicChart D) : K.N = complexDimension2 D.L D.y₀ := by
  have := (projection_rank_eq_dim_and_trace D).2
  rw [(projection_rank_eq_dim_and_trace D).1, ← K.exists_fourth_roots.2, trace_mul_comm, K.exists_fourth_roots.1, trace_one, Fintype.card_fin] at this
  exact_mod_cast this
theorem projection_mem_domain2 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem xi_mulVec_expand (w : Fin K.N → ℂ) (a : μ.M) : μ.ξ (K.B *ᵥ w) a = ∑ p, w p • μ.ξ (K.Bᵀ p) a := by
  have : K.B *ᵥ w = ∑ p, w p • K.Bᵀ p := by ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [this, map_sum, derivation_finset_sum_apply6]; simp

variable (hm : Is o 1 C 3 m) (hValCompat3 : ∀ x a z, Val ⊥ x a z → consistentBlockSum μ (o.pr x) (ψ a) z)
include hm hValCompat3
theorem theta_tangent_eq_zero_of_proportional (wz : LinearGroup.WronskianNonvanishing) (x : T.X) (w : Fin K.N → ℂ) (h : ∀ f z, Val m.Γ x f z → consistentBlockSum μ (o.pr x) (μ.ξ (K.B *ᵥ w) (ψ f)) 0) :
    w = 0 := by
  have b := (C.base 3 three_pos dvd_rfl).1
  have hy := projection_mem_domain2 (o := o) x
  obtain ⟨I, hI⟩ := (wz D 3 _ _ _ three_pos dvd_rfl b K.toThetaCoordinateChange _ hy).2
  obtain ⟨a, e, v, -⟩ := hm.hVertical
  have tr : ∀ y, normProduct.translateWitt (D := D) (D' := D) 1 y = y := fun y => by simp [normProduct.translateWitt]
  simp only [tr] at v
  choose s hs using v
  have nz : ∀ x, ∃ i, s x * ∏ j, C.θ 3 (o.pr x) (e i j) ≠ 0 := fun x =>
    let ⟨I, p, _⟩ := m.theta_tangent_eq_zero_of_proportional x; ⟨I 0, hs x _ ▸ left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne p)⟩
  obtain ⟨j, hj⟩ : ∃ j, C.θ 3 (o.pr x) j ≠ 0 := let ⟨i, p⟩ := nz x; ⟨_, prod_ne_zero_iff.1 (right_ne_zero_of_mul p) 0 (mem_univ _)⟩
  choose Θ hΘ using fun i => μ.denominator_mul_inv_height_pow_le _ (b.holomorphic i) 1 ⟨⟨1, differentiableOn_const _, fun _ _ => rfl⟩, 1, 0, by simp⟩
  replace hΘ : ∀ i, ∀ y ∈ D.X, consistentBlockSum μ y (Θ i) (C.θ 3 y i) := fun i y p => by simpa [consistentBlockSum] using hΘ i y p
  let k : Fin (C.r 3) → m.κ := fun i => e.symm (Fin.cons i fun _ => j)
  have hk : ∀ x i, T.ev x (m.z (k i)) = s x * (C.θ 3 (o.pr x) i * C.θ 3 (o.pr x) j ^ a) := fun x i => by
    simp [k, hs, Fin.prod_univ_succ]
  choose f hf using fun i => (T.mem_const_range_iff _).2 ⟨1, m.z (k i), m.z (k j), m.hOneLeZ2 _, m.hOneLeZ2 _, rfl⟩
  have hValRatio : ∀ x i, C.θ 3 (o.pr x) j ≠ 0 → Val m.Γ x (f i) (C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j) := fun x i p => by
    have z0 : T.ev x (m.z (k j)) ≠ 0 := by
      obtain ⟨_, q⟩ := nz x
      rw [hk]; exact mul_ne_zero (left_ne_zero_of_mul q) (mul_ne_zero p (pow_ne_zero _ p))
    refine ⟨1, _, z_mem_invariants (k i), _, z_mem_invariants (k j), m.hOneLeZ2 _, m.hOneLeZ2 _, z0, ?_, by rw [hk, hk]; field_simp⟩
    rw [hf, div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 fun z => z0 (by rw [z, map_zero]))]
  have hThetaNe : Θ j ≠ 0 := fun z => hj ((hΘ j _ hy).2.symm.trans (z ▸ (consistentBlockSum.topPath hy).2))
  have eq : ∀ i, Θ i = ψ (f i) * Θ j := fun i => eq_of_eventually_same_value hy ((((μ.hom _ hy).2.2.2 _ (((μ.hom _ hy).2.2.2 _ (hΘ j _ hy).1).1
    ((hΘ j _ hy).2.trans_ne hj))).2.2.1.and self_mem_nhdsWithin).mono fun y ⟨p, q⟩ => by
      obtain ⟨x, rfl⟩ := o.im.1.ge q
      have u := (hΘ j _ q).mul q ⟨p, rfl⟩
      rw [mul_inv_cancel₀ hThetaNe] at u
      have z := left_ne_zero_of_mul_eq_one (u.2.symm.trans (consistentBlockSum.one2 q).2)
      exact ⟨_, hΘ i _ q, div_mul_cancel₀ (C.θ 3 (o.pr x) i) z ▸ (hValCompat3 _ _ _ (val_bot4 (hValRatio x i z))).mul q (hΘ j _ q)⟩)
  have fd : ∀ i, fderiv ℂ (fun u => C.θ 3 (K.pt u) i) (K.cd (o.pr x)) w =
      C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j * μ.val (o.pr x) (μ.ξ (K.B *ᵥ w) (Θ j)) := fun i => by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) (Θ i)) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (hΘ i _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (hΘ i _ hy).1).2.2.2.2.2, eq i, Derivation.leibniz]
    simpa using (((hValCompat3 _ _ _ (val_bot4 (hValRatio x i hj))).mul hy ⟨xi_mem_local_ring hy (hΘ j _ hy).1 (K.B *ᵥ w), rfl⟩).add hy
      ((hΘ j _ hy).mul hy (h _ _ (hValRatio x i hj)))).2
  have := eq_zero_of_mulVec_eq_zero hI (v := Fin.cons (-(μ.val (o.pr x) (μ.ξ (K.B *ᵥ w) (Θ j)) / C.θ 3 (o.pr x) j)) w)
    (funext fun i => by
      have := fd (I i)
      rw [show fderiv ℂ (fun u => C.θ 3 (K.pt u) (I i)) (K.cd (o.pr x)) w = _ from
        (congrArg _ (pi_eq_sum_univ' w)).trans (map_sum _ _ _)] at this
      simp only [map_smul, smul_eq_mul, mul_comm (w _)] at this
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, of_apply, Fin.cons_zero, Fin.cons_succ, this, Pi.zero_apply]
      ring)
  exact funext fun p => congrFun this p.succ

theorem co (va : DiscreteValueAndLogHeightBounds) (wz : LinearGroup.WronskianNonvanishing) (n : ℕ) (a : complementDigitSum m n) :
    ∃ c : FiniteCoords μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.Support2 x → c.weightedSimplex (o.pr x) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (chart_dim_eq_complexDimension K).symm)
  obtain ⟨c1, c2⟩ := ((va T).2.2 m _).2 a
  let W : SquareMatrix K.N μ.M := of fun p b => μ.ξ (K.Bᵀ p) (ψ (a.t b))
  have u : IsUnit W.det := Ne.isUnit fun d => by
    obtain ⟨w, w0, hw⟩ := exists_vecMul_eq_zero_iff.2 d
    obtain ⟨q, hq⟩ := Function.ne_iff.1 w0
    obtain ⟨y, hy, r⟩ := exists_common_point fun p => (w q)⁻¹ * w p
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    have := congrFun (theta_tangent_eq_zero_of_proportional hm hValCompat3 wz x (fun p => μ.val (o.pr x) ((w q)⁻¹ * w p)) fun f z v => by
      have k := fun p => xi_mem_local_ring hy (hValCompat3 _ _ _ (val_bot4 v)).1 (K.Bᵀ p)
      have s := consistentBlockSum.sum2 hy (fun p => consistentBlockSum.mul hy ⟨r p, rfl⟩ ⟨k p, rfl⟩) univ
      have z : ∑ p, (w q)⁻¹ * w p * μ.ξ (K.Bᵀ p) (ψ f) = 0 := by
        simp only [realPeriodCoords ψ c1 _ f, mul_assoc, ← mul_sum]
        simp only [mul_sum, ← mul_assoc (w _)]
        rw [sum_comm]
        refine sum_eq_zero fun j _ => ?_
        rw [← mul_sum, ← sum_mul, show ∑ p, w p * μ.ξ (K.Bᵀ p) (ψ (a.t j)) = 0 from congrFun hw j, zero_mul, mul_zero]
      rw [z] at s
      rw [xi_mulVec_expand, (consistentBlockSum.topPath hy).2.symm.trans s.2]
      exact consistentBlockSum.sum2 hy (fun p => consistentBlockSum.smul hy _ ⟨k p, rfl⟩) univ) q
    rw [inv_mul_cancel₀ hq, (consistentBlockSum.one2 hy).2] at this
    exact one_ne_zero this
  let δ : Fin K.N → Derivation ℂ μ.M μ.M := fun b => ∑ p, W⁻¹ b p • μ.ξ (K.Bᵀ p)
  have hδ : ∀ b f, δ b f = ∑ p, W⁻¹ b p * μ.ξ (K.Bᵀ p) f := fun b f => by
    simp [δ, derivation_finset_sum_apply6]
  have dt : ∀ i j, δ i (ψ (a.t j)) = if i = j then 1 else 0 := fun i j =>
    (hδ _ _).trans (congrFun (congrFun (nonsing_inv_mul W u) i) j)
  have hXiExpand : ∀ p f, μ.ξ (K.Bᵀ p) f = ∑ b, W p b * δ b f := fun p f => by
    have := congrFun (mulVec_mulVec (fun p => μ.ξ (K.Bᵀ p) f) W W⁻¹) p
    rw [mul_nonsing_inv W u, one_mulVec] at this
    simp only [hδ]; exact this.symm
  refine ⟨⟨fun b => ψ (a.t b), δ, dt, fun x f => ?_, fun b f => ?_⟩, fun b => ⟨rfl, fun f => ?_⟩, fun x h => ?_⟩
  · rw [μ.ch x f]
    simp only [μ.ch x (ψ _), hXiExpand _ f, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  · simp only [hδ, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => by rw [μ.ch _ f, mul_sum]; simp only [mul_assoc]
  · show _ = δ b (ψ f)
    simp [realPeriodCoords ψ c1 _ f, dt]
  · have hy := projection_mem_domain2 (o := o) x
    have t : ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) := fun b => let ⟨_, v⟩ := exists_value_frame_coord a h b; (hValCompat3 _ _ _ (val_bot4 v)).1
    have e : entrywiseSpecializes μ (o.pr x) W (W.map (μ.val (o.pr x))) := fun p b => ⟨xi_mem_local_ring hy (t b) _, rfl⟩
    have := (e.inv2 hy fun d => by
      obtain ⟨w, w0, hw⟩ := exists_vecMul_eq_zero_iff.2 d
      refine w0 (theta_tangent_eq_zero_of_proportional hm hValCompat3 wz x w fun f z v => ?_)
      rw [realPeriodCoords ψ c1 _ f]
      simp only [mul_comm (μ.ξ _ _)]
      refine consistentBlockSum.sum_mul2 hy fun j => ⟨let ⟨_, v⟩ := c2 x h j f z v; (hValCompat3 _ _ _ (val_bot4 v)).1, ?_⟩
      rw [xi_mulVec_expand, ← show _ = (0 : ℂ) from congrFun hw j]
      exact consistentBlockSum.sum2 hy (fun p => consistentBlockSum.smul hy _ (e p j)) univ).2
    refine ⟨hy, fun b => ⟨t b, fun f k => ?_⟩⟩
    show δ b f ∈ _
    rw [hδ]
    exact sum_mem fun p _ => mul_mem (this b p).1 (xi_mem_local_ring hy k _)

end PureShimura2.matrixSubring2.FinitenessStatement
