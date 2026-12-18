/- Reading edition
Defines a single transport step between parametrized curve components under a plane
self-map, and shows chains of such steps shift, compose to iterates, give membership, and
survive base change.
-/

import P.AdditionalResults.L.LinearMapsAndBaseChangeOfSelfMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.LocalDivisibility2
open MvPolynomial IntermediateField ArithmeticBackground Matrix SupplementaryConditions.TraceForms SupplementaryConditions.W
open BoundContext (embed2 translateWitt defectIdeal)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 ConjugateDefinedOver Lift SpecializationProperty LiftDescentStatement IterateDescentStatement)
noncomputable section
variable {κ k Ω W : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

structure ChainStep (G : HomogeneousSelfMap κ 2) (m : ℕ) (ι : Fin 3 → ArithmeticCompatibleForms Ω 1) (q : ArithmeticCompatibleForms Ω 2) (m' : ℕ) (ι' : Fin 3 → ArithmeticCompatibleForms Ω 1) (q' : ArithmeticCompatibleForms Ω 2)
    (Φ : HomogeneousSelfMap Ω 1) : Prop where
  pr : pairConsistencyIndicator m ι q
  compatible4 : pairConsistencyIndicator m' ι' q'
  app : ∃ c : Ω, c ≠ 0 ∧ ∀ t : Fin 2 → Ω, point2 ι' (Φ.map_mem2 t) = c • G.map_mem2 (point2 ι t)

section
variable {G : HomogeneousSelfMap κ 2} {m m' m₂ m₂' : ℕ} {ι ι' ι₂ ι₂' : Fin 3 → ArithmeticCompatibleForms Ω 1} {q q' q₂ q₂' r : ArithmeticCompatibleForms Ω 2} {Φ Φ₂ : HomogeneousSelfMap Ω 1}

theorem ChainStep.on (h : ChainStep G m ι q m' ι' q' Φ) (t : Fin 2 → Ω) : eval (G.map_mem2 (point2 ι t)) q' = 0 := by
  obtain ⟨c, c0, e⟩ := h.app
  have := LocalDivisibility2.on h.compatible4 dvd_rfl (Φ.map_mem2 t)
  rw [e] at this
  exact (mul_eq_zero.1 ((aeval_smul_of_is_homogeneous h.compatible4.hom.2 c _).symm.trans this)).resolve_left (pow_ne_zero _ c0)

variable [IsAlgClosed Ω]

theorem ChainStep.indexWeight (h : ChainStep G m ι q m' ι' q' Φ) : Φ.d * m' = m * G.d := by
  obtain ⟨c, -, e⟩ := h.app
  obtain ⟨i, hi⟩ := h.compatible4.ex
  refine (Φ.pull_is_homogeneous (h.compatible4.hom.1 i)).inj_right ?_ ((map_ne_zero_iff _ Φ.pull_injective).2 hi)
  rw [show Φ.pull (ι' i) = C c * bind₁ ι (map (algebraMap κ Ω) (G.F i)) from MvPolynomial.funext fun t => by
    rw [eval_pull, map_mul, eval_C]
    exact (congrFun (e t) i).trans (congrArg (c * ·) ((eval_pointToModel_eq_bind t _).trans (aeval_map_algebraMap Ω _ _)).symm)]
  exact (((G.hom i).map _).aeval ι h.pr.hom.1).C_mul c

theorem ChainStep.commutant_bound_of_pow_sub (h : ChainStep G m ι q m' ι' q' Φ) {n : ℕ} (hr : r.IsHomogeneous n)
    (z : ∀ t, eval (G.map_mem2 (point2 ι t)) r = 0) : q' ∣ r := by
  obtain ⟨c, -, e⟩ := h.app
  refine (h.compatible4.bind_eq_zero_iff_dvd2 hr).1 ((map_eq_zero_iff _ Φ.pull_injective).1 (MvPolynomial.funext fun t => ?_))
  rw [eval_pull, map_zero]
  exact (eval_pointToModel_eq_bind _ r).trans (by rw [e, aeval_smul_of_is_homogeneous hr]; exact mul_eq_zero_of_right _ (z t))

theorem composeLeft [CharZero Ω] (ratio_mem_adjoin : CurveParamFacts) (h₁ : ChainStep G m ι q m' ι' q' Φ) (h₂ : ChainStep G m₂ ι₂ q₂ m₂' ι₂' q₂' Φ₂) (d : q ∣ q₂) :
    m = m₂ ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, point2 ι₂ t = point2 ι (M *ᵥ t)) ∧
      (∀ t : Fin 2 → Ω, eval t Φ₂.base_scale_input = 0 → eval (M *ᵥ t) Φ.base_scale_input = 0) ∧ ∃ (M' : Matrix (Fin 2) (Fin 2) Ω) (c : Ω),
        M'.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, point2 ι' t = point2 ι₂' (M' *ᵥ t)) ∧ ∀ t : Fin 2 → Ω, M' *ᵥ Φ.map_mem2 (M *ᵥ t) = c • Φ₂.map_mem2 t := by
  obtain ⟨rfl, M, hM, e⟩ := exists_matrix_of_dvd ratio_mem_adjoin h₁.pr h₂.pr d
  obtain ⟨rfl, M', hM', e'⟩ := exists_matrix_of_dvd ratio_mem_adjoin h₂.compatible4 h₁.compatible4 (h₂.commutant_bound_of_pow_sub h₁.compatible4.hom.2 fun t => e t ▸ h₁.on _)
  obtain ⟨c₁, z₁, a₁⟩ := h₁.app
  obtain ⟨c₂, z₂, a₂⟩ := h₂.app
  obtain ⟨D, hDNe6, hD⟩ := inj h₂.compatible4
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (ratio_scalar_descends M hM).comp2 (Φ.comp2 (ratio_scalar_descends M' hM')) := ⟨_, rfl⟩
  have ap : ∀ t : Fin 2 → Ω, Θ.map_mem2 t = M' *ᵥ Φ.map_mem2 (M *ᵥ t) := fun t => by
    rw [hΘ, HomogeneousSelfMap.comp_eval2, HomogeneousSelfMap.comp_eval2, linearMap_apply_self, linearMap_apply_self]
  have dg : Θ.d = Φ₂.d := hΘ ▸ ((one_mul _).trans (mul_one _)).trans
    (Nat.eq_of_mul_eq_mul_right h₁.compatible4.scaled_adjoint_product_nonneg (h₁.indexWeight.trans h₂.indexWeight.symm))
  have z : Φ₂.pull D * (Θ.F 0 * Φ₂.F 1 - Θ.F 1 * Φ₂.F 0) = 0 := MvPolynomial.funext fun t => by
    rw [map_zero, map_mul, map_sub, map_mul, map_mul, eval_pull]
    exact hD Ω (Φ₂.map_mem2 t) (Θ.map_mem2 t) (c₁ / c₂) (div_ne_zero z₁ z₂) (by
      rw [ap, ← e', a₁, a₂, e, smul_smul, div_mul_cancel₀ _ z₂])
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_proportional Φ₂ (G := Θ.F) (dg ▸ Θ.hom 0) (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left
    ((map_ne_zero_iff _ Φ₂.pull_injective).2 hDNe6)))
  refine ⟨rfl, M, hM, e, fun t z => ?_, M', c, hM', e', fun t => (ap t).symm.trans (_root_.funext fun i => ?_)⟩
  · have j : Θ.base_scale_input = C c ^ 2 * Φ₂.base_scale_input := by
      rw [HomogeneousSelfMap.base_scale_input, HomogeneousSelfMap.base_scale_input, det_fin_two, det_fin_two]
      simp only [of_apply]
      rw [hc, hc, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul]
      ring
    have := congrArg (eval t) j
    rw [map_mul, z, mul_zero, hΘ, HomogeneousSelfMap.comp_jacobian_det, HomogeneousSelfMap.comp_jacobian_det, map_mul, eval_pull, map_mul, eval_pull, linearMap_apply_self] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (linearMap_jacobian_ne_zero _ _))).resolve_left (linearMap_jacobian_ne_zero _ _)
  · have := congrArg (eval t) (hc i)
    rwa [map_mul, eval_C] at this
end

variable {f : HomogeneousSelfMap κ 2} {b : ℕ} {m : ℕ → ℕ} {ι : ℕ → Fin 3 → ArithmeticCompatibleForms Ω 1} {q : ℕ → ArithmeticCompatibleForms Ω 2} {φ : ℕ → HomogeneousSelfMap Ω 1}

theorem shift15 (h : BoundedCurveChain f b m ι q φ) (j : ℕ) :
    BoundedCurveChain f b (fun s => m (j + s)) (fun s => ι (j + s)) (fun s => q (j + s)) fun s => φ (j + s) :=
  ⟨fun _ => h.pr _, fun _ => h.step _⟩

variable [IsAlgClosed Ω]

theorem step_of_pow (h : BoundedCurveChain f b m ι q φ) (n : ℕ) : ChainStep (f.pow n) (m 0) (ι 0) (q 0) (m n) (ι n) (q n) (comp φ n) := by
  refine ⟨(h.pr 0).2, (h.pr n).2, ?_⟩
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun t => by
      rw [one_smul, f.pow_eval_eq_iterate]; exact congrArg _ (_root_.funext fun i => aeval_X t i)⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨c', e'⟩ := h.step n
    have k : ∀ s : Fin 2 → Ω, point2 (ι (n + 1)) ((φ n).map_mem2 s) = c' • f.map_mem2 (point2 (ι n) s) := fun s => _root_.funext fun i => by
      have := congrArg (aeval s) (e' i)
      rwa [HomogeneousSelfMap.aeval_pull, map_mul, aeval_C, eval_pointToModel_eq_bind, aeval_map_algebraMap] at this
    refine ⟨c' * c ^ f.d, mul_ne_zero (fun z => ?_) (pow_ne_zero _ c0), fun t => ?_⟩
    · exact (φ n).eval_ne_zero (one_ne_zero (α := Fin 2 → Ω)) ((h.pr (n + 1)).2.nz _ fun i =>
        (congrFun (k 1) i).trans (by rw [z, zero_smul]; rfl))
    · rw [TraceForms.comp, HomogeneousSelfMap.comp_eval2, k, e, f.eval_smul2, smul_smul, HomogeneousSelfMap.pow_succ2, HomogeneousSelfMap.comp_eval2]

theorem isMember_of_chain [IsAlgClosed κ] (h : BoundedCurveChain f b m ι q φ) : IsMember2 f b (q 0) :=
  ⟨(h.pr 0).2.prime, (coordDual_and_totalDegree_eq (h.pr 0).2).1, fun i => ⟨q i, (coordDual_and_totalDegree_eq (h.pr i).2).1, (coordDual_and_totalDegree_eq (h.pr i).2).2.trans_le (h.pr i).1,
    dvd_of_bind_eq_zero (h.pr 0).2 (MvPolynomial.funext fun t => (eval_pointToModel_eq_bind t _).trans ((eval_pullback _ _ _).trans (((step_of_pow h i).on t).trans
      (map_zero _).symm)))⟩⟩

theorem baseChange_linearMap_apply [IsAlgClosed k] [Algebra Ω W] (ρ : k →+* Ω) {L : Matrix (Fin 2) (Fin 2) k} (h : L.det ≠ 0) (s : Fin 2 → W) :
    (baseChangeSelfMap ρ (ratio_scalar_descends L h)).map_mem2 s = L.map ((algebraMap Ω W).comp ρ) *ᵥ s :=
  _root_.funext fun i => by simp [baseChange_F, ratio_scalar_descends, HomogeneousSelfMap.map_mem2, mulVec, dotProduct]

variable [CharZero Ω] [IsAlgClosed W] (ratio_mem_adjoin : CurveParamFacts)
include ratio_mem_adjoin

theorem map_algHom (e : Ω →ₐ[κ] W) (h : BoundedCurveChain f b m ι q φ) : BoundedCurveChain f b m (fun j i => map (e : Ω →+* W) (ι j i))
    (fun j => map (e : Ω →+* W) (q j)) fun j => baseChangeSelfMap (e : Ω →+* W) (φ j) :=
  ⟨fun j => ⟨(h.pr j).1, pairConsistent_map ratio_mem_adjoin _ (h.pr j).2⟩, fun j => (h.step j).elim fun c hc => ⟨e c, fun i => by
    have := congrArg (map (e : Ω →+* W)) (hc i)
    rwa [HomogeneousSelfMap.pull, map_bind₁, map_mul, map_C, map_bind₁, MvPolynomial.map_map, e.comp_algebraMap] at this⟩⟩

theorem exists_descended_selfMap_conjugate [IsAlgClosed κ] [IsAlgClosed k] [CharZero k] [CharZero W] [Algebra Ω W] [IsScalarTower κ Ω W] (ρ : k →+* Ω)
    {φ : ℕ → HomogeneousSelfMap k 1} (h : BoundedCurveChain f b m ι q fun j => baseChangeSelfMap ρ (φ j)) {n : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) Ω} (h0 : M₀.det ≠ 0)
    (h3 : ∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M₀ *ᵥ v) (comp (fun j => baseChangeSelfMap ρ (φ j)) n).base_scale_input = 0)
    {w t : Fin 2 → W} (hw : AlgebraicIndependent Ω w) (ht : t = (ratio_scalar_descends M₀ h0).map_mem2 w) (j : ℕ) :
    ∃ U : Set W, U.Finite ∧ ∀ (Ψ : W →ₐ[κ] W) (a : W), a ≠ 0 → Ψ ∘ point2 (ι 0) t = a • (f.pow j).map_mem2 (point2 (ι 0) t) →
      map (algebraMap Ω W) (q 0) ∣ up W (f.pow j) (coeffMap5 Ψ (map (algebraMap Ω W) (q 0))) →
      Ψ (w 0 / w 1) ∈ U ∧ ∃ Θ : HomogeneousSelfMap k 1, Θ.d = (f.pow j).d ∧ ∃ c : W, c ≠ 0 ∧ Ψ ∘ w = c • (baseChangeSelfMap ρ Θ).map_mem2 t := by
  obtain ⟨𝓝, fin, hExistsAux⟩ := norm ((algebraMap Ω W).comp ρ) (comp (fun s => φ (j + s)) n).jacobian_det_is_homogeneous (HomogeneousSelfMap.jacobian_det_ne_zero2 _)
  obtain ⟨y, hy⟩ : ∃ y : Fin 2 → W, y = (baseChangeSelfMap ρ (comp φ j)).map_mem2 t := ⟨_, rfl⟩
  refine ⟨_, fin.image fun L => (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 0 / (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 1,
    fun Ψ a a0 hx hq => ?_⟩
  have H : BoundedCurveChain f b m (fun j i => map (algebraMap Ω W) (ι j i)) (fun j => map (algebraMap Ω W) (q j))
    fun j => baseChangeSelfMap (algebraMap Ω W) (baseChangeSelfMap ρ (φ j)) := map_algHom ratio_mem_adjoin (IsScalarTower.toAlgHom κ Ω W) h
  obtain ⟨e, he⟩ : ∃ e, e = (Ψ : W →+* W).comp (algebraMap Ω W) := ⟨_, rfl⟩
  have H' : BoundedCurveChain f b m (fun j i => map e (ι j i)) (fun j => map e (q j)) fun j => baseChangeSelfMap e (baseChangeSelfMap ρ (φ j)) :=
    he ▸ map_algHom ratio_mem_adjoin (Ψ.comp (IsScalarTower.toAlgHom κ Ω W)) h
  have S := step_of_pow H j
  have pi : ∀ j (s : Fin 2 → W), point2 (fun l => map (algebraMap Ω W) (ι j l)) s = point2 (ι j) s := fun j s =>
    _root_.funext fun l => aeval_map_algebraMap W s _
  obtain ⟨em, M, hM, e1, he2, -⟩ := composeLeft ratio_mem_adjoin (step_of_pow (shift15 H j) n) (step_of_pow H' n) (S.commutant_bound_of_pow_sub ((h.pr 0).2.hom.2.map e) fun s => by
    have := on S.pr hq s
    rwa [eval_pullback, MvPolynomial.map_map, ← he] at this)
  beta_reduce at em e1 he2
  rw [comp_baseChange, baseChange_jacobian, comp_baseChange (algebraMap Ω W), comp_baseChange ρ fun s => φ (j + s), baseChange_jacobian, baseChange_jacobian, MvPolynomial.map_map] at he2
  have r := fun v hv => he2 (M₀.map e *ᵥ (e ∘ v)) (Eq.trans (congrArg (eval · _) (_root_.funext (e.map_mulVec M₀ v)).symm)
    ((eval_map_comp4 e _ _).trans ((congrArg e (h3 v hv)).trans (map_zero e))))
  obtain ⟨L, l1, hl2, ν, hν⟩ := hExistsAux (M * M₀.map e) (by
    rw [det_mul, ← e.mapMatrix_apply, ← e.map_det]; exact mul_ne_zero hM ((_root_.map_ne_zero e).2 h0)) (by
    have c : ∀ a b : Ω, e ∘ ![a, b] = ![e a, e b] := fun a b => _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rintro _ (rfl | rfl | rfl) <;> rw [← mulVec_mulVec]
    · simpa only [c, map_one, map_zero] using r _ (.inl rfl)
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inl rfl))
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inr rfl)))
  obtain ⟨c, c0, hc⟩ := S.app
  have hct := hc t
  beta_reduce at hct
  rw [pi, pi, comp_baseChange, comp_baseChange, baseChange_algebraMap_apply, ← hy] at hct
  have hModelEq : point2 (ι j) (M *ᵥ (Ψ ∘ t)) = Ψ ∘ point2 (ι 0) t := (pi j _).symm.trans ((e1 _).symm.trans (_root_.funext fun l =>
    (eval_map _ _ _).trans (he ▸ (map_aeval t (Ψ : W →+* W) _).symm)))
  obtain ⟨D, hDNe6, hD⟩ := inj (h.pr j).2
  have yi : AlgebraicIndependent Ω y := hy ▸ algebraicIndependent_map _ (ht ▸ algebraicIndependent_map _ hw)
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_mul_sub_mul_eq_zero (u := y) (v := M *ᵥ (Ψ ∘ t)) (fun z => yi.ne_zero 0 (congrFun z 0)) ((mul_eq_zero.1 (hD W y _ (a / c)
    (div_ne_zero a0 c0) (by rw [hModelEq, hx, hct, smul_smul, div_mul_cancel₀ _ c0]))).resolve_left
      fun z => hDNe6 (yi.eq_zero_of_aeval_eq_zero _ z))
  have hPsiT : Ψ ∘ t = M₀.map e *ᵥ (Ψ ∘ w) := _root_.funext fun l => by
    rw [ht, map_eq_mulVec, he]; exact (Ψ : W →+* W).map_mulVec _ _ _
  have hPsiW : Ψ ∘ w = (ν * μ) • L.map ((algebraMap Ω W).comp ρ) *ᵥ y := by
    rw [mul_smul, ← mulVec_smul _ μ, ← hμ, hPsiT, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← smul_mulVec, hν, one_mulVec]
  have n0 : ν * μ ≠ 0 := left_ne_zero_of_mul ((congrFun hPsiW 0).symm.trans_ne ((_root_.map_ne_zero Ψ).2 (hw.ne_zero 0)))
  refine ⟨⟨L, l1, ?_⟩, (comp φ j).comp2 (ratio_scalar_descends L hl2), ?_, _, n0, by rw [baseChange_comp, HomogeneousSelfMap.comp_eval2, ← hy, baseChange_linearMap_apply, hPsiW]⟩
  · rw [map_div₀]
    exact (mul_div_mul_left _ _ n0).symm.trans (congrArg₂ (· / ·) (congrFun hPsiW 0) (congrFun hPsiW 1)).symm
  · have := (step_of_pow h j).indexWeight
    rw [comp_baseChange, show m j = m 0 from em, mul_comm (m 0)] at this
    exact (mul_one _).trans (Nat.eq_of_mul_eq_mul_right (h.pr 0).2.scaled_adjoint_product_nonneg this)

end
end SupplementaryConditions.LocalDivisibility2
