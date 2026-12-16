/- Reading edition
Lifts algebraically independent points through iterates of an endomorphism by
automorphisms compatible with an invariant form, and evaluates composed parametrizations
to reach axis vanishing statements.
-/

import P.AdditionalResults.A.AxisVanishingTransfer
import P.AdditionalResults.T.TaylorDifferenceAndConeVanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.TailControl
open MvPolynomial IntermediateField ArithmeticBackground Matrix SupplementaryConditions.TraceForms
open SupplementaryConditions.W (coeffMap5 mapAut_up_comm isMember_mapAut eval_comp_mapAut eval_pullback baseChange11 map_form_and_totalDegree)
open BoundContext (defectIdeal)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : HomogeneousSelfMap κ 2} {b m : ℕ} {ι : Fin 3 → ArithmeticCompatibleForms K 1} {q : ArithmeticCompatibleForms K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem isAut_unipotent_real (h : AlgebraicIndependent κ x) (h' : AlgebraicIndependent κ x') : ∃ τ : W ≃ₐ[κ] W, τ ∘ x = x' :=
  BoundContext.D.isAut_unipotent_real (by rw [defectIdeal, defectIdeal, (RingHom.injective_iff_ker_eq_bot _).1 h, (RingHom.injective_iff_ker_eq_bot _).1 h'])
theorem exists_preimage_automorphism (w : GenericLiftProperty) (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) {Q : ArithmeticCompatibleForms W 2} (m : IsMember2 f b Q) (e : eval x Q = 0) :
    ∃ l, 0 < l ∧ (∃ x₀, AlgebraicIndependent κ x₀ ∧ (f.pow l).map_mem2 x₀ = x) ∧ ∀ x', AlgebraicIndependent κ x' →
      (f.pow l).map_mem2 x' = x → ∃ θ : W →ₐ[κ] W, Function.Bijective θ ∧ θ ∘ x = x' ∧ coeffMap5 θ Q ∣ up W (f.pow l) Q := by
  obtain ⟨φ, hφ⟩ := isAut_unipotent_real (x' := f.map_mem2 x) h (algebraicIndependent_iff.2 fun A z =>
    (map_eq_zero_iff _ f.pull_injective).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aeval_pull x A).trans z)))
  obtain ⟨l, hLPos19, hl⟩ := (w κ W f d2 b x h).2 φ (congrFun hφ) φ.bijective
  have a : ∀ l, ⇑((φ : W →ₐ[κ] W) ^ l) ∘ x = (f.pow l).map_mem2 x := fun l => by
    induction l with
    | zero => exact (f.pow_eval_eq_iterate 0 x).symm
    | succ l ih => rw [pow_succ, HomogeneousSelfMap.pow_succ2, HomogeneousSelfMap.comp_eval2, ← ih, map_comp_algHom, ← hφ]; rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W ≃ₐ[κ] W, (Φ : W →ₐ[κ] W) = (φ : W →ₐ[κ] W) ^ l :=
    ⟨.ofBijective ((φ : W →ₐ[κ] W) ^ l) (by rw [AlgHom.coe_pow]; exact φ.bijective.iterate l), rfl⟩
  have a := a l
  rw [← hΦ] at a hl
  refine ⟨l, hLPos19, ⟨(Φ.symm : W →ₐ[κ] W) ∘ x, h.map' Φ.symm.injective,
    by rw [map_comp_algHom, ← a]; exact funext fun i => Φ.symm_apply_apply _⟩, fun x' h' e' => ?_⟩
  obtain ⟨τ, rfl⟩ := isAut_unipotent_real h h'
  have r : ⇑((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) ∘ x = x := funext fun i => Φ.symm_apply_eq.2
    (τ.symm_apply_eq.2 ((congrFun (e'.symm.trans (map_comp_algHom _ (τ : W →ₐ[κ] W) x)) i).trans (congrArg τ (congrFun a i).symm)))
  have := map_dvd (coeffMap5 (τ : W →ₐ[κ] W)) (hl _ (isMember_mapAut (σ := (τ.symm.trans Φ.symm : W ≃ₐ[κ] W))
    (τ.symm.trans Φ.symm).bijective m) (by rw [← r, eval_comp_mapAut, e, map_zero])).1
  rw [mapAut_up_comm, show coeffMap5 (τ : W →ₐ[κ] W) (map ((Φ : W →ₐ[κ] W) : W →+* W) (coeffMap5 ((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) Q))
    = Q from MvPolynomial.ext _ _ fun α => by simp [coeff_map], MvPolynomial.map_map] at this
  exact ⟨(τ : W →ₐ[κ] W).comp (τ.symm.trans Φ.symm : W ≃ₐ[κ] W), τ.bijective.comp (τ.symm.trans Φ.symm).bijective,
    funext fun i => congrArg τ (congrFun r i), this⟩

variable (κ) in
def E (s : Fin 2 → W) : ArithmeticCompatibleForms W 1 →ₐ[κ] W := (aeval s).restrictScalars κ
theorem eq_of_eval_eq2 {A B : Fin 3 → ArithmeticCompatibleForms W 1} (h : ∀ s, E κ s ∘ A = E κ s ∘ B) : A = B :=
  funext fun i => MvPolynomial.funext fun s => congrFun (h s) i
theorem eval_comp_aeval2 (A : Fin 2 → ArithmeticCompatibleForms W 1) (s : Fin 2 → W) : (E κ s ∘ fun i => aeval A (ι i)) = point2 ι fun k => eval s (A k) :=
  funext fun i => comp_aeval_apply A ((aeval s).restrictScalars K) (ι i)
theorem exists_iterate_vanishing (I : ParametrizationQuotientProperty) (B : CurveParamFacts) (d2 : 2 ≤ f.d) (p : pairConsistencyIndicator m ι q) (w : HasBoundedPullbacks f b ι) (ht : AlgebraicIndependent K t) :
    ∃ n, VanishesToOrder (W := W) (point2 ι) (f.pow n).base_scale_input := by
  obtain ⟨n, ζ, hZetaSpec, h⟩ := exists_root_of_unity_symmetry (W := W) d2 w 0 one_pos (J := point2 ι) fun s => by rw [pow_one, HomogeneousSelfMap.pow_eval_eq_iterate]; rfl
  obtain ⟨Δ, hDelta, hΔ⟩ := inj (W := W) I B p
  have U : ∀ z s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (C (z k) * X k : ArithmeticCompatibleForms W 1)) (ι i)) = point2 ι (z * s) :=
    fun z s => (eval_comp_aeval2 _ s).trans (congrArg _ (funext fun k => by simp))
  refine ⟨n, fun s i z => ?_⟩
  rw [← one_mul s, ← U]
  refine aeval_det_eq_zero_of_map_eq_of_ne _ _ ((U 1 s).trans (.trans (congrArg _ (funext fun k => ?_)) (U (Pi.mulSingle i ζ) s).symm))
    (eq_of_eval_eq2 (κ := κ) fun s => by rw [← map_comp_algHom, ← map_comp_algHom, U, U, h, one_mul]) fun c => hZetaSpec ?_
  · rcases eq_or_ne k i with rfl | c
    exacts [by simp [z], by simp [c]]
  · have := hΔ t (Pi.mulSingle i ζ * t) (mt (ht.eq_zero_of_aeval_eq_zero _) hDelta) (by rw [← U, ← c, U, one_mul])
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, mul_comm (t 1),
      mul_left_inj' (mul_ne_zero (ht.ne_zero 0) (ht.ne_zero 1))] at this
    revert this
    exact (Fin.forall_fin_two (p := fun i => (Pi.mulSingle i ζ : Fin 2 → W) 0 = (Pi.mulSingle i ζ : Fin 2 → W) 1 → ζ = 1)).2
      ⟨by simp, by simp [eq_comm]⟩ i
theorem exists_vanishing_invariant_set (I : ParametrizationQuotientProperty) (B : CurveParamFacts) (hGen20 : GenericLiftProperty) (d2 : 2 ≤ f.d) (p : pairConsistencyIndicator m ι q) (w : HasBoundedPullbacks f b ι)
    (gen : ∀ G : ArithmeticCompatibleForms κ 2, q ∣ map (algebraMap κ K) G → G = 0) (ht : AlgebraicIndependent K t) :
    ∃ (l : ℕ) (Z : Finset (ArithmeticCompatibleForms κ 2)), 0 < l ∧ Z.Nonempty ∧ (∀ G ∈ Z, CoordDual G ∧ VanishesToOrder (W := W) (point2 ι) G) ∧
      ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).map_mem2 y) G = 0 := by
  have hx : AlgebraicIndependent κ (point2 ι t) := algebraicIndependent_iff.2 fun H z => by
    obtain ⟨Z, a, c⟩ := exists_finite_defining_forms (κ := κ) (smul_mem_image (W := K) (S := Set.univ) p fun _ _ _ => trivial)
    have := ht.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply ι ((aeval t).restrictScalars κ) H).trans z)
    refine MvPolynomial.funext fun y => (c y (fun G u => ((a G u).1.1 (gen G (((B K m ι q p).1 _ (map_form_and_totalDegree _ (a G u).1).1).1
      (MvPolynomial.funext fun s => ?_)))).elim) H ?_).trans (map_zero _).symm
    · exact (aeval_bind₁ s _ _).trans ((aeval_map_algebraMap K _ _).trans
        (((a G u).2 _ ⟨s, trivial, rfl⟩).trans (map_zero _).symm))
    · rintro _ ⟨s, -, rfl⟩
      exact (comp_aeval_apply ι (E κ s) H).symm.trans (by rw [this, map_zero])
  have P0 := (B K m ι q p).2.2.2.1 W
  obtain ⟨l, hLPos19, ⟨x₀, h0, e0⟩, hl⟩ := exists_preimage_automorphism (b := b) hGen20 d2 hx ⟨P0.prime, (form_and_totalDegree P0).1, fun n => by
    obtain ⟨_, ι', q', e, a, p', -, k⟩ := w n
    have := form_and_totalDegree ((B K _ _ _ p').2.2.2.1 W)
    exact ⟨_, this.1, this.2.trans_le a, ((B W _ _ _ P0).1 _ ((baseChange11 W (f.pow n)).pull_form_and_total_degree this.1).1).1
      (MvPolynomial.funext fun s => (aeval_bind₁ s _ _).trans ((congrArg (eval · _) (param_map ι s)).trans
        ((eval_pullback _ _ _).trans (by rw [ev k, on p', map_zero]))))⟩⟩ (on p t)
  obtain ⟨_, ι', q', e, -, p', a, k⟩ := w l
  have e1 : 0 < e := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos l).trans_le a)
  obtain ⟨u, hu⟩ := exists_root_of_pow_eq e1 t
  have hLift := fun x' a c => (hl x' a c).elim fun θ d => d.2.1 ▸ exists_lift_parametrization I B d2 p w p' l e1 (ev k) ht hu θ d.1 d.2.2 (d.2.1 ▸ c)
  obtain ⟨Z, hFormProps, hFormSpec3⟩ := exists_finite_defining_forms (κ := κ) (smul_mem_image (W := W) (S := {s | ∃ i, s i = 0}) p fun c s a =>
    a.imp fun i z => by rw [Pi.smul_apply, z, smul_zero])
  have vS : ∀ H : ArithmeticCompatibleForms κ 2, (∀ y ∈ point2 ι '' {s : Fin 2 → W | ∃ i, s i = 0}, aeval y H = 0) ↔ VanishesToOrder (W := W) (point2 ι) H := fun H =>
    Set.forall_mem_image.trans ⟨fun h s i z => h ⟨i, z⟩, fun h s z => z.elim (h s)⟩
  simp only [vS] at hFormProps hFormSpec3
  obtain ⟨n, hn⟩ := exists_iterate_vanishing I B d2 p w ht
  refine ⟨l, Z, hLPos19, Finset.nonempty_iff_ne_empty.2 fun z => (f.pow n).jacobian_det_ne_zero2 (MvPolynomial.funext fun y =>
    (hFormSpec3 y (by simp [z]) _ hn).trans (map_zero _).symm), hFormProps, fun y => ⟨fun h G a => ?_, fun h G a => ?_⟩⟩
  · obtain ⟨j, hAgree13, -, hCriterion5⟩ := hLift x₀ h0 e0
    exact ((f.pow l).aeval_pull y G).symm.trans (hFormSpec3 y h _ ((hCriterion5 _).1 fun s i z => by
      rw [HomogeneousSelfMap.aeval_pull, hAgree13]; exact (hFormProps G a).2 _ i (by rw [Pi.pow_apply, z, zero_pow e1.ne'])))
  have ξ : ∀ s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (X k ^ e : ArithmeticCompatibleForms W 1)) (ι i)) = point2 ι (s ^ e) :=
    fun s => (eval_comp_aeval2 _ s).trans (congrArg _ (funext fun k => by simp))
  refine eq_of_comp_equiv_symm_eq (f.pow l) (E κ u) _ h0 (e0.trans (hu ▸ ξ u).symm) (E κ '' {s | ∃ i, s i = 0}) G (fun x' c c' => ?_) y
    fun G' c => hFormSpec3 _ h G' fun s i z => ?_
  · obtain ⟨j, hAgree13, hJSpec, hCriterion5⟩ := hLift x' c (c'.trans (hu ▸ ξ u))
    exact ⟨j, eq_of_eval_eq2 (κ := κ) fun s => (map_comp_algHom _ _ _).symm.trans ((hAgree13 s).trans (ξ s).symm), hJSpec, Set.forall_mem_image.2 fun s z =>
      (comp_aeval_apply _ _ _).trans (z.elim ((hCriterion5 G).2 (hFormProps G a).2 s))⟩
  · obtain ⟨r, rfl⟩ := exists_root_of_pow_eq e1 s
    rw [← ξ]
    exact (comp_aeval_apply _ _ _).symm.trans (c _ ⟨r, ⟨i, eq_zero_of_pow_eq_zero z⟩, rfl⟩)

theorem pow (I : ParametrizationQuotientProperty) : ApproximationFromEmbeddings := fun _ B hGen20 _ κ K _ _ _ _ _ _ f d2 _ _ b m ι q φ G => by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  obtain ⟨W, _, _, _, t, ht⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (t : Fin 2 → W),
      AlgebraicIndependent K t := ⟨AlgebraicClosure (FractionRing (ArithmeticCompatibleForms K 1)), _, inferInstance, inferInstance, _,
    (algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K (ArithmeticCompatibleForms K 1) _)
      ((algebraMap (FractionRing (ArithmeticCompatibleForms K 1)) _).injective.comp (IsFractionRing.injective (ArithmeticCompatibleForms K 1) _))⟩
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  letI := ((algebraMap K W).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K W := .of_algebraMap_eq fun _ => rfl
  by_contra h
  obtain ⟨M, ι₀, M0, p, e, w⟩ := exists_normalized_chain G.familySpec (not_exists.1 h)
  obtain ⟨l, Z, hLPos19, z0, hFormProps, hFormSpec3⟩ := exists_vanishing_invariant_set I B hGen20 d2 p w G.gen ht
  have v : ∀ A ∈ Z, ∀ (s : Fin 2 → K) i, s i = 0 → aeval (point2 (ι 0) (M *ᵥ s)) A = 0 := fun A a s i z => by
    rw [← e, ← map_eq_zero (algebraMap K W), ← aeval_algebraMap_apply]
    exact (congrArg (aeval · A) (funext fun r => (aeval_algebraMap_apply W s (ι₀ r)).symm)).trans
      ((hFormProps A a).2 _ i ((congrArg _ z).trans (map_zero _)))
  obtain ⟨c, hc⟩ := G.one l Z hLPos19 z0 (fun A a => (hFormProps A a).1) hFormSpec3 (M *ᵥ ![1, 0]) (M *ᵥ ![0, 1])
    (fun z => one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero M0 z) 0)) fun A a => ⟨v A a _ 1 rfl, v A a _ 0 rfl⟩
  rw [← mulVec_smul, ← sub_eq_zero, ← mulVec_sub] at hc
  simpa using congrFun (eq_zero_of_mulVec_eq_zero M0 hc) 1

end
end SupplementaryConditions.TailControl
