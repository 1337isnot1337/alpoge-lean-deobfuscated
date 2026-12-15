/- Reading edition
Uses weighted scaling and bounds on adjoining algebraic elements to supply the computable
degree bound (N + 1)ᴺ under the given cone hypotheses.
-/

module

public import P.AbelianHeights.N.NumberFieldComputableBoundInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Module

private theorem aeval_weighted_scale_complex {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

private theorem aeval_weighted_scale_eq_zero {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_weighted_scale_complex (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem finrank_adjoin_le_prod_degrees {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

private theorem computable_succ_pow_self : Computable fun N : ℕ => (N + 1) ^ N :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.succ Primrec.id).to_comp

theorem exists_computable_cone_degree_bound : ComputableThetaConeRealization := by
  refine ⟨fun N => (N + 1) ^ N, computable_succ_pow_self, ?_⟩
  intro 𝒞 g M N hT hS
  obtain ⟨-, indexMap, coordMap, value, c, hc, H⟩ := hT
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := hS
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have hEvalMem : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  have hQDeg : ∀ j, (q j).natDegree ≤ N := fun j => (hq j).2.2.1
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨scale, hScale2⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : thetaConstant M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have hScaleNe : scale ≠ 0 := by
    rintro rfl
    exact hθ (by rw [hScale2, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [hScale2]
    ext
    simp
  obtain ⟨point, hzs⟩ : ∃ point : 𝒞.θ ⊕ 𝒞.η → ℂ, point = fun u =>
      scale⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.thetaConePoint indexMap (fun j => value j τ) τ u := ⟨_, rfl⟩
  have hPointInl : point ∘ Sum.inl = i ∘ (y ∘ indexMap) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.thetaConePoint, hScale2, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ hScaleNe _
  have hIdealVanish : ∀ G ∈ 𝒞.I, aeval point G = 0 := fun G hG => by
    rw [hzs]
    exact aeval_weighted_scale_eq_zero _ 𝒞.I 𝒞.blockOfSubmodules _ hrel _ hG
  have hDeltaNe : aeval point (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.homogeneous2 α
    rw [hzs, aeval_weighted_scale_complex hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hScaleNe)) hα
  have hWEval : ∀ f, aeval point (𝒞.W f) = scale⁻¹ ^ 𝒞.k₁ * (c * thetaFrameDeterminant M τ (coordMap f)) := fun f => by
    rw [hzs, aeval_weighted_scale_complex (𝒞.weightedHomogeneous f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have hAevalComp : (aeval (R := ℤ) point).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ indexMap)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval point (rename Sum.inl P) = i (aeval (y ∘ indexMap) P)
    rw [aeval_rename, map_aeval_int, hPointInl]
  have hInrRoot : ∀ j, Polynomial.aeval (point (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ indexMap)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) point).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hIdealVanish _ (hEvalMem j)
    rw [Polynomial.hom_eval₂, hAevalComp] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => point (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact hInrRoot j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨point (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have hPointEq : i' ∘ 𝒞.combineConeCoordinates (y ∘ indexMap) y' = point := by
    funext u
    rcases u with a | j
    · exact (congrFun hPointInl a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', indexMap, coordMap, y', c * scale⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero hScaleNe)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have hL := finrank_adjoin_le_prod_degrees (K := L) (fun j => point (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, hInrRoot j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (N + 1)
      fun j _ => (hQDeg j).trans N.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right N.succ_pos hη
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [map_aeval_int, hPointEq]
    exact hIdealVanish G hG
  · intro h
    apply hDeltaNe
    rw [← hPointEq, ← map_aeval_int, h, map_zero]
  · intro f
    rw [map_aeval_int, hPointEq, hWEval f]
    ring

end ArithmeticCore.AbelianHeights2
