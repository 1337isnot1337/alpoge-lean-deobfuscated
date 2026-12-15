/- Reading edition
Shows that an étale polynomial evaluation map stays étale after reducing modulo an ideal.
This is used with chart data to transfer étale coordinates to the reduction of a model.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace chart_reduction_etale

open Polynomial TensorProduct

theorem etale_aeval_quotient {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (I : Ideal R)
    (z : B) (h : (aeval z : R[X] →ₐ[R] B).toRingHom.Etale) :
    (aeval (Ideal.Quotient.mk (I.map (algebraMap R B)) z) :
      (R ⧸ I)[X] →ₐ[R ⧸ I] B ⧸ I.map (algebraMap R B)).toRingHom.Etale := by
  set J := I.map (algebraMap R B) with hJDef2
  set φ : R[X] →+* B := (aeval z : R[X] →ₐ[R] B).toRingHom with hφ
  set π : R[X] →+* (R ⧸ I)[X] := mapRingHom (Ideal.Quotient.mk I) with hπ
  let hBIndepPair : Algebra R[X] B := φ.toAlgebra
  let iK : Algebra R[X] (R ⧸ I)[X] := π.toAlgebra
  let hQIndep : Algebra R[X] (B ⧸ J) := ((Ideal.Quotient.mk J).comp φ).toAlgebra
  have : Algebra.Etale R[X] B := RingHom.Etale.toAlgebra h
  have hbase : (algebraMap (R ⧸ I)[X] ((R ⧸ I)[X] ⊗[R[X]] B)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  have hf : ∀ p : R[X], aeval (Ideal.Quotient.mk J z) (π p) = Ideal.Quotient.mk J (φ p) := by
    intro p
    simp only [hπ, hφ, coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def,
      eval₂_map, hom_eval₂]
    congr 1
  let f : (R ⧸ I)[X] →ₐ[R[X]] B ⧸ J :=
    { (aeval (Ideal.Quotient.mk J z)).toRingHom with commutes' := fun p => hf p }
  let g : B →ₐ[R[X]] B ⧸ J := { Ideal.Quotient.mk J with commutes' := fun _ => rfl }
  let F : (R ⧸ I)[X] ⊗[R[X]] B →+* B ⧸ J := (Algebra.TensorProduct.productMap f g).toRingHom
  let ι : B →+* (R ⧸ I)[X] ⊗[R[X]] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[R[X]] (R ⧸ I)[X] ⊗[R[X]] B).toRingHom
  have hι : ∀ b ∈ J, ι b = 0 := by
    intro b hb
    have hle : J ≤ RingHom.ker ι := by
      rw [hJDef2, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have h1 : algebraMap R B r = (C r : R[X]) • (1 : B) := by
        rw [Algebra.smul_def, mul_one]
        show algebraMap R B r = aeval z (C r)
        rw [aeval_C]
      have h2 : (C r : R[X]) • (1 : (R ⧸ I)[X]) = 0 := by
        rw [Algebra.smul_def, mul_one]
        show map (Ideal.Quotient.mk I) (C r) = 0
        rw [map_C, (Ideal.Quotient.eq_zero_iff_mem).mpr hr, C_0]
      show (1 : (R ⧸ I)[X]) ⊗ₜ[R[X]] algebraMap R B r = 0
      rw [h1, ← smul_tmul, h2, zero_tmul]
    exact hle hb
  let G : B ⧸ J →+* (R ⧸ I)[X] ⊗[R[X]] B := Ideal.Quotient.lift J ι hι
  have hFG : F.comp G = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    ext b
    show F (ι b) = Ideal.Quotient.mk J b
    show (Algebra.TensorProduct.productMap f g) ((1 : (R ⧸ I)[X]) ⊗ₜ[R[X]] b) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  have hGBound2 : G.comp F = RingHom.id _ := by
    refine RingHom.ext fun t => ?_
    induction t using TensorProduct.inductionOn with
    | tmul p b =>
      obtain ⟨q, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective p
      show G ((Algebra.TensorProduct.productMap f g) (map (Ideal.Quotient.mk I) q ⊗ₜ[R[X]] b)) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      have e1 : f (map (Ideal.Quotient.mk I) q) = Ideal.Quotient.mk J (φ q) := hf q
      have e2 : g b = Ideal.Quotient.mk J b := rfl
      rw [e1, e2, ← map_mul]
      show ι (φ q * b) = _
      have e3 : φ q * b = q • b := (Algebra.smul_def q b).symm
      have hEstimate12 : map (Ideal.Quotient.mk I) q = q • (1 : (R ⧸ I)[X]) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [e3, hEstimate12]
      show (1 : (R ⧸ I)[X]) ⊗ₜ[R[X]] (q • b) = (q • (1 : (R ⧸ I)[X])) ⊗ₜ[R[X]] b
      rw [smul_tmul]
    | add x y hx hy =>
      simp only [RingHom.comp_apply, RingHom.id_apply] at hx hy ⊢
      rw [map_add, map_add, hx, hy]
  let e : (R ⧸ I)[X] ⊗[R[X]] B ≃+* B ⧸ J := RingEquiv.ofRingHom F G hFG hGBound2
  have hLimit := RingHom.Etale.respectsIso.1 _ e hbase
  convert hLimit using 1
  refine RingHom.ext fun p => ?_
  show aeval (Ideal.Quotient.mk J z) p = F (algebraMap _ _ p)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  show _ = (Algebra.TensorProduct.productMap f g) _
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  rfl

end chart_reduction_etale

theorem chart_reduction_etale : ComponentReductionOfGenericRoots := by
  intro hRepr2 hXBound5 hComp M Γ c hc hVAux4
  obtain ⟨-, hNotMem, hLimit⟩ := M.atlas.chart2 c hc
  obtain ⟨-, -, -, -, hch⟩ := hRepr2 M Γ
  set J : Ideal c.1 := (IsLocalRing.maximalIdeal M.O).map (algebraMap M.O c.1) with hJDef2
  let ι : c.1 →+* Γ.V :=
    { toFun := fun b => ⟨b.1, hVAux4 b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let evalMap7 : c.1 →+* Γ.L := Γ.ρ.comp ι
  have hKer : ∀ b ∈ J, evalMap7 b = 0 := by
    have hle : J ≤ RingHom.ker evalMap7 := by
      rw [hJDef2, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show Γ.ρ ⟨_, Γ.base r⟩ = 0
      rw [Γ.const r, (IsLocalRing.residue_eq_zero_iff r).mpr hr, map_zero]
    exact fun b hb => hle hb
  let inducedMap2 : c.1 ⧸ J →+* Γ.L := Ideal.Quotient.lift J evalMap7 hKer
  let _ : Algebra M.residueField4 (c.1 ⧸ J) := Ideal.Quotient.algebraQuotientMapQuotient
  let χ : (c.1 ⧸ J) →ₐ[M.residueField4] Γ.L :=
    { inducedMap2 with
      commutes' := by
        intro x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        show inducedMap2 (algebraMap (M.O ⧸ IsLocalRing.maximalIdeal M.O) (c.1 ⧸ J)
          (Ideal.Quotient.mk _ r)) = _
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
        show Γ.ρ ⟨_, Γ.base r⟩ = _
        rw [Γ.const r]
        rfl }
  have hχ : ∀ b : c.1, χ (Ideal.Quotient.mk J b) = Γ.ρ (ι b) := fun _ => rfl
  have hMaxIdealAux := chart_reduction_etale.etale_aeval_quotient (IsLocalRing.maximalIdeal M.O) (⟨c.2, hNotMem⟩ : c.1) hLimit
  have hStepError : Transcendental M.residueField4 (χ (Ideal.Quotient.mk J ⟨c.2, hNotMem⟩)) :=
    (hch c hc hVAux4).2 ⟨c.2, hVAux4 hNotMem⟩ rfl
  have hRatioBound : IsFractionRing χ.range Γ.L := by
    have : FaithfulSMul χ.range Γ.L :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    refine IsFractionRing.of_field _ _ fun w => ?_
    obtain ⟨f, rfl⟩ := Γ.surjective_to_field w
    obtain ⟨s, hs, hWitness, hMulEvalBound⟩ := (hch c hc hVAux4).1 f.1 f.2
    have hRhoAux5 : Γ.ρ ⟨s, hVAux4 hs⟩ ≠ 0 := by
      intro h0
      have h1 := ((hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_to_field).1 ⟨s, hVAux4 hs⟩).mp h0
      rw [hWitness] at h1
      exact lt_irrefl _ h1
    refine ⟨⟨χ (Ideal.Quotient.mk J ⟨s * f.1, hMulEvalBound⟩), ⟨_, rfl⟩⟩,
      ⟨χ (Ideal.Quotient.mk J ⟨s, hs⟩), ⟨_, rfl⟩⟩, ?_⟩
    show Γ.ρ f = Γ.ρ ⟨s * f.1, hVAux4 hMulEvalBound⟩ / Γ.ρ ⟨s, hVAux4 hs⟩
    rw [eq_div_iff hRhoAux5]
    have hsf' : (⟨s * f.1, hVAux4 hMulEvalBound⟩ : Γ.V) = ⟨s, hVAux4 hs⟩ * f := rfl
    rw [hsf', map_mul, mul_comm]
  obtain ⟨hCover3, -, -, e, he, hKerEq8⟩ :=
    hXBound5 M.residueField4 (c.1 ⧸ J) Γ.L (Ideal.Quotient.mk J ⟨c.2, hNotMem⟩) χ hMaxIdealAux hStepError hRatioBound
  refine ⟨⟨χ.range, ?_, hCover3⟩, ?_⟩
  · ext w
    rw [AlgHom.coe_range]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨ι b, b.2, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨Ideal.Quotient.mk J ⟨f.1, hf⟩, rfl⟩
  · obtain ⟨prodB, hNonneg6⟩ := Ideal.Quotient.mk_surjective (1 - e)
    have hChiE : χ e = 0 := by
      have : e ∈ RingHom.ker χ := by rw [hKerEq8]; exact Ideal.subset_span rfl
      exact this
    refine ⟨ι prodB, prodB.2, ?_, ?_⟩
    · rw [← hχ, hNonneg6, map_sub, map_one, hChiE, sub_zero]
    · intro f hf hRhoEval
      have hmem : Ideal.Quotient.mk J ⟨f.1, hf⟩ ∈ RingHom.ker χ := hRhoEval
      rw [hKerEq8, Ideal.mem_span_singleton'] at hmem
      obtain ⟨t, ht⟩ := hmem
      have h0 : Ideal.Quotient.mk J (prodB * ⟨f.1, hf⟩) = 0 := by
        rw [map_mul, hNonneg6, ← ht]
        calc (1 - e) * (t * e) = t * (e - e * e) := by ring
          _ = 0 := by rw [he.eq, sub_self, mul_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem] at h0
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
      have hIndexJ : J = Ideal.span {algebraMap M.O c.1 ϖ} := by
        rw [hJDef2, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
      rw [hIndexJ, Ideal.mem_span_singleton'] at h0
      obtain ⟨b', hb'⟩ := h0
      refine ⟨ϖ, ?_, b'.1, b'.2, ?_⟩
      · rw [hϖ.maximalIdeal_eq]
        exact Ideal.mem_span_singleton_self ϖ
      · rw [Algebra.smul_def]
        calc (ι prodB).1 * f.1 = ((prodB * ⟨f.1, hf⟩ : c.1) : M.K) := rfl
          _ = ((b' * algebraMap M.O c.1 ϖ : c.1) : M.K) := by rw [hb']
          _ = algebraMap M.O M.K ϖ * b'.1 := by rw [mul_comm]; rfl

end ArithmeticCore.SmoothCurveData
