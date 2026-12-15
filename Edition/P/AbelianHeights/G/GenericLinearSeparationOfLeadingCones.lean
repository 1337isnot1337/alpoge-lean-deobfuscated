/- Reading edition
Uses algebraic dependence and measure-zero polynomial loci to show that almost every
family of d linear forms separates the origin on the leading cone.
-/

module
public import P.AbelianHeights.G.GenericFiniteProjectionIndependence
public import P.AbelianHeights.C.ComplexPolynomialZeroSetsAreNull
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {ι : Type}

private def separatesConeOrigin {m : ℕ} [Fintype ι] (C : Set (ι → ℂ)) (c : Fin m → ι → ℂ) :
    Prop :=
  ∀ v ∈ C, (∀ j, ∑ i, c j i * v i = 0) → v = 0

private lemma eval_smul_of_is_homogeneous12 {σ : Type} {φ : MvPolynomial σ ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) φ = t ^ n * eval x φ := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hDegSum3 : ∑ i ∈ s.support, s i = n := by
    have h := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hDegSum3]
  ring

private lemma eval_aeval_eq_eval_comp {σ τ : Type} (x : τ → ℂ) (φ : σ → MvPolynomial τ ℂ)
    (q : MvPolynomial σ ℂ) : eval x (aeval φ q) = eval (fun j => eval x (φ j)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, MvPolynomial.algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private lemma homogeneous_component_total_degree_ne_zero3 {σ : Type} {G : MvPolynomial σ ℂ}
    (hG : G ≠ 0) : homogeneousComponent G.totalDegree G ≠ 0 := by
  intro h0
  obtain ⟨s, hs, hSupEq⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    fun s => s.sum fun _ e => e
  have h := congrArg (fun p : MvPolynomial σ ℂ => p.coeff s) h0
  have hDegSum3 : Finsupp.degree s = G.totalDegree := by
    rw [totalDegree, hSupEq, Finsupp.degree_apply]; rfl
  simp only [coeff_homogeneousComponent, hDegSum3, ite_true] at h
  exact mem_support_iff.mp hs (by simpa using h)

private lemma smul_mem_leading_cone {P : Ideal (MvPolynomial ι ℂ)} {v : ι → ℂ}
    (hWitness : v ∈ leadingFormCone P) (t : ℂ) : t • v ∈ leadingFormCone P := by
  intro f hf
  rw [eval_smul_of_is_homogeneous12 (homogeneousComponent_isHomogeneous _ _), hWitness f hf, mul_zero]

private lemma is_closed_leading_cone (P : Ideal (MvPolynomial ι ℂ)) :
    IsClosed (leadingFormCone P) := by
  have : leadingFormCone P =
      ⋂ f ∈ P, {v : ι → ℂ | eval v (homogeneousComponent f.totalDegree f) = 0} := by
    ext v; simp [leadingFormCone]
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq (continuous_eval _) continuous_const

private lemma is_closed_nonseparating_families [Fintype ι] {C : Set (ι → ℂ)}
    (hC : IsClosed C) (hcone : ∀ v ∈ C, ∀ t : ℂ, t • v ∈ C) (m : ℕ) :
    IsClosed {c : Fin m → ι → ℂ | ¬ separatesConeOrigin C c} := by
  set K : Set (ι → ℂ) := Metric.sphere 0 1 ∩ C
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_right hC
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hS : IsClosed {p : (Fin m → ι → ℂ) × K | ∀ j, ∑ i, p.1 j i * (p.2 : ι → ℂ) i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp ((continuous_apply j).comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) continuous_const
  have heq : {c : Fin m → ι → ℂ | ¬ separatesConeOrigin C c} =
      Prod.fst '' {p : (Fin m → ι → ℂ) × K | ∀ j, ∑ i, p.1 j i * (p.2 : ι → ℂ) i = 0} := by
    ext c
    constructor
    · intro hc
      simp only [Set.mem_ofPred_eq, separatesConeOrigin] at hc
      push Not at hc
      obtain ⟨v, hvChart, hvNe2, hvProp2⟩ := hc
      have hmem : (‖v‖ : ℂ)⁻¹ • v ∈ K := by
        refine ⟨?_, hcone v hvChart _⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvProp2)
      refine ⟨(c, ⟨_, hmem⟩), fun j => ?_, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i, c j i * ((‖v‖ : ℂ)⁻¹ * v i)) = (‖v‖ : ℂ)⁻¹ * ∑ i, c j i * v i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hvNe2 j, mul_zero]
    · rintro ⟨⟨c', w⟩, hw, rfl⟩ hExclusion
      have h0 := hExclusion w w.2.2 hw
      have h1 := w.2.1
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at h1
      exact zero_ne_one h1
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hS

private lemma quotient_integral_of_monic_relations [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, nestedEval E (fun j => eval x (coord j)) (x i) = 0) :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j)))
      (MvPolynomial ι ℂ ⧸ P) := by
  set S := Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j))
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] S :=
    aeval fun j => ⟨Ideal.Quotient.mk P (coord j), Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (algebraMap S (MvPolynomial ι ℂ ⧸ P)).comp ψ.toRingHom =
      (Ideal.Quotient.mk P).comp (aeval coord).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp [ψ]
      rfl
    · simp [ψ]
  have hX : ∀ i, IsIntegral S (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hEMonic, hE⟩ := hint i
    refine ⟨E.map ψ.toRingHom, hEMonic.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
    have hVanishingIdealEq : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
      rw [vanishingIdeal_zeroLocus_eq_radical, hP.radical]
    rw [← hVanishingIdealEq, mem_vanishingIdeal_iff]
    intro x hx
    change MvPolynomial.eval x _ = 0
    have hx' := hE x hx
    rw [nestedEval, Polynomial.eval_map] at hx'
    rw [Polynomial.hom_eval₂, eval_X]
    convert hx' using 2
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp
    · simp
  refine ⟨fun a => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk P (C a) =
        algebraMap S (MvPolynomial ι ℂ ⧸ P) (algebraMap ℂ S a) := rfl
    rw [this]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

private lemma dependent_of_card_gt_coord_count [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, nestedEval E (fun j => eval x (coord j)) (x i) = 0)
    {m : ℕ} (hm : d < m) (x : Fin m → MvPolynomial ι ℂ ⧸ P) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  have := hP
  set s : Set (MvPolynomial ι ℂ ⧸ P) := Set.range fun j => Ideal.Quotient.mk P (coord j)
  have : Algebra.IsIntegral (Algebra.adjoin ℂ s) (MvPolynomial ι ℂ ⧸ P) :=
    quotient_integral_of_monic_relations hP coord hint
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ s) (MvPolynomial ι ℂ ⧸ P) := inferInstance
  have h1 := hx.cardinalMk_le_trdeg
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ s
  have h3 : Cardinal.mk s ≤ d := by
    calc Cardinal.mk s ≤ Cardinal.mk (Fin d) := Cardinal.mk_range_le
      _ = d := by simp
  have h4 : (m : Cardinal.{0}) ≤ d := by simpa using h1.trans (h2.trans h3)
  exact absurd (by exact_mod_cast h4) (not_le.mpr hm)

private lemma exists_homogeneous_cone_relation [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : PrimitiveElementPresentation ι d} (hP : P.IsPrime)
    (hpres : 𝒢.IsGenericProjection P h) {m : ℕ} (hm : d < m) (c : Fin m → ι → ℂ) :
    ∃ (e : ℕ) (f : MvPolynomial (Fin m) ℂ), f ≠ 0 ∧ f.IsHomogeneous e ∧
      ∀ v ∈ leadingFormCone P, eval (fun j => ∑ i, c j i * v i) f = 0 := by
  obtain ⟨G, hAevalMemP, hGNe5⟩ :
      ∃ G : MvPolynomial (Fin m) ℂ, aeval (linearProjectionCoordinates c) G ∈ P ∧ G ≠ 0 := by
    have hnot := dependent_of_card_gt_coord_count hP 𝒢.coord hpres.2.2.2.2.1 hm
      (fun j => Ideal.Quotient.mk P (linearProjectionCoordinates c j))
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨G, hG, hGNe5⟩ := hnot
    refine ⟨G, ?_, hGNe5⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hCompAeval2 := comp_aeval_apply (f := linearProjectionCoordinates c) (Ideal.Quotient.mkₐ ℂ P) G
    simp only [Ideal.Quotient.mkₐ_eq_mk] at hCompAeval2
    rw [hCompAeval2]
    exact hG
  have hℓ : ∀ j, (linearProjectionCoordinates c j).IsHomogeneous 1 := fun j =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  set e := G.totalDegree
  set F := aeval (linearProjectionCoordinates c) G
  have hEvalHomogeneous : ∀ k, (aeval (linearProjectionCoordinates c) (homogeneousComponent k G)).IsHomogeneous k := by
    intro k
    simpa using (homogeneousComponent_isHomogeneous k G).aeval (linearProjectionCoordinates c) hℓ
  have hF :
      F = ∑ k ∈ Finset.range (e + 1), aeval (linearProjectionCoordinates c) (homogeneousComponent k G) := by
    simp only [F]
    conv_lhs => rw [← sum_homogeneousComponent G]
    rw [map_sum]
  have hcomp :
      ∀ k, homogeneousComponent k F = aeval (linearProjectionCoordinates c) (homogeneousComponent k G) := by
    intro k
    rw [hF, map_sum]
    simp_rw [fun j => homogeneousComponent_of_mem (m := k) (hEvalHomogeneous j)]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero, map_zero]
      simp only [Finset.mem_range, not_lt] at hk
      omega
  refine ⟨e, homogeneousComponent e G, homogeneous_component_total_degree_ne_zero3 hGNe5,
    homogeneousComponent_isHomogeneous _ _, fun v hWitness => ?_⟩
  have heval : ∀ q : MvPolynomial (Fin m) ℂ,
      eval v (aeval (linearProjectionCoordinates c) q) = eval (fun j => ∑ i, c j i * v i) q := by
    intro q
    have hEvalEq48 : (fun j => eval v (linearProjectionCoordinates c j)) = fun j => ∑ i, c j i * v i := by
      funext j
      simp [linearProjectionCoordinates]
    rw [eval_aeval_eq_eval_comp, hEvalEq48]
  rw [← heval]
  by_cases hSumZero9 : aeval (linearProjectionCoordinates c) (homogeneousComponent e G) = 0
  · rw [hSumZero9, map_zero]
  have hDegSum3 : F.totalDegree = e := by
    apply le_antisymm
    · rw [hF]
      refine totalDegree_finsetSum_le fun k hk => ?_
      simp only [Finset.mem_range] at hk
      exact (hEvalHomogeneous k).totalDegree_le.trans (by omega)
    · by_contra hlt
      push Not at hlt
      apply hSumZero9
      rw [← hcomp e]
      exact homogeneousComponent_eq_zero _ _ hlt
  have := hWitness F hAevalMemP
  rwa [hDegSum3, hcomp] at this

private lemma volume_polynomial_zero_set_eq_zero {κ : Type} [Fintype κ] (Q : MvPolynomial κ ℂ) (hQ : Q ≠ 0) :
    volume {z : κ → ℂ | eval z Q = 0} = 0 := by
  set e := Fintype.equivFin κ
  have hQ' : rename e Q ≠ 0 := fun h =>
    hQ (rename_injective _ e.injective (h.trans (map_zero _).symm))
  have hpre : {z : κ → ℂ | eval z Q = 0} =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) => ℂ) e) ⁻¹'
        {w | eval w (rename e Q) = 0} := by
    ext z
    have hz : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) => ℂ) e z) ∘ e = z := by
      funext a
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (Fintype.card κ) => ℂ) e z a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, eval_rename, hz]
  rw [hpre, (volume_measurePreserving_piCongrLeft (fun _ => ℂ) e).measure_preimage_equiv]
  exact volume_mv_polynomial_zeros_eq_zero _ _ hQ'

private lemma measure_preserving_uncurry (m n : Type) [Fintype m] [Fintype n] :
    MeasurePreserving (MeasurableEquiv.curry m n ℂ).symm volume volume := by
  refine ⟨(MeasurableEquiv.curry m n ℂ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hUncurryPreimage : (MeasurableEquiv.curry m n ℂ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k => Set.univ.pi fun i => s (k, i) := by
    ext c
    simp [MeasurableEquiv.coe_curry_symm]
  rw [hUncurryPreimage, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [Fintype.prod_prod_type]

private lemma ae_square_linear_system_injective {ι : Type} [Fintype ι] :
    ∀ᵐ c : Fin (Fintype.card ι) → ι → ℂ, ∀ v : ι → ℂ, (∀ j, ∑ i, c j i * v i = 0) → v = 0 := by
  classical
  set e := Fintype.equivFin ι
  let Q : MvPolynomial (Fin (Fintype.card ι) × ι) ℂ := (Matrix.of fun k l => X (k, e.symm l)).det
  have heval : ∀ z : Fin (Fintype.card ι) × ι → ℂ,
      eval z Q = (Matrix.of fun k l => z (k, e.symm l)).det := by
    intro z
    rw [RingHom.map_det]
    congr 1
    ext k l
    simp
  have hQ : Q ≠ 0 := by
    intro h
    have h0 := heval (fun p => if e p.2 = p.1 then 1 else 0)
    have h1 : (Matrix.of fun k l => (fun p : Fin (Fintype.card ι) × ι =>
        if e p.2 = p.1 then (1 : ℂ) else 0) (k, e.symm l)) = 1 := by
      ext k l
      simp [Matrix.one_apply, eq_comm]
    rw [h, map_zero, h1, Matrix.det_one] at h0
    exact zero_ne_one h0
  have hEvalZeroNull : volume {c : Fin (Fintype.card ι) → ι → ℂ | eval (Function.uncurry c) Q = 0} = 0 := by
    have := (measure_preserving_uncurry (Fin (Fintype.card ι)) ι).measure_preimage_equiv
      {z | eval z Q = 0}
    rw [volume_polynomial_zero_set_eq_zero Q hQ] at this
    exact this
  rw [ae_iff]
  refine measure_mono_null (fun c hc => ?_) hEvalZeroNull
  simp only [Set.mem_ofPred_eq] at hc ⊢
  push Not at hc
  obtain ⟨v, hWitness, hvNe2⟩ := hc
  rw [heval, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v ∘ e.symm, fun h => hvNe2 (funext fun i => ?_), funext fun k => ?_⟩
  · simpa using congrFun h (e i)
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply,
      Function.uncurry_apply_pair, Pi.zero_apply]
    rw [Equiv.sum_comp e.symm (fun i => c k i * v i)]
    exact hWitness k


private lemma volume_homogeneous_slice_eq_zero {m e : ℕ} {f : MvPolynomial (Fin (m + 1)) ℂ}
    (hf : f ≠ 0) (hfh : f.IsHomogeneous e) :
    volume {β : Fin m → ℂ | eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f = 0} = 0 := by
  set g : MvPolynomial (Fin m) ℂ :=
    aeval (Fin.snoc (fun j => X j) 1 : Fin (m + 1) → MvPolynomial (Fin m) ℂ) f
  have hg : ∀ β : Fin m → ℂ, eval β g = eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f := by
    intro β
    have hEvalEq48 : (fun j => eval β
        ((Fin.snoc (fun j => X j) 1 : Fin (m + 1) → MvPolynomial (Fin m) ℂ) j)) =
        (Fin.snoc β 1 : Fin (m + 1) → ℂ) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp
    rw [eval_aeval_eq_eval_comp, hEvalEq48]
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hf
    have hLastMulZero : (X (Fin.last m) * f : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_mul, eval_X, map_zero]
      by_cases ht : y (Fin.last m) = 0
      · rw [ht, zero_mul]
      · have hy : y = y (Fin.last m) •
            (Fin.snoc (fun j => y (Fin.castSucc j) / y (Fin.last m)) 1 : Fin (m + 1) → ℂ) := by
          funext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp
          · simp only [Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul]
            field_simp
        have hy0 : eval y f = 0 := by
          rw [hy, eval_smul_of_is_homogeneous12 hfh, ← hg, hg0, map_zero, mul_zero]
        rw [hy0, mul_zero]
    exact (mul_eq_zero.mp hLastMulZero).resolve_left (X_ne_zero _)
  have hSnocZeroSetEq : {β : Fin m → ℂ | eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f = 0} =
      {β | eval β g = 0} := by
    ext β
    simp only [Set.mem_ofPred_eq, hg]
  rw [hSnocZeroSetEq]
  exact volume_mv_polynomial_zeros_eq_zero m g hg0

private lemma ae_separates_cone_of_succ [Fintype ι] {C : Set (ι → ℂ)} (hC : IsClosed C)
    (hcone : ∀ v ∈ C, ∀ t : ℂ, t • v ∈ C) {m : ℕ}
    (hExistsPoly3 : ∀ c : Fin (m + 1) → ι → ℂ, ∃ (e : ℕ) (f : MvPolynomial (Fin (m + 1)) ℂ), f ≠ 0 ∧
      f.IsHomogeneous e ∧ ∀ v ∈ C, eval (fun j => ∑ i, c j i * v i) f = 0)
    (hae : ∀ᵐ c : Fin (m + 1) → ι → ℂ, separatesConeOrigin C c) :
    ∀ᵐ c : Fin m → ι → ℂ, separatesConeOrigin C c := by
  set B := {c : Fin m → ι → ℂ | ¬ separatesConeOrigin C c}
  have hBc : IsClosed B := is_closed_nonseparating_families hC hcone m
  let shift : (ι → ℂ) × (Fin m → ℂ) → Fin m → ι → ℂ := fun q j i => -(q.2 j * q.1 i)
  have hshift : Continuous shift := by
    refine continuous_pi fun j => continuous_pi fun i => ?_
    exact (((continuous_apply j).comp continuous_snd).mul
      ((continuous_apply i).comp continuous_fst)).neg
  set T : Set (((ι → ℂ) × (Fin m → ι → ℂ)) × (Fin m → ℂ)) :=
    {p | p.1.2 + shift (p.1.1, p.2) ∈ B}
  have hTClosed : IsClosed T := hBc.preimage ((continuous_snd.comp continuous_fst).add
    (hshift.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ι → ℂ) (Fin.last m)
  have hE : MeasurePreserving E volume
      ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ι → ℂ) (Fin.last m)
  have hAeSection : ∀ᵐ x ∂((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))),
      separatesConeOrigin C (E.symm x) :=
    (MeasurePreserving.symm E hE).quasiMeasurePreserving.ae hae
  have hProdNull : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))).prod
      (volume : Measure (Fin m → ℂ)) T = 0 := by
    rw [Measure.measure_prod_null hTClosed.measurableSet]
    filter_upwards [hAeSection] with x hx
    obtain ⟨r, c'⟩ := x
    set extendedCoord := E.symm (r, c')
    have hlast : extendedCoord (Fin.last m) = r := by
      simp [extendedCoord, E, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hcast : ∀ k, extendedCoord (Fin.castSucc k) = c' k := by
      intro k
      simp [extendedCoord, E, MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨e, f, hPolynomialNeZero, hfh, hfv⟩ := hExistsPoly3 extendedCoord
    refine measure_mono_null (fun β hβ => ?_) (volume_homogeneous_slice_eq_zero hPolynomialNeZero hfh)
    simp only [Set.mem_preimage, T, B, Set.mem_ofPred_eq, separatesConeOrigin] at hβ
    push Not at hβ
    obtain ⟨v, hvChart, hvNe2, hvProp2⟩ := hβ
    set s := ∑ i, r i * v i
    have hsum : ∀ j, ∑ i, c' j i * v i = β j * s := by
      intro j
      rw [← sub_eq_zero, ← hvNe2 j, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, shift]
      ring
    by_cases hs : s = 0
    · exfalso
      refine hvProp2 (hx v hvChart fun j => ?_)
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [hlast]; exact hs
      · rw [hcast, hsum, hs, mul_zero]
    · have hw := hcone v hvChart s⁻¹
      have himage :
          (fun j => ∑ i, extendedCoord j i * (s⁻¹ • v) i) = (Fin.snoc β 1 : Fin (m + 1) → ℂ) := by
        have hSumInvSmul : ∀ y : ι → ℂ, ∑ i, y i * (s⁻¹ • v) i = s⁻¹ * ∑ i, y i * v i := by
          intro y
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [hSumInvSmul, hlast, Fin.snoc_last]
          exact inv_mul_cancel₀ hs
        · rw [hSumInvSmul, hcast, hsum, Fin.snoc_castSucc]
          field_simp
      have := hfv _ hw
      rw [himage] at this
      exact this
  set T' : Set (((ι → ℂ) × (Fin m → ℂ)) × (Fin m → ι → ℂ)) := {q | q.2 + shift q.1 ∈ B}
  have hTPrimeClosed : IsClosed T' := hBc.preimage (continuous_snd.add (hshift.comp continuous_fst))
  have hA : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((ι → ℂ) × (Fin m → ι → ℂ)) × (Fin m → ℂ) ≃ᵐ (ι → ℂ) × (Fin m → ι → ℂ) × (Fin m → ℂ))
      (((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))).prod volume)
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ι → ℂ)).prod volume)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hA' : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((ι → ℂ) × (Fin m → ℂ)) × (Fin m → ι → ℂ) ≃ᵐ (ι → ℂ) × (Fin m → ℂ) × (Fin m → ι → ℂ))
      (((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))).prod volume)
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ℂ)).prod volume)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hS : MeasurePreserving (Prod.map id Prod.swap :
      (ι → ℂ) × (Fin m → ι → ℂ) × (Fin m → ℂ) → (ι → ℂ) × (Fin m → ℂ) × (Fin m → ι → ℂ))
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ι → ℂ)).prod volume))
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ℂ)).prod volume)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have hφ := (MeasurePreserving.symm _ hA').comp (hS.comp hA)
  have hpre : (⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ ⇑MeasurableEquiv.prodAssoc)
      ⁻¹' T' = T := by
    ext ⟨⟨r, c'⟩, β⟩
    rfl
  have hShiftProdNull : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))).prod
      (volume : Measure (Fin m → ι → ℂ)) T' = 0 := by
    rw [← hφ.measure_preimage hTPrimeClosed.measurableSet.nullMeasurableSet, hpre, hProdNull]
  have hAeSectionNull := Measure.measure_ae_null_of_prod_null hShiftProdNull
  have hB0 : ∀ᵐ x ∂((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))),
      volume B = 0 := by
    filter_upwards [hAeSectionNull] with x hx
    have hx' : volume ((fun c' => c' + shift x) ⁻¹' B) = 0 := hx
    rwa [measure_preimage_add_right] at hx'
  have hProdMeasureNeZero : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure ((ι → ℂ) × (Fin m → ℂ)) => μ Set.univ) h0
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [← Set.univ_prod_univ, Measure.prod_prod] at h1
    exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr (NeZero.ne _))
      (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)) h1
  have : (ae ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ)))).NeBot :=
    ae_neBot.mpr hProdMeasureNeZero
  obtain ⟨_, hB⟩ := hB0.exists
  rw [ae_iff]
  exact hB

private lemma ae_separates_cone_of_card [Fintype ι] (C : Set (ι → ℂ)) :
    ∀ᵐ c : Fin (Fintype.card ι) → ι → ℂ, separatesConeOrigin C c := by
  filter_upwards [ae_square_linear_system_injective] with c hc v _ hWitness using hc v hWitness

private lemma presentation_dim_le_card [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : PrimitiveElementPresentation ι d} (hP : P.IsPrime)
    (hpres : 𝒢.IsGenericProjection P h) : d ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  set e := Fintype.equivFin ι
  refine dependent_of_card_gt_coord_count hP (fun k => X (e.symm k)) (fun i => ?_) hlt
    (fun j => Ideal.Quotient.mk P (𝒢.coord j)) ?_
  · refine ⟨Polynomial.X - Polynomial.C (X (e i)), Polynomial.monic_X_sub_C _, fun x _ => ?_⟩
    simp [nestedEval]
  · rw [algebraicIndependent_iff]
    intro R hR
    by_contra hMaxNonneg5
    apply hpres.2.2.2.1 R hMaxNonneg5
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hCompAeval2 := comp_aeval_apply (f := 𝒢.coord) (Ideal.Quotient.mkₐ ℂ P) R
    simp only [Ideal.Quotient.mkₐ_eq_mk] at hCompAeval2
    rw [hCompAeval2]
    exact hR

public theorem ae_linear_forms_separate_leading_cone : GenericProjectionAvoidsCone := by
  intro ι _ P h d 𝒢 hP hpres
  have hC := is_closed_leading_cone P
  have hcone : ∀ v ∈ leadingFormCone P, ∀ t : ℂ, t • v ∈ leadingFormCone P :=
    fun v hWitness t => smul_mem_leading_cone hWitness t
  have hdn := presentation_dim_le_card hP hpres
  have key : ∀ k, k ≤ Fintype.card ι - d →
      ∀ᵐ c : Fin (Fintype.card ι - k) → ι → ℂ, separatesConeOrigin (leadingFormCone P) c := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact ae_separates_cone_of_card _
    | succ k ih =>
      intro hk
      have h1 : Fintype.card ι - k = (Fintype.card ι - (k + 1)) + 1 := by omega
      have h2 := ih (by omega)
      rw [h1] at h2
      exact ae_separates_cone_of_succ hC hcone
        (fun c => exists_homogeneous_cone_relation hP hpres (by omega) c) h2
  have h3 := key (Fintype.card ι - d) le_rfl
  rw [show Fintype.card ι - (Fintype.card ι - d) = d by omega] at h3
  exact h3

end ArithmeticCore.AbelianHeights2
