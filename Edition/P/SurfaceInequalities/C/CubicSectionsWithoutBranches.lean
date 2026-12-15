/- Reading edition
Shows the endpoint cut weight vanishes for an empty set, that configurations without
branches are balanced, and that bounded cubic sections with nonzero reductions exist at
every point.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical

namespace freeSplitConfigExists

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem drop_eq_zero_of_eq_on {V : Type} [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) (W : Submodule Ω V)
    (h : ∀ v ∈ W, ν' v = ν v) : drop ν ν' W = 0 := by
  have hb : ∀ j, base_proof W j ∈ W := fun j => by
    unfold base_proof
    split_ifs
    · exact (Module.finBasis Ω W j).2
    · exact W.zero_mem
  have hWitness : determinantNorm Ω ν (base_proof W) = determinantNorm Ω ν' (base_proof W) := by
    unfold determinantNorm
    congr 1
    funext g
    refine Finset.prod_congr rfl fun i _ => (h _ ?_).symm
    exact W.sum_mem fun j _ => W.smul_mem _ (hb j)
  rw [drop, hWitness, sub_self]

theorem functional_le_one_of_height_le_one (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {ρ r : ℕ} (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω)
    (hSpan : Submodule.span Ω (Set.range η) = X.R 2 0) (hOrthonormal3 : IsOrthonormal2 b (gaussSupNorm X 2 b) η)
    (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) {q : F} (hq : q ∈ X.R 2 0) (hNormLe54 : gaussSupNorm X 2 b q ≤ 1) (a : Fin r) :
    b (ξ a q) ≤ 1 := by
  rw [← hSpan, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  rw [hOrthonormal3 c] at hNormLe54
  rw [map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' ((Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ j)).trans hNormLe54) (hξ a j)

omit [Algebra L Ω] in
theorem endpointCutWeight_empty_eq_zero {S : NodalConfiguration L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : GaussianRayAgreement Ω F S) {ρ r : ℕ}
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hSpan : Submodule.span Ω (Set.range η) = X.R 2 0)
    (hOrthonormal3 : IsOrthonormal2 b (gaussSupNorm X 2 b) η) (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) : localDropBound X b M ∅ ξ = 0 := by
  have hmem : ∀ j, η j ∈ splitQuadraticSections X b M ∅ := fun j => by
    refine ⟨hSpan ▸ Submodule.subset_span ⟨j, rfl⟩, ?_, by simp⟩
    have := hOrthonormal3 (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [this]
    refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp
  have hle : ∀ v ∈ X.R 2 0, ∀ a, b (ξ a v) ≤ spanGauge b (splitQuadraticSections X b M ∅) v := by
    intro v hWitness a
    have hNonzero : {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ splitQuadraticSections X b M ∅) ∧
        (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}.Nonempty := by
      have hv' := hWitness
      rw [← hSpan, Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, hc⟩ := hv'
      exact ⟨Finset.univ.sup fun i => b (c i), ρ, c, η, hmem,
        fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), hc.symm⟩
    refine le_csInf hNonzero ?_
    rintro s ⟨n, c, q, hq, hc, rfl⟩
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul' (hc i) (functional_le_one_of_height_le_one X b η ξ hSpan hOrthonormal3 hξ (hq i).1 (hq i).2.1 a)
  unfold localDropBound
  rw [drop_eq_zero_of_eq_on _ _ _ fun v hWitness => ?_]
  · simp
  · simp only [Pi.sup_apply]
    exact sup_eq_left.2 (Finset.sup_le fun a _ => hle v hWitness a)


theorem balanced_of_no_branches (k : GaloisBasis) [IsCurveFunctionField Ω F] {t : Ω} (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) (X : Frame Ω F)
    (b : NormalizedPlace L t) {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsAdaptedModel X b.1 M) (hn : S.nodeSupport2 = ∅) : S.IsStableDegreeData := by
  have hIdFix : ∀ β, S.other4 β = β := fun β => by
    by_contra h
    have : β ∈ S.nodeSupport2 := by
      unfold NodalConfiguration.nodeSupport2
      exact (Set.Finite.mem_toFinset _).2 h
    simp [hn] at this
  have hconn := k.conn L Ω F t ht hg X b S M hM
  have hDegree := k.model.degree L Ω F t ht X b S M hM.pre
  have hEq91 : ∀ i j : S.ι, i = j := fun i j => by
    have := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hIdFix]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := this ▸ Set.mem_univ j
    exact (Set.mem_singleton_iff.1 hj).symm
  refine ⟨fun i => ?_, fun β hβ => by simp [hn] at hβ⟩
  have hsum : ∑ j, S.d j = S.d i := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (hEq91 j i) hj]
  have : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
  refine ⟨by omega, fun h => by omega⟩


theorem val_pow2 (hC : FunctionFieldInputs) [IsCurveFunctionField Ω F] (P : Place5 Ω F) {a : F} (ha : P.OrderAtLeast3 0 a) (n : ℕ) :
    P.OrderAtLeast3 0 (a ^ n) ∧ P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using P.ordGe_zero_algebraMap hC.valZero (1 : Ω), ?_⟩
    simpa using P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul (1 : Ω)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨by simpa using P.bounded_mul67 hC.existence3 ih.1 ha, ?_⟩
    rw [P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul ih.1 ha, ih.2]

theorem val_neg5 (hC : FunctionFieldInputs) [IsCurveFunctionField Ω F] (P : Place5 Ω F) {a : F} (ha : P.OrderAtLeast3 0 a) :
    P.val (-a) = -P.val a := by
  apply P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
  have h := P.bounded_neg7 hC.existence3 (P.sub_val_upperTail hC.valMul ha)
  rw [map_neg]
  convert h using 1
  ring


theorem exists_cubic_section_unit_value (k : GaloisBasis) [IsCurveFunctionField Ω F] {t : Ω} (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) (X : Frame Ω F)
    (b : NormalizedPlace L t) {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsAdaptedModel X b.1 M) (hB : S.IsStableDegreeData) (x : Place5 Ω F) :
    ∃ s ∈ X.R 3 0, gaussSupNorm X 3 b.1 s ≤ 1 ∧ x.OrderAtLeast3 0 (s * M.gen X (M.sp x) ^ 3) ∧
      b.1 (x.val (s * M.gen X (M.sp x) ^ 3)) = 1 := by
  have hC := k.saturated_of_lift_base
  obtain ⟨s, hs, hsn, h1⟩ := k.heightData3 L Ω F t ht hg X b S M hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  simp only [Height.localCotangentNorm, Conjugation.differentialCoeff] at h1
  have hJointParam : x.order3 x.uniformizer5 = 1 := x.order_uniformizer hC.valNeZero
  obtain ⟨hD, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 x hJointParam
  have hJointGen : x.order3 (M.gen X (M.sp x)) = X.K x := (k.form.forms2 L Ω F t ht hg X b S M hM).2.1 _ x (Or.inl rfl)
  have hsx : x.OrderAtLeast3 (-(3 * X.K x)) s := by simpa using (hC.spaceMono Ω F _ s).1 hs x
  have hTailS : x.OrderAtLeast3 0 (s / X.D x.uniformizer5 ^ (3 : ℤ)) := by
    by_cases hs0 : s = 0
    · left; simp [hs0]
    right
    rw [x.order_div9 hC.existence3 hs0 (zpow_ne_zero _ hD), x.order_zpow2 hC.existence3 hD]
    have := hsx.resolve_left hs0
    omega
  have hTailGen : x.OrderAtLeast3 0 (M.gen X (M.sp x) * X.D x.uniformizer5) := by
    by_cases hg0 : M.gen X (M.sp x) = 0
    · left; simp [hg0]
    right
    rw [hC.existence3 Ω F x _ _ hg0 hD, hJointGen]
    omega
  have hJointSZero : x.order3 (s / X.D x.uniformizer5 ^ (3 : ℤ)) = 0 := by
    by_cases hf' : s / X.D x.uniformizer5 ^ (3 : ℤ) = 0
    · rw [hf', Place5.valuation_order_zero]
    have hle : 0 ≤ x.order3 (s / X.D x.uniformizer5 ^ (3 : ℤ)) := hTailS.resolve_left hf'
    by_contra hNonzero
    have hpos : 0 < x.order3 (s / X.D x.uniformizer5 ^ (3 : ℤ)) := lt_of_le_of_ne hle (Ne.symm hNonzero)
    simp only [Place5.laurentCoeff, hpos, ↓reduceIte, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  simp only [Place5.laurentCoeff, hJointSZero] at h1
  simp only [sub_zero, Int.toNat_zero, Place5.normalizedTail, hJointSZero, neg_zero, zpow_zero, mul_one] at h1
  have heq : s * M.gen X (M.sp x) ^ 3 =
      s / X.D x.uniformizer5 ^ (3 : ℤ) * (M.gen X (M.sp x) * X.D x.uniformizer5) ^ 3 := by
    field_simp
  have hp := val_pow2 hC x hTailGen 3
  rw [heq]
  refine ⟨by simpa using x.bounded_mul67 hC.existence3 hTailS hp.1, ?_⟩
  rw [x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hTailS hp.1, hp.2, map_mul, map_pow]
  exact h1


theorem exists_cubic_section_nonzero_reduction (k : GaloisBasis) [IsCurveFunctionField Ω F] {t : Ω} (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) (X : Frame Ω F)
    (b : NormalizedPlace L t) {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsAdaptedModel X b.1 M) (hB : S.IsStableDegreeData) (β : S.ComponentPlace) :
    ∃ s ∈ X.R 3 0, gaussSupNorm X 3 b.1 s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0 := by
  have hC := k.saturated_of_lift_base
  obtain ⟨-, hFormsGen, hFormsSp, hFormsRel, -⟩ := k.form.forms2 L Ω F t ht hg X b S M hM
  obtain ⟨x, hx⟩ := hM.exists_gauss_norm_eq_weighted_coeff β
  obtain ⟨s, hs, hsn, hx0, h1⟩ := exists_cubic_section_unit_value k ht hg X b hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  have hCubeCases : s * M.gen X β ^ 3 = s * M.gen X (M.sp x) ^ 3 ∨
      s * M.gen X β ^ 3 = -(s * M.gen X (M.sp x) ^ 3) := by
    rcases hx with hx | hx
    · left; rw [hx]
    · by_cases ho : S.other4 β = β
      · left; rw [hx, ho]
      · right
        have hn : β ∈ S.nodeSupport2 := by
          unfold NodalConfiguration.nodeSupport2
          exact (Set.Finite.mem_toFinset _).2 ho
        rw [hx, (k.model.jetData L Ω F t ht X b S M hM.pre β hn).1]
        ring
  have hsx : ∀ P : Place5 Ω F, P.OrderAtLeast3 (-(3 * X.K P)) s := fun P => by
    simpa using (hC.spaceMono Ω F _ s).1 hs P
  have hWitness : ∀ i, M.differentialNorm X (-1) i (M.gen X β) = 1 → M.v i (s * M.gen X β ^ 3) ≤ 1 := fun i hi => by
    have hD := ((k.model.vertex L Ω F t ht X b S M hM.pre) i).2.2
    have he : s * M.gen X β ^ 3 =
        s / X.D (M.z i) ^ (3 : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ 3 := by
      rw [zpow_neg_one]
      field_simp
    unfold GaussianRayAgreement.differentialNorm at hi
    rw [he, map_mul, map_pow, hi, one_pow, mul_one]
    calc M.v i (s / X.D (M.z i) ^ (3 : ℤ)) = M.differentialNorm X 3 i s := rfl
      _ ≤ gaussSupNorm X 3 b.1 s := by
        rw [hFormsRel 3 (by norm_num) s hs]
        exact Finset.le_sup (f := fun i => M.differentialNorm X 3 i s) (Finset.mem_univ i)
      _ ≤ 1 := hsn
  have hO : s * M.gen X β ^ 3 ∈ M.CoordPolynomial β := by
    refine ⟨fun x' hx' => ?_, hWitness _ (hFormsSp β).1, hWitness _ (hFormsSp β).2.1⟩
    by_cases hg0 : M.gen X β = 0
    · left; simp [hg0]
    have h3 : x'.OrderAtLeast3 (3 * X.K x') (M.gen X β ^ 3) :=
      Or.inr (by rw [x'.order_pow18 hC.existence3 hg0, hFormsGen β x' hx']; push_cast; rfl)
    simpa using x'.bounded_mul67 hC.existence3 (hsx x') h3
  have hEq91 : b.1 (x.val (s * M.gen X β ^ 3)) = 1 := by
    rcases hCubeCases with e | e
    · rw [e]; exact h1
    · rw [e, val_neg5 hC x hx0, Valuation.map_neg]; exact h1
  intro h0
  have hlt := (hM.value β _ hO).2 x hx
  rw [h0, map_zero, sub_zero, hEq91] at hlt
  exact lt_irrefl _ hlt


end freeSplitConfigExists

open freeSplitConfigExists in
theorem cubic_section_existence_holds : freeSplitReduction := by
  intro k _ L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  have hK2 := k.hMoment3 ht
  have hImp : ∀ (b : NormalizedPlace L t) {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}, IsAdaptedModel E.X b.1 M → S.IsStableDegreeData →
      FreeSplitConfiguration E.X b.1 M ∅ :=
    fun b S M hM hB => ⟨hM, Finset.empty_subset _, exists_cubic_section_nonzero_reduction k ht hg E.X b hM hB, by simp⟩
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨S, M, hM, hB, -⟩ := k.stability_of_bounds L Ω F t ht hg C b
    rw [hCX] at hM
    exact ⟨S, M, hImp b hM hB⟩
  · have h1 := (k.nodal L Ω F t ht hg C).2.1
    have h2 := k.heightLower L Ω F t ht hg C 2 (by norm_num) ρ η hE.ind fun i => by
      rw [hCX, ← hE.span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h3 := cofinite_units_of_finset hK2 (Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
    refine cofinite_mono (hK2.both _ _ h1 (hK2.both _ _ h2 h3)) fun b ⟨hG, hOrthonormal3, hI⟩ => ?_
    obtain ⟨S, M, hM, hn, -⟩ := hG
    rw [hCX] at hM
    refine ⟨S, M, hImp b hM (balanced_of_no_branches k ht hg E.X b hM hn), hn, ?_⟩
    have hOrtho : IsOrthonormal2 b.1 (gaussSupNorm E.X 2 b.1) η := by
      simpa [WeightedCopyFamily.ν, hCX] using hOrthonormal3
    rw [endpointCutWeight_empty_eq_zero E.X b.1 M η ξ hE.span hOrtho fun a j => ?_]
    rw [← hE.forms2]
    exact (hI _ (Finset.mem_image.2 ⟨(a, j), Finset.mem_univ _, rfl⟩)).1

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
