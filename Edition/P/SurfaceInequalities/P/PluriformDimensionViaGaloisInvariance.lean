/- Reading edition
Shows Galois orbits span, writes functions as tensor-style combinations, and proves the
frame filtration is Galois invariant to deduce the pluriform dimension reduction.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace pluriform_dimension_reduction_proof

theorem is_galois_over_number_field (F : Type) [Field F] [NumberField F] [Algebra F Qbar] : IsGalois F Qbar := by
  have : IsScalarTower ℚ F Qbar := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ Qbar), eq_ratCast (algebraMap ℚ F), map_ratCast]
  have : Algebra.IsAlgebraic F Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qbar := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois F Qbar

theorem span_galois_orbit_eq_top (F : Type) [Field F] [NumberField F] [Algebra F Qbar] {n : ℕ} (c : Fin n → Qbar)
    (hc : LinearIndependent F c) :
    Submodule.span Qbar (Set.range fun γ : Qbar ≃ₐ[F] Qbar => fun j => γ (c j)) = ⊤ := by
  classical
  have := is_galois_over_number_field F
  by_contra hT
  obtain ⟨f, hfNeZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hT)
  set Rel : Set (Fin n → Qbar) :=
    {b | b ≠ 0 ∧ ∀ γ : Qbar ≃ₐ[F] Qbar, ∑ j, b j * γ (c j) = 0} with hHeightEstimates
  have hex : ∃ k, ∃ b ∈ Rel, (Finset.univ.filter fun j => b j ≠ 0).card = k := by
    refine ⟨_, fun j => f (fun i => if j = i then 1 else 0), ⟨?_, fun γ => ?_⟩, rfl⟩
    · intro h
      apply hfNeZero
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · have h := hf (Submodule.subset_span ⟨γ, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h
      simpa [smul_eq_mul, mul_comm] using h
  let minCard := Nat.find hex
  obtain ⟨b, hb, hbCard⟩ := Nat.find_spec hex
  have hMinSupport : ∀ b' ∈ Rel, minCard ≤ (Finset.univ.filter fun j => b' j ≠ 0).card :=
    fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  obtain ⟨i0, hbi0Ne⟩ := Function.ne_iff.1 hb.1
  have hbi0NeZero : b i0 ≠ 0 := hbi0Ne
  set bNorm : Fin n → Qbar := fun j => (b i0)⁻¹ * b j with hb1
  have hCoeffOne3 : bNorm i0 = 1 := inv_mul_cancel₀ hbi0NeZero
  have hbNormZero : ∀ j, b j = 0 → bNorm j = 0 := fun j h => by simp [hb1, h]
  have hConjSum : ∀ γ : Qbar ≃ₐ[F] Qbar, ∑ j, bNorm j * γ (c j) = 0 := fun γ => by
    simp only [hb1, mul_assoc, ← Finset.mul_sum, hb.2 γ, mul_zero]
  have hfix : ∀ (δ : Qbar ≃ₐ[F] Qbar) j, δ (bNorm j) = bNorm j := by
    intro δ
    by_contra hNonzero
    push Not at hNonzero
    set bDiff : Fin n → Qbar := fun j => bNorm j - δ (bNorm j) with hb2
    have hCoeffNeZero4 : bDiff ≠ 0 := by
      obtain ⟨j, hj⟩ := hNonzero
      exact Function.ne_iff.2 ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
    have hConjSumAux : ∀ γ : Qbar ≃ₐ[F] Qbar, ∑ j, bDiff j * γ (c j) = 0 := by
      intro γ
      have h1 := hConjSum γ
      have h2 := congrArg δ (hConjSum (γ.trans δ.symm))
      simp only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply] at h2
      simp only [hb2, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hlt : (Finset.univ.filter fun j => bDiff j ≠ 0).card < minCard := by
      show _ < Nat.find hex
      rw [← hbCard]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i0, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hj h
        apply hj
        simp [hb2, hbNormZero j h]
      · simp [hbi0NeZero]
      · simp [hb2, hCoeffOne3]
    exact absurd (hMinSupport bDiff ⟨hCoeffNeZero4, hConjSumAux⟩) (not_le.2 hlt)
  have hmem : ∀ j, ∃ a : F, algebraMap F Qbar a = bNorm j := fun j => by
    have : bNorm j ∈ (⊥ : IntermediateField F Qbar) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 (fun δ => hfix δ j)
    exact IntermediateField.mem_bot.1 this
  choose a ha using hmem
  have hsum : ∑ j, a j • c j = 0 := by
    have := hConjSum AlgEquiv.refl
    simpa [Algebra.smul_def, ha] using this
  have h0 := ha i0
  rw [Fintype.linearIndependent_iff.1 hc a hsum i0, map_zero, hCoeffOne3] at h0
  exact zero_ne_one h0

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F Qbar] [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F Qbar K]

theorem exists_finsupp_tensor_repr [NumberField F] (hadj : adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤) (f : K) :
    ∃ a : Qbar →₀ K₀, f = a.sum fun c k => algebraMap Qbar K c * algebraMap K₀ K k := by
  have := is_galois_over_number_field F
  have halg : ∀ x ∈ Set.range (algebraMap Qbar K), IsAlgebraic K₀ x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsAlgebraic F c := Algebra.IsAlgebraic.isAlgebraic c
    exact (hc.algHom (IsScalarTower.toAlgHom F Qbar K)).tower_top K₀
  have htop : IntermediateField.adjoin K₀ (Set.range (algebraMap Qbar K)) = ⊤ := by
    set L := IntermediateField.adjoin K₀ (Set.range (algebraMap Qbar K)) with hL
    let L' : IntermediateField Qbar K := L.toSubfield.toIntermediateField fun c =>
      IntermediateField.subset_adjoin K₀ _ ⟨c, rfl⟩
    have hle : adjoin Qbar (Set.range (algebraMap K₀ K)) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact L.algebraMap_mem k
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ L' := hle (hadj ▸ IntermediateField.mem_top)
    exact hx
  have hf : f ∈ Algebra.adjoin K₀ (Set.range (algebraMap Qbar K)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, htop]
    simp
  have hClosureRange : (Submonoid.closure (Set.range (algebraMap Qbar K)) : Set K) =
      Set.range (algebraMap Qbar K) := by
    refine le_antisymm ?_ Submonoid.subset_closure
    intro x hx
    have := (Submonoid.closure_le (S := (algebraMap Qbar K).rangeS.toSubmonoid)).2
      (fun y hy => hy) hx
    exact this
  have hf' : f ∈ Submodule.span K₀ (Set.range (algebraMap Qbar K)) := by
    have := (Subalgebra.mem_toSubmodule _).2 hf
    rwa [Algebra.adjoin_eq_span, hClosureRange] at this
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  refine ⟨a, ?_⟩
  rw [← ha]
  simp only [Finsupp.sum, Algebra.smul_def, mul_comm]

theorem exists_linIndep_tensor_repr [NumberField F] (hadj : adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤)
    (f : K) :
    ∃ (m : ℕ) (b : Fin m → Qbar) (k : Fin m → K₀), LinearIndependent F b ∧
      f = ∑ l, algebraMap Qbar K (b l) * algebraMap K₀ K (k l) := by
  obtain ⟨a, rfl⟩ := exists_finsupp_tensor_repr (F := F) hadj f
  set C := Submodule.span F (a.support : Set Qbar)
  have : FiniteDimensional F C := FiniteDimensional.span_finset F a.support
  let basisC := Module.finBasis F C
  have hmem : ∀ c : a.support, (c : Qbar) ∈ C := fun c => Submodule.subset_span c.2
  let r : a.support → Fin (Module.finrank F C) → F := fun c => basisC.repr ⟨c, hmem c⟩
  refine ⟨_, fun l => (basisC l : Qbar), fun l => ∑ c : a.support, r c l • a c, ?_, ?_⟩
  · exact basisC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  · have hc : ∀ c : a.support,
        (c : Qbar) = ∑ l, algebraMap F Qbar (r c l) * (basisC l : Qbar) := by
      intro c
      have := congrArg Subtype.val (basisC.sum_repr ⟨c, hmem c⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
    simp only [hc]
    simp only [map_sum, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end pluriform_dimension_reduction_proof

namespace pluriform_dimension_reduction_proof

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F Qbar] [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F Qbar K]

theorem frameDeriv_commutes_with_galois (hadj : adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame Qbar K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : Qbar ≃+* Qbar)
    (hCompat80 : ∀ c, σ (algebraMap Qbar K c) = algebraMap Qbar K (γ c))
    (hFixBase4 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (x : K) :
    X.D (σ x) = σ (X.D x) := by
  let S : Subfield K :=
    { carrier := {x | X.D (σ x) = σ (X.D x)}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
        simp only [smul_eq_mul, map_add, map_mul]
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp only [map_neg, hx]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
        simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  let E : IntermediateField Qbar K := S.toIntermediateField fun c => by
    show X.D (σ _) = σ (X.D _)
    rw [hCompat80, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  have hle : adjoin Qbar (Set.range (algebraMap K₀ K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show X.D (σ _) = σ (X.D _)
    rw [hFixBase4, hD, hFixBase4]
  have hx : x ∈ E := hle (hadj ▸ IntermediateField.mem_top)
  exact hx

theorem place_ext_of_ring_eq {P Q : Place5 Qbar K} (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem invariant (hL : FunctionFieldInputs) [IsCurveFunctionField Qbar K]
    (hadj : adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame Qbar K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : Qbar ≃+* Qbar)
    (hCompat80 : ∀ c, σ (algebraMap Qbar K c) = algebraMap Qbar K (γ c))
    (hFixBase4 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (w : ℕ) (f : K)
    (hf : f ∈ X.R w 0) : σ f ∈ X.R w 0 := by
  have hcomm := frameDeriv_commutes_with_galois hadj X d hD σ γ hCompat80 hFixBase4
  let φ : SemilinearFieldIso Qbar K K := ⟨σ, γ, hCompat80⟩
  let ψ : SemilinearFieldIso Qbar K K := ⟨σ.symm, γ.symm, fun c => by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, hCompat80, RingEquiv.apply_symm_apply]⟩
  have hRestrictRoundTrip : ∀ Q : Place5 Qbar K, (Q.mapPlace ψ).mapPlace φ = Q := fun Q => by
    apply place_ext_of_ring_eq
    ext x
    simp [Place5.mapPlace, ValuationSubring.mem_comap, φ, ψ]
  have hK : ∀ P : Place5 Qbar K, X.K (P.mapPlace φ) = X.K P := by
    intro P
    obtain ⟨z, hz⟩ := hL.valNeZero Qbar K P
    have h1 := (hL.inertiaBase Qbar K K φ P z).1
    have h2 := (hL.inertiaBase Qbar K K φ P (X.D z)).1
    rw [hL.valSub2 Qbar K X P z hz, hL.valSub2 Qbar K X (P.mapPlace φ) (σ z) (h1.trans hz)]
    rw [hcomm]
    exact congrArg Neg.neg h2
  have e : X.R w 0 = riemannRochSpace2 Qbar ((w : ℤ) • X.K + 0) := rfl
  rw [e, hL.spaceMono Qbar K] at hf ⊢
  intro Q
  obtain ⟨P, rfl⟩ : ∃ P : Place5 Qbar K, P.mapPlace φ = Q := ⟨_, hRestrictRoundTrip Q⟩
  have hP := hf P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    smul_eq_mul, hK] at hP ⊢
  unfold Place5.OrderAtLeast3 at hP ⊢
  have h1 := (hL.inertiaBase Qbar K K φ P f).1
  rcases hP with h | h
  · left
    show σ f = 0
    rw [h, map_zero]
  · right
    exact h.trans_eq h1.symm

end

end pluriform_dimension_reduction_proof

theorem pluriform_dimension_reduction_proof : PluriformDimensionReduction := by
  intro hL hG hStep F K₀ _ _ _ _ hF K _ _ _ _ _ _ _ _ X d hadj hx hD w
  obtain ⟨⟨ρ, hRhoMem, hRhoProp⟩, -, hind⟩ := hG F K₀ hF K X d hadj hx hD
  have hreg : ∀ (w : ℕ) φ, IsRegular3 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 :=
    hStep F K₀ hF K X d hadj hx hD
  have hRSpan : ∀ w : ℕ,
      X.R w 0 = Submodule.span Qbar (algebraMap K₀ K '' {φ | IsRegular3 d w φ}) := by
    intro w
    apply le_antisymm
    · intro f hf
      obtain ⟨m, b, k, hb, rfl⟩ := pluriform_dimension_reduction_proof.exists_linIndep_tensor_repr (F := F) hadj f
      have hk : ∀ l, algebraMap K₀ K (k l) ∈ X.R w 0 := by
        intro l
        let coordMap : (Fin m → Qbar) →ₗ[Qbar] K :=
          ∑ l, (LinearMap.proj l).smulRight (algebraMap K₀ K (k l))
        have hCoordMapApply : ∀ v, coordMap v = ∑ l, algebraMap Qbar K (v l) * algebraMap K₀ K (k l) := by
          intro v
          simp [coordMap, Algebra.smul_def]
        have hle :
            Submodule.span Qbar (Set.range fun γ : Qbar ≃ₐ[F] Qbar => fun j => γ (b j)) ≤
            (X.R w 0).comap coordMap := by
          rw [Submodule.span_le]
          rintro _ ⟨γ, rfl⟩
          show coordMap _ ∈ X.R w 0
          rw [hCoordMapApply]
          have := pluriform_dimension_reduction_proof.invariant hL hadj X d hD (ρ γ) γ.toRingEquiv (fun c => hRhoMem γ c)
            (hRhoProp γ) w _ hf
          simpa [map_sum, map_mul, hRhoMem, hRhoProp] using this
        rw [pluriform_dimension_reduction_proof.span_galois_orbit_eq_top F b hb] at hle
        have := hle (Submodule.mem_top (x := Pi.single l 1))
        simpa [hCoordMapApply, Pi.single_apply] using this
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, (hreg w (k l)).2 (hk l), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hreg w φ).1 hφ
  have hgen : finrank Qbar (X.R 1 0) = genus2 Qbar K := by
    have hDegFact := hL.degreeMul Qbar K X X.K
    have hDegreeAdd := hL.degreeAdd Qbar K X
    have h0 : finrank Qbar (riemannRochSpace2 Qbar (X.K - X.K)) = 1 := by
      rw [sub_self]
      have hle := hL.weightPos Qbar K 0 (by simp [Divisor2.indexWeight])
      have : FiniteDimensional Qbar (riemannRochSpace2 Qbar (0 : Divisor2 Qbar K)) := hL.finiteDim Qbar K 0
      have hpos : 0 < finrank Qbar (riemannRochSpace2 Qbar (0 : Divisor2 Qbar K)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨1, (hL.spaceMono Qbar K 0 1).2 fun P => Or.inr ?_⟩, ?_⟩
        · have := hL.valZero Qbar K P 1 one_ne_zero
          rw [map_one] at this
          simp [this]
        · intro h
          exact one_ne_zero (congrArg Subtype.val h)
      simp [Divisor2.indexWeight] at hle
      omega
    have hX : X.R 1 0 = riemannRochSpace2 Qbar X.K := by simp [Frame.R]
    rw [hX]
    rw [h0] at hDegFact
    omega
  refine ⟨hRSpan w, hgen, fun hw hg => ?_⟩
  set g := genus2 Qbar K with hgDef
  let ιF : K₀ →ₗ[F] K := (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  let S : Submodule F K₀ := ((X.R w 0).restrictScalars F).comap ιF
  have hS : ∀ φ, φ ∈ S ↔ IsRegular3 d w φ := fun φ => (hreg w φ).symm
  have : FiniteDimensional Qbar (X.R w 0) := hL.finiteDim Qbar K _
  have hFinrankR : finrank Qbar (X.R w 0) = dim g w := by
    have e : X.R w 0 = riemannRochSpace2 Qbar ((w : ℤ) • X.K + 0) := rfl
    have hDegCanonical : ((w : ℤ) • X.K + 0).indexWeight = w * (2 * g - 2) := by
      rw [add_zero, ← hL.degreeAdd Qbar K X]
      simp only [Divisor2.indexWeight]
      rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]
    have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
    have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have := hL.weightData Qbar K ((w : ℤ) • X.K + 0) (by
      rw [hDegCanonical]
      nlinarith [mul_le_mul_of_nonneg_right hw' (show (0 : ℤ) ≤ 2 * g - 2 by linarith)])
    rw [hDegCanonical] at this
    rw [e]
    show finrank Qbar (riemannRochSpace2 Qbar _) = (2 * w - 1) * (g - 1)
    zify [show 1 ≤ 2 * w by omega, show 1 ≤ g by omega]
    rw [this]
    ring
  have hbound : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → (∀ i, e i ∈ S) →
      N ≤ finrank Qbar (X.R w 0) := by
    intro N e he hS'
    have hi := hind N e he
    let v : Fin N → X.R w 0 := fun i => ⟨algebraMap K₀ K (e i), hS' i⟩
    have hcomp : algebraMap K₀ K ∘ e = (X.R w 0).subtype ∘ v := rfl
    rw [hcomp] at hi
    have hLinIndep : LinearIndependent Qbar v := LinearIndependent.of_comp _ hi
    simpa using hLinIndep.fintype_card_le_finrank
  have hfin : FiniteDimensional F S := by
    let basisS := Basis.ofVectorSpace F S
    have : Finite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let em := Infinite.natEmbedding (Basis.ofVectorSpaceIndex F S)
      let e : Fin (finrank Qbar (X.R w 0) + 1) → K₀ := fun j => (basisS (em j) : K₀)
      have he : LinearIndependent F e :=
        (basisS.linearIndependent.comp _ (em.injective.comp Fin.val_injective)).map' S.subtype
          (Submodule.ker_subtype S)
      have := hbound _ e he (fun j => (basisS (em j)).2)
      omega
    exact Module.Finite.of_basis basisS
  let basisC := Module.finBasis F S
  let e0 : Fin (finrank F S) → K₀ := fun i => (basisC i : K₀)
  have he0 : LinearIndependent F e0 := basisC.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hSpanE : Submodule.span F (Set.range e0) = S := by
    have : Set.range e0 = S.subtype '' Set.range basisC := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, basisC.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hFinrankLe : finrank F S ≤ finrank Qbar (X.R w 0) := hbound _ e0 he0 (fun i => (basisC i).2)
  have hFinrankGe : finrank Qbar (X.R w 0) ≤ finrank F S := by
    have : FiniteDimensional Qbar (Submodule.span Qbar (Set.range (algebraMap K₀ K ∘ e0))) :=
      FiniteDimensional.span_of_finite Qbar (Set.finite_range _)
    have hsub : X.R w 0 ≤ Submodule.span Qbar (Set.range (algebraMap K₀ K ∘ e0)) := by
      rw [hRSpan w, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      have hPhiMem : φ ∈ Submodule.span F (Set.range e0) := by rw [hSpanE]; exact (hS φ).2 hφ
      have hm : ιF φ ∈ (Submodule.span F (Set.range e0)).map ιF :=
        Submodule.mem_map_of_mem hPhiMem
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact Submodule.span_le_restrictScalars F Qbar _ hm
    calc finrank Qbar (X.R w 0)
        ≤ finrank Qbar (Submodule.span Qbar (Set.range (algebraMap K₀ K ∘ e0))) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin (finrank F S)) := finrank_range_le_card _
      _ = finrank F S := Fintype.card_fin _
  have hN : finrank F S = dim g w := by rw [← hFinrankR]; omega
  have hsurj : Function.Surjective (Fin.cast hN.symm) := fun i => ⟨Fin.cast hN i, by simp⟩
  refine ⟨e0 ∘ Fin.cast hN.symm, he0.comp _ (Fin.cast_injective _), fun φ => ?_⟩
  rw [hsurj.range_comp, hSpanE, hS]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
