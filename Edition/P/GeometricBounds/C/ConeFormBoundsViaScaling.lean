/- Reading edition
Combines system scaling with a derivation basis constructed from nonzero diagonal values
on a transcendence basis to establish the cone form bound.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace cone_form_bound_from_scaling

theorem map_aeval_eq_aeval_comp8 {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem is_point_of_map (Q : System) {A B : Type} [Field A] [Field B] (g : A →+* B)
    (x : Fin Q.N → A) (h : Q.IsPoint2 (g ∘ x)) : Q.IsPoint2 x := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ?_, l, fun h0 => h2 ?_⟩
  · have h3 := h1 i
    rw [← map_aeval_eq_aeval_comp8] at h3
    exact (map_eq_zero g).mp h3
  · rw [← map_aeval_eq_aeval_comp8, h0, map_zero]

theorem sum_smul_derivation_apply8 {K : Type} [Field K] [CharZero K] {m : ℕ} (g : Fin m → K)
    (D : Fin m → Derivation ℚ K K) (z : K) : (∑ i, g i • D i) z = ∑ i, g i * D i z := by
  simp

theorem dual_bound_exists {K : Type} [Field K] [CharZero K] {m : ℕ} (hDE : LogJacobianBounds.DerivationBasisExtensionality)
    (T : Fin m → K) (hT : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T)
    (D : Fin m → Derivation ℚ K K) (c : Fin m → K) (hc : ∀ i, c i ≠ 0)
    (hD : ∀ i j, D i (T j) = if i = j then c i else 0) :
    ∃ b : Basis (Fin m) K (Derivation ℚ K K), ⇑b = D := by
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simp only [sum_smul_derivation_apply8, hD, Derivation.coe_zero, Pi.zero_apply] at h1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hc i)
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, (d (T i) / c i) • D i := by
      have h := hDE K ⊥ K (Fin m) T hT (d - ∑ i, (d (T i) / c i) • D i) (fun z hz => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
        exact Derivation.map_algebraMap _ q) (fun j => by
        rw [Derivation.coe_sub, Pi.sub_apply, sum_smul_derivation_apply8]
        simp only [hD, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [div_mul_cancel₀ _ (hc j), sub_self])
      exact sub_eq_zero.mp h
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_eq_span_variable_pow, Basis.coe_mk hli homogeneous_eq_span_variable_pow⟩

end cone_form_bound_from_scaling

theorem cone_form_bound_from_scaling : ConeFormBoundFromScaling := by
  intro hDLe hDE hSL Q n c j k X R x hL hF hS
  obtain ⟨hPoint4, hSplit7, hc, ⟨p₀, hpZeroSpec, hx₀⟩, hτ⟩ := hS
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hW : 0 < Q.W := hL.weights.1
  obtain ⟨hConePoint, hPowLeYSizeReal, hSplitSpec⟩ := hSL Q X.K R.Ω (algebraMap X.K R.Ω) x R.u hL hPoint4 hu0
  obtain ⟨hSplitLeft, hSplitRight, -⟩ := hSplitSpec hSplit7
  obtain ⟨y, hyStep⟩ : ∃ y, Q.cone2 R x = y := ⟨_, rfl⟩
  have e : Q.scale_transfer_props R.u (algebraMap X.K R.Ω ∘ x) = y := hyStep
  rw [e] at hConePoint hPowLeYSizeReal hSplitLeft hSplitRight
  rw [hyStep]
  set K : IntermediateField ℚ R.Ω := gen y with hK
  have hmem : ∀ p, y p ∈ K := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have hPowMem14 : ∀ p, Q.pow y p ∈ K := by
    intro p
    unfold System.pow
    split_ifs
    · exact pow_mem (hmem p) _
    · exact zero_mem _
  have hCoordEq16 : Q.pow x p₀ = 1 := by
    simp [System.pow, hpZeroSpec, hx₀]
  have hT0 : Q.pow y p₀ = R.u ^ Q.W := by rw [hPowLeYSizeReal p₀, hCoordEq16, map_one, mul_one]
  have hMemW3 : R.u ^ Q.W ∈ K := hT0 ▸ hPowMem14 p₀
  have hDominant2 : ∀ q : X.K, (∃ p, Q.pow x p = q) → algebraMap X.K R.Ω q ∈ K := by
    rintro q ⟨p, rfl⟩
    have h : algebraMap X.K R.Ω (Q.pow x p) = Q.pow y p / R.u ^ Q.W := by
      rw [hPowLeYSizeReal p]
      field_simp
    rw [h]
    exact div_mem (hPowMem14 p) hMemW3
  obtain ⟨x', hx'⟩ : ∃ x' : Fin Q.N → K, ∀ p, (x' p : R.Ω) = y p :=
    ⟨fun p => ⟨y p, hmem p⟩, fun _ => rfl⟩
  have hxPrimeEq : (algebraMap K R.Ω ∘ x') = y := funext hx'
  obtain ⟨T, hTZero2, hTs⟩ : ∃ T : Fin (n + 1) → K, (T 0 : R.Ω) = R.u ^ Q.W ∧
      ∀ l, (T l.succ : R.Ω) = algebraMap X.K R.Ω (X.τ l) :=
    ⟨Fin.cons ⟨_, hMemW3⟩ (fun l => ⟨_, hDominant2 _ (hτ l)⟩), rfl, fun _ => rfl⟩
  have hi1 : AlgebraicIndependent X.K (fun _ : Unit => R.u ^ Q.W) :=
    algebraicIndependent_unique_type_iff.mpr (R.free.pow hW)
  have hDivUpper := X.basis.1.sumElim_comp hi1
  let ε : Fin (n + 1) → Unit ⊕ Fin n := Fin.cons (Sum.inl ()) Sum.inr
  have hε : Function.Injective ε := by
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all [ε]
  have hTIndep2 : AlgebraicIndependent ℚ T := by
    apply AlgebraicIndependent.of_comp (IntermediateField.val K)
    have h3 := hDivUpper.comp ε hε
    convert h3 using 1
    funext a
    cases a using Fin.cases
    · simp [ε, hTZero2]
    · simp [ε, hTs]
  have halg : ∀ (z : K) (q : X.K), (z : R.Ω) = algebraMap X.K R.Ω q →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z q hzEq2
    by_contra hStepError
    have h1 := (hTIndep2.option_iff_transcendental z).mpr hStepError
    have h2 := h1.comp (Option.map Fin.succ) (Option.map_injective (Fin.succ_injective _))
    have h3 := h2.map' (f := IntermediateField.val K) Subtype.val_injective
    have h4 : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim q X.τ) := by
      apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ X.K R.Ω)
      convert h3 using 1
      funext o
      cases o <;> simp [hzEq2, hTs]
    exact ((X.basis.1.option_iff_transcendental q).mp h4) (X.basis.isAlgebraic.isAlgebraic q)
  have hAlgebraic15 : ∀ p, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) (x' p) := by
    intro p
    obtain ⟨-, hneg, -, -⟩ := hL.point X.K x hPoint4
    by_cases hwp : 0 < Q.wt p
    · have hdvd := hL.weights.2.1 p hwp.ne'
      have hle : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) hdvd
      have hm : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      apply IsAlgebraic.of_pow hm
      have hq := hDominant2 (Q.pow x p) ⟨p, rfl⟩
      have hsplit : x' p ^ (Q.W / (Q.wt p).toNat) = T 0 * ⟨_, hq⟩ := by
        apply Subtype.ext
        have h := hPowLeYSizeReal p
        simp only [System.pow, hwp, ite_true] at h
        simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, hx', hTZero2]
        rw [h]
        simp [System.pow, hwp]
      rw [hsplit]
      refine IsAlgebraic.mul ?_ (halg _ _ rfl)
      exact isAlgebraic_algebraMap (⟨T 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range T))
    · rcases hneg p (not_lt.mp hwp) with h0 | ⟨hw0, h1⟩
      · refine halg _ 0 ?_
        rw [hx', ← hyStep]
        simp [System.cone2, System.scale_transfer_props, h0]
      · refine halg _ 1 ?_
        rw [hx', ← hyStep]
        simp [System.cone2, System.scale_transfer_props, h1, hw0]
  have hgen : gen x' = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
  have hKAlgebraic : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have hle : gen x' ≤
        (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T)) K).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact IntermediateField.isAlgebraic_adjoin_iff.mpr (hAlgebraic15 p)
    rw [hgen] at hle
    exact ⟨fun z => mem_algebraicClosure_iff.mp
      ((IntermediateField.mem_restrictScalars ℚ).mp (hle (IntermediateField.mem_top)))⟩
  have hT : IsTranscendenceBasis ℚ T := hTIndep2.isTranscendenceBasis_iff_isAlgebraic.mpr hKAlgebraic
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ K) :=
    Algebra.IsIntegral.of_finite ℚ _
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT
  obtain ⟨D, -, hDual⟩ := hDLe K ⊥ (Fin (n + 1)) T hT'
  have hEvalBound4 : ((Q.W : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hEntryNe2 : T 0 ≠ 0 := by
    intro h
    apply pow_ne_zero Q.W hu0
    rw [← hTZero2, h, ZeroMemClass.coe_zero]
  let D' : Fin (n + 1) → Derivation ℚ K K :=
    Fin.cons (((Q.W : K) * T 0) • D 0) (fun i => D i.succ)
  let hCompatR2 : Fin (n + 1) → K := Fin.cons ((Q.W : K) * T 0) (fun _ => 1)
  have hDAux3 : ∀ i, hCompatR2 i ≠ 0 := by
    intro i
    cases i using Fin.cases
    · exact mul_ne_zero hEvalBound4 hEntryNe2
    · exact one_ne_zero
  have hD' : ∀ i l, D' i (T l) = if i = l then hCompatR2 i else 0 := by
    intro i l
    cases i using Fin.cases
    · simp only [D', hCompatR2, Fin.cons_zero, Derivation.smul_apply, hDual, smul_eq_mul]
      split_ifs <;> simp
    · simp only [D', hCompatR2, Fin.cons_succ, hDual]
  obtain ⟨b, hb⟩ := cone_form_bound_from_scaling.dual_bound_exists hDE T hT' D' hCompatR2 hDAux3 hD'
  have hrel : ∀ a (z : K), R.D a (z : R.Ω) = ((D' a z : K) : R.Ω) := by
    intro a
    have hbot : ∀ z ∈ (⊥ : IntermediateField ℚ K),
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) z = 0 := by
      intro z hz
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact Derivation.map_algebraMap _ q
    have hStepAux3 : ∀ i,
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) (T i) = 0 := by
      intro i
      rw [Derivation.coe_sub, Pi.sub_apply, sub_eq_zero, Derivation.compAlgebraMap_apply]
      change R.D a (algebraMap K R.Ω (T i)) = algebraMap K R.Ω (D' a (T i))
      rw [hD']
      simp only [IntermediateField.algebraMap_apply]
      cases a using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero =>
          rw [hTZero2, Derivation.leibniz_pow, R.euler.1]
          simp [hCompatR2, hTZero2, nsmul_eq_mul, smul_eq_mul, pow_sub_one_mul hW.ne']
        | succ l1 =>
          have hNonzero : (0 : Fin (n + 1)) ≠ l1.succ := (Fin.succ_ne_zero l1).symm
          rw [hTs, R.euler.2]
          simp [hNonzero]
      | succ hJBound8 =>
        cases i using Fin.cases with
        | zero =>
          rw [hTZero2, Derivation.leibniz_pow, (R.extend _).1]
          simp
        | succ l1 =>
          rw [hTs, (R.extend _).2, X.dual]
          by_cases hjl : hJBound8 = l1 <;> simp [hCompatR2, hjl]
    have h := hDE K ⊥ R.Ω (Fin (n + 1)) T hT' _ hbot hStepAux3
    intro z
    have h2 := congrArg (fun d : Derivation ℚ K R.Ω => d z) h
    simpa [sub_eq_zero] using h2
  have hlv : ∀ v : Fin (n + 1) → K,
      algebraMap K R.Ω (placeVolumeSum (⇑b) v) = placeVolumeSum R.D (fun i => (v i : R.Ω)) := by
    intro v
    unfold placeVolumeSum
    rw [RingHom.map_det, hb]
    congr 1
    ext a i
    simp [hrel]
  have hMapPow4 : ∀ p, algebraMap K R.Ω (Q.pow x' p) = Q.pow y p := by
    intro p
    unfold System.pow
    split_ifs <;> simp [hx']
  have hxPrimePoint : Q.IsPoint2 x' :=
    cone_form_bound_from_scaling.is_point_of_map Q (algebraMap K R.Ω) x' (by rw [hxPrimeEq]; exact hConePoint)
  obtain ⟨f, hfNeZero2, hfLocal⟩ := hF K R.Ω (n + 1) c j k x' b (Nat.succ_pos n) hxPrimePoint hgen
    (by rw [hxPrimeEq]; exact hSplitLeft)
    (by rw [hxPrimeEq, hSplitRight]; exact (Set.encard_image_le _ _).trans hc)
  refine ⟨(f : R.Ω), f.2, (map_ne_zero (algebraMap K R.Ω)).mpr hfNeZero2, fun O hO => ?_⟩
  obtain ⟨v, hunit, hineq⟩ := hfLocal O hO
  refine ⟨fun i => (v i : R.Ω), fun i => (v i).2, fun hG => ?_, fun a ha B hB hBMax p => ?_⟩
  · rw [← hxPrimeEq] at hG
    exact hunit hG
  · have h := hineq a (by rw [hxPrimeEq]; exact ha) B hB (fun p => by rw [hMapPow4 p]; exact hBMax p) p
    have e1 : algebraMap K R.Ω (Q.pow x' p ^ k * f) = Q.pow y p ^ k * (f : R.Ω) := by
      rw [map_mul, map_pow, hMapPow4]
      rfl
    rw [e1, hlv, show n + 1 + 2 = n + 3 from rfl] at h
    exact h

end ArithmeticCore.MilnorWood2.Cone
