/- Reading edition
Proves that a curve meets a hypersurface not containing it in finitely many K-rational
points via maximal ideals, finds bivariate relations from transcendence degree, and
constructs curve parametrizations.
-/

import Mathlib
import P.AdditionalResults.C.CountingToAnalyticArcInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.E.Auxiliary29

open MvPolynomial

noncomputable section

theorem prime_above_section_maximal {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1)
    (q : Ideal (MvPolynomial (Fin n) K)) (hq : q.IsPrime) (hpq : p ≤ q)
    (F : MvPolynomial (Fin n) K) (hF : F ∈ q) (hFNonvanish : F ∉ p) : q.IsMaximal := by
  have := hp
  have := hq
  have : IsDomain (MvPolynomial (Fin n) K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial (Fin n) K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  have hKerLeQ : RingHom.ker (Ideal.Quotient.mk p) ≤ q := by rw [Ideal.mk_ker]; exact hpq
  have hq' : (q.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hKerLeQ
  have hNonzero : q.map (Ideal.Quotient.mk p) ≠ ⊥ := by
    intro h
    have h1 : Ideal.Quotient.mk p F ∈ q.map (Ideal.Quotient.mk p) := Ideal.mem_map_of_mem _ hF
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact hFNonvanish h1
  have := hq'.isMaximal_of_ne_bot hNonzero
  have hc : (q.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = q := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left]
    exact hKerLeQ
  rw [← hc]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

theorem exists_K_point_of_maximal_kernel {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ} (x : Fin n → ℂ)
    (hm : (RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ)).IsMaximal) :
    ∃ y : Fin n → K, x = toC y ∧ ∀ F : MvPolynomial (Fin n) K, aeval x F = 0 ↔ eval y F = 0 := by
  obtain ⟨y, hy⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).1 hm
  have key : ∀ F : MvPolynomial (Fin n) K, aeval x F = 0 ↔ eval y F = 0 := by
    intro F
    have h : F ∈ RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) ↔
        F ∈ vanishingIdeal K {y} := by rw [hy]
    rw [RingHom.mem_ker, mem_vanishingIdeal_singleton_iff] at h
    exact h
  refine ⟨y, ?_, key⟩
  funext j
  have h := (key (X j - C (y j))).2 (by simp)
  have h2 : x j - algebraMap K ℂ (y j) = 0 := by simpa using h
  exact sub_eq_zero.1 h2

end

end ModularUnlikelyIntersections.E.Auxiliary29

namespace ModularUnlikelyIntersections.E

open MvPolynomial

theorem nullstellensatz_points : ShearLeading := by
  intro K _ _ _ n p hp hdim F hF
  have hmax : ∀ x ∈ hypersurfaceSection p F,
      (RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ)).IsMaximal := by
    intro x hx
    exact Auxiliary29.prime_above_section_maximal p hp hdim _ (RingHom.ker_isPrime _)
      (fun G hG => (RingHom.mem_ker).2 (hx.1 G hG)) F ((RingHom.mem_ker).2 hx.2) hF
  have hExistsPreimage : ∀ x ∈ hypersurfaceSection p F, ∃ y ∈ zeroLocus2 p, x = toC y := by
    intro x hx
    obtain ⟨y, hxy, hy⟩ := Auxiliary29.exists_K_point_of_maximal_kernel (K := K) x (hmax x hx)
    exact ⟨y, fun G hG => (hy G).1 (hx.1 G hG), hxy⟩
  refine ⟨?_, hExistsPreimage⟩
  refine Set.Finite.of_injOn
    (f := fun x => RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ))
    (t := (p ⊔ Ideal.span {F}).minimalPrimes) ?_ ?_
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  · intro x hx
    have hle : p ⊔ Ideal.span {F} ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) :=
      sup_le (fun G hG => (RingHom.mem_ker).2 (hx.1 G hG))
        (Ideal.span_le.2 (by
          intro G hG
          rw [Set.mem_singleton_iff] at hG
          subst hG
          exact (RingHom.mem_ker).2 hx.2))
    refine ⟨⟨RingHom.ker_isPrime _, hle⟩, fun q hq hQLeKer => ?_⟩
    have hFMemQ : F ∈ q := hq.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self F))
    have hqm := Auxiliary29.prime_above_section_maximal p hp hdim q hq.1 (le_sup_left.trans hq.2) F hFMemQ hF
    exact (hqm.eq_of_le (RingHom.ker_isPrime _).ne_top hQLeKer).ge
  · intro x hx x' _ h
    obtain ⟨y, hxy, hy⟩ := Auxiliary29.exists_K_point_of_maximal_kernel (K := K) x (hmax x hx)
    funext j
    have h0 : (X j - C (y j)) ∈ RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) :=
      (RingHom.mem_ker).2 ((hy _).2 (by simp))
    have h1 : (X j - C (y j)) ∈ RingHom.ker (aeval x' : MvPolynomial (Fin n) K →ₐ[K] ℂ) := by
      have h' : RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) =
          RingHom.ker (aeval x' : MvPolynomial (Fin n) K →ₐ[K] ℂ) := h
      rw [← h']
      exact h0
    have h2 : x' j - algebraMap K ℂ (y j) = 0 := by simpa using (RingHom.mem_ker).1 h1
    rw [sub_eq_zero.1 h2, hxy]
    rfl

end ModularUnlikelyIntersections.E

namespace ModularUnlikelyIntersections.E.Auxiliary29

open MvPolynomial

noncomputable section

theorem trdeg_quotient_le_one {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial (Fin n) K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial (Fin n) K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial (Fin n) K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let indexOne : Fin s := ⟨1, hs⟩
    have hIndexOneNeZero : indexOne ≠ i0 := by simp [i0, indexOne, Fin.ext_iff]
    let zeroSubstitution : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let variableSubstitution : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) indexOne 0)
    have hcomp : variableSubstitution = variableSubstitution.comp zeroSubstitution := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [zeroSubstitution, variableSubstitution, Function.update_apply]
      · simp [zeroSubstitution, variableSubstitution, Function.update_apply, hj]
    have hle : RingHom.ker zeroSubstitution ≤ RingHom.ker variableSubstitution := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have hNonzero : RingHom.ker zeroSubstitution ≠ RingHom.ker variableSubstitution := by
      intro h
      have h2 : X indexOne ∈ RingHom.ker variableSubstitution := by
        rw [RingHom.mem_ker]
        simp [variableSubstitution]
      rw [← h, RingHom.mem_ker] at h2
      simp [zeroSubstitution, hIndexOneNeZero] at h2
    have hbot : RingHom.ker zeroSubstitution ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker zeroSubstitution := by
        rw [RingHom.mem_ker]
        simp [zeroSubstitution]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime zeroSubstitution
    have hc0 : (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, hQOverKer⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker zeroSubstitution)
      (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ p)) (by rw [hc0]; exact bot_le)
    have hQNeBot : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at hQOverKer
      exact hbot hQOverKer.symm
    have := hQ.isMaximal_of_ne_bot hQNeBot
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [hQOverKer] at hm
    exact hNonzero (hm.eq_of_le (RingHom.ker_isPrime variableSubstitution).ne_top hle)
  have hTrdegAdd := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial (Fin n) K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at hTrdegAdd
  rw [← hTrdegAdd]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

end

end ModularUnlikelyIntersections.E.Auxiliary29

namespace ModularUnlikelyIntersections.E.Auxiliary29

open MvPolynomial

noncomputable section

theorem trdeg_bivariate_eq_two (K : Type) [Field K] : Algebra.trdeg K (Polynomial (Polynomial K)) = 2 := by
  rw [← trdeg_add_eq K (Polynomial K) (A := Polynomial (Polynomial K)),
    Polynomial.trdeg_of_isDomain, Polynomial.trdeg_of_isDomain]
  norm_num

theorem exists_bivariate_relation {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (i k : Fin n) :
    ∃ P : Polynomial (Polynomial K), P ≠ 0 ∧
      Polynomial.aevalTower (Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) (X k) P ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) (X k))
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hNonzero
    apply hcon P hNonzero
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) (X k) P) = 0 := hP
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [trdeg_bivariate_eq_two] at h2
  have h3 := h2.trans (trdeg_quotient_le_one p hp hdim)
  norm_num at h3

theorem aeval_comp_polynomial_aeval {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    ((aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) : MvPolynomial (Fin n) K →+* ℂ).comp
      ((Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) : Polynomial K →+* MvPolynomial (Fin n) K) =
      Polynomial.eval₂RingHom (algebraMap K ℂ) (x i) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp
  · simp

theorem aeval_aeval_tower {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (x : Fin n → ℂ) (i k : Fin n)
    (P : Polynomial (Polynomial K)) :
    aeval x (Polynomial.aevalTower (Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) (X k) P) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K ℂ) (x i)) (x k) := by
  have h : Polynomial.aevalTower (Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) (X k) P =
      P.eval₂ ((Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) :
        Polynomial K →+* MvPolynomial (Fin n) K) (X k) := rfl
  rw [h, ← aeval_comp_polynomial_aeval x i]
  have h2 := Polynomial.hom_eval₂ P
    ((Polynomial.aeval (R := K) (X i : MvPolynomial (Fin n) K)) : Polynomial K →+* MvPolynomial (Fin n) K)
    ((aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) : MvPolynomial (Fin n) K →+* ℂ) (X k)
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  simp

theorem eval_eval_map_eq_eval_two {K : Type} [Field K] [Algebra K ℂ] (P : Polynomial (Polynomial K)) (a y : ℂ) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K ℂ))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K ℂ) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K ℂ)) =
      Polynomial.eval₂RingHom (algebraMap K ℂ) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K ℂ))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

end

end ModularUnlikelyIntersections.E.Auxiliary29

namespace ModularUnlikelyIntersections.E.Auxiliary29

open MvPolynomial

noncomputable section

theorem exists_preimage_of_root {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] (q : Polynomial K)
    (hq : q ≠ 0) (a : ℂ) (ha : q.eval₂ (algebraMap K ℂ) a = 0) : ∃ b : K, algebraMap K ℂ b = a := by
  have hmem : a ∈ (q.map (algebraMap K ℂ)).roots := (Polynomial.mem_roots_map hq).2 ha
  rw [(IsAlgClosed.splits q).roots_map] at hmem
  obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 hmem
  exact ⟨b, hb⟩

theorem map_eval_ne_zero_of_not_in_range {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ]
    (P : Polynomial (Polynomial K)) (hP : P ≠ 0) (a : ℂ) (ha : ∀ b : K, algebraMap K ℂ b ≠ a) :
    P.map (Polynomial.eval₂RingHom (algebraMap K ℂ) a) ≠ 0 := by
  intro h
  have h1 := congrArg (fun Q => Q.coeff P.natDegree) h
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_eval₂RingHom] at h1
  obtain ⟨b, hb⟩ := exists_preimage_of_root P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.2 hP) a h1
  exact ha b hb

theorem zero_locus_of_span {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (s : Finset (MvPolynomial (Fin n) K)) (hs : Ideal.span (s : Set (MvPolynomial (Fin n) K)) = p) :
    commonZeros (s.image (MvPolynomial.map (algebraMap K ℂ))) = complexZeroLocus p := by
  ext x
  simp only [commonZeros, Finset.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, MvPolynomial.eval_map]
  constructor
  · intro h
    show ∀ F ∈ p, aeval x F = 0
    intro F hF
    have hle : p ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) := by
      rw [← hs, Ideal.span_le]
      intro g hg
      exact (RingHom.mem_ker).2 (by rw [aeval_def]; exact h g hg)
    exact (RingHom.mem_ker).1 (hle hF)
  · intro h g hg
    have h1 : aeval x g = 0 := h g (by rw [← hs]; exact Ideal.subset_span hg)
    rwa [aeval_def] at h1

end

end ModularUnlikelyIntersections.E.Auxiliary29

namespace ModularUnlikelyIntersections.E

open MvPolynomial

theorem noetherian_points : ShearProperties := by
  classical
  intro K _ _ _ n p hp hdim
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian p : p.FG)
  have hV := Auxiliary29.zero_locus_of_span p s hs
  choose P hP0 hPp using Auxiliary29.exists_bivariate_relation p hp hdim
  have hrel : ∀ i k, ∀ x ∈ complexZeroLocus p,
      (P i k).eval₂ (Polynomial.eval₂RingHom (algebraMap K ℂ) (x i)) (x k) = 0 := by
    intro i k x hx
    rw [← Auxiliary29.aeval_aeval_tower x i k]
    exact hx _ (hPp i k)
  let S : Finset (Fin n) := Finset.univ.filter (fun k => ∀ a : K, X k - C a ∉ p)
  have hS : ∀ k, k ∈ S ↔ ∀ a : K, X k - C a ∉ p := fun k => by simp [S]
  let c : Fin n → ℂ := fun k =>
    if h : ∃ a : K, X k - C a ∈ p then algebraMap K ℂ (Classical.choose h) else 0
  have hnS : ∀ k, k ∉ S → ∃ a : K, X k - C a ∈ p ∧ c k = algebraMap K ℂ a := by
    intro k hk
    have h : ∃ a : K, X k - C a ∈ p := by
      rw [hS] at hk
      push Not at hk
      exact hk
    exact ⟨Classical.choose h, Classical.choose_spec h, by simp only [c, dif_pos h]⟩
  let polynomialSystem : AlgebraicCurveData n :=
    { G := s.image (MvPolynomial.map (algebraMap K ℂ))
      S := S
      c := c
      relationPoly3 := fun i k => (P i k).map (Polynomial.mapRingHom (algebraMap K ℂ))
      const := by
        intro k hk x hx
        rw [hV] at hx
        obtain ⟨a, ha, hca⟩ := hnS k hk
        have h := hx _ ha
        have h2 : x k - algebraMap K ℂ a = 0 := by simpa using h
        rw [hca]
        exact sub_eq_zero.1 h2
      relationPolyNeZero := by
        intro i _ k _
        exact (Polynomial.map_ne_zero_iff
          (Polynomial.map_injective _ (algebraMap K ℂ).injective)).2 (hP0 i k)
      relationPolyEval := by
        intro i _ k _ x hx
        rw [hV] at hx
        rw [Auxiliary29.eval_eval_map_eq_eval_two]
        exact hrel i k x hx
      fibre := by
        intro i hi a
        by_cases ha : ∃ b : K, algebraMap K ℂ b = a
        · obtain ⟨b, rfl⟩ := ha
          apply (nullstellensatz_points K n p hp hdim (X i - C b) ((hS i).1 hi b)).1.subset
          intro x hx
          have hx1 : x ∈ complexZeroLocus p := by rw [← hV]; exact hx.1
          refine ⟨hx1, ?_⟩
          simp [hx.2]
        · push Not at ha
          apply (Set.Finite.pi (t := fun k => {y : ℂ |
              ((P i k).map (Polynomial.eval₂RingHom (algebraMap K ℂ) a)).IsRoot y})
            (fun k => Polynomial.finite_setOfPred_isRoot
              (Auxiliary29.map_eval_ne_zero_of_not_in_range (P i k) (hP0 i k) a ha))).subset
          intro x hx
          have hx1 : x ∈ complexZeroLocus p := by rw [← hV]; exact hx.1
          rw [Set.mem_univ_pi]
          intro k
          have h := hrel i k x hx1
          rw [hx.2] at h
          show Polynomial.IsRoot _ _
          rw [Polynomial.IsRoot, Polynomial.eval_map]
          exact h }
  refine ⟨polynomialSystem, hV, hS, fun k hk => ?_⟩
  obtain ⟨a, -, hca⟩ := hnS k hk
  exact ⟨a, hca⟩

theorem curve_geometry_inputs_hold : hKPow := ⟨nullstellensatz_points, noetherian_points⟩

end ModularUnlikelyIntersections.E
