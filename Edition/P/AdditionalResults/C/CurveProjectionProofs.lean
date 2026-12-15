/- Reading edition
Uses transcendence degree at most one to find polynomial relations on curves, deduces
finiteness and algebraicity of zeros and fibers, proves projection dimension and
non-specialness, and assembles modular finiteness.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.C.CurveSectionsAndParametrization
import P.AdditionalResults.Z.ZilberPinkMainAssembly
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.M.ModularMultiplicativeUnlikelyIntersections
import P.AdditionalResults.Z.ZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs

open MvPolynomial

noncomputable section

theorem trdeg_le_one_of_krull_dim {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let one_le_I_two : Fin s := ⟨1, hs⟩
    have hIndexOneNeZero : one_le_I_two ≠ i0 := by simp [i0, one_le_I_two, Fin.ext_iff]
    let zeroSubstitution : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let variableSubstitution : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) one_le_I_two 0)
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
      have h2 : X one_le_I_two ∈ RingHom.ker variableSubstitution := by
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
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, hQOverKer⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker zeroSubstitution)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have hQNeBot : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at hQOverKer
      exact hbot hQOverKer.symm
    have := hQ.isMaximal_of_ne_bot hQNeBot
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [hQOverKer] at hm
    exact hNonzero (hm.eq_of_le (RingHom.ker_isPrime variableSubstitution).ne_top hle)
  have hTrdeg2 := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at hTrdeg2
  rw [← hTrdeg2]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem aeval_tower_eval_eq {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem exists_poly_relation_of_trdeg {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (hTrdeg2 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hNonzero
    apply hcon P hNonzero
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← aeval_tower_eval_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [ModularUnlikelyIntersections.E.Auxiliary29.trdeg_bivariate_eq_two] at h2
  have h3 := h2.trans hTrdeg2
  norm_num at h3

theorem exists_relation_with_nonzero_constant {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have hDivXNe : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have hDivXMem : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have hDivXDeg : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ hDivXDeg H.divX rfl hDivXNe hDivXMem
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem exists_unit_free_relation {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (hTrdeg2 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := exists_poly_relation_of_trdeg p hTrdeg2 v F
  obtain ⟨w, G, hw, hG⟩ := exists_relation_with_nonzero_constant p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem evalEval_map_eq_eval2 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem galois_transport_holds : ModularFiniteness.ZilberPinkReductionInterfaces.MinimalLieDomainGaloisTransport := by
  intro n k p hp v _ F hF
  have hTrdeg2 := trdeg_le_one_of_krull_dim p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := exists_unit_free_relation p hp.1 hTrdeg2 v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [evalEval_map_eq_eval2, Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem aeval_relation_eq {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, evalEval_map_eq_eval2, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem exists_adapted_valuation2 (hGaloisTransport3 : MinimalLieDomainGaloisTransport) {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hp : isTorusCurveIdeal p) (F : AlgPolyRing n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial ModularUnlikelyIntersections.AlgNumbers, w ≠ 0 ∧
      ∀ P ∈ complexZeroLocus2 p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases hWitness : v ∈ nonconstantCoordinates p
  · obtain ⟨w, G, hw, hG⟩ := hGaloisTransport3 n k p hp v hWitness F hF
    refine ⟨w, hw, fun P hP hPExtra3 => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [aeval_relation_eq, hPExtra3, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X v - MvPolynomial.C a : AlgPolyRing n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact hWitness hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem roots_finite (w : Polynomial ModularUnlikelyIntersections.AlgNumbers) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem root_is_algebraic (w : Polynomial ModularUnlikelyIntersections.AlgNumbers) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := ModularUnlikelyIntersections.E.Auxiliary29.exists_preimage_of_root w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem finite_algebraic_zeros_of_transport (hGaloisTransport3 : MinimalLieDomainGaloisTransport) : partitionValue := by
  intro n k p hp F hF
  choose w hw hwP using exists_adapted_valuation2 hGaloisTransport3 p hp F hF
  refine ⟨?_, fun P hP hPExtra3 v => root_is_algebraic (w v) (hw v) _ (hwP v P hP hPExtra3)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => roots_finite (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem finite_algebraic_zeros_holds : ModularFiniteness.ZilberPinkReductionInterfaces.partitionValue := finite_algebraic_zeros_of_transport galois_transport_holds

theorem finite_fibers_of_transport (hGaloisTransport3 : MinimalLieDomainGaloisTransport) : finiteFibers := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : AlgPolyRing n k) ∉ p := hi
  by_cases hc : ∃ a : ModularUnlikelyIntersections.AlgNumbers, algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((finite_algebraic_zeros_of_transport hGaloisTransport3 n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ complexZeroLocus2 p, modularCoords P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := hGaloisTransport3 n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ) (x i)),
        ModularUnlikelyIntersections.E.Auxiliary29.map_eval_ne_zero_of_not_in_range Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [aeval_relation_eq, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq hqAux2 using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact hqAux2 j P hP.1 hP.2

theorem finite_fibers_holds : ModularFiniteness.ZilberPinkReductionInterfaces.finiteFibers := finite_fibers_of_transport galois_transport_holds

theorem exists_projection_point {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ algebraicPoints p) :
    ∃ x ∈ ModularUnlikelyIntersections.zeroLocus2 (comapInl p), ∀ i : Fin n, algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem projection_non_special_holds : ModularFiniteness.ZilberPinkReductionInterfaces.projectionNonSpecial := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, hNonzero⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := exists_projection_point p P hP
    exact ⟨x, hx, by rw [hxP]; exact hNonzero⟩
  · obtain ⟨P, hP, hNonzero⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := exists_projection_point p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact hNonzero⟩

theorem constant_coords_no_double_points : ModularFiniteness.ZilberPinkReductionInterfaces.constantCoordsNoDoublePoints := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : ModularUnlikelyIntersections.AlgNumbers,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : AlgPolyRing n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ algebraicPoints p, ∀ i, P (Sum.inl i) = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ complexZeroLocus2 p, ∀ i, P (Sum.inl i) = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold ModularUnlikelyIntersections.IsSpecialCoordinatePair at hc1
  split_ifs at hc1 with hii
  · rw [show modularCoords P i = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', hNonzero⟩ := hp.1 i _ hc1
    exact hNonzero (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show modularCoords P i = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (a i) from hG P hP i,
      show modularCoords P i' = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', hNonzero⟩ := hp.2.1 i i' N hii
    apply hNonzero
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem zilber_pink_reduction_holds : ModularFiniteness.ZilberPinkReductionInterfaces.zilberPinkReduction := by
  intro hInput hcon hns hStep hDim hconst A B hA hU n k p hp hPrimeIdeal3
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ nonconstantCoordinates p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := hInput A B hA hU ModularUnlikelyIntersections.AlgNumbers n (comapInl p) hprime hdim (hns n k p hPrimeIdeal3)
    refine (hfin.biUnion (t := fun x => {P | P ∈ complexZeroLocus2 p ∧ modularCoords P = x})
      (fun x _ => hDim n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨hMem, one_le_I_two, hMapAux, hAlphaBound, hIntegrable, hNonzero, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨modularCoords P, ⟨hStep n k p P hMem, one_le_I_two, hMapAux, hAlphaBound, hIntegrable, hNonzero, h1, h2⟩, hMem, rfl⟩
  · push Not at hi
    rw [hconst n k p hPrimeIdeal3 hi]
    exact Set.finite_empty

theorem prime_maximal_of_point {σ : Type} (Q : Ideal (MvPolynomial σ ModularUnlikelyIntersections.AlgNumbers)) (hQ : Q.IsPrime)
    (a : σ → ModularUnlikelyIntersections.AlgNumbers) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ ModularUnlikelyIntersections.AlgNumbers, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra hNonzero
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 hNonzero).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem maximal_of_strict_overideal {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hp : isTorusCurveIdeal p)
    (Q : Ideal (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers)) (hQ : Q.IsPrime) (hle : comapInl p ≤ Q)
    (f : MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers) (hFMemQ : f ∈ Q) (hfp : f ∉ comapInl p) : Q.IsMaximal := by
  have hPBound := trdeg_le_one_of_krull_dim p hp.1 hp.2.1.le
  have hpX := projection_ideal_prime p hp
  have hTrdegLe2 : Algebra.trdeg ModularUnlikelyIntersections.AlgNumbers (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := ModularUnlikelyIntersections.AlgNumbers) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) hPBound
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := exists_unit_free_relation (comapInl p) hpX hTrdegLe2 i f hfp
    have hAevalMem : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap ModularUnlikelyIntersections.AlgNumbers (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers))
          (MvPolynomial.X i)) f) hFMemQ
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at hAevalMem
    rcases hQ.mem_or_mem hAevalMem with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, hqMem⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using hqMem
  choose a ha using hx
  exact prime_maximal_of_point Q hQ a ha

theorem eq_one_of_le_one {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have hTopLeOne : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at hTopLeOne
      exact ENat.top_ne_one hTopLeOne.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem projection_curve_dim_holds : ModularFiniteness.ZilberPinkReductionInterfaces.projectionCurveDim := by
  intro n k p hp hex
  obtain ⟨i0, hNotMem⟩ := hex
  have hNotMemAll : ∀ a : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : AlgPolyRing n k) ∉ p := hNotMem
  have hpX := projection_ideal_prime p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p) := Ideal.Quotient.isDomain _
  have hKrullDim : Ring.KrullDimLE 1 (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (comapInl p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, hzNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hFMemQ : f ∈ Q := hzI
    have hfp : f ∉ comapInl p := fun h => hzNe (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hKerLe : comapInl p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have hFactor := maximal_of_strict_overideal p hp Q hQp hKerLe f hFMemQ hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (comapInl p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact hKerLe
    have hMapMax := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (comapInl p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hMapMax
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p) := by
    intro h0
    have hIsField := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p)
    have hmax : (comapInl p).IsMaximal := Ideal.Quotient.maximal_of_isField _ hIsField
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ModularUnlikelyIntersections.AlgNumbers)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ comapInl p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact hNotMemAll (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 hKrullDim
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact eq_one_of_le_one h1 h0

theorem transport_gives_projection_holds : ModularFiniteness.ZilberPinkReductionInterfaces.transportGivesProjection := fun _ => projection_curve_dim_holds

theorem modular_finiteness_holds : ModularFiniteness.ConditionalExceptionalSetFiniteness :=
  zilber_pink_reduction_holds ModularUnlikelyIntersections.Top.zilber_pink_holds projection_curve_dim_holds projection_non_special_holds ModularFiniteness.ZilberPinkReductionInterfaces.projection_contains_points_holds
    finite_fibers_holds constant_coords_no_double_points

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs
