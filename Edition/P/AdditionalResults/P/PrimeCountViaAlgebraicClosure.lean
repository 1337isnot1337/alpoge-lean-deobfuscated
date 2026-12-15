/- Reading edition
Bounds the number of prime ideals cut out by triangular polynomial systems by δ to the
number of dependent variables, embedding each quotient into an algebraic closure of the
free-variable fraction field.
-/

import Mathlib
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B.Base2

noncomputable section

theorem exists_univariate_polynomial_of_supported {V : Type} (hJ8 : Finset V) (j : V) (hj : j ∉ hJ8) (G : MvPolynomial V ℂ)
    (hG : G ∈ MvPolynomial.supported ℂ (insert j (↑hJ8 : Set V))) (hGNe9 : G ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial hJ8 ℂ), Q ≠ 0 ∧ Q.natDegree ≤ MvPolynomial.degreeOf j G ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j))
          (Q.map (φ.comp (MvPolynomial.rename (Subtype.val : hJ8 → V)).toRingHom)) = φ G := by
  classical
  let W := {v : V // v ≠ j}
  let e : Option W ≃ V := Equiv.optionSubtypeNe j
  let E : MvPolynomial V ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ W)
  have hEXj : E (MvPolynomial.X j) = Polynomial.X := by
    have h1 : e.symm j = none := e.symm_apply_eq.2 rfl
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1,
      MvPolynomial.optionEquivLeft_X_none]
  let incl : hJ8 → W := fun i => ⟨i.1, fun h => hj (h ▸ i.2)⟩
  have hInclInj : Function.Injective incl := by
    intro a b h
    exact Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have hEXIncl : ∀ i : hJ8, E (MvPolynomial.X i.1) = Polynomial.C (MvPolynomial.X (incl i)) := by
    intro i
    have hNonzero : i.1 ≠ j := fun h => hj (h ▸ i.2)
    simp [E, e, Equiv.optionSubtypeNe_symm_of_ne hNonzero, MvPolynomial.optionEquivLeft_X_some, incl]
  let ρ : MvPolynomial hJ8 ℂ →ₐ[ℂ] MvPolynomial W ℂ := MvPolynomial.rename incl
  let Φ : Polynomial (MvPolynomial hJ8 ℂ) →ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    Polynomial.mapAlgHom ρ
  have hmem : E G ∈ Φ.range := by
    have hle : MvPolynomial.supported ℂ (insert j (↑hJ8 : Set V)) ≤
        Φ.range.comap E.toAlgHom := by
      rw [MvPolynomial.supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, hWitness, rfl⟩
      rcases hWitness with rfl | hWitness
      · exact ⟨Polynomial.X, by simp [Φ, hEXj]⟩
      · refine ⟨Polynomial.C (MvPolynomial.X ⟨v, hWitness⟩), ?_⟩
        have := hEXIncl ⟨v, hWitness⟩
        simp [Φ, ρ, this]
    exact hle hG
  obtain ⟨Q, hQ⟩ := hmem
  have hQMap : Q.map ρ.toRingHom = E G := by
    rw [← hQ]; simp [Φ]
  have hRhoInj : Function.Injective ρ.toRingHom := MvPolynomial.rename_injective incl hInclInj
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro rfl
    apply hGNe9
    have : E G = 0 := by rw [← hQMap]; simp
    simpa using this
  · rw [← Polynomial.natDegree_map_eq_of_injective hRhoInj, hQMap]
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft]
    have h1 : (none : Option W) = e.symm j := (Equiv.optionSubtypeNe_symm_self j).symm
    rw [MvPolynomial.renameEquiv_apply, h1, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
  · intro B _ φ
    let ψ : Polynomial (MvPolynomial W ℂ) →+* B := φ.comp E.symm.toRingEquiv.toRingHom
    have hψ : ψ = Polynomial.eval₂RingHom (ψ.comp Polynomial.C) (φ (MvPolynomial.X j)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [ψ, ← hEXj]
    have hcomp : (ψ.comp Polynomial.C).comp ρ.toRingHom =
        φ.comp (MvPolynomial.rename (Subtype.val : hJ8 → V)).toRingHom := by
      have : (E.symm.toAlgHom.comp ((Polynomial.CAlgHom (R := ℂ)).comp ρ)) =
          MvPolynomial.rename (Subtype.val : hJ8 → V) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        change E.symm _ = _
        rw [AlgEquiv.symm_apply_eq, hEXIncl i]
        simp [ρ]
      have hC : ∀ p : ℂ, E.symm (Polynomial.C (MvPolynomial.C p)) = MvPolynomial.C p := by
        intro p
        rw [AlgEquiv.symm_apply_eq]
        simp [E, MvPolynomial.optionEquivLeft_C]
      ext p
      · simp only [RingHom.comp_apply]
        simp [ψ, ρ, hC]
      · simp only [RingHom.comp_apply]
        rw [← this]; simp [ψ]
    have key : φ G = ψ (Q.map ρ.toRingHom) := by
      rw [hQMap]; simp [ψ]
    rw [key, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]

abbrev RationalFunctionField3 {V : Type} (hJ8 : Finset V) : Type := FractionRing (MvPolynomial hJ8 ℂ)

abbrev RationalFunctionAlgebraicClosure {V : Type} (hJ8 : Finset V) : Type := AlgebraicClosure (RationalFunctionField3 hJ8)

theorem algebraMap_closure_injective {V : Type} (hJ8 : Finset V) :
    Function.Injective (algebraMap (MvPolynomial hJ8 ℂ) (RationalFunctionAlgebraicClosure hJ8)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial hJ8 ℂ) (RationalFunctionField3 hJ8) (RationalFunctionAlgebraicClosure hJ8)]
  exact (algebraMap (RationalFunctionField3 hJ8) (RationalFunctionAlgebraicClosure hJ8)).injective.comp (IsFractionRing.injective _ _)


theorem exists_injective_alg_hom_to_closed (R S M : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field M] [IsAlgClosed M] [Algebra R M]
    (hS : Function.Injective (algebraMap R S)) (hM : Function.Injective (algebraMap R M))
    (halg : Algebra.IsAlgebraic R S) :
    ∃ ψ : S →ₐ[R] M, Function.Injective ψ := by
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hS
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 hM
  let liftMap2 : S →ₐ[R] M := IsAlgClosed.lift
  refine ⟨liftMap2, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hNonzero
  have hc := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker liftMap2) hNonzero
    (RingHom.mem_ker.2 hx) (halg.isAlgebraic x)
  apply hc
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_comap, RingHom.mem_ker] at hy
  have e1 : algebraMap R M y = 0 := by
    rw [← liftMap2.commutes]; exact hy
  rw [Ideal.mem_bot]
  exact hM (by rw [e1, map_zero])

theorem isAlgebraic_of_generators {V : Type} (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] (g : MvPolynomial V ℂ →+* S) (hg : Function.Surjective g)
    (hC : ∀ c : ℂ, ∃ r : R, algebraMap R S r = g (MvPolynomial.C c))
    (hX : ∀ v, IsAlgebraic R (g (MvPolynomial.X v))) : Algebra.IsAlgebraic R S := by
  constructor
  intro a
  obtain ⟨f, rfl⟩ := hg a
  have hf : g f ∈ Subalgebra.algebraicClosure R S := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, hr⟩ := hC c
      rw [← hr]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact mul_mem hp ((Subalgebra.mem_algebraicClosure _ _).2 (hX v))
  exact (Subalgebra.mem_algebraicClosure _ _).1 hf

theorem exists_hom_to_algebraic_closure_with_ker {V : Type} (hJ8 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ)
    (hG : ∀ j, j ∉ hJ8 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑hJ8 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ)
    (𝔭 : Ideal (MvPolynomial V ℂ)) (hMemMin : 𝔭 ∈ transversePrimes hJ8 G) :
    ∃ ψ : MvPolynomial V ℂ →+* RationalFunctionAlgebraicClosure hJ8, RingHom.ker ψ = 𝔭 ∧
      ψ.comp (MvPolynomial.rename (Subtype.val : hJ8 → V)).toRingHom =
        algebraMap (MvPolynomial hJ8 ℂ) (RationalFunctionAlgebraicClosure hJ8) := by
  classical
  obtain ⟨hprime, hPrimeProp, hPrimeRest⟩ := hMemMin
  haveI := hprime
  letI : Algebra (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) :=
    ((Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : hJ8 → V)).toRingHom).toAlgebra
  have hAlgebraMapEval : ∀ p, algebraMap (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.rename (Subtype.val : hJ8 → V) p) := fun p => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hAlgebraMapEval, Ideal.Quotient.eq_zero_iff_mem] at hp
    have hs : MvPolynomial.rename (Subtype.val : hJ8 → V) p ∈
        MvPolynomial.supported ℂ (↑hJ8 : Set V) := by
      rw [MvPolynomial.supported_eq_range_rename]; exact ⟨p, rfl⟩
    have h0 := hPrimeRest _ hs hp
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by rw [map_zero]; exact h0)
  have hX : ∀ v, IsAlgebraic (MvPolynomial hJ8 ℂ)
      (Ideal.Quotient.mk 𝔭 (MvPolynomial.X v : MvPolynomial V ℂ)) := by
    intro v
    by_cases hWitness : v ∈ hJ8
    · have e1 : Ideal.Quotient.mk 𝔭 (MvPolynomial.X v) =
          algebraMap (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (MvPolynomial.X ⟨v, hWitness⟩) := by
        rw [hAlgebraMapEval]
        exact (congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_X Subtype.val ⟨v, hWitness⟩)).symm
      rw [e1]; exact isAlgebraic_algebraMap _
    · obtain ⟨h0, hs, -⟩ := hG v hWitness
      obtain ⟨Q, hQSupported, -, hEventually29⟩ := exists_univariate_polynomial_of_supported hJ8 v hWitness (G v) hs h0
      refine ⟨Q, hQSupported, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have e2 := hEventually29 (MvPolynomial V ℂ ⧸ 𝔭) (Ideal.Quotient.mk 𝔭)
      have hAlgebraMapEq : algebraMap (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) =
          (Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : hJ8 → V)).toRingHom := rfl
      rw [hAlgebraMapEq, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact hPrimeProp v hWitness
  have halg : Algebra.IsAlgebraic (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) := by
    refine isAlgebraic_of_generators _ _ (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective ?_ hX
    intro c
    refine ⟨MvPolynomial.C c, ?_⟩
    rw [hAlgebraMapEval]
    exact congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_C Subtype.val c)
  obtain ⟨liftMap2, hQuotientMap3⟩ := exists_injective_alg_hom_to_closed (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (RationalFunctionAlgebraicClosure hJ8)
    inj (algebraMap_closure_injective hJ8) halg
  refine ⟨liftMap2.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff liftMap2 hQuotientMap3, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun p => ?_
    show liftMap2 (algebraMap (MvPolynomial hJ8 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p) = _
    exact liftMap2.commutes p

theorem prime_count_bound : ModularFiniteness.B.primeCountBound := by
  intro V _ hJ8 δ G hG
  classical
  let P0 := MvPolynomial hJ8 ℂ
  let L := RationalFunctionAlgebraicClosure hJ8
  let ι := algebraMap P0 L
  let θ : P0 →+* MvPolynomial V ℂ := (MvPolynomial.rename (Subtype.val : hJ8 → V)).toRingHom
  let N := {j : V // j ∉ hJ8}
  have hQ : ∀ j : N, ∃ Q : Polynomial P0, Q ≠ 0 ∧ Q.natDegree ≤ δ ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j.1)) (Q.map (φ.comp θ)) = φ (G j.1) := by
    intro j
    obtain ⟨h0, hs, hd⟩ := hG j.1 j.2
    obtain ⟨Q, hQSupported, hQProp, hEventually29⟩ := exists_univariate_polynomial_of_supported hJ8 j.1 j.2 (G j.1) hs h0
    exact ⟨Q, hQSupported, hQProp.trans hd, hEventually29⟩
  choose Q hQSupported hQProp hQEval7 using hQ
  have hψ : ∀ 𝔭 (_ : 𝔭 ∈ transversePrimes hJ8 G), ∃ ψ : MvPolynomial V ℂ →+* L, RingHom.ker ψ = 𝔭 ∧
      ψ.comp θ = ι := fun 𝔭 h => exists_hom_to_algebraic_closure_with_ker hJ8 δ G hG 𝔭 h
  have key : ∀ 𝔭 (h : 𝔭 ∈ transversePrimes hJ8 G) p, Classical.choose (hψ 𝔭 h) (θ p) = ι p := by
    intro 𝔭 h p
    rw [← RingHom.comp_apply, (Classical.choose_spec (hψ 𝔭 h)).2]
  let R : N → Finset L := fun j => ((Q j).map ι).roots.toFinset
  let T : Finset (N → L) := Fintype.piFinset R
  let F : Ideal (MvPolynomial V ℂ) → (N → L) := fun 𝔭 =>
    if h : 𝔭 ∈ transversePrimes hJ8 G then fun j => (Classical.choose (hψ 𝔭 h)) (MvPolynomial.X j.1)
    else 0
  have hF : ∀ 𝔭 ∈ transversePrimes hJ8 G, F 𝔭 ∈ (↑T : Set (N → L)) := by
    intro 𝔭 h
    have hSpecFirst := (Classical.choose_spec (hψ 𝔭 h)).1
    have hcomp := (Classical.choose_spec (hψ 𝔭 h)).2
    simp only [F, dif_pos h]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have hNonzero : (Q j).map ι ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap_closure_injective hJ8)).2 (hQSupported j)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hNonzero, Polynomial.IsRoot.def]
    have e1 := hQEval7 j L (Classical.choose (hψ 𝔭 h))
    rw [hcomp] at e1
    rw [e1, ← RingHom.mem_ker, hSpecFirst]
    exact h.2.1 j.1 j.2
  have hinj : Set.InjOn F (transversePrimes hJ8 G) := by
    intro 𝔭 h 𝔮 h' heq
    simp only [F, dif_pos h, dif_pos h'] at heq
    have hChooseEq : Classical.choose (hψ 𝔭 h) = Classical.choose (hψ 𝔮 h') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (MvPolynomial.C r : MvPolynomial V ℂ) = θ (MvPolynomial.C r) :=
          (MvPolynomial.rename_C Subtype.val r).symm
        rw [e1, key 𝔭 h, key 𝔮 h']
      · intro v
        by_cases hWitness : v ∈ hJ8
        · have e1 : (MvPolynomial.X v : MvPolynomial V ℂ) = θ (MvPolynomial.X ⟨v, hWitness⟩) :=
            (MvPolynomial.rename_X Subtype.val ⟨v, hWitness⟩).symm
          rw [e1, key 𝔭 h, key 𝔮 h']
        · exact congrFun heq ⟨v, hWitness⟩
    rw [← (Classical.choose_spec (hψ 𝔭 h)).1, ← (Classical.choose_spec (hψ 𝔮 h')).1, hChooseEq]
  have hfin : (transversePrimes hJ8 G).Finite :=
    Set.Finite.of_finite_image
      ((T.finite_toSet).subset (by rintro _ ⟨𝔭, h, rfl⟩; exact hF 𝔭 h)) hinj
  have hR : ∀ j ∈ (Finset.univ : Finset N), (R j).card ≤ δ := fun j _ =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (hQProp j)))
  refine ⟨hfin, ?_⟩
  calc (transversePrimes hJ8 G).ncard ≤ (↑T : Set (N → L)).ncard :=
        Set.ncard_le_ncard_of_injOn F hF hinj T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ j, (R j).card := Fintype.card_piFinset R
    _ ≤ δ ^ (Finset.univ : Finset N).card := Finset.prod_le_pow_card _ _ _ hR
    _ = δ ^ (Fintype.card V - hJ8.card) := by
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

end

end ModularFiniteness.B.Base2
