/- Reading edition
Constructs a Galois extension containing a primitive Q-th root of unity, linearly disjoint
over the base Galois field, where primes avoiding Q and unramified before remain
unramified.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.A.AbelianFrobeniusCharacterization

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

open Polynomial in
theorem exists_cyclotomic_extension_unramified {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q : ℕ} (hQ : Q.Prime) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : Algebra K L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L') (ζ : 𝓞 L'), IsPrimitiveRoot ζ Q ∧
      (∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
        g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ isRamifiedPrime K L p →
        ¬ isRamifiedPrime K L' p := by
  classical
  have hQNeZero : Q ≠ 0 := hQ.ne_zero
  have hQPos : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have : NeZero Q := ⟨hQNeZero⟩
  obtain ⟨f, hfSeparable, hSplittingField⟩ := IsGalois.is_separable_splitting_field K L
  have hfNeZero : f ≠ 0 := hfSeparable.ne_zero
  have hCyclotomicNeZero : (cyclotomic Q K) ≠ 0 := cyclotomic_ne_zero Q K
  let L' := SplittingField ((cyclotomic Q K).map (algebraMap K L))
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : NumberField L' := NumberField.of_module_finite L L'
  have : IsSplittingField K L' (f * cyclotomic Q K) :=
    IsSplittingField.mul (F := K) (K := L) (L := L') f (cyclotomic Q K) hfNeZero hCyclotomicNeZero
  have : Normal K L' := Normal.of_isSplittingField (f * cyclotomic Q K)
  have hGalois : IsGalois K L' := { to_normal := inferInstance }
  have : NeZero (Q : L') := ⟨Nat.cast_ne_zero.mpr hQNeZero⟩
  have hCyclotomicSplits : Splits (cyclotomic Q L') := by
    have := SplittingField.splits ((cyclotomic Q K).map (algebraMap K L))
    simpa only [map_cyclotomic] using this
  obtain ⟨μ, hμ0⟩ := hCyclotomicSplits.exists_eval_eq_zero (degree_cyclotomic_pos Q L' hQPos).ne'
  have hμ : IsPrimitiveRoot μ Q := (isRoot_cyclotomic_iff (R := L')).mp hμ0
  have hFixingL : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) →
      g μ = μ → g = 1 := by
    intro g hFixBase hGCond
    let g' : L' →ₐ[L] L' := { g.toRingEquiv.toRingHom with commutes' := fun r => hFixBase r }
    have hg' : g' = AlgHom.id L L' := by
      refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) ?_
      intro x hx
      rw [mem_rootSet] at hx
      have hxr : (cyclotomic Q L').IsRoot x := by
        have h2 := hx.2
        simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, IsRoot.def] using h2
      have hxp : IsPrimitiveRoot x Q := (isRoot_cyclotomic_iff (R := L')).mp hxr
      obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hxp.pow_eq_one
      change g (μ ^ i) = μ ^ i
      rw [map_pow, hGCond]
    ext x
    exact DFunLike.congr_fun hg' x
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hGalois,
    hμ.toInteger, hμ.toInteger_isPrimitiveRoot, ?_, ?_⟩
  · intro g hFixBase hEvalZero29
    exact hFixingL g hFixBase (congrArg Subtype.val hEvalZero29)
  · intro P hP hQP hPrimeBase hRam
    obtain ⟨P', hPPrimeMaximal, hPrimeUnder, hPowNeZero⟩ := hRam
    apply hPowNeZero
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Ideal.mem_inertia] at hg
    have : P'.IsMaximal := hPPrimeMaximal
    have hUnderUnder : (P'.under (𝓞 L)).under (𝓞 K) = P := by rw [Ideal.under_under]; exact hPrimeUnder
    have : (P'.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under (𝓞 L) P'
    have hbot := inertia_eq_bot_of_unramified hPrimeBase (P'.under (𝓞 L)) hUnderUnder
    have hres : g.restrictNormal L ∈ (P'.under (𝓞 L)).inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 L') (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 L') y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 L') _ ∈ P'
      rw [map_sub, hy]
      exact hg _
    rw [hbot, Subgroup.mem_bot] at hres
    have hFixBase : ∀ x : L, g (algebraMap L L' x) = algebraMap L L' x := by
      intro x
      rw [← AlgEquiv.restrictNormal_commutes, hres]
      rfl
    apply hFixingL g hFixBase
    set ζ : 𝓞 L' := hμ.toInteger with hZetaDef2
    have hζ : IsPrimitiveRoot ζ Q := hμ.toInteger_isPrimitiveRoot
    have hEvalZero29 : g • ζ - ζ ∈ P' := hg ζ
    suffices heq : g • ζ = ζ from congrArg Subtype.val heq
    by_contra hne'
    have hZetaPowQ : ζ ^ Q = 1 := hζ.pow_eq_one
    have hSmulZetaPowQ : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hZetaPowQ, smul_one]
    have hZetaPowPredMul : ζ ^ (Q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, hZetaPowQ]
    set ν : 𝓞 L' := ζ ^ (Q - 1) * g • ζ with hNuDef
    have hNuPowQ : ν ^ Q = 1 := by
      rw [hNuDef, mul_pow, hSmulZetaPowQ, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, hZetaPowQ, one_pow]
    have hNuNeOne : ν ≠ 1 := by
      intro h1
      apply hne'
      calc g • ζ = (ζ ^ (Q - 1) * ζ) * g • ζ := by rw [hZetaPowPredMul, one_mul]
        _ = ζ * ν := by rw [hNuDef]; ring
        _ = ζ := by rw [h1, mul_one]
    have hν : IsPrimitiveRoot ν Q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hNuPowQ) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hNuNeOne
      · exact h
    have hOneSubNuMem : 1 - ν ∈ P' := by
      have : (1 : 𝓞 L') - ν = -(ζ ^ (Q - 1)) * (g • ζ - ζ) := by
        rw [hNuDef]
        linear_combination (-1 : 𝓞 L') * hZetaPowPredMul
      rw [this]
      exact P'.mul_mem_left _ hEvalZero29
    have hQEqProdPrimitiveRoots : (Q : 𝓞 L') = ∏ a ∈ primitiveRoots Q (𝓞 L'), (1 - a) := by
      rw [← eval_one_cyclotomic_prime (R := 𝓞 L') (p := Q),
        cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
      simp
    have hQMemPPrime : (Q : 𝓞 L') ∈ P' := by
      rw [hQEqProdPrimitiveRoots]
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hQPos).2 hν)) hOneSubNuMem
    apply hQP
    rw [← hPrimeUnder]
    change algebraMap (𝓞 K) (𝓞 L') (Q : 𝓞 K) ∈ P'
    rw [map_natCast]
    exact hQMemPPrime

end

end RayNormReciprocity

end Deduction2
