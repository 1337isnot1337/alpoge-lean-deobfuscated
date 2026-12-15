/- Reading edition
Develops multiplicativity and transfer of Herbrand quotients for group endomorphisms along
subgroups and quotients, then computes the quotient for local tensor units of a cyclic
extension in terms of primes above.
-/

import Mathlib
import P.Analytic.L.LocalFilteredHilbertNinety
import P.Analytic.F.FiltrationUnitSubgroup
import P.Analytic.L.LocalUnitGlobalDecomposition
import P.Analytic.L.LocalUnitHerbrandQuotient
import P.Analytic.H.HerbrandQuotientShortExactSequence
import P.Analytic.T.TateCohomologyProductsAndIsomorphisms

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

open Deduction2.RayNormReciprocity.CyclicCohomology

private theorem exists_integral_normal_basis (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have hdNeZero : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) hdNeZero)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) hdNeZero) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]

private theorem toAdditiveEnd_pow_apply {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (toAdditiveEnd φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (toAdditiveEnd φ ^ i) (toAdditiveEnd φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem normSumEnd_toAdditive_apply {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    normSumEnd (toAdditiveEnd φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← toAdditiveEnd_pow_apply]
    simp only [normSumEnd, Finset.sum_range_succ]
    rfl

private theorem toAdditiveEnd_pow_eq_one {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : toAdditiveEnd φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (toAdditiveEnd_pow_apply φ n x).trans (by rw [h]; rfl)

private noncomputable def restrictEndToSubgroup {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2

private theorem restrictHom_iterate_coe {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((restrictEndToSubgroup φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private theorem herbrand_trivial_of_surjective_norms {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    hasFiniteTateCohomology (toAdditiveEnd (restrictEndToSubgroup φ W h)) n ∧ herbrandQuotient (toAdditiveEnd (restrictEndToSubgroup φ W h)) n = 1 := by
  have hs0 : Subsingleton (FixedPointsModNorm (toAdditiveEnd (restrictEndToSubgroup φ W h)) n) := by
    suffices hz : ∀ a : FixedPointsModNorm (toAdditiveEnd (restrictEndToSubgroup φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (normSumEnd (toAdditiveEnd (restrictEndToSubgroup φ W h)) n)
      have hx : (1 - toAdditiveEnd (restrictEndToSubgroup φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : restrictEndToSubgroup φ W h u = u := by
        have h2 : u / restrictEndToSubgroup φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have hPhiFix : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 hPhiFix
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (normSumEnd_toAdditive_apply _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [restrictHom_iterate_coe]
      exact hwu
  have hs1 : Subsingleton (oddTateCohomology (toAdditiveEnd (restrictEndToSubgroup φ W h)) n) := by
    suffices hz : ∀ a : oddTateCohomology (toAdditiveEnd (restrictEndToSubgroup φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - toAdditiveEnd (restrictEndToSubgroup φ W h))
      have hx : normSumEnd (toAdditiveEnd (restrictEndToSubgroup φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show normSumEnd (toAdditiveEnd (restrictEndToSubgroup φ W h)) n (x : Additive W) = _ from normSumEnd_toAdditive_apply _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (restrictEndToSubgroup φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [restrictHom_iterate_coe] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / restrictEndToSubgroup φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [herbrandQuotient, Nat.card_of_subsingleton (0 : FixedPointsModNorm (toAdditiveEnd (restrictEndToSubgroup φ W h)) n),
    Nat.card_of_subsingleton (0 : oddTateCohomology (toAdditiveEnd (restrictEndToSubgroup φ W h)) n)]
  norm_num

private theorem herbrand_mul_of_subgroup_quotient {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    hasFiniteTateCohomology (toAdditiveEnd (restrictEndToSubgroup φ W hW)) n →
      hasFiniteTateCohomology (toAdditiveEnd (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        hasFiniteTateCohomology (toAdditiveEnd φ) n ∧ herbrandQuotient (toAdditiveEnd φ) n =
          herbrandQuotient (toAdditiveEnd (restrictEndToSubgroup φ W hW)) n *
            herbrandQuotient (toAdditiveEnd (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : toAdditiveEnd (restrictEndToSubgroup φ W hW) ^ n = 1 :=
    toAdditiveEnd_pow_eq_one _ n fun x => Subtype.ext ((restrictHom_iterate_coe φ W hW n x).trans (hφ x))
  have hB : toAdditiveEnd φ ^ n = 1 := toAdditiveEnd_pow_eq_one φ n hφ
  have hQuotMapIter : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : toAdditiveEnd (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine toAdditiveEnd_pow_eq_one _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [hQuotMapIter, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := herbrandQuotient_mul_of_short_exact (toAdditiveEnd (restrictEndToSubgroup φ W hW)) (toAdditiveEnd φ)
    (toAdditiveEnd (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1

private theorem herbrand_quotient_transfer {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (hasFiniteTateCohomology (toAdditiveEnd (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      hasFiniteTateCohomology (toAdditiveEnd (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    herbrandQuotient (toAdditiveEnd (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      herbrandQuotient (toAdditiveEnd (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (toAdditiveEnd (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      toAdditiveEnd (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := tateCohomology_equiv_of_addEquiv _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold herbrandQuotient
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private theorem tensorNorm_eq_prod_iterates (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (act2 K M F σ)^[i] x = norm2 K M F x := by
  classical
  unfold norm2
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (arithmetic_action_pow σ i x).symm

private theorem unitsAction_iterate_coe (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((arithmeticActionUnits K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (act2 K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem herbrand_localUnits_eq (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    hasFiniteTateCohomology (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      herbrandQuotient (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / primesAboveCount K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := exists_integral_normal_basis K M
  obtain ⟨c, h1, hmul⟩ := exists_localShiftPoint_mul_shift (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have hPlaneAux := mem_periodGraphPlane_iff_sub_one_mem (v := v) α hα c hmul _ hj
  have hPlaneClosed : ∀ u ∈ latticeUnitSubgroup K M v α ((c : ℤ) + 1),
      arithmeticActionUnits K M (v.adicCompletion K) σ u ∈ latticeUnitSubgroup K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [hPlaneAux] at hu ⊢
    have he : ((arithmeticActionUnits K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        act2 K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact localShiftPoint_galois_stable α σ _ _ hu
  have hIterOrderEq : ∀ u, (arithmeticActionUnits K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [unitsAction_iterate_coe, ← arithmetic_action_pow, pow_orderOf_eq_one, arithmetic_action_one2]
  have hSigmaAux := filtered_hilbert90_local_tensor (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ latticeUnitSubgroup K M v α ((c : ℤ) + 1), arithmeticActionUnits K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ latticeUnitSubgroup K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (arithmeticActionUnits K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : act2 K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, hwProp⟩ := hSigmaAux.1 u ((hPlaneAux u).mp hu) hact
    refine ⟨w, (hPlaneAux w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [unitsAction_iterate_coe]
    rw [tensorNorm_eq_prod_iterates K M _ σ hσ]
    exact hwProp
  have hProdRange : ∀ u ∈ latticeUnitSubgroup K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (arithmeticActionUnits K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ latticeUnitSubgroup K M v α ((c : ℤ) + 1), u * arithmeticActionUnits K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : norm2 K M (v.adicCompletion K) u = 1 := by
      rw [← tensorNorm_eq_prod_iterates K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [unitsAction_iterate_coe] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := hSigmaAux.2 u ((hPlaneAux u).mp hu) hn1
    exact ⟨w, (hPlaneAux w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := filtration_unit_subgroup_properties (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, hbSecond, hbThird⟩ := hb
  have hι : ∀ y : Mˣ, arithmeticActionUnits K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show act2 K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      arithmetic_action_tmul]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ latticeUnitSubgroup K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := localUnit_eq_global_mul_deep (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨hOrbitFirst, hOrbitSecond⟩ := herbrand_trivial_of_surjective_norms _ _ hPlaneClosed (orderOf σ) h0 hProdRange
  obtain ⟨hIdealFirst, hIdealSecond⟩ := herbrandQuotient_unit_quotient_eq σ hσ v.asIdeal v.isMaximal _ (hψ σ) hbSecond hbThird
  obtain ⟨hSurjFirst, hSurjSecond⟩ := herbrand_quotient_transfer _ _ hPlaneClosed _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := herbrand_mul_of_subgroup_quotient _ _ hPlaneClosed (orderOf σ) hIterOrderEq hOrbitFirst (hSurjFirst hIdealFirst)
  exact ⟨hfin, by rw [heq, hOrbitSecond, ← hSurjSecond, hIdealSecond, one_mul]⟩

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
