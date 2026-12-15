/- Reading edition
Defines rational polynomial evaluation at a transcendence family and studies the integral
closure it generates, showing algebraic numbers lie inside, maps restrict integrally, and
complex embeddings extend compatibly through integral extensions.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.Siegel.D.DifferentialOperatorValuationEstimates
import P.Siegel.H.HolomorphicFormsAndPolynomialDerivatives

set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.encodedChartWitness
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def polyEval2 (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem polyEval_X (i : σ) : polyEval2 T (X i) = T i := by simp [polyEval2]

@[simp] theorem polyEval_C (q : ℚ) : polyEval2 T (C q) = q := by simp [polyEval2]

theorem polyEval_mem_of_gens_mem {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : polyEval2 T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [polyEval_C]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, polyEval_X]; exact mul_mem hp (h1 i)

theorem mem_closure_iff_isIntegralElem {a : L} : a ∈ integralClosureSubring T ↔ (polyEval2 T).IsIntegralElem a := by
  rw [mem_rational_hull_iff, mem_all_valuation_iff_integral]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (polyEval_mem_of_gens_mem O h1 h2)⟩

theorem ringHom_ext2 {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem isIntegralElem_of_comp_injective {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem isIntegralElem_comp {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def adjoinRingHom (T : σ → L) : MvPolynomial σ ℚ →+* integralClosureSubring T := (polyEval2 T).codRestrict _ (polyEval_mem_of_gens_mem _ (var_mem_rational_hull T) (rat_mem_rational_hull T))

theorem polyEvalToClosure_isIntegral : (adjoinRingHom T).IsIntegral := fun a =>
  isIntegralElem_of_comp_injective (i := (integralClosureSubring T).subtype) Subtype.val_injective (mem_closure_iff_isIntegralElem.1 a.2)

theorem comp_polyEvalToClosure_eq {F : Type} [Field F] [CharZero F] (φ : integralClosureSubring T →+* F) :
    φ.comp (adjoinRingHom T) = polyEval2 fun i => val φ (T i) :=
  ringHom_ext2 fun i => by
    rw [polyEval_X, val_of_cleared_denominator φ (var_mem_rational_hull T i)]
    exact congrArg φ (Subtype.ext (polyEval_X i))

theorem val_polyEval_eq {F : Type} [Field F] [CharZero F] (φ : integralClosureSubring T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (polyEval2 T f) = polyEval2 (fun i => val φ (T i)) f := by
  rw [← comp_polyEvalToClosure_eq]; exact val_of_cleared_denominator φ (adjoinRingHom T f).2

theorem eval_specialization_eq_zero {F : Type} [Field F] [CharZero F] (φ : integralClosureSubring T →+* F) {a : L} (ha : a ∈ integralClosureSubring T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (polyEval2 T) a = 0) :
    p.eval₂ (polyEval2 fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (adjoinRingHom T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (adjoinRingHom T) (integralClosureSubring T).subtype _).trans h)
  rw [← comp_polyEvalToClosure_eq, val_of_cleared_denominator φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem mem_closure_of_isAlgebraic {a : L} (h : IsAlgebraic ℚ a) : a ∈ integralClosureSubring T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact mem_ic_of_monic_root (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact rat_mem_rational_hull T _)
    (by rwa [Polynomial.eval_map])

theorem injective_of_integral_comp_injective {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem exists_extension5 {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : integralClosureSubring T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ integralClosureSubring T, j a = val φ a := by
  have hinj : Function.Injective φ := injective_of_integral_comp_injective polyEvalToClosure_isIntegral φ (by rw [comp_polyEvalToClosure_eq]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ integralClosureSubring T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (adjoinRingHom T f).2
  haveI : IsFractionRing (integralClosureSubring T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, mem_ic_of_monic_root (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [val_of_cleared_denominator φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem exists_lift_of_range_le {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem exists_mem_closure_of_integral {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (polyEval2 T)).IsIntegralElem x) :
    ∃ a ∈ integralClosureSubring T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (polyEval2 T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, mem_closure_iff_isIntegralElem.2 (isIntegralElem_of_comp_injective j.injective h), rfl⟩

theorem exists_algEquiv_compose {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[baseKernel T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (baseKernel T) L) = j.comp (algebraMap (baseKernel T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := exists_lift_of_range_le j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := baseKernel T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (baseKernel T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[baseKernel T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem integral_values_lift_and_extend (hE : ResiduePowerLifting) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (embedding6 : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp embedding6 = j.comp (polyEval2 T)) :
    (∀ b, embedding6.IsIntegralElem b → ∃ a ∈ integralClosureSubring T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : integralClosureSubring T →+* ℂ,
      ∀ b, embedding6.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, embedding6.IsIntegralElem b → ∃ a ∈ integralClosureSubring T, j a = e₀ b := fun b hb => exists_mem_closure_of_integral j (hj ▸ isIntegralElem_comp e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := embedding6.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let integralMap : MvPolynomial σ ℚ →+* B := embedding6.codRestrict B fun f => embedding6.isIntegralElem_map
  have hB : integralMap.IsIntegral := fun b => isIntegralElem_of_comp_injective (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := injective_of_integral_comp_injective hB _ (by
    show Function.Injective (e₀.comp embedding6)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (integralClosureSubring T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := exists_lift_of_range_le _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp integralMap = adjoinRingHom T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (integralClosureSubring T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top integralMap ι (hc ▸ polyEvalToClosure_isIntegral)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, val_of_cleared_denominator ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem isIntegralElem_of_fourth_power_relation {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (embedding6 : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, embedding6.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    embedding6.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine isIntegralElem_of_comp_injective (i := i) (IsFractionRing.injective _ _) ((mem_all_valuation_iff_integral _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((mem_all_valuation_iff_integral _).1 (isIntegralElem_comp i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end Siegel2.uniformHeightOrSubspace.encodedChartWitness
