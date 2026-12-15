/- Reading edition
Proves countability of algebraic numbers and countable subfield closures, and constructs
field automorphisms of ℂ fixing algebraic numbers that move transcendence bases to
algebraically independent conjugates.
-/

import P.PureShimura.A.AnalyticAndGaloisHypotheses
import P.PureShimura.L.LimitFixedSubfields
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.GaloisAutomorphisms
open MvPolynomial Filter Topology LimitFixedSubfields
open Siegel2.F (AlgNumbers definingIdealOver transcendenceRank2 indepModIdeal)

theorem shift {k : Type} [Field k] [Algebra k ℂ] {ι : Type} (v : ι → ℂ) (hWitness : IsTranscendenceBasis k v) (q : ι → k) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : k, σ (algebraMap k ℂ a) = algebraMap k ℂ a) ∧ ∀ i, σ (v i) = v i + algebraMap k ℂ (q i) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hWitness
  let e := hWitness.1.aevalEquiv
  let sh : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k := AlgEquiv.ofAlgHom
    (aeval fun i => X i + C (q i)) (aeval fun i => X i - C (q i)) (by ext i : 1; simp) (by ext i : 1; simp)
  let τ := e.symm.trans (sh.trans e)
  have key : ∀ p, IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv (aeval v p) = aeval v (sh p) := fun p => by
    rw [← hWitness.1.algebraMap_aevalEquiv p, IsAlgClosure.equivOfEquiv_algebraMap, ← hWitness.1.algebraMap_aevalEquiv (sh p)]
    congr 1
    show e (sh (e.symm (e p))) = e (sh p)
    rw [e.symm_apply_apply]
  generalize IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv = σ at key
  refine ⟨σ, fun a => ?_, fun i => ?_⟩
  · have := key (algebraMap _ _ a)
    rwa [sh.commutes, (aeval v).commutes] at this
  · have := key (X i)
    have h1 : sh (X i) = X i + C (q i) := aeval_X _ _
    rwa [h1, map_add, aeval_X, aeval_C] at this

theorem exists_automorphism_perturbing_basis {k : Type} [Field k] [Algebra k ℂ] (hk : ∀ z : ℂ, IsAlgebraic ℚ z → ∃ a, algebraMap k ℂ a = z) {ι : Type} (v : ι → ℂ)
    (hWitness : IsTranscendenceBasis k v) (c : ι → k) {p : (ℂ ≃+* ℂ) → Prop} (hp : ∀ᶠ σ in hProd5, p σ) : ∃ σ, ∃ n : ℕ, p σ ∧
      (∀ z, IsAlgebraic ℚ z → σ z = z) ∧ ∀ i, σ (v i) = v i + 1 / ((n : ℂ) + 1) * algebraMap k ℂ (c i) := by
  choose σ h1 h2 using fun n : ℕ => shift v hWitness fun i => 1 / ((n : k) + 1) * c i
  have h3 : ∀ n i, σ n (v i) = v i + 1 / ((n : ℂ) + 1) * algebraMap k ℂ (c i) := fun n i => by
    have := h2 n i
    rwa [map_mul, map_div₀, map_add, map_one, map_natCast] at this
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    simp
  have hk' : ∀ a : k, algebraMap k ℂ a ∈ HasTaggedMatrixLimit σ := fun a => by
    rw [mem_limitField_iff]; simpa only [h1] using tendsto_const_nhds
  have hvMem : ∀ i, v i ∈ HasTaggedMatrixLimit σ := fun i => by
    rw [mem_limitField_iff]; simpa only [h3, zero_mul, add_zero] using (hq.mul_const (algebraMap k ℂ (c i))).const_add (v i)
  have ha : Algebra.IsAlgebraic (HasTaggedMatrixLimit σ) ℂ := by
    refine isAlgebraic_over_subfield_containing (R := Algebra.adjoin k (Set.range v)) Subtype.val_injective _ ?_ hWitness.isAlgebraic
    rintro ⟨w, hw⟩
    show w ∈ HasTaggedMatrixLimit σ
    induction hw using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hvMem i
    | algebraMap q => exact hk' q
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [hProd5, inf_comm, eventually_inf_principal] at hp
  obtain ⟨b, hb⟩ := (mem_iInf_finite _).1 hp
  obtain ⟨s, hs, hsTendsto⟩ := exists_extension_fixing_finset σ ha b
  have hl : Tendsto s atTop (⨅ w ∈ b, comap (fun σ : ℂ ≃+* ℂ => σ w) (𝓝 w)) :=
    tendsto_iInf.2 fun w => tendsto_iInf.2 fun hw => tendsto_comap_iff.2 (hsTendsto w hw)
  obtain ⟨n, hn⟩ := (hl.eventually hb).exists
  have h4 : ∀ z, IsAlgebraic ℚ z → s n z = z := fun z hz => by
    obtain ⟨a, rfl⟩ := hk z hz
    exact (hs _ (hk' a) n).trans (h1 n a)
  exact ⟨s n, n, hn h4, h4, fun i => (hs _ (hvMem i) n).trans (h3 n i)⟩

theorem mem_algebraicNumbers_iff2 {z : ℂ} : z ∈ AlgNumbers ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff
instance : IsAlgClosed AlgNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem algebraicNumbers_countable : (AlgNumbers : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicNumbers_iff2.1 h
theorem countable_subfield_closure2 {S : Set ℂ} (h : S.Countable) : Countable (Subfield.closure S) := by
  have := h.to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max S).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

theorem algebraicIndependent_of_restrict {R ι : Type} [CommRing R] [Algebra R ℂ] (hi : Function.Injective (algebraMap R ℂ)) (E : Subfield ℂ)
    (h : ∀ r, algebraMap R ℂ r ∈ E) {y : ι → ℂ} (hy : AlgebraicIndependent E y) : AlgebraicIndependent R y := by
  letI : Algebra R E := ((algebraMap R ℂ).codRestrict E h).toAlgebra
  haveI : IsScalarTower R E ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hy.restrictScalars fun a b hab => hi (congrArg Subtype.val hab)

theorem algebraicIndependent_sum_elim2 {ι κ : Type} {E : Subfield ℂ} (hE : AlgNumbers ≤ E) {x : ι → ℂ} {y : κ → ℂ} (hx : AlgebraicIndependent AlgNumbers x) (m : ∀ i, x i ∈ E)
    (hy : AlgebraicIndependent E y) : AlgebraicIndependent AlgNumbers (Sum.elim y x) := by
  refine AlgebraicIndependent.sumElim_iff.2 ⟨hx, algebraicIndependent_of_restrict Subtype.val_injective E ?_ hy⟩
  rintro ⟨w, hw⟩
  show w ∈ E
  induction hw using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact m i
  | algebraMap q => exact hE q.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem swap {ι κ : Type} {x : ι → ℂ} {y : κ → ℂ} (h : AlgebraicIndependent AlgNumbers (Sum.elim y x)) :
    AlgebraicIndependent AlgNumbers (Sum.elim x y) := by
  have := h.comp Sum.swap Sum.swap_leftInverse.injective
  rwa [Sum.elim_swap] at this

theorem exists_aut_indep_conjugate (domainAuto : Siegel2.F.domainAutomorphismProperties) {r : ℕ} {t : Fin r → ℂ} (ht : AlgebraicIndependent AlgNumbers t) {p : (ℂ ≃+* ℂ) → Prop} (hp : ∀ᶠ σ in hProd5, p σ) :
    ∃ σ, p σ ∧ (∀ z ∈ AlgNumbers, σ z = z) ∧ AlgebraicIndependent AlgNumbers (Sum.elim t (σ ∘ t)) := by
  obtain ⟨t', h'⟩ := (domainAuto _ (countable_subfield_closure2 (algebraicNumbers_countable.union (Set.countable_range t)))).2 r
  have h1 := swap (algebraicIndependent_sum_elim2 (fun _ h => Subfield.subset_closure (.inl h)) ht (fun i => Subfield.subset_closure (.inr ⟨i, rfl⟩)) h')
  let k := IntermediateField.adjoin AlgNumbers (Set.range t')
  have h2 : AlgebraicIndependent k t := IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 h1).2
  obtain ⟨T, hT, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range t) h2.to_subtype_range
  let e : Fin r → T := fun m => ⟨t m, hT ⟨m, rfl⟩⟩
  have he : Function.Injective e := fun a b h => ht.injective (congrArg Subtype.val h)
  obtain ⟨σ, n, a1, a2, a3⟩ := exists_automorphism_perturbing_basis (k := k) (fun z hz => ⟨algebraMap AlgNumbers k ⟨z, mem_algebraicNumbers_iff2.2 hz⟩, rfl⟩) _ hb
    (Function.extend e (fun m => ⟨t' m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩) 0) hp
  refine ⟨σ, a1, fun z hz => a2 z (mem_algebraicNumbers_iff2.1 hz), ?_⟩
  have hSigmaT : ∀ m, σ (t m) = t m + 1 / ((n : ℂ) + 1) * t' m := fun m => by
    have := a3 (e m)
    rwa [he.extend_apply] at this
  have q0 : ((n : AlgNumbers) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  let ψ : MvPolynomial (Fin r ⊕ Fin r) AlgNumbers →ₐ[AlgNumbers] MvPolynomial (Fin r ⊕ Fin r) AlgNumbers :=
    aeval (Sum.elim (fun m => X (.inl m)) fun m => X (.inl m) + C ((n : AlgNumbers) + 1)⁻¹ * X (.inr m))
  let ψ' : MvPolynomial (Fin r ⊕ Fin r) AlgNumbers →ₐ[AlgNumbers] MvPolynomial (Fin r ⊕ Fin r) AlgNumbers :=
    aeval (Sum.elim (fun m => X (.inl m)) fun m => C ((n : AlgNumbers) + 1) * (X (.inr m) - X (.inl m)))
  have hLeftInv : ψ'.comp ψ = AlgHom.id _ _ := algHom_ext fun i => by
    rcases i with m | m
    · simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, Sum.elim_inl, AlgHom.id_apply]
    · simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, Sum.elim_inl, Sum.elim_inr, AlgHom.id_apply, map_add (aeval _),
        map_mul (aeval _), aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ q0, map_one, one_mul, add_sub_cancel]
  have hAevalComp : aeval (Sum.elim t (σ ∘ t)) = (aeval (Sum.elim t t')).comp ψ := algHom_ext fun i => by
    rcases i with m | m
    · simp only [ψ, AlgHom.comp_apply, aeval_X, Sum.elim_inl]
    · simp only [ψ, AlgHom.comp_apply, aeval_X, Sum.elim_inl, Sum.elim_inr, map_add (aeval _), map_mul (aeval _), aeval_C,
        Function.comp_apply, hSigmaT]
      rw [map_inv₀, map_add, map_one, map_natCast, one_div]
  rw [AlgebraicIndependent, hAevalComp, AlgHom.coe_comp]
  exact Function.Injective.comp h1 (Function.LeftInverse.injective (f := ψ) (g := ψ') fun a => DFunLike.congr_fun hLeftInv a)

variable {κ : Type} [Fintype κ]
omit [Fintype κ] in
theorem eval_eq_zero_of_mem {L : Set ℂ} {x : κ → ℂ} {P} (h : P ∈ definingIdealOver L x) : eval x P = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun _ a => a.2) h

theorem conj (domainAuto : Siegel2.F.domainAutomorphismProperties) (L : Subfield ℂ) [Countable L] {x x' : κ → ℂ} (h : definingIdealOver L x = definingIdealOver L x') :
    ∃ ρ : ℂ ≃+* ℂ, (∀ z ∈ L, ρ z = z) ∧ ρ ∘ x = x' := by
  have k : ∀ {x x' : κ → ℂ}, definingIdealOver L x = definingIdealOver L x' → ∀ P : MvPolynomial κ L, eval₂Hom L.subtype x P = 0 →
      eval₂Hom L.subtype x' P = 0 := fun h P a => by
    rw [coe_eval₂Hom, eval₂_eq_eval_map] at a ⊢
    exact eval_eq_zero_of_mem (h.le (Ideal.subset_span ⟨fun m => by rw [coeff_map]; exact Subtype.coe_prop _, a⟩))
  let I := RingHom.ker (eval₂Hom L.subtype x)
  haveI : I.IsPrime := RingHom.ker_isPrime _
  let j := RingHom.kerLift (eval₂Hom L.subtype x)
  let j' := Ideal.Quotient.lift I (eval₂Hom L.subtype x') (k h)
  have i' : Function.Injective j' := RingHom.lift_injective_of_ker_le_ideal I _ fun P a => k h.symm P a
  let f : FractionRing (MvPolynomial κ L ⧸ I) →+* ℂ := IsFractionRing.lift (RingHom.kerLift_injective (eval₂Hom L.subtype x))
  let f' : FractionRing (MvPolynomial κ L ⧸ I) →+* ℂ := IsFractionRing.lift i'
  haveI : Countable (MvPolynomial κ L) := (basisMonomials κ L).repr.injective.countable
  haveI : Countable (MvPolynomial κ L ⧸ I) := Ideal.Quotient.mk_surjective.countable
  haveI : Countable (FractionRing (MvPolynomial κ L ⧸ I)) := Function.Surjective.countable
    (f := fun p : (MvPolynomial κ L ⧸ I) × (MvPolynomial κ L ⧸ I) => algebraMap _ _ p.1 / algebraMap _ _ p.2) fun z => by
      obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ L ⧸ I) z
      exact ⟨(a, b), e⟩
  obtain ⟨ρ, hρ⟩ := (domainAuto f.fieldRange f.rangeRestrictFieldEquiv.surjective.countable).1
    (f'.comp f.rangeRestrictFieldEquiv.symm.toRingHom)
  have e : ∀ P, ρ (eval₂Hom L.subtype x P) = eval₂Hom L.subtype x' P := fun P => by
    have a : ρ (f (algebraMap _ _ (Ideal.Quotient.mk I P))) = f' (algebraMap _ _ (Ideal.Quotient.mk I P)) :=
      (hρ (f.rangeRestrictFieldEquiv _)).trans (congrArg f' (f.rangeRestrictFieldEquiv.symm_apply_apply _))
    rwa [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at a
  exact ⟨ρ, fun z hz => by simpa using e (C ⟨z, hz⟩), funext fun i => by simpa using e (X i)⟩

omit [Fintype κ] in
theorem eval_map_ringEquiv2 (σ : ℂ ≃+* ℂ) (x : κ → ℂ) (P : MvPolynomial κ ℂ) : eval (σ ∘ x) (map (σ : ℂ →+* ℂ) P) = σ (eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, a, map_X, eval_X, Function.comp_apply]

omit [Fintype κ] in
theorem eval_comp_of_coeff_fixed {σ : ℂ ≃+* ℂ} (x : κ → ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) :
    eval (σ ∘ x) P = σ (eval x P) := by
  rw [← eval_map_ringEquiv2, show map (σ : ℂ →+* ℂ) P = P from MvPolynomial.ext _ _ fun m => (coeff_map _ _ _).trans (h m)]

omit [Fintype κ] in
theorem gen {σ : ℂ ≃+* ℂ} (h : ∀ z ∈ AlgNumbers, σ z = z) (x : κ → ℂ) : definingIdealOver AlgNumbers (σ ∘ x) = definingIdealOver AlgNumbers x :=
  congrArg Ideal.span (Set.ext fun P => and_congr_right fun a => by rw [eval_comp_of_coeff_fixed x fun m => h _ (a m), map_eq_zero])

theorem change_support_weight_bound (domainAuto : Siegel2.F.domainAutomorphismProperties) (p1 : Siegel2.F.hMulBound6) (k1_2 : Siegel2.F.AdjointPairs) {x x' y : κ → ℂ} (j : Fin (transcendenceRank2 (definingIdealOver AlgNumbers y)) → κ)
    (hx : definingIdealOver AlgNumbers x = definingIdealOver AlgNumbers y) (hx' : definingIdealOver AlgNumbers x' = definingIdealOver AlgNumbers y)
    (one_le_I_two : AlgebraicIndependent AlgNumbers (Sum.elim (x ∘ j) (y ∘ j))) (alpha_add_three_le_two_pow_I_two : AlgebraicIndependent AlgNumbers (Sum.elim (x' ∘ j) (y ∘ j))) :
    ∃ ρ : ℂ ≃+* ℂ, ρ ∘ y = y ∧ ρ ∘ x = x' := by
  let k := IntermediateField.adjoin AlgNumbers (Set.range (y ∘ j))
  let L := (algebraicClosure k ℂ).toSubfield
  have c1 : IsAlgClosed L := (algebraicClosure.isAlgClosure k ℂ).isAlgClosed
  haveI : Countable k := countable_subfield_closure2 ((algebraicNumbers_countable.mono (by rintro _ ⟨a, rfl⟩; exact a.2)).union (Set.countable_range _))
  haveI : Countable L := ((Algebraic.countable k ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h : (L : Set ℂ).Countable).to_subtype
  have pr := (p1 κ AlgNumbers y).1 inferInstance
  have le : AlgNumbers ≤ L := fun z hz => (algebraicClosure k ℂ).algebraMap_mem (algebraMap AlgNumbers k ⟨z, hz⟩)
  have st : ∀ x : κ → ℂ, definingIdealOver AlgNumbers x = definingIdealOver AlgNumbers y → AlgebraicIndependent AlgNumbers (Sum.elim (x ∘ j) (y ∘ j)) →
      definingIdealOver L x = definingIdealOver AlgNumbers y := fun x hx i => by
    have a : AlgebraicIndependent k (x ∘ j) :=
      IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 i).2
    have a' : AlgebraicIndependent L (x ∘ j) := a.extendScalars (algebraicClosure k ℂ)
    have b := (p1 κ L x).1 c1
    refine (eq_of_le_of_not_lt (hx ▸ Ideal.span_mono fun P a => ⟨fun m => le (a.1 m), a.2⟩) fun l => ?_).symm
    exact ((k1_2 κ _ pr).2.2.1 _ b l).not_ge (((k1_2 κ _ b).1 _).2 ⟨j, ((p1 κ L x).2.2 _ j).2 a'⟩)
  obtain ⟨ρ, h1, h2⟩ := conj domainAuto L ((st x hx one_le_I_two).trans (st x' hx' alpha_add_three_le_two_pow_I_two).symm)
  refine ⟨ρ, funext fun i => h1 _ (mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)), h2⟩
  by_contra t
  have a := (((AlgebraicIndependent.sumElim_iff.1 one_le_I_two).1.option_iff_transcendental (y i)).2 t).comp _ (finSuccEquiv _).injective
  refine (Nat.lt_succ_self _).not_ge (((k1_2 κ _ pr).1 _).2 ⟨fun m => (finSuccEquiv _ m).elim i j, ((p1 κ AlgNumbers y).2.2 _ _).2 ?_⟩)
  convert a using 1
  funext m
  simp only [Function.comp_apply]
  cases finSuccEquiv _ m <;> rfl

theorem group_compatibility_of_lifts (domainAuto : Siegel2.F.domainAutomorphismProperties) (a2 : Siegel2.F.GaloisTransitivity) (p1 : Siegel2.F.hMulBound6) (k1_2 : Siegel2.F.AdjointPairs) : compatibleLevelsExist := fun H s h1 h2 => by
  classical
  let b : s → ℂ := Subtype.val
  haveI : Countable AlgNumbers := algebraicNumbers_countable.to_subtype
  have fb : ∀ σ : RingAut ℂ, σ ∘ b = b → σ ∈ H := fun σ h => h1 σ fun z hz => congrFun h ⟨z, hz⟩
  have mv : ∀ ρ ∈ H, ∀ σ : RingAut ℂ, σ ∘ b = ρ ∘ b → σ ∈ H := fun ρ hρ σ h => by
    have := H.mul_mem hρ (fb (ρ⁻¹ * σ) (funext fun i => (congrArg ρ.symm (congrFun h i)).trans (ρ.symm_apply_apply _)))
    rwa [mul_inv_cancel_left] at this
  have fx : ∀ ρ ∈ H, ∀ σ : RingAut ℂ, σ ∘ ρ ∘ b = ρ ∘ b → σ ∈ H := fun ρ hρ σ h => by
    have := H.mul_mem (mv ρ hρ (σ * ρ) h) (H.inv_mem hρ)
    rwa [mul_inv_cancel_right] at this
  have pr := (p1 s AlgNumbers b).1 inferInstance
  obtain ⟨j, hj⟩ := ((k1_2 s _ pr).1 _).1 le_rfl
  have ind : ∀ x : s → ℂ, definingIdealOver AlgNumbers x = definingIdealOver AlgNumbers b → AlgebraicIndependent AlgNumbers (x ∘ j) := fun x h =>
    ((p1 s AlgNumbers x).2.2 _ j).1 fun R a => hj R (h.le a)
  have hFiberEq : ∀ x x' y : s → ℂ, definingIdealOver AlgNumbers x = definingIdealOver AlgNumbers b → definingIdealOver AlgNumbers x' = definingIdealOver AlgNumbers b → definingIdealOver AlgNumbers y = definingIdealOver AlgNumbers b →
      AlgebraicIndependent AlgNumbers (Sum.elim (x ∘ j) (y ∘ j)) → AlgebraicIndependent AlgNumbers (Sum.elim (x' ∘ j) (y ∘ j)) →
      ∃ ρ : ℂ ≃+* ℂ, ρ ∘ y = y ∧ ρ ∘ x = x' := fun x x' y hx hx' hy => by
    clear hj ind
    revert j
    rw [← hy] at hx hx' ⊢
    exact fun j => change_support_weight_bound domainAuto p1 k1_2 j hx hx'
  obtain ⟨σ, s1, s2, hSigmaProp⟩ := exists_aut_indep_conjugate domainAuto (ind b rfl) h2
  have q : ∀ τ : RingAut ℂ, (∀ z ∈ AlgNumbers, τ z = z) → τ ∈ H := fun τ hτ => by
    obtain ⟨t, ht⟩ := (domainAuto _ (countable_subfield_closure2 (algebraicNumbers_countable.union ((Set.countable_range b).union ((Set.countable_range (σ ∘ b)).union
      (Set.countable_range (τ ∘ b))))))).2 (transcendenceRank2 (definingIdealOver AlgNumbers b))
    have le : AlgNumbers ≤ Subfield.closure (AlgNumbers ∪ (Set.range b ∪ (Set.range (σ ∘ b) ∪ Set.range (τ ∘ b)))) :=
      fun _ h => Subfield.subset_closure (.inl h)
    obtain ⟨ρ, r1, r2⟩ := (a2 AlgNumbers inferInstance).1 _ _ t (ind b rfl) (algebraicIndependent_of_restrict Subtype.val_injective _ (fun a => le a.2) ht)
    obtain rfl : (ρ ∘ b) ∘ j = t := funext r2
    obtain ⟨ρ₁, u1, hRhoProp⟩ := hFiberEq b (ρ ∘ b) (σ ∘ b) rfl (gen r1 b) (gen s2 b) hSigmaProp
      (algebraicIndependent_sum_elim2 le (ind _ (gen s2 b)) (fun i => Subfield.subset_closure (.inr (.inr (.inl ⟨_, rfl⟩)))) ht)
    obtain ⟨ρ₂, v1, v2⟩ := hFiberEq b (τ ∘ b) (ρ ∘ b) rfl (gen hτ b) (gen r1 b)
      (swap (algebraicIndependent_sum_elim2 le (ind _ rfl) (fun i => Subfield.subset_closure (.inr (.inl ⟨_, rfl⟩))) ht))
      (swap (algebraicIndependent_sum_elim2 le (ind _ (gen hτ b)) (fun i => Subfield.subset_closure (.inr (.inr (.inr ⟨_, rfl⟩)))) ht))
    exact mv ρ₂ (fx ρ (mv ρ₁ (fx σ s1 ρ₁ u1) ρ hRhoProp.symm) ρ₂ v1) τ v2.symm
  obtain ⟨G, g1, g2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (definingIdealOver AlgNumbers b))
  let T : Set ℂ := ⋃ P ∈ G, (coeffs P : Set ℂ)
  haveI : Finite T := (G.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => by
    obtain ⟨P, a, c⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 c
    exact (mem_algebraicNumbers_iff2.1 ((g1 a).1 m)).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  have one : ∀ τ : ℂ ≃+* ℂ, τ ζ = ζ → ∀ P ∈ definingIdealOver AlgNumbers b, eval (τ ∘ b) P = 0 := fun τ hτ P hP => by
    have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
      have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => rw [hx]; exact hτ
      | algebraMap q => simp
      | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
      | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
      | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
    refine (Ideal.span_le (I := RingHom.ker (eval (τ ∘ b)))).2 (fun Q a => ?_) (g2.le hP)
    show eval _ Q = 0
    rw [eval_comp_of_coeff_fixed b fun m => ?_, (g1 a).2, map_zero]
    by_cases z : Q.coeff m = 0
    · rw [z, map_zero]
    · exact f ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_biUnion a (coeff_mem_coeffs m z))⟩
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ => ?_⟩
  obtain ⟨ρ, r1, r2⟩ := conj domainAuto AlgNumbers (x := b) (x' := τ ∘ b) (congrArg Ideal.span (Set.ext fun P => and_congr_right fun a =>
    ⟨fun c => one τ hτ P (Ideal.subset_span ⟨a, c⟩), fun c => by
      have := one τ.symm (τ.symm_apply_eq.2 hτ.symm) (map (τ.symm : ℂ →+* ℂ) P) (Ideal.subset_span ⟨fun m => by
        rw [coeff_map]; exact mem_algebraicNumbers_iff2.2 ((mem_algebraicNumbers_iff2.1 (a m)).algHom (τ.symm : ℂ →+* ℂ).toRatAlgHom), by
        have e := eval_map_ringEquiv2 τ.symm (τ ∘ b) P
        rwa [c, map_zero, show τ.symm ∘ τ ∘ b = b from funext fun i => τ.symm_apply_apply _] at e⟩)
      rwa [eval_map_ringEquiv2, map_eq_zero] at this⟩))
  exact mv ρ (q ρ r1) τ r2.symm

end PureShimura2.scaleFactor5.GaloisAutomorphisms
