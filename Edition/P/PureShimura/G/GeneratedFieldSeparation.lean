/- Reading edition
Proves the generated field separation statement and constructs finite extensions on which
matrix level conditions force the required valuation congruence relations.
-/

import P.PureShimura.I.IntegralHullAndGaloisLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open Siegel2.IsKeyConsistent (val_eq_one_of_mul_eq_one)

theorem generated_field_separation_holds (theta_values_galois_transform : GaloisConjugationStatement) (aut : Siegel2.F.domainAutomorphismProperties) (fr : explicitStabilizerConstants) : AuxiliaryVanishing := fun D C ζ z m n _ => ⟨0, by
  intro L _ _ _ I T ξ x S X Z ev N Y J g R 𝒮 Γ m₀ l Y' Λ G dt hIntCastMulVec hHomogVal ok O hOneLeIOne hThreeLePow hOneLeCo ι ι' ne
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  obtain ⟨N₁, hNSpec, -, fr⟩ := fr l Y' Λ hHomogVal
  have al : Algebra.IsAlgebraic (baseKernel T) L := dt.mod.basis.isAlgebraic_field
  have : IsAlgClosure (baseKernel T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[baseKernel T] L, ∃ σ : L ≃ₐ[baseKernel T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have hAutStable : ∀ σ : L ≃ₐ[baseKernel T] L, ∀ a ∈ integralClosureSubring T, σ a ∈ integralClosureSubring T := fun σ a => rational_hull_map (σ : L →+* L) (alg_equiv_fixes_var σ)
  obtain ⟨v, hValComap⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[baseKernel T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ integralClosureSubring T, v a ≤ 1 := fun a h => (hValComap a).trans_le ((O.valuation_le_one_iff _).2 (mem_rational_hull_iff.1 (hAutStable σ₂ a h) O hOneLeIOne hThreeLePow))
  have hValN : v N₁ = 1 := val_eq_one_of_mul_eq_one v (le _ (natCast_mem _ _)) (le _ (rat_mem_rational_hull T (N₁ : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hNSpec.ne'), map_one])
  have hBasis := hIntCastMulVec.bas.2
  have w : v (T 0 * intPolyEval T J) = 1 :=
    (hValComap _).trans ((congrArg _ (σ₂.commutes ⟨_, mul_mem (var_mem_adjoin T 0) (aeval_mem (baseKernel T) (var_mem_adjoin T) J)⟩)).trans hOneLeCo)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true), a ∈ integralClosureSubring T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (hAutStable σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← hValComap]; exact e)
  have hXiFixed : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, hSepMem, k, hSepFinal⟩ := hIntCastMulVec.sep σ i e
    have x := lt _ (.inl (.inl ⟨i, rfl⟩)) (hBasis i)
    exact x.ne (val_eq_one_of_mul_eq_one v x.le (le b hSepMem) (by rw [hSepFinal, map_pow, w, one_pow]))
  have hAlgebraic := left_independent_input_proof dt.mod.basis
  obtain ⟨s, hs⟩ := Siegel2.FrobeniusInputs.exists_complex_aut_extending aut G.j (G.j.comp (σ : L →+* L))
  obtain ⟨W, hW⟩ := Siegel2.ValuationGaloisDescent.exists_valuationSubring_comap2 G.j (O.comap (σ₂ : L →+* L))
  have hValLtIff : ∀ a, W.valuation (G.j a) < 1 ↔ v a < 1 := fun a => by rw [← valuation_comap_lt_one_iff, hW, valuation_comap_lt_one_iff, hValComap]; rfl
  have hImageMem : ∀ a ∈ integralClosureSubring T, G.j a ∈ W := fun a h => by
    rw [← ValuationSubring.mem_comap, hW]; exact mem_rational_hull_iff.1 (hAutStable σ₂ a h) O hOneLeIOne hThreeLePow
  have hValEqImage : ∀ a ∈ integralClosureSubring T, v a = 1 → W.valuation (G.j a) = 1 := fun a h e =>
    le_antisymm ((W.valuation_le_one_iff _).2 (hImageMem a h)) (not_lt.1 fun c => ((hValLtIff a).1 c).ne e)
  obtain ⟨P, -, hP⟩ := dt.div
  have hValXi : v (ξ I.z) = 1 := val_eq_one_of_mul_eq_one v (le _ (hBasis _)) (le _ (aeval_mem (integralClosureSubring T) hBasis P))
    (hP ▸ val_eq_one_of_mul_eq_one v (le _ (var_mem_rational_hull T 0)) (le _ (aeval_mem (integralClosureSubring T) (var_mem_rational_hull T) J)) w)
  obtain ⟨Q, q, A, -, -, hQ⟩ := dt.ty.1
  have fU : ∀ j a, σ (G.U j a) = G.U j a := fun j a => by
    obtain ⟨x1, hXFirst, hXSecond⟩ := ok.1.2 j
    obtain ⟨g, hg⟩ := galois_acts_on_theta_by_group theta_values_galois_transform z ok (s := s) (fun i => (hs _).trans (congrArg G.j (hXiFixed i))) j
    replace hg : ∀ a, σ (G.U j a) = G.U j (a.1, g.1 a.2) := fun a => G.j.injective ((hs _).symm.trans (hg a))
    have pm : ∏ c ∈ Q, ξ (I.u j c) ∈ integralClosureSubring T := prod_mem fun c _ => hBasis _
    rw [hg, fr _ x1 _ W hXFirst (by simpa using hValEqImage _ (natCast_mem _ N₁) hValN) (fun c => by rw [← hXSecond c]; exact hImageMem _ (hBasis _)) ⟨Q, q, by
      simpa only [map_prod G.j, ← hXSecond] using hValEqImage _ pm (val_eq_one_of_mul_eq_one v (le _ pm) (le _ (hBasis (I.χ j))) (by
        rw [mul_comm, hQ, map_pow, hValXi, one_pow]))⟩ (g.1 a.2) a.2 fun b => by
      rw [← ok.2 j, ← ok.2 j, ← map_sub, hValLtIff, ← hg (b, a.2)]
      exact lt _ (by cases j; exacts [.inl (.inr ⟨_, rfl⟩), .inr ⟨_, rfl⟩]) (integral_hull_le_of_mem hBasis (mem_integral_closure ok j _))]
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [hXiFixed i, fU _ a, fU _ a]⟩

variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m n m₀ l Y P X Z N : ℕ} {I : BoundedIndexData C m} {Λ : BoxOutputIndex C ζ m₀ l Y} {L : Type} [Field L]
  [CharZero L] [IsAlgClosed L] {G : BoundedRepresentation Λ L} {ξ : Fin m → L} {T : Fin (n + 1) → L} {ev : integralClosureSubring T →+* ℂ} {S : Fin m → ℂ}
theorem exists_finite_extension2 (powAct : ExtendAutomorphismMatchingValuation) {x v v'} {w : ValuationSubring ℂ} (hBasis17 : ImportedModel S X Z T ξ ev N) (ok : G.withinBounds I ξ) (hto : G.IsSpecialization3 I (val ev) x)
    [fd : FiniteDimensional (baseKernel T) (G.K T ξ)] (hValNOne : w.valuation (N : ℂ) = 1)
    (rel : ∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) (t : Bool) (hM : relMatrix I Λ v v' P x S w t) :
    ∃ E : IntermediateField (baseKernel T) L, FiniteDimensional (baseKernel T) E ∧ G.K T ξ ≤ E ∧ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) →
      IsValuationCompatible T E ev w O → (t → ∃ g, IsTranslationBound Λ G.U O g) → SubmoduleModel Λ v v' ξ G.U O t := by
  have le := integral_hull_le_of_mem (Siegel2.uniformHeightOrSubspace.I.coord_mem_integralClosure hBasis17)
  have hN := fun i => (hBasis17.hs i).1
  have hValBound : ∀ E O (k : ℕ), IsValuationCompatible T E ev w O → ∀ a ∈ integralHull ξ, a ∈ E → N ^ k * a ∈ integralHull T → O.valuation (N ^ k * a) < 1 →
      w.valuation (val ev a) < 1 := fun E O k exceptionRateNNReal a h1 h2 h3 h4 => by
    have := exceptionRateNNReal _ h3 (mul_mem (pow_mem (natCast_mem E N) k) h2) h4
    rwa [val_mul52 ev (pow_mem (natCast_mem _ N) k) (le h1), valuation_pow2 ev (natCast_mem _ N), val_natCast2, map_mul, map_pow, hValNOne,
      one_pow, one_mul] at this
  cases t
  swap
  · refine ⟨_, fd, le_rfl, fun O _ exceptionRateNNReal h => (h rfl).imp fun g r => ⟨r, hM g fun a => ?_⟩⟩
    have b := mem_integral_closure ok false a
    have b' := mem_integral_closure ok true (a.1, g.1 a.2)
    obtain ⟨k, hk⟩ := integral_hull_scaled_mem hN (sub_mem b b')
    have := hValBound _ O k exceptionRateNNReal _ (sub_mem b b') (sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨_, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr ⟨_, rfl⟩))) hk (by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O N) k))) (r a))
    rwa [val_sub19 ev (le b) (le b'), hto, hto] at this
  have al : Algebra.IsAlgebraic (baseKernel T) L := hBasis17.basis.isAlgebraic_field
  have v0 : ∀ a ∈ integralHull ξ, val (ev.comp (Subring.inclusion le)) a = val ev a := fun a h => (val_of_cleared_denominator _ h).trans (val_of_cleared_denominator ev (le h)).symm
  obtain ⟨s, hs⟩ := hM L ξ G (ev.comp (Subring.inclusion le)) ok (fun j a => (v0 _ (mem_integral_closure ok j a)).trans (hto j a))
    (fun i => (v0 _ (var_mem_integral_hull ξ i)).trans (hBasis17.ev_eq_matrix_expression i)) rel
  have hRootsFinite := (s.finite_toSet.biUnion fun a _ => (minpoly (baseKernel T) (a : L)).rootSet_finite L).to_subtype
  have hFinDim := IntermediateField.finiteDimensional_adjoin (K := baseKernel T)
    (S := ⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (baseKernel T) (a : L)).rootSet L) fun a _ => (al.isAlgebraic a).isIntegral
  have hAutAdjoin : ∀ τ : L ≃ₐ[baseKernel T] L, ∀ a ∈ s, τ a ∈ IntermediateField.adjoin (baseKernel T)
      (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (baseKernel T) (a : L)).rootSet L) := fun τ a h =>
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion h ((Polynomial.mem_rootSet_of_ne
      (minpoly.ne_zero (al.isAlgebraic _).isIntegral)).2 (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])))
  generalize IntermediateField.adjoin (baseKernel T) (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (baseKernel T) (a : L)).rootSet L) = E at hFinDim hAutAdjoin
  refine ⟨G.K T ξ ⊔ E, inferInstance, le_sup_left, fun O hO exceptionRateNNReal _ g linear_theta_coordinate_comparison => ?_⟩
  obtain ⟨τ, E₀, h1, h2⟩ := exists_automorphism_matching_relations hBasis17.basis (x := Sum.elim ξ (G.U false)) (x' := Sum.elim ξ (Λ.slotDegree g (G.U false)))
    (fun i => let ⟨P, _, e⟩ := hBasis17.poly i
      ⟨MvPolynomial.rename Sum.inl P, by rw [MvPolynomial.aeval_rename]; exact e, by rw [MvPolynomial.aeval_rename]; exact e⟩)
    fun P => (linear_theta_coordinate_comparison P 1).1
  let ψ := (IsLocalRing.residue O).comp ((integralHull T).subtype.codRestrict O fun a => mem_integral_hull_iff.1 a.2 O hO)
  have eqv : ∀ a b : integralHull T, ψ a = ψ b ↔ O.valuation ((a : L) - b) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  obtain ⟨ρ, r1, r2⟩ := powAct _ L _ T E₀ (ψ.comp ((τ : L →+* L).restrict (integralHull T) (integralHull T) fun a h => integral_hull_map _ (alg_equiv_fixes_var τ) h)) ψ hBasis17.basis
    fun a ha => (eqv _ _).2 (by
      obtain ⟨P, Q, e⟩ := h2 a ha
      have := (linear_theta_coordinate_comparison P Q).2 (e ▸ mem_integral_hull_iff.1 a.2 O hO)
      rwa [← (h1 P).1, ← (h1 Q).1, ← map_div₀, ← e] at this)
  have fx : ∀ i, ρ.trans τ (Sum.elim ξ (G.U false) i) = Sum.elim ξ (Λ.slotDegree g (G.U false)) i := fun i => by
    have := h1 (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at this
    rw [AlgEquiv.trans_apply, r1 _ this.2, this.1]
  refine hs (ρ.trans τ).toRingEquiv g (fun i => fx (.inl i)) (fun a ha => ?_) fun a => fx (.inr a)
  obtain ⟨k, hk⟩ := integral_hull_scaled_mem hN a.2
  have b : ρ.trans τ a - a ∈ integralHull ξ := sub_mem (integral_hull_map (ρ.trans τ : L →+* L) (fun i => fx (.inl i)) a.2) a.2
  have e : (N : L) ^ k * (ρ.trans τ a - a) = ρ.trans τ (N ^ k * a) - N ^ k * a := by rw [map_mul, map_pow, map_natCast, mul_sub]
  refine (congrArg w.valuation (v0 _ b)).trans_lt (hValBound _ O k exceptionRateNNReal _ b (le_sup_right (a := G.K T ξ) (sub_mem (hAutAdjoin _ a ha) (hAutAdjoin 1 a ha)))
    (e ▸ sub_mem (integral_hull_map (ρ.trans τ : L →+* L) (alg_equiv_fixes_var _) hk) hk) ?_)
  rw [e]
  have r := r2 _ hk
  rw [val_of_cleared_denominator _ (show ρ (N ^ k * a) ∈ integralHull T from integral_hull_map (ρ : L →+* L) (alg_equiv_fixes_var ρ) hk), val_of_cleared_denominator _ hk] at r
  exact (eqv _ _).1 r

end PureShimura2.H.U
