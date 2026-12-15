/- Reading edition
Reduces a product expansion property for transcendental field towers defined by a
polynomial relation to coefficient fields of bounded transcendence degree, using degree
preservation, height estimates and transfer along field embeddings.
-/

import P.AdditionalResults.G.GeneralTypeDescentAndProducts
import P.AdditionalResults.I.IntermediateFieldsAndOrbitDegreeBounds
import P.UniformPoints.R.RationalFunctionFiberFiniteness
import P.UniformPoints.I.IteratedAckermannBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ReductionAndGaloisComparison.V
open IntermediateField GT BoundContext Set UniformBounds2 UniformBounds2.GeneralTypeDescentAndProducts Module
open MvPolynomial (aeval totalDegree optionEquivLeft)
open Fintype (card)
theorem discriminant_estimates_le_bound {s S C : ℕ} (e : S = (s + 1) ^ (s + 1)) (h : C ≤ W.ackIterate 6 (100 ^ 3 * (S + 1)) S) : C ≤ ack 8 (s + 1) := by
  obtain ⟨a1, a2⟩ := W.hundred_le_lam (k := 6) (x := s) le_rfl
  have a3 := (W.hundred_le_lam (k := 6) (x := ack 6 s) le_rfl).1
  have hAckIterateLe : ack 6 (ack 6 s) ≤ ack 8 s := ((ack_mono_right 6 (ack_mono_left s (by omega))).trans_eq (ack_succ_succ 6 s).symm).trans (ack_succ_right_le_ack_succ_left 7 s)
  refine (h.trans W.ack_iterate_le_ack_succ).trans ((ack_mono_right 7 (le_trans ?_ (a3.trans hAckIterateLe))).trans_eq (ack_succ_succ 7 s).symm)
  have hSLeAck : S ≤ ack 6 s := e.trans_le (((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans a1)
  generalize ack 6 s = A at a2 hSLeAck ⊢
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 + 1 ≤ A + 2 by omega))
  have := Nat.mul_le_mul_right (A + 2) (Nat.pow_le_pow_left (show 250 ≤ A + 2 by omega) 3)
  rw [pow_succ (A + 2)]
  omega
variable {q k F K Ω R Ω' R' σ τ κ : Type} [Field q] [Field k] [Field F] [Field K] [Field Ω] [Field R] [Field Ω'] [Field R'] {s : ℕ}
theorem ev [Algebra k R] [Algebra F R'] (j : R →+* R') (f : k →+* F) (hc : ∀ c, j (algebraMap k R c) = algebraMap F R' (f c)) (x : σ → R) (P : MvPolynomial σ k) :
    aeval (j ∘ x) (MvPolynomial.map f P) = j (aeval x P) := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, show (algebraMap F R').comp f = j.comp (algebraMap k R) from RingHom.ext fun c => (hc c).symm]
  rfl
theorem degree4 (f : k →+* F) (P : MvPolynomial σ k) : (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  rw [totalDegree, totalDegree, MvPolynomial.support_map_of_injective P f.injective]
variable [Fintype σ] [Fintype τ] [Fintype κ]
theorem exists_field_of_definition_trdeg_le [Algebra q k] (P : MvPolynomial σ k) (l : P.totalDegree ≤ s) : ∃ (k₀ : IntermediateField q k) (P₀ : MvPolynomial σ k₀), FinitelyGeneratedExtension q k₀ ∧
    Algebra.trdeg q k₀ ≤ ((s + 1) ^ card σ : ℕ) ∧ MvPolynomial.map (algebraMap k₀ k) P₀ = P := by
  classical
  let E := adjoin q (range fun α : P.support => P.coeff α)
  let c : P.support → E := fun α => ⟨P.coeff α, subset_adjoin _ _ ⟨α, rfl⟩⟩
  have top : adjoin q (range c) = ⊤ := adjoin_eq_top_of_le E _ (adjoin.mono _ _ _ (range_subset_iff.2 fun α => ⟨c α, ⟨α, rfl⟩, rfl⟩))
  obtain ⟨P₀, e⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap E k) (x := P)).2 fun a m => by
    obtain ⟨α, u, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 m
    exact ⟨c ⟨α, u⟩, rfl⟩
  have := FieldTensorLift.isAlgebraic_of_adjoin_eq_top2 (Algebra.adjoin q (range c)) top fun x m => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin m⟩ : Algebra.adjoin q (range c))
  refine ⟨E, P₀, show (⊤ : IntermediateField q E).FG from top ▸ fg_adjoin_of_finite (finite_range c),
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk q (range c)).trans (Cardinal.mk_range_le.trans ?_), e⟩
  rw [Cardinal.mk_coe_finset, Nat.cast_le]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (s + 1)) (fun α : σ →₀ ℕ => (α : σ → ℕ)) (fun α m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans l)))) DFunLike.coe_injective.injOn).trans_eq ?_
  simp
section
variable [Algebra k K] {z : σ → K}
theorem valuation_aeval_le_height_pow {O : ValuationSubring K} (o : Over k O) {p : MvPolynomial σ k} (l : p.totalDegree ≤ s) : O.valuation (aeval z p) ≤ ht z O ^ s := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine O.valuation.map_sum_le fun α m => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (valuation_le_inv_height z O i) _)).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (one_le_height7 z O) (((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (MvPolynomial.le_totalDegree m)).trans l)
theorem basis_finrank_and_height_of_relation {θ : K} {P : MvPolynomial (Option σ) k} (algebraic_independent_generators : AlgebraicIndependent k z) (top : adjoin k (range fun o : Option σ => o.elim θ z) = ⊤) (p0 : P ≠ 0)
    (e : aeval (fun o : Option σ => o.elim θ z) P = 0) (l : P.totalDegree ≤ s) : IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧ adjoin k (insert θ (range z)) = ⊤ ∧
      ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![θ] O ≤ ht z O ^ s := by
  rw [Specialization18.S.opt] at e
  have q0 : optionEquivLeft k σ P ≠ 0 := (EmbeddingLike.map_ne_zero_iff).2 p0
  have hOptionDegreeLe : (optionEquivLeft k σ P).natDegree ≤ s := (MvPolynomial.natDegree_optionEquivLeft _ P).trans_le ((MvPolynomial.degreeOf_le_totalDegree P _).trans l)
  have hCoeffTotalDegreeLe := fun i => (MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ P i).trans l
  generalize optionEquivLeft k σ P = Q at e q0 hOptionDegreeLe hCoeffTotalDegreeLe
  let ψ : MvPolynomial σ k →+* adjoin k (range z) := (aeval z).toRingHom.codRestrict _ fun p => algebra_adjoin_le_adjoin _ _ ((Algebra.adjoin_range_eq_range_aeval k z).ge ⟨p, rfl⟩)
  have c0 : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff fun a b h => algebraic_independent_generators (congrArg Subtype.val h)).2 q0
  have c1 : Polynomial.aeval θ (Q.map ψ) = 0 := (Polynomial.eval₂_map _ _ _).trans e
  have al : IsAlgebraic (adjoin k (range z)) θ := ⟨_, c0, c1⟩
  have t1 : adjoin (adjoin k (range z)) {θ} = ⊤ := top_unique ((adjoin_eq_top_of_adjoin_eq_top k top).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (Option.forall.2
    ⟨subset_adjoin _ _ rfl, fun i => IntermediateField.algebraMap_mem _ (⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (range z))⟩))))
  refine ⟨algebraic_independent_generators.isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.isAlgebraic_of_adjoin_eq_top2 _ top (forall_mem_range.2 (Option.forall.2 ⟨isAlgebraic_adjoin_iff.1 al, fun i =>
    isAlgebraic_adjoin_iff.1 (isAlgebraic_of_mem_intermediateField (subset_adjoin _ _ ⟨i, rfl⟩))⟩))), ?_, top_unique (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 (Option.forall.2
      ⟨.inl rfl, fun i => .inr ⟨i, rfl⟩⟩)))), aeval z Q.leadingCoeff, fun h => Polynomial.leadingCoeff_ne_zero.2 q0 (algebraic_independent_generators (h.trans (map_zero _).symm)), fun O o => ?_⟩
  · rw [← finrank_top', ← t1, adjoin.finrank al.isIntegral]
    exact ((Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ θ c0 c1)).trans Polynomial.natDegree_map_le).trans hOptionDegreeLe
  obtain ⟨β, m, hBetaSpec, h⟩ := exists_mem_valuation_eq_height ![θ] O
  have h1 := (one_le_height7 ![θ] O).trans_eq h.symm
  rw [← h]
  rcases m with rfl | ⟨i, rfl⟩
  · rw [map_one, mul_one]
    exact valuation_aeval_le_height_pow o (hCoeffTotalDegreeLe _)
  rw [Matrix.cons_val_fin_one] at h1 ⊢
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation θ ^ Q.natDegree) ?_ (pow_pos (zero_lt_one.trans_le h1) _)
  rw [mul_right_comm, ← map_pow, ← map_mul, ← map_mul]
  refine (congrArg (fun a => O.valuation (a * θ)) e).ge.trans ?_
  rw [neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine O.valuation.map_sum_le fun i m => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (valuation_aeval_le_height_pow o (hCoeffTotalDegreeLe i)) (pow_le_pow_right₀ h1 (Finset.mem_range.1 m))
end
variable [Algebra Ω R]
abbrev extendedGenerators2 (t : τ → Ω) (y : κ → R) (θ : R) : Option (τ ⊕ κ) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) y))
structure Datum2 [Algebra k Ω] [Algebra k R] (t : τ → Ω) (y : κ → R) (θ : R) (P : MvPolynomial (Option (τ ⊕ κ)) k) : Prop where
  indepT : AlgebraicIndependent k t
  yi : AlgebraicIndependent Ω y
  top : adjoin k (range (extendedGenerators2 t y θ)) = ⊤
  ne : P ≠ 0
  ev : aeval (extendedGenerators2 t y θ) P = 0
variable [Algebra k Ω] [Algebra k R] [IsScalarTower k Ω R] {t : τ → Ω} {y : κ → R} {θ : R} {P : MvPolynomial (Option (τ ⊕ κ)) k}
omit [Fintype τ] [Fintype κ] in
theorem Datum2.algebraic_independent_generators (h : Datum2 t y θ P) : AlgebraicIndependent k (Sum.elim (algebraMap Ω R ∘ t) y) := by
  have := (h.indepT.sumElim_comp h.yi).comp Sum.swap Sum.swap_leftInverse.injective
  rwa [Sum.elim_swap] at this
theorem Datum2.vertexProduct (h : Datum2 t y θ P) : IsTranscendenceBasis k t ∧ IsTranscendenceBasis Ω y ∧ FinitelyGeneratedExtension k Ω ∧ FinitelyGeneratedExtension Ω R := by
  have e := (trdeg_add_eq k Ω (A := R)).trans (basis_finrank_and_height_of_relation h.algebraic_independent_generators h.top h.ne h.ev le_rfl).1.cardinalMk_eq_trdeg.symm
  have a := h.indepT.cardinalMk_le_trdeg
  have b := h.yi.cardinalMk_le_trdeg
  have f : FinitelyGeneratedExtension k R := show (⊤ : IntermediateField k R).FG from h.top ▸ fg_adjoin_of_finite (finite_range _)
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at e
  refine ⟨h.indepT.isTranscendenceBasis_of_trdeg_le_of_finite ((Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite κ)).1 ((add_le_add le_rfl b).trans_eq e)),
    h.yi.isTranscendenceBasis_of_trdeg_le_of_finite ((Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite τ)).1
      ((add_le_add le_rfl a).trans_eq ((add_comm _ _).trans (e.trans (add_comm _ _))))), ?_, f.top Ω⟩
  have := essFiniteType_iff.2 (GT.IntermediateFieldTheory.fg_of_le_of_fg (le_top (a := (⊤ : IntermediateField k Ω).map (IsScalarTower.toAlgHom k Ω R))) f)
  exact essFiniteType_iff.1 (Algebra.EssFiniteType.of_surjective ((⊤ : IntermediateField k Ω).equivMap (IsScalarTower.toAlgHom k Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
theorem Datum2.up [Algebra k F] [Algebra F Ω'] [Algebra Ω' R'] [Algebra F R'] [IsScalarTower F Ω' R'] [Algebra k Ω'] [IsScalarTower k F Ω'] [Algebra Ω Ω'] [Algebra Ω R'] [IsScalarTower Ω Ω' R']
    {j₀ : Ω →ₐ[k] Ω'} {j : R →ₐ[Ω] R'} (e : ∀ a, algebraMap Ω Ω' a = j₀ a) (f₀ : GridBoundary F j₀) (f₁ : GridBoundary Ω' j) (h : Datum2 t y θ P) :
    Datum2 (j₀ ∘ t) (j ∘ y) (j θ) (MvPolynomial.map (algebraMap k F) P) := by
  have e1 : ∀ a, j (algebraMap Ω R a) = algebraMap Ω' R' (j₀ a) := fun a => by rw [j.commutes, ← e, ← IsScalarTower.algebraMap_apply]
  have e2 : ∀ c, j (algebraMap k R c) = algebraMap F R' (algebraMap k F c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k Ω R, e1, j₀.commutes, IsScalarTower.algebraMap_apply k F Ω', ← IsScalarTower.algebraMap_apply]
  have ex : extendedGenerators2 (j₀ ∘ t) (j ∘ y) (j θ) = (j : R →+* R') ∘ extendedGenerators2 t y θ := funext fun o => by
    rcases o with _ | i | i
    exacts [rfl, (e1 _).symm, rfl]
  refine ⟨(transcendence_basis_map_of_generic f₀ h.vertexProduct.1).1, (transcendence_basis_map_of_generic f₁ h.vertexProduct.2.1).1, ?_, fun z => h.ne (MvPolynomial.map_injective _ (algebraMap k F).injective (z.trans (map_zero _).symm)), ?_⟩
  all_goals rw [ex]
  · obtain ⟨E, hE⟩ : ∃ E, E = adjoin F (range ((j : R →+* R') ∘ extendedGenerators2 t y θ)) := ⟨_, rfl⟩
    have m1 : ∀ r, j r ∈ E := fun r => map_mem_of_mem_adjoin4 (j : R →+* R') E.toSubfield (fun c => (e2 c).symm ▸ E.algebraMap_mem _)
      (forall_mem_range.2 fun o => hE.ge (subset_adjoin _ _ ⟨o, rfl⟩)) (h.top.ge mem_top)
    have hMapMemE : ∀ w, algebraMap Ω' R' w ∈ E := fun w => map_mem_of_mem_adjoin4 (algebraMap Ω' R') E.toSubfield (fun c => IsScalarTower.algebraMap_apply F Ω' R' c ▸ E.algebraMap_mem c)
      (forall_mem_range.2 fun a => e1 a ▸ m1 _) (f₀.1.ge mem_top)
    exact hE ▸ top_unique fun a _ => map_mem_of_mem_adjoin4 (RingHom.id _) E.toSubfield hMapMemE (forall_mem_range.2 m1) (f₁.1.ge mem_top)
  · rw [V.ev (j : R →+* R') _ e2, h.ev, map_zero]
theorem Datum2.down2 [Algebra q k] [Algebra q Ω] [Algebra q R] [IsScalarTower q k Ω] [IsScalarTower q Ω R] {P₀ : MvPolynomial (Option (τ ⊕ κ)) q} (h : Datum2 t y θ (MvPolynomial.map (algebraMap q k) P₀))
    (interp : FinitenessOverClosure Ω R) : ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R) (t₀ : τ → Ω₀) (y₀ : κ → R₀) (baseTheta : R₀), Datum2 t₀ y₀ baseTheta P₀ ∧ GridBoundary Ω R₀.val ∧ FinitenessOverClosure Ω₀ R₀ := by
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ adjoin q (range (extendedGenerators2 t y θ)) :=
    ⟨(adjoin q (range (extendedGenerators2 t y θ))).comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  obtain ⟨R₀, h₁⟩ : ∃ R₀ : IntermediateField Ω₀ R, ∀ a, a ∈ R₀ ↔ a ∈ adjoin q (range (extendedGenerators2 t y θ)) :=
    ⟨(adjoin q (range (extendedGenerators2 t y θ))).toSubfield.toIntermediateField fun c => (h₀ c.1).1 c.2, fun _ => Iff.rfl⟩
  have m := fun o => subset_adjoin q _ (mem_range_self (f := extendedGenerators2 t y θ) o)
  let t₀ : τ → Ω₀ := fun i => ⟨t i, (h₀ _).2 (m (some (.inl i)))⟩
  let y₀ : κ → R₀ := fun i => ⟨y i, (h₁ _).2 (m (some (.inr i)))⟩
  let baseTheta : R₀ := ⟨θ, (h₁ _).2 (m none)⟩
  have ex : (R₀.val : R₀ →+* R) ∘ extendedGenerators2 t₀ y₀ baseTheta = extendedGenerators2 t y θ := funext fun o => by
    rcases o with _ | i | i <;> rfl
  have d : Datum2 t₀ y₀ baseTheta P₀ := ⟨.of_comp Ω₀.val (h.indepT.restrictScalars (algebraMap q k).injective), .of_comp R₀.val (h.yi.restrictScalars (algebraMap Ω₀ Ω).injective),
    top_unique fun a _ => by
      obtain ⟨b, u, v⟩ := (adjoin_map q (range (extendedGenerators2 t₀ y₀ baseTheta)) (R₀.val.restrictScalars q)).ge (show a.1 ∈ _ by
        rw [← range_comp]
        exact (congrArg (fun f => a.1 ∈ adjoin q (range f)) ex).mpr ((h₁ _).1 a.2))
      exact (Subtype.ext v : b = a) ▸ u,
    fun z => h.ne (by rw [z, map_zero]), (R₀.val : R₀ →+* R).injective (by
      rw [← V.ev (R₀.val : R₀ →+* R) (algebraMap q k) fun c => (IsScalarTower.algebraMap_apply q Ω R c).trans (by
        rw [IsScalarTower.algebraMap_apply q k Ω, ← IsScalarTower.algebraMap_apply]), ex, h.ev, map_zero])⟩
  refine ⟨Ω₀, R₀, t₀, y₀, baseTheta, d, ⟨top_unique ((adjoin_eq_top_of_adjoin_eq_top k h.top).ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun o => ⟨⟨_, (h₁ _).2 (m o)⟩, rfl⟩))),
    h.vertexProduct.2.1.cardinalMk_eq_trdeg.symm.trans d.vertexProduct.2.1.cardinalMk_eq_trdeg⟩, fun a al => ?_⟩
  obtain ⟨x, hx⟩ := mem_bot.1 (interp a ((al.algebraMap (A := R)).tower_top Ω))
  exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ (h₁ _).1 a.2)⟩, Subtype.ext hx⟩
variable (k Ω R) in
abbrev HasGeneralTypeSubfieldInPower (n : ℕ) : Prop := ForAllIndependentEmbeddings k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType2 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
variable (k Ω R) in
def HasGeneralTypeModelInPower (n : ℕ) : Prop := ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), IsIndependentCompositum ι ∧ ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →+* L),
  (∀ x, c (algebraMap k C x) = algebraMap Ω L (algebraMap k Ω x)) ∧ GeneralType2 k C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a
variable (sub : GeneralTypeStableUnderBaseChange) (down : GeneralTypeDescends) (toTensor2 : BaseChangeProperties2) (pow : GenericCompositumExists) (cmp : UniformBounds2.HolomorphicCoordinateHeightComparison) (is_galois_of_algebraic_alg_closed : GeneralTypeSubfieldsBoundedByDescent) {n : ℕ}
section
omit [Algebra k R] [IsScalarTower k Ω R]
include pow
theorem general_type_model_of_subfield [CharZero Ω] (f : FinitelyGeneratedExtension Ω R) (h : HasGeneralTypeSubfieldInPower k Ω R n) : HasGeneralTypeModelInPower k Ω R n := by
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R f (Fin n)
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨W, g, a⟩ := h L ι p
  refine ⟨L, _, _, ι, p, W, _, _, algebraMap W L, fun _ => rfl, g, ?_⟩
  rw [show range (algebraMap W L) = W from Subtype.range_coe]
  exact a.isAlgebraic
include sub cmp
theorem all {Ω₀ R₀ : Type} [Field Ω₀] [Field R₀] [CharZero q] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : UniformBounds2.GridBoundary Ω j) (f₀ : FinitelyGeneratedExtension Ω₀ R₀) (hDescent4 : FinitenessOverClosure Ω₀ R₀)
    (f : FinitelyGeneratedExtension Ω R) (interp : FinitenessOverClosure Ω R) (n0 : 0 < n) (h : HasGeneralTypeModelInPower q Ω₀ R₀ n) {n' : ℕ} (le : n ≤ n') : HasGeneralTypeSubfieldInPower k Ω R n' := by
  have := charZero_of_algebra q k
  have := charZero_of_algebra q Ω₀
  have := charZero_of_algebra k Ω
  obtain ⟨L₀, _, _, ι₀, p₀, C, _, _, c, hc, hCMem9, al⟩ := h
  intro L _ _ _ _ ι p
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := exists_free_compositum (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R f interp L _ ι p).2.2.2.1 κ _ (transcendence_basis_map_of_generic fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ hDescent4 L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := isAlgebraic_of_mem_intermediateField (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => valuation_det_le_pow_finrank sub (β e) hCMem9, ⟨fun a => isAlgebraic_map_of_mem_adjoin (RingHom.id L) h1 (fun b m => ?_) ((adjoin_ranges_eq_top_of_full_family p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine isAlgebraic_map_of_mem_adjoin (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    isAlgebraic_map_of_isAlgebraic ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => isAlgebraic_map_of_mem_adjoin (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => isAlgebraic_of_mem_intermediateField (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end
def On2 (P : MvPolynomial (Option (τ ⊕ κ)) k) (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] [Algebra k Ω], Prop) : Prop :=
  ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] [Algebra k Ω] [Algebra k R] [IsScalarTower k Ω R] (t : τ → Ω) (y : κ → R) θ, Datum2 t y θ P → FinitenessOverClosure Ω R → GeneralType2 Ω R → Q Ω R
include sub down toTensor2 pow is_galois_of_algebraic_alg_closed in
theorem general_type_model_of_algebraic_closure [CharZero k] [Algebra k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] (hn : On2 (MvPolynomial.map (algebraMap k F) P) fun Ω R _ _ _ _ => HasGeneralTypeSubfieldInPower F Ω R n) :
    On2 P fun Ω R _ _ _ _ => HasGeneralTypeModelInPower k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d interp g
  have := charZero_of_algebra k Ω
  obtain ⟨-, hy, f, -⟩ := d.vertexProduct
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := toTensor2.2 k Ω f F
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := charZero_of_algebra k Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := toTensor2.2 Ω R g.1 Ω'
  let _ : Algebra F R' := ((algebraMap Ω' R').comp (algebraMap F Ω')).toAlgebra
  have : IsScalarTower F Ω' R' := .of_algebraMap_eq fun _ => rfl
  have hFgExtR : FinitelyGeneratedExtension Ω' R' := fg_of_adjoin_range_eq_top3 j₁ g.1 f₁.1
  have hExtSpec := (toTensor2.1 Ω Ω' R' R j₁ g.1 interp f₁).1
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' hFgExtR (Fin n)
  let _ : Algebra F L' := ((algebraMap Ω' L').comp (algebraMap F Ω')).toAlgebra
  have : IsScalarTower F Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra k L' := ((algebraMap Ω' L').comp (algebraMap k Ω')).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply k F Ω' c)
  have : IsScalarTower k Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, hWSpec, hWConclusion⟩ := hn Ω' R' _ _ _ (d.up (fun _ => rfl) f₀ f₁) hExtSpec (rightEmbeddedSubgroup sub j₁ g f₁.1) L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := exists_free_compositum (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' hFgExtR hExtSpec L' _ ι' p').2.2.2.1 κ _ (transcendence_basis_map_of_generic f₁ hy)).1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin F (range (v.restrictScalars k)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin F (range (v.restrictScalars k)) := map_mem_of_mem_adjoin4 (algebraMap Ω' L') (adjoin F (range (v.restrictScalars k))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => map_mem_of_mem_adjoin4 (RingHom.id _) (adjoin F (range (v.restrictScalars k))).toSubfield m1 (fun b m => ?_) ((adjoin_ranges_eq_top_of_full_family p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact map_mem_of_mem_adjoin4 (ι' i : R' →+* L') (adjoin F (range (v.restrictScalars k))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin F (range (v.restrictScalars k)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, hCMem9, le⟩ := exists_general_type_descent down is_galois_of_algebraic_alg_closed (f.trans (pow.2 Ω R g.1 interp L _ ι p).1) (v.restrictScalars k) top W hWSpec
  refine ⟨L, _, _, ι, p, C, _, _, c, c.commutes, hCMem9, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (isAlgebraic_of_mem_intermediateField h).algebraMap
  have hAlgebraic (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : F) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap F L' x) := isAlgebraic_map_of_isAlgebraic (algebraMap F L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply k F L', IsScalarTower.algebraMap_apply k Ω L']
    exact hAlgebraic _) (Algebra.IsAlgebraic.isAlgebraic (R := k) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (isAlgebraic_map_of_isAlgebraic (RingHom.id L') (fun d => isAlgebraic_map_of_mem_adjoin (RingHom.id _)
    (fun x => isAlgebraic_map_of_mem_adjoin (algebraMap Ω' L') hq (forall_mem_range.2 hAlgebraic) (f₀.1.ge mem_top))
    (fun w n => isAlgebraic_map_of_mem_adjoin (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (hWConclusion.isAlgebraic _))
include sub down pow cmp in
theorem local_product_expansion_of_base [CharZero q] [Algebra q k] {P₀ : MvPolynomial (Option (τ ⊕ κ)) q} (hn : On2 P₀ fun Ω R _ _ _ _ => ∃ m > 0, m ≤ n ∧ HasGeneralTypeSubfieldInPower q Ω R m) :
    On2 (MvPolynomial.map (algebraMap q k) P₀) fun Ω R _ _ _ _ => HasGeneralTypeSubfieldInPower k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d interp g
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k Ω := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨Ω₀, R₀, t₀, y₀, baseTheta, d₀, fr, hDescent4⟩ := d.down2 interp
  have := charZero_of_algebra q Ω₀
  have f₀ := d₀.vertexProduct.2.2.2
  obtain ⟨m, m0, l, h⟩ := hn Ω₀ R₀ t₀ y₀ baseTheta d₀ hDescent4 (down Ω₀ Ω R R₀ R₀.val f₀ fr g)
  exact all (q := q) (k := k) sub pow cmp (fun x => (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm) R₀.val fr f₀ hDescent4 g.1 interp m0 (general_type_model_of_subfield pow f₀ h) l
include sub down toTensor2 pow cmp is_galois_of_algebraic_alg_closed in
theorem reduction_main [CharZero k] [CharZero q] (e : q →+* AlgebraicClosure k) (l : P.totalDegree ≤ s) (n0 : 0 < n) (H : ∀ (k₀ : Type) [Field k₀] [Algebra q k₀] (P₀ : MvPolynomial (Option (τ ⊕ κ)) k₀),
    FinitelyGeneratedExtension q k₀ → Algebra.trdeg q k₀ ≤ ((s + 1) ^ card (Option (τ ⊕ κ)) : ℕ) → P₀.totalDegree ≤ s → On2 P₀ fun Ω R _ _ _ _ => ∃ m > 0, m ≤ n ∧ HasGeneralTypeSubfieldInPower k₀ Ω R m) :
    On2 P fun Ω R _ _ _ _ => HasGeneralTypeSubfieldInPower k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d interp g
  let _ := e.toAlgebra
  have l' := (degree4 (algebraMap k (AlgebraicClosure k)) P).trans_le l
  obtain ⟨k₀, P₀, f, tr, hTraceSpec⟩ := exists_field_of_definition_trdeg_le (q := q) _ l'
  have := charZero_of_algebra q k₀
  have h := local_product_expansion_of_base (k := AlgebraicClosure k) sub down pow cmp (H k₀ P₀ f tr ((degree4 _ P₀).ge.trans (hTraceSpec.symm ▸ l')))
  rw [hTraceSpec] at h
  exact all (q := k) (k := k) (Ω := Ω) (Ω₀ := Ω) (R₀ := R) sub pow cmp (fun _ => rfl) (.id Ω R) ⟨top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩, rfl⟩ g.1 interp g.1 interp n0
    (general_type_model_of_algebraic_closure sub down toTensor2 pow is_galois_of_algebraic_alg_closed h Ω R t y θ d interp g) le_rfl
end UniformPoints2.ReductionAndGaloisComparison.V
