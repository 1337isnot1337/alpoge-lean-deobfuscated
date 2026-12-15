/- Reading edition
Proves membership in intermediate fields via adjoin, primitive elements in spans, and that
weighted height estimates descend from total extensions to base fields and fiber products.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ValuationDerivation.V
open IntermediateField BoundContext Set Module UniformBounds2
open Submodule (span subset_span)
open Fintype (card)
def PrimitiveElementBound (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s s' : ℕ) (z : σ → K) : Prop := finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![θ] O ≤ ht z O ^ s'
variable {k K F L σ σ' I : Type} [Field k] [Field K] [Field F] [Field L] [Algebra k K] [Algebra F L]
theorem map_mem_of_mem_adjoin5 (α : K →+* L) (E : IntermediateField F L) {S : Set K} (hF : ∀ c, α (algebraMap k K c) ∈ E) (hS : ∀ a ∈ S, α a ∈ E) {a : K} (h : a ∈ adjoin k S) : α a ∈ E :=
  (adjoin_le_iff.2 hS : adjoin k S ≤ (E.toSubfield.comap α).toIntermediateField hF) h
theorem exists_primitive_in_span [CharZero F] (E : IntermediateField F L) [FiniteDimensional E L] {ξ : I → L} (hAdjoinTop33 : adjoin E (range ξ) = ⊤) : ∃ θ ∈ span F (range ξ), adjoin E {θ} = ⊤ := by
  have := charZero_of_algebra F E
  obtain ⟨θ, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun s : {s : (L →ₐ[E] AlgebraicClosure L) × (L →ₐ[E] AlgebraicClosure L) // s.1 ≠ s.2} =>
      (LinearMap.eqLocus (s.1.1.restrictScalars F).toLinearMap (s.1.2.restrictScalars F).toLinearMap).comap (span F (range ξ)).subtype)
    fun s e => s.2 (AlgHom.ext fun a => by
      have m : a ∈ adjoin E (range ξ) := hAdjoinTop33 ▸ mem_top
      induction m using adjoin_induction with
      | mem x m => exact (e.ge (Submodule.mem_top (x := ⟨x, subset_span m⟩)) :)
      | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
      | add a b _ _ p q => rw [map_add, map_add, p, q]
      | inv a _ p => rw [map_inv₀, map_inv₀, p]
      | mul a b _ _ p q => rw [map_mul, map_mul, p, q])
  exact ⟨θ, θ.2, (Field.primitive_element_iff_algHom_eq_of_eval' E (AlgebraicClosure L) (fun _ => IsAlgClosed.splits _) _).2
    fun s t e => by_contra fun n => h ⟨(s, t), n⟩ e⟩
theorem growthRate {f : I → L} {s : ℕ} (h : ∀ i, IsIntegral F (f i) ∧ (minpoly F (f i)).natDegree ≤ s) (T : Finset I) : finrank F (adjoin F (f '' T)) ≤ s ^ T.card := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, image_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | cons i T n ih =>
    rw [Finset.coe_cons, image_insert_eq, insert_eq, adjoin_union, Finset.card_cons, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h i).1).trans_le (h i).2) ih)
variable [Fintype σ] [Fintype σ'] [Fintype I] {z : σ → K} {z' : σ' → L} {s s' : ℕ}
theorem PrimitiveElementBound.mono {c c' : ℕ} (h : PrimitiveElementBound k s s' z) (a : s ≤ c) (b : s' ≤ c') : PrimitiveElementBound k c c' z :=
  let ⟨p, θ, q, φ, n, r⟩ := h
  ⟨p.trans a, θ, q, φ, n, fun O o => (r O o).trans (pow_le_pow_right₀ (one_le_height7 z O) b)⟩
theorem PrimitiveElementBound.scale2 [CharZero F] [FiniteDimensional (adjoin k (range z)) K] (h : PrimitiveElementBound k s s' z) (α : I → K →+* L) (hc : ∀ i c, α i (algebraMap k K c) ∈ range (algebraMap F L))
    (hz : ∀ i j, α i (z j) ∈ range (algebraMap F L) ∪ range z') (hAdjoinTop33 : ∀ E : IntermediateField F L, (∀ i a, α i a ∈ E) → E = ⊤) :
    FiniteDimensional (adjoin F (range z')) L ∧ PrimitiveElementBound F (s ^ card I) (s' * card I) z' := by
  obtain ⟨p, θ, q, φ, n, r⟩ := h
  have m1 : ∀ (E : IntermediateField F L), ∀ a ∈ range (algebraMap F L), a ∈ E := fun E _ ⟨c, e⟩ => e ▸ E.algebraMap_mem c
  have hAlphaMem : ∀ i j, α i (z j) ∈ adjoin F (range z') := fun i j => (hz i j).elim (m1 _ _) fun e => subset_adjoin _ _ e
  have d : ∀ i, IsIntegral (adjoin F (range z')) (α i θ) ∧ (minpoly (adjoin F (range z')) (α i θ)).natDegree ≤ s := fun i => by
    let β : adjoin k (range z) →+* adjoin F (range z') := ((α i).comp (algebraMap _ K)).codRestrict _ fun a => map_mem_of_mem_adjoin5 (α i) _ (fun c => m1 _ _ (hc i c)) (forall_mem_range.2 (hAlphaMem i)) a.2
    have hMinpolyMonic := (minpoly.monic (IsIntegral.of_finite (adjoin k (range z)) θ)).map β
    have e := Polynomial.map_aeval_eq_aeval_map (φ := β) (ψ := α i) rfl (minpoly (adjoin k (range z)) θ) θ
    rw [minpoly.aeval, map_zero] at e
    exact ⟨⟨_, hMinpolyMonic, e.symm⟩, (Polynomial.natDegree_le_natDegree (minpoly.min _ _ hMinpolyMonic e.symm)).trans (Polynomial.natDegree_map_le.trans ((minpoly.natDegree_le θ).trans p))⟩
  have t : adjoin (adjoin F (range z')) (range fun i => α i θ) = ⊤ := restrictScalars_injective F (hAdjoinTop33 _ fun i a => map_mem_of_mem_adjoin5 (α i) _ (fun c => m1 _ _ (hc i c)) (by
    rintro _ (rfl | ⟨j, rfl⟩)
    exacts [subset_adjoin (adjoin F (range z')) _ ⟨i, rfl⟩, (adjoin (adjoin F (range z')) _).algebraMap_mem ⟨_, hAlphaMem i j⟩]) (q.ge mem_top))
  have : FiniteDimensional (adjoin F (range z')) L := by
    have := finiteDimensional_adjoin (S := range fun i => α i θ) (forall_mem_range.2 fun i => (d i).1)
    rw [t] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  obtain ⟨θ', m, u⟩ := exists_primitive_in_span _ t
  have l := growthRate d Finset.univ
  rw [Finset.coe_univ, image_univ, t, finrank_top'] at l
  refine ⟨this, l, θ', by rw [← union_singleton, ← adjoin_adjoin_left, u]; rfl, ∏ i, α i φ, Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 n, fun O o => ?_⟩
  have g1 : ∀ i ∈ Finset.univ, 1 ≤ ht ![α i θ] O := fun i _ => one_le_height7 _ _
  have c1 : ∀ a ∈ range (algebraMap F L), O.valuation a ≤ 1 := fun _ ⟨c, e⟩ => e ▸ (O.valuation_le_one_iff _).2 (o c)
  have v : O.valuation θ' ≤ ∏ i, ht ![α i θ] O := by
    clear u
    induction m using Submodule.span_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; exact (valuation_le_inv_height ![α i θ] O 0).trans (Finset.single_le_prod' g1 (Finset.mem_univ i))
    | zero => simp
    | add a b _ _ p q => exact O.valuation.map_add_le p q
    | smul c a _ p => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (c1 _ ⟨c, rfl⟩)).trans p
  refine (mul_le_mul' le_rfl (ht_le_of_forall_valuation_le (Finset.one_le_prod' g1) fun j => by simpa using v)).trans ?_
  rw [map_prod, ← Finset.prod_mul_distrib, pow_mul]
  refine Finset.prod_le_pow_card _ _ _ fun i _ => ?_
  have e : (O.comap (α i)).valuation.IsEquiv (O.valuation.comap (α i)) := Valuation.isEquiv_iff_val_le_one.2 (((O.comap (α i)).valuation_le_one_iff _).trans (O.valuation_le_one_iff _).symm)
  have H := r (O.comap (α i)) fun c => ValuationSubring.mem_comap.2 ((O.valuation_le_one_iff _).1 (c1 _ (hc i c)))
  obtain ⟨β, b, -, eβ⟩ := exists_mem_valuation_eq_height (b := z) (O := O.comap (α i))
  have w : ∀ a, (O.comap (α i)).valuation a ≤ ht ![θ] (O.comap (α i)) → O.valuation (α i φ) * O.valuation (α i a) ≤ ht z' O ^ s' := fun a p => by
    have y := (e (φ * a) (β ^ s')).1 (by rw [map_mul, map_pow, eβ]; exact (mul_le_mul' le_rfl p).trans H)
    rw [Valuation.comap_apply, Valuation.comap_apply, map_mul, map_mul, map_pow, map_pow] at y
    refine y.trans (pow_le_pow_left' ?_ s')
    rcases b with rfl | ⟨j, rfl⟩
    exacts [by rw [map_one, map_one]; exact one_le_height7 _ _, (hz i j).elim (fun x => (c1 _ x).trans (one_le_height7 _ _)) fun ⟨j', x⟩ => x ▸ valuation_le_inv_height z' O j']
  obtain ⟨a, rfl | ⟨j, rfl⟩, -, hEval89⟩ := exists_mem_valuation_eq_height (b := ![α i θ]) (O := O) <;> rw [← hEval89]
  exacts [by simpa only [map_one] using w 1 ((map_one _).trans_le (one_le_height7 _ _)), by simpa using w θ (valuation_le_inv_height ![θ] _ 0)]
theorem weighted_estimate_descends_to_fibers (pow : UniformBounds2.GenericCompositumExists) {Ω R τ κ : Type} [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [Fintype κ] {t : τ → Ω} {y : κ → R}
    (hFGkOmega : FinitelyGeneratedExtension k Ω) (hFGOmegaR : FinitelyGeneratedExtension Ω R) (tb : IsTranscendenceBasis k t) (ty : IsTranscendenceBasis Ω y) (ge : FinitenessOverClosure Ω R) (h : PrimitiveElementBound k s s (Sum.elim (algebraMap Ω R ∘ t) y)) :
    PrimitiveElementBound Ω s s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I] (A : Set τ) [Fintype ↥Aᶜ], ForAllIndependentEmbeddings (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι =>
      IsTranscendenceBasis (adjoin k (t '' A)) (Z (fun i : ↥Aᶜ => t i) y ι) ∧ PrimitiveElementBound (adjoin k (t '' A)) (s ^ card I) (s * card I) (Z (fun i : ↥Aᶜ => t i) y ι) := by
  classical
  have := charZero_of_algebra k Ω
  have := (isTranscendenceBasis_sum_elim tb ty).isAlgebraic_field
  have : FiniteDimensional (adjoin k (range (Sum.elim (algebraMap Ω R ∘ t) y))) R := FinitelyGeneratedExtension.fin (FinitelyGeneratedExtension.top _ (hFGkOmega.trans hFGOmegaR))
  refine ⟨(h.scale2 (fun _ : Unit => .id R) (fun _ c => ⟨_, (IsScalarTower.algebraMap_apply k Ω R c).symm⟩) (by
    rintro _ (j | j)
    exacts [.inl ⟨_, rfl⟩, .inr ⟨j, rfl⟩]) fun E e => top_unique fun a _ => e () a).2.mono (by simp) (by simp), fun I _ _ A _ L _ _ _ _ ι scale2 => ?_⟩
  have := charZero_of_algebra k (adjoin k (t '' A))
  have u : ∀ i (c : adjoin k (t '' A)), ι i (algebraMap Ω R c) ∈ range (algebraMap (adjoin k (t '' A)) L) := fun i c =>
    ⟨c, (IsScalarTower.algebraMap_apply _ Ω L c).trans ((ι i).commutes _).symm⟩
  obtain ⟨f, a⟩ := h.scale2 (F := adjoin k (t '' A)) (z' := Z (fun i : ↥Aᶜ => t i) y ι) (fun i => ι i) (fun i c => IsScalarTower.algebraMap_apply k Ω R c ▸ u i (algebraMap k _ c)) (by
    rintro i (j | j)
    · by_cases m : j ∈ A
      exacts [.inl (u i ⟨t j, subset_adjoin _ _ ⟨j, m, rfl⟩⟩), .inr ⟨.inl ⟨j, m⟩, ((ι i).commutes _).symm⟩]
    · exact .inr ⟨.inr (i, j), rfl⟩) fun E e => top_unique fun a _ => (iSup_le fun i _ ⟨b, m⟩ => m ▸ e i b : ⨆ i, (ι i).fieldRange ≤ E.toSubfield.toIntermediateField fun c =>
      (ι (Classical.arbitrary I)).commutes c ▸ e _ _) (scale2.1.ge mem_top)
  refine ⟨(AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic ?_).2 (isAlgebraic_adjoin_iff_top.1 inferInstance), a⟩
  obtain ⟨-, -, -, hPowSpec, -⟩ := pow.2 Ω R hFGOmegaR ge L I ι scale2
  have := ((algebraicIndependent_adjoin_iff.2 (tb.1.adjoin_of_disjoint (disjoint_compl_right (a := A)))).sumElim_comp (hPowSpec κ y ty).1).comp _ (Equiv.sumComm _ _).injective
  convert this using 1
  ext (_ | _) <;> rfl
end UniformPoints2.ValuationDerivation.V
