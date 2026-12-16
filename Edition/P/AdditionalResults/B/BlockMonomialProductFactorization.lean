/- Reading edition
Shows how a determinant-built monomial element of a block family of embeddings factors as
a product over slices, including after blockwise permutations, and combines this with
transfer of algebra maps to reduce generation questions.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.P.ProductEmbeddingReductionLemmas

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ProductEmbeddingReduction
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Set
open Coordinates4 (Qbar)
section
variable {k Ω R L B Λ S I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field B] [Algebra Ω R] [Algebra Ω L] [Algebra Ω B] {r : ℕ} (ψ : Fin r → R)
theorem generic_family_comp_equiv [Fintype I] [Fintype I'] {ι : I → R →ₐ[Ω] L} (h : IsIndependentCompositum ι) (e : I' ≃ I) : IsIndependentCompositum (ι ∘ e) :=
  ⟨(e.iSup_comp (g := fun i => (ι i).fieldRange)).trans h.1, by rw [Fintype.card_congr e]; exact h.2⟩
variable [Fintype Λ]
theorem monoElt_eq_prod_slices [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) : commutator3 ψ ι = ∏ l, commutator3 ψ (ι ∘ slotEmbedding2 l) := Fintype.prod_prod_type _
theorem monoElt_blockPerm_eq_prod [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) (π : Λ → Equiv.Perm (S × Fin r)) : commutator3 ψ (ι ∘ liftPermFamily π) = ∏ l, commutator3 ψ ((ι ∘ slotEmbedding2 l) ∘ π l) :=
  (monoElt_eq_prod_slices ψ _).trans (Finset.prod_congr rfl fun l _ => congrArg (commutator3 ψ) (comp_blockPerm_comp_slice π ι l))
theorem mem_adjoin_of_scalar_tower (F : Type) [Field F] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (ι : Λ × Fin r → R →ₐ[Ω] L) : ∀ x ∈ Φ k ψ ι, x ∈ Φ F ψ ι :=
  show Φ k ψ ι ≤ (Φ F ψ ι).restrictScalars k from adjoin_le_iff.2 (subset_adjoin F _)
variable [Algebra k B] [Algebra k L] (α : B →ₐ[k] L) {j : Λ × Fin r → R →ₐ[Ω] B} {j' : Λ × Fin r → R →ₐ[Ω] L}
theorem map_monoElt (h : ∀ i a, α (j i a) = j' i a) : α (commutator3 ψ j) = commutator3 ψ j' :=
  map_prod_det (α : B →+* L) (fun l a b => j (l, a) (ψ b)) (fun l a b => j' (l, a) (ψ b)) fun l a b => h (l, a) (ψ b)
theorem map_monoElt_perm_ratio (h : ∀ i a, α (j i a) = j' i a) (π : Equiv.Perm (Λ × Fin r)) : α (commutator3 ψ (j ∘ π) / commutator3 ψ j) = commutator3 ψ (j' ∘ π) / commutator3 ψ j' := by
  rw [map_div₀, map_monoElt ψ α h, map_monoElt ψ α (j := j ∘ π) (j' := j' ∘ π) fun i => h (π i)]
theorem map_mem_monoElt_adjoin (h : ∀ i a, α (j i a) = j' i a) : ∀ x ∈ Φ k ψ j, α x ∈ Φ k ψ j' :=
  show Φ k ψ j ≤ (Φ k ψ j').comap α from adjoin_le_iff.2 (range_subset_iff.2 fun π =>
    show α (commutator3 ψ (j ∘ π) / commutator3 ψ j) ∈ Φ k ψ j' from subset_adjoin _ _ ⟨π, (map_monoElt_perm_ratio ψ α h π).symm⟩)
end

theorem heightConductorBound_product {F L B σ Λ P Q T : Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] [Fintype T]
    {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ} (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) (w₀ : T → B)
    (w : Λ ⊕ Fin (c * C + c) → T → L) (hWEq17 : ∀ l a, w l a = α l (w₀ a)) {f : B} (hf : f ∈ Submodule.span F (range ρ) ^ C) (hw : ∀ a, f * w₀ a ∈ Submodule.span F (range ρ) ^ C)
    {G : L} {h : O.ValueGroup} (g1 : HasLogJacobianValuationBound D O m G (h ^ c)) (g2 : ∀ q, HasLogJacobianValuationBound D O m (G * x q) (h ^ c)) (hProdBound12 : ∀ π : _ → P, HasLogJacobianValuationBound D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ ht (w l) O) : HasLogJacobianValuationBound D O (C * m + m) (G ^ C * (∏ l, α l f) * G) (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹ := by
  obtain ⟨u, hu, u0, hu2⟩ := exists_mem_valuation_eq_height x O
  choose v hWitness v0 ev using fun l => exists_mem_valuation_eq_height (w l) O
  have h1 : HasLogJacobianValuationBound D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  have h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = α l f * v l := fun l => by
    rcases hWitness l with e | ⟨a, e⟩
    · exact ⟨f, hf, by rw [e, mul_one]⟩
    · exact ⟨_, hw a, by rw [map_mul, ← e, hWEq17]⟩
  choose f' hf' hFactorEq17 using h2
  have h3 : HasLogJacobianValuationBound D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := pow_le_boundedSubmodule (o := o) le_rfl C (pow_mul_prod_mem_pow α ρ G (boundedSubmodule2 D m (h ^ c) F o) hProdBound12 C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, hu2, Finset.prod_congr rfl fun l _ => ev l, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine inv_mul_le_inv_of_le ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (height_pos _ _).ne')
    have := Finset.pow_card_le_prod Finset.univ (fun l => ht (w (.inr l)) O) _ fun l _ => hb (.inr l)
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => hFactorEq17 l, inv_mul_prod_cancel _ _ _ u0 v0] at h4

section
variable {F Ω R B L Λ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Field L] [Algebra F Ω] [Algebra Ω R] [Algebra F R] [IsScalarTower F Ω R]
  [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L] [Fintype Λ] {r s : ℕ} {ψ : Fin r → R}
theorem gen (hC : ProductEmbeddingStructure) (hFinGen3 : FinitelyGeneratedExtension Ω R) (ge : FinitenessOverClosure Ω R) (bi : RatioGeneratingBasis Ω ψ) (hs : 4 ≤ s) {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (hFix8 : IsIndependentCompositum ι) (l : Λ)
    (E₀ : IntermediateField (Φ F ψ ι) L) (h : ∀ i a, ι (slotEmbedding2 l i) a ∈ E₀) : E₀ = ⊤ := by
  obtain ⟨-, -, cr⟩ := hC F Ω R hFinGen3 ge r ψ bi _ L ι hFix8
  obtain ⟨e⟩ := copyIndex (s := s) (by omega) bi.1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField Ω L, ∀ x, x ∈ E ↔ x ∈ E₀ := ⟨E₀.toSubfield.toIntermediateField fun a => by
    rw [← (ι (slotEmbedding2 l (e none))).commutes a]; exact h _ _, fun _ => Iff.rfl⟩
  have cd : 4 ≤ Fintype.card (Λ × Fin s) := hs.trans ((Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective (Prod.mk l) (Prod.mk_right_injective l)))
  obtain ⟨A, -, hA, hz⟩ := cr cd (e.trans (slotEmbedding2 l))
  have h1 : ⨆ i, (ι ((e.trans (slotEmbedding2 l)) i)).fieldRange ≤ E := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 (h (e i) a)
  have h2 : ⊤ ≤ E := hFix8.1.ge.trans (iSup_le fun p => by
    obtain ⟨c', ν, hν, h⟩ := hz p
    exact point2 bi.2.2 E (ι p) A (fun a b => h1 (hA a b)) c' ν (fun a => (hE _).2 (E₀.algebraMap_mem ⟨ν a, hν a⟩)) h)
  exact eq_top_iff.2 fun x _ => (hE x).1 (h2 trivial)

theorem exists_compatible_algHom_extension (hP : GenericCompositumExists) (hC : ProductEmbeddingStructure) (hFinGen3 : FinitelyGeneratedExtension Ω R) (ge : FinitenessOverClosure Ω R) (bi : RatioGeneratingBasis Ω ψ) {j : Fin s × Fin r → R →ₐ[Ω] B} (pj : IsIndependentCompositum j)
    {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (hFix8 : IsIndependentCompositum ι) (l : Λ) : ∃ (α : B →ₐ[F] L) (β : Φ F ψ j →+* Φ F ψ ι), (∀ i a, α (j i a) = (ι ∘ slotEmbedding2 l) i a) ∧
      (∀ a, α (algebraMap Ω B a) = algebraMap Ω L a) ∧ ∀ a, algebraMap _ L (β a) = (α : B →+* L) (algebraMap _ B a) := by
  have := charZero_of_algebra F Ω
  obtain ⟨-, -, -, -, -, -, pB⟩ := hP.2 Ω R hFinGen3 ge B _ j pj
  obtain ⟨-, le, -⟩ := hC F Ω R hFinGen3 ge r ψ bi _ L ι hFix8
  obtain ⟨α, hα⟩ := pB L _ ι (slotEmbedding2 l) hFix8
  exact ⟨α.restrictScalars F, ((α : B →+* L).comp (algebraMap (Φ F ψ j) B)).codRestrict _ fun a =>
    le _ (slotEmbedding2 l) (map_mem_monoElt_adjoin ψ (α.restrictScalars F) (j' := ι ∘ slotEmbedding2 l) hα a a.2), hα, α.commutes, fun _ => rfl⟩

omit [CharZero F] [Algebra F Ω] [Algebra F R] [IsScalarTower F Ω R] [IsScalarTower F Ω B] [IsScalarTower F Ω L] in
theorem prod_map_monoElt_ratio {j : Fin s × Fin r → R →ₐ[Ω] B} {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (α : Λ → B →ₐ[F] L) (hα : ∀ l i a, α l (j i a) = (ι ∘ slotEmbedding2 l) i a)
    (π : Λ → Equiv.Perm (Fin s × Fin r)) : ∏ l, α l (commutator3 ψ (j ∘ π l) / commutator3 ψ j) = commutator3 ψ (ι ∘ liftPermFamily π) / commutator3 ψ ι := by
  rw [Finset.prod_congr rfl fun l _ => map_monoElt_perm_ratio ψ (α l) (hα l) (π l), Finset.prod_div_distrib, monoElt_blockPerm_eq_prod, monoElt_eq_prod_slices ψ ι]
end

theorem isAlgebraic_of_adjoin_root_eq_top {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L} {χ : Polynomial K} (h : adjoin K {θ} = ⊤) (m : χ.Monic) (e : Polynomial.aeval θ χ = 0) :
    Algebra.IsAlgebraic K L := ⟨fun x => isAlgebraic_image_of_algebraic_over_adjoin (F := K) (RingHom.id L) (S := {θ}) (fun a => isAlgebraic_algebraMap a) (by
    rintro _ rfl
    exact ⟨_, m.ne_zero, e⟩) ((isAlgebraic_adjoin_of_eq_top h).isAlgebraic x)⟩

set_option maxHeartbeats 400000 in
theorem reduction_main (hP : GenericCompositumExists) (hD : GeneralTypeOfHeightBounds) (hC : ProductEmbeddingStructure) {F Ω R B : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] (hFinGenBase : FinitelyGeneratedExtension F Ω) (hFinGen3 : FinitelyGeneratedExtension Ω R) (ge : FinitenessOverClosure Ω R) {r : ℕ} {ψ : Fin r → R} (bi : RatioGeneratingBasis Ω ψ)
    {m l s : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : IsIndependentCompositum j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) :
    ∃ M M' : ℕ, 0 < M ∧ ForAllIndependentEmbeddings F Ω R (((Fin M ⊕ Fin M') × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → TranscendenceBasisWithDualDerivations z D → (∀ π : Equiv.Perm (((Fin M ⊕ Fin M') × Fin s) × Fin r), TaggedIndex D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • commutator3 ψ (ι ∘ π))) →
      GeneralType2 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  have := charZero_of_algebra F Ω
  have := charZero_of_algebra F (Φ F ψ j)
  obtain ⟨hPf, -⟩ := hP.2 Ω R hFinGen3 ge B _ j pj
  obtain ⟨hCf, -⟩ := hC F Ω R hFinGen3 ge r ψ bi _ B j pj
  have : FiniteDimensional (Φ F ψ j) B := FinitelyGeneratedExtension.fin (FinitelyGeneratedExtension.top (Φ F ψ j) (FinitelyGeneratedExtension.trans hFinGenBase hPf))
  obtain ⟨θ, χ, T, hT⟩ := exists_uniform_primitive_element (K := Φ F ψ j) (algebraMap Ω B ∘ b)
  obtain ⟨C, f, hDen, hf, hw⟩ := den (F := F) (fun π : Equiv.Perm (Fin s × Fin r) => commutator3 ψ (j ∘ π) / commutator3 ψ j)
    ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self hCf]⟩ (fun a : T => algebraMap _ B a.1) fun a => a.1.2
  have pos : 0 < C * m + m := Nat.add_pos_right _ hm
  refine ⟨C * m + m, c * C + c, pos, fun L _ _ _ _ ι hFix8 σ _ _ z D g hGSpec22 hInput50 hg => ?_⟩
  obtain ⟨hFix, -⟩ := hC F Ω R hFinGen3 ge r ψ bi _ L ι hFix8
  choose α β hα cα hβ using exists_compatible_algHom_extension (F := F) hP hC hFinGen3 ge bi pj hFix8
  choose l1 hPolyNe5 hRootEval9 hValIff3 using fun l => hT (Φ F ψ ι) L (β l) (α l) (hβ l)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC hFinGen3 ge bi hs hFix8 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp (l1 l (j i a))
  have hTop := isAlgebraic_of_adjoin_root_eq_top (top (.inl ⟨0, pos⟩)) (hPolyNe5 _) (hRootEval9 _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin (C * m + m) ⊕ Fin (c * C + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = commutator3 ψ (ι ∘ π) / commutator3 ψ ι :=
    ⟨fun π => ⟨commutator3 ψ (ι ∘ π) / commutator3 ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have hAdjoin : adjoin F (range x) = ⊤ := adjoin_range_lift_eq_top (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  have hNeZero : g • commutator3 ψ ι ≠ 0 := smul_ne_zero hGSpec22 hFix
  have hProdNe : (g • commutator3 ψ ι) ^ C * (∏ l, α l f) * (g • commutator3 ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hNeZero) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 hDen)) hNeZero
  have hPrimitive : ∀ l, ∃ (θ : L) (χ : Polynomial (Φ F ψ ι)), adjoin (Φ F ψ ι) {θ} = ⊤ ∧ ∀ O, Over F O → (∀ a : T, algebraMap _ L (β l a) ∈ O) → IsEtaleGenerator O θ χ :=
    fun l => ⟨_, _, top l, fun O _ h => ⟨hPolyNe5 l, hRootEval9 l, (hValIff3 l O).2 h⟩⟩
  refine ⟨hD F (Φ F ψ ι) L σ T _ z D x _ (fun l a => β (.inl l) a) _ hInput50 (isAlgebraic_adjoin_of_eq_top hAdjoin) hTop pos hProdNe (fun l => hPrimitive (.inl l)) fun O o => ?_, hTop⟩
  have h0 : ∀ π : Equiv.Perm _, HasLogJacobianValuationBound D O m (g • commutator3 ψ ι * (commutator3 ψ (ι ∘ π) / commutator3 ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ hFix]
    exact hg π O o
  have h1 : HasLogJacobianValuationBound D O m (g • commutator3 ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  exact heightConductorBound_product o.2 α _ (algebraMap _ L ∘ x) _ (fun l => algebraMap _ L ∘ fun a : T => β l a) (fun l a => hβ l a) hf hw h1
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prod_map_monoElt_ratio α hα π]; exact h0 _) fun l => ht_le_of_forall_valuation_le (one_le_height7 _ _) fun i =>
      (congrArg O.valuation (cα l (b i))).ge.trans ((hValIff3 l O).1 _ (one_le_height7 _ O) (valuation_le_inv_height (algebraMap _ L ∘ fun a : T => β l a) O) i)

theorem lie_envelope_dimension_of_inputs : UniformBounds2.LieEnvelopeDimensionCondition := by
  intro hF _ hR hP hD hN hC hU hB Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hFinGenBase tb hInput50 ge gt
  classical
  have := charZero_of_algebra Qbar Ω
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := hB Ω R τ κ t y D hFinGenBase tb hInput50 ge gt
  let p : Set τ → Prop := fun A => ∀ (Λ : Type) [Fintype Λ], ForAllIndependentEmbeddings Qbar Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ Qbar ψ ι) (algebraMap Ω L ∘ t) A
  obtain ⟨A, -, hMax⟩ := Finite.exists_le_maximal (p := p) (a := ∅) fun Λ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  obtain ⟨F, n, s, e, hs, top, hTb, hTranscendenceBasis⟩ := cut2 tb A
  have := charZero_of_algebra Qbar F
  have hAlgMem : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have hAlg : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := hAlgMem L i hi
    exact isAlgebraic_of_mem (ha ▸ E.algebraMap_mem a)
  have ev : ∀ i, ∃ s₀, ∀ s ≥ s₀, ∀ (L : Type) [Field L] [Algebra Ω L] (ι : Fin s × Fin r → R →ₐ[Ω] L), IsIndependentCompositum ι → IsAlgebraic (Φ F ψ ι) (algebraMap Ω L (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact ⟨0, fun s _ L _ _ ι _ => hAlg L _ i hi⟩
    by_contra q
    refine hi (hMax.2 (y := insert i A) (fun Λ _ L _ _ _ _ ι hFix8 => by_contra fun nd => q ⟨Fintype.card Λ, fun s hs L' _ _ ι' hFixPrime => ?_⟩) (subset_insert _ _) (mem_insert _ _))
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin s]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, hLast⟩ := hP.2 Ω R hInput50.fg ge L _ ι hFix8
    obtain ⟨α, hα⟩ := hLast L' _ ι' ε hFixPrime
    obtain ⟨-, le, -⟩ := hC F Ω R hInput50.fg ge r ψ bi (Fin s) L' ι' hFixPrime
    have n1 : IsAlgebraic (adjoin (Φ Qbar ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨hMax.1 Λ L ι hFix8, h⟩))
    have a1 : ∀ a : Φ Qbar ψ ι, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') (algebraMap _ L a)) := fun a =>
      isAlgebraic_of_mem (le Λ ε (map_mem_monoElt_adjoin ψ (α.restrictScalars F) (j' := ι' ∘ ε) hα a (mem_adjoin_of_scalar_tower ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i'))).mpr (hAlg L' _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i))).mp (isAlgebraic_image_of_algebraic_over_adjoin (α : L →+* L') a1 a2 n1)
  choose s₀ h₀ using ev
  obtain ⟨s₁, h₁⟩ := hU F Ω R hInput50.fg ge r ψ bi gt
  obtain ⟨N, h4, h5, hN2⟩ : ∃ N, 4 ≤ N ∧ s₁ ≤ N ∧ ∀ i, s₀ i ≤ N :=
    ⟨4 + s₁ + Finset.univ.sup s₀, by omega, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R hInput50.fg (Fin N × Fin r)
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : Qbar, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap Qbar Ω d)) := fun d => isAlgebraic_of_mem ((Φ F ψ j).algebraMap_mem (algebraMap Qbar F d))
    have a2 : ∀ a ∈ range t, IsAlgebraic (Φ F ψ j) (algebraMap Ω B a) := forall_mem_range.2 fun i => h₀ i N (hN2 i) B j pj
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => isAlgebraic_image_of_algebraic_over_adjoin (algebraMap Ω B) a1 a2 (tb.isAlgebraic_field.isAlgebraic a)
    have hAlgebraic : Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B := h₁ N h5 B j pj
    exact ⟨fun x => isAlgebraic_image_of_algebraic_over_adjoin (RingHom.id B) a3 (fun x hx => isAlgebraic_of_mem hx) (hAlgebraic.isAlgebraic x)⟩
  obtain ⟨M, M', hM, hM2⟩ := reduction_main hP hD hC (FinitelyGeneratedExtension.top F hFinGenBase) hInput50.fg ge bi c hm b h4 j pj al
  obtain ⟨g, hGSpec22, hg⟩ := hb ((Fin M ⊕ Fin M') × Fin N)
  refine ⟨Fintype.card (((Fin M ⊕ Fin M') × Fin N) × Fin r), Fintype.card_pos_iff.2 ⟨((.inl ⟨0, hM⟩, ⟨0, by omega⟩), ⟨0, bi.1⟩)⟩, fun L _ _ _ _ ι₀ p₀ => ?_⟩
  obtain ⟨ι, hFix8⟩ : ∃ ι : ((Fin M ⊕ Fin M') × Fin N) × Fin r → R →ₐ[Ω] L, IsIndependentCompositum ι := ⟨_, generic_family_comp_equiv p₀ (Fintype.equivFin _)⟩
  obtain ⟨fL, -, -, hFin, -⟩ := hP.2 Ω R hInput50.fg ge L _ ι hFix8
  have hFinGen : FinitelyGeneratedExtension Qbar L := FinitelyGeneratedExtension.trans hFinGenBase fL
  obtain ⟨D', hD2, -⟩ := (hF F L (FinitelyGeneratedExtension.top F hFinGen) _ (Z (fun i : ↥Aᶜ => t i) y ι) (isTranscendenceBasis_sum_elim hTranscendenceBasis (hFin κ y hInput50.tb))).1
  obtain ⟨g1, g2⟩ := hM2 L ι hFix8 _ _ D' g hGSpec22 hD2 fun π O o => by
    obtain ⟨-, -, -, hFour, -⟩ := hP.2 Ω R hInput50.fg ge L _ (ι ∘ π) (generic_family_comp_equiv hFix8 π)
    obtain ⟨D₁, f₁, -⟩ := (hF Qbar L hFinGen _ (Z t y (ι ∘ π)) (isTranscendenceBasis_sum_elim tb (hFour κ y hInput50.tb))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact hAlgMem L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR Qbar F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact hD2) e2).2 O o _ _ _).1 (hg L _ (generic_family_comp_equiv hFix8 π) D₁ f₁ O o.dropUnit)
  have hIndep : AlgebraicIndependent (Φ Qbar ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (hMax.1 _ L ι hFix8) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, phiPrime, hPeriodic⟩ := exists_algHom_adjoin_top_trdeg_eq (W := Φ Qbar ψ ι) (E := Φ F ψ ι) rfl rfl hTb hIndep
  refine ⟨Φ Qbar ψ ι, hN Qbar F (Φ F ψ ι) (Φ Qbar ψ ι) φ n s hTb.1 top (fg_top_of_eq_adjoin_finite_range (E := Φ Qbar ψ ι) rfl) ⟨phiPrime, hPeriodic⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ Qbar ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => isAlgebraic_of_mem (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => commutator3 ψ (ι ∘ π) / commutator3 ψ ι, IsAlgebraic (adjoin Ω (Φ Qbar ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => isAlgebraic_of_mem (subset_adjoin Ω _ (subset_adjoin Qbar _ h))
  exact isAlgebraic_image_of_algebraic_over_adjoin (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end UniformBounds2.ProductEmbeddingReduction
