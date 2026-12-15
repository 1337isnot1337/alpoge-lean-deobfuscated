/- Reading edition
Combines linearity of determinant coordinates, a Cramer exchange identity, localization
cover uniqueness and frame-change bookkeeping to show atlas Witt relation families are
Cramer compatible and agree across frames.
-/

module
public import P.AbelianHeights.A.AtlasRelationAssembly
public import P.AbelianHeights.F.FormallySmoothTwistedDerivationLift
public import P.AbelianHeights.T.TwistedLengthTwoWittRing
public import P.AbelianHeights.W.WittCarryPolynomialIdentities
public import P.AbelianHeights.I.IntegerVanishingAndFrameRelation
public import P.AbelianHeights.K.KaehlerFactorizationOfFrobDerivations
public import P.AbelianHeights.C.CoordinateChangeTransportProof
public import P.AbelianHeights.K.KaehlerFactorizationConsequence

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open SlotRelation Matrix

namespace atlasRelationsCompatible

section Slot
variable {k : Type} [Field k] {𝒮 : ProductCompatibility k} {T : Type} [CommRing T] [Algebra k T] (M : ImportedModel 𝒮 T)

private theorem boxCoord_eq_det_updateCol2 (l : FunctionDualIndex 𝒮) (ω : M.dualNumberDatum.forms2) : augmentedFormDet M l ω =
    ((Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.dualFormData.form (l.2 i) (j.elim 0 fun b => M.dualNumberDatum.derivVector (M.dualFormData.func (l.1 b)))).updateCol none
      fun i => M.dualFormData.form (l.2 i) ω).det := by
  unfold augmentedFormDet
  congr 1
  ext i j
  cases j <;> simp [Matrix.updateCol_apply]

private def boxCoordLinearMap (l : FunctionDualIndex 𝒮) : M.dualNumberDatum.forms2 →ₗ[T] T where
  toFun := augmentedFormDet M l
  map_add' ω ω' := by
    rw [boxCoord_eq_det_updateCol2, boxCoord_eq_det_updateCol2, boxCoord_eq_det_updateCol2, ← Matrix.det_updateCol_add]
    congr 2
    ext i
    simp
  map_smul' t ω := by
    rw [boxCoord_eq_det_updateCol2, boxCoord_eq_det_updateCol2, RingHom.id_apply, smul_eq_mul, ← Matrix.det_updateCol_smul]
    congr 2
    ext i
    simp

private theorem box_coord_add (l : FunctionDualIndex 𝒮) (ω ω' : M.dualNumberDatum.forms2) : augmentedFormDet M l (ω + ω') = augmentedFormDet M l ω + augmentedFormDet M l ω' :=
  (boxCoordLinearMap M l).map_add ω ω'

private theorem box_coord_smul (l : FunctionDualIndex 𝒮) (t : T) (ω : M.dualNumberDatum.forms2) : augmentedFormDet M l (t • ω) = t * augmentedFormDet M l ω :=
  (boxCoordLinearMap M l).map_smul t ω

private theorem boxCoord_sum (l : FunctionDualIndex 𝒮) {κ : Type} (s : Finset κ) (ω : κ → M.dualNumberDatum.forms2) :
    augmentedFormDet M l (∑ i ∈ s, ω i) = ∑ i ∈ s, augmentedFormDet M l (ω i) :=
  map_sum (boxCoordLinearMap M l) ω s

private theorem box_coord_exact_eq_zero (l : FunctionDualIndex 𝒮) (z : M.dualNumberDatum.poleBoundedSubmodule2 𝒮.order) :
    augmentedFormDet M l (M.dualNumberDatum.derivVector z) = 0 := by
  have h := M.dual_form_orthonormal (fun j => ((finSuccEquiv 𝒮.rank) j).elim z fun b => M.dualFormData.func (l.1 b))
    (fun i => l.2 ((finSuccEquiv 𝒮.rank) i))
  rw [augmentedFormDet, ← Matrix.det_submatrix_equiv_self (finSuccEquiv 𝒮.rank).symm.symm]
  convert h using 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
  cases (finSuccEquiv 𝒮.rank) j <;> rfl

end Slot

private theorem det_mul_eq_sum_update_det {B E : Type} [CommRing B] {g : ℕ} (η : E → Fin g → B) (D : (Fin g → E) → B)
    (hDetEq19 : ∀ I, (Matrix.of fun i => η (I i)).det = D I) (I : Fin g → E) (e : E) (a : Fin g) :
    D I * η e a = ∑ j, D (Function.update I j e) * η (I j) a := by
  have h := congrFun (Matrix.mulVec_cramer (Matrix.of fun i => η (I i))ᵀ (η e)) a
  rw [Matrix.det_transpose, hDetEq19] at h
  rw [← smul_eq_mul, ← Pi.smul_apply, ← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose, ← hDetEq19]
  refine congrArg₂ (· * ·) (congrArg Matrix.det ?_) rfl
  ext i b
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.updateRow_apply, hij, Function.update_of_ne hij]

private theorem eq_of_localization_away_eq_of_span_top2 {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) : u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

section Approximation3
variable {p g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : DifferentialReductionData g n n' ι B S R K}

private theorem exists_scaled_witt_relation [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (hKaehler2 : JacobianDeltaCorrection) (hT : FrameTwistDecomposition) {f' : σ → B} {W' : B}
    (F' : JacobianCoordinates ℤ f' W') {δ : B → R} {weight7 : Fin g → 𝒟.forms2} {basePoint10 : σ → Fin g → 𝒟.forms2}
    (hδ : IsPDerivation p 𝒟.base 1 δ) (hF' : 𝒟.hasWittPair p F' δ weight7 basePoint10) {ε : R} {j : B → R}
    {coords7 : Fin g → 𝒟.forms2} (hj : IsPDerivation p 𝒟.base ε j) (hWittRel : 𝒟.FrobeniusFrameCondition p ε j coords7) (a : Fin g) :
    ∃ z : 𝒟.poleBoundedSubmodule2 n, 𝒟.base W' ^ p • coords7 a =
      ε • weight7 a + ∑ s, j (f' s) • basePoint10 s a + 𝒟.derivVector z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, hWittBound3⟩ := hKaehler2 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.refl2 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.correctedDelta p 𝒟.base δ) (F'.partialFrobenius p 𝒟.base))
    (Option.elim · weight7 basePoint10) ε j coords7 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) hWittRel.refl2
    (by simp [DifferentialReductionData.Morphism2.refl2, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [DifferentialReductionData.Morphism2.refl2, Fintype.sum_option] using
        hWittBound3 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [DifferentialReductionData.Morphism2.push_refl] at hz
  simpa [DifferentialReductionData.Morphism2.refl2, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

end Approximation3

private theorem transformed_combination_eq {A G τ : Type} [CommRing A] [Fintype G] [Fintype τ] (w w' : A) (c : G → A)
    (S₀ S₀' : G → A) (S S' : τ → G → A) (d d' b₀ : τ → A) (b : τ → τ → A)
    (h₀ : ∀ a, w' * S₀ a = w * S₀' a + ∑ s, b₀ s * S' s a)
    (h : ∀ i a, w' * S i a = ∑ s, b i s * S' s a)
    (hd : ∀ s, w * d' s = b₀ s + ∑ i, d i * b i s) :
    w' * (∑ a, c a * S₀ a + ∑ i, (∑ a, c a * S i a) * d i) =
      w * (∑ a, c a * S₀' a + ∑ s, (∑ a, c a * S' s a) * d' s) := by
  have hrw : ∀ (U₀ : G → A) (U : τ → G → A) (e : τ → A),
      ∑ a, c a * U₀ a + ∑ i, (∑ a, c a * U i a) * e i = ∑ a, c a * (U₀ a + ∑ i, e i * U i a) := by
    intro U₀ U e
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrw, hrw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, mul_left_comm w]
  congr 1
  have e1 : ∀ i, w' * (d i * S i a) = d i * ∑ s, b i s * S' s a := fun i => by rw [mul_left_comm, h]
  have e2 : ∀ s, w * (d' s * S' s a) = (b₀ s + ∑ i, d i * b i s) * S' s a := fun s => by
    rw [← mul_assoc, hd]
  rw [mul_add, h₀, Finset.mul_sum, mul_add, Finset.mul_sum]
  simp only [e1, e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [hp : Fact p.Prime] {k E Θ : Type} [Field k] [CharP k p] [Fintype E] [DecidableEq E]
  [Fintype Θ] {𝒮 : ProductCompatibility k}

private theorem jacobian_pow_mul_frameCombination {T : Type} [CommRing T] [Nontrivial T] [Algebra k T] (M : ImportedModel 𝒮 T)
    {Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim} (η : ModelDerivationData M Λ) (l : FunctionDualIndex 𝒮) (ϖ : Fin 𝒮.dim → M.dualNumberDatum.forms2)
    (I : Fin 𝒮.dim → E) (e : E) :
    M.coord (𝒮.red (Λ.D I)) ^ p * frameCombination M p l (η.η e) ϖ =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * frameCombination M p l (η.η (I j)) ϖ := by
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  have hc : ∀ a, M.coord (𝒮.red (Λ.D I)) ^ p * M.dualNumberDatum.base (η.η e a) ^ p =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * M.dualNumberDatum.base (η.η (I j) a) ^ p := by
    intro a
    have h := congrArg (frobenius T p ∘ M.dualNumberDatum.base)
      (det_mul_eq_sum_update_det η.η (fun I => algebraMap _ _ (Λ.D I)) η.det_eq I e a)
    simp only [Function.comp_apply, map_mul, map_sum] at h
    simpa only [frobenius_def, M.hBaseCoord] using h
  simp only [frameCombination, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, hc a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {𝒜 : LiftingAtlas 𝒮} {Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim} {η : AtlasDerivationData 𝒜 Λ}
  {P₀ : FunctionDualIndex 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : FunctionDualIndex 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}

private theorem cramerCompatible_of_atlasFamily (hD : isAtlasPolynomialFamily η p P₀ P) : cramerCompatible Λ p P₀ P := by
  obtain ⟨δ₀, basePoint9, ϖ, -, -, hValuationAux12⟩ := hD.1
  have e₀ := fun l f e => (hValuationAux12 l f e).1
  have e₁ := fun l f e => (hValuationAux12 l f e).2
  intro l f e I
  refine ⟨𝒜.inj_map ?_, fun i => 𝒜.inj_map ?_⟩
  · simp only [map_mul, map_pow, map_sum, e₀]
    exact jacobian_pow_mul_frameCombination 𝒜.gen η.gen l (basePoint9 f) I e
  · simp only [map_mul, map_pow, map_sum, e₁]
    exact jacobian_pow_mul_frameCombination 𝒜.gen η.gen l (ϖ f i) I e

private theorem localized_relation_frame_change (hD : isAtlasPolynomialFamily η p P₀ P) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (hδ : IsPDerivation p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c) (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w))
    (l : FunctionDualIndex 𝒮) (f f' : 𝒮.Frame) (e : E) :
    algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f')) ^ p *
        (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i))) =
      algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f)) ^ p *
        (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).dualNumberDatum.injective p
  have := (𝒜.loc a).smoothOverBase
  obtain ⟨δ', hDeltaPos, hDeltaSpec⟩ := twisted_derivation_extends_formally_smooth (exists_twisted_witt_ring floor_mismatch_properties) p 𝒮.Base
    (𝒜.loc a).Red2 (Localization.Away c) (y.comp (𝒜.loc a).dualNumberDatum.base) 1
    (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).hBaseCoord, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, basePoint9, ϖ, hδ₀, hF, hValuationAux12⟩ := hD.2 a
  have hKaehler2 := frame_twisted_derivation_relation exists_kaehler_factorization
  have hT := coordinate_change_transport_holds (kaehler_factorization_assembly exists_kaehler_factorization)
  obtain ⟨hb, hBase, -, -, -⟩ := hKaehler2 p _ _ _ _ _ ((𝒜.loc a).polynomialJacobianCoords f) (𝒜.loc a).dualNumberDatum.base δ₀ hδ₀
  obtain ⟨-, -, -, -, hWittBound3⟩ := hKaehler2 p _ _ _ _ _ ((𝒜.loc a).polynomialJacobianCoords f) (𝒜.loc a).dualNumberDatum.base δ₀ hδ₀
  have h₀ : ∀ b, y ((𝒜.loc a).dualNumberDatum.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (augmentedFormDet (𝒜.loc a) l (basePoint9 f b)) = y ((𝒜.loc a).dualNumberDatum.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      y (augmentedFormDet (𝒜.loc a) l (basePoint9 f' b)) + ∑ s, y (((𝒜.loc a).polynomialJacobianCoords f).correctedDelta p (𝒜.loc a).dualNumberDatum.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) * y (augmentedFormDet (𝒜.loc a) l (ϖ f' s b)) := fun b => by
    obtain ⟨z, hz⟩ := exists_scaled_witt_relation hKaehler2 hT ((𝒜.loc a).polynomialJacobianCoords f') hδ₀ (hF f') hb (hF f).1 b
    have := congrArg (fun ω => y (augmentedFormDet (𝒜.loc a) l ω)) hz
    simpa only [box_coord_add, box_coord_smul, boxCoord_sum, box_coord_exact_eq_zero, add_zero, map_mul, map_pow, map_add,
      map_sum] using this
  have h₁ : ∀ i b, y ((𝒜.loc a).dualNumberDatum.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (augmentedFormDet (𝒜.loc a) l (ϖ f i b)) = ∑ s, y (((𝒜.loc a).polynomialJacobianCoords f).partialFrobenius p (𝒜.loc a).dualNumberDatum.base i
        (algebraMap _ _ (𝒮.frame f' s))) * y (augmentedFormDet (𝒜.loc a) l (ϖ f' s b)) := fun i b => by
    obtain ⟨z, hz⟩ := exists_scaled_witt_relation hKaehler2 hT ((𝒜.loc a).polynomialJacobianCoords f') hδ₀ (hF f') (hBase i)
      ((hF f).2 i) b
    have := congrArg (fun ω => y (augmentedFormDet (𝒜.loc a) l ω)) hz
    simpa only [box_coord_add, box_coord_smul, boxCoord_sum, box_coord_exact_eq_zero, add_zero, zero_mul, zero_add, map_mul,
      map_pow, map_add, map_sum, map_zero] using this
  have hd : ∀ s, y ((𝒜.loc a).dualNumberDatum.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      δ' (algebraMap _ _ (𝒮.frame f' s)) = y (((𝒜.loc a).polynomialJacobianCoords f).correctedDelta p (𝒜.loc a).dualNumberDatum.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) + ∑ i, δ' (algebraMap _ _ (𝒮.frame f i)) *
        y (((𝒜.loc a).polynomialJacobianCoords f).partialFrobenius p (𝒜.loc a).dualNumberDatum.base i (algebraMap _ _ (𝒮.frame f' s))) :=
    fun s => by simpa only [one_mul] using hWittBound3 _ y 1 δ' hDeltaPos (algebraMap _ _ (𝒮.frame f' s))
  have e₀ := fun l f e => (hValuationAux12 l f e).1
  have e₁ := fun l f e => (hValuationAux12 l f e).2
  simp only [map_mul, map_pow, map_add, map_sum, ← hy, e₀, e₁, ← (𝒜.loc a).hBaseCoord, ← hDeltaSpec, frameCombination]
  exact transformed_combination_eq _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd

end atlasRelationsCompatible

open atlasRelationsCompatible in
public theorem atlasRelationsCompatible_holds : atlasRelationsCompatible := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD
  refine ⟨cramerCompatible_of_atlasFamily hD, fun A _ x δ hx hδ l f f' e => ?_⟩
  obtain ⟨s, hs, hc⟩ := hx
  refine eq_of_localization_away_eq_of_span_top2 hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact localized_relation_frame_change hD x δ hδ c a y hy l f f' e

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
