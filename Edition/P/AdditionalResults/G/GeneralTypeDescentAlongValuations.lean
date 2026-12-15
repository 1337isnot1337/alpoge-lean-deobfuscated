/- Reading edition
Collects algebraicity, transcendence basis and valuation lemmas used to transfer a
general-type property between function fields related by valuation residue maps and common
field extensions.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.P.PlacesValuationsAndZeroDensity
set_option autoImplicit false

noncomputable section
namespace UniformBounds2.AlgebraicExtensionComparison
open IntermediateField Set MvPolynomial

theorem isAlgebraic_map_of_base_range {A B X Y : Type} [CommRing A] [CommRing B] [Field X] [Field Y] [Algebra A X] [Algebra B Y] [FaithfulSMul A X] [FaithfulSMul B Y] (f : X →+* Y)
    (h : ∀ a, f (algebraMap A X a) ∈ range (algebraMap B Y)) {x : X} (a : IsAlgebraic A x) : IsAlgebraic B (f x) := by
  have i := FaithfulSMul.algebraMap_injective B Y
  choose g e using h
  let G : A →+* B := ⟨⟨⟨g, i (by simp [e])⟩, fun _ _ => i (by simp [e])⟩, i (by simp [e]), fun _ _ => i (by simp [e])⟩
  refine a.ringHom_of_comp_eq G f (fun a b c => ?_) (RingHom.ext e)
  exact FaithfulSMul.algebraMap_injective A X (f.injective ((e a).symm.trans ((congrArg _ c).trans (e b))))
theorem isAlgebraic_of_algHom_image {B X Y : Type} [CommRing B] [Field X] [Field Y] [Algebra B X] [Algebra B Y] (f : X →ₐ[B] Y) {x : X} (a : IsAlgebraic B (f x)) : IsAlgebraic B x :=
  (isAlgebraic_algHom_iff f f.toRingHom.injective).1 a
theorem isTranscendenceBasis_of_intermediateField {q E κ : Type} [Field q] [Field E] [Algebra q E] (T : IntermediateField q E) (y : κ → T) (i : AlgebraicIndependent q (Subtype.val ∘ y))
    (h : ∀ x ∈ T, IsAlgebraic (Algebra.adjoin q (range (Subtype.val ∘ y))) x) : IsTranscendenceBasis q y := by
  refine (AlgebraicIndependent.of_comp T.val i).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => isAlgebraic_of_algHom_image (IsScalarTower.toAlgHom _ T E) (isAlgebraic_map_of_base_range (RingHom.id E) ?_ (h x x.2))⟩
  rintro ⟨a, m⟩
  rw [range_comp, show Subtype.val '' range y = T.val '' range y from rfl, Algebra.adjoin_image] at m
  obtain ⟨b, m, e⟩ := m
  exact ⟨⟨b, m⟩, e⟩
theorem mid (k₁ k₂ : Type) {K₁ K₂ F E κ : Type} [Field k₁] [Field k₂] [Field K₁] [Field K₂] [Field F] [Field E] [Algebra k₁ K₁] [Algebra k₂ K₂] [Algebra k₁ F] [Algebra k₂ F]
    [Algebra F E] (f₁ : K₁ →+* E) (f₂ : K₂ →+* E) (c₁ : ∀ c, f₁ (algebraMap k₁ K₁ c) = algebraMap F E (algebraMap k₁ F c))
    (c₂ : ∀ c, f₂ (algebraMap k₂ K₂ c) = algebraMap F E (algebraMap k₂ F c)) (fg : (⊤ : IntermediateField k₂ K₂).FG) {y : κ → K₂} (b₂ : IsTranscendenceBasis k₂ y)
    (b : IsTranscendenceBasis F (f₂ ∘ y)) (m : ∀ i, f₂ (y i) ∈ range f₁) (l : ∀ a, f₁ a ∈ adjoin F (range f₂)) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra F T) (_ : Algebra k₁ T) (_ : Algebra k₂ T) (_ : IsScalarTower k₁ F T) (_ : IsScalarTower k₂ F T) (j₁ : K₁ →ₐ[k₁] T) (j₂ : K₂ →ₐ[k₂] T),
      (⊤ : IntermediateField F T).FG ∧ Algebra.IsAlgebraic (adjoin F (range j₁)) T ∧ adjoin F (range j₂) = ⊤ ∧ Algebra.trdeg F T = Algebra.trdeg k₂ K₂ := by
  classical
  let T := adjoin F (range f₂)
  let _ : Algebra k₁ T := ((algebraMap F T).comp (algebraMap k₁ F)).toAlgebra
  let _ : Algebra k₂ T := ((algebraMap F T).comp (algebraMap k₂ F)).toAlgebra
  let j₁ : K₁ →ₐ[k₁] T := { f₁.codRestrict T l with commutes' := fun c => Subtype.ext (c₁ c) }
  let j₂ : K₂ →ₐ[k₂] T := { f₂.codRestrict T fun a => subset_adjoin _ _ ⟨a, rfl⟩ with commutes' := fun c => Subtype.ext (c₂ c) }
  have tb : IsTranscendenceBasis F (j₂ ∘ y) := isTranscendenceBasis_of_intermediateField T _ b.1 fun x _ => b.isAlgebraic.1 x
  have top : adjoin F (range j₂) = ⊤ := lift_injective T (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun _ => rfl, j₁, j₂, ?_,
    ⟨fun x => isAlgebraic_map_of_base_range (RingHom.id T) (fun a => ⟨⟨a.1, ?_⟩, rfl⟩) (tb.isAlgebraic_field.1 x)⟩, top, tb.cardinalMk_eq_trdeg.symm.trans b₂.cardinalMk_eq_trdeg⟩
  · obtain ⟨G, hG⟩ := fg
    refine ⟨G.image j₂, top_le_iff.1 (top.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => ?_)))⟩
    have le : adjoin k₂ (G : Set K₂) ≤ ((adjoin F (G.image j₂ : Set T)).toSubfield.comap (j₂ : K₂ →+* T)).toIntermediateField fun c =>
        Subfield.mem_comap.2 ((j₂.commutes c).symm ▸ (adjoin F (G.image j₂ : Set T)).algebraMap_mem (algebraMap k₂ F c)) :=
      adjoin_le_iff.2 fun g hg => subset_adjoin F _ (Finset.mem_coe.2 (Finset.mem_image_of_mem j₂ hg))
    exact le (hG.ge trivial)
  · have le : adjoin F (range (j₂ ∘ y)) ≤ adjoin F (range j₁) := adjoin.mono F _ _ (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, e⟩ := m i
      exact ⟨a, Subtype.ext e⟩)
    exact le a.2
section
variable {k R S κ : Type} [Field k] [Field R] [Field S] [Algebra k R] [Algebra k S] {O : ValuationSubring R} (φ : O →+* S)
  (c : ∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) (y : κ → O)
include c
theorem reduce2 (P : MvPolynomial κ k) : ∃ h, φ ⟨aeval (Subtype.val ∘ y) P, h⟩ = aeval (φ ∘ y) P := by
  suffices h : ∃ a : O, a.1 = aeval (Subtype.val ∘ y) P ∧ φ a = aeval (φ ∘ y) P from h.elim fun a h => ⟨h.1 ▸ a.2, (congrArg φ (Subtype.ext h.1)).symm.trans h.2⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact (c a).elim fun h e => ⟨⟨_, h⟩, (aeval_C _ _).symm, e.trans (aeval_C _ _).symm⟩
  | add P Q h h' => exact h.elim fun a h => h'.elim fun b h' => ⟨a + b, by simp [h, h'], by simp [h, h']⟩
  | mul_X P i h => exact h.elim fun a h => ⟨a * y i, by simp [h], by simp [h]⟩
variable (ker : ∀ a : O, O.valuation a < 1 → φ a = 0) (w : AlgebraicIndependent k (φ ∘ y))
include ker w
theorem valuation_aeval_eq_one4 {P : MvPolynomial κ k} (p : P ≠ 0) : O.valuation (aeval (Subtype.val ∘ y) P) = 1 := (reduce2 φ c y P).elim fun h e =>
  (O.valuation_le_one ⟨_, h⟩).eq_of_not_lt fun l => p (w.eq_zero_of_aeval_eq_zero P (e.symm.trans (ker ⟨_, h⟩ l)))
theorem algebraicIndependent_option_of_valuation_lt_one {t : R} (t0 : t ≠ 0) (t1 : O.valuation t < 1) : AlgebraicIndependent k fun o : Option κ => o.elim t (Subtype.val ∘ y) := by
  have i : AlgebraicIndependent k (Subtype.val ∘ y) := algebraicIndependent_iff.2 fun P e => by_contra fun p => by simpa [e] using valuation_aeval_eq_one4 φ c y ker w p
  refine i.option_iff_transcendental t |>.2 fun a => ?_
  obtain ⟨u, m, r, hNonzero, e⟩ := a.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero t0)
  have hAdjoinSurj : ∀ r : Algebra.adjoin k (range (Subtype.val ∘ y)), ∃ P, aeval (Subtype.val ∘ y) P = r.1 := fun r => (Algebra.adjoin_range_eq_range_aeval k _).le r.2
  have huMem15 : u ∈ O := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem x h => exact h ▸ (O.valuation_le_one_iff _).1 t1.le
    | algebraMap r => exact (hAdjoinSurj r).elim fun P e => (show _ = algebraMap _ R r from e) ▸ (reduce2 φ c y P).1
    | add _ _ _ _ a b => exact O.add_mem _ _ a b
    | mul _ _ _ _ a b => exact O.mul_mem _ _ a b
  obtain ⟨P, hP⟩ := hAdjoinSurj r
  have := valuation_aeval_eq_one4 φ c y ker w (P := P) fun z => hNonzero (Subtype.ext (by rw [← hP, z, map_zero]; rfl))
  rw [hP, show r.1 = t * u from e.symm, map_mul] at this
  exact ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 huMem15)).trans_lt t1).ne this
end
theorem exists_rational_transcendence_descent {k R ι : Type} [Field k] [CharZero k] [Field R] [CharZero R] [Algebra k R] {z : ι → R} (b : IsTranscendenceBasis k z) {G : Set R} (f : G.Finite) :
    ∃ (σ : Type) (_ : Fintype σ) (s : σ → k), AlgebraicIndependent ℚ s ∧ ∀ g ∈ G, IsAlgebraic (Algebra.adjoin ℚ (range z ∪ range (algebraMap k R ∘ s))) g := by
  obtain ⟨τ, B, hB⟩ := exists_isTranscendenceBasis' ℚ k
  have a := (hB.sumElim_comp b).isAlgebraic
  obtain ⟨I, admissible_cast_inv, hIFinite, -, hClosure⟩ := Matroid.exists_subset_finite_closure_of_subset_closure (M := AlgebraicIndependent.matroid ℚ R) f
    (Y := range (Sum.elim z (algebraMap k R ∘ B))) fun g _ => by rw [AlgebraicIndependent.matroid_closure_eq]; exact a.1 g
  have preimageFintype := (hIFinite.preimage (f := algebraMap k R ∘ B) ((algebraMap k R).injective.comp hB.1.injective).injOn).fintype
  refine ⟨_, preimageFintype, B ∘ Subtype.val, hB.1.comp _ Subtype.val_injective, fun g m => ?_⟩
  have := hClosure m
  rw [AlgebraicIndependent.matroid_closure_eq] at this
  refine IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono fun x h => ?_) this
  obtain ⟨j | j, rfl⟩ := admissible_cast_inv h
  exacts [.inl ⟨j, rfl⟩, .inr ⟨⟨j, h⟩, rfl⟩]
theorem both (q : Type) {k X ι σ : Type} [Field q] [CharZero q] [Algebra.IsAlgebraic ℚ q] [Field k] [CharZero k] [Field X] [CharZero X] [Algebra k X] [Algebra q X]
    {s : σ → k} (a : AlgebraicIndependent ℚ s) {x : ι → X} (b : AlgebraicIndependent k x) : AlgebraicIndependent q (Sum.elim x (algebraMap k X ∘ s)) :=
  (a.sumElim_comp b).extendScalars q
theorem exists_valuation_extension_algebraicClosure {R S : Type} [Field R] [Field S] (O : ValuationSubring R) (φ : O →+* S) : ∃ (V : ValuationSubring (AlgebraicClosure R)) (ξ : V →+* AlgebraicClosure S),
    (∀ a : O, ∃ h, ξ ⟨algebraMap R _ a, h⟩ = algebraMap S _ (φ a)) ∧ ∀ a : V, ξ a = 0 ↔ V.valuation a < 1 := by
  let e := O.toSubring.equivMapOfInjective _ (algebraMap R (AlgebraicClosure R)).injective
  obtain ⟨V, h, ξ, h1, h2⟩ := BoundContext.exists_valuationSubring_extending_hom _ ((algebraMap S (AlgebraicClosure S)).comp (φ.comp e.symm.toRingHom))
  exact ⟨V, ξ, fun a => ⟨h (e a).2, (h1 (e a)).trans (congrArg (fun x => algebraMap S _ (φ x)) (e.symm_apply_apply a))⟩, h2⟩
theorem mem_valuationSubring_of_isAlgebraic2 {k E : Type} [Field k] [Field E] [Algebra k E] (V : ValuationSubring E) (h : ∀ c, algebraMap k E c ∈ V) {a : E} (al : IsAlgebraic k a) : a ∈ V :=
  (V.mem_or_inv_mem a).elim id fun m => inv_inv a ▸ Subalgebra.inv_mem_of_algebraic (K := k) ⟨V.toSubsemiring, h⟩ (x := ⟨a⁻¹, m⟩) al.inv
theorem isAlgebraic_of_mem_adjoin4 {q E A : Type} [Field q] [Field E] [Algebra q E] [CommRing A] [IsDomain A] [Algebra A E] {s : Set E} (h0 : ∀ c, IsAlgebraic A (algebraMap q E c))
    (h : ∀ x ∈ s, IsAlgebraic A x) (x : E) (m : x ∈ adjoin q s) : IsAlgebraic A x :=
  adjoin_induction q h h0 (fun _ _ _ _ a b => a.add b) (fun _ _ a => a.inv) (fun _ _ _ _ a b => a.mul b) m
theorem map_mem_of_mem_adjoin3 {q X F E : Type} [Field q] [Field X] [Field F] [Field E] [Algebra q X] [Algebra F E] (f : X →+* E) (T : IntermediateField F E) {s : Set X}
    (h0 : ∀ c, f (algebraMap q X c) ∈ T) (h : ∀ x ∈ s, f x ∈ T) (x : X) (m : x ∈ adjoin q s) : f x ∈ T :=
  (adjoin_le_iff (T := (T.toSubfield.comap f).toIntermediateField h0)).2 h m
theorem isAlgebraic_of_mem_subalgebra {q E : Type} [Field q] [Field E] [Algebra q E] {A : Subalgebra q E} {x : E} (m : x ∈ A) : IsAlgebraic A x := isAlgebraic_algebraMap (⟨x, m⟩ : A)
theorem isAlgebraic_over_adjoin_of_basis_mem (F : Type) {q X ι κ : Type} [Field q] [Field F] [Field X] [Algebra q F] [Algebra F X] [Algebra q X] [IsScalarTower q F X] {z : ι → X} {y : κ → X}
    (b : IsTranscendenceBasis q z) (h : ∀ i, z i ∈ Algebra.adjoin F (range y)) : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) X :=
  ⟨fun x => isAlgebraic_map_of_base_range (RingHom.id X) (fun a => ⟨⟨a.1, Algebra.adjoin_le (S := (Algebra.adjoin F (range y)).restrictScalars q) (range_subset_iff.2 h) a.2⟩, rfl⟩) (b.isAlgebraic.1 x)⟩
theorem transcendenceBasis_algebraicClosure_base {q X κ : Type} [Field q] [Field X] [Algebra q X] {y : κ → X} (b : IsTranscendenceBasis q y) :
    IsTranscendenceBasis (algebraicClosure q (AlgebraicClosure X)) (algebraMap X (AlgebraicClosure X) ∘ y) :=
  have b' : IsTranscendenceBasis q (algebraMap X (AlgebraicClosure X) ∘ y) := b.algebraMap_comp
  (b'.1.extendScalars _).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_over_adjoin_of_basis_mem _ b' fun i => Algebra.subset_adjoin ⟨i, rfl⟩)
theorem isAlgebraic_image_of_algebraic_base (k : Type) {q X : Type} [Field k] [CharZero k] [Field q] [CharZero q] [Algebra.IsAlgebraic ℚ q] [Field X] [CharZero X] [Algebra k X] (f : q →+* X) (c : q) :
    IsAlgebraic k (f c) := ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom f.toRatAlgHom).tower_top k
theorem finGen_of_tower (F : Type) {q X : Type} [Field q] [Field F] [Field X] [Algebra q F] [Algebra F X] [Algebra q X] [IsScalarTower q F X] (h : FinitelyGeneratedExtension q X) : FinitelyGeneratedExtension F X :=
  have := fg_top_iff.1 h
  fg_top_iff.2 (.of_comp q F X)
theorem valuation_lt_one_comap_iff {L E : Type} [Field L] [Field E] (f : L →+* E) (V : ValuationSubring E) (a : L) : V.valuation (f a) < 1 ↔ (V.comap f).valuation a < 1 :=
  (Valuation.isEquiv_iff_val_le_one (v := V.valuation.comap f) |>.2 fun {_} => (V.valuation_le_one_iff _).trans ((V.comap f).valuation_le_one_iff _).symm).lt_one_iff_lt_one
theorem swap (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down : UniformBounds2.GeneralTypeDescends) (k₁ k₂ F : Type) {K₁ K₂ E κ : Type} [Field k₁] [Field k₂] [CharZero k₁] [CharZero k₂] [Field K₁] [Field K₂] [Field F] [Field E]
    [Algebra k₁ K₁] [Algebra k₂ K₂] [Algebra k₁ F] [Algebra k₂ F] [Algebra F E] (f₁ : K₁ →+* E) (f₂ : K₂ →+* E)
    (c₁ : ∀ c, f₁ (algebraMap k₁ K₁ c) = algebraMap F E (algebraMap k₁ F c)) (c₂ : ∀ c, f₂ (algebraMap k₂ K₂ c) = algebraMap F E (algebraMap k₂ F c)) (fg : FinitelyGeneratedExtension k₂ K₂)
    {y : κ → K₂} (b₂ : IsTranscendenceBasis k₂ y) (b : IsTranscendenceBasis F (f₂ ∘ y)) (m : ∀ i, f₂ (y i) ∈ range f₁) (l : ∀ a, f₁ a ∈ adjoin F (range f₂))
    (g : GT.GeneralType2 k₁ K₁) : GT.GeneralType2 k₂ K₂ := by
  obtain ⟨T, _, _, _, _, _, _, j₁, j₂, h1, h2, h3, h4⟩ := mid k₁ k₂ f₁ f₂ c₁ c₂ fg b₂ b m l
  exact down k₂ F T K₂ j₂ fg ⟨h3, h4⟩ (sub k₁ F T K₁ j₁ g h1 h2)
open Coordinates4 (Qbar)
theorem low (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down : UniformBounds2.GeneralTypeDescends) (lift : UniformBounds2.FieldExtensionTransfer) {k S Ω L σ κ : Type} [Field k] [CharZero k] [Field S] [Algebra k S] [Field Ω] [Field L] [Algebra Qbar Ω]
    [Algebra Ω L] [Algebra Qbar L] [IsScalarTower Qbar Ω L] [Fintype σ] [Fintype κ] (fg : FinitelyGeneratedExtension Qbar L) {t : Option σ → Ω} {y : κ → L} (hTBasis2 : IsTranscendenceBasis Qbar t)
    (hBasis23 : IsTranscendenceBasis Ω y) {O : ValuationSubring L} (ξ : O →+* AlgebraicClosure S) (ker : ∀ a, ξ a = 0 ↔ O.valuation a < 1) (hQBarMem : ∀ c, algebraMap Qbar L c ∈ O)
    (t1 : O.valuation (algebraMap Ω L (t none)) < 1) {s : σ → k} (hs : AlgebraicIndependent ℚ s) {w : κ → S} (hTransBasis13 : IsTranscendenceBasis k w)
    (r1 : ∀ j, ∃ h, ξ ⟨algebraMap Ω L (t (some j)), h⟩ = algebraMap k _ (s j)) (r2 : ∀ i, ∃ h, ξ ⟨y i, h⟩ = algebraMap S _ (w i)) {G : Set S} (hG : adjoin k G = ⊤)
    (hRangeMem5 : ∀ g ∈ G, algebraMap S _ g ∈ range ξ) (gt : GT.GeneralType2 k S) : GT.GeneralType2 Ω L := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  let _ : Algebra Qbar (AlgebraicClosure S) := (ξ.comp ((algebraMap Qbar L).codRestrict O hQBarMem)).toAlgebra
  let u := Sum.elim (algebraMap Ω L ∘ t) y
  let e : κ ⊕ σ → Option σ ⊕ κ := Sum.elim .inr (.inl ∘ some)
  have b' : IsTranscendenceBasis k (algebraMap S (AlgebraicClosure S) ∘ w) := hTransBasis13.algebraMap_comp
  choose hMemO17 hWitness using show ∀ j, ∃ h, ξ ⟨u (e j), h⟩ = Sum.elim (algebraMap S _ ∘ w) (algebraMap k _ ∘ s) j from Sum.rec r2 r1
  have hIntegralAt2 : IsValuationAdaptedBasis Qbar O u (.inl none) := ⟨by
    have := (hTBasis2.sumElim_comp hBasis23).comp_equiv (Equiv.sumComm _ _)
    rwa [show _ ∘ _ = u from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this, t1, fun P p0 p1 => by
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P e (by rintro (_ | _) (_ | _) <;> simp [e]) (by
      rintro ((_ | j) | j) m
      exacts [absurd m p1, ⟨.inr j, rfl⟩, ⟨.inl j, rfl⟩])
    rw [aeval_rename]
    exact valuation_aeval_eq_one4 ξ (fun c => ⟨hQBarMem c, rfl⟩) (fun j => ⟨_, hMemO17 j⟩) (fun a => (ker a).2) ((_root_.funext hWitness : ξ ∘ _ = _) ▸ both Qbar hs b'.1) fun z => p0 (by rw [z, map_zero])⟩
  obtain ⟨-, huMem15, -, -, -, hExtendHom⟩ := dvr_of_transcendence_center Qbar L fg _ O u _ hIntegralAt2
  have lo : IsLocalHom ξ := ⟨fun a h => (O.valuation_eq_one_iff a).2 ((O.valuation_le_one a).eq_of_not_lt fun l => h.ne_zero ((ker a).2 l))⟩
  let S₁ := IsLocalRing.ResidueField O
  let ρ : S₁ →+* AlgebraicClosure S := IsLocalRing.ResidueField.lift ξ
  let _ : Algebra Qbar S₁ := ((IsLocalRing.residue O).comp ((algebraMap Qbar L).codRestrict O hQBarMem)).toAlgebra
  let r : Option σ ⊕ κ → S₁ := fun j => IsLocalRing.residue O ⟨u j, huMem15 j⟩
  obtain ⟨f₁, b₁⟩ := hExtendHom S₁ (IsLocalRing.residue O) (fun j => r j.1) IsLocalRing.residue_surjective inferInstance (fun c => ⟨hQBarMem c, rfl⟩) fun j => ⟨huMem15 j.1, rfl⟩
  let s₁ : {j : Option σ // j ≠ none} → S₁ := fun j => r (.inl j.1)
  refine lift Ω L S₁ _ κ t y none O (IsLocalRing.residue O) s₁ fg hTBasis2 hIntegralAt2 IsLocalRing.residue_surjective inferInstance (fun c => ⟨hQBarMem c, rfl⟩) (fun j => ⟨huMem15 (.inl j.1), rfl⟩) ?_
  let F := algebraicClosure k (AlgebraicClosure S)
  let k₂ := adjoin Qbar (range s₁)
  have := charZero_of_injective_algebraMap (algebraMap Qbar k₂).injective
  have mF : ∀ x : k₂, ρ x ∈ F := fun x => map_mem_of_mem_adjoin3 ρ F (fun c => mem_algebraicClosure_iff.2 (isAlgebraic_image_of_algebraic_base k (ρ.comp (algebraMap Qbar S₁)) c)) (by
    rintro _ ⟨⟨_ | j, h⟩, rfl⟩
    · exact absurd rfl h
    · exact (show _ = ρ (r (.inl (some j))) from (hWitness (.inr j)).symm) ▸ F.algebraMap_mem _) x.1 x.2
  let _ : Algebra k₂ F := ((ρ.comp (algebraMap k₂ S₁)).codRestrict F mF).toAlgebra
  have hRhoComp : ρ ∘ r ∘ .inr = algebraMap S _ ∘ w := _root_.funext fun i => hWitness (.inl i)
  have b : IsTranscendenceBasis F (ρ ∘ r ∘ .inr) := hRhoComp ▸ transcendenceBasis_algebraicClosure_base hTransBasis13
  refine swap sub down k k₂ F (algebraMap S _) ρ (fun c => (IsScalarTower.algebraMap_apply k S _ c).symm) (fun _ => rfl) (finGen_of_tower _ f₁)
    ((b.1.of_ringHom_of_comp_eq (algebraMap k₂ F) ρ (algebraMap k₂ F).injective rfl).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_over_adjoin_of_basis_mem _ b₁ ?_)) b
    (fun i => ⟨w i, (hWitness (.inl i)).symm⟩) (fun a => map_mem_of_mem_adjoin3 _ _ (fun c => ?_) (fun g m => ?_) a (hG.ge trivial)) gt
  · rintro ⟨j | j, h⟩
    · exact Subalgebra.algebraMap_mem _ (⟨_, subset_adjoin _ _ ⟨⟨j, fun z => h (congrArg _ z)⟩, rfl⟩⟩ : k₂)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
  · rw [← IsScalarTower.algebraMap_apply]
    exact (adjoin F (range ρ)).algebraMap_mem (algebraMap k F c)
  · obtain ⟨a, h⟩ := hRangeMem5 g m
    exact subset_adjoin _ _ ⟨IsLocalRing.residue O a, h⟩
section
variable {k Ω R S κ τ : Type} [Field k] [Field Ω] [Field R] [Field S] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Algebra k S]
theorem algIndep_over_of_sum_elim {t : τ → Ω} {y : κ → R} (hTBasis2 : IsTranscendenceBasis k t) (i : AlgebraicIndependent k (Sum.elim y (algebraMap Ω R ∘ t))) : AlgebraicIndependent Ω y := by
  have := hTBasis2.isAlgebraic
  have m : ∀ a : Algebra.adjoin k (range t), algebraMap Ω R a ∈ Algebra.adjoin k (range (algebraMap Ω R ∘ t)) := fun a =>
    Algebra.adjoin_le (S := (Algebra.adjoin k (range (algebraMap Ω R ∘ t))).comap (IsScalarTower.toAlgHom k Ω R))
      (range_subset_iff.2 fun j => Algebra.subset_adjoin (s := range (algebraMap Ω R ∘ t)) ⟨j, rfl⟩) a.2
  exact (AlgebraicIndependent.of_ringHom_of_comp_eq (((algebraMap Ω R).comp (Algebra.adjoin k (range t)).val.toRingHom).codRestrict _ m) (RingHom.id R)
    (AlgebraicIndependent.sumElim_iff.1 i).2 (fun a b h => Subtype.ext ((algebraMap Ω R).injective (congrArg Subtype.val h))) (RingHom.ext fun _ => rfl)).extendScalars Ω
theorem gen {t : τ → R} (i : AlgebraicIndependent k t) : IsTranscendenceBasis k fun j => (⟨t j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin k (range t)) :=
  isTranscendenceBasis_of_intermediateField _ _ i (isAlgebraic_of_mem_adjoin4 (fun c => isAlgebraic_of_mem_subalgebra (Subalgebra.algebraMap_mem _ c)) fun _ m => isAlgebraic_of_mem_subalgebra (Algebra.subset_adjoin m))
variable {O : ValuationSubring R} (φ : O →+* S)
theorem map_eq_zero_of_valuation_lt_one (lo : IsLocalHom φ) (a : O) (l : O.valuation a < 1) : φ a = 0 := by_contra fun n => l.ne ((O.valuation_eq_one_iff a).1 (lo.1 a (Ne.isUnit n)))
variable [CharZero k] (sj : Function.Surjective φ) (c : ∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c)
include sj c
theorem generalType_of_residue_generalType (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down : UniformBounds2.GeneralTypeDescends) (lift : UniformBounds2.FieldExtensionTransfer) [Fintype κ] (fg : FinitelyGeneratedExtension Ω R) {t : Ω} {y : κ → O} (tm : algebraMap Ω R t ∈ O) (t1 : φ ⟨_, tm⟩ = 0)
    (hZBasis2 : IsTranscendenceBasis k fun o : Option κ => o.elim (algebraMap Ω R t) (Subtype.val ∘ y)) (hBasis23 : IsTranscendenceBasis Ω (Subtype.val ∘ y))
    (hTransBasis13 : IsTranscendenceBasis k (φ ∘ y)) (gt : GT.GeneralType2 k S) : GT.GeneralType2 Ω R := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  obtain ⟨G, hG⟩ := gt.1
  choose lift18 hl using sj
  have hImageFinite := G.finite_toSet.image fun g => (lift18 g).1
  obtain ⟨σ, _, s, hs, al⟩ := exists_rational_transcendence_descent hZBasis2 hImageFinite
  obtain ⟨V, ξ, h1, h2⟩ := exists_valuation_extension_algebraicClosure O φ
  let E := AlgebraicClosure R
  let _ : Algebra Qbar E := (IsAlgClosed.lift : Qbar →ₐ[ℚ] E).toRingHom.toAlgebra
  have km : ∀ a : k, ∃ h, ξ ⟨algebraMap k E a, h⟩ = algebraMap k _ a := fun a => (c a).elim fun h e => by
    rw [IsScalarTower.algebraMap_apply k R E, IsScalarTower.algebraMap_apply k S (AlgebraicClosure S), ← e]
    exact h1 ⟨_, h⟩
  let T : Option σ → E := fun o => o.elim (algebraMap R E (algebraMap Ω R t)) (algebraMap k E ∘ s)
  have hTIndep : AlgebraicIndependent Qbar T := by
    have := (both Qbar hs (hZBasis2.algebraMap_comp (A := E)).1).comp (fun o : Option σ => o.elim (.inl none) .inr) (by rintro (_ | _) (_ | _) <;> simp)
    rwa [show _ ∘ _ = T from _root_.funext (Option.rec rfl fun _ => rfl)] at this
  let Ω₁ := adjoin Qbar (range T)
  let F := algebraicClosure Ω E
  have mF : ∀ x : Ω₁, x.1 ∈ F := fun x => map_mem_of_mem_adjoin3 (RingHom.id E) F (fun c => mem_algebraicClosure_iff.2 (isAlgebraic_image_of_algebraic_base Ω (algebraMap Qbar E) c)) (by
    rintro _ ⟨_ | j, rfl⟩
    · exact (show _ = T none from IsScalarTower.algebraMap_apply Ω R E t) ▸ F.algebraMap_mem _
    · exact (show _ = T (some j) from (IsScalarTower.algebraMap_apply k Ω E (s j)).symm) ▸ F.algebraMap_mem _) x.1 x.2
  let _ : Algebra Ω₁ F := ((algebraMap Ω₁ E).codRestrict F mF).toAlgebra
  have b := transcendenceBasis_algebraicClosure_base hBasis23
  let L := adjoin Ω₁ (range (algebraMap R E ∘ Subtype.val ∘ y) ∪ algebraMap R E '' ((fun g => (lift18 g).1) '' G))
  let y₁ : κ → L := fun i => ⟨_, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩
  have b₁ : IsTranscendenceBasis Ω₁ y₁ := isTranscendenceBasis_of_intermediateField L y₁ (b.1.of_ringHom_of_comp_eq (algebraMap Ω₁ F) (RingHom.id E) (algebraMap Ω₁ F).injective rfl)
    (isAlgebraic_of_mem_adjoin4 (fun c => isAlgebraic_of_mem_subalgebra (Subalgebra.algebraMap_mem _ c)) (by
      rintro _ (m | ⟨g, m, rfl⟩)
      · exact isAlgebraic_of_mem_subalgebra (Algebra.subset_adjoin m)
      refine isAlgebraic_map_of_base_range (algebraMap R E) (fun ⟨a, h⟩ => ⟨⟨algebraMap R E a, ?_⟩, rfl⟩) (al g m)
      induction h using Algebra.adjoin_induction with
      | mem x h =>
        obtain ⟨_ | i, rfl⟩ | ⟨j, rfl⟩ := h
        · exact Subalgebra.algebraMap_mem _ (⟨T none, subset_adjoin _ _ ⟨_, rfl⟩⟩ : Ω₁)
        · exact Algebra.subset_adjoin ⟨i, rfl⟩
        · rw [Function.comp_apply, ← IsScalarTower.algebraMap_apply]
          exact Subalgebra.algebraMap_mem _ (⟨T (some j), subset_adjoin _ _ ⟨_, rfl⟩⟩ : Ω₁)
      | algebraMap q =>
        rw [eq_ratCast, map_ratCast, ← map_ratCast (algebraMap Ω₁ E)]
        exact Subalgebra.algebraMap_mem _ _
      | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
      | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b))
  have fL : FinitelyGeneratedExtension Qbar L := by
    have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := Qbar) (finite_range T))
    have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := Ω₁) ((finite_range (algebraMap R E ∘ Subtype.val ∘ y)).union (hImageFinite.image (algebraMap R E))))
    exact fg_top_iff.2 (.comp Qbar Ω₁ L)
  let ξ₁ : V.comap (algebraMap L E) →+* AlgebraicClosure S := ξ.comp (((algebraMap L E).comp (V.comap (algebraMap L E)).subtype).codRestrict V fun a => a.2)
  refine swap sub down Ω₁ Ω F (algebraMap L E) (algebraMap R E) (fun _ => rfl) (fun c => (IsScalarTower.algebraMap_apply Ω R E c).symm) fg hBasis23 b (fun i => ⟨y₁ i, rfl⟩)
    (fun a => map_mem_of_mem_adjoin3 (RingHom.id E) _ (fun c => (adjoin F (range (algebraMap R E))).algebraMap_mem (algebraMap Ω₁ F c)) (by
      rintro _ (⟨i, rfl⟩ | ⟨g, -, rfl⟩) <;> exact subset_adjoin _ _ ⟨_, rfl⟩) a.1 a.2)
    (low dvr_of_transcendence_center sub down lift fL (gen hTIndep) b₁ ξ₁ (fun a => (h2 _).trans (valuation_lt_one_comap_iff (algebraMap L E) V a.1)) (fun c => mem_valuationSubring_of_isAlgebraic2 V (fun a => (km a).1) (isAlgebraic_image_of_algebraic_base k (algebraMap Qbar E) c))
      ((valuation_lt_one_comap_iff (algebraMap L E) V _).1 ((h1 ⟨_, tm⟩).elim fun h e => (h2 ⟨_, h⟩).1 (e.trans (by rw [t1, map_zero])))) hs hTransBasis13 (fun j => km (s j)) (fun i => h1 (y i)) hG
      (fun g m => (h1 (lift18 g)).elim fun h e => ⟨⟨⟨_, subset_adjoin _ _ (.inr ⟨_, ⟨g, m, rfl⟩, rfl⟩)⟩, h⟩, e.trans (congrArg _ (hl g))⟩) gt)
theorem generalType_of_specialization (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down : UniformBounds2.GeneralTypeDescends) (lift : UniformBounds2.FieldExtensionTransfer) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} {i : τ}
    {s : {j // j ≠ i} → S} (fg : FinitelyGeneratedExtension k R) (hTBasis2 : IsTranscendenceBasis k t) (hIntegralAt2 : IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i)) (lo : IsLocalHom φ)
    (r : ∀ j, ∃ h, φ ⟨algebraMap Ω R (t j.1), h⟩ = s j) (gt : GT.GeneralType2 (adjoin k (range s)) S) : GT.GeneralType2 Ω R := by
  obtain ⟨-, huMem15, -, -, -, hExtendHom⟩ := dvr_of_transcendence_center k R fg _ O _ _ hIntegralAt2
  obtain ⟨f₁, b₁⟩ := hExtendHom S φ (fun j => φ ⟨_, huMem15 j.1⟩) sj lo c fun j => ⟨huMem15 j.1, rfl⟩
  obtain rfl : s = fun j => φ ⟨_, huMem15 (.inl j.1)⟩ := _root_.funext fun j => (r j).2.symm
  let y₁ : κ → O := fun j => ⟨_, huMem15 (.inr j)⟩
  let v : {j // j ≠ i} → O := fun j => ⟨_, huMem15 (.inl j.1)⟩
  have hSumElimIndep : AlgebraicIndependent k (Sum.elim (φ ∘ y₁) (φ ∘ v)) := by
    have := b₁.1.comp (Sum.elim (fun j : κ => ⟨.inr j, Sum.inr_ne_inl⟩) fun j : {j // j ≠ i} => ⟨.inl j.1, fun e => j.2 (Sum.inl.inj e)⟩)
      (by rintro (_ | _) (_ | _) <;> simp [Subtype.ext_iff])
    rwa [show _ ∘ _ = Sum.elim (φ ∘ y₁) (φ ∘ v) from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this
  have hPhiVIndep : AlgebraicIndependent k (φ ∘ v) := hSumElimIndep.comp .inr Sum.inr_injective
  let k₁ := adjoin k (range (φ ∘ v))
  let k₂ := adjoin k (range fun j : {j // j ≠ i} => t j.1)
  have := charZero_of_injective_algebraMap (algebraMap k k₁).injective
  have := charZero_of_injective_algebraMap (algebraMap k k₂).injective
  have m : ∀ x : k₂, algebraMap k₂ R x ∈ O := fun ⟨x, h⟩ => by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 h
    have e : ∀ P : MvPolynomial _ k, algebraMap Ω R (aeval (fun j : {j // j ≠ i} => t j.1) P) = aeval (Subtype.val ∘ v) P := fun P => (aeval_algebraMap_apply R _ P).symm
    refine (O.valuation_le_one_iff _).1 (show O.valuation (algebraMap Ω R (_ / _)) ≤ 1 from ?_)
    rcases eq_or_ne Q 0 with rfl | q
    · simp
    · rw [map_div₀, map_div₀, e, e, valuation_aeval_eq_one4 φ c v (map_eq_zero_of_valuation_lt_one φ lo) hPhiVIndep q, div_one]
      exact (O.valuation_le_one_iff _).2 (reduce2 φ c v P).1
  let _ : Algebra k₂ S := (φ.comp ((algebraMap k₂ R).codRestrict O m)).toAlgebra
  have : IsScalarTower k k₂ S := .of_algebraMap_eq fun a => (c a).2.symm.trans (congrArg φ (Subtype.ext (IsScalarTower.algebraMap_apply k Ω R a)))
  let g : {j // j ≠ i} → k₂ := fun j => ⟨t j.1, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have top : adjoin k (range g) = ⊤ := lift_injective k₂ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have m₁ : ∀ x, algebraMap k₂ S x ∈ k₁ := fun x => map_mem_of_mem_adjoin3 _ k₁ (fun a => IsScalarTower.algebraMap_apply k k₂ S a ▸ k₁.algebraMap_mem a)
    (by rintro _ ⟨j, rfl⟩; exact subset_adjoin _ _ ⟨j, rfl⟩) x (top.ge trivial)
  let _ : Algebra k₂ k₁ := ((algebraMap k₂ S).codRestrict k₁ m₁).toAlgebra
  have w₁ : IsTranscendenceBasis k₁ (φ ∘ y₁) := (algIndep_over_of_sum_elim (gen hPhiVIndep) hSumElimIndep).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_over_adjoin_of_basis_mem _ b₁ (by
    rintro ⟨j | j, h⟩
    · exact Subalgebra.algebraMap_mem _ (⟨_, subset_adjoin _ _ ⟨⟨j, fun z => h (congrArg _ z)⟩, rfl⟩⟩ : k₁)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩))
  have w₂ : IsTranscendenceBasis k₂ (φ ∘ y₁) :=
    (w₁.1.of_ringHom_of_comp_eq (algebraMap k₂ k₁) (RingHom.id S) (algebraMap k₂ k₁).injective rfl).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_over_adjoin_of_basis_mem _ b₁ (by
      rintro ⟨j | j, h⟩
      · exact Subalgebra.algebraMap_mem _ (g ⟨j, fun z => h (congrArg _ z)⟩)
      · exact Algebra.subset_adjoin ⟨j, rfl⟩))
  have hYTIndep : AlgebraicIndependent k (Sum.elim y (algebraMap Ω R ∘ t)) := by
    have := hIntegralAt2.1.1.comp _ (Equiv.sumComm κ τ).injective
    rwa [show _ ∘ _ = Sum.elim y (algebraMap Ω R ∘ t) from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this
  refine generalType_of_residue_generalType (k := k₂) φ sj (fun x => ⟨m x, rfl⟩) dvr_of_transcendence_center sub down lift (finGen_of_tower Ω fg) (huMem15 (.inl i)) (map_eq_zero_of_valuation_lt_one φ lo _ hIntegralAt2.2.1)
    ((algebraicIndependent_option_of_valuation_lt_one φ (fun x => ⟨m x, rfl⟩) y₁ (map_eq_zero_of_valuation_lt_one φ lo) w₂.1 (hIntegralAt2.1.1.ne_zero (.inl i)) hIntegralAt2.2.1).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_over_adjoin_of_basis_mem _ hIntegralAt2.1 ?_))
    ((algIndep_over_of_sum_elim hTBasis2 hYTIndep).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_over_adjoin_of_basis_mem _ hIntegralAt2.1 (Sum.rec (fun j => Subalgebra.algebraMap_mem _ (t j)) fun j => Algebra.subset_adjoin ⟨j, rfl⟩))) w₂
    (swap sub down k₁ k₂ k₁ (RingHom.id S) (RingHom.id S) (fun _ => rfl) (fun _ => rfl) (finGen_of_tower _ f₁) w₂ w₁ (fun _ => ⟨_, rfl⟩) (fun a => subset_adjoin _ _ ⟨a, rfl⟩) gt)
  rintro (j | j)
  · by_cases h : j = i
    · exact Algebra.subset_adjoin ⟨none, h ▸ rfl⟩
    · exact Subalgebra.algebraMap_mem _ (g ⟨j, h⟩)
  · exact Algebra.subset_adjoin ⟨some j, rfl⟩
omit [CharZero k] in
theorem exists_distinguished_basis_of_trdeg_one (lo : IsLocalHom φ) (tr : Algebra.trdeg k Ω = 1) {t : Ω} (ht : algebraMap Ω R t ∉ O) (hTrdegEq4 : Algebra.trdeg k S = Algebra.trdeg Ω R) [Fintype κ] [DecidableEq κ]
    {w : κ → S} (hTransBasis13 : IsTranscendenceBasis k w) : ∃ (u : Unit → Ω) (y : κ → R), IsTranscendenceBasis k u ∧ IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω R ∘ u) y) (.inl ()) := by
  choose lift18 hl using sj
  obtain ⟨y, rfl⟩ : ∃ y : κ → O, w = φ ∘ y := ⟨lift18 ∘ w, _root_.funext fun i => (hl _).symm⟩
  have a : 1 < O.valuation (algebraMap Ω R t) := not_le.1 fun l => ht ((O.valuation_le_one_iff _).1 l)
  have t1 : O.valuation (algebraMap Ω R t⁻¹) < 1 := by rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ a
  have i0 := algebraicIndependent_option_of_valuation_lt_one φ c y (map_eq_zero_of_valuation_lt_one φ lo) hTransBasis13.1 ((map_ne_zero _).2 (inv_ne_zero fun z => ht (by rw [z, map_zero]; exact O.zero_mem))) t1
  have admissible_cast_inv : AlgebraicIndependent k (Sum.elim (algebraMap Ω R ∘ fun _ : Unit => t⁻¹) (Subtype.val ∘ y)) := by
    have := i0.comp (Sum.elim (fun _ : Unit => none) some) (by rintro (_ | _) (_ | _) <;> simp)
    rwa [show _ ∘ _ = Sum.elim (algebraMap Ω R ∘ fun _ : Unit => t⁻¹) (Subtype.val ∘ y) from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this
  refine ⟨fun _ => t⁻¹, Subtype.val ∘ y, (AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k Ω R) (admissible_cast_inv.comp .inl Sum.inl_injective)).isTranscendenceBasis_of_trdeg_le_of_finite
    (by simp [tr]), admissible_cast_inv.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← trdeg_add_eq k Ω, tr, ← hTrdegEq4, ← hTransBasis13.cardinalMk_eq_trdeg]; simp), t1, fun P p0 p1 => ?_⟩
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P .inr Sum.inr_injective (by
    rintro (_ | j) m
    exacts [absurd m p1, ⟨j, rfl⟩])
  rw [aeval_rename]
  exact valuation_aeval_eq_one4 φ c y (map_eq_zero_of_valuation_lt_one φ lo) hTransBasis13.1 fun z => p0 (by rw [z, map_zero])
end
theorem ext (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) {k S : Type} [Field k] [CharZero k] [Field S] [Algebra k S] (F : IntermediateField k S) (g : GT.GeneralType2 k S) : GT.GeneralType2 F S :=
  sub k F S S (AlgHom.id k S) g (finGen_of_tower F g.1) ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k S)))⟩

end UniformBounds2.AlgebraicExtensionComparison
