/- Reading edition
Studies automorphisms twisting a Galois action on function fields, their reduction
behavior at valuations, and produces invariant normalized charts with good reduction at
primes outside a finite set.
-/

import P.Varieties.G.GeneralTypeSpecializationStatements
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.B.ValuationExtension7
open MvPolynomial IntermediateField Set Matrix
variable {K L Ω R ι : Type} [Field K] [Field L] [Field Ω] [Field R]
theorem ext [Algebra Ω R] {S : Set R} (t : adjoin Ω S = ⊤) {α β : R ≃+* R} (h : ∀ c, α (algebraMap Ω R c) = β (algebraMap Ω R c)) (k : ∀ w ∈ S, α w = β w) : α = β :=
  RingEquiv.ext fun w => adjoin_induction Ω (p := fun w _ => α w = β w) k h (fun _ _ _ _ a b => by rw [map_add, map_add, a, b]) (fun _ _ a => by rw [map_inv₀, map_inv₀, a])
    (fun _ _ _ _ a b => by rw [map_mul, map_mul, a, b]) (t.ge mem_top)
theorem triv [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {O : ValuationSubring Ω} (h : O.comap (algebraMap K Ω) = ⊤) {c : Ω} (l : O.valuation c < 1) : c = 0 := by
  let A : Subalgebra K Ω := { O.toSubring.toSubsemiring with algebraMap_mem' := fun a => h.ge (show a ∈ (⊤ : ValuationSubring K) from trivial) }
  have m : c⁻¹ ∈ O := A.inv_mem_of_algebraic (x := ⟨c, (O.valuation_le_one_iff c).1 l.le⟩) (Algebra.IsAlgebraic.isAlgebraic c)
  by_contra n
  rw [← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n))] at m
  exact m.not_gt l
theorem embed2 [Fintype ι] (W : Subfield R) {M : Matrix ι ι R} {y : ι → R} (m : ∀ i j, M i j ∈ W) (h : ∀ i j, y i / y j ∈ W) (i j : ι) : (M *ᵥ y) i / (M *ᵥ y) j ∈ W := by
  rcases eq_or_ne y 0 with rfl | n
  · simp
  obtain ⟨l, n⟩ := Function.ne_iff.1 n
  have k : ∀ i, (M *ᵥ y) i / y l ∈ W := fun i => by
    rw [mulVec, dotProduct, Finset.sum_div]
    exact W.sum_mem fun a _ => by rw [mul_div_assoc]; exact W.mul_mem (m i a) (h a l)
  rw [← div_div_div_cancel_right₀ n]
  exact W.div_mem (k i) (k j)
theorem ev {R' : Type} [Field R'] [Algebra L R'] [Algebra Ω R] {φ : L →+* Ω} {j : R' →+* R} (h : ∀ c, j (algebraMap L R' c) = algebraMap Ω R (φ c)) (y : ι → R') (f : MvPolynomial ι L) :
    aeval (j ∘ y) (MvPolynomial.map φ f) = j (aeval y f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [h]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, a, map_X, aeval_X, Function.comp_apply]
theorem valuation_eq_one_iff8 (V : ValuationSubring R) {a : R} : V.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ V ∧ a⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  exact ⟨fun h => ⟨fun z => by simp [z] at h, by simp [h]⟩, fun ⟨n, a, b⟩ => a.antisymm ((inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n))).1 b)⟩
theorem valuation_sub_lt_one_of_fixes [Algebra L R] {O : ValuationSubring L} {V : ValuationSubring R} {y : ι → R} {P : Ideal (MvPolynomial ι O)} {α : R ≃+* R} (hy : ∀ i, α (y i) = y i)
    (hc : ∀ c ∈ O, V.valuation (α (algebraMap L R c) - algebraMap L R c) < 1)
    (h : ∀ (f : MvPolynomial ι O) m, f.IsHomogeneous m → aeval y (MvPolynomial.map O.subtype f) ∈ V ∧ (V.valuation (aeval y (MvPolynomial.map O.subtype f)) < 1 ↔ f ∈ P))
    (k : ∀ w ∈ V, ∃ (f g : MvPolynomial ι O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ P ∧ w = aeval y (MvPolynomial.map O.subtype f) / aeval y (MvPolynomial.map O.subtype g)) :
    ∀ w ∈ V, V.valuation (α w - w) < 1 := fun w hw => by
  have p : ∀ f : MvPolynomial ι O, V.valuation (α (aeval y (MvPolynomial.map O.subtype f)) - aeval y (MvPolynomial.map O.subtype f)) < 1 := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simpa using hc c c.2
    | add p q a b => rw [map_add, map_add, map_add, add_sub_add_comm]; exact V.valuation.map_add_lt a b
    | mul_X p i a =>
      rw [map_mul, map_mul, map_mul, map_X, aeval_X, hy, ← sub_mul, map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (by simpa using (h _ 1 (isHomogeneous_X _ i)).1))).trans_lt a
  obtain ⟨f, g, m, -, hg, n, e⟩ := k w hw
  have hValEq37 := ((V.valuation_le_one_iff _).2 (h g m hg).1).eq_of_not_lt fun l => n ((h g m hg).2.1 l)
  have pf := p f
  have companion2 := p g
  rw [eq_div_iff ((valuation_eq_one_iff8 V).1 hValEq37).1] at e
  rw [← e] at pf
  generalize aeval y (MvPolynomial.map O.subtype g) = b at hValEq37 pf companion2
  have hValOne24 : V.valuation (α b) = 1 := (V.valuation.map_eq_of_sub_lt (hValEq37 ▸ companion2)).trans hValEq37
  rw [← mul_one (V.valuation (α w - w)), ← hValOne24, ← map_mul, hValOne24, show (α w - w) * α b = (α (w * b) - w * b) - w * (α b - b) by rw [map_mul]; ring]
  exact V.valuation.map_sub_lt pf (by rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hw)).trans_lt companion2)
theorem valuation_trans_symm_sub_lt_one {V : ValuationSubring R} {α β : R ≃+* R} (a : ∀ w ∈ V, V.valuation (α w - w) < 1) (b : ∀ w ∈ V, V.valuation (β w - w) < 1) :
    ∀ w ∈ V, V.valuation ((β.trans α.symm) w - w) < 1 := fun w hw => by
  have l : V.valuation (α ((β.trans α.symm) w - w)) < 1 := by
    rw [map_sub, RingEquiv.trans_apply, α.apply_symm_apply, ← sub_sub_sub_cancel_right _ _ w]
    exact V.valuation.map_sub_lt (b w hw) (a w hw)
  generalize (β.trans α.symm) w - w = u at l
  by_contra! c
  have u0 : u ≠ 0 := fun z => by simp [z] at c
  have m : V.valuation u⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ c
  have := V.valuation.map_add_le (a _ ((V.valuation_le_one_iff _).1 m)).le m
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (α.map_ne_zero_iff.2 u0)))] at this
  exact this.not_gt l
theorem valuation_lt_one_of_lt_one2 [Algebra L Ω] [Algebra L R] {O : ValuationSubring Ω} {V : ValuationSubring R} {π : O.comap (algebraMap L Ω)} [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π)
    (l : V.valuation (algebraMap L R π) < 1) (m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L R c ∈ V) {c : L} (h : O.valuation (algebraMap L Ω c) < 1) : V.valuation (algebraMap L R c) < 1 := by
  have k : (⟨c, (O.valuation_le_one_iff _).1 h.le⟩ : O.comap (algebraMap L Ω)) ∈ IsLocalRing.maximalIdeal _ := (ValuationSubring.valuation_lt_one_iff _ _).2
    (((ValuationSubring.valuation_le_one _ _).lt_of_ne fun e => h.ne (((valuation_eq_one_iff8 _).1 e).elim fun n a => (valuation_eq_one_iff8 O).2 ⟨(map_ne_zero _).2 n, a.1, map_inv₀ (algebraMap L Ω) c ▸ a.2⟩)))
  rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton] at k
  obtain ⟨b, e⟩ := k
  rw [show c = π * b from congrArg Subtype.val e, map_mul, map_mul]
  exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (m _ b.2))).trans_lt l
variable [Algebra K Ω] [Algebra Ω R]
theorem fin {S : Set R} {w : R} (h : w ∈ adjoin Ω S) : ∃ T : Set Ω, T.Finite ∧ ∀ L : IntermediateField K Ω, T ⊆ L → w ∈ adjoin L S :=
  adjoin_induction Ω (p := fun w _ => ∃ T : Set Ω, T.Finite ∧ ∀ L : IntermediateField K Ω, T ⊆ L → w ∈ adjoin L S) (fun _ a => ⟨∅, finite_empty, fun L _ => subset_adjoin L S a⟩)
    (fun c => ⟨{c}, finite_singleton c, fun L a => (adjoin L S).algebraMap_mem ⟨c, a rfl⟩⟩)
    (fun _ _ _ _ ⟨_, f, a⟩ ⟨_, g, b⟩ => ⟨_, f.union g, fun L s => add_mem (a L (subset_union_left.trans s)) (b L (subset_union_right.trans s))⟩)
    (fun _ _ ⟨_, f, a⟩ => ⟨_, f, fun L s => inv_mem (a L s)⟩)
    (fun _ _ _ _ ⟨_, f, a⟩ ⟨_, g, b⟩ => ⟨_, f.union g, fun L s => mul_mem (a L (subset_union_left.trans s)) (b L (subset_union_right.trans s))⟩) h
theorem exists_restriction_to_subfield [Normal K Ω] (L : IntermediateField K Ω) [Normal K L] {z : ι → R} {W : IntermediateField L R} (e : adjoin L (range z) = W) {σ : Ω ≃ₐ[K] Ω} {α : R ≃+* R}
    (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) (k : ∀ i, α (z i) = z i) :
    ∃ (y : ι → W) (A : W ≃+* W), Subtype.val ∘ y = z ∧ adjoin L (range y) = ⊤ ∧ ∀ w, (A w : R) = α w := by
  subst e
  have s : ∀ (σ : Ω ≃ₐ[K] Ω) (α : R ≃+* R), (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) → (∀ i, α (z i) = z i) → ∀ w ∈ adjoin L (range z), α w ∈ adjoin L (range z) :=
    fun σ α h k w hw => adjoin_induction L (p := fun w _ => α w ∈ adjoin L (range z)) (by rintro _ ⟨i, rfl⟩; exact (k i).symm ▸ subset_adjoin L _ ⟨i, rfl⟩)
      (fun c => (h c).symm ▸ (adjoin L (range z)).algebraMap_mem ⟨σ c, normal_iff_forall_map_le'.1 inferInstance σ ⟨c, c.2, rfl⟩⟩)
      (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun _ _ a => by rw [map_inv₀]; exact inv_mem a) (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) hw
  have s' := s σ.symm α.symm (fun c => α.injective (by rw [h, α.apply_symm_apply, σ.apply_symm_apply])) fun i => α.symm_apply_eq.2 (k i).symm
  refine ⟨fun i => ⟨z i, subset_adjoin L _ ⟨i, rfl⟩⟩, ⟨⟨fun w => ⟨_, s σ α h k _ w.2⟩, fun w => ⟨_, s' _ w.2⟩, fun w => Subtype.ext (α.symm_apply_apply _), fun w => Subtype.ext (α.apply_symm_apply _)⟩,
    fun a b => Subtype.ext (map_mul α _ _), fun a b => Subtype.ext (map_add α _ _)⟩, rfl, lift_injective _ ?_, fun _ => rfl⟩
  rw [lift_adjoin, lift_top, ← range_comp]
  rfl
theorem exists_compatible_descent_auto [IsGalois K Ω] [Finite ι] {z z' : ι → R} (t : adjoin Ω (range z) = ⊤) (t' : adjoin Ω (range z') = ⊤) {σ : Ω ≃ₐ[K] Ω} {α β : R ≃+* R}
    (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) (k : ∀ i, α (z i) = z i) (k' : ∀ i, β (z' i) = z' i) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : Algebra L Ω) (_ : IsScalarTower K L Ω) (_ : Algebra L W) (j : W →+* R) (y y' : ι → W)
      (A B : W ≃+* W), (∀ c, j (algebraMap L W c) = algebraMap Ω R (algebraMap L Ω c)) ∧ (j ∘ y = z ∧ adjoin L (range y) = ⊤ ∧ ∀ i, A (y i) = y i) ∧
        (j ∘ y' = z' ∧ adjoin L (range y') = ⊤ ∧ ∀ i, B (y' i) = y' i) ∧ (∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L W c) = algebraMap L W c' ∧
          B (algebraMap L W c) = algebraMap L W c') ∧ (B.trans A.symm) ^ Nat.card (R ≃ₐ[Ω] R) = 1 ∧ (B.trans A.symm = 1 → α = β) := by
  choose T f hT using fun i => fin (K := K) (t.ge mem_top : z' i ∈ _)
  choose T' f' hT' using fun i => fin (K := K) (t'.ge mem_top : z i ∈ _)
  have := ((finite_iUnion f).union (finite_iUnion f')).to_subtype
  obtain ⟨L, s, _, _⟩ : ∃ L : IntermediateField K Ω, (⋃ i, T i) ∪ (⋃ i, T' i) ⊆ L ∧ FiniteDimensional K L ∧ Normal K L :=
    ⟨_, FiniteGaloisIntermediateField.subset_adjoin K _, inferInstance, inferInstance⟩
  have e : adjoin L (range z') = adjoin L (range z) := le_antisymm (adjoin_le_iff.2 (range_subset_iff.2 fun i => hT i L ((subset_iUnion T i).trans (subset_union_left.trans s))))
    (adjoin_le_iff.2 (range_subset_iff.2 fun i => hT' i L ((subset_iUnion T' i).trans (subset_union_right.trans s))))
  obtain ⟨y, A, a1, a2, a⟩ := exists_restriction_to_subfield L rfl (fun c => (h c).1) k
  obtain ⟨y', B, hValEq37, hValOne24, b⟩ := exists_restriction_to_subfield L e (fun c => (h c).2) k'
  have fx : ∀ i, A (y i) = y i := fun i => Subtype.ext ((a _).trans (by rw [show (y i : R) = z i from congrFun a1 i, k]))
  let δ : R ≃ₐ[Ω] R := .ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)
  have d : ∀ w, ((B.trans A.symm) w : R) = δ w := fun w => α.eq_symm_apply.2 (by rw [← a, RingEquiv.trans_apply, A.apply_symm_apply, b]; rfl)
  have p : ∀ (n : ℕ) w, (((B.trans A.symm) ^ n) w : R) = (δ ^ n) w := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun w => by rw [pow_succ, pow_succ]; exact (ih _).trans (congrArg (δ ^ n) (d w))
  refine ⟨L, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, (adjoin L (range z)).val.toRingHom, y, y', A, B, fun _ => rfl, ⟨a1, a2, fx⟩,
    ⟨hValEq37, hValOne24, fun i => Subtype.ext ((b _).trans (by rw [show (y' i : R) = z' i from congrFun hValEq37 i, k']))⟩,
    fun c => ⟨⟨σ c, normal_iff_forall_map_le'.1 inferInstance σ ⟨c, c.2, rfl⟩⟩, rfl, Subtype.ext ((a _).trans (h c).1), Subtype.ext ((b _).trans (h c).2)⟩,
    RingEquiv.ext fun w => Subtype.ext ((p _ w).trans (by rw [pow_card_eq_one']; rfl)), fun q => ext t (fun c => (h c).1.trans (h c).2.symm) ?_⟩
  rintro _ ⟨i, rfl⟩
  have := d (y i)
  rw [q] at this
  exact a1 ▸ α.eq_symm_apply.1 this
open IsDedekindDomain NumberField in
theorem isDiscreteValuationRing_heightOne [NumberField L] (v : HeightOneSpectrum (𝓞 L)) : IsDiscreteValuationRing (v.valuation L).valuationSubring ∧ (v.valuation L).valuationSubring ≠ ⊤ :=
  ⟨inferInstance, fun h => (Valuation.valuationSubring_eq_top_iff _).1 h inferInstance⟩
open BirationalCase2 SmoothHypersurfaces2
variable {N n d : ℕ}
theorem adjoin_ratios_eq_adjoin_range {x : ι → R} {l : ι} (h : x l = 1) : adjoin Ω {w | ∃ i j, w = x i / x j} = adjoin Ω (range x) :=
  le_antisymm (adjoin_le_iff.2 (by rintro _ ⟨i, j, rfl⟩; exact div_mem (subset_adjoin Ω _ ⟨i, rfl⟩) (subset_adjoin Ω _ ⟨j, rfl⟩)))
    (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨i, l, by rw [h, div_one]⟩))
theorem isFunctionField_mulVec (hMoveLaws : MoveLaws) {J : Ideal (Poly2 N Ω)} {g : GL (Fin N) Ω} {x : Fin N → R} (h : IsHomogeneousGenericPoint (move g J) x) : IsHomogeneousGenericPoint J (g.val.map (algebraMap Ω R) *ᵥ x) := by
  refine ⟨fun f m hf => ((hMoveLaws N Ω J g).2.1 f).symm.trans ((h.1 _ _ (hf.aeval _ fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)).trans ?_),
    top_unique (h.2.ge.trans (adjoin_le_iff.2 ?_))⟩
  · rw [comp_aeval_apply]
    exact iff_of_eq (congrArg (aeval · f = 0) (funext fun i => by simp [mulVec, dotProduct]))
  · rintro _ ⟨i, j, rfl⟩
    have := embed2 (adjoin Ω {w | ∃ i j, w = (g.val.map (algebraMap Ω R) *ᵥ x) i / (g.val.map (algebraMap Ω R) *ᵥ x) j}).toSubfield (M := (g⁻¹).val.map (algebraMap Ω R))
      (fun a b => IntermediateField.algebraMap_mem _ _) (fun a b => subset_adjoin Ω _ ⟨a, b, rfl⟩) i j
    rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at this
theorem trdeg_and_generalType_baseChange [CharZero K] [CharZero Ω] (gb : GeneratorLaws) (fb : FieldExtensionLaws) (modelExists4 : ExistsGenericFrame) (companion2 : ModelPointFirstCompanion) (exists_GL_of_dyadicInvertible : GenericPointBaseChange) {J : Ideal (Poly2 N K)} (m : importedIsModel n d 0 0 J)
    (h : ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint J x → GT.GeneralType2 K R) {y : Fin N → R} (hyNeZero5 : y ≠ 0)
    (f : IsHomogeneousGenericPoint (J.map (MvPolynomial.map (algebraMap K Ω))) y) : Algebra.trdeg Ω R = n ∧ GT.GeneralType2 Ω R := by
  obtain ⟨T, hTSpan, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {g | g ∈ J ∧ g.IsHomogeneous d}))
  obtain ⟨G, hG, rfl⟩ : ∃ G : T → Poly2 N K, (∀ j, (G j).IsHomogeneous d) ∧ J = hom_isSaturated (gen G) := ⟨Subtype.val, fun j => (hTSpan j.2).2, Ideal.ext fun f => (m.cut f).trans
    (iff_of_eq (congrArg (IsSaturated2 · f) (eT.trans (congrArg Ideal.span Subtype.range_val.symm))))⟩
  obtain ⟨R₀, _, _, l, S, x, D, pt⟩ := modelExists4 N n d 0 0 K _ G hG m
  have hPoint := companion2 N n d K R₀ _ G l S x D hG pt 0 0 m
  have hGeneric : IsGeneratingGenericPoint G x := ⟨pt.exists_generic_point4, (adjoin_ratios_eq_adjoin_range pt.one).trans pt.top⟩
  obtain ⟨⟨R', _, _, j, li⟩, up⟩ := (exists_GL_of_dyadicInvertible N d K R₀ _ G x hG hGeneric).2.2.2 Ω (algebraMap K Ω)
  rw [← (fb N K Ω _).2.1, ← ((gb N K _ G).2.2.2 Ω _).1] at f
  obtain ⟨e⟩ := (exists_GL_of_dyadicInvertible N d Ω R' _ _ _ (fun j => (hG j).map _) (up R' j hPoint li).1).2.2.1 R y ⟨⟨hyNeZero5, f.1⟩, f.2⟩
  have hEmbed : IsTrdegPreservingExtension (algebraMap K Ω) (e.toAlgHom.toRingHom.comp j) := ⟨fun c => (congrArg e (li.1 c)).trans (e.commutes _), top_unique fun w _ => by
    rw [RingHom.coe_comp, range_comp]
    exact (adjoin_map Ω (range j) e.toAlgHom).le ⟨e.symm w, li.2.1.ge mem_top, e.apply_symm_apply w⟩, e.trdeg_eq.symm.trans li.2.2⟩
  exact ⟨hEmbed.2.2.trans (by simpa using pt.frame.tb.cardinalMk_eq_trdeg.symm), (up R _ hPoint hEmbed).2.2.2 (h R₀ x ⟨pt.exists_generic_point4.2, hGeneric.2⟩)⟩
open IsDedekindDomain NumberField in
theorem exists_invariant_chart_of_good_prime [NumberField K] (hMoveLaws : MoveLaws) (hMoveTransfer : CanonicalMoveTransfer) (lw : W.SmoothnessLaws) (sc : ∀ (P : Poly2 N Ω) m, P.IsHomogeneous m → ∀ (c : R) x, aeval (c • x) P = c ^ m * aeval x P)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {I : Ideal (Poly2 N K)} (hGood21 : IsAdmissibleVariety n d S I) {v} (hWitness : v ∉ S) {x : Fin N → R} (f : IsHomogeneousGenericPoint (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (Poly2 N K)) (z : Fin N → R) (l : Fin N), importedIsModel n d 0 0 J ∧ SmoothCase2.ImportedIsSmooth n (J.comap (MvPolynomial.map (v.valuation K).valuationSubring.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint J x → GT.GeneralType2 K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, hComapGood⟩ := hGood21.2.2.2 v hWitness
  have m := (hMoveTransfer N n 0 0 K I g).2 d ⟨hGood21.2.1, hGood21.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (hGood21.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (hMoveLaws N K I g).1, ← mul_inv_cancel g, ← (hMoveLaws N K I g).2.2.1, (hMoveLaws N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := isFunctionField_mulVec hMoveLaws f
  replace k := embed2 (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 hGood21.1).2.2 inferInstance)⟩
  have hyNeZero5 : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, hComapGood, fun R _ _ x f => hGood21.2.2.1 R _ (isFunctionField_mulVec hMoveLaws f), inv_mul_cancel₀ hyNeZero5, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [sc p r hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hyNeZero5))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ hyNeZero5]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem exists_reduction_over_field (specializeParams4 : SaturationLaws) (fb : FieldExtensionLaws) (cl : IdealBaseChangeCompat) (lw : W.SmoothnessLaws) [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω] {F : Type} [Field F] [Algebra L F] {j : F →+* R}
    (hj : ∀ c, j (algebraMap L F c) = algebraMap Ω R (algebraMap L Ω c)) (O : ValuationSubring Ω) {J : Ideal (Poly2 N K)} {y : Fin N → F} {l : Fin N} (m : importedIsModel n d 0 0 J)
    (hComapGood : SmoothCase2.ImportedIsSmooth n (J.comap (MvPolynomial.map (O.comap (algebraMap K Ω)).subtype))) (one : y l = 1) (t : adjoin L (range y) = ⊤)
    (h : ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval (j ∘ y) f = 0)) : let J' := J.map (MvPolynomial.map (algebraMap K L))
    importedIsModel n d 0 0 J' ∧ SmoothCase2.ImportedIsSmooth n (J'.comap (MvPolynomial.map (O.comap (algebraMap L Ω)).subtype)) ∧ IsHomogeneousGenericPoint J' y := by
  have s : hom_isSaturated J = J := by
    have e : J = hom_isSaturated _ := Ideal.ext m.cut
    rw [e, (specializeParams4 N K _).2.1]
  have a := ((specializeParams4 N K J).2.2.2.2.2.2 L (algebraMap K L)).2.2.2.2 n d 0 0 m
  rw [(fb N K L J).2.1, s] at a
  refine ⟨a, ?_, fun f r hf => ?_, (adjoin_ratios_eq_adjoin_range one).trans t⟩
  · rw [(cl N K L (O.comap (algebraMap K Ω)) (O.comap (algebraMap L Ω)) ((algebraMap K L).restrict _ _ fun c hc => show algebraMap L Ω _ ∈ O from IsScalarTower.algebraMap_apply K L Ω c ▸ hc) J fun _ => rfl).2]
    exact ((lw N n _ _).2 hComapGood).2.1 _ _
  · rw [← (fb N L Ω (J.map _)).1, Ideal.mem_comap, Ideal.map_map, show (MvPolynomial.map (algebraMap L Ω)).comp (MvPolynomial.map (algebraMap K L)) = MvPolynomial.map (algebraMap K Ω) from
      RingHom.ext fun p => by rw [IsScalarTower.algebraMap_eq K L Ω]; exact MvPolynomial.map_map _ _ p, h _ r (hf.map _), ev hj, map_eq_zero]
end ProjectiveVarieties2.B.ValuationExtension7
