/- Reading edition
Constructs transformed reduction data under mutually inverse linear substitutions and
proves preservation of the distinguished point set, homogeneity and the valuation
criterion.
-/

import P.AdditionalResults.U.UltrapowerEvaluationAndOrbitTransfer
set_option autoImplicit false

namespace DerivationHeights.ProjPolynomial
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground
noncomputable section
variable {σ : InfiniteDepthScaling}
section
variable {τ k L : Type} [Field k] {a b : τ → MvPolynomial τ k}
theorem eval_comp_eq_self_of_bind_eq_X [CommRing L] [Algebra k L] (h : ∀ j, bind₁ b (a j) = X j) (x : τ → L) : weightedCopies a (weightedCopies b x) = x :=
  funext fun j => (aeval_weightedCopies b x (a j)).trans (by rw [h, aeval_X])
theorem bind_bind_eq_self_of_bind_eq_X (h : ∀ j, bind₁ b (a j) = X j) (G : MvPolynomial τ k) : bind₁ b (bind₁ a G) = G :=
  (aeval_weightedCopies a b G).symm.trans (by rw [show weightedCopies a b = X from funext h, aeval_X_left_apply])
theorem homogeneous_bind_linear (h : ∀ j, (b j).IsHomogeneous 1) {G : MvPolynomial τ k} {e : ℕ} (g : G.IsHomogeneous e) :
    (bind₁ b G).IsHomogeneous e := by
  have := g.aeval b h
  rwa [one_mul] at this
theorem homogeneous_component_bind_linear (h : ∀ j, (b j).IsHomogeneous 1) (G : MvPolynomial τ k) (m : ℕ) :
    homogeneousComponent m (bind₁ b G) = bind₁ b (homogeneousComponent m G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun n _ => homogeneousComponent_of_mem (homogeneous_bind_linear h (homogeneousComponent_isHomogeneous n G)), Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero]
theorem eval_linear_smul [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) (c : L) (x : τ → L) : weightedCopies b (c • x) = c • weightedCopies b x := by
  rw [weightedCopies_smul h, pow_one]
theorem weighted_copies_zero [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) : weightedCopies b (0 : τ → L) = 0 := by
  simpa using eval_linear_smul h (0 : L) 0
theorem aeval_linear_mem_coord_span [CommRing L] [Algebra k L] {G : MvPolynomial τ k} (g : G.IsHomogeneous 1) (x : τ → L) :
    aeval x G ∈ Submodule.span k (Set.range x) :=
  (Submodule.span_le (p := (Submodule.span k (Set.range x)).comap (aeval x : _ →ₐ[k] L).toLinearMap)).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, (aeval_X x j).symm⟩) (homogeneousSubmodule_one_eq_span_X.le g)
theorem valuation_le_maxValuation_of_mem_span [Fintype τ] [Field L] [Algebra k L] {O : ValuationSubring L} (o : Over k O) {x : τ → L} {u : L}
    (h : u ∈ Submodule.span k (Set.range x)) : O.valuation u ≤ maxValuation2 O x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact InfiniteDepthScaling.valuation_le_sup_valuation O x j
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
end

structure LinearCoordinateChange (D : DenseDynamicalData σ) where
  (a b F : Fin (D.M + 1) → FinSuccPolynomial D.M σ.Q)
  ha : ∀ j, (a j).IsHomogeneous 1
  hb : ∀ j, (b j).IsHomogeneous 1
  selectedCoordinates : ∀ j, bind₁ b (a j) = X j
  hDistLe6 : ∀ j, bind₁ a (b j) = X j
  hZero5 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, firstRadius (x j)) → ∀ j, firstRadius (weightedCopies a x j)
  channelSide : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, firstRadius (x j)) → ∀ j, firstRadius (weightedCopies b x j)
  I : Ideal (FinSuccPolynomial D.M σ.Q)
  hI : ∀ G, G ∈ I ↔ bind₁ b G ∈ D.I
  hF : ∀ j, (F j).IsHomogeneous D.δ
  c : σ.Q
  c0 : c ≠ 0
  rel : ∀ j, bind₁ b (F j) - C c * bind₁ D.F (b j) ∈ D.I

namespace LinearCoordinateChange
variable {D : DenseDynamicalData σ} (h : LinearCoordinateChange D)
section
variable {L : Type} [CommRing L] [Algebra σ.Q L] {x : Fin (D.M + 1) → L}
theorem inverse_maps_to_original_zero_set (hx : ∀ G ∈ h.I, aeval x G = 0) : ∀ G ∈ D.I, aeval (weightedCopies h.a x) G = 0 := fun G g =>
  (aeval_weightedCopies _ _ G).trans (hx _ ((h.hI _).2 (by rwa [bind_bind_eq_self_of_bind_eq_X h.selectedCoordinates])))
theorem forward_maps_to_new_zero_set (hx : ∀ G ∈ D.I, aeval x G = 0) : ∀ G ∈ h.I, aeval (weightedCopies h.b x) G = 0 := fun G g =>
  (aeval_weightedCopies _ _ G).trans (hx _ ((h.hI _).1 g))
theorem conj_map_b (hx : ∀ G ∈ D.I, aeval x G = 0) : weightedCopies h.F (weightedCopies h.b x) = algebraMap σ.Q L h.c • weightedCopies h.b (weightedCopies D.F x) := funext fun j => by
  have := hx _ (h.rel j)
  rw [map_sub, map_mul, aeval_C, ← aeval_weightedCopies, ← aeval_weightedCopies, sub_eq_zero] at this
  exact this
theorem conj_map_a (hx : ∀ G ∈ h.I, aeval x G = 0) : weightedCopies h.a (weightedCopies h.F x) = algebraMap σ.Q L h.c • weightedCopies D.F (weightedCopies h.a x) := by
  have := h.conj_map_b (h.inverse_maps_to_original_zero_set hx)
  rw [eval_comp_eq_self_of_bind_eq_X h.hDistLe6] at this
  rw [this, eval_linear_smul h.ha, eval_comp_eq_self_of_bind_eq_X h.selectedCoordinates]
end
theorem hom : Hom h.I := fun G g m => (h.hI _).2 (homogeneous_component_bind_linear h.hb G m ▸ D.hom _ ((h.hI _).1 g) m)
theorem bind_mem_ker : ∀ G ∈ h.I, bind₁ h.F G ∈ h.I := fun G g => by
  have e : ∀ G, aeval (Ideal.Quotient.mkₐ σ.Q D.I ∘ X) G = 0 ↔ G ∈ D.I := fun G => by
    rw [← aeval_unique]; exact Ideal.Quotient.eq_zero_iff_mem
  rw [h.hI, ← e, ← aeval_weightedCopies, ← aeval_weightedCopies, h.conj_map_b fun G => (e G).2]
  exact toFiltration_smul2 h.hom (h.forward_maps_to_new_zero_set fun G g => (aeval_weightedCopies _ _ G).trans ((e _).2 (D.maps G g))) _ G g
def pre : FrameReduction σ where
  M := D.M
  δ := D.δ
  two := D.two
  f i j := intStep (h.F j) i
  fHomogeneous i j := homogeneous_rep_polynomial (h.hF j) i
  F := h.F
  lim _ := eventually_rep_coeff2 _
  I := h.I
  prime := by
    have := D.prime
    exact (Ideal.ext h.hI : h.I = D.I.comap (bind₁ h.b)) ▸ Ideal.IsPrime.comap _
  hom := h.hom
  maps := h.bind_mem_ker
  nd x hx z := by
    have e := h.conj_map_a hx
    rw [show weightedCopies h.F x = 0 from z, weighted_copies_zero h.ha] at e
    rw [← eval_comp_eq_self_of_bind_eq_X h.hDistLe6 x, D.nd _ (h.inverse_maps_to_original_zero_set hx) ((smul_eq_zero.1 e.symm).resolve_left h.c0), weighted_copies_zero h.hb]
theorem inverse_mem_original_points {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ h.pre.P) : weightedCopies h.a x ∈ D.P :=
  mem_points_of_semiconjugacy D.toFrameReduction h.pre h.a h.ha (fun _ v => ⟨h.c, h.c0, h.conj_map_a v⟩) hx
    (fun z => hx.1 (by rw [← eval_comp_eq_self_of_bind_eq_X h.hDistLe6 x, show weightedCopies h.a x = 0 from z]; exact weighted_copies_zero h.hb)) (h.inverse_maps_to_original_zero_set hx.2.1) (h.hZero5 x hx.2.2.1)
theorem b_mem_pre_points {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) : weightedCopies h.b x ∈ h.pre.P :=
  mem_points_of_semiconjugacy h.pre D.toFrameReduction h.b h.hb (fun _ v => ⟨h.c⁻¹, inv_ne_zero h.c0, (eq_inv_smul_iff₀ h.c0).2 (h.conj_map_b v).symm⟩) hx
    (fun z => hx.1 (by rw [← eval_comp_eq_self_of_bind_eq_X h.selectedCoordinates x, show weightedCopies h.b x = 0 from z]; exact weighted_copies_zero h.ha)) (h.forward_maps_to_new_zero_set hx.2.1) (h.channelSide x hx.2.2.1)
theorem mem_hom_iff_intertwines {x : Fin (D.M + 1) → σ.Q} (hx : weightedCopies h.a x ∈ D.P) : x ∈ h.pre.P := eval_comp_eq_self_of_bind_eq_X h.hDistLe6 x ▸ h.b_mem_pre_points hx
def chartData2 : DenseDynamicalData σ where
  toFrameReduction := h.pre
  κ := D.κ
  pos := D.pos
  dim := by
    have s : Function.Surjective ((Ideal.Quotient.mkₐ σ.Q D.I).comp (bind₁ h.b)) :=
      (Ideal.Quotient.mkₐ_surjective σ.Q D.I).comp fun G => ⟨_, bind_bind_eq_self_of_bind_eq_X h.selectedCoordinates G⟩
    exact ((Ideal.quotientEquivAlgOfEq σ.Q (Ideal.ext fun G => (h.hI G).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective s)).trdeg_eq.trans D.dim
  diagonal_equalizer_stable x hx := by
    obtain ⟨e, he⟩ := D.diagonal_equalizer_stable _ (h.inverse_mem_original_points hx)
    refine ⟨e * h.c⁻¹, h.mem_hom_iff_intertwines ?_⟩
    have := (eval_linear_smul h.ha (e * h.c⁻¹) (weightedCopies h.F x)).trans (congrArg _ (h.conj_map_a hx.2.1))
    rw [smul_smul, show e * h.c⁻¹ * algebraMap σ.Q σ.Q h.c = e from inv_mul_cancel_right₀ h.c0 e] at this
    exact this ▸ he
  dense G e g n :=
    let ⟨x, hx, z⟩ := D.dense _ e (homogeneous_bind_linear h.hb g) fun m => n ((h.hI G).2 m)
    ⟨_, h.b_mem_pre_points hx, fun y => z ((aeval_weightedCopies h.b x G).symm.trans y)⟩
theorem linearlyNormal_preserved (c : D.IsLinearlyNormal2) : h.chartData2.IsLinearlyNormal2 := by
  refine ⟨fun G g l => ?_, fun L _ _ x e u hu hRel => ?_⟩
  · exact (bind_bind_eq_self_of_bind_eq_X h.hDistLe6 G).symm.trans (by rw [c.1 _ ((h.hI G).1 g) (homogeneous_bind_linear h.hb l), map_zero]; rfl)
  have s : ∀ j, x j ∈ Submodule.span σ.Q (Set.range (weightedCopies h.a x)) := fun j =>
    congrFun (eval_comp_eq_self_of_bind_eq_X h.hDistLe6 x) j ▸ aeval_linear_mem_coord_span (h.hb j) (weightedCopies h.a x)
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aeval_linear_mem_coord_span (h.ha j) x) (c.2 L (weightedCopies h.a x) (le_antisymm (fun G g => ?_)
    (h.inverse_maps_to_original_zero_set e.ge)) u (adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ?_) hu) fun O o =>
      (hRel O o).trans (Finset.sup_le fun j _ => valuation_le_maxValuation_of_mem_span o (s j)))
  · exact bind_bind_eq_self_of_bind_eq_X h.selectedCoordinates G ▸ (h.hI _).1 (e.le ((aeval_weightedCopies h.a x G).symm.trans g))
  · exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin σ.Q (Set.range (weightedCopies h.a x))).toSubalgebra)).2 (subset_adjoin _ _) (s j)
end LinearCoordinateChange

theorem ratio_scalar_descends (D : DenseDynamicalData σ) (a b : Fin (D.M + 1) → FinSuccPolynomial D.M σ.Q) (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (selectedCoordinates : ∀ j, bind₁ b (a j) = X j) (hDistLe6 : ∀ j, bind₁ a (b j) = X j)
    (hZero5 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, firstRadius (x j)) → ∀ j, firstRadius (weightedCopies a x j))
    (channelSide : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, firstRadius (x j)) → ∀ j, firstRadius (weightedCopies b x j)) : ∃ h : LinearCoordinateChange D, h.a = a ∧ h.b = b :=
  ⟨⟨a, b, fun j => bind₁ a (bind₁ D.F (b j)), ha, hb, selectedCoordinates, hDistLe6, hZero5, channelSide, D.I.comap (bind₁ b), fun _ => Iff.rfl, fun j => homogeneous_bind_linear ha (by
    have := (hb j).aeval D.F (mapFilt D.toFrameReduction)
    rwa [mul_one] at this), 1, one_ne_zero, fun j => by rw [bind_bind_eq_self_of_bind_eq_X selectedCoordinates, map_one, one_mul, sub_self]; exact zero_mem _⟩, rfl, rfl⟩

end
end DerivationHeights.ProjPolynomial
