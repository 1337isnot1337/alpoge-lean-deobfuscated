/- Reading edition
Transports a top-form model along a field automorphism compatible with one on the base,
building image subalgebras, and proves the archimedean norm becomes the original one at
the twisted embedding.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory

variable {g : ℕ} {L E' : Type} [Field L] [Field E'] [Algebra L E'] {γ : L ≃+* L} {Γ : E' ≃+* E'}

private theorem symm_algebraMap_eq (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (a : L) : Γ.symm (algebraMap L E' a) = algebraMap L E' (γ.symm a) := by
  apply Γ.injective
  rw [RingEquiv.apply_symm_apply, hΓ, RingEquiv.apply_symm_apply]

private def transportSubalg (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : Subalgebra L E' :=
  { R.toSubring.comap (Γ.symm : E' →+* E') with
    algebraMap_mem' := fun a => by
      change Γ.symm (algebraMap L E' a) ∈ R
      rw [symm_algebraMap_eq hΓ]
      exact R.algebraMap_mem _ }

private theorem mem_transportSubalg (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') {y : E'} : y ∈ transportSubalg hΓ R ↔ Γ.symm y ∈ R :=
  Iff.rfl

private def transportEquiv (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : R ≃+* transportSubalg hΓ R where
  toFun y := ⟨Γ y, by
    rw [mem_transportSubalg, RingEquiv.symm_apply_apply]
    exact y.2⟩
  invFun z := ⟨Γ.symm z, z.2⟩
  left_inv y := Subtype.ext (Γ.symm_apply_apply _)
  right_inv z := Subtype.ext (Γ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul Γ _ _)
  map_add' x y := Subtype.ext (map_add Γ _ _)

private theorem transportEquiv_algebraMap
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    transportEquiv hΓ R (algebraMap L R a) = algebraMap L (transportSubalg hΓ R) (γ a) :=
  Subtype.ext (hΓ a)

private theorem transportEquiv_symm_algebraMap
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    (transportEquiv hΓ R).symm (algebraMap L (transportSubalg hΓ R) a) =
      algebraMap L R (γ.symm a) := by
  apply (transportEquiv hΓ R).injective
  rw [RingEquiv.apply_symm_apply, transportEquiv_algebraMap, RingEquiv.apply_symm_apply]

private theorem transportSubalg_fg (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    {R : Subalgebra L E'} (hR : R.FG) : (transportSubalg hΓ R).FG := by
  classical
  obtain ⟨t, ht⟩ := hR
  have key : ∀ w ∈ Algebra.adjoin L (t : Set E'),
      Γ w ∈ Algebra.adjoin L (Γ '' (t : Set E')) := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a => rw [hΓ]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨t.image Γ, ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_transportSubalg, RingEquiv.symm_apply_apply, ← ht]
    exact Algebra.subset_adjoin hx
  · intro y hy
    have h2 : Γ.symm y ∈ Algebra.adjoin L (t : Set E') := by
      rw [ht]
      exact hy
    simpa using key _ h2

private theorem transportSubalg_isFractionRing
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E')
    [IsFractionRing R E'] : IsFractionRing (transportSubalg hΓ R) E' := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := R) (Γ.symm z)
  refine ⟨transportEquiv hΓ R p, transportEquiv hΓ R q, ?_⟩
  calc z = Γ (Γ.symm z) := (Γ.apply_symm_apply z).symm
    _ = Γ ((p : E') / q) := by rw [← hpq]; rfl
    _ = Γ p / Γ q := map_div₀ Γ _ _

private theorem algebraicIndependent_comp
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : AlgebraicIndependent L x) : AlgebraicIndependent L (Γ ∘ x) :=
  hx.ringHom_of_comp_eq γ Γ γ.surjective Γ.injective (RingHom.ext fun a => by simp [hΓ])

private theorem isTranscendenceBasis_comp
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : IsTranscendenceBasis L x) : IsTranscendenceBasis L (Γ ∘ x) := by
  refine ⟨algebraicIndependent_comp hΓ hx.1, fun s hs hxs => ?_⟩
  have hind : AlgebraicIndependent L (Γ.symm ∘ fun y : s => (y : E')) :=
    algebraicIndependent_comp (symm_algebraMap_eq hΓ) hs
  have ht := hx.2 _ hind.to_subtype_range (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨Γ (x j), hxs ⟨j, rfl⟩⟩, by simp⟩)
  refine Set.Subset.antisymm hxs fun y hy => ?_
  have hmem : Γ.symm y ∈ Set.range x := by
    rw [ht]
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, by simp [hj]⟩

private def transportModel2 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : ImportedTopFormModel L E' g) : ImportedTopFormModel L E' g :=
  haveI := m.isFractionRing
  { ring := transportSubalg hΓ m.ring
    ringFinitelyGenerated := transportSubalg_fg hΓ m.ringFinitelyGenerated
    isFractionRing := transportSubalg_isFractionRing hΓ m.ring
    coord := fun j => transportEquiv hΓ m.ring (m.coord j)
    isTranscendenceBasis := isTranscendenceBasis_comp hΓ m.isTranscendenceBasis
    coeff := transportEquiv hΓ m.ring m.coeff
    coeff_ne_zero := (map_ne_zero_iff _ (transportEquiv hΓ m.ring).injective).mpr m.coeff_ne_zero }

private def transportEmbeddingEquiv (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : ImportedTopFormModel L E' g) (s : L →+* ℂ) (z : Fin g → ℂ) :
    {ψ : transportSubalg hΓ m.ring →+* ℂ //
        ψ.comp (algebraMap L (transportSubalg hΓ m.ring)) = s ∧
          ∀ j, ψ (transportEquiv hΓ m.ring (m.coord j)) = z j} ≃
      {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s.comp (γ : L →+* L) ∧ ∀ j, φ (m.coord j) = z j} where
  toFun ψ := ⟨ψ.1.comp (transportEquiv hΓ m.ring : m.ring →+* transportSubalg hΓ m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ψ.2.2 j⟩
    change ψ.1 (transportEquiv hΓ m.ring (algebraMap L m.ring a)) = s (γ a)
    rw [transportEquiv_algebraMap]
    exact RingHom.congr_fun ψ.2.1 (γ a)⟩
  invFun φ := ⟨φ.1.comp
      ((transportEquiv hΓ m.ring).symm : transportSubalg hΓ m.ring →+* m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ?_⟩
    · change φ.1 ((transportEquiv hΓ m.ring).symm (algebraMap L _ a)) = s a
      rw [transportEquiv_symm_algebraMap]
      simpa using RingHom.congr_fun φ.2.1 (γ.symm a)
    · change φ.1 ((transportEquiv hΓ m.ring).symm (transportEquiv hΓ m.ring (m.coord j))) = z j
      rw [RingEquiv.symm_apply_apply]
      exact φ.2.2 j⟩
  left_inv ψ := Subtype.ext (RingHom.ext fun y =>
    congrArg ψ.1 ((transportEquiv hΓ m.ring).apply_symm_apply y))
  right_inv φ := Subtype.ext (RingHom.ext fun y =>
    congrArg φ.1 ((transportEquiv hΓ m.ring).symm_apply_apply y))

private theorem archSqNorm_transportModel
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (m : ImportedTopFormModel L E' g)
    (s : L →+* ℂ) :
    (transportModel2 hΓ m).archSqNorm2 s = m.archSqNorm2 (s.comp (γ : L →+* L)) := by
  unfold ImportedTopFormModel.archSqNorm2
  refine lintegral_congr fun z => ?_
  exact Equiv.tsum_eq (transportEmbeddingEquiv hΓ m s z) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

theorem exists_transported_model : conjugateTopFormModel := by
  intro g L E' _ _ _ γ Γ hΓ m
  exact ⟨transportModel2 hΓ m, fun j => rfl, rfl, archSqNorm_transportModel hΓ m⟩

end ArithmeticCore.AbelianHeights2
