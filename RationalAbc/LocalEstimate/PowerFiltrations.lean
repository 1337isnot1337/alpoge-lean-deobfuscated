import RationalAbc.LocalEstimate.ValuedActions
import RationalAbc.LocalEstimate.TraceLimits
import RationalAbc.LocalEstimate.FiltrationApproximation
/-!
# Finite powers and cancellation

Archive P.M04798. Taking one copy of a subspace per index multiplies
length by the cardinality of the index type. For a pair of filtrations
this multiplies the joint measure by the same factor. Compare the
distributions to upgrade the step inclusion for the box sum to equality.

For a pair of opposite filtrations, choose the projector onto each
step at a non-atomic threshold along its opposite. The same family
of projectors works in every finite power. Cancellation there means
invariance under all these projectors. A matrix acting on coordinates
commutes with these operators, so its image and preimage preserve
cancellation. This gives the inductive step for generated subspaces.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open MeasureTheory
open scoped NNReal
namespace LinearSystems.Endomorphisms
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace MetricCone

variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem jointMeasure_powerFiltration (x y : M.UnitFiltration) : LatticeFiltration.jointMeasure (powerFiltration ι x) (powerFiltration ι y) = (Fintype.card ι : ℝ≥0) • LatticeFiltration.jointMeasure x y :=
  LatticeFiltration.jointMeasure_unique _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, LatticeFiltration.jointMeasure_Ici_prod_Ici, step_powerFiltration, step_powerFiltration, ← Sub.pow_inf, val_eq_dim, val_eq_dim, length_pow,
      NNReal.coe_natCast]

theorem distribution_powerFiltration (x : M.UnitFiltration) : (powerFiltration ι x).distribution = (Fintype.card ι : ℝ≥0) • x.distribution := by
  rw [LatticeFiltration.distribution, jointMeasure_powerFiltration, Measure.map_smul _ (by fun_prop), LatticeFiltration.distribution]

theorem powerFiltration_box (x y : M.UnitFiltration) : powerFiltration ι (x ⊞₂ y) = powerFiltration ι x ⊞₂ powerFiltration ι y := by
  have law : (powerFiltration ι (x ⊞₂ y)).distribution = (powerFiltration ι x ⊞₂ powerFiltration ι y).distribution := by
    rw [distribution_powerFiltration, LatticeFiltration.distribution_box, LatticeFiltration.distribution_box, jointMeasure_powerFiltration, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (ValuedLattice.eq_of_le_of_val_le ?_ (by rw [← LatticeFiltration.distribution_Ici, ← LatticeFiltration.distribution_Ici, law])).symm
  refine LatticeFiltration.step_box_le (fun a b => ?_) c
  rw [step_powerFiltration, step_powerFiltration, step_powerFiltration, ← Sub.pow_inf]
  exact Sub.pow_mono (LatticeFiltration.inf_le_step_box x y a b)

theorem powerFiltration_zero : powerFiltration ι (0 : M.UnitFiltration) = 0 := by
  ext1
  funext a
  rw [step_powerFiltration, LatticeFiltration.step_zero, LatticeFiltration.step_zero]
  split_ifs
  exacts [Sub.pow_top, Sub.pow_bot]

theorem opposite_powerFiltration {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') : LatticeFiltration.IsOpposite (powerFiltration ι x) (powerFiltration ι x') := by
  rw [LatticeFiltration.IsOpposite, ← powerFiltration_box, h, powerFiltration_zero]

theorem powerFiltration_unit (x : M.UnitFiltration) : powerFiltration Unit x = x := LatticeFiltration.ext (funext fun a => Sub.pow_unit (x.step a))

/-- The projectors are chosen before the index set. The empty power is handled separately. -/
theorem exists_projectors_for_powers {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') : ∃ E : Set M.toSubmoduleModel.endomorphismAlgebra,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), LatticeFiltration.CancelsOnIndicator (powerFiltration ι x) (powerFiltration ι x') S ↔ ∀ e ∈ E, S.mapEnd e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.distribution {a} = 0) => exists_projector_of_isCompl (h.isCompl_of_no_atom ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.mapEnd (e a ha) ≤ S ↔ S = S ⊓ (powerFiltration ι x).step a ⊔ S ⊓ (powerFiltration ι x').step (-a) := fun ι _ S a ha => by
    rw [mapEnd_le_iff_split (he a ha), mapEnd_top_pow, mapEnd_top_pow (1 - e a ha), h₁, h₂, step_powerFiltration, step_powerFiltration]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((opposite_powerFiltration h).cancelsOnIndicator_iff_split S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [distribution_powerFiltration, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [distribution_powerFiltration, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem cancelsOnIndicator_map {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : LatticeFiltration.CancelsOnIndicator (powerFiltration ι x) (powerFiltration ι x') S) : LatticeFiltration.CancelsOnIndicator (powerFiltration κ x) (powerFiltration κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := exists_projectors_for_powers h
  refine (hE κ _).2 fun e he => ?_
  rw [mapEnd_map]
  exact Sub.map_mono2 t ((hE ι S).1 hS e he)

theorem cancelsOnIndicator_comap {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : LatticeFiltration.CancelsOnIndicator (powerFiltration κ x) (powerFiltration κ x') S) : LatticeFiltration.CancelsOnIndicator (powerFiltration ι x) (powerFiltration ι x') (S.comap2 t) := by
  obtain ⟨E, hE⟩ := exists_projectors_for_powers h
  refine (hE ι _).2 fun e he => ?_
  rw [← map_le_iff_le_comap2, ← mapEnd_map]
  exact (Endomorphisms.mapEnd_mono e (Sub.map_comap_le t S)).trans ((hE κ S).1 hS e he)

theorem cancelsOnIndicator_generated {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, LatticeFiltration.CancelsOnIndicator x x' U)
    {S : M.Sub ι} (hS : Generated 𝒰 ι S) : LatticeFiltration.CancelsOnIndicator (powerFiltration ι x) (powerFiltration ι x') S := by
  induction hS with
  | gen hU => rw [powerFiltration_unit, powerFiltration_unit]; exact h𝒰 _ hU
  | bot => exact (opposite_powerFiltration h).cancelsOnIndicator_closed.1
  | inf _ _ a b => exact (opposite_powerFiltration h).cancelsOnIndicator_closed.2.2.2.1 a b
  | sup _ _ a b => exact (opposite_powerFiltration h).cancelsOnIndicator_closed.2.2.1 a b
  | map t _ a => exact cancelsOnIndicator_map h t a
  | comap t _ a => exact cancelsOnIndicator_comap h t a

end LinearSystems.Endomorphisms
end RationalAbcReading.LocalGeometry
end
