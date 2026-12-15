/- Reading edition
Uses cancellation and a pairing identity for nested increments to construct restriction
data from a compatible monotone family of extremal filtration pairs satisfying endpoint
and comparison bounds.
-/

module

public import P.PrimeCoordinates.R.RightContinuousFiltrationRestrictions

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

theorem sum_certificate_middle_unique {X Y Y' Z : EquivariantFiltrationPair a} (h : IsCompatibleSum X Y Z) (h' : IsCompatibleSum X Y' Z) : Eqv Y Y' :=
  ⟨h.cancel_left2.1.trans h'.cancel_left2.1.symm, h.cancel_left2.2.trans h'.cancel_left2.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.mass2 = 1)
include hM
theorem extremal_difference_pairing_eq {P R R' V V' : EquivariantFiltrationPair a} (hP : P.IsExtremal) (hR : R.IsExtremal) (hV : IsCompatibleSum P V R)
    (hV' : IsCompatibleSum P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : pairing4 V V' = pairing4 V V := by
  obtain ⟨⟨W, hW⟩, ⟨U, hU⟩⟩ := And.intro h h'
  have hVW := sum_certificate_difference hV hV' hW
  have hVSymm := (sum_certificate_compatible_left hV).symm
  have hVWSymm := hVW.1.symm
  have hWAux := hW.realizations_compatible (sum_certificate_compatible_right hV) hVWSymm
  have hCompatible2 := hU.compatible_right_of_sum hWAux (compatible_smul_left hV.1 _)
  have e := pairing_smul_left (p : ℝ≥0) P V
  have r := extremal_pairing_bound hM hP hR hVSymm
  rw [pairing_comm2 P R, hV.pairing4 (compatible_refl P) hV.1.symm, pairing_comm2 V P] at r
  push_cast at e
  linarith [hW.pairing4 (sum_certificate_compatible_right hV) hVWSymm, hU.pairing4 hWAux hCompatible2, hV.pairing4 hV.1 (compatible_refl V),
    hV.pairing4 hVSymm (sum_certificate_compatible_right hV).symm, hV.pairing4 (compatible_refl P) hV.1.symm,
    hVW.pairing4 (compatible_refl V) hVWSymm, hVWSymm.compat_pairing_nonneg, hCompatible2.compat_pairing_nonneg,
    pairing_comm2 P R, pairing_comm2 V P, pairing_comm2 V R, pairing_comm2 V V']

theorem exists_subquotient_orderHom {X P₀ : EquivariantFiltrationPair a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → EquivariantFiltrationPair a) (hP : P₀.IsExtremal)
    (hCompatX : Compatible3 P₀ X) (base : ∀ t ∈ D, Compatible3 (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, Compatible3 (Q s) (Q t)) (hPreservesExtremal2 : ∀ t ∈ D, (Q t).IsExtremal)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (ControlData X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := (p : ℝ≥0) - 1 with hc
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : EquivariantFiltrationPair a, c • c⁻¹ • Y = Y := fun Y => by
    rw [EquivariantFiltrationPair.smul_smul2, mul_inv_cancel₀ hc₀, EquivariantFiltrationPair.one_smul3]
  have hex : ∀ t, ∃ Y, t ∈ D → IsCompatibleSum P₀ Y (Q t) := fun t => by
    by_cases ht : t ∈ D
    · exact (ge t ht).imp fun _ h _ => h
    · exact ⟨P₀, fun h => (ht h).elim⟩
  choose Y hY using hex
  have hYCompatible : ∀ t ∈ D, ∀ W, Compatible3 P₀ W → Compatible3 (Q t) W → Compatible3 (Y t) W :=
    fun t ht _ h₀ h => (hY t ht).compatible_right_of_sum h₀ h
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, hCompatX,
    fun t ht => compatible_smul_left (hYCompatible t ht X hCompatX (base t ht)) _,
    fun t ht => compatible_smul_left (hYCompatible t ht P₀ (compatible_refl P₀) (ge t ht).realizations_compatible.symm) _,
    fun s hs t ht =>
      (hYCompatible s hs _ (hY t ht).1 (hYCompatible t ht _ (ge s hs).realizations_compatible (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · obtain ⟨W, hW⟩ := mono s hs t ht hst
    exact Le.smul ⟨W, sum_certificate_difference (hY s hs) (hY t ht) hW⟩ _
  · simp only [pairing_smul_left, pairing_smul_right,
      extremal_difference_pairing_eq hM hP (hPreservesExtremal2 s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := sum_certificate_middle_unique (bot t ht hlt ▸ hY t ht) (sum_certificate_zero_smul_right (compatible_refl P₀))
    simp [pairing_smul_left, pairing_smul_right, pairing_congr_eqv e e]
  · have h₂ : IsCompatibleSum P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [EquivariantFiltrationPair.one_smul3, hc, add_tsub_cancel_of_le hp.le] using is_sum_smul_add P₀ 1 c
    have e := eqv_smul (sum_certificate_middle_unique (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [EquivariantFiltrationPair.smul_smul2, inv_mul_cancel₀ hc₀, EquivariantFiltrationPair.one_smul3] at e

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
