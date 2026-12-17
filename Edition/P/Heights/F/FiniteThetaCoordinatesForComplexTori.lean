/- Reading edition
Reindexes finite analytic coordinate families and constructs theta coordinates compatible
with local charts, a period lattice and the standard symplectic pairing under the stated
hypotheses.
Warning: `remaining_condition` is the coordinate map from the cell assignment, not a
condition.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.AdditionalResults.G.GluingNormalizedThetaRepresentatives
import P.AdditionalResults.T.ThetaGrowthAndHermitianPositivity
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations
import P.Heights.S.SchemeChartsAndAnalyticPeriodChanges
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.SchemeChartsAndPeriods
open Matrix
open ThetaArithmetic.T (IsFullLattice2 IsLocalThetaSystem AuxIndex2 IsProjectiveTorusParametrization hermitianForm standardLattice2)
open Transcendence.K (CellAssignment V remaining_condition sym)

theorem exists_fin_reindex_analytic_coords {g : ℕ} {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ} (h : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ X) :
    ∃ (n : ℕ) (f : (Fin g → ℂ) → Fin n → ℂ), IsProjectiveTorusParametrization (RingHom.id ℂ) Λ f := by
  obtain ⟨h1, h2, h3⟩ := differentiable_reindex_and_fderiv (Fintype.equivFin ι).symm h.diff
  exact ⟨_, fun z => X z ∘ (Fintype.equivFin ι).symm, h1, fun z e => h.ne z ((h2 (X z) 0).1 e),
    fun z w => (exists_congr fun c => h2 (X z) (c • X w)).trans (h.inj z w),
    fun z t c e => h.hFderivInj z t c ((h2 _ (c • X z)).1 ((h3 z t).symm.trans e)), h.hCompact2,
    fun z _ _ _ => ⟨1, X z ∘ (Fintype.equivFin ι).symm, (one_smul ℂ (X z ∘ (Fintype.equivFin ι).symm)).symm⟩⟩

theorem tor (period_matrices_of_integral_pairing : CanonicalHeights2.IntegralPolarizationPeriodReduction) {g m : ℕ} {T : Type} [AddGroup T] (u : (Fin g → ℂ) →+ T) (k : IsFullLattice2 u.ker) (mem : T → Fin m → Prop) (val : T → Fin m → Fin m → ℂ)
    (h0 : ∀ P, ∃ j, mem P j) (h1 : ∀ P j, mem P j → val P j j = 1) (h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i)
    (h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k) (h4 : ∀ P Q j, mem P j → mem Q j → (∀ i, val P j i = val Q j i) → P = Q)
    (h5 : ∀ j i, IsOpen {z | mem (u z) j} ∧ DifferentiableOn ℂ (fun z => val (u z) j i) {z | mem (u z) j}) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ) (j : V (Fin g) →+ T) (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ),
      CellAssignment Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧ (∀ a, j a = u (N *ᵥ remaining_condition Ω a)) ∧ j.ker ≤ standardLattice2 g ∧ (∀ l ∈ standardLattice2 g, j (n • l) = 0) ∧ (∀ z, z ∈ Λ ↔ u (N *ᵥ z) = 0) ∧ IsFullLattice2 Λ ∧
      (∃ (n : ℕ) (Λ' : AddSubgroup (Fin g → ℂ)) (f : (Fin g → ℂ) → Fin n → ℂ), Λ ≤ Λ' ∧ IsProjectiveTorusParametrization (RingHom.id ℂ) Λ' f) ∧ AuxIndex2 Λ H ϑ ∧
      (∀ a b, (hermitianForm H (remaining_condition Ω a) (remaining_condition Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
      ∀ z i, mem (u (N *ᵥ z)) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u (N *ᵥ z)) i := by
  have hKerCover : IsLocalThetaSystem u.ker fun (W : Set (Fin g → ℂ)) (q : (Fin g → ℂ) → Fin m → ℂ) => ∃ j, W = {z | mem (u z) j} ∧ q = fun z => val (u z) j := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := h0 (u x)
      exact ⟨{z | mem (u z) j}, fun z => val (u z) j, hj, j, rfl, rfl⟩
    · rintro _ _ ⟨j, rfl, rfl⟩
      exact ⟨(h5 j j).1, differentiableOn_pi.2 fun i => (h5 j i).2, eventually_ne_zero_of_coord_one (j := j) (h5 j j).1 fun z hz => h1 (u z) j hz⟩
    · rintro _ _ _ _ ⟨j, rfl, rfl⟩ ⟨j', rfl, rfl⟩
      exact ⟨fun z => val (u z) j' j, (h5 j' j).2.mono Set.inter_subset_right, fun z hz => funext fun i => h3 (u z) j j' i hz.1 hz.2⟩
    · rintro l hl _ _ ⟨j, rfl, rfl⟩
      have e : ∀ z, u (z + l) = u z := fun z => by rw [map_add, show u l = 0 from hl, add_zero]
      exact ⟨j, Set.ext fun z => iff_of_eq (congrArg (mem · j) (e z)), funext fun z => congrArg (val · j) (e z)⟩
  obtain ⟨H, ϑ, hComparison, hComparisonStep⟩ := hKerCover.doubleLowerThreshold k
  have t1 : ∀ z i, mem (u z) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u z) i := fun z i p => hComparisonStep _ _ ⟨i, rfl, rfl⟩ z p
  have t2 : ∀ z, ϑ z ≠ 0 := fun z e => by
    obtain ⟨j, hj⟩ := h0 (u z)
    obtain ⟨κ, n, p⟩ := t1 z j hj
    have e1 : κ * val (u z) j j = 0 := congrFun (p.symm.trans e) j
    rw [h1 _ j hj, mul_one] at e1
    exact n e1
  have hInjOnLines : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → u z = u w := fun z w κ e => by
    obtain ⟨i, hi⟩ := h0 (u z)
    obtain ⟨j, hj⟩ := h0 (u w)
    obtain ⟨a, ha, p⟩ := t1 z i hi
    obtain ⟨b, -, q⟩ := t1 w j hj
    rw [p, q] at e
    exact eq_of_proportional_chart_values mem val h1 h2 h3 h4 hi hj ha e
  obtain ⟨p1, p2, hPair⟩ := hComparison.scaled_adjoint_product_nonneg k fun e => t2 0 (congrFun e 0)
  obtain ⟨Ω, N, n, sg, dt, n0, f1, f2, hPeriodData⟩ := period_matrices_of_integral_pairing g u.ker H k (posDef_of_posSemidef_ker_subset_lattice u.ker k.1 p1 fun v hv =>
    (hInjOnLines v 0 1 (by rw [one_smul, ← hPair v hv 0, zero_add])).trans (map_zero u)) p2
  obtain ⟨P, hP⟩ := sg.exists_differential_equiv_rat
  obtain ⟨j, Λ, hj, hΛ⟩ := hom u N P
  rw [hP] at hj
  obtain ⟨Λ', l1, hLevelFourParam⟩ := ThetaArithmetic.T.exists_level_four_parametrization sg
  obtain ⟨n', f, hParam⟩ := exists_fin_reindex_analytic_coords hLevelFourParam
  have e : ∀ z y, hermitianForm (Nᴴ * H * N) z y = hermitianForm H (N *ᵥ z) (N *ᵥ y) := star_dotProduct_conjTranspose_mul_mul H N
  refine ⟨Ω, N, n, j, Λ, Nᴴ * H * N, fun z => ϑ (N *ᵥ z), sg, dt, n0, hj, fun a ha => f1 a ((hj a).symm.trans ha), fun l hl => (hj _).trans (f2 l hl), hΛ,
    localShiftPoint dt u.ker Λ hΛ k, ⟨n', Λ', f, fun z hz => ?_, hParam⟩, ⟨isHermitian_conjTranspose_mul_mul N hComparison.hHerm2, differentiable_comp_mulVec2 N hComparison.diff, fun l hl => ?_⟩,
    fun a b => by rw [e, hPeriodData], fun z => t2 _, fun z w κ q => (hΛ _).2 ?_, fun z i => t1 _ i⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP] at hz ⊢
    exact (l1 a).2 (f1 a ((hΛ _).1 hz))
  · obtain ⟨χ, c1, c2⟩ := hComparison.remaining_condition (N *ᵥ l) ((hΛ l).1 hl)
    refine ⟨χ, c1, fun z => ?_⟩
    rw [e, e]
    exact (congrArg ϑ (mulVec_add N z l)).trans (c2 _)
  · rw [mulVec_sub, map_sub, hInjOnLines _ _ κ q, sub_self]

end CanonicalHeights2.P.SchemeChartsAndPeriods
