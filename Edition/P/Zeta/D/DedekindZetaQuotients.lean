/- Reading edition
Builds virtual representations from induced characters, expresses
Dedekind zeta functions as exponentials of logarithmic L-series and uses
Artin meromorphy to construct entire factors for two zeta quotients.
-/

module

public import P.Zeta.D.DedekindZetaQuotientStatements
public import P.Zeta.I.InvariantFunctionSubspaceRelations
public import P.Zeta.I.InvariantTraceAsInducedCharacter
public import P.Zeta.I.InvariantSubspaceTraceModularity
public import P.Zeta.Q.QuotientCharactersWithoutInvariants
public import P.Zeta.E.EmbeddedFixingSubgroupLattice
public import P.Zeta.T.TrivialCharacterDedekindZeta
public import P.Zeta.I.InductionOfLocalFactorSeries
public import P.Zeta.A.ArtinEulerProductIdentity
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds
public import P.Zeta.C.CommonGaloisOverfieldOfNumberFields
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ZetaTheory.ZetaQuotients

open NumberField

theorem exists_rep_induced_difference {G : Type} [Group G] [Fintype G] {H H' : Subgroup G} (h : H ≤ H') :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = inducedFunction2 H (fun _ => 1) g - inducedFunction2 H' (fun _ => 1) g) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  obtain ⟨W, hWNonempty, hWSpan, hWDim, ρ, hχ, h0⟩ := exists_quotient_character_no_invariants (rightRegularRepresentation (G := G)) (inducedFunction H')
    (inducedFunction H) (left_invariant_functions_antitone h) (fun g => right_regular_preserves_left_invariant H' g) (fun g => right_regular_preserves_left_invariant H g)
    (fun y _ hy => left_invariant_of_right_fixed H' hy)
  refine ⟨W, hWNonempty, hWSpan, hWDim, ρ, fun g => ?_, h0⟩
  rw [hχ g, invariant_trace_eq_induced_one, invariant_trace_eq_induced_one]

theorem exists_rep_inclusion_exclusion {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (inducedFunction2 (H₁ ⊓ H₂) (fun _ => 1) g + inducedFunction2 (H₁ ⊔ H₂) (fun _ => 1) g) -
        (inducedFunction2 H₁ (fun _ => 1) g + inducedFunction2 H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : inducedFunction H₁ ⊔ inducedFunction H₂ ≤ inducedFunction (H₁ ⊓ H₂) :=
    sup_le (left_invariant_functions_antitone inf_le_left) (left_invariant_functions_antitone inf_le_right)
  have hm : ∀ g, ∀ x ∈ inducedFunction H₁ ⊔ inducedFunction H₂, rightRegularRepresentation g x ∈ inducedFunction H₁ ⊔ inducedFunction H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (right_regular_preserves_left_invariant H₁ g a ha) (right_regular_preserves_left_invariant H₂ g b hb)
  obtain ⟨W, hWNonempty, hWSpan, hWDim, ρ, hχ, h0⟩ := exists_quotient_character_no_invariants (rightRegularRepresentation (G := G))
    (inducedFunction H₁ ⊔ inducedFunction H₂) (inducedFunction (H₁ ⊓ H₂)) hU hm (fun g => right_regular_preserves_left_invariant _ g)
    (fun y _ hy => Submodule.mem_sup_left (left_invariant_of_right_fixed H₁ hy))
  refine ⟨W, hWNonempty, hWSpan, hWDim, ρ, fun g => ?_, h0⟩
  have hs := subspace_trace_sup_add_inf (rightRegularRepresentation g) (inducedFunction H₁) (inducedFunction H₂) (right_regular_preserves_left_invariant H₁ g)
    (right_regular_preserves_left_invariant H₂ g)
  rw [left_invariant_inf_eq_sup, invariant_trace_eq_induced_one, invariant_trace_eq_induced_one, invariant_trace_eq_induced_one] at hs
  rw [hχ g, invariant_trace_eq_induced_one]
  linear_combination (-1 : ℂ) * hs

section Log

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem logL_sub (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLogSeries (fun g => φ g - ψ g) s = artinLogSeries φ s - artinLogSeries ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, LocalFactors.artinLogSeries_linear_sum Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem logL_add (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLogSeries (fun g => φ g + ψ g) s = artinLogSeries φ s + artinLogSeries ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, LocalFactors.artinLogSeries_linear_sum Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end Log

theorem dedekindZeta_eq_exp_logL {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (artinLogSeries (K := ℚ) (L := M) (inducedFunction2 (fixingSubgroup3 K M) (fun _ => 1)) s) := by
  rw [← LocalFactors.exp_artinLogSeries_trivial_eq_dedekindZeta (L := M) hs]
  congr 1
  exact (LocalFactors.series_induction_eq (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem dedekindZeta_intermediate_eq_exp {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (artinLogSeries (K := ℚ) (L := M) (inducedFunction2 (embeddedFixingSubgroup K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [dedekindZeta_eq_exp_logL (K := K) (M := M) hs, fixing_subgroup_eq_embedded K]

theorem exp_logL_entire_of_no_invariants (h : artinMeromorphyStatement) {M : Type} [Field M] [NumberField M]
    [IsGalois ℚ M] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (h0 : Module.finrank ℂ ρ.invariants = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (artinLogSeries (representationTrace ρ) s) = f s := by
  obtain ⟨hex, hP⟩ := h ℚ M W ρ
  choose P hPApply using hex
  obtain ⟨f, hf, hfSpec⟩ := hP P hPApply
  refine ⟨f, hf, fun s hs => ?_⟩
  have h1 := hfSpec s hs
  rw [h0, pow_zero, div_one] at h1
  exact (LocalFactors.hasProd_inv_euler_factors_eq_exp ρ P hPApply hs).unique h1

theorem dedekind_quotient_of_artin_meromorphy (h : artinMeromorphyStatement) : zetaQuotientEntire := by
  intro K L _ _ _ _ _
  obtain ⟨M, _, _, _, _, _, _, _⟩ := GaloisInduction.exists_galois_extension_over_rat_and_base K L
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := exists_rep_induced_difference (fixing_subgroup_le_of_tower (K := K) (L := L) (M := M))
  obtain ⟨f, hf, hfe⟩ := exp_logL_entire_of_no_invariants h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekindZeta_eq_exp_logL (K := L) (M := M) hs, dedekindZeta_eq_exp_logL (K := K) (M := M) hs, ← hfe s hs,
    ← Complex.exp_add]
  congr 1
  have hc : representationTrace ρ = fun g => inducedFunction2 (fixingSubgroup3 L M) (fun _ => 1) g -
      inducedFunction2 (fixingSubgroup3 K M) (fun _ => 1) g := funext fun g => hχ g
  rw [hc, logL_sub _ _ hs]
  ring

theorem compositum_quotient_of_artin_meromorphy (h : artinMeromorphyStatement) : zetaCompositumIntersectionEntire := by
  intro M₀ _ _ K₁ K₂
  obtain ⟨M, _, _, hModel2, _, hM, _, hModelAux⟩ := GaloisInduction.exists_galois_extension_over_rat_and_base ℚ M₀
  clear hModelAux hM hModel2
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := exists_rep_inclusion_exclusion (embeddedFixingSubgroup K₁ M) (embeddedFixingSubgroup K₂ M)
  obtain ⟨f, hf, hfe⟩ := exp_logL_entire_of_no_invariants h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekindZeta_intermediate_eq_exp (M := M) (K₁ ⊔ K₂) hs, dedekindZeta_intermediate_eq_exp (M := M) (K₁ ⊓ K₂) hs,
    dedekindZeta_intermediate_eq_exp (M := M) K₁ hs, dedekindZeta_intermediate_eq_exp (M := M) K₂ hs, embedded_fixing_sup, embedded_fixing_inf,
    ← hfe s hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : representationTrace ρ = fun g =>
      (inducedFunction2 (embeddedFixingSubgroup K₁ M ⊓ embeddedFixingSubgroup K₂ M) (fun _ => 1) g +
        inducedFunction2 (embeddedFixingSubgroup K₁ M ⊔ embeddedFixingSubgroup K₂ M) (fun _ => 1) g) -
      (inducedFunction2 (embeddedFixingSubgroup K₁ M) (fun _ => 1) g + inducedFunction2 (embeddedFixingSubgroup K₂ M) (fun _ => 1) g) :=
    funext fun g => hχ g
  rw [hc, logL_sub _ _ hs, logL_add _ _ hs, logL_add _ _ hs]
  ring

end ZetaTheory.ZetaQuotients
