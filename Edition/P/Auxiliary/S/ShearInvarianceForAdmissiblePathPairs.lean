/- Reading edition
Proves uniform residue properties transfer through pair splittings and that valuations at
finite and infinite places are unchanged by the corresponding shears under admissible path
pair hypotheses.
-/

module
public import P.Auxiliary.V.ValuationInvarianceUnderPlaceShears

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.DepthStep2

open HeightModel

variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem independent_update_of_split (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) {L Y : IntegerProcess} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.UniformResiduesBelowDepth (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : CombinedHypotheses α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.budget (z δ)))) :
    R.UniformResiduesBelowDepth (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.budget (z δ)) γ q) α p) := by
  have hl : ∀ (δ : Unit ⊕ Unit ⊕ CombinedHypotheses α γ) i,
      Loc (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : CombinedHypotheses α γ => Z δ) δ i) := by
    rintro (_ | _ | δ) i
    exacts [hL i, hY i, hDataZ.1 δ i]
  have hc := h.comp hl (split hNonzero).symm.toEmbedding
  rwa [sum_elim_split_eq_update hNonzero L Y Z, sum_elim_split_eq_update hNonzero p q fun δ => R.budget (z δ)] at hc

theorem valuation_fin_transvect (hn : 0 < R.n) (h : (Place2.fin u).withinBounds R) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hP : R.AdmissiblePathPair (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CombinedHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + constantLift u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, hAtomCount2, -, hBudgetEq3⟩ := hP.budget_relations
  have hi : R.UniformPrimePowerResidues (Function.update (Function.update Z γ (Z γ)) α (Z α + constantLift u • Z γ)) := by
    have hs := hDataZ.prime_power_equidistribution.shearMatrix hDataZ.1 hNonzero (β := 1) (χ := constantLift u) (GrowthScale.exponential_bound_const 1)
      (Filter.Eventually.of_forall fun i => by simp)
    rw [one_smul] at hs
    rwa [Function.update_eq_self]
  have hu := independent_update_of_split hDataZ hNonzero ((hP.box_law_add_smul_right ()).1 ()) (hDataZ.1 γ) hP.mod_equidist_add_smul_right
  exact valuation_update_eq W hn h hP.depth hDataZ hNonzero (hP.hXEq8.mono fun i hi => hi.ge) hAtomCount2 hdt hw
    (hP.box_law_add_smul_right ()) hBudgetEq3 (hDataZ.coordinate2 γ) rfl rfl hi hu (by rw [Function.update_eq_self])

theorem valuation_inf_transvect (hn : 0 < R.n) (h : (Place2.inf u).withinBounds R) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hP : R.AdmissiblePathPair (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CombinedHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (constantLift u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, hAtomCount2, hBudgetEq3, -⟩ := hP.budget_relations
  have hL := hP.box_law_smul_left_add ()
  set F := Function.update (Function.update Z γ (Z α)) α (constantLift u • Z α + Z γ) with hFEq5
  have hswap : Z ∘ (Equiv.swap α γ).toEmbedding = Function.update (Function.update Z γ (Z α)) α (Z γ) := by
    funext δ
    by_cases hα : δ = α
    · subst hα; simp
    by_cases hγ : δ = γ
    · subst hγ; simp [Function.update_of_ne hNonzero.symm]
    · simp [Function.update_of_ne hα, Function.update_of_ne hγ, Equiv.swap_apply_of_ne_of_ne hα hγ]
  have hi : R.UniformPrimePowerResidues F := by
    have hc := hDataZ.prime_power_equidistribution.comp hDataZ.1 (Equiv.swap α γ).toEmbedding
    rw [hswap] at hc
    have hs := hc.shearMatrix (fun δ i => ?_) hNonzero (β := 1) (χ := constantLift u) (GrowthScale.exponential_bound_const 1)
      (Filter.Eventually.of_forall fun i => by simp)
    · rwa [Function.update_self, Function.update_of_ne hNonzero.symm, Function.update_self, one_smul, add_comm,
        Function.update_idem] at hs
    · by_cases hα : δ = α
      · subst hα; rw [Function.update_self]; exact hDataZ.1 γ i
      by_cases hγ : δ = γ
      · subst hγ; rw [Function.update_of_ne hα, Function.update_self]; exact hDataZ.1 α i
      · rw [Function.update_of_ne hα, Function.update_of_ne hγ]; exact hDataZ.1 δ i
  have hFs : ∀ δ, ∃ y, R.BoxLaw (F δ) y := by
    intro δ
    by_cases hα : δ = α
    · subst hα; exact ⟨_, by rw [hFEq5, Function.update_self]; exact hL⟩
    by_cases hγ : δ = γ
    · subst hγ; exact ⟨_, by rw [hFEq5, Function.update_of_ne hα, Function.update_self]; exact hDataZ.coordinate2 α⟩
    · exact ⟨_, by rw [hFEq5, Function.update_of_ne hα, Function.update_of_ne hγ]; exact hDataZ.coordinate2 δ⟩
  have e2 : (-constantLift u) • F γ + (1 : IntegerSequence) • F α = Z γ := by
    rw [hFEq5, Function.update_of_ne hNonzero.symm, Function.update_self, Function.update_self]
    funext i ω
    change -((u i : ℤ)) * Z α i ω + 1 * ((u i : ℤ) * Z α i ω + Z γ i ω) = Z γ i ω
    ring
  have hUpdateEq : Function.update F γ ((-constantLift u) • F γ + (1 : IntegerSequence) • F α) =
      Function.update Z α (constantLift u • Z α + Z γ) := by
    rw [e2, hFEq5, Function.update_comm hNonzero.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne hNonzero.symm _ _).symm
  have hK : W.K (Function.update Z α (constantLift u • Z α + Z γ)) w = W.K F w := by
    rw [← hUpdateEq]
    refine W.combination_update_elementary F γ α (-constantLift u) 1 w hNonzero.symm hFs hi h.2.1.neg2 (GrowthScale.exponential_bound_const 1)
      (h.1.mono fun i hi => ?_) ⟨z γ, by rw [e2]; exact hDataZ.coordinate2 γ⟩ fun l => (hw l).1
    have hi' : 2 ≤ u i := hi
    change -((u i : ℤ)) ≠ 0
    omega
  have hu := independent_update_of_split hDataZ hNonzero (hL.1 ()) (hDataZ.1 α) hP.mod_equidist_smul_left_add
  exact valuation_update_eq W hn h hP.depth hDataZ hNonzero (hP.hXEq8.mono fun i hi => hi.ge) hAtomCount2 hdt hw
    hL hBudgetEq3 (hDataZ.coordinate2 α) hAtomCount2 rfl hi hu hK

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.DepthStep2
