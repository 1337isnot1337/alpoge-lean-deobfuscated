/- Reading edition
Combines lattice-expression evaluation, constraint bound preservation and a cubic growth
estimate to build weighted point systems and establish the main asymptotic dimension
statement for seven-slot Witt families.
-/

module

public import P.CoordinateModels.S.SpreadPredicateForFramesPart2
public import P.CoordinateModels.S.SevenSlotWittConstraintDimensionsPart2
public import P.CoordinateModels.P.PairedLatticeExpressionComparison
public import P.CoordinateModels.T.TranslationUnitProductExpansion
public import P.CoordinateModels.S.SevenSlotReindexedInterpretation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open AuxiliaryEstimate

private theorem everyAtom_map {α β : Type} {q : β → Prop} {f : α → β} {x : LatticeExpression α}
    (h : x.everyAtom fun a => q (f a)) :
    (x.map f).everyAtom q :=
  LatticeExpression.everyAtom.compose_sum (q := fun a => q (f a)) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem withinBounds_map {V V' : Type} (f : V → V') {a : Constraint V} (h : a.withinBounds) : (a.map f).withinBounds := by
  cases a <;> exact h
private theorem exists_cubic_dominant {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨|ρ| + |a| + 3, fun σ hσ => ?_⟩
  have h3 : 3 ≤ σ := by linarith [abs_nonneg ρ, abs_nonneg a]
  have sq := mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ σ)
  have hSigmaSqLeCube : σ * σ ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith [le_abs_self ρ, le_abs_self a]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}
  {ζ : GrowthScaleModels.PrimePowerCombination W n} {σ : ℝ}
  {E : IsPlaneNorm n → PrimeCoordinates.SampleDomain → ZMod (p ^ n)}
  (d : GaussianFiltrationData ζ (σ ^ 2) (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (reindexSevenSlotFrame E)) {P : AuxiliaryEstimateParameters}

private theorem exists_depth_and_approximation (ok : P.withinBounds (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (σ ^ 2))
    (hCut3 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : AsympMonotone d.interp P D),
      Nonempty (WittLiftWithBasis p (dep := CoordinateModels.WittPolynomials.sevenSlotDepth n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_eventual_translation_data hp
  obtain ⟨D, hD, hw⟩ := ((eventually_nonempty_geometric_lift d.interp ok c).and hc).exists
  obtain ⟨m⟩ := hD hw
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.hundred_le_lam]) ok.ε_pos.le
  have hN : 0 < P.N := pos_of_mul_pos_right (by rw [← ok.delta_eq_eps_mul_N]; exact hΔ) ok.ε_pos.le
  exact ⟨D, m, nonempty_witt_lift_of_degree_cutoff m.a.rep (fun I β hI => m.cut2 hCut3 I β hI) (by linarith [ok.five_mul_N_le_R])⟩
variable (ok : P.withinBounds (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (σ ^ 2)) (hCut3 : P.R + P.Δ + 3 ≤ p)
  {D : ℕ} {m : AsympMonotone d.interp P D}
  (h : WittLiftWithBasis p (dep := CoordinateModels.WittPolynomials.sevenSlotDepth n) m.a.T D P.N)
abbrev AuxiliaryEstimate.toWeightedSystem : AffineWeightedSystem (CoordinateModels.WittPolynomials.sevenSlotDepth n) :=
  ⟨p, W.M, σ ^ 2, d.interp, P, ok, D, m, hCut3, h⟩

private theorem pair2 (hn : 0 < n) {s : InfiniteDepthScaling} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
    (hΔ : P.Δ = s.ε * P.N)
    (a : Constraint (CoordinateFamily (ZMod (p ^ n)))) (ha : a.withinBounds) :
    (toWeightedSystem d ok hCut3 h).Pair ((s.S n a).eval (stageSubspace ζ E σ)) (constraintSpace p (PrimeCoordinates.PrimeFieldClosure p) n P.N a) := by
  cases a with
  | t z T θ =>
    obtain ⟨hT, -⟩ := ha
    exact Or.inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, sevenSlot_coords_nonempty hn hT,
      eval_shift_constraint d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨h1, ⟨l, hl⟩, -⟩ := ha
    obtain ⟨β, rfl⟩ := exists_coord_index_of_slot hn l
    exact Or.inr ⟨ω, γ * P.N, h1, ⟨β, hl⟩, eval_weight_constraint d hA hN hΔ ω γ, rfl⟩
end Prime

theorem heights_statement_holds : ApproximatesDistance frameSpreadPredicate normalizedConstraintDimension := by
  intro n V 𝒲 η hn hFamily hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := uniform_rel_eval_approx (WittPolynomials.sevenSlotDepth n)
  obtain ⟨K, hK, hAtomCountSumLeK⟩ : ∃ K : ℝ, 0 ≤ C * K ∧ ∀ q ∈ 𝒲, (atomCount q.1 : ℝ) + atomCount q.2 ≤ K :=
    ⟨Nat.cast (𝒲.map fun q => atomCount q.1 + atomCount q.2).sum, mul_nonneg hC (Nat.cast_nonneg _),
      fun q hq => by
        rw [← Nat.cast_add, Nat.cast_le]
        exact List.le_sum_of_mem (List.mem_map_of_mem hq)⟩
  set b : ℝ := Nat.cast (Fintype.card (WittPolynomials.CoordIndex (WittPolynomials.sevenSlotDepth n)))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * K + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith)))
  have hε₁ : 100 * (b + 1) * ε ≤ 1 :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : ε * (C * K + 1) ≤ η :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, ρ, v₀, σ₀, hA, hv₀, hSigmaSpec⟩ := exists_scaled_parameters (coordLevel (WittPolynomials.sevenSlotDepth n)) hε hε₁
  obtain ⟨σ₁, hSigmaThreshold⟩ := exists_cubic_dominant (ρ := ρ) (a := ε * (ε / A))
  let s : InfiniteDepthScaling := ⟨A, ε, hA, hε⟩
  refine ⟨s, v₀ / 2, max σ₀ σ₁, half_pos hv₀, ?_⟩
  intro p _ _ W ζ σ E y hX hU hσ hp3
  obtain ⟨P, hPSpec, hPN, hPR, hPε, ok, hv2⟩ := hSigmaSpec σ ((le_max_left _ _).trans hσ)
  have hl := hSigmaThreshold σ ((le_max_right _ _).trans hσ)
  have hN : P.N = s.N * σ := hPN
  have hΔ : P.Δ = s.ε * P.N := by rw [ok.delta_eq_eps_mul_N, hPε]
  have hCut3 : P.R + P.Δ + 3 ≤ p := by
    have e : ε * (ε / A * σ) = ε * (ε / A) * σ := by ring
    rw [ok.delta_eq_eps_mul_N, hPR, hPε, hPN, e]
    linarith [hl.1]
  have hp2 : p ≠ 2 := by
    have : (2 : ℝ) < p := hl.2.trans_le hp3
    rintro rfl
    norm_num at this
  have hX' : IsAdmissibleZeta ζ (σ ^ 2) := hX
  have d : GaussianFiltrationData ζ (σ ^ 2) (coordLevel (WittPolynomials.sevenSlotDepth n)) (reindexSevenSlotFrame E) :=
    ⟨hX', sevenSlot_level_lt hn, nondegenerate_reindexSevenSlotFrame hU, (hX'.blocks _ _ (sevenSlot_level_lt hn) (nondegenerate_reindexSevenSlotFrame hU)).some⟩
  obtain ⟨D, m, ⟨hd⟩⟩ := exists_depth_and_approximation d ok hCut3 hp2
  let S := toWeightedSystem d ok hCut3 hd
  have hRelEqRelativeMass : ValuedLattice.rel ((s.M n).eval (stageSubspace ζ E σ)) ((s.CoordPolynomial n).eval (stageSubspace ζ E σ)) = S.X.relativeMass S.P := by
    rw [eval_M_eq_geometric_M (s := s) d hPSpec, eval_lower_eq_geometric_lower d hPSpec hN hΔ] <;> rfl
  have hHalfVLeRelativeMass : v₀ / 2 ≤ S.X.relativeMass S.P := by
    have h := (abs_le.1 S.relativeMass_simplex_error).1
    have hv' : v₀ ≤ S.P.r * volume.real (simplex _ S.P.N) := hv2
    rw [show S.P.ε = ε from hPε] at h
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 10 * b * ε ≤ 1 / 2) (hv₀.le.trans hv')]
  have hW : ∀ x : LatticeExpression (Constraint V), x.everyAtom Constraint.withinBounds → (x.map (Constraint.map y)).everyAtom fun a =>
      S.Pair ((s.S n a).eval (stageSubspace ζ E σ)) (constraintSpace p (PrimeCoordinates.PrimeFieldClosure p) n P.N a) :=
    fun x hx => everyAtom_map (hx.mono fun a ha =>
      pair2 (s := s) d ok hCut3 hd hn hPSpec hN hΔ _ (withinBounds_map y ha))
  dsimp only
  rw [hRelEqRelativeMass, ← hN]
  refine ⟨hHalfVLeRelativeMass, fun q hq => ?_⟩
  have hw := hAtomCountSumLeK q hq
  rw [← atomCount_map (Constraint.map y) q.1, ← atomCount_map (Constraint.map y) q.2] at hw
  rw [LatticeExpression.eval_compose, LatticeExpression.eval_compose]
  refine (H S (hPε.trans_le (min_le_left _ _)) _ _ _ _ _ (hW _ (hFamily q hq).1)
    (hW _ (hFamily q hq).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [show S.P.ε = ε from hPε]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hε.le]
end AuxiliaryTheory.CoordinateModels
