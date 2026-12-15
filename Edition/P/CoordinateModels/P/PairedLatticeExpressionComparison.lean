/- Reading edition
Defines admissible pairs of subobjects and dual submodules, and combines lattice
homomorphism properties with dimension gain estimates to bound relative values of lattice
expressions uniformly for small ε.
-/

module

public import P.CoordinateModels.L.LatticeExpressionErrorPropagation
public import P.CoordinateModels.A.AffineWeightedPartnerSliceBounds
public import P.CoordinateModels.E.ExistenceOfGeneralPositionIndex
public import P.CoordinateModels.S.SevenSlotWittConstraintDimensionsPart2
import P.CoordinateModels.W.WeightedRegionComparison

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def AffineWeightedSystem.Pair (S : AffineWeightedSystem dep) (Z : S.Ω.Sub Unit)
    (b : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (four_point_height_bound dep T).Nonempty ∧ Z = S.translatedThresholdSub z T θ ∧ b = S.translatedWeightAnnihilator z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WittPolynomials.CoordIndex dep, 1 / 2 ≤ ω β.1.1) ∧
    Z = S.weightedThresholdSub ω γ ∧ b = S.lowerWeightAnnihilator ω γ
private theorem eval_map_of_sup_inf {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'}
    (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b) (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L)
    (x : LatticeExpression α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x <;> simp [LatticeExpression.eval, *]

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ)
  (b b' : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))
private theorem partner_sup : S.partner t (b ⊔ b') = S.partner t b ⊔ S.partner t b' := by
  simp only [partner, Submodule.map_sup, vectorTimesRow_sup]
private theorem partner_inf : S.partner t (b ⊓ b') = S.partner t b ⊓ S.partner t b' := by
  simp only [partner, Submodule.map_inf _ S.h.bas.equivFun.injective, vectorTimesRow_inf]
private theorem card_bounded_indices_pos : 0 < Fintype.card (LayeredIndex S.p dep S.P.N) := by
  have := S.ok.hundred_le_lam
  rw [S.ok.delta_eq_eps_mul_N] at this
  refine Fintype.card_pos_iff.2 ⟨⟨0, ?_⟩⟩
  simp only [WittPolynomials.dualIndexWeight, map_zero]
  nlinarith [mul_pos S.ok.ε_pos S.ok.ε_pos]
private theorem dimensionGain_bounds : 0 ≤ dimensionGain b b' ∧ dimensionGain b b' ≤ Fintype.card (LayeredIndex S.p dep S.P.N) := by
  haveI := Module.Finite.of_basis S.h.bas
  have h₁ : (Module.finrank (PrimeFieldClosure2 S.p) b' : ℝ) ≤ Module.finrank (PrimeFieldClosure2 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have h₂ : (Module.finrank (PrimeFieldClosure2 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (LayeredIndex S.p dep S.P.N) := by
    rw [← Module.finrank_eq_card_basis S.h.bas]; exact Nat.cast_le.2 (Submodule.finrank_le _)
  exact ⟨sub_nonneg.2 h₁, by
    unfold dimensionGain; linarith [(Module.finrank (PrimeFieldClosure2 S.p) b').cast_nonneg (α := ℝ)]⟩
private theorem dimensionGain_scaled_error_le {e : ℝ}
    (total : |Fintype.card (LayeredIndex S.p dep S.P.N) * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P| ≤ e) :
    |dimensionGain b b' * size2 (S.leadingCoefficientSpace t) -
      S.X.relativeMass S.P * (dimensionGain b b' /
        Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))| ≤ e := by
  obtain ⟨h₀, h₁⟩ := dimensionGain_bounds S b b'
  have hn : (0 : ℝ) < Fintype.card (LayeredIndex S.p dep S.P.N) := by exact_mod_cast card_bounded_indices_pos S
  rw [Module.finrank_eq_card_basis S.h.bas]
  have : dimensionGain b b' * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P * (dimensionGain b b' / Fintype.card (LayeredIndex S.p dep S.P.N)) =
      dimensionGain b b' / Fintype.card (LayeredIndex S.p dep S.P.N) *
        (Fintype.card (LayeredIndex S.p dep S.P.N) * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P) := by
    field_simp
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h₀ hn.le)]
  exact (mul_le_mul (div_le_one_of_le₀ h₁ hn.le) total (abs_nonneg _) zero_le_one).trans
    (one_mul e).le
end AffineWeightedSystem

theorem AffineWeightedSystem.rel_eval_partner (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ) {α : Type}
    (b : α → Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) (x y : LatticeExpression α) :
    ValuedLattice.rel (x.eval fun a => S.partner t (b a)) (y.eval fun a => S.partner t (b a)) =
      dimensionGain (x.eval b) (y.eval b) * size2 (S.leadingCoefficientSpace t) := by
  rw [eval_map_of_sup_inf (AffineWeightedSystem.partner_sup S t) (AffineWeightedSystem.partner_inf S t), eval_map_of_sup_inf (AffineWeightedSystem.partner_sup S t) (AffineWeightedSystem.partner_inf S t),
    ValuedLattice.rel_eq_val_sup_sub, ← AffineWeightedSystem.partner_sup]
  show size2 _ - size2 _ = _
  rw [WeightedRegionComparison.dim_tensor_eq_finrank_mul S t, WeightedRegionComparison.dim_tensor_eq_finrank_mul S t, dimensionGain, sub_mul]

private theorem UniformForSmallEpsilon.and3 {Q Q' : AffineWeightedSystem dep → ℝ → Prop} (h : UniformForSmallEpsilon dep Q) (h' : UniformForSmallEpsilon dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    UniformForSmallEpsilon dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε, hC, hε, q⟩ := h
  obtain ⟨C', ε', -, hε', q'⟩ := h'
  exact ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left _ _) (q S (hS.trans (min_le_left _ _))),
      mono' S _ _ (le_max_right _ _) (q' S (hS.trans (min_le_right _ _)))⟩⟩

private theorem AffineWeightedSystem.scaled_error_mono (S : AffineWeightedSystem dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.relativeMass S.P ≤ C' * S.P.ε * S.X.relativeMass S.P := by
  gcongr
  exacts [S.relativeMass_pos.le, S.ok.ε_pos.le]

private theorem uniform_pair_bounds (dep : ι → ℕ) (C₀ : ℝ) :
    UniformForSmallEpsilon dep fun S C => ∀ t, S.GeneralPosition2 t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.CoordPolynomial S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ValuedLattice.dist2 (S.blockRelationSpace t Z) (S.partner t b) ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, ε, hC, hε, q⟩ := (uniform_shift_partner_dist dep C₀).and3 (uniform_weight_partner_dist dep C₀)
    (fun S _ _ h q t g z T θ n => (q t g z T θ n).trans (S.scaled_error_mono h))
    (fun S _ _ h q t g ω γ h₁ h₂ => (q t g ω γ h₁ h₂).trans (S.scaled_error_mono h))
  refine ⟨C, ε, hC, hε, fun S hS t g Z b hP => ?_⟩
  rcases hP with ⟨z, T, θ, n, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  exacts [⟨⟨le_sup_right, sup_le inf_le_left S.exceptional_le_main⟩, (q S hS).1 t g z T θ n⟩,
    ⟨⟨le_sup_right, sup_le inf_le_left S.exceptional_le_main⟩, (q S hS).2 t g ω γ h₁ h₂⟩]

theorem uniform_rel_eval_approx (dep : ι → ℕ) :
    UniformForSmallEpsilon dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : LatticeExpression α),
    (x.everyAtom fun a => S.Pair (Z a) (b a)) → (y.everyAtom fun a => S.Pair (Z a) (b a)) →
    |ValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.relativeMass S.P * (dimensionGain (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))| ≤
        C * (atomCount x + atomCount y) * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := exists_restricted_action dep
  obtain ⟨C₁, ε₁, hC₁, hε₁, hBound⟩ := uniform_pair_bounds dep C₀
  obtain ⟨C₂, ε₂, -, hε₂, blockRelationSpace⟩ := uniform_slice_dim_error dep C₀
  obtain ⟨C₃, ε₃, -, hEps, tot⟩ := total_layout_size_le dep C₀
  refine ⟨6 * max C₁ (max C₂ C₃), min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min hε₂ hEps)), fun S hS α Z b x y hx hy => ?_⟩
  simp only [le_min_iff] at hS
  obtain ⟨s₀, s₁, s₂, s₃⟩ := hS
  obtain ⟨t, ht⟩ := gen S s₀
  have k₁ := S.scaled_error_mono (le_max_left C₁ (max C₂ C₃))
  have k₂ := S.scaled_error_mono ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have k₃ := S.scaled_error_mono ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  have pair : ∀ a, S.Pair (Z a) (b a) → _ := fun a h =>
    (hBound S s₁ t ht (Z a) (b a) h).imp_right fun d => d.trans k₁
  have rel := abs_rel_eval_sub_le (O := S.X.CoordPolynomial S.P) (M := S.X.M S.P) (c := size2 (S.X.CoordPolynomial S.P))
    (fun A _ h => S.slice_inf t A h) (fun A h₁ h₂ => (blockRelationSpace S s₂ t ht A h₁ h₂).trans k₂)
    (hx.mono pair) (hy.mono pair)
  rw [AffineWeightedSystem.rel_eval_partner] at rel
  have tt := (tot S s₃ t ht).trans k₃
  have hEval := AffineWeightedSystem.dimensionGain_scaled_error_le S t (x.eval b) (y.eval b) tt
  have hw : (1 : ℝ) ≤ atomCount x + atomCount y := by exact_mod_cast (one_le_atomCount x).trans (Nat.le_add_right _ _)
  have := abs_sub_le (ValuedLattice.rel (x.eval Z) (y.eval Z)) (dimensionGain (x.eval b) (y.eval b) * size2 (S.leadingCoefficientSpace t))
    (S.X.relativeMass S.P * (dimensionGain (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)))
  nlinarith [mul_nonneg (sub_nonneg.2 hw) ((abs_nonneg _).trans tt)]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
