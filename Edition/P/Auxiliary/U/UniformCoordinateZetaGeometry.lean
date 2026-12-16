/- Reading edition
Computes Gram pairings and norms for uniform coordinate filtrations, proves invariance
under independent shifts after adjoining a step, and bounds distance using entropy.
-/

module

public import P.Auxiliary.U.UniformCoordinatesAndEntropy
import P.PrimeCoordinates.S.SignedDigitSplittingAndCancellation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.UniformCoordinates
open MetricCone PrimeCoordinates

section Weights
variable {n : ℕ} {σ : Type}
def effective_height_results (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem top_succ_apply (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem block_top_add (s t : σ → ℝ≥0) : effective_height_results n (s + t) = effective_height_results n s + effective_height_results n t := by
  funext q
  simp only [effective_height_results, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_top_one_le_one : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [top_succ_apply]
theorem mass_top_one (κ : ℝ) : weightedLevelMass n κ (top n 1) = n * κ := by
  cases n <;> simp [weightedLevelMass, top_succ_apply, apply_ite NNReal.toReal]
theorem block_min_gram_top_weights [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (effective_height_results n s x : ℝ) * blockMinGram σ n κ x y * effective_height_results n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, effective_height_results, top_succ_apply, apply_ite NNReal.toReal, blockMinGram, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : PrimePowerCombination W n) (E : SampleDomain → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem shiftedStep_generated_fixed (c : ℝ≥0) {Δ : Type} {Z : SampleDomain → Δ} (h : Loc Z) : IsGeneratedFixed W Z (scaledRvFiltration W c Z) :=
  ⟨(approx_closure_step_properties _).smul_step_of_ne_zero c fun t => FiniteRankModel.generated_mem_closure (.gen ⟨_, t, partitionPath_isAdapted h, rfl⟩),
    fun g hg => by rw [smul_rvFiltration W g c h, hg]⟩
omit [NeZero p] in
theorem zero_generated_fixed {Δ : Type} (Z : SampleDomain → Δ) : IsGeneratedFixed W Z 0 := ⟨(approx_closure_step_properties _).zero_step, fun g _ => action_zero g⟩

variable (h : PrimePowerCombinationLaws ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
include hE
theorem zeta_zero : ζ E 0 = 0 := by
  rw [← MetricCone.zero_smul2 (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem gram_zeta_top_weights (s t : σ → ℝ≥0) :
    MetricCone.pairing2 (ζ E (effective_height_results n s)) (ζ E (effective_height_results n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, block_min_gram_top_weights]
theorem gram_combination_add_right (a b c : σ × Fin n → ℝ≥0) :
    MetricCone.pairing2 (ζ E a) (ζ E (b + c)) = MetricCone.pairing2 (ζ E a) (ζ E b) + MetricCone.pairing2 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem zeta_single_top_weight (α : σ) : ζ E (effective_height_results n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [effective_height_results, top, this]

variable {Δ : Type} {Z : SampleDomain → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem gram_add_generated_fixed (hy : IsGeneratedFixed W Z y) (hy' : IsGeneratedFixed W Z y') (a b : σ × Fin n → ℝ≥0) :
    MetricCone.pairing2 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = MetricCone.pairing2 (ζ E a) (ζ E b) + MetricCone.pairing2 y y' := by
  have norm : ∀ a {y}, IsGeneratedFixed W Z y → MetricCone.norm2 (ζ E a ⊞₂ y) ^ 2 = MetricCone.norm2 (ζ E a) ^ 2 + MetricCone.norm2 y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (zero_generated_fixed Z)
    rwa [zeta_zero h hE, box_zero] at this
  rw [MetricCone.pairing2, MetricCone.pairing2, MetricCone.pairing2, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem add_zeta_generated_fixed (hy : IsGeneratedFixed W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => gram_add_generated_fixed h hE hi hy hy a
  have right := fun a b => gram_add_generated_fixed h hE hi hy (zero_generated_fixed Z) a b
  simp only [box_zero, inner_zero_right2, add_zero] at right
  have add := gram_combination_add_right h hE (a + b) a b
  have sq : MetricCone.norm2 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = MetricCone.norm2 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [normOf_box_sq, ← inner_self, ← inner_self (_ ⊞₂ y), left, left, right, inner_self (ζ E (a + b)), h.add E a b hE,
      normOf_box_sq, inner_self]
    ring
  refine (eq_add_of_norm_le ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← inner_self, left, left, right, add]
  ring
end Family

section One
variable {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
include hE
theorem norm_from_zero_zeta_sq : MetricCone.norm2 (zeta ζ E) ^ 2 = n * κ := by
  simpa [inner_self] using! gram_zeta_top_weights h (E := fun _ : Unit => E) (uniform_unit hE) 1 1
theorem norm_zeta_eq_sqrt : MetricCone.norm2 (zeta ζ E) = √(n * κ) := by
  rw [← norm_from_zero_zeta_sq h hE, Real.sqrt_sq (normOf_nonneg _)]
theorem smul_zeta_eq_zeta_rename (g : finiteRenamingGroup) : g • zeta ζ E = zeta ζ (rename2 g E) := h.hEquivariant _ _ g (uniform_unit hE)
theorem zeta_generated_fixed_of_determined {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : determinedBy E Z) : IsGeneratedFixed W Z (zeta ζ E) :=
  ⟨h.combination_mem _ _ (uniform_unit hE), Invariant2.mono (fun g hg => by rw [smul_zeta_eq_zeta_rename h hE, hg]) hDataZ⟩
theorem zeta_add_independent_shift {Δ : Type} {Z : SampleDomain → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ scaledRvFiltration W l Z = zeta ζ E ⊞₂ scaledRvFiltration W l Z := h.independent_shift E Z f _ hE hi sum_top_one_le_one
theorem dist_zeta_le_entropy {E' : SampleDomain → ZMod (p ^ n)} (hRenamed : Uniform2 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hRenamed).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast sum_top_one_le_one
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem gram_zeta_pair_step {Δ : Type} {Z : SampleDomain → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    MetricCone.pairing2 (zeta ζ E) (scaledRvFiltration W c (pair2 E Z)) = c * (n * κ₁) := by
  have := h.pairing_indep E Z (fun q => top n 1 q.2) hE hi
  rw [scaledRvFiltration, one_smul, mass_top_one] at this
  rw [scaledRvFiltration, inner_smul_right2, ← this]
  rfl
end One

section Two
theorem zeta_pair_sum {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (effective_height_results n 1) := by
  rw [← zeta_single_top_weight h hE, ← zeta_single_top_weight h hE, ← h.add E _ _ hE, ← block_top_add]
  congr 2
  funext α
  fin_cases α <;> simp
theorem zeta_sum_shear {A B : SampleDomain → ZMod (p ^ n)} (hu : Uniform2 (pair2 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : Uniform2 fun ω α => ![A, B] α ω := uniform_fin_two_iff_pair.2 hu
  have h₂ : Uniform2 fun ω α => ![fun ω => A ω + B ω, B] α ω := uniform_fin_two_iff_pair.2 (uniform_pair_add_left hu)
  refine (zeta_pair_sum h h₂).trans (Eq.trans ?_ (zeta_pair_sum h h₁).symm)
  rw [← h.invariant_under_unit_shear ![A, B] (effective_height_results n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end AuxiliaryTheory.GrowthScaleModels.UniformCoordinates
