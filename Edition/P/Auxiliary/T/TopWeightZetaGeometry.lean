/- Reading edition
Studies the zeta map on top-level weights, computing its Gram pairing and norm √(nκ),
proving additivity and orthogonality to generated fixed points, equivariance under
renaming and stability under independent shifts.
-/

module
public import P.Auxiliary.U.UniformCoordinateCouplingsPart2
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates
open MetricCone PrimeCoordinates

section Weights
variable {n : ℕ} {σ : Type}
def effective_height_results (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem top_succ_apply (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp only [top, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
theorem block_top_add (s t : σ → ℝ≥0) : effective_height_results n (s + t) = effective_height_results n s + effective_height_results n t := by
  funext q
  simp only [effective_height_results, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_top_one_le_one : ∑ j, top n 1 j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [top_succ_apply]
theorem mass_top_one (κ : ℝ) : mass2 n κ (top n 1) = n * κ := by
  cases n with
  | zero => simp [mass2]
  | succ n => simp [mass2, top_succ_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul]
theorem block_min_gram_top_weights [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (effective_height_results n s x : ℝ) * blockMinGram σ n κ x y * effective_height_results n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, effective_height_results, top_succ_apply, blockMinGram, apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_zero,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.val_last, min_self, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : PrimePowerCombination W n) (E : SampleDomain → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
private theorem mem_generated_of_mem {U : W.M.Sub Unit} (hU : U ∈ W.basicSubs) : U ∈ W.M.approxClosure W.basicSubs Unit :=
  fun _ hε => ⟨U, SubmoduleModel.Generated.gen hU, by rwa [ValuedLattice.valDist_self]⟩
omit [NeZero p] in
private theorem zero_isStepGenerated : IsGenerated W (0 : W.M.F) := fun t => by
  rw [Filtration2.zero_step]
  split_ifs
  · exact mem_generated_of_mem W.top_mem_basicSubs
  · exact mem_generated_of_mem W.bot_mem_basicSubs
omit [NeZero p] in
theorem shiftedStep_generated_fixed (c : ℝ≥0) {Δ : Type} {Z : SampleDomain → Δ} (h : Loc Z) : IsGeneratedFixed W Z (component2 W c Z) := by
  refine ⟨fun t => ?_, fun g hg => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      rw [component2, MetricCone.zero_smul']
      exact zero_isStepGenerated t
    · rw [component2, Filtration2.smul_step_of_ne_zero hc]
      exact mem_generated_of_mem ⟨_, _, partitionPath_isAdapted h, rfl⟩
  · rw [component2, smul_nnreal_comm, ← partitionValue, smul_partitionElement g h, hg]
omit [NeZero p] in
theorem zero_generated_fixed {Δ : Type} (Z : SampleDomain → Δ) : IsGeneratedFixed W Z 0 := ⟨zero_isStepGenerated, fun g _ => action_zero g⟩

variable (h : PrimePowerCombinationLaws ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
include hE
theorem zeta_zero : ζ E 0 = 0 := by
  calc ζ E 0 = ζ E ((0 : ℝ≥0) • 0) := by rw [_root_.smul_zero]
    _ = 0 := by rw [h.smul E 0 0 hE, MetricCone.zero_smul']
theorem gram_zeta_top_weights (s t : σ → ℝ≥0) :
    MetricCone.pairing2 (ζ E (effective_height_results n s)) (ζ E (effective_height_results n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by rw [h.gram E _ _ hE, block_min_gram_top_weights]
theorem gram_combination_add_right (a b c : σ × Fin n → ℝ≥0) :
    MetricCone.pairing2 (ζ E a) (ζ E (b + c)) = MetricCone.pairing2 (ζ E a) (ζ E b) + MetricCone.pairing2 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem zeta_single_top_weight (α : σ) : ζ E (effective_height_results n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩ _ hE]
  · show ζ (fun _ : Unit => E α) (fun q => top n ((Pi.single α (1 : ℝ≥0) : σ → ℝ≥0) α) q.2) = _
    rw [Pi.single_eq_same]
    rfl
  · rintro ⟨β, j⟩ hβ
    have hBetaNeAlpha : β ≠ α := fun e => hβ ⟨(), e.symm⟩
    simp [effective_height_results, top, hBetaNeAlpha]

variable {Δ : Type} {Z : SampleDomain → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
private theorem norm_sq_zeta_join_generated {u : W.M.F} (hu : IsGeneratedFixed W Z u) (c : σ × Fin n → ℝ≥0) :
    MetricCone.norm2 (ζ E c ⊞₂ u) ^ 2 = MetricCone.norm2 (ζ E c) ^ 2 + MetricCone.norm2 u ^ 2 := by
  have := h.prod E Z c 0 u 0 hE hi hu (zero_generated_fixed Z)
  rwa [zeta_zero h hE, MetricCone.box_zero] at this
theorem gram_add_generated_fixed (hy : IsGeneratedFixed W Z y) (hy' : IsGeneratedFixed W Z y') (a b : σ × Fin n → ℝ≥0) :
    MetricCone.pairing2 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = MetricCone.pairing2 (ζ E a) (ζ E b) + MetricCone.pairing2 y y' := by
  simp only [MetricCone.pairing2]
  rw [norm_sq_zeta_join_generated h hE hi hy, norm_sq_zeta_join_generated h hE hi hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem add_zeta_generated_fixed (hy : IsGeneratedFixed W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have h0 : IsGeneratedFixed W Z (0 : W.M.F) := zero_generated_fixed Z
  have self_inner_ne_zero : ∀ c c' (u u' : W.M.F), IsGeneratedFixed W Z u → IsGeneratedFixed W Z u' →
      MetricCone.pairing2 (ζ E c ⊞₂ u) (ζ E c' ⊞₂ u') = MetricCone.pairing2 (ζ E c) (ζ E c') + MetricCone.pairing2 u u' :=
    fun c c' u u' hu hu' => gram_add_generated_fixed h hE hi hu hu' c c'
  have hz := zeta_zero h hE
  have e₁ : MetricCone.pairing2 (ζ E a ⊞₂ y) (ζ E b) = MetricCone.pairing2 (ζ E a) (ζ E b) := by
    simpa [MetricCone.box_zero, MetricCone.inner_zero_right2] using self_inner_ne_zero a b y 0 hy h0
  have e₂ : MetricCone.pairing2 (ζ E (a + b)) (ζ E a ⊞₂ y) = MetricCone.pairing2 (ζ E (a + b)) (ζ E a) := by
    simpa [MetricCone.box_zero, MetricCone.gram_zero_left4] using self_inner_ne_zero (a + b) a 0 y h0 hy
  have e₃ : MetricCone.pairing2 y (ζ E a ⊞₂ y) = MetricCone.norm2 y ^ 2 := by
    simpa [hz, MetricCone.box_comm 0 y, MetricCone.box_zero, MetricCone.gram_zero_left4, MetricCone.inner_self]
      using self_inner_ne_zero 0 a y y hy hy
  have e₄ : MetricCone.pairing2 y (ζ E b) = 0 := by
    simpa [hz, MetricCone.box_comm 0 y, MetricCone.box_zero, MetricCone.gram_zero_left4, MetricCone.inner_zero_right2]
      using self_inner_ne_zero 0 b y 0 hy h0
  have hab := gram_combination_add_right h hE (a + b) a b
  have hsq : MetricCone.norm2 (ζ E (a + b)) ^ 2 = MetricCone.norm2 (ζ E a) ^ 2 + MetricCone.norm2 (ζ E b) ^ 2 +
      2 * MetricCone.pairing2 (ζ E a) (ζ E b) := by
    rw [← MetricCone.inner_self, ← MetricCone.inner_self, ← MetricCone.inner_self, gram_combination_add_right h hE, MetricCone.inner_comm (ζ E (a + b)),
      MetricCone.inner_comm (ζ E (a + b)), gram_combination_add_right h hE, gram_combination_add_right h hE, MetricCone.inner_comm (ζ E b) (ζ E a)]
    ring
  have hw : MetricCone.norm2 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = MetricCone.norm2 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [MetricCone.normOf_box_sq, norm_sq_zeta_join_generated h hE hi hy, norm_sq_zeta_join_generated h hE hi hy, e₁, hsq]
    ring
  apply MetricCone.eq_add_of_norm_le
  · exact ((pow_left_inj₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) two_ne_zero).1 hw).le
  · rw [norm_sq_zeta_join_generated h hE hi hy]
    have i₁ := MetricCone.inner_box_left_of_compatible (ζ E (a + b)) (ζ E a ⊞₂ y) (ζ E b)
    have i₂ := MetricCone.inner_box_left_of_compatible y (ζ E a ⊞₂ y) (ζ E b)
    rw [MetricCone.inner_comm (ζ E a ⊞₂ y ⊞₂ ζ E b), MetricCone.inner_comm (ζ E a ⊞₂ y ⊞₂ ζ E b)]
    rw [e₂, e₃, e₄, MetricCone.inner_self] at *
    linarith
end Family

section One
variable {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
include hE
theorem norm_from_zero_zeta_sq : MetricCone.norm2 (zeta ζ E) ^ 2 = n * κ := by
  rw [← MetricCone.inner_self, show zeta ζ E = ζ (fun _ : Unit => E) (effective_height_results n 1) from rfl,
    gram_zeta_top_weights h (nondegenerate_unit hE)]
  simp
theorem norm_zeta_eq_sqrt : MetricCone.norm2 (zeta ζ E) = √(n * κ) := by
  rw [← norm_from_zero_zeta_sq h hE, Real.sqrt_sq (MetricCone.normOf_nonneg _)]
theorem smul_zeta_eq_zeta_rename (g : finiteRenamingGroup) : g • zeta ζ E = zeta ζ (rename2 g E) := h.hEquivariant (fun _ : Unit => E) _ g (nondegenerate_unit hE)
theorem zeta_generated_fixed_of_determined {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : determinedBy E Z) : IsGeneratedFixed W Z (zeta ζ E) := by
  refine ⟨h.combination_mem (fun _ : Unit => E) _ (nondegenerate_unit hE), fun g hg => ?_⟩
  rw [smul_zeta_eq_zeta_rename h hE]
  congr 1
  funext ω
  exact hDataZ _ _ (congrFun hg ω)
theorem zeta_add_independent_shift {Δ : Type} {Z : SampleDomain → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ component2 W l Z = zeta ζ E ⊞₂ component2 W l Z := h.independent_shift E Z f _ hE hi sum_top_one_le_one
theorem dist_zeta_le_entropy {E' : SampleDomain → ZMod (p ^ n)} (hRenamed : Uniform2 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hRenamed).trans ?_
  gcongr
  calc _ ≤ (l : ℝ) * 1 := by
        gcongr
        exact_mod_cast sum_top_one_le_one
    _ = l := mul_one _
theorem gram_zeta_pair_step {Δ : Type} {Z : SampleDomain → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    MetricCone.pairing2 (zeta ζ E) (component2 W c (pair2 E Z)) = c * (n * κ₁) := by
  rw [show component2 W c (pair2 E Z) = c • component2 W 1 (pair2 E Z) by simp only [component2, one_smul],
    MetricCone.inner_smul_right2]
  rw [show zeta ζ E = ζ (fun _ : Unit => E) fun q => top n 1 q.2 from rfl, h.independentZeta E Z _ hE hi,
    mass_top_one]
end One

section Two
theorem zeta_pair_sum {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (effective_height_results n 1) := by
  have e : (1 : Fin 2 → ℝ≥0) = Pi.single 0 1 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [e, block_top_add, h.add E _ _ hE, zeta_single_top_weight h hE, zeta_single_top_weight h hE]
theorem zeta_sum_shear {A B : SampleDomain → ZMod (p ^ n)} (hu : Uniform2 (pair2 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have hAB : Uniform2 fun ω α => (![A, B] : Fin 2 → SampleDomain → ZMod (p ^ n)) α ω := nondegenerate_fin_two_iff_pair.2 hu
  have hSB : Uniform2 fun ω α => (![fun ω => A ω + B ω, B] : Fin 2 → SampleDomain → ZMod (p ^ n)) α ω :=
    nondegenerate_fin_two_iff_pair.2 (nondegenerate_pair_add_left hu)
  have hUpdateFirst : Function.update ![A, B] 0 (fun ω => 1 * (![A, B] : Fin 2 → SampleDomain → ZMod (p ^ n)) 0 ω +
      1 * (![A, B] : Fin 2 → SampleDomain → ZMod (p ^ n)) 1 ω) = ![fun ω => A ω + B ω, B] := by
    funext i
    fin_cases i <;> simp
  have := h.shearMatrix ![A, B] (effective_height_results n 1) 0 1 1 1 (by decide) isUnit_one hAB fun _ => le_rfl
  rw [hUpdateFirst] at this
  have l₁ := zeta_pair_sum h hSB
  have l₂ := zeta_pair_sum h hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂
  rw [l₁, l₂, this]
end Two

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates
