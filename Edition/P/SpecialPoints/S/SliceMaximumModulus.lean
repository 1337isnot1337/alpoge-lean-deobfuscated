/- Reading edition
Provides coordinate-update lemmas on punctured polydiscs and applies one-variable maximum
modulus on each slice to transfer boundary bounds inward for monomially weighted analytic
functions.
-/

import P.SpecialPoints.A.AnalyticChartAndGrowthStatements
import P.SpecialPoints.P.PuncturedDiscAnalyticBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticUnitComparison
open MvPolynomial Complex Metric Filter Topology Function Set
variable {a R : ℕ} {f : V a → ℂ} {x : ℂ} {B ρ : ℝ} {y : V a} {j : Fin a}

theorem update_mem_punctured_polydisc (m : y ∈ isChartPlace ρ a) (j : Fin a) (h : x ≠ 0 ∧ ‖x‖ < ρ) : update y j x ∈ isChartPlace ρ a :=
  (forall_update_iff y fun _ t => t ≠ 0 ∧ ‖t‖ < ρ).2 ⟨h, fun i _ => m i⟩
theorem effective_etale_lifting_of_growth (d : DifferentiableOn ℂ f (isChartPlace ρ a)) (m : y ∈ isChartPlace ρ a) (j : Fin a) {s : Set ℂ} (h : s ⊆ ball 0 ρ) :
    DifferentiableOn ℂ (fun t => f (update y j t)) (s \ {0}) :=
  d.comp (fun t _ => (hasFDerivAt_update y t).differentiableAt.differentiableWithinAt) fun _ i => update_mem_punctured_polydisc m j ⟨i.2, mem_ball_zero_iff.1 (h i.1)⟩
theorem exists_lipschitz_bound : lipschitzOnPolydisc := fun a f B d h x m y m' => by
  have s : ∀ S : Finset (Fin a), S.piecewise x y ∈ isChartPlace 3 a := fun S i => by
    by_cases c : i ∈ S <;> simp [c, (m i).1, (m' i).1] <;> linarith [(m i).2, (m' i).2]
  suffices ∀ S : Finset (Fin a), ‖f (S.piecewise x y) - f y‖ ≤ S.card * B * ‖x - y‖ by simpa using this Finset.univ
  refine Finset.induction (by simp) fun j S n ih => ?_
  have := lipschitz_on_punctured_disk (effective_etale_lifting_of_growth d.differentiableOn (s S) j subset_rfl) (fun t i => h _ (update_mem_punctured_polydisc (s S) j ⟨i.2, mem_ball_zero_iff.1 i.1⟩)) (m j) (m' j)
  rw [← Finset.piecewise_insert, update_eq_self_iff.2 (S.piecewise_eq_of_notMem _ _ n).symm] at this
  rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_comm, add_mul, add_mul, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (this.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j)
    ((norm_nonneg _).trans (h _ (s S))))) ih)

instance : PreconnectedSpace (isChartPlace 900 a) := Subtype.preconnectedSpace (by
  convert isPreconnected_univ_pi fun _ : Fin a => (convex_halfSpace_re_lt (Real.log 900)).isPreconnected.image exp continuous_exp.continuousOn
  refine Set.ext fun y => .trans (forall_congr' fun j => ⟨fun m => ⟨log (y j), ?_, exp_log m.1⟩, fun ⟨z, m, e⟩ =>
    e ▸ ⟨exp_ne_zero z, norm_exp z ▸ (Real.lt_log_iff_exp_lt (by norm_num)).1 m⟩⟩) mem_univ_pi.symm
  exact (log_re _).trans_lt (Real.log_lt_log (norm_pos_iff.2 m.1) m.2))
theorem prod_update {M : Type} [CommMonoid M] (φ : Fin a → ℂ → M) (y : V a) (j : Fin a) (t : ℂ) :
    ∏ i, φ i (update y j t i) = φ j t * ∏ i ∈ {j}ᶜ, φ i (y i) := by
  rw [Fintype.prod_eq_mul_prod_compl j, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun i c => by rw [update_of_ne (by simpa using c)])
theorem norm_bound_slice_of_boundary (d : DifferentiableOn ℂ f (isChartPlace 900 a)) (m : y ∈ isChartPlace 900 a) {k : ℤ} (b : BoundedOnPuncturedDisc fun t => f (update y j t) * t ^ k) (c : ℂ)
    (h : ∀ t ∈ D, ‖t‖ = 850 → ‖c * (f (update y j t) * t ^ k)‖ ≤ B) (i : x ∈ D) : ‖c * (f (update y j x) * x ^ k)‖ ≤ B :=
  BoundedOnPuncturedDisc.norm_le_of_boundary_bound (g := fun t => c * (f (update y j t) * t ^ k)) (b.const_mul_congr c fun _ _ => rfl) (.const_mul ((effective_etale_lifting_of_growth d m j hbStep).mul (hDist7 k)) c) h i
theorem bounded_of_prod_mul_bound {g : ℂ → ℂ} (m : y ∈ isChartPlace 900 a) (h : ∀ t ∈ D, ‖(∏ i ∈ {j}ᶜ, y i ^ R) * g t‖ ≤ B) : BoundedOnPuncturedDisc g :=
  BoundedOnPuncturedDisc.const_mul_congr (g := fun t => (∏ i ∈ {j}ᶜ, y i ^ R) * g t) ⟨B, h⟩ (∏ i ∈ {j}ᶜ, y i ^ R)⁻¹ fun _ _ =>
    (inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (m i).1) _).symm
theorem change_support_weight_bound (h : ∀ y ∈ isChartPlace 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ B) (m : y ∈ isChartPlace 900 a) (j : Fin a) (i : x ∈ D) :
    ‖(∏ i ∈ {j}ᶜ, y i ^ R) * (f (update y j x) * x ^ R)‖ ≤ B := by
  have := h _ (update_mem_punctured_polydisc m j (hFinMod i))
  rw [prod_update fun _ t => ‖t‖ ^ R] at this
  simp only [norm_mul, norm_prod, norm_pow]
  exact ((mul_comm _ _).trans (mul_assoc _ _ _)).trans_le this
end PureShimuraBounds2.HeightSizeComparisons.AnalyticUnitComparison
