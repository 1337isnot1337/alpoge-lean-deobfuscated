/- Reading edition
Provides small helpers for tagged limits, namely a singleton embedding of the unit type,
scaling of the block Gram matrix, vanishing of the map at zero and a truncation distance
estimate.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLawsPart3

@[expose] public section

open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
open MetricCone

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem only_apply {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem gram_scale (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    blockMinGram σ n κ x y = blockMinGram σ n 1 x y * κ := by
  unfold blockMinGram
  by_cases hxy : x = y <;> simp [hxy]

theorem nondegenerate_unit {Γ : Type} [Fintype Γ] {E : Unit → SampleDomain → Γ} (h : Uniform2 fun ω α => E α ω) : Uniform2 (E ()) := by
  have h' := PrimeCoordinates.nondegenerate_family_iff.1 h
  exact h'.1 ()

theorem dist_truncate_le {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) (A : ℝ≥0) :
    dist x (x.truncate2 A) ≤ 2 * dist x y + dist y (y.truncate2 A) := by
  have hlip : dist (x.truncate2 A) (y.truncate2 A) ≤ dist x y := by
    simpa using (Filtration2.lipschitz_truncate A).dist_le_mul x y
  have t1 := dist_triangle x y (x.truncate2 A)
  have t2 := dist_triangle y (y.truncate2 A) (x.truncate2 A)
  rw [dist_comm (y.truncate2 A) (x.truncate2 A)] at t2
  linarith

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : PrimePowerCombinationLaws ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
  (hE : Uniform2 fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by
  have hs := h.smul E 0 0 hE
  rw [zero_smul] at hs
  rw [hs, MetricCone.zero_smul']

theorem zeta_single (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have hoff : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 := by
    intro r hr
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hr ⟨(), rfl⟩
  rw [h.sub E (only q.1) _ hE hoff]
  congr 1
  ext ⟨u, j⟩
  simp [Pi.single_apply, Prod.ext_iff]

theorem dist_truncate_zeta_le (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : MetricCone.norm2 (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).truncate2 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have htail := h.tail E a (A * t) hE
  have h4 : MetricCone.norm2 (ζ E a) ^ 4 ≤ (c * t) ^ 4 := pow_le_pow_left₀ (MetricCone.normOf_nonneg _) hc 4
  have hsq : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).truncate2 (A * t)) ≤ 2 * (c * t) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ((c * t) ^ 2)]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast at hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  nlinarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
