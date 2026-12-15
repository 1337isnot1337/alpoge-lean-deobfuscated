/- Reading edition
Shows that without a four-point violation every asymptotically monotone valuation
satisfies a quadrilateral inequality, and uses cut comparisons to compare weighted
distance sums along two edge families.
-/

module

public import P.Auxiliary.B.BasicPropertiesOfTensorValuations
import Q.Analytic.A.AsymptoticTensorRestrictionDecomposition

@[expose] public section


open Finset

namespace AuxiliaryTheory.ProductExpansion.FiniteConstruction

theorem four_point_condition {O : GrowthClass} (h : ¬ FourPointViolation O) {V : Type} {F : TensorValuation V} (hF : F.AsympMonotone O)
    (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hc
  exact h ⟨F.comap2 ![a, b, c, e], hF.comap2 _, by simpa using not_le.1 hc⟩

def weightedDistanceDifference {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V)
    (a : E → ℝ) (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sum_cut_indicator_eq_sum_filter {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop)
    [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem weighted_distance_le_of_cut_le {O : GrowthClass} (h : ¬ FourPointViolation O) {V E E' : Type} [Fintype V] [Fintype E]
    [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : TensorValuation V) (hF : F.AsympMonotone O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.false (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.false (en' e false)⟩
    simp
  have : Inhabited V := ⟨o⟩
  set G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2 with hG
  have key := TensorRestrictions.nonneg_of_cut_nonneg_min_transitive (weightedDistanceDifference en en' a a') (fun S => by
      simp only [weightedDistanceDifference, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_cut_indicator_eq_sum_filter, sum_cut_indicator_eq_sum_filter]
      exact sub_nonneg.2 (hc S)) _ G rfl
    (fun u v => by have := F.d_triangle u o v; rw [F.d_comm o v] at this; simp only [hG]; linarith)
    (fun u v => by simp only [hG, F.d_comm u v]; ring)
    (fun u v w => by
      rcases le_max_iff.1 (four_point_condition h hF u v w o) with h1 | h1
      · exact (min_le_left _ _).trans (by simp only [hG]; linarith)
      · exact (min_le_right _ _).trans (by simp only [hG]; linarith))
  have hd : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [hG, TensorValuation.d_self]
    ring
  rw [hd] at key
  simpa [weightedDistanceDifference, sub_nonneg] using key

end AuxiliaryTheory.ProductExpansion.FiniteConstruction
