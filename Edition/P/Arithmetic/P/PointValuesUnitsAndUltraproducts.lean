/- Reading edition
Characterizes equality under ultraproduct maps, develops arithmetic for values of rational
functions at points, and shows that local units persist under generalization.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace PointValuesAndUnits

theorem ultraproduct_eq_iff_eventually_eq {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : IsUltraproductMap 𝒰 ℓ) {w w' : ∀ k, L k} : ℓ w = ℓ w' ↔ ∀ᶠ k in 𝒰, w k = w' k := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem ultraproduct_ne_zero {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : IsUltraproductMap 𝒰 ℓ) {n : ℕ} {A : ∀ k, Fin n → L k} (hA : ∀ k, A k ≠ 0) : (fun i => ℓ fun k => A k i) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (h.2 _).1 (congrFun e i)).exists
  exact hA k (funext hk)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem hasValueAt_unique2 (h : HasValueAt q f a) (h' : HasValueAt q f b) : a = b := by
  obtain ⟨φ, f1, -⟩ := (copy_family_assembly.placeResidueProperties _ _ q).1
  exact ((f1 _ _).1 h).2.symm.trans ((f1 _ _).1 h').2

theorem ex (h : f ∈ localRing2 (pointImage q)) : ∃ a, HasValueAt q f a := by
  obtain ⟨φ, f1, -⟩ := (copy_family_assembly.placeResidueProperties _ _ q).1
  exact ⟨_, (f1 _ _).2 ⟨h, rfl⟩⟩

theorem mem_hom_iff_intertwines (h : HasValueAt q f a) : f ∈ localRing2 (pointImage q) := by
  obtain ⟨φ, f1, -⟩ := (copy_family_assembly.placeResidueProperties _ _ q).1
  exact ((f1 _ _).1 h).1

theorem ne_zero_iff_isUnitAt (h : HasValueAt q f a) : a ≠ 0 ↔ IsUnitAt2 (pointImage q) f := by
  obtain ⟨φ, f1, f2⟩ := (copy_family_assembly.placeResidueProperties _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  exact f2 _

theorem mul (h : HasValueAt q f a) (h' : HasValueAt q g b) : HasValueAt q (f * g) (a * b) := by
  obtain ⟨φ, f1, -⟩ := (copy_family_assembly.placeResidueProperties _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨mul_mem m m', map_mul φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem add (h : HasValueAt q f a) (h' : HasValueAt q g b) : HasValueAt q (f + g) (a + b) := by
  obtain ⟨φ, f1, -⟩ := (copy_family_assembly.placeResidueProperties _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨add_mem m m', map_add φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem hasValueAt_one : HasValueAt q 1 1 := by
  obtain ⟨φ, f1, -⟩ := (copy_family_assembly.placeResidueProperties _ _ q).1
  exact (f1 _ _).2 ⟨one_mem _, map_one φ⟩

theorem pow (h : HasValueAt q f a) (n : ℕ) : HasValueAt q (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using hasValueAt_one
  | succ n ih => simpa [pow_succ] using mul ih h

theorem inv2 (h : HasValueAt q f a) (h0 : a ≠ 0) : HasValueAt q f⁻¹ a⁻¹ := by
  obtain ⟨witness, -, m⟩ := (ne_zero_iff_isUnitAt h).1 h0
  obtain ⟨b, hb⟩ := ex m
  have := mul h hb
  rw [mul_inv_cancel₀ witness] at this
  rwa [← eq_inv_of_mul_eq_one_right (hasValueAt_unique2 this hasValueAt_one)]

variable {y z : X}

theorem is_unit_at_mul2 (h : IsUnitAt2 y f) (h' : IsUnitAt2 y g) : IsUnitAt2 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv f g ▸ mul_mem h.2.2 h'.2.2⟩

theorem is_unit_at_inv2 (h : IsUnitAt2 y f) : IsUnitAt2 y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, (inv_inv f).symm ▸ h.2.1⟩

theorem is_unit_at_of_specializes (s : z ⤳ y) (h : IsUnitAt2 y f) : IsUnitAt2 z f :=
  ⟨h.1, (copy_family_assembly.localEquation X).2.1 y z s h.2.1, (copy_family_assembly.localEquation X).2.1 y z s h.2.2⟩

end PointValuesAndUnits

end ArithmeticCore.Pipeline.Localization5
