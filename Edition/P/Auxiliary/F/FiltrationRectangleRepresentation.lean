/- Reading edition
Represents finite joins of corner meets of two filtrations as unions of upper rectangles,
shows this representation is closed under joins and meets, and matches lattice valuations
with joint measures of measurable sets.
-/

module
public import P.Auxiliary.J.JointMeasureMarginalsAndMoments
public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]

def extendedStep2 (x : Filtration2 L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem extended_step_bot (x : Filtration2 L) : x.extendedStep2 ⊥ = ⊤ := rfl
@[simp] theorem extended_step_coe (x : Filtration2 L) (a : ℝ) : x.extendedStep2 a = x.step a := rfl
theorem extended_step_antitone (x : Filtration2 L) : Antitone x.extendedStep2 := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

def upperRay (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem upper_ray_bot : upperRay ⊥ = univ := by ext; simp [upperRay]
@[simp] theorem upper_ray_coe (a : ℝ) : upperRay a = Ici a := by ext; simp [upperRay]
theorem upper_ray_max (a b : WithBot ℝ) : upperRay (max a b) = upperRay a ∩ upperRay b := by ext; simp [upperRay]
theorem measurable_set_upper_ray (a : WithBot ℝ) : MeasurableSet (upperRay a) := by
  induction a <;> simp

abbrev RectangleThreshold := WithBot ℝ × WithBot ℝ
def normalize_to_quadric (p : RectangleThreshold) : Set (ℝ × ℝ) := upperRay p.1 ×ˢ upperRay p.2
def gridCorner (x y : Filtration2 L) (p : RectangleThreshold) : L := x.extendedStep2 p.1 ⊓ y.extendedStep2 p.2

theorem measurable_set_upper_rectangle (p : RectangleThreshold) : MeasurableSet (normalize_to_quadric p) :=
  (measurable_set_upper_ray _).prod (measurable_set_upper_ray _)
theorem upper_rectangle_sup (p q : RectangleThreshold) : normalize_to_quadric (p ⊔ q) = normalize_to_quadric p ∩ normalize_to_quadric q := by
  rw [normalize_to_quadric, normalize_to_quadric, normalize_to_quadric, prod_inter_prod, ← upper_ray_max, ← upper_ray_max]
  rfl
theorem measure_upper_rectangle_eq_val (x y : Filtration2 L) (p : RectangleThreshold) : (jointMeasure x y).real (normalize_to_quadric p) = val (gridCorner x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [normalize_to_quadric, gridCorner, jointMeasure_univ, mass2, jointMeasure_univ_prod_Ici, jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici, -Ici_prod_Ici]

theorem inf_sup_paired_steps (x y : Filtration2 L) (s t : Finset RectangleThreshold) :
    s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) = (s ×ˢ t).sup fun q => gridCorner x y (q.1 ⊔ q.2) :=
  sup_inf_sup_antitone_prod x.extended_step_antitone y.extended_step_antitone s t

private theorem finset_sup_gridCorner_inf_distrib (x y : Filtration2 L) {J : Type*} (s : Finset J) (p : J → RectangleThreshold) (q : RectangleThreshold) :
    s.sup (fun j => gridCorner x y (p j)) ⊓ gridCorner x y q = s.sup fun j => gridCorner x y (p j ⊔ q) := by
  classical
  simpa [Finset.sup_image, Finset.product_singleton, Finset.sup_map, Function.comp_def] using
    inf_sup_paired_steps x y (s.image p) {q}

private theorem biUnion_rectangles_inter_eq_biUnion (s t : Finset RectangleThreshold) :
    (⋃ p ∈ s, normalize_to_quadric p) ∩ (⋃ q ∈ t, normalize_to_quadric q) = ⋃ r ∈ s ×ˢ t, normalize_to_quadric (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, upper_rectangle_sup, exists_prop, Prod.exists]
  aesop

theorem val_sup_eq_measure_union (x y : Filtration2 L) {J : Type*} (s : Finset J) (p : J → RectangleThreshold) :
    val (s.sup fun j => gridCorner x y (p j)) = (jointMeasure x y).real (⋃ j ∈ s, normalize_to_quadric (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ => measurable_set_upper_rectangle (p j)
    have h₁ := ValuedLattice.val_sup_add_val_inf2 (gridCorner x y (p k)) (s.sup fun j => gridCorner x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointMeasure x y) (s := normalize_to_quadric (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j => p j ⊔ p k
    have e : normalize_to_quadric (p k) ∩ ⋃ j ∈ s, normalize_to_quadric (p j) = ⋃ j ∈ s, normalize_to_quadric (p j ⊔ p k) := by
      simp only [inter_iUnion₂, upper_rectangle_sup, inter_comm]
    rw [inf_comm, finset_sup_gridCorner_inf_distrib] at h₁
    rw [e, ← h₃, measure_upper_rectangle_eq_val, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

def RectangleRepresentation (x y : Filtration2 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset RectangleThreshold, U = s.sup (gridCorner x y) ∧ A = ⋃ p ∈ s, normalize_to_quadric p

namespace RectangleRepresentation
variable {x y : Filtration2 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem map_const_bot : RectangleRepresentation x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem single_rectangle (p : RectangleThreshold) : RectangleRepresentation x y (gridCorner x y p) (normalize_to_quadric p) := ⟨{p}, by simp, by simp⟩
theorem top : RectangleRepresentation x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [gridCorner], by simp [normalize_to_quadric]⟩
theorem sup2 (h : RectangleRepresentation x y U A) (h' : RectangleRepresentation x y V B) : RectangleRepresentation x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem inf2 (h : RectangleRepresentation x y U A) (h' : RectangleRepresentation x y V B) : RectangleRepresentation x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r => r.1 ⊔ r.2, ?_, ?_⟩
  · rw [inf_sup_paired_steps, Finset.sup_image]; rfl
  · rw [biUnion_rectangles_inter_eq_biUnion, Finset.set_biUnion_finset_image]
theorem val_eq_measure (h : RectangleRepresentation x y U A) : val U = (jointMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using val_sup_eq_measure_union x y s id
theorem measurable_set (h : RectangleRepresentation x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ => measurable_set_upper_rectangle p
theorem mem_hom_iff_intertwines (h : RectangleRepresentation x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb => 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ => 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end RectangleRepresentation

end Filtration2
end AuxiliaryTheory
