/- Reading edition
Represents finite joins of paired filtration steps by unions of upper rectangles and
proves that the representation respects meets, joins, measurability and valuation.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureMarginals
public import P.Auxiliary.V.ValuedLatticeDistanceLemmas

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
theorem extended_step_antitone (x : Filtration2 L) : Antitone x.extendedStep2 := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def upperRay (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem upper_ray_bot : upperRay ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem upper_ray_coe (a : ℝ) : upperRay a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem upper_ray_max (a b : WithBot ℝ) : upperRay (max a b) = upperRay a ∩ upperRay b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurable_set_upper_ray (a : WithBot ℝ) : MeasurableSet (upperRay a) := by
  induction a <;> simp

abbrev RectangleThreshold := WithBot ℝ × WithBot ℝ
def normalize_to_quadric (p : RectangleThreshold) : Set (ℝ × ℝ) := upperRay p.1 ×ˢ upperRay p.2
def gridCorner (x y : Filtration2 L) (p : RectangleThreshold) : L := x.extendedStep2 p.1 ⊓ y.extendedStep2 p.2

theorem measurable_set_upper_rectangle (p : RectangleThreshold) : MeasurableSet (normalize_to_quadric p) := (measurable_set_upper_ray _).prod (measurable_set_upper_ray _)
theorem upper_rectangle_sup (p q : RectangleThreshold) : normalize_to_quadric (p ⊔ q) = normalize_to_quadric p ∩ normalize_to_quadric q := by
  rw [normalize_to_quadric, normalize_to_quadric, normalize_to_quadric, prod_inter_prod, ← upper_ray_max, ← upper_ray_max]; rfl
theorem measure_upper_rectangle_eq_val (x y : Filtration2 L) (p : RectangleThreshold) : (jointMeasure x y).real (normalize_to_quadric p) = val (gridCorner x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [normalize_to_quadric, gridCorner, upper_ray_bot, upper_ray_coe, extended_step_bot, extended_step_coe, inf_top_eq,
    top_inf_eq, jointMeasure_Ici_prod_Ici, jointMeasure_Ici_prod_univ, jointMeasure_univ_prod_Ici]
  rw [univ_prod_univ, jointMeasure_univ, mass2]

theorem inf_sup_paired_steps (x y : Filtration2 L) (s t : Finset RectangleThreshold) :
    s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) = (s ×ˢ t).sup fun q => gridCorner x y (q.1 ⊔ q.2) :=
  sup_inf_sup_antitone_prod x.extended_step_antitone y.extended_step_antitone s t

theorem val_sup_eq_measure_union (x y : Filtration2 L) {J : Type*} (s : Finset J) (p : J → RectangleThreshold) :
    val (s.sup fun j => gridCorner x y (p j)) = (jointMeasure x y).real (⋃ j ∈ s, normalize_to_quadric (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => gridCorner x y (p i)) ⊓ gridCorner x y (p j) = s.sup fun i => gridCorner x y (p i ⊔ p j) := by
      have := inf_sup_paired_steps x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, normalize_to_quadric (p i)) ∩ normalize_to_quadric (p j) = ⋃ i ∈ s, normalize_to_quadric (p i ⊔ p j) := by
      simp only [upper_rectangle_sup, iUnion_inter]
    have h₁ := ValuedLattice.val_sup_add_val_inf2 (s.sup fun i => gridCorner x y (p i)) (gridCorner x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointMeasure x y) (s := ⋃ i ∈ s, normalize_to_quadric (p i)) (measurable_set_upper_rectangle (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← measure_upper_rectangle_eq_val] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def RectangleRepresentation (x y : Filtration2 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset RectangleThreshold, U = s.sup (gridCorner x y) ∧ A = ⋃ p ∈ s, normalize_to_quadric p

namespace RectangleRepresentation
variable {x y : Filtration2 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem map_const_bot : RectangleRepresentation x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem single_rectangle (p : RectangleThreshold) : RectangleRepresentation x y (gridCorner x y p) (normalize_to_quadric p) := ⟨{p}, by simp, by simp⟩
theorem top : RectangleRepresentation x y ⊤ univ := by simpa [gridCorner, normalize_to_quadric] using single_rectangle (x := x) (y := y) (⊥, ⊥)
theorem sup2 (h : RectangleRepresentation x y U A) (h' : RectangleRepresentation x y V B) : RectangleRepresentation x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem inf2 (h : RectangleRepresentation x y U A) (h' : RectangleRepresentation x y V B) : RectangleRepresentation x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [inf_sup_paired_steps, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [upper_rectangle_sup, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem val_eq_measure (h : RectangleRepresentation x y U A) : val U = (jointMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact val_sup_eq_measure_union x y s id
theorem measurable_set (h : RectangleRepresentation x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurable_set_upper_rectangle p
theorem mem_hom_iff_intertwines (h : RectangleRepresentation x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : Filtration2 L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.extendedStep2 a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end RectangleRepresentation

end Filtration2
end AuxiliaryTheory
