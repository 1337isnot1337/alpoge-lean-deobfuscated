import RationalAbc.LocalEstimate.SectionDegree
import RationalAbc.LocalEstimate.SectionRows

/-!
# The degree of the product of local constraints

Project 11, P.M24916:124–143 and P.M45441:173–188, at the trivial
correction. The degree of a filtration is minus the integral of its
step degrees. At mesh one and radius ρ this integral is the sum
over the 2ρ integer levels in (−ρ,ρ]. The product of the constraints
uses exactly these levels, in reverse order at each node.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts.DegreeData
open LinearSystems LinearSystems.LatticeFiltration MeasureTheory
open Preliminary.Exchange.ProjectiveInterpolation

variable {G : ValuedSpace.{0} ℚ} {D : DegreeData G} {k ρ : ℕ}

/-- The two extra arithmetic laws needed for node products, from
P.M44989:34–36 together with closure under admissible products. -/
structure Products (D : DegreeData G) : Prop where
  top : D.degree (⊤ : G.Sub Unit) = 0
  coordinates : ∀ {I : Type} [Fintype I] [DecidableEq I] (V : I → G.Sub Unit),
    (∀ i, D.admissible (V i)) →
    let box := (⨅ i, (V i).comap2 (selectionMatrix ℚ fun _ : Unit => i) : G.Sub I)
    D.admissible box ∧ D.degree box = ∑ i, D.degree (V i)

def nodeDegree (D : DegreeData G) (x : LatticeFiltration (G.Sub Unit)) : ℝ :=
  -∫ a, D.degree (x.step a)

theorem node_sum (law : D.Laws) (prod : D.Products)
    {x : LatticeFiltration (G.Sub Unit)} (h : IntegralLevels x ρ) :
    ∑ j : Fin (2 * ρ), D.degree (x.step (ρ - (j : ℕ) : ℝ)) = -D.nodeDegree x := by
  let f := fun a : ℝ => D.degree (x.step a)
  have grid : ∀ a, f a = f (1 * ⌈a / 1⌉) := by
    intro a
    simp only [f, div_one, one_mul, ← h.1 a]
  have low : ∀ a ≤ -(ρ * (1 : ℝ)), f a = 0 := by
    intro a ha
    rw [mul_one] at ha
    rw [show f a = D.degree (x.step a) from rfl, h.bounded.low a ha, prod.top]
  have high : ∀ a > ρ * (1 : ℝ), f a = 0 := by
    intro a ha
    rw [mul_one] at ha
    rw [show f a = D.degree (x.step a) from rfl, h.bounded.high a ha, law.bottom]
  have integral : (∫ a, D.degree (x.step a)) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, D.degree (x.step i) := by
    simpa only [f, mul_one, one_mul] using integral_grid_steps (r := ρ) one_pos grid low high
  have change_index : (∑ i ∈ Finset.range (2 * ρ), D.degree (x.step (ρ - i : ℝ))) =
      ∑ j : Fin (2 * ρ), D.degree (x.step (ρ - (j : ℕ) : ℝ)) := by rw [Finset.sum_range]
  rw [nodeDegree, neg_neg, integral, ← change_index]
  apply Finset.sum_nbij' (fun i : ℕ => (ρ : ℤ) - i) (fun a : ℤ => ((ρ : ℤ) - a).toNat)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at *
    omega
  · intro a ha
    simp only [Finset.mem_range, Finset.mem_Ioc] at *
    omega
  · intro i _
    omega
  · intro a ha
    simp only [Finset.mem_Ioc] at ha
    omega
  · intro i _
    simp

theorem degree_box (law : D.Laws) (prod : D.Products) (N : Fin k → ℤ)
    (z : OnePoint ℚ → LatticeFiltration (G.Sub Unit))
    (levels : ∀ i, IntegralLevels (z (N i : ℚ)) ρ)
    (adm : ∀ i a, D.admissible ((z (N i : ℚ)).step a)) :
    D.admissible (cutBox N ρ z) ∧ D.degree (cutBox N ρ z) =
      ∑ i, -D.nodeDegree (z (N i : ℚ)) := by
  have h := prod.coordinates (fun i : Fin k × Fin (2 * ρ) =>
    (z (N i.1 : ℚ)).step ((ρ : ℝ) - (i.2 : ℕ))) (fun i => adm i.1 _)
  simp only [iInf_prod, Fintype.sum_prod_type] at h
  exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun i _ => node_sum law prod (levels i))⟩

theorem common_degree (law : D.Laws) (prod : D.Products) (N : Fin k → ℤ)
    (z : OnePoint ℚ → LatticeFiltration (G.Sub Unit))
    (levels : ∀ i, IntegralLevels (z (N i : ℚ)) ρ)
    (adm : ∀ i a, D.admissible ((z (N i : ℚ)).step a)) {d : ℝ}
    (same : ∀ i, D.nodeDegree (z (N i : ℚ)) = d) :
    D.admissible (cutBox N ρ z) ∧ D.degree (cutBox N ρ z) = -(k * d) := by
  obtain ⟨h, eq⟩ := degree_box law prod N z levels adm
  exact ⟨h, eq.trans (by simp [same])⟩

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts.DegreeData
