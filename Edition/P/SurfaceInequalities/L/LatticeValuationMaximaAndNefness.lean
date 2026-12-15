/- Reading edition
Shows that valuation bounds on generators pass to local spans, computes maxima of last,
penultimate and 2×2 cross coordinates, and deduces nefness of divisors attaining valuation
suprema.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

namespace LatticeNefBounds

open Module ValuedFunctionFields budget7
open scoped NNReal Classical

variable {L Ω K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem valuation_le_on_local_span (V : ValuationSubring K) (G : Finset W) (f : W →ₗ[K] K) {a : V.ValueGroup}
    (h : ∀ g ∈ G, V.valuation (f g) ≤ a) {w : W} (hw : w ∈ unitSubmodule G V) : V.valuation (f w) ≤ a := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    have : c • y = (c : K) • y := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hy

theorem eq_last_of_castSucc_last_lt {r : ℕ} {j : Fin (r + 2)} (hj : (Fin.last r).castSucc < j) : j = Fin.last (r + 1) := by
  have := j.isLt
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hj
  exact Fin.ext (by rw [Fin.val_last]; omega)

def crossCoordinateForm {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g : W) : W →ₗ[K] K :=
  e.repr g (Fin.last r).castSucc • e.coord (Fin.last (r + 1)) -
    e.repr g (Fin.last (r + 1)) • e.coord (Fin.last r).castSucc

theorem cross_coord_apply {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g h : W) :
    crossCoordinateForm e g h = e.repr g (Fin.last r).castSucc * e.repr h (Fin.last (r + 1)) -
      e.repr g (Fin.last (r + 1)) * e.repr h (Fin.last r).castSucc := by
  simp [crossCoordinateForm]

variable [IsAlgClosed K] {r : ℕ} {G : Finset W} {e : Basis (Fin (r + 2)) K W} {M : Fin (r + 2) → RationalDivisor K}

theorem last_coord_valuation_max (hS : IsDominatingDivisorFamily L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ divisorValue (M (Fin.last _)) V) ∧
      ∃ g ∈ G, V.valuation (e.repr g (Fin.last _)) = divisorValue (M (Fin.last _)) V := by
  obtain ⟨u, hu⟩ := exists_generalPosition (M (Fin.last _)) V
  have hu0 := ne_zero_of_realizes hu
  rw [← generalPosition_iff_valuation_eq.mp hu]
  have hle : ∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ V.valuation u := fun g hg =>
    (valuation_le_iff_div_mem5 V hu0).2 (hS.2 V hV _ u _ hu ⟨g, Submodule.subset_span hg,
      fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), rfl⟩)
  refine ⟨hle, ?_⟩
  obtain ⟨w, hw, -, hwu⟩ := hS.1 V hV _ u hu
  rcases G.eq_empty_or_nonempty with rfl | hNonzero
  · exfalso
    have : w = 0 := by simpa [unitSubmodule] using hw
    exact hu0 (by simp [← hwu, this])
  obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun g => V.valuation (e.repr g (Fin.last _))) hNonzero
  refine ⟨g, hg, le_antisymm (hle g hg) ?_⟩
  have := valuation_le_on_local_span V G (e.coord (Fin.last _)) (a := V.valuation (e.repr g (Fin.last _)))
    (fun g' hg' => by simpa using hmax g' hg') hw
  simpa [hwu] using this

theorem penultimate_coord_valuation_max (hS : IsDominatingDivisorFamily L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ w ∈ unitSubmodule G V, e.repr w (Fin.last _) = 0 →
      V.valuation (e.repr w (Fin.last r).castSucc) ≤ divisorValue (M (Fin.last r).castSucc) V) ∧
    ∃ w ∈ unitSubmodule G V, e.repr w (Fin.last _) = 0 ∧
      V.valuation (e.repr w (Fin.last r).castSucc) = divisorValue (M (Fin.last r).castSucc) V := by
  obtain ⟨u, hu⟩ := exists_generalPosition (M (Fin.last r).castSucc) V
  rw [← generalPosition_iff_valuation_eq.mp hu]
  obtain ⟨w, hw, hz, hwu⟩ := hS.1 V hV _ u hu
  refine ⟨fun w' hw' h0 => (valuation_le_iff_div_mem5 V (ne_zero_of_realizes hu)).2 (hS.2 V hV _ u _ hu ⟨w', hw', fun j hj => ?_, rfl⟩),
    w, hw, hz _ (Fin.castSucc_lt_last _), by rw [hwu]⟩
  rw [eq_last_of_castSucc_last_lt hj]
  exact h0

theorem cross_coord_valuation_max (hS : IsDominatingDivisorFamily L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, ∀ h ∈ G, V.valuation (crossCoordinateForm e g h) ≤
      divisorValue (M (Fin.last _)) V * divisorValue (M (Fin.last r).castSucc) V) ∧
    ∃ g ∈ G, ∃ h ∈ G, V.valuation (crossCoordinateForm e g h) =
      divisorValue (M (Fin.last _)) V * divisorValue (M (Fin.last r).castSucc) V := by
  obtain ⟨hle, g₁, hg₁, h₁⟩ := last_coord_valuation_max hS hV
  obtain ⟨hle', w₀, hw₀, hl₀, h₀⟩ := penultimate_coord_valuation_max hS hV
  set a := e.repr g₁ (Fin.last (r + 1)) with haDef
  have ha : a ≠ 0 := fun h => budget_ne_zero (M _) V (by rw [← h₁, h, map_zero])
  have red : ∀ g ∈ G, ∃ α ∈ V, V.valuation (e.repr g (Fin.last r).castSucc -
      α * e.repr g₁ (Fin.last r).castSucc) ≤ divisorValue (M (Fin.last r).castSucc) V ∧
      e.repr g (Fin.last (r + 1)) = α * a := by
    intro g hg
    have hα : e.repr g (Fin.last (r + 1)) / a ∈ V := (valuation_le_iff_div_mem5 V ha).1 (h₁ ▸ hle g hg)
    refine ⟨_, hα, ?_, by field_simp⟩
    have hmem : g - (e.repr g (Fin.last (r + 1)) / a) • g₁ ∈ unitSubmodule G V :=
      Submodule.sub_mem _ (Submodule.subset_span hg) (smul_mem_of_mem_integer hα (Submodule.subset_span hg₁))
    have h0 : e.repr (g - (e.repr g (Fin.last (r + 1)) / a) • g₁) (Fin.last _) = 0 := by
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← haDef]
      field_simp
      ring
    simpa using hle' _ hmem h0
  have key : ∀ γ ∈ V, ∀ y : K, V.valuation y ≤ divisorValue (M (Fin.last r).castSucc) V →
      V.valuation (γ * a * y) ≤ divisorValue (M (Fin.last _)) V * divisorValue (M (Fin.last r).castSucc) V := by
    intro γ hγ y hy
    rw [map_mul, map_mul, mul_assoc, h₁]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hγ)).trans (mul_le_mul' le_rfl hy)
  have hValueBound : ∀ g ∈ G, ∀ h ∈ G, V.valuation (crossCoordinateForm e g h) ≤
      divisorValue (M (Fin.last _)) V * divisorValue (M (Fin.last r).castSucc) V := by
    intro g hg h hh
    obtain ⟨α, hα, hg', hgl⟩ := red g hg
    obtain ⟨β, hβ, hh', hRed⟩ := red h hh
    have e1 : crossCoordinateForm e g h = β * a * (e.repr g (Fin.last r).castSucc - α * e.repr g₁ (Fin.last r).castSucc) -
        α * a * (e.repr h (Fin.last r).castSucc - β * e.repr g₁ (Fin.last r).castSucc) := by
      rw [cross_coord_apply, hgl, hRed]; ring
    rw [e1]
    exact (V.valuation.map_sub _ _).trans (max_le (key β hβ _ hg') (key α hα _ hh'))
  refine ⟨hValueBound, g₁, hg₁, ?_⟩
  have hw : V.valuation (crossCoordinateForm e g₁ w₀) = divisorValue (M (Fin.last _)) V * divisorValue (M (Fin.last r).castSucc) V := by
    rw [cross_coord_apply, hl₀, mul_zero, zero_sub, Valuation.map_neg, map_mul, ← haDef, h₁, h₀]
  obtain ⟨h, hh, hmax⟩ := G.exists_mem_eq_sup ⟨g₁, hg₁⟩ fun h => V.valuation (crossCoordinateForm e g₁ h)
  refine ⟨h, hh, le_antisymm (hValueBound g₁ hg₁ h hh) ?_⟩
  rw [← hw, ← hmax]
  exact valuation_le_on_local_span V G (crossCoordinateForm e g₁) (fun h' hh' => Finset.le_sup (f := fun h => V.valuation (crossCoordinateForm e g₁ h)) hh') hw₀

omit [IsAlgClosed K] in
theorem nef_of_valuation_sup_bound [IsAlgClosed K] {t : Ω} {x : K} {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ} (hB : IsIntersectionPairing L t x B)
    {ι : Type} [Fintype ι] (s : ι → K) (D : RationalDivisor K) (h : ∀ V : ValuationSubring K, Over L Ω V →
      (∀ i, V.valuation (s i) ≤ divisorValue D V) ∧ ∃ i, V.valuation (s i) = divisorValue D V) :
    isNef L Ω B D := by
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := (h ⊤ fun _ => ValuationSubring.mem_top _).2
    exact budget_ne_zero D ⊤ (by rw [← hi]; simp)
  have hGoodSet : MutuallyComparable L Ω D (localSelection s) := fun V hV => by
    rw [budget_closure_eq_sup hs]
    obtain ⟨hle, i, hi⟩ := h V hV
    exact le_antisymm (hi.symm.le.trans (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)))
      (Finset.sup_le fun j _ => hle j)
  obtain ⟨S, -, hS⟩ := exists_scheme_weightLevelSet_eq_single hs
  intro E hE
  rw [hB.symm, hGoodSet.toMvPolynomial3.right hB E, hS, hB.symm]
  exact hB.hNonneg61 S E hE

end LatticeNefBounds

theorem lattice_estimate_nef_holds : PositivityStep := by
  intro _ _ _ L Ω K _ _ _ _ _ t x _ hx B hB W _ _ r G e M hS
  have := hx.closed
  refine ⟨LatticeNefBounds.nef_of_valuation_sup_bound hB (fun g : G => e.repr g.1 (Fin.last _)) _ fun V hV => ?_,
    LatticeNefBounds.nef_of_valuation_sup_bound hB (fun p : G × G => LatticeNefBounds.crossCoordinateForm e p.1.1 p.2.1) _ fun V hV => ?_⟩
  · obtain ⟨hle, g, hg, h⟩ := LatticeNefBounds.last_coord_valuation_max hS hV
    exact ⟨fun i => hle i.1 i.2, ⟨g, hg⟩, h⟩
  · obtain ⟨hle, g, hg, h, hh, e1⟩ := LatticeNefBounds.cross_coord_valuation_max hS hV
    rw [budget7.divisorValue_add]
    exact ⟨fun p => hle p.1.1 p.1.2 p.2.1 p.2.2, (⟨g, hg⟩, ⟨h, hh⟩), e1⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
