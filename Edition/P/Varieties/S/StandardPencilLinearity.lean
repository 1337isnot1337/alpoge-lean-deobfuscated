/- Reading edition
Shows the pencil operator, a sum of two Wirtinger-type derivative parts, is additive and
complex homogeneous on real-differentiable functions, and builds a filtration model from
an existing volume measure.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.L.L2SectionSpaceConstruction

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
namespace StandardPencilLemmas
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) {f g : E n → V} {y : E n}
theorem standardPencil_add (h : DifferentiableAt ℝ f y) (h' : DifferentiableAt ℝ g y) : G.fullOperator (f + g) y = G.fullOperator f y + G.fullOperator g y := by
  have a : ∀ j, holomorphicPartial j (f + g) y = holomorphicPartial j f y + holomorphicPartial j g y ∧ antiholomorphicPartial j (f + g) y = antiholomorphicPartial j f y + antiholomorphicPartial j g y := fun j => by
    simp only [holomorphicPartial, antiholomorphicPartial, fderiv_add h h', ContinuousLinearMap.add_apply]
    constructor <;> module
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, (a _).1, (a _).2, map_add, Finset.sum_add_distrib]
  abel
theorem standardPencil_smul (c : ℂ) (h : DifferentiableAt ℝ f y) : G.fullOperator (c • f) y = c • G.fullOperator f y := by
  have a : ∀ j, holomorphicPartial j (c • f) y = c • holomorphicPartial j f y ∧ antiholomorphicPartial j (c • f) y = c • antiholomorphicPartial j f y := fun j => by
    simp only [holomorphicPartial, antiholomorphicPartial, fderiv_const_smul h c, ContinuousLinearMap.smul_apply]
    constructor <;> module
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, (a _).1, (a _).2, map_smul, smul_add, Finset.smul_sum]
end StandardPencilLemmas

theorem gaussian_filtration_model_exists : ChartAnalysisLaws → volumeMeasureExists → ModelsExist2 := by
  intro K hMu n V _ _ _ G Z
  obtain ⟨μ, hμ⟩ := hMu n Z
  have := hμ.1
  have := hμ.2.1
  obtain ⟨-, r2, hD2, -⟩ := K.D2 n V G Z
  obtain ⟨-, t2, -, hD3, -⟩ := K.auxInput10 n V G Z
  have sc : ∀ x : Z.M, IsOrientedSmoothChart (chartAt (E n) x) := fun x => ((K.D1 n Z).1 _ (Z.holomorphic x)).1
  have hSmoothIff : ∀ u : Z.M → V, IsLocallySmoothRep (G.rep u) ↔ ∀ x, ContDiffAt ℝ ∞ (G.rep u (chartAt (E n) x)) (chartAt (E n) x x) := fun u =>
    ⟨fun h x => ((hD2 u h).2 _ (sc x) _ (mem_chart_target _ x)).1, fun h => r2 u fun x => ⟨_, sc x, mem_chart_source _ x, h x⟩⟩
  have hRepAdd : ∀ (u v : Z.M → V) c, G.rep (u + v) c = G.rep u c + G.rep v c := fun u v c => funext fun y => map_add (G.Γ (toP c y)) _ _
  have hRepSmul : ∀ (a : ℂ) (u : Z.M → V) c, G.rep (a • u) c = a • G.rep u c := fun a u c => funext fun y => map_smul (G.Γ (toP c y)) _ _
  let W : Submodule ℂ (Z.M → V) :=
    { carrier := {u | IsLocallySmoothRep (G.rep u)}
      add_mem' := fun {u v} p q => (hSmoothIff _).2 fun x => by rw [hRepAdd]; exact ((hSmoothIff u).1 p x).add ((hSmoothIff v).1 q x)
      zero_mem' := (hSmoothIff _).2 fun x => contDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (G.Γ (toP _ y)))
      smul_mem' := fun a u p => (hSmoothIff _).2 fun x => by rw [hRepSmul]; exact ((hSmoothIff u).1 p x).const_smul a }
  have hRepDiff : ∀ (u : W) x, DifferentiableAt ℝ (G.rep u.1 (chartAt (E n) x)) (chartAt (E n) x x) := fun u x =>
    ((hSmoothIff _).1 u.2 x).differentiableAt (by simp)
  let d : W →ₗ[ℂ] W :=
    { toFun := fun u => ⟨G.standardPencilAt u.1, (hD2 _ u.2).1⟩
      map_add' := fun u v => Subtype.ext (funext fun x => (congrArg (G.fullOperator · _) (hRepAdd u.1 v.1 _)).trans (StandardPencilLemmas.standardPencil_add G (hRepDiff u x) (hRepDiff v x)))
      map_smul' := fun a u => Subtype.ext (funext fun x => (congrArg (G.fullOperator · _) (hRepSmul a u.1 _)).trans (StandardPencilLemmas.standardPencil_smul G a (hRepDiff u x))) }
  have sg : ∀ u : Z.M → V, IsLocallySmoothRep (G.rep u) → IsLocallySmoothRep (G.rep fun x => G.σ (Z.g x) (u x)) := fun u p => (hSmoothIff _).2 fun x =>
    (StandardPencilLemmas.contDiffAt_clm_apply2 (((t2 _ (sc x) _ (mem_chart_target _ x)).1 _).1 (hD3 (fun x => G.σ (Z.g x)) (by simp))) ((hSmoothIff u).1 p x)).congr_of_eventuallyEq
      (eventually_of_mem (chart_target_mem_nhds _ x) fun y m => ((t2 _ (sc x) y m).1 fun x => G.σ (Z.g x)).2.1 u)
  have dt : ∀ x, ∃ r : ℝ, 0 < r ∧ (Z.g x).det = r := fun x =>
    ⟨_, (Complex.pos_iff.1 (Z.pos x).det_pos).1, Complex.ext rfl (Complex.pos_iff.1 (Z.pos x).det_pos).2.symm⟩
  obtain ⟨S, _, _, e, he⟩ := StandardPencilLemmas.ex μ W (fun x u v => G.q u (G.σ (Z.g x) v) / (Z.g x).det) (fun x u u' v => by simp [add_div])
    (fun x c u v => by simp [mul_div_assoc]) (fun x u v => by
      obtain ⟨r, -, q⟩ := dt x
      rw [map_div₀, G.hermitian, (K.hodgeSign n V G _ (Z.pos x)).2.1, q, Complex.conj_ofReal]) (fun x u u0 => by
      obtain ⟨r, hR, q⟩ := dt x
      rw [q, Complex.div_ofReal_re]
      exact div_pos ((K.hodgeSign n V G _ (Z.pos x)).2.2.1 u u0) hR) fun s p s' p' => ((K.CompactUniformBounds n V G Z).1 s _ p (sg s' p')).1
  exact ⟨{ μ := μ, exists_measure_of_chart_densities := hμ, S := S, ι := W.subtype ∘ₗ e.toLinearMap, inj := Subtype.val_injective.comp e.injective
           range := fun u => ⟨fun ⟨s, q⟩ => q ▸ (e s).2, fun p => ⟨e.symm ⟨u, p⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
           inner := he, d := e.symm.toLinearMap ∘ₗ d ∘ₗ e.toLinearMap
           d_eq := fun s => congrArg Subtype.val (e.apply_symm_apply (d (e s))) }⟩

end ProjectiveVarieties2.OperatorModel
