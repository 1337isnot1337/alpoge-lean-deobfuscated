/- Reading edition
Expresses a grid contraction as a graded contraction against a local kernel, then bounds
its valuation at grid labels by the sum of the valuations of the individual factors.
-/

module

public import P.Auxiliary.G.GridAssignmentContractionBasicsPart2
import P.Auxiliary.L.LocalKernelsAndTheirClosure

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PowerBounds
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlane)

private theorem position_eq_sum_succ_smul (q : V → Fin m) (v : V) :
    gridLabel y (gridEmbedding q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h : ∀ u, ((gridEmbedding q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    intro u
    by_cases hu : u = v <;> simp [gridEmbedding, hu, add_smul]
  simp [gridLabel, h, sum_sub_distrib]

private def gridTensorProduct (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem val_gridTensorProduct_le (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (mkLabeled (gridTensorProduct G) (gridLabel y)) ≤ ∑ t, F.val (mkLabeled (G t) y) := by
  have hr : RatRestricts (gridTensorProduct G)
      (bigTensor fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    RatRestricts.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.upper_companion hr _).trans ?_
  rw [F.toTensorValuation.bigTensor _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.val_le_of_factorization (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.val_translate (mkLabeled (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [gridLabel, add_comm]

open Classical in
private def kernel (x : ∀ s : GridBoundary V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : GridBoundary V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (gridEmbedding q v, v) = r q a v then 1 else 0

private theorem grid_kernel_local :
    GradedValuationTheory.Loc (fun s : GridBoundary V m => gridLabel y s.1) (gridLabel y) (kernel r θ) := by
  classical
  refine (GradedValuationTheory.Loc.mul (GradedValuationTheory.Loc.abelianProd univ fun s _ =>
    GradedValuationTheory.DependsOnlyOnLabel.compare_of_coordinate_dependence (p := gridLabel y s.1) ?_) (GradedValuationTheory.Loc.abelianProd univ fun q _ =>
    GradedValuationTheory.DependsOnlyOnLabel.compare_of_coordinate_dependence (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    have e : ∀ v, b (gridEmbedding q v, v) = b' (gridEmbedding q v, v) := fun v => hb _ (position_eq_sum_succ_smul y q v)
    simp only [e]

private theorem eq_gridAssignment_iff (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => gridAssignment r z x s.1 s.2) ↔
      (∀ s : GridBoundary V m, w s.1 = x s) ∧ ∀ q v, w (gridEmbedding q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨gridAssignment_boundary r z x, fun q v => gridAssignment_embedding r z x q v⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases h : ∃ q, gridEmbedding q v = t
    · obtain ⟨q, rfl⟩ := h
      rw [h2, gridAssignment_embedding]
    · exact (h1 ⟨(t, v), h⟩).trans (gridAssignment_boundary r z x ⟨(t, v), h⟩).symm

private theorem gridContraction_eq_kernel_apply (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    siegelBlockMatrices r θ G = GradedValuationTheory.applyKernel (kernel r θ) (gridTensorProduct G) := by
  classical
  funext x
  have hk : ∀ w, kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => gridAssignment r z x s.1 s.2) then 1 else 0 := by
    intro w
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, eq_gridAssignment_iff]
    split_ifs <;> simp_all
  simp only [GradedValuationTheory.applyKernel, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [siegelBlockMatrices, gridTensorProduct]

theorem val_gridContraction_le_sum (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    (h : siegelBlockMatrices r θ G ≠ 0) :
    F.val (mkLabeled (siegelBlockMatrices r θ G) fun s => gridLabel y s.1) ≤ ∑ t, F.val (mkLabeled (G t) y) := by
  rw [gridContraction_eq_kernel_apply]
  exact (GradedValuationTheory.val_applyKernel_le F.toTensorValuation (grid_kernel_local r θ y) _).trans
    (val_gridTensorProduct_le y F G (factor_ne_zero_of_contraction_ne_zero r θ h))

end AuxiliaryTheory.PlanarValuation.PowerBounds
