/- Reading edition
Transports graph limits and frame matrices along continuous maps intertwining operators on
completions, establishing conjugation formulas that combine into frame height bounds.
-/

import P.Varieties.H.HodgePackageHarmonicTheory

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
open HodgePackage
namespace frameHeightBounds
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

theorem completion_apply_coe2 (y : S →L[ℂ] S₀) (s : S) : y.completion s = (y s : S₀) := by simp
theorem conj_completion_apply (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (x : S →L[ℂ] S) (u : Completion S₀) : (conjugateOp e e' x).completion u = e.completion (x.completion (e'.completion u)) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [conjugateOp]
theorem push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u a : Completion S} (l : InClosedGraph X u a) :
    InClosedGraph X₀ (y'.completion u) (y.completion a) := by
  obtain ⟨s, p, q⟩ := l
  exact ⟨fun j => y' (s j), ((y'.completion.continuous.tendsto _).comp p).congr fun j => completion_apply_coe2 _ _,
    ((y.completion.continuous.tendsto _).comp q).congr fun j => (completion_apply_coe2 _ _).trans (congrArg _ (h _))⟩
theorem graph_limit_zero_push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u : Completion S} (l : InClosedGraph X u 0) :
    InClosedGraph X₀ (y'.completion u) 0 := map_zero y.completion ▸ push h l
theorem isOrthoToGenerators_of_graphLimit {X X' : Module.End ℂ S} (ad : IsAdjointPair2 X X') {u : Completion S} (l : InClosedGraph X u 0) : IsOrthogonalToRange X' u := fun t => by
  obtain ⟨s, p, q⟩ := l
  refine (tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) (((tendsto_const_nhds (x := (t : Completion S))).inner (𝕜 := ℂ) q).congr fun j => ?_)).trans
    (inner_zero_right _)
  rw [Completion.inner_coe, Completion.inner_coe, ad.symm]

variable (k : KaehlerIdentities) (st : HarmonicCharacterization) (hSolvable4 : OrthogonalSolvability) (hHarmonicRep2 : HarmonicMatrixRep) {P : HodgePackage S} {P₀ : HodgePackage S₀} (p : P.IsAdmissible11) (p₀ : P₀.IsAdmissible11)
  {r r₀ : ℕ} {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀} (f : P.IsAdaptedBasis2 b) (f₀ : P₀.IsAdaptedBasis2 b₀)
include st p in
theorem graphLimit_zero_of_mem {u : Completion S} (m : u ∈ P.harmonicSubspace) : InClosedGraph P.halfDifferentialMinusCommutator u 0 := (((st S P p).1 u).1.1 m).imp fun _ a =>
  ⟨a.1, ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp (a.2 _ (by simp))⟩
include k st hSolvable4 hHarmonicRep2 p p₀ f f₀
theorem coords_completion_of_graphLimit {y y' : S →L[ℂ] S₀} (h : ∀ s, y (P.halfDifferentialMinusCommutator s) = P₀.halfDifferentialMinusCommutator (y' s)) {u : Completion S} (l : InClosedGraph P.halfDifferentialMinusCommutator u 0) : co b₀ (y.completion u) = opMatrix b₀ b y *ᵥ co b u := by
  have ad := (k S P p.1).1.adj
  have m : ∑ i, co b u i • b i ∈ P.harmonicSubspace := f.2 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, lw⟩ := hSolvable4 S P p (u - ∑ i, co b u i • b i) (((hHarmonicRep2 S P p r b f).2.2.2.2.2.2.2.1 _).2.2.1 (funext fun i => by
    rw [co, inner_sub_right, f.1.inner_right_fintype]; exact sub_self _)) (P.halfDifferentialMinusCommutator, P.dPlusAdjoint) (by simp) fun t => by
    rw [inner_sub_right, isOrthoToGenerators_of_graphLimit ad l t, isOrthoToGenerators_of_graphLimit ad (graphLimit_zero_of_mem st p m) t, sub_self]
  obtain ⟨s, -, q⟩ := push h lw
  funext i
  have z := tendsto_nhds_unique ((tendsto_const_nhds (x := b₀ i)).inner (𝕜 := ℂ) q)
    (tendsto_const_nhds.congr fun j => (congrFun (((hHarmonicRep2 S₀ P₀ p₀ r₀ b₀ f₀).2.2.2.2.2.2.2.2.2.1 P₀.halfDifferentialMinusCommutator (by simp)).1 (s j)) i).symm)
  rw [map_sub, inner_sub_right, Pi.zero_apply, sub_eq_zero, map_sum, inner_sum] at z
  refine z.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

theorem selfOpMatrix_conj {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : ∀ s, e (P.halfDifferentialMinusCommutator s) = P₀.halfDifferentialMinusCommutator (e s)) (h' : ∀ s, e' (P₀.halfDifferentialMinusCommutator s) = P.halfDifferentialMinusCommutator (e' s)) {x x' x'' : S →L[ℂ] S}
    (a : ∀ s, x (P.halfDifferentialMinusCommutator s) = P.halfDifferentialMinusCommutator (x' s)) (a' : ∀ s, x'' (P.halfDifferentialMinusCommutator s) = P.halfDifferentialMinusCommutator (x s)) : opMatrix b₀ b e * selfOpMatrix b x * opMatrix b b₀ e' = selfOpMatrix b₀ (conjugateOp e e' x) := by
  ext i j
  have l := graph_limit_zero_push h' (graphLimit_zero_of_mem st p₀ (f₀.2.le (Submodule.subset_span ⟨j, rfl⟩)))
  have := coords_completion_of_graphLimit k st hSolvable4 hHarmonicRep2 p p₀ f f₀ h (graph_limit_zero_push a' l)
  rw [coords_completion_of_graphLimit k st hSolvable4 hHarmonicRep2 p p f f a l, ← conj_completion_apply, mulVec_mulVec] at this
  exact (congrFun this i).symm
end frameHeightBounds
open frameHeightBounds

theorem frame_height_bounds_holds : SpectralProjectorFacts → KaehlerIdentities → HarmonicCharacterization → OrthogonalSolvability → HarmonicMatrixRep → FrameChangeLaws → FrameTransferLaws := by
  intro pl k st hSolvable4 hHarmonicRep2 tr S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ p p₀ io f f₀ hN
  have n : ∀ s, e (P.N s) = P₀.N (e s) := fun s => by simp [← hN, conjugateOp, io.left]
  have h : ∀ s, e (P.halfDifferentialMinusCommutator s) = P₀.halfDifferentialMinusCommutator (e s) := fun s => by simp [HodgePackage.halfDifferentialMinusCommutator, HodgePackage.det_map_star_eq, n, io.d]
  have h' : ∀ s, e' (P₀.halfDifferentialMinusCommutator s) = P.halfDifferentialMinusCommutator (e' s) := fun s => by rw [← io.left (P.halfDifferentialMinusCommutator _), h, io.right]
  have w : ∀ s, P.N (P.halfDifferentialMinusCommutator s) = P.halfDifferentialMinusCommutator (P.N s) - P.halfDifferentialMinusCommutator s := fun s => by
    have := LinearMap.congr_fun (k S P p.1).2.2.2.2.2.2.2.2.1 s
    rw [neg_one_smul] at this
    exact (eq_add_of_sub_eq' this).trans (sub_eq_add_neg _ _).symm
  have hOpConj : opMatrix b₀ b e * selfOpMatrix b P.N * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.N :=
    hN ▸ selfOpMatrix_conj k st hSolvable4 hHarmonicRep2 p p₀ f f₀ h h' (x' := P.N - 1) (x'' := P.N + 1) (fun s => by simp [w]) fun s => by simp [w]
  refine ⟨hOpConj, fun x c => selfOpMatrix_conj k st hSolvable4 hHarmonicRep2 p p₀ f f₀ h h' (LinearMap.congr_fun c.eq) (LinearMap.congr_fun c.eq), fun s z => ?_, fun hCompat => ?_⟩
  · rw [← completion_apply_coe2]
    exact coords_completion_of_graphLimit k st hSolvable4 hHarmonicRep2 p p₀ f f₀ h ⟨fun _ => s, tendsto_const_nhds, by simp only [z, Completion.coe_zero]; exact tendsto_const_nhds⟩
  obtain ⟨rfl, -, i, q, -, -, -, t⟩ := tr S P S₀ P₀ e e' r r₀ b b₀ p p₀ io f f₀
  obtain ⟨eL, hEL⟩ := t hCompat
  obtain ⟨-, -, -, -, g, s, -⟩ := hHarmonicRep2 S P p r b f
  obtain ⟨-, -, -, -, -, s₀, -⟩ := hHarmonicRep2 S₀ P₀ p₀ r b₀ f₀
  have eT : selfOpMatrix b₀ P₀.T * opMatrix b₀ b e = opMatrix b₀ b e * selfOpMatrix b P.T := by
    simp only [HodgePackage.T, map_add, map_smul, map_sub, ← hOpConj, ← eL, ← hEL, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, i, mul_one]
  have c := ((pl _ P.n _).1 _ _ eT).2
  have o := ((pl _ P.n _).2.2.1 g).2.2.2.2.1
  rw [← s] at c o
  rw [io.n_eq, ← s₀, ← q, mul_assoc, i, mul_one] at c
  have := congrArg (· * selfOpMatrix b P.σ) c
  simp only [mul_assoc, o, mul_one] at this
  rw [← this, conjTranspose_conjTranspose]
end ProjectiveVarieties2.OperatorModel
