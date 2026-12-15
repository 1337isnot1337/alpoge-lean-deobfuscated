/- Reading edition
Bounds jet intersection dimensions by sums of fiber intersection dimensions and derives
upper bounds for jet and local pairings.
-/

module
public import P.Auxiliary.J.JetPairingTranslationAndScaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
open SubmoduleModel SubmoduleModel.Sub

private theorem first_coord_action (q : ℕ) (x : Fin (q + 1) → M.W) :
    act2 M.W (coord2 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [arithmeticAction_apply, coord2]
private theorem first_coord_eq_mul_trunc (q : ℕ) : coord2 K (q + 1) 0 = coord2 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [coord2, trunc, Matrix.mul_apply, eq_comm]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem jet_intersection_dim_succ_le (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.jetIntersectionDim g (q + 1) X ≤
    FiniteRankModel.size2 (M := M) (𝔟.eval2 (kernelVector g) ⊓ X 0) + 𝔟.jetIntersectionDim g q fun i => X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i => if i = 0 then ⊥ else X i
  have hJetsInfKerEq : 𝔟.jets g (q + 1) ⊓ productSub (fun i : Fin (q + 1) => X i) ⊓ (⊥ : M.Sub Unit).comap2 (coord2 K (q + 1) 0) =
      𝔟.jets g (q + 1) ⊓ productSub fun i : Fin (q + 1) => Y i := by
    refine Sub.ext fun x => ?_
    simp only [val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, first_coord_action, SubmoduleModel.Sub.mem_bot2, mem_sigmaTensor_iff,
      Fin.forall_fin_succ, Y]
    aesop
  have hY : FiniteRankModel.size2 (M := M) (𝔟.jets g (q + 1) ⊓ productSub fun i : Fin (q + 1) => Y i) = 𝔟.jetIntersectionDim g q fun i => X (i + 1) :=
    (𝔟.jet_intersection_dim_succ_of_bot hg (X := Y) (by simp [Y])).trans (by simp [Y])
  have hJetsCoordMapLe : (𝔟.jets g (q + 1) ⊓ productSub fun i : Fin (q + 1) => X i).map (coord2 K (q + 1) 0) ≤
      𝔟.eval2 (kernelVector g) ⊓ X 0 := by
    refine le_inf ((Sub.map_mono2 _ inf_le_left).trans_eq ?_) ?_
    · rw [first_coord_eq_mul_trunc, ← Sub.map_map2, 𝔟.map_trunc_jets hg (by omega), 𝔟.map_first_coord_jet_eq_eval hg]
    · rintro _ ⟨x, hx, rfl⟩
      rw [first_coord_action]
      exact (mem_sigmaTensor_iff _ x).1 hx.2 0
  rw [jetIntersectionDim, FiniteRankModel.dim_eq_map_add_ker (coord2 K (q + 1) 0), hJetsInfKerEq, hY]
  gcongr
  exact FiniteRankModel.dim_strictMono.monotone hJetsCoordMapLe

theorem jet_intersection_dim_le_fiber_sum (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.jetIntersectionDim g q X ≤ ∑ i : Fin q, FiniteRankModel.size2 (M := M) (𝔟.eval2 (kernelVector g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [jet_intersection_dim_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.jet_intersection_dim_succ_le hg q X).trans (by simpa using ih _)

theorem dim_generic_fiber_eq_growth_rate : FiniteRankModel.size2 (𝔟.eval2 (kernelVector g)) = 𝔟.growthRate := by
  refine 𝔟.dim_eval_eq_growthRate fun h => hg ?_
  simp_all [kernelVector, Matrix.det_fin_two]

theorem jet_intersection_dim_eq_of_bot_top (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.jetIntersectionDim g q X = ∑ i : Fin q, FiniteRankModel.size2 (M := M) (𝔟.eval2 (kernelVector g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.jet_intersection_dim_zero]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.jet_intersection_dim_succ_of_bot hg h0, ih fun i => (hX (i + 1)).imp id fun h j hj => h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, FiniteRankModel.dim_bot]
    · obtain rfl : X = fun _ => ⊤ := funext fun j => htop j j.zero_le
      simpa [𝔟.jet_intersection_dim_zero, 𝔟.dim_generic_fiber_eq_growth_rate hg] using
        𝔟.jet_intersection_dim_add_of_top_tail hg (q := 0) (X := fun _ => ⊤) (fun _ _ => rfl) (q + 1)

theorem jet_pairing_le_fiber_gram_mul (z : M.F) (q : ℕ) : 𝔟.jetPairing g z q ≤ pairing2 (Filtration2.indicator2 (𝔟.eval2 (kernelVector g))) z * q := by
  set S := 𝔟.eval2 (kernelVector g)
  have hc (y : M.F) (a : ℝ) : (const S).jetProfile g q y a = ∑ i : Fin q, FiniteRankModel.size2 (M := M) (S ⊓ y.step (a - i)) := by
    rw [jetProfile, jetIntersectionDim, jet_const S hg, sigmaTensor_inf, rank_sigmaTensor]
  have h0 (a : ℝ) : 𝔟.jetProfile g q 0 a = (const S).jetProfile g q 0 a := by
    rw [hc, jetProfile, 𝔟.jet_intersection_dim_eq_of_bot_top hg]
    intro i
    simp only [Filtration2.zero_step]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj => ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← jetEnergy_const hg S, jetPairing_eq_integral, jetPairing_eq_integral]
  refine integral_mono (𝔟.integrable_jetProfile_sub g q z 0) ((const S).integrable_jetProfile_sub g q z 0) fun a => ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.jet_intersection_dim_le_fiber_sum hg q _

theorem local_pairing_le_fiber_gram (z : M.F) : 𝔟.localPairing g z ≤ pairing2 (Filtration2.indicator2 (𝔟.eval2 (kernelVector g))) z :=
  le_of_tendsto (𝔟.tendsto_jetPairing_div hg z) (eventually_atTop.2 ⟨1, fun q hq =>
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.jet_pairing_le_fiber_gram_mul hg z q)⟩)

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
