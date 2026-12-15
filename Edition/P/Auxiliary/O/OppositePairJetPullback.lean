/- Reading edition
Shows level maps commute with sigma tensors and suprema, relates rescaled jets to original
jets via sampling, and describes graded jet spaces under pullback by scaling.
-/

module
public import P.Auxiliary.G.GradedJetSpaceInvariancePart2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.GradedJet
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)

private theorem app_productSub {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (productSub A) = productSub (M := N) fun j => φ.app Unit (A j) := by
  simp only [productSub, ← Finset.inf_univ_eq_iInf, SubmoduleModel.Hom.app_finset_inf]
  exact Finset.inf_congr rfl fun j _ => φ.comapComm _ _

private theorem app_iSup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, SubmoduleModel.Hom.app_finset_sup]

theorem gradedJetSpace_map (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (c' : CellDecomposition N)
    (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).gradedJetSpace g c' = φ.app Unit (𝔟.gradedJetSpace g c) := by
  have hR : IsIntegerStep (FiniteRankModel.mapFiltration φ hφ c.z) c.R :=
    ⟨fun a => by simp only [FiniteRankModel.isoTransfer_step, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [gradedJetSpace_congr hg _ (c := ⟨_, _, c.R, FiniteRankModel.isoTransfer_equiv φ hφ c.of_equiv2, hR⟩) hz hz', SaturatedFamily.gradedJetSpace,
      SaturatedFamily.gradedJetSpace, app_iSup]
  refine iSup_congr fun j => ?_
  simp only [SaturatedFamily.leadingCoefficientSpace, φ.app_inf, φ.app_sup, φ.mapComm, app_productSub, SaturatedFamily.jets_hom _ φ hφ,
      FiniteRankModel.isoTransfer_step]
end Hom

private theorem integer_step_scaled_interval {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    intStep ((q : ℝ≥0) • z) k = intStep z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [intStep, intStep, Filtration2.smul_step_of_ne_zero (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem arithmeticAction_representative {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : act2 M.W (representativeOrZero K q r e) x j = x k := by
  rw [arithmeticAction_apply, Finset.sum_eq_single k (fun i _ hi => by
    simp [representativeOrZero, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [representativeOrZero, h]

private theorem subsample_mem_jets (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (StructuralData.pull q (𝔟.jets g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.jets g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : StructuralData.pull q (𝔟.jets g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← SaturatedFamily.map_trunc_jets 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [trunc_action_eq_restrict hn]
  exact arithmeticAction_representative x _ (f i) (by simp [hf])

theorem gradedJetSpace_pull (𝔟 : SaturatedFamily M) (c : CellDecomposition M) (Λ : FrobeniusData K) (s : OnePoint K) :
    (𝔟.pull Λ).gradedJetSpace (chartMatrix s) (c.smul Λ.q) = 𝔟.gradedJetSpace (chartMatrix (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (chartMatrix t).det ≠ 0 := fun t => by simp [det_chartMatrix]
  have hq := Λ.q_pos
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ (by rw [dim_gradedJetSpace (hg _), dim_gradedJetSpace (hg _), (𝔟.pull_degree_eq Λ).1])
  rw [gradedJetSpace_eq_iSup_intStep, gradedJetSpace_eq_iSup_intStep]
  refine iSup_le fun j => Sub.le_of_toSubmodule_le fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := mem_leadingCoefficientSpace.1 hw.1
  have hs : w ∈ (intStep ((Λ.q : ℝ≥0) • c.z') _).toSubmodule2 := hw.2
  have h1 := Sub.toSubmodule_mono (leadingCoeffSpace_le_intStep _ _ _ j) hw.1
  dsimp only [CellDecomposition.smul] at hxj hs h1
  rw [SaturatedFamily.jets_pull_chart] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [CellDecomposition.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := subsample_mem_jets (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have hIdxEq : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.toSubmodule_mono (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.mem_inf_toSubmodule.2 ⟨mem_leadingCoefficientSpace.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [CellDecomposition.smul] at this
      rwa [integer_step_scaled_interval c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [hIdxEq]
      rwa [integer_step_scaled_interval c.int hq (c.R - j' + 1)] at hxj
    · rwa [integer_step_scaled_interval c.boundedBy_dual hq (-(c.R - j'))] at hs
  ·
    rw [integer_step_scaled_interval c.int hq (c.R - j' - 1 + 1)] at h1
    rw [integer_step_scaled_interval c.boundedBy_dual hq (-(c.R - j' - 1))] at hs
    exact eq_zero_of_mem_separated_steps h1 hs ▸ zero_mem _

end LocalModels.GradedJet
end AuxiliaryTheory
