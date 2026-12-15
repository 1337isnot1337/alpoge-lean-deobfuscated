/- Reading edition
Expresses squared distances of shell points via subspace distances and proves that cell
dimension and weighted energy vary Lipschitz-continuously in the square root of these
distances.
-/

module
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.L.LogMeasureLinearityAndCauchySchwarz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem dist_sq_eq_gram (x y : W.M.F) : dist x y ^ 2 = pairing2 x x + pairing2 y y - 2 * pairing2 x y := by
  simp only [pairing2, dist_self]
  ring

theorem logInner_le_add_sqrt {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h)
    (hBounded13 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) : logInner p f h ≤ logInner p g h + √(logDistSq p g f) * √(logInner p h h) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hd : Measurable fun μ => nndist (g μ) (f μ) := hg.nndist hf
  have hdb : ∃ C : ℝ≥0, ∀ μ, nndist (g μ) (f μ) ≤ C := ⟨B + A, fun μ => by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq]
    push_cast
    have h1 := NNReal.coe_le_coe.2 (hA μ)
    have h2 := NNReal.coe_le_coe.2 (hB μ)
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    rw [abs_le]; constructor <;> linarith⟩
  have key := ZeroEstimates.Cone.ProjectiveApproximation.GeneralPosition2.logInner_cauchy_schwarz (p := p) hd hdb hh hBounded13
  have hLogInnerEq : logInner p (fun μ => nndist (g μ) (f μ)) (fun μ => nndist (g μ) (f μ)) = logDistSq p g f := by
    unfold logInner logDistSq
    congr 1
    funext μ
    rw [coe_nndist, NNReal.dist_eq, ← _root_.sq, sq_abs]
  rw [hLogInnerEq] at key
  have hfGeneral := ZeroEstimates.Cone.ProjectiveApproximation.GeneralPosition2.integrable_mul_of_bounded2 (p := p) hf ⟨A, hA⟩ hh hBounded13
  have hgGeneral := ZeroEstimates.Cone.ProjectiveApproximation.GeneralPosition2.integrable_mul_of_bounded2 (p := p) hg ⟨B, hB⟩ hh hBounded13
  have hdGeneral := ZeroEstimates.Cone.ProjectiveApproximation.GeneralPosition2.integrable_mul_of_bounded2 (p := p) hd hdb hh hBounded13
  have hsub : logInner p f h - logInner p g h ≤ logInner p (fun μ => nndist (g μ) (f μ)) h := by
    unfold logInner
    rw [← integral_sub hfGeneral hgGeneral]
    refine integral_mono (hfGeneral.sub hgGeneral) hdGeneral fun μ => ?_
    show (f μ : ℝ) * h μ - g μ * h μ ≤ (nndist (g μ) (f μ) : ℝ) * h μ
    have h1 : (f μ : ℝ) - g μ ≤ (nndist (g μ) (f μ) : ℝ) := by
      rw [coe_nndist, NNReal.dist_eq, abs_sub_comm]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg (h μ))
    have h3 : ((f μ : ℝ) - g μ) * h μ = (f μ : ℝ) * h μ - g μ * h μ := by ring
    linarith
  linarith

theorem weighted_logInner_sum_le {r : ℕ} (n : ℕ) {a b : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (hBounded13 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (wt : Fin (r + 1) → ℝ) {W : ℝ}
    (hW : ∀ i, |wt i| ≤ W) :
    ∑ i, wt i * ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (a i j)) h ≤
      ∑ i, wt i * ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (b i j)) h +
        (r + 1) * n * W * √(logInner p h h) * √(∑ i, ZeroEstimates.Cone.logDistanceSq p n (b i) (a i)) := by
  have hWindowMeas2 : MeasurableSet (AuxiliaryTheory.CoordinateModels.admissibleWindow p) := by unfold AuxiliaryTheory.CoordinateModels.admissibleWindow; exact measurableSet_Ioo
  have hCutMeas : ∀ c : ProfileFamily r, IsDecreasingTable n c → ∀ i j, Measurable (ZeroEstimates.cut2 p (c i j)) := fun c hc i j =>
    ((hc i).1 j).indicator hWindowMeas2
  have hcb : ∀ c : ProfileFamily r, IsDecreasingTable n c → ∀ i j, ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p (c i j) μ ≤ B := fun c hc i j => by
    obtain ⟨B, hB⟩ := (hc i).2.1
    refine ⟨B, fun μ => ?_⟩
    classical
    unfold ZeroEstimates.cut2
    rw [Set.indicator_apply]
    split_ifs
    exacts [hB j μ, by positivity]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ZeroEstimates.Cone.logDistanceSq p n (b i) (a i) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨C, hC⟩ : ∃ C, C = √(logInner p h h) := ⟨_, rfl⟩
  rw [← hC]
  have hCNonneg : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have hLogDistSqNonneg : ∀ i j, 0 ≤ logDistSq p (ZeroEstimates.cut2 p (b i j)) (ZeroEstimates.cut2 p (a i j)) := fun i j =>
    integral_nonneg fun μ => sq_nonneg _
  have hle : ∀ i, ∀ j ∈ Finset.range n, logDistSq p (ZeroEstimates.cut2 p (b i j)) (ZeroEstimates.cut2 p (a i j)) ≤ X := by
    intro i j hj
    rw [hX]
    calc logDistSq p (ZeroEstimates.cut2 p (b i j)) (ZeroEstimates.cut2 p (a i j)) ≤ ZeroEstimates.Cone.logDistanceSq p n (b i) (a i) :=
          Finset.single_le_sum (f := fun j => logDistSq p (ZeroEstimates.cut2 p (b i j)) (ZeroEstimates.cut2 p (a i j)))
            (fun j _ => hLogDistSqNonneg i j) hj
      _ ≤ ∑ i, ZeroEstimates.Cone.logDistanceSq p n (b i) (a i) :=
          Finset.single_le_sum (f := fun i => ZeroEstimates.Cone.logDistanceSq p n (b i) (a i))
            (fun i _ => Finset.sum_nonneg fun j _ => hLogDistSqNonneg i j) (Finset.mem_univ i)
  have hΔ : ∀ i, ∀ j ∈ Finset.range n,
      |logInner p (ZeroEstimates.cut2 p (a i j)) h - logInner p (ZeroEstimates.cut2 p (b i j)) h| ≤ C * √X := by
    intro i j hj
    have h1 := logInner_le_add_sqrt (p := p) (hCutMeas a ha i j) (hcb a ha i j) (hCutMeas b hb i j) (hcb b hb i j) hh hBounded13
    have h2 := logInner_le_add_sqrt (p := p) (hCutMeas b hb i j) (hcb b hb i j) (hCutMeas a ha i j) (hcb a ha i j) hh hBounded13
    have hs : logDistSq p (ZeroEstimates.cut2 p (a i j)) (ZeroEstimates.cut2 p (b i j)) = logDistSq p (ZeroEstimates.cut2 p (b i j)) (ZeroEstimates.cut2 p (a i j)) := by
      unfold logDistSq; congr 1; funext μ; ring
    rw [hs, ← hC] at h2
    rw [← hC] at h1
    have h3 : √(logDistSq p (ZeroEstimates.cut2 p (b i j)) (ZeroEstimates.cut2 p (a i j))) ≤ √X := Real.sqrt_le_sqrt (hle i j hj)
    have h4 := mul_le_mul_of_nonneg_right h3 hCNonneg
    rw [abs_le]; constructor <;> linarith
  have hWeightedSum : ∀ i, wt i * ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (a i j)) h -
      wt i * ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (b i j)) h ≤ W * (n * (C * √X)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hW i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hW i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hΔ i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hWeightedSum i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem dist_sq_shellPoint_eq (hDataZ : Uniform2 Z) {a b : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) (v : IntegralProjectivePoint) :
    dist (nodeShellPoint S n a Z v) (nodeShellPoint S n b Z v) ^ 2 = ∑ i, ZeroEstimates.Cone.logDistanceSq p n (a i) (b i) := by
  have hE : Uniform2 fun o => Z o 0 := ((nondegenerate_family_iff (E := fun i o => Z o i)).1 hDataZ).1 0
  rw [dist_sq_eq_gram, gram_nodeShellPoint_same S ha ha hDataZ v, gram_nodeShellPoint_same S hb hb hDataZ v, gram_nodeShellPoint_same S ha hb hDataZ v]
  unfold tableGram
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ZeroEstimates.Cone.dist_sq_layered_digit_sum S (ha i) (hb i) hE, dist_sq_eq_gram, ZeroEstimates.Cone.gram_layered_digit_sum S (ha i) (ha i) hE,
    ZeroEstimates.Cone.gram_layered_digit_sum S (hb i) (hb i) hE, ZeroEstimates.Cone.gram_layered_digit_sum S (ha i) (hb i) hE]

theorem exists_cellDim_lipschitz (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ProfileFamily r, IsDecreasingTable n a → IsDecreasingTable n b →
    hCellDim p n a ≤ hCellDim p n b + K * √(∑ i, ZeroEstimates.Cone.logDistanceSq p n (b i) (a i)) := by
  refine ⟨(r + 1) * n * 1 * √(logInner p (fun _ => 1) (fun _ => 1)), by positivity, fun a b ha hb => ?_⟩
  have hm : ∀ c : ProfileFamily r, hCellDim p n c =
      ∑ i, (1 : ℝ) * ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (c i j)) (fun _ => 1) := by
    intro c
    unfold hCellDim ZeroEstimates.Cone.mass2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold logIntegral logInner
    simp
  rw [hm a, hm b]
  exact weighted_logInner_sum_le n ha hb measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => 1) fun _ => by simp

theorem exists_rhoEnergy_lipschitz (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ProfileFamily r, IsDecreasingTable n a → IsDecreasingTable n b →
    rhoWeightedEnergy p n a ≤ rhoWeightedEnergy p n b + K * √(∑ i, ZeroEstimates.Cone.logDistanceSq p n (b i) (a i)) := by
  have hWindowMeas2 : MeasurableSet (AuxiliaryTheory.CoordinateModels.admissibleWindow p) := by unfold AuxiliaryTheory.CoordinateModels.admissibleWindow; exact measurableSet_Ioo
  have hh : Measurable (ZeroEstimates.cut2 p fun μ : ℝ => μ.toNNReal) := measurable_real_toNNReal.indicator hWindowMeas2
  have hBounded13 : ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := ⟨(p : ℝ≥0), fun μ => by
    classical
    unfold ZeroEstimates.cut2
    rw [Set.indicator_apply]
    split_ifs with hμ
    · rw [Real.toNNReal_le_iff_le_coe]
      have h2 : μ < p := by simp only [AuxiliaryTheory.CoordinateModels.admissibleWindow, Set.mem_Ioo] at hμ; exact hμ.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      push_cast
      linarith
    · exact by positivity⟩
  refine ⟨(r + 1) * n * r * √(logInner p (ZeroEstimates.cut2 p fun μ : ℝ => μ.toNNReal) (ZeroEstimates.cut2 p fun μ : ℝ => μ.toNNReal)),
    by positivity, fun a b ha hb => ?_⟩
  have hd : ∀ c : ProfileFamily r, rhoWeightedEnergy p n c = ∑ i, (2 * rho2 r i) *
      ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (c i j)) (ZeroEstimates.cut2 p fun μ : ℝ => μ.toNNReal) := by
    intro c
    unfold rhoWeightedEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd a, hd b]
  refine weighted_logInner_sum_le n ha hb hh hBounded13 _ fun i => ?_
  unfold rho2
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hiNonneg : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end ZetaTheory.ProjectiveLineShells.RenamingEquivariance
