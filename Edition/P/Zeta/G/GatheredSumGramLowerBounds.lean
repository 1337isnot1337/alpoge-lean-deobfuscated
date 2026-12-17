/- Reading edition
Bounds pairings of gathered families below by `-(Z ^ k)⁻¹` under size, cardinality,
and joint uniformity hypotheses, with the same bound after reduction. The proof uses
superadditivity of pairings over finite box sums and an error estimate
`e * T ^ 2 * Z ^ (k + 2 * κ) ≤ 1`. Two perturbation lemmas control a pairing when the
second argument moves. Warnings: `nondegenerate_of_joint` concludes `Uniform2`, and
`abs_sq_sub_sq_le2` and `gram_lower_bound_of_dist_le2` carry meaningless suffixes.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.G.GatheredProfileGeometry
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GatheredGramBounds

theorem sum_gram_le_gram_box_sum {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (t : Finset σ)
    (f : σ → X) (z : X) : ∑ q ∈ t, pairing2 (f q) z ≤ pairing2 (coneSum t f) z := by
  have key : ∀ l : List σ, (l.map fun q => pairing2 (f q) z).sum ≤ pairing2 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := inner_box_left_of_compatible z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [inner_comm z (f q), inner_comm z, inner_comm z] at h
      linarith
  have e : ∑ q ∈ t, pairing2 (f q) z = (t.toList.map fun q => pairing2 (f q) z).sum := by
    exact (Finset.sum_map_toList t _).symm
  rw [e]
  exact key t.toList

theorem nondegenerate_of_joint (E : ZeroDensityData2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ}
    [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (h : E.jointlyNondegenerate X) (i : ν) : Uniform2 (X i) :=
  AuxiliaryTheory.PrimeCoordinates.Uniform2.comp h (f := fun x : (∀ j, ResidueVector E.w.D (q j)) => x i)
    (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun j => ResidueVector E.w.D (q j)) i) (Function.surjective_eval i))

theorem error_mul_sq_mul_pow_le_one (E : ZeroDensityData2 L) (k κ : ℕ) (hE : E.withinBounds (k + 2 * κ + 2)) :
    E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ 1 := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have he0 := E.sc.tPowInvPos
  have hZT : E.Z ≤ E.sc.T := by
    have h1 : E.Z ≤ E.Z ^ (k + 2 * κ + 2) := le_self_pow₀ (by linarith) (by omega)
    exact le_trans h1 hE.2.1
  have h1 : E.Z ^ (k + 2 * κ) ≤ E.sc.T ^ (k + 2 * κ) := pow_le_pow_left₀ (by linarith) hZT _
  have h2 : E.sc.T ^ (k + 2 * κ + 2) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ (by linarith) hE.1
  have h3 : E.sc.e * E.sc.T ^ E.depth6 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 2 * κ) := by gcongr
    _ = E.sc.e * E.sc.T ^ (k + 2 * κ + 2) := by ring
    _ ≤ E.sc.e * E.sc.T ^ E.depth6 := by gcongr
    _ ≤ 1 := h3

theorem gathered_sum_gram_lower_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → GaloisWeightFamily L)
      (b : ι' → GaloisWeightFamily L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (Y : ∀ j, SampleDomain → ResidueVector E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      (∀ j, E.SizeParams m (b j) (q' j)) → E.jointlyNondegenerate X → E.jointlyNondegenerate Y →
      -(E.Z ^ k)⁻¹ ≤ pairing2 (E.combinedOutput a q X) (E.combinedOutput b q' Y) := by
  intro κ k
  refine ⟨k + 2 * κ + 2, ?_⟩
  intro E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa hFb hX hY
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hg : ∀ i j, -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 (E.ℛ.evalOrZero (a i) (q i) (X i)) (E.ℛ.evalOrZero (b j) (q' j) (Y j)) := by
    intro i j
    have hChainA : ShiftChainCondition E.w E.sc E.depth6 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.width_params_exist, E.hAdmit, (hFa i).2.2.2.1⟩
    have hChainB : ShiftChainCondition E.w E.sc E.depth6 E.B m (b j) :=
      ⟨(hFb j).1, (hFb j).2.1, E.g, E.width_params_exist, E.hAdmit, (hFb j).2.2.2.1⟩
    exact ZetaTheory.RealizationSystem.gram_gather_gather_lower_bound E.ℛ hc1 hChainA hChainB (hFa i).2.2.2.2 (hFb j).2.2.2.2
      (nondegenerate_of_joint E X hX i) (nondegenerate_of_joint E Y hY j)
  have hGramLowerEach : ∀ i, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      pairing2 (E.ℛ.evalOrZero (a i) (q i) (X i)) (E.combinedOutput b q' Y) := by
    intro i
    have h := sum_gram_le_gram_box_sum Finset.univ (fun j => E.ℛ.evalOrZero (b j) (q' j) (Y j)) (E.ℛ.evalOrZero (a i) (q i) (X i))
    have hs : ∑ _j : ι', -(E.sc.e * E.sc.T ^ 2) ≤
        ∑ j : ι', pairing2 (E.ℛ.evalOrZero (b j) (q' j) (Y j)) (E.ℛ.evalOrZero (a i) (q i) (X i)) :=
      Finset.sum_le_sum fun j _ => by rw [inner_comm]; exact hg i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [inner_comm]
    show _ ≤ pairing2 (coneSum Finset.univ fun j => E.ℛ.evalOrZero (b j) (q' j) (Y j)) _
    linarith
  have hGramLowerSum : -((Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
      pairing2 (E.combinedOutput a q X) (E.combinedOutput b q' Y) := by
    have h := sum_gram_le_gram_box_sum Finset.univ (fun i => E.ℛ.evalOrZero (a i) (q i) (X i)) (E.combinedOutput b q' Y)
    have hs : ∑ _i : ι, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        ∑ i : ι, pairing2 (E.ℛ.evalOrZero (a i) (q i) (X i)) (E.combinedOutput b q' Y) :=
      Finset.sum_le_sum fun i _ => hGramLowerEach i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    show _ ≤ pairing2 (coneSum Finset.univ fun i => E.ℛ.evalOrZero (a i) (q i) (X i)) _
    linarith
  have hZBound := error_mul_sq_mul_pow_le_one E k κ hE
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.tPowInvPos; positivity
  have hZPowPos : 0 < E.Z ^ k := by positivity
  have hcc : (Fintype.card ι : ℝ) * (Fintype.card ι' : ℝ) ≤ E.Z ^ κ * E.Z ^ κ :=
    mul_le_mul hι hι' (by positivity) (by positivity)
  have hCardProdErrorLeInvZPow : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc hε0
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right hZBound hZPowPos.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

theorem mapped_sum_gram_lower_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → GaloisWeightFamily L)
      (b : ι' → GaloisWeightFamily L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (Y : ∀ j, SampleDomain → ResidueVector E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      (∀ j, E.SizeParams m (b j) (q' j)) → E.jointlyNondegenerate X → E.jointlyNondegenerate Y →
      -(E.Z ^ k)⁻¹ ≤ pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput b q' Y)) := by
  intro κ k
  obtain ⟨c, h⟩ := gathered_sum_gram_lower_bound (L := L) κ k
  refine ⟨c, fun E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa hFb hX hY => ?_⟩
  have h1 := h E hE m a b q q' X Y hι hι' hFa hFb hX hY
  have h2 := ZeroEstimates.Field.ReductionData6.inner_le_inner_reduce E.S.res (E.combinedOutput a q X) (E.combinedOutput b q' Y)
  exact le_trans h1 h2

theorem abs_sq_sub_sq_le2 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem gram_lower_bound_of_dist_le2 {X : Type*} [MetricSpace X] [MetricCone X] {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    pairing2 x y - δ * (norm2 x + 2 * norm2 y + δ) ≤ pairing2 x y' := by
  have hn : |norm2 y - norm2 y'| ≤ δ := by
    unfold norm2; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ norm2 x := dist_nonneg
  have hy : 0 ≤ norm2 y := dist_nonneg
  have h1 := abs_sq_sub_sq_le2 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := abs_sq_sub_sq_le2 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ norm2 x + norm2 y := by
    unfold norm2; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (norm2 x + norm2 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold pairing2
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold norm2 at e1 e2 ⊢
  nlinarith [e1, e2]

end GatheredGramBounds

end ZetaTheory.ZeroDensityData2

end
