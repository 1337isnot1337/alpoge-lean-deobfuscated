/- Reading edition
Establishes Gram pairing inequalities for fibre interpolations and projective filtrations,
showing generic fibres commute with box sums in flat subcones and filtration scores are
superadditive.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles
import P.AuxiliaryBounds.C.CATZeroProjectiveLimitBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

private theorem sum_gram_le_fibre_interp (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, pairing2 (z v) u ≤ pairing2 (fibreInterp p N z s) u := by
  have h := sum_gram_le_supportFiberLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
    (embed2 (K := PrimeFieldClosure p) p s) u
  rw [Finset.sum_map] at h
  simpa only [ImportedGap.invFun_projective_embedding, fibreInterp] using h

private theorem flat_subcone_foldr_mem_gram {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X} (hCone5 : FlatSubcone 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ pairing2 x (l.foldr (· ⊞₂ ·) 0) = (l.map (pairing2 x)).sum
  | [], _ => ⟨hCone5.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := flat_subcone_foldr_mem_gram hCone5 hx l fun w hw => hl w (by simp [hw])
    refine ⟨hCone5.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [hCone5.add y hy _ hm x hx, he]

private theorem sum_gram_le_foldr {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (z : X) :
    ∀ l : List X, (l.map (pairing2 z)).sum ≤ pairing2 z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (sum_gram_le_foldr z l)).trans (inner_box_left_of_compatible z y _)

theorem filtration_generic_fiber_eq (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (hEval6 N z).eval2 (embed2 (K := PrimeFieldClosure p) p s) = fibreInterp p N z s := by
  rw [hEval6, generic_fiber_projective_limit]
  rfl

theorem projective_filtration_supporting (z : OnePoint (ZMod p) → M.F) :
    ProjectiveFiltration.IsSupportingFiltration (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (hEval6 N z) :=
  projective_limit_condition p _ _

theorem sum_gram_le_constant_lift (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, pairing2 (z w) u ≤ pairing2 (ProjectiveFiltration.constantLift _ u) (hEval6 N z) := by
  have H := (projective_filtration_supporting N z).le (ProjectiveFiltration.constantLift _ u) (by simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift])
  rw [ProjectiveFiltration.filtrationScore_constantLift, Finset.sum_map] at H
  simpa only [ImportedGap.invFun_projective_embedding] using H

theorem norm_sq_add_gram_le_score (z r : OnePoint (ZMod p) → M.F) :
    norm2 (hEval6 N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, pairing2 (z w) (r v) ≤
      ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂
        r (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (hEval6 N z) := by
  have e := (projective_filtration_supporting N z).eq
  unfold ProjectiveFiltration.filtrationScore at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [ImportedGap.invFun_projective_embedding] at e ⊢
  have key : ∀ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) (hEval6 N z) + ∑ w ∈ N, pairing2 (z w) (r v) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v ⊞₂ r v) (hEval6 N z) := fun v _ =>
    (add_le_add (le_refl _) (sum_gram_le_constant_lift N z (r v))).trans (ProjectiveFiltration.local_pairing_add_limit_le _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem fibre_interp_norm_sq_add_le_gram (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, pairing2 (z w) (r v) ≤ pairing2 (fibreInterp p N z s) (fibreInterp p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := norm_sq_add_gram_le_score N z r
  have h2 : ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂
      r (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (hEval6 N z) ≤ pairing2 (hEval6 N z) (hEval6 N fun v => z v ⊞₂ r v) :=
    (projective_filtration_supporting N fun v => z v ⊞₂ r v).le (hEval6 N z) (projective_filtration_supporting N z).fin
  have h3 := ProjectiveFiltration.gram_le_gram_genericFiber (hEval6 N z) (hEval6 N fun v => z v ⊞₂ r v) (embed2 (K := PrimeFieldClosure p) p s)
  rw [filtration_generic_fiber_eq, filtration_generic_fiber_eq] at h3
  have h4 : norm2 (fibreInterp p N z s) = norm2 (hEval6 N z) := by rw [← filtration_generic_fiber_eq N z s, ProjectiveFiltration.normFromZero_genericFiber]
  rw [h4]
  linarith

theorem double_sum_gram_le_filtration (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, pairing2 (z v) (z' w) ≤ pairing2 (hEval6 N z) (hEval6 N z') := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) :=
    Infinite.of_injective (fun x : PrimeFieldClosure p => (x : OnePoint (PrimeFieldClosure p))) OnePoint.coe_injective
  have hGramDoubleSumBound : ∀ s : OnePoint (PrimeFieldClosure p), ∑ v ∈ N, ∑ w ∈ N, pairing2 (z v) (z' w) ≤
      pairing2 ((hEval6 N z).eval2 s) ((hEval6 N z').eval2 s) := by
    intro s
    simp only [hEval6, generic_fiber_projective_limit]
    refine le_trans ?_ (sum_gram_le_supportFiberLimit p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [ImportedGap.invFun_projective_embedding]
    have h := sum_gram_le_supportFiberLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [ImportedGap.invFun_projective_embedding] at h
    rw [Finset.sum_congr rfl fun w _ => inner_comm (z v) (z' w), inner_comm (z v)]
    exact h
  exact ge_of_tendsto (ProjectiveFiltration.tendsto_gram_genericFiber _ _) (Filter.Eventually.of_forall hGramDoubleSumBound)

private theorem generic_fiber_zero (s : OnePoint (PrimeFieldClosure p)) : (0 : FrobeniusProjectiveFiltration p M).eval2 s = 0 := by
  simpa using ProjectiveFiltration.eval_smul_of_ne_zero (0 : FrobeniusProjectiveFiltration p M) s 0

private theorem generic_fiber_foldr_box {ι : Type} (t : Finset ι) (ξ : ι → FrobeniusProjectiveFiltration p M) (s : OnePoint (PrimeFieldClosure p)) {𝒦 : Set M.F}
    (hCone5 : FlatSubcone 𝒦) (hK : ∀ i ∈ t, (ξ i).eval2 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → pairing2 ((ξ i).eval2 s) ((ξ j).eval2 s) ≤ pairing2 (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).eval2 s = (l.map fun i => (ξ i).eval2 s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using generic_fiber_zero s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := generic_fiber_foldr_box t ξ s hCone5 hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [ProjectiveFiltration.genericFiber_box_of_gram_le _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).eval2 s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(flat_subcone_foldr_mem_gram hCone5 (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (sum_gram_le_foldr (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem generic_fiber_box_sum {ι : Type} (t : Finset ι) (ξ : ι → FrobeniusProjectiveFiltration p M) (s : OnePoint (PrimeFieldClosure p))
    (hExistsCompact : ∃ 𝒦 : Set M.F, FlatSubcone 𝒦 ∧ ∀ i ∈ t, (ξ i).eval2 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → pairing2 ((ξ i).eval2 s) ((ξ j).eval2 s) ≤ pairing2 (ξ i) (ξ j)) :
    (coneSum t ξ).eval2 s = coneSum t fun i => (ξ i).eval2 s := by
  obtain ⟨𝒦, hCone5, hK⟩ := hExistsCompact
  exact generic_fiber_foldr_box t ξ s hCone5 hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem score_foldr_superadditive {ι : Type} (ξ : ι → FrobeniusProjectiveFiltration p M) (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).HasFiniteDegree2) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).HasFiniteDegree2 ∧
        (l.map fun i => ProjectiveFiltration.filtrationScore N' z (ξ i)).sum ≤ ProjectiveFiltration.filtrationScore N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (0 : M.F)).HasFiniteDegree2 := by simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift]
    have hf : (0 : FrobeniusProjectiveFiltration p M).HasFiniteDegree2 := by simpa using ProjectiveFiltration.HasFiniteDegree2.smul h0 0
    refine ⟨hf, ?_⟩
    have hd := ProjectiveFiltration.filtrationScore_smul N' z 0 (0 : FrobeniusProjectiveFiltration p M)
    simp only [MetricCone.zero_smul2, NNReal.coe_zero, zero_mul] at hd
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact le_of_eq hd.symm
  | a :: l, hl => by
    obtain ⟨hf, hd⟩ := score_foldr_superadditive ξ N' z l fun i hi => hl i (by simp [hi])
    have ha : (ξ a).HasFiniteDegree2 := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨ProjectiveFiltration.HasFiniteDegree2.box ha hf, (add_le_add (le_refl _) hd).trans (ProjectiveFiltration.finiteDegree_box_and_score_le N' z ha hf)⟩

theorem score_box_sum_superadditive {ι : Type} (t : Finset ι) (ξ : ι → FrobeniusProjectiveFiltration p M) (hfin : ∀ i ∈ t, (ξ i).HasFiniteDegree2)
    (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → M.F) :
    (coneSum t ξ).HasFiniteDegree2 ∧ ∑ i ∈ t, ProjectiveFiltration.filtrationScore N' z (ξ i) ≤ ProjectiveFiltration.filtrationScore N' z (coneSum t ξ) := by
  obtain ⟨hf, hd⟩ := score_foldr_superadditive ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem fibre_interp_box_add_const {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : pairing2 V (fibreInterp p N z s) ≤ ∑ v ∈ N, pairing2 V (z v)) :
    fibreInterp p N (fun v => z v ⊞₂ V) s = fibreInterp p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := exists_asymptotic_fibre_transfer (p := p) V
  have e1 := hbot N z s hV
  have u1 : norm2 (fibreInterp p N (fun v => z v ⊞₂ V) s) ≤ norm2 (fibreInterp p N (fun v => d.toFiltration3 (z v ⊞₂ V)) s) :=
    norm_support_fiber_le_of_map p _ _ _ d _
  have hFiltrationBox : ∀ v, d.toFiltration3 (z v ⊞₂ V) = d.toFiltration3 (z v) ⊞₂ (1 : ℝ≥0) • d.toFiltration3 V := fun v => by
    simpa using hd.transfer_add_smul (z v) 1
  have hFibreInterpBox : fibreInterp p N (fun v => d.toFiltration3 (z v ⊞₂ V)) s = fibreInterp p N (fun v => d.toFiltration3 (z v)) s ⊞₂ k • d.toFiltration3 V := by
    simp only [hFiltrationBox]
    have hk' := support_fiber_add_smul p (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => d.toFiltration3 (z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))
      (embed2 (K := PrimeFieldClosure p) p s) hd.of_equiv2 (fun v _ => hd.eval_pairing_cancels _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have hFilteredNormEq : norm2 (fibreInterp p N (fun v => d.toFiltration3 (z v)) s ⊞₂ k • d.toFiltration3 V) = norm2 (fibreInterp p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.transfer_add_smul, d.normOf_transfer]
  have hFibreInterpNormLe : norm2 (fibreInterp p N (fun v => z v ⊞₂ V) s) ≤ norm2 (fibreInterp p N z s ⊞₂ k • V) := by
    rw [← hFilteredNormEq, ← hFibreInterpBox]
    exact u1
  have t1 := fibre_interp_norm_sq_add_le_gram N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := sum_gram_le_fibre_interp N (fun v => z v ⊞₂ V) s V
  have hGramBoxLower : ∀ v ∈ N, pairing2 V (z v) + norm2 V ^ 2 ≤ pairing2 (z v ⊞₂ V) V := fun v _ => by
    rw [inner_comm (z v ⊞₂ V), ← inner_self V]
    exact inner_box_left_of_compatible V (z v) V
  have hGramSumLower := Finset.sum_le_sum hGramBoxLower
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hGramSumLower
  have hsq : norm2 (fibreInterp p N z s ⊞₂ k • V) ^ 2 =
      norm2 (fibreInterp p N z s) ^ 2 + (k : ℝ) ^ 2 * norm2 V ^ 2 + 2 * (k * pairing2 V (fibreInterp p N z s)) := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm]
    ring
  have hsym : ∑ w ∈ N, pairing2 (z w) V = ∑ w ∈ N, pairing2 V (z w) := Finset.sum_congr rfl fun w _ => inner_comm _ _
  have hKNonneg : (0 : ℝ) ≤ k := k.2
  refine eq_add_of_norm_le hFibreInterpNormLe ?_
  rw [hsq, inner_smul_right2, inner_comm (fibreInterp p N (fun v => z v ⊞₂ V) s) (fibreInterp p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ hKNonneg
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (hGramSumLower.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : ResidueClosureModel p} [W.IsDense]

theorem fibre_interp_independent_shift {Γ Δ : Type} {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : InFixedPolar x)
    (hx₁ : Invariant2 Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z₂ (y v)) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ fibreInterp p N y s := by
  have hfix : Invariant2 Z₂ (fibreInterp p N y s) := by
    refine TensorConstruction.fixed_by_stabilizer_support_fiber_limit (fun v hWitness => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
    simpa only [ImportedGap.invFun_projective_embedding] using hy w hw
  have h0 : pairing2 x (fibreInterp p N y s) = 0 := gram_eq_zero_of_indep hi hx hx₁ hfix
  have hV : pairing2 x (fibreInterp p N y s) ≤ ∑ v ∈ N, pairing2 x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v hWitness => gram_eq_zero_of_indep hi hx hx₁ (hy v hWitness)]
  have e := fibre_interp_box_add_const N s hV
  rw [box_comm] at e
  simpa only [box_comm x] using e

end ZeroEstimates.Cone
