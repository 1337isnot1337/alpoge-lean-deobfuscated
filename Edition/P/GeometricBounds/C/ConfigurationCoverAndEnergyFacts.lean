/- Reading edition
Builds fiber products of configuration covers and shows the configuration energy and
logarithmic pairwise distances are bounded weights, assembling the configuration facts
step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open Set Topology

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

section Definability2
variable {X E E' S I I' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace S] [TopologicalSpace I] [TopologicalSpace I']

private theorem isEvenlyCovered_pullback {q : E → S} {y : X → S} (hy : Continuous y) {x : X}
    (h : IsEvenlyCovered q (y x) I) :
    IsEvenlyCovered (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) x I := by
  obtain ⟨hI, U, hxU, hU, hOpen39, H, hH⟩ := h
  have hmem : ∀ z : (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) ⁻¹' (y ⁻¹' U), z.1.1.2 ∈ q ⁻¹' U :=
    fun z => by
      have h1 : y z.1.1.1 ∈ U := z.2
      rw [mem_preimage, ← z.1.2]
      exact h1
  have hTrivCompat : ∀ w : (y ⁻¹' U) × I, y w.1.1 = q (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, y ⁻¹' U, hxU, hU.preimage hy,
    hU.preimage (hy.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), hTrivCompat w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), hTrivCompat w⟩,
              w.1.2⟩⟩ : q ⁻¹' U) = H.symm (⟨y w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · intro; rfl

private theorem isEvenlyCovered_fiberProduct {q : E → S} {q' : E' → S} {s : S}
    (h : IsEvenlyCovered q s I) (h' : IsEvenlyCovered q' s I') :
    IsEvenlyCovered (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) s (I × I') := by
  obtain ⟨hI, U, hsU, hU, hOpen39, H, hH⟩ := h
  obtain ⟨hI', U', hComapOpen, hU', hLogLe2, H', hHReal⟩ := h'
  have hopen : IsOpen ((fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U')) := by
    have : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =
        (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.1) ⁻¹' (q ⁻¹' U) ∩
          (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.2) ⁻¹' (q' ⁻¹' U') := by
      ext p
      simp only [mem_preimage, mem_inter_iff, p.2]
    rw [this]
    exact (hOpen39.preimage (by fun_prop)).inter (hLogLe2.preimage (by fun_prop))
  have hMemPreimage : ∀ p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U'), p.1.1.2 ∈ q' ⁻¹' U' :=
    fun p => by
      have h1 : q p.1.1.1 ∈ U ∩ U' := p.2
      rw [mem_preimage, ← p.1.2]
      exact h1.2
  have hq : ∀ w : (U ∩ U' : Set S) × (I × I'), q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 = w.1.1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  have hq' : ∀ w : (U ∩ U' : Set S) × (I × I'), q' (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1 = w.1.1 := fun w => by
    rw [← hHReal, H'.apply_symm_apply]
  have hc : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.1, p.2.1⟩ : q ⁻¹' U) := by fun_prop
  have hc' : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.2, hMemPreimage p⟩ : q' ⁻¹' U') := by fun_prop
  have hContFst : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') => q p.1.1.1 := by
    exact (continuous_subtype_val.comp (H.continuous.comp hc).fst).congr fun p => hH _
  refine ⟨inferInstance, U ∩ U', ⟨hsU, hComapOpen⟩, hU.inter hU', hopen, ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun p := (⟨q p.1.1.1, p.2⟩, ((H ⟨p.1.1.1, p.2.1⟩).2, (H' ⟨p.1.1.2, hMemPreimage p⟩).2))
        invFun w := ⟨⟨((H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1, (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1),
          (hq w).trans (hq' w).symm⟩, by
            show q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 ∈ U ∩ U'
            rw [hq w]; exact w.1.2⟩
        left_inv p := by
          have he : ((⟨q p.1.1.1, p.2.1⟩, (H ⟨p.1.1.1, p.2.1⟩).2) : U × I) = H ⟨p.1.1.1, p.2.1⟩ :=
            Prod.ext (Subtype.ext (hH ⟨p.1.1.1, p.2.1⟩).symm) rfl
          have hTrivEq : ((⟨q p.1.1.1, p.2.2⟩, (H' ⟨p.1.1.2, hMemPreimage p⟩).2) : U' × I') = H' ⟨p.1.1.2, hMemPreimage p⟩ :=
            Prod.ext (Subtype.ext ((hHReal _).trans p.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, hTrivEq, Homeomorph.symm_apply_apply]
        right_inv w := by
          refine Prod.ext (Subtype.ext (hq w)) ?_
          have h1 := congrArg Prod.snd (H.apply_symm_apply (⟨w.1.1, w.1.2.1⟩, w.2.1))
          have h2 := congrArg Prod.snd (H'.apply_symm_apply (⟨w.1.1, w.1.2.2⟩, w.2.2))
          exact Prod.ext h1 h2
        continuous_toFun :=
          (hContFst.subtype_mk _).prodMk ((H.continuous.comp hc).snd.prodMk (H'.continuous.comp hc').snd)
        continuous_invFun := by fun_prop }
  · intro; rfl

end Definability2

section Operations2
variable {X : Type} [TopologicalSpace X] {n d : ℕ}

private def fiberProductCover (E E' : ConfigurationCover d) : ConfigurationCover d where
  E := {p : E.E × E'.E // E.q p.1 = E'.q p.2}
  q p := E.q p.1.1
  deg := E.deg * E'.deg
  deg_pos := Nat.mul_pos E.deg_pos E'.deg_pos
  covering y hy := (isEvenlyCovered_fiberProduct (E.covering y hy) (E'.covering y hy)).to_isEvenlyCovered_preimage
  card y hy := by
    have himage : Subtype.val '' ((fun p : {p : E.E × E'.E // E.q p.1 = E'.q p.2} => E.q p.1.1) ⁻¹' {y}) =
        (E.q ⁻¹' {y}) ×ˢ (E'.q ⁻¹' {y}) := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_preimage, mem_singleton_iff] at hp
        exact ⟨hp, show E'.q p.1.2 = y from p.2.symm.trans hp⟩
      · rintro ⟨hp, hp'⟩
        simp only [mem_preimage, mem_singleton_iff] at hp hp'
        exact ⟨⟨p, hp.trans hp'.symm⟩, hp, rfl⟩
    rw [← Subtype.val_injective.encard_image, himage, encard_prod, E.card y hy, E'.card y hy]
    push_cast
    rfl

private theorem configurationCover_isAffinePairCover (U : BranchedDomain X n) {y : X → ComplexVec (d + 2)} (hy : U.IsNormalizedConfiguration y) (E : ConfigurationCover (d + 2)) :
    U.IsCoveringOfDegree (E.proj y) E.deg := by
  refine ⟨fun x _ => (isEvenlyCovered_pullback hy.1 (E.covering (y x) (hy.2.1 x).1)).to_isEvenlyCovered_preimage,
    fun x _ => ?_⟩
  have hinj : InjOn (fun z : E.Over y => z.1.2) (E.proj y ⁻¹' {x}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, ConfigurationCover.proj] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : E.Over y => z.1.2) '' (E.proj y ⁻¹' {x}) = E.q ⁻¹' {y x} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, ConfigurationCover.proj] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(x, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage, E.card _ (hy.2.1 x).1]

private theorem bounded_weight_finset_sum (regularFacts2 : RegularFunctionFacts) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {ι : Type*} (s : Finset ι)
    (B : ι → X → ℝ) (h : ∀ i ∈ s, U.IsLogSumOfSquares (B i)) : U.IsLogSumOfSquares (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, hRegularComp, -, hHeightLe, -⟩ := regularFacts2 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using hRegularComp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hHeightLe _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem regular_sub (regularFacts2 : RegularFunctionFacts) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {f g : X → ℂ}
    (hf : U.IsRegularFunction f) (hg : U.IsRegularFunction g) : U.IsRegularFunction fun x => f x - g x := by
  obtain ⟨hPolyRegular, hRegularOps, heq, -⟩ := regularFacts2 n X U hU
  have hc : U.IsRegularFunction fun _ => (-1 : ℂ) := heq _ _ (hPolyRegular (MvPolynomial.C (-1))) fun x _ => by simp
  exact heq _ _ (hRegularOps _ _ hf (hRegularOps _ _ hc hg).2).1 fun x _ => by simp [sub_eq_add_neg]

private theorem sum_norm_sq_pos_of_admissible {U : BranchedDomain X n} {y : X → ComplexVec (d + 2)} (hy : U.IsNormalizedConfiguration y) (x : X) : 0 < normSq2 (y x) := by
  have h1 : ‖y x 1‖ ^ 2 ≤ normSq2 (y x) :=
    Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
  rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
  linarith

private theorem bounded_weight_energy {U : BranchedDomain X n} {y : X → ComplexVec (d + 2)} (hy : U.IsNormalizedConfiguration y) : U.IsLogSumOfSquares (energy y) :=
  ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨sum_norm_sq_pos_of_admissible hy x, rfl⟩⟩

private theorem log_dist_sq_bounded (regularFacts2 : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {y : X → ComplexVec (d + 2)}
    (hy : U.IsNormalizedConfiguration y) {i j : Fin (d + 2)} (hij : i ≠ j) :
    U.IsLogSumOfSquares fun x => Real.log (‖y x i - y x j‖ ^ 2) := by
  refine ⟨1, fun _ x => y x i - y x j, fun _ => regular_sub regularFacts2 U hU (hy.2.2 i) (hy.2.2 j), fun x _ => ?_⟩
  have hsq : MilnorWood2.exists_lattice_matrix_factorization (fun (_ : Fin 1) x => y x i - y x j) x = ‖y x i - y x j‖ ^ 2 := by
    simp [MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2, rfl⟩

private theorem energy_sub_log_dist_nonneg {U : BranchedDomain X n} {y : X → ComplexVec (d + 2)} (hy : U.IsNormalizedConfiguration y) (x : X)
    {i j : Fin (d + 2)} (hij : i ≠ j) : 0 ≤ energy y x - Real.log (‖y x i - y x j‖ ^ 2) + Real.log 2 := by
  have hN := sum_norm_sq_pos_of_admissible hy x
  have ha : 0 < ‖y x i - y x j‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2
  have hSqNormLe : ‖y x i‖ ^ 2 + ‖y x j‖ ^ 2 ≤ normSq2 (y x) := by
    rw [← Finset.sum_pair (f := fun k => ‖y x k‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by positivity
  have hNormSubLe : ‖y x i - y x j‖ ≤ ‖y x i‖ + ‖y x j‖ := norm_sub_le _ _
  have hle : ‖y x i - y x j‖ ^ 2 ≤ 2 * normSq2 (y x) := by
    nlinarith [norm_nonneg (y x i - y x j), sq_nonneg (‖y x i‖ - ‖y x j‖)]
  have hLogLe := Real.log_le_log ha hle
  rw [Real.log_mul two_ne_zero hN.ne'] at hLogLe
  simp only [energy]
  linarith

private theorem doubleLowerThreshold_isDifference (regularFacts2 : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {y : X → ComplexVec (d + 2)}
    (hy : U.IsNormalizedConfiguration y) : U.IsDifferenceOfLogWeights (logSeparationSum y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, energy y, ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i,
    fun x => Real.log (‖y x i - y x j‖ ^ 2),
    bounded_weight_finset_sum regularFacts2 U hU _ _ fun i _ => bounded_weight_finset_sum regularFacts2 U hU _ _ fun j _ => bounded_weight_energy hy,
    bounded_weight_finset_sum regularFacts2 U hU _ _ fun i _ => bounded_weight_finset_sum regularFacts2 U hU _ _ fun j hj =>
      log_dist_sq_bounded regularFacts2 hU hy (Finset.ne_of_mem_erase hj).symm, ?_⟩
  funext x
  simp only [logSeparationSum, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]

private theorem lower_threshold_nonneg {U : BranchedDomain X n} {y : X → ComplexVec (d + 2)} (hy : U.IsNormalizedConfiguration y) : U.Le 0 (logSeparationSum y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, Real.log 2, fun x _ => ?_⟩
  simp only [Pi.zero_apply, logSeparationSum, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    energy_sub_log_dist_nonneg hy x (Finset.ne_of_mem_erase hj).symm

end Operations2

theorem configuration_facts_step : ConfigurationFactsStep := by
  intro l n d X _ U y hU hy
  have regularFacts2 := l.hData27
  refine ⟨bounded_weight_energy hy, doubleLowerThreshold_isDifference regularFacts2 hU hy, lower_threshold_nonneg hy,
    fun V J hRegular => ⟨hy.1, hy.2.1, fun i => hRegular.2.2.2.1 _ (hy.2.2 i)⟩,
    fun E => ⟨continuous_fst.comp continuous_subtype_val, configurationCover_isAffinePairCover U hy E⟩, ?_⟩
  intro X' _ π e hπ hCompRegular
  refine ⟨⟨hy.1.comp hCompRegular, fun x => hy.2.1 (π x), fun i => (l.cover n X X' U π e hU hπ).2.2.2.1 _ (hy.2.2 i)⟩, ?_⟩
  rintro E ⟨E₀, ι, hIotaContinuous, hIotaCompat2, hinj⟩
  refine ⟨fiberProductCover E₀ E, fun z => ⟨(ι z.1.1, z.1.2), (hIotaCompat2 z.1.1).trans z.2⟩, ?_, fun z => hIotaCompat2 z.1.1, ?_⟩
  · exact (((hIotaContinuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · intro z w h
    have hPiEq2 : π z.1.1 = π w.1.1 := congrArg Prod.fst h
    have hzw := congrArg Prod.snd h
    have hι : ι z.1.1 = ι w.1.1 := congrArg (fun p : (fiberProductCover E₀ E).E => p.1.1) hzw
    have hE : z.1.2 = w.1.2 := congrArg (fun p : (fiberProductCover E₀ E).E => p.1.2) hzw
    exact Subtype.ext (Prod.ext (hinj (Prod.ext hPiEq2 hι)) hE)

end ArithmeticCore.MilnorWood2.Normalization2
