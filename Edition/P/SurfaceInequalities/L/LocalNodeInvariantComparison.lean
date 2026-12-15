/- Reading edition
Identifies the spread penalty with the piecewise function ρ and shows ρ is monotone. It
then counts non-smooth geometric points through thickened node data to prove that the
local node invariants of models agree.
-/

import P.SurfaceInequalities.S.StableModelDifferentialCharts
import P.SurfaceInequalities.M.ModelNodeCountCharacterization

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurveData TopologicalSpace
open scoped TensorProduct

namespace local_invariants_proof
open IsLocalRing WeightedCopyFamily

theorem spreadPenalty_eq_rho (g : ℕ) (s : ℝ) : rescalingBound g s = genusBound3 g s := by
  unfold rescalingBound genusBound3
  refine if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl ?_
  ring

theorem genus_bound_mono {g : ℕ} (hg : 2 ≤ g) {s s' : ℝ} (h : s ≤ s') : genusBound3 g s ≤ genusBound3 g s' := by
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold genusBound3
  split_ifs with h1 h3 h3
  · linarith
  · have : ((g : ℝ) - 1) ^ 2 / (3 * s') ≤ g - 1 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · linarith
  · have : ((g : ℝ) - 1) ^ 2 / (3 * s') ≤ ((g : ℝ) - 1) ^ 2 / (3 * s) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    linarith

variable {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A E]
  [IsFractionRing A E] {C : SmoothCurveData E} [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
  {f : 𝒳 ⟶ Spec (.of A)} {i : C.X ⟶ 𝒳}

omit [Algebra A C.field] [IsScalarTower A E C.field] in
theorem finite_nodes_and_exists_thickness (hN : NodeIdentities2) (hM : IsAdaptedModel C f i) : Finite (Node2 f (maximalIdeal A)) ∧ ∃ localDegree5 : 𝒳 → ℕ,
    (∀ y, 0 < localDegree5 y ∧ ((f.stalkMap y).hom.FormallySmooth → localDegree5 y = 1) ∧
      (¬(f.stalkMap y).hom.FormallySmooth → IsThick2 f (maximalIdeal A) y (localDegree5 y))) ∧
    ∀ q : Node2 f (maximalIdeal A), ¬(f.stalkMap (pointImage q.1.1)).hom.FormallySmooth ∧ localDegree5 (pointImage q.1.1) = q.1.2 := by
  obtain ⟨hn, hf⟩ := hN E A C 𝒳 f i hM
  refine ⟨Finite.of_injective _ (sigma_mk_injective (β := fun P : PrimeSpectrum A => Node2 f P.asIdeal)
    (i := ⟨maximalIdeal A, inferInstance⟩)), ?_⟩
  have H : ∀ y, ∃ m, 0 < m ∧ ((f.stalkMap y).hom.FormallySmooth → m = 1) ∧
      (¬(f.stalkMap y).hom.FormallySmooth → IsThick2 f (maximalIdeal A) y m) := by
    intro y
    by_cases hy : (f.stalkMap y).hom.FormallySmooth
    · exact ⟨1, one_pos, fun _ => rfl, fun h => absurd hy h⟩
    · obtain ⟨m, hm⟩ := (hn y).1.mp hy
      have h0 : (f y).asIdeal ≠ ⊥ := fun h0 => by
        obtain ⟨π, h1, h2, -⟩ := hm
        have h3 : π = 0 := Ideal.mem_bot.mp (h0 ▸ h1)
        exact h2 (h3 ▸ Ideal.zero_mem _)
      have h1 : (f y).asIdeal = maximalIdeal A := eq_maximalIdeal (Ideal.IsPrime.isMaximal (f y).isPrime h0)
      exact ⟨m, ((hn y).2 m hm).1, fun h => absurd h hy, fun _ => h1 ▸ hm⟩
  choose localDegree5 hProd using H
  refine ⟨localDegree5, hProd, fun q => ?_⟩
  have h1 : (f (pointImage q.1.1)).asIdeal = maximalIdeal A := model_node_count_proof.node_closed_point_image_as_ideal q
  have ht : IsThick2 f (f (pointImage q.1.1)).asIdeal (pointImage q.1.1) q.1.2 := by
    rw [h1]
    exact q.2.2
  have hs := (hn _).1.mpr ⟨_, ht⟩
  refine ⟨hs, ((hn _).2 _ ht).2.1 _ ?_⟩
  rw [h1]
  exact (hProd _).2.2 hs

theorem exists_nonsmooth_points_embedding_nodes (hP : PointBounds2) (hM : IsAdaptedModel C f i) (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A)) :
    ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (pointImage p)).hom.FormallySmooth} ↪
      Node2 f (maximalIdeal A), ∀ p, pointImage (e p).1.1 = pointImage p.1 := by
  by_cases h0 : (pointImage o).asIdeal = ⊥
  · obtain ⟨e, -⟩ := hP E A C 𝒳 f i hM k o _ rfl
    have : IsEmpty {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (pointImage p)).hom.FormallySmooth} := ⟨fun p => by
      obtain ⟨π, h1, h2, -⟩ := (e p).2.2
      rw [h0, Ideal.mem_bot] at h1
      exact h2 (h1 ▸ Ideal.zero_mem _)⟩
    exact ⟨Function.Embedding.ofIsEmpty, fun p => this.elim p⟩
  · have h1 : pointImage o = (⟨maximalIdeal A, inferInstance⟩ : PrimeSpectrum A) :=
      PrimeSpectrum.ext (eq_maximalIdeal (Ideal.IsPrime.isMaximal (pointImage o).isPrime h0))
    obtain ⟨e, he⟩ := hP E A C 𝒳 f i hM k o ⟨maximalIdeal A, inferInstance⟩ h1
    exact ⟨e, he⟩

theorem exists_node_of_not_formally_smooth (hP : PointBounds2) (hM : IsAdaptedModel C f i) (y : 𝒳) (hy : ¬(f.stalkMap y).hom.FormallySmooth) :
    ∃ q : Node2 f (maximalIdeal A), pointImage q.1.1 = y := by
  let p : Spec (.of (𝒳.residueField y)) ⟶ 𝒳 := 𝒳.fromSpecResidueField y
  have hp : pointImage p = y := Scheme.fromSpecResidueField_apply y _
  obtain ⟨e, he⟩ := exists_nonsmooth_points_embedding_nodes hP hM _ (p ≫ f)
  exact ⟨e ⟨p, rfl, by rwa [hp]⟩, (he _).trans hp⟩

theorem sum_nonsmooth_points_le_node_finsum {β : Type} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] (hP : PointBounds2)
    (hM : IsAdaptedModel C f i) [Finite (Node2 f (maximalIdeal A))] (G : 𝒳 → β) (G' : Node2 f (maximalIdeal A) → β)
    (h0 : ∀ q, 0 ≤ G' q) (hG : ∀ q : Node2 f (maximalIdeal A), G (pointImage q.1.1) ≤ G' q) (k : Type) [Field k]
    (o : Spec (.of k) ⟶ Spec (.of A)) (T : Finset (Spec (.of k) ⟶ 𝒳))
    (hT : ∀ p ∈ T, p ≫ f = o ∧ ¬(f.stalkMap (pointImage p)).hom.FormallySmooth) : ∑ p ∈ T, G (pointImage p) ≤ ∑ᶠ q, G' q := by
  obtain ⟨e, he⟩ := exists_nonsmooth_points_embedding_nodes hP hM k o
  have := Fintype.ofFinite (Node2 f (maximalIdeal A))
  let j : T ↪ Node2 f (maximalIdeal A) := ⟨fun p => e ⟨p.1, hT p.1 p.2⟩, fun p p' h =>
    Subtype.ext (congrArg (·.1) (e.injective h))⟩
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map j))
    fun q _ _ => h0 q)
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 : pointImage (j p).1.1 = pointImage p.1 := he ⟨p.1, hT p.1 p.2⟩
  rw [← h1]
  exact hG _

theorem exists_nonsmooth_points_sum_eq_node_sum {β : Type} [AddCommMonoid β] [Finite (Node2 f (maximalIdeal A))] {localDegree5 : 𝒳 → ℕ}
    (h : ∀ q : Node2 f (maximalIdeal A), ¬(f.stalkMap (pointImage q.1.1)).hom.FormallySmooth ∧ localDegree5 (pointImage q.1.1) = q.1.2)
    (G : 𝒳 → β) : ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of A)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ f = o ∧ ¬(f.stalkMap (pointImage p)).hom.FormallySmooth) ∧
        ∑ p ∈ T, G (pointImage p) = ∑ᶠ q : Node2 f (maximalIdeal A), G (pointImage q.1.1) := by
  have := Fintype.ofFinite (Node2 f (maximalIdeal A))
  let j : Node2 f (maximalIdeal A) ↪ (_ ⟶ 𝒳) := ⟨fun q => q.1.1, fun q q' hq => by
    have hq' : q.1.1 = q'.1.1 := hq
    exact Subtype.ext (Prod.ext hq' (by rw [← (h q).2, ← (h q').2, hq']))⟩
  refine ⟨_, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap A _)), Finset.univ.map j, fun p hp => ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q.2.1, (h q).1⟩
  · rw [Finset.sum_map, finsum_eq_sum_of_fintype]
    rfl

end local_invariants_proof

open local_invariants_proof IsLocalRing WeightedCopyFamily in
theorem local_invariants_proof : NodeAssemblyInput := by
  intro hBase hI _ hN hP hC hT hE F _ _ C l
  have : IsDiscreteValuationRing (LocalData l) := (Scheme.dvr_finite_residue F _ (model_node_count_proof.valuation_subring_ne_top2 l)).1
  have up : ∀ {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (LocalData l))} {i : C.X ⟶ 𝒳}, IsAdaptedModel C f i →
      ∃ (ν : ℕ) (_ : IsIntegral 𝒳), IsBoundedNodalModel C _ ν f i ∧ (ν : ℕ∞) = ENat.card (Node2 f (maximalIdeal _)) := by
    intro 𝒳 f i hM
    have := (finite_nodes_and_exists_thickness hN hM).1
    have h := ENat.card_eq_coe_natCard (Node2 f (maximalIdeal _))
    obtain ⟨_, h'⟩ := (hE F C l 𝒳 f i _).mpr ⟨hM, h.le⟩
    exact ⟨_, ‹_›, h', h.symm⟩
  have localDegree5 : ∀ {𝒳 : Scheme.{0}} [IsIntegral 𝒳] {f : 𝒳 ⟶ Spec (.of (LocalData l))} {i : C.X ⟶ 𝒳}, IsAdaptedModel C f i →
      ∀ {U θ y m} k, IsNodalChart2 f U θ → y ∈ U → IsThick2 f (maximalIdeal _) y m → (DifferentialDivisibilityBound f U θ y k ↔ k ≤ m) :=
    fun hM _ _ _ _ k h1 h2 h3 => hT F _ _ _ _ _ _ _ k (ne_zero_of_nodal_chart hBase hI hM h1) h1 h2 h3
  refine ⟨le_antisymm ?_ ?_, fun hg => ?_, fun m => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · refine le_iInf fun 𝒳 => le_iInf fun f => le_iInf fun i => le_iInf fun hM => ?_
    obtain ⟨ν, _, h1, h2⟩ := up hM
    exact iInf₂_le_of_le ν ⟨𝒳, ‹_›, f, i, h1⟩ h2.le
  · refine le_iInf₂ ?_
    rintro ν ⟨𝒳, _, f, i, h⟩
    obtain ⟨hM, h2⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
    exact iInf_le_of_le 𝒳 (iInf_le_of_le f (iInf₂_le_of_le i hM h2))
  · have h2 : (2 : ℝ) ≤ C.genus2 := by exact_mod_cast hg
    have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ genusBound3 C.genus2 s := fun s hs =>
      le_trans (by rw [genusBound3, ite_eq_left (by linarith)]; linarith) (genus_bound_mono hg hs)
    have down : ∀ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s → ∃ (𝒳 : Scheme.{0})
        (f : 𝒳 ⟶ Spec (.of (LocalData l))) (i : C.X ⟶ 𝒳), IsAdaptedModel C f i ∧
          ∑ᶠ q : Node2 f (maximalIdeal _), (1 / q.1.2 : ℝ) ≤ s := by
      rintro s ⟨ν, 𝒳, _, f, i, m, h, hm, hch, hs⟩
      obtain ⟨hM, -⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
      obtain ⟨_, t, -, ht⟩ := finite_nodes_and_exists_thickness hN hM
      obtain ⟨k, _, o, T, h3, h4⟩ := exists_nonsmooth_points_sum_eq_node_sum ht fun y => (1 / m y : ℝ)
      refine ⟨𝒳, f, i, hM, le_trans ?_ (h4.symm.trans_le (hs k o T h3))⟩
      have := Fintype.ofFinite (Node2 f (maximalIdeal (LocalData l)))
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      refine Finset.sum_le_sum fun q _ => ?_
      obtain ⟨U, θ, h5, hThetaProp3, h7⟩ := hch (pointImage q.1.1)
      exact one_div_le_one_div_of_le (by exact_mod_cast hm _)
        (by exact_mod_cast (localDegree5 hM _ hThetaProp3 h5 q.2.2).mp (h7 _ h5))
    have hs0 : ∀ {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (LocalData l))),
        0 ≤ ∑ᶠ q : Node2 f (maximalIdeal _), (1 / q.1.2 : ℝ) := fun f => finsum_nonneg fun q => by positivity
    refine le_antisymm (csInf_le_csInf ⟨0, ?_⟩ (Set.insert_nonempty _ _) (Set.insert_subset_insert ?_))
      (le_csInf (Set.insert_nonempty _ _) ?_)
    · rintro _ (rfl | ⟨s, hs, rfl⟩)
      · linarith
      · obtain ⟨𝒳, f, i, -, h⟩ := down s hs
        rw [spreadPenalty_eq_rho]
        exact h0 s ((hs0 f).trans h)
    · rintro _ ⟨𝒳, f, i, hM, rfl⟩
      obtain ⟨ν, _, h1, -⟩ := up hM
      obtain ⟨_, t, ht, ht'⟩ := finite_nodes_and_exists_thickness hN hM
      refine ⟨_, ⟨ν, 𝒳, ‹_›, f, i, t, h1, fun y => (ht y).1, fun y => ?_, fun k _ o T h3 => ?_⟩, spreadPenalty_eq_rho _ _⟩
      · obtain ⟨U, θ, h5, hThetaProp3⟩ := h1.2.2.2.1 y
        refine ⟨U, θ, h5, hThetaProp3, fun z hz => ?_⟩
        by_cases hs : (f.stalkMap z).hom.FormallySmooth
        · exact Or.inl ((ht z).2.1 hs)
        · exact (localDegree5 hM _ hThetaProp3 hz ((ht z).2.2 hs)).mpr le_rfl
      · exact sum_nonsmooth_points_le_node_finsum hP hM (fun y => (1 / t y : ℝ)) _ (fun q => by positivity)
          (fun q => by rw [(ht' q).2]) k o T h3
    · have hb : BddBelow (insert (2 * C.genus2 - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (LocalData l)))
          (i : C.X ⟶ 𝒳), IsAdaptedModel C f i ∧ r = genusBound3 C.genus2 (∑ᶠ q : Node2 f (maximalIdeal _), (1 / q.1.2 : ℝ))}) := by
        refine ⟨0, ?_⟩
        rintro _ (rfl | ⟨𝒳, f, i, -, rfl⟩)
        · linarith
        · exact h0 _ (hs0 f)
      rintro _ (rfl | ⟨s, hs, rfl⟩)
      · exact csInf_le hb (Set.mem_insert _ _)
      · obtain ⟨𝒳, f, i, hM, h⟩ := down s hs
        rw [spreadPenalty_eq_rho]
        exact csInf_le_of_le hb (Set.mem_insert_of_mem _ ⟨𝒳, f, i, hM, rfl⟩) (genus_bound_mono hg h)
  · rintro ⟨ν, 𝒳, _, f, i, U, ω, c, h, ha, H⟩
    obtain ⟨hM, -⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
    obtain ⟨_, t, -, ht⟩ := finite_nodes_and_exists_thickness hN hM
    refine ⟨𝒳, f, i, (is_ample_iff_is_stable_of_nodal_cover hBase hI hC hM fun y => ⟨(H y).1, (H y).2.1⟩).mp ha, fun q => ?_⟩
    obtain ⟨h1, h2, h3⟩ := H (pointImage q.1.1)
    exact (localDegree5 hM _ h2 h1 q.2.2).mp ((h3 _ h1).2 (ht q).1)
  · rintro ⟨𝒳, f, i, hS, H⟩
    have hM := hS.1
    obtain ⟨ν, _, h1, -⟩ := up hM
    obtain ⟨U, ω, c, hc⟩ := exists_nodal_cover_with_unit_ratios hBase hI hC hM
    refine ⟨ν, 𝒳, ‹_›, f, i, U, ω, c, h1, (is_ample_iff_is_stable_of_nodal_cover hBase hI hC hM fun y => ⟨(hc y).1, (hc y).2.1⟩).mpr hS,
      fun y => ⟨(hc y).1, (hc y).2.1, fun z hz => ⟨(hc y).2.2 z hz, fun hs => ?_⟩⟩⟩
    obtain ⟨q, rfl⟩ := exists_node_of_not_formally_smooth hP hM z hs
    exact (localDegree5 hM _ (hc y).2.1 hz q.2.2).mpr (H q)
  · rintro ⟨ν, 𝒳, _, f, i, m, U, ω, c, h, H, ha, k, _, o, T, h3, h4⟩
    obtain ⟨hM, -⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
    have := (finite_nodes_and_exists_thickness hN hM).1
    refine ⟨𝒳, f, i, (is_ample_iff_is_stable_of_nodal_cover hBase hI hC hM fun y => ⟨(H y).1, (H y).2.1⟩).mp ha, h4.trans
      (sum_nonsmooth_points_le_node_finsum hP hM m _ (fun q => Nat.zero_le _) (fun q => ?_) k o T h3)⟩
    obtain ⟨h1, h2, h3, -⟩ := H (pointImage q.1.1)
    exact (localDegree5 hM _ h2 h1 q.2.2).mp h3
  · rintro ⟨𝒳, f, i, hS, H⟩
    have hM := hS.1
    obtain ⟨ν, _, h1, -⟩ := up hM
    obtain ⟨U, ω, c, hc⟩ := exists_nodal_cover_with_unit_ratios hBase hI hC hM
    obtain ⟨_, t, ht, ht'⟩ := finite_nodes_and_exists_thickness hN hM
    obtain ⟨k, _, o, T, h3, h4⟩ := exists_nonsmooth_points_sum_eq_node_sum ht' t
    refine ⟨ν, 𝒳, ‹_›, f, i, t, U, ω, c, h1, fun y => ⟨(hc y).1, (hc y).2.1, ?_, (hc y).2.2⟩,
      (is_ample_iff_is_stable_of_nodal_cover hBase hI hC hM fun y => ⟨(hc y).1, (hc y).2.1⟩).mpr hS, k, ‹_›, o, T, h3, ?_⟩
    · by_cases hs : (f.stalkMap y).hom.FormallySmooth
      · exact Or.inl ((ht y).2.1 hs)
      · exact (localDegree5 hM _ (hc y).2.1 (hc y).1 ((ht y).2.2 hs)).mpr le_rfl
    · exact H.trans ((finsum_congr fun q => (ht' q).2.symm).trans h4.symm).le

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
