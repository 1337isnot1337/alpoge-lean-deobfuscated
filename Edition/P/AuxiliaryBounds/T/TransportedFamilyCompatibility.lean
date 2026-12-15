/- Reading edition
Shows that dimension-preserving maps reflect compatible opposite pairs, that closed sets
containing the unit-scale values of transported families contain all admissible scales,
and that finite types admit disjoint embeddings of ℕ.
-/

module

public import P.PrimeCoordinates.N.NormalizedScalingOfFamilies

public import P.AuxiliaryBounds.S.StepDimensionAndDisjointCopySystems

public import P.AuxiliaryBounds.F.FinitaryReindexingAndTransportedFamilies

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily (pair_cone_extend exists_common_cancellation_set of_equiv2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
export _root_.AuxiliaryTheory.PrimeCoordinates.LogCircle (IsSeparatedSupport exists_scaled_disjoint_copy_family exists_subquotient_orderHom profile_comp_normalized_scaling)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (coordForm_e admissible_coordForm liftArgumentPerm embedForm_coordForm embedVector_e)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.LogCircle

open MetricCone

variable {p : ℕ} [Fact p.Prime]

private theorem compatibleOppositePairs_of_map {M₀ N : FiniteRankModel (PrimeFieldClosure p)} (φ : M₀.Hom N.toSubmoduleModel)
    (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (φ.app Unit S) = FiniteRankModel.size2 S) {J : Type} {x x' : J → M₀.F}
    (h : Filtration2.CompatibleOppositePairs (fun j => FiniteRankModel.mapFiltration φ hφ (x j)) fun j => FiniteRankModel.mapFiltration φ hφ (x' j)) :
    Filtration2.CompatibleOppositePairs x x' := by
  refine ⟨fun j => (FiniteRankModel.isOpposite_mapFiltration_iff φ hφ).1 (h.of_equiv2 j), fun i j => ?_⟩
  have o := (FiniteRankModel.isOpposite_mapFiltration_iff φ hφ).1 (h.of_equiv2 i)
  obtain ⟨k, k'⟩ := h.eval_pairing_cancels i j
  rw [(h.of_equiv2 i).compatible_iff_inner_add_eq_zero, FiniteRankModel.gram_mapFiltration, FiniteRankModel.gram_mapFiltration] at k k'
  exact ⟨(o.compatible_iff_inner_add_eq_zero _).2 k, (o.compatible_iff_inner_add_eq_zero _).2 k'⟩

private theorem F_basisVector {W : ResidueClosureModel p} (D : WeightedSupportData W) {γ : ℝ → NNReal} (hγ : isAdmissibleWeight p γ)
    (n : ℕ) : (D.B LogCircle.all).F γ (e p n) = D.digitCone γ (coord2 p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [tripleForm, e, Finsupp.sum_single_index]

theorem paired_generators_mem_common_cone2 {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) (B' : TransportedFamily p M')
    {𝒦 : Set (M.F × M'.F)} (hCone5 : IsPairedFibreCone 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : isAdmissibleWeight p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (coordForm2 p 0), B'.H γ (coordForm2 p 0)) ∈ 𝒦 := by
  have key := TransportedFamily.pair_cone_extend B B' hCone5 1 0 (fun d hd => hF d fun h0 => hd (by simp [supportBelow, h0]))
    (fun φ hφ _ => by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (coordForm2 p 0) (admissible_coordForm 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) using 3
  rfl

theorem compatibleOppositePairs_basis {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {σ : Type} [Fintype σ] [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) :
    Filtration2.CompatibleOppositePairs (fun j : σ × {γ : ℝ → ℝ≥0 // isAdmissibleWeight p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (coordForm2 p (n j.1)) := by
  obtain ⟨C, -, hmem, hCSpec⟩ := TransportedFamily.exists_common_cancellation_set B (fun α => e p (n α)) (fun α => coordForm2 p (n α))
    (fun α => admissible_coordForm _) (fun α β => by simp [coordForm_e, hn.eq_iff])
  exact ⟨fun j => TransportedFamily.of_equiv2 B j.2.2 (admissible_coordForm _) (by simp [coordForm_e]), fun i j =>
    ⟨hCSpec _ _ i.2.2 _ (hmem _ _ j.2.2).1, hCSpec _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

theorem exists_disjointSupport (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, IsSeparatedSupport t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l => ⟨fun m => Nat.pair (f l) m, fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩,
    fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (Nat.pair_eq_pair.1 h).1.symm))

theorem IsSeparatedSupport.injective_apply_zero {L : Type} {t : L → ℕ ↪ ℕ} (h : IsSeparatedSupport t) :
    Function.Injective fun l => t l 0 := fun a b e =>
  by_contra fun hab => Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : ResidueClosureModel p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : IsSeparatedSupport s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : IsSeparatedSupport t)

include hq hs ht

theorem exists_common_model : ∃ (M₀ : FiniteRankModel.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleModel.Hom W.M.toSubmoduleModel)
    (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (φ.app Unit S) = FiniteRankModel.size2 S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (ψ.app Unit S) = FiniteRankModel.size2 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, CarriedFamily i y) → ∃ x, FiniteRankModel.mapFiltration φ hφ x = y (s α) ∧
      FiniteRankModel.mapFiltration ψ hψ x = (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in Filter.atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), LogCircle.CarriedFamily i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l => y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := LogCircle.exists_common_extension_of_matrixStepDim R
    (Filter.Eventually.of_forall fun _ => Or.inl rfl) fun {ρ κ} _ _ v z a hz => by
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 fun k => hz k).exists
    refine LogCircle.matrixStepDim_eq_of_copies (I := fun α => initialCoordSet p (s α) i)
      (fun α β h => LogCircle.disjoint_initialCoordSet (hs h)) hq
      (g := fun α k => LogCircle.reindex2 ((LogCircle.PreservesIndexedData.nonempty_of_card_le2 i (s α) (t ⟨α, k⟩)).some.renamingGL p))
      (I' := fun α k => initialCoordSet p (t ⟨α, k⟩) i) (fun α k => LogCircle.PreservesIndexedData.move _)
      (fun a b h => LogCircle.disjoint_initialCoordSet (ht h))
      v z a fun k => ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := LogCircle.CarriedFamily.exists_lift4 hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (coneSum Finset.univ) (funext fun l => (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => hR _ (hy.mono fun i hi => Or.inr ⟨α, y, hi, rfl⟩)⟩

theorem exists_model_of_weightedSupport [DecidableEq σ] (D : WeightedSupportData W) :
    ∃ (M₀ : FiniteRankModel.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleModel.Hom W.M.toSubmoduleModel)
    (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (φ.app Unit S) = FiniteRankModel.size2 S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (ψ.app Unit S) = FiniteRankModel.size2 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // isAdmissibleWeight p γ} → M₀.F), Filtration2.CompatibleOppositePairs x x' ∧ ∀ α γ,
      FiniteRankModel.mapFiltration φ hφ (x (α, γ)) = D.digitCone γ.1 (coord2 p (s α 0)) ∧ FiniteRankModel.mapFiltration ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l =>
          D.digitCone (γ.1 ∘ liftArgumentPerm p √(q α)) (coord2 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, hPhiPsiSpec⟩ := exists_common_model (W := W) hq hs ht
  set B := D.B LogCircle.all
  have key : ∀ j : σ × {γ // isAdmissibleWeight p γ}, ∃ z : M₀.F × M₀.F,
      FiniteRankModel.mapFiltration φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      FiniteRankModel.mapFiltration ψ hψ z.1 = (NNReal.sqrt (q j.1))⁻¹ •
        coneSum Finset.univ (fun l => D.digitCone (j.2 ∘ liftArgumentPerm p √(q j.1)) (coord2 p (t ⟨j.1, l⟩ 0))) ∧
      FiniteRankModel.mapFiltration φ hφ z.2 = B.H j.2 (coordForm2 p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := LogCircle.exists_subquotient_orderHom B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := LogCircle.exists_scaled_disjoint_copy_family B (t := fun l : Fin (q α) => t ⟨α, l⟩)
      (fun a b hab => ht (by simpa using hab)) (NNReal.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((NNReal.sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := paired_generators_mem_common_cone2 B₁ B₂ (LogCircle.isPairedFibreCone_graph2 φ ψ hφ hψ)
      (fun d hd => by
        rw [(hB₁ 1 (isAdmissibleWeight.const 1)).1 d, (hB₂ 1 (isAdmissibleWeight.const 1)).1 d hd]
        exact (hPhiPsiSpec α _ (LogCircle.eventually_carriedFamily_F D hd)).imp fun x h => Prod.ext h.1 h.2)
      (fun φ' hφ' => by
        rw [(hB₁ 1 (isAdmissibleWeight.const 1)).2 φ', (hB₂ 1 (isAdmissibleWeight.const 1)).2 φ' hφ']
        exact (hPhiPsiSpec α _ (LogCircle.eventually_carriedFamily_H D hφ')).imp fun x h => Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, embedVector_e], ?_, by rw [hx'.1, (hB₁ γ hγ).2, embedForm_coordForm]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [embedVector_e, ← hcast, F_basisVector D (hcast ▸ profile_comp_normalized_scaling hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j => (z j).1, fun j => (z j).2, compatibleOppositePairs_of_map φ hφ ?_,
    fun α γ => ⟨(hz (α, γ)).1.trans (F_basisVector D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j => FiniteRankModel.mapFiltration φ hφ (z j).1) = _ from funext fun j => (hz j).1,
    show (fun j => FiniteRankModel.mapFiltration φ hφ (z j).2) = _ from funext fun j => (hz j).2.2]
  exact compatibleOppositePairs_basis B (n := fun α => s α 0) (LogCircle.IsSeparatedSupport.injective_apply_zero hs)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
