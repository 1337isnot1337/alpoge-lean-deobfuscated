/- Reading edition
Develops cell maps of measure lattices, including monotonicity, countable suprema,
uniqueness from half-lines via Borel induction, and stability facts linking idempotent
endomorphism ranges with commutation.
-/

module

public import P.PrimeCoordinates.I.IntegerGradingFiltrations
public import P.Auxiliary.C.CompatibleOppositePairsL2Model

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.EndoAlgebra
open AuxiliaryTheory.PrimeCoordinates

section Measurable2
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem preimage_eq_iUnion_range_fibers (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp

theorem measurableSet_preimage_of_fibers (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_eq_iUnion_range_fibers f T]
  exact .iUnion fun k => hm k.1

theorem summable_measureReal_fibers (ν : Measure X) [IsFiniteMeasure ν]
    (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) := by
  refine summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
  rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
  exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [CompleteValuedLattice L] (C : MeasureLattice X L)

theorem cell_mono {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F :=
  C.cell_mono_ae hE hF h.eventuallyLE

theorem cell_iUnion2 {J : Type} [Countable J] {E : J → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  cases isEmpty_or_nonempty J
  · simp [C.cell_empty]
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  rw [← hg.iUnion_comp E, ← hg.iSup_comp fun j => C.cell (E j)]
  exact C.cell_iUnion fun n => hE (g n)

theorem cell_preimage_eq_iSup_fibers (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  refine le_antisymm ?_ (iSup₂_le fun k hk => cell_mono C (hm k) (measurableSet_preimage_of_fibers hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_eq_iUnion_range_fibers f T, cell_iUnion2 C fun k : ↥(T ∩ Set.range f) => hm k.1]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem iSup_cell_fibers_eq_top (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.cellUniv] using (cell_preimage_eq_iSup_fibers C hm hc Set.univ).symm

theorem tendsto_val_compl_cell_preimage (hm : ∀ k, MeasurableSet (f ⁻¹' {k}))
    (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have hs := fun s : Finset β => measurableSet_preimage_of_fibers hm hc (s : Set β)
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t hst =>
    cell_mono C (hs s) (hs t) (Set.preimage_mono (Finset.coe_subset.2 hst))
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = ⊤ :=
    top_unique ((iSup_cell_fibers_eq_top C hm hc).ge.trans (iSup_le fun k => le_iSup_of_le {k} (by simp)))
  have lim := (CompleteValuedLattice.tendsto_val_iSup mono).const_sub (val (⊤ : L))
  rw [top, sub_self] at lim
  refine lim.congr fun s => ?_
  rw [C.valCell _ (hs s).compl, measureReal_compl (hs s), ← C.valCell _ (hs s),
    ← C.valCell _ .univ, C.cellUniv]
end Measurable2

theorem measurableSet_induction_closed_rays {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have g := borel_eq_generateFrom_Ici ℝ
  refine (MeasurableSpace.generateFrom_induction _ (fun s _ => P s ∧ P sᶜ) ?_ ?_ ?_ ?_ E
    (g.le E hE)).1
  · rintro _ ⟨a, rfl⟩ -
    obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
    refine ⟨Ici a, ?_⟩
    rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht]
    exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic (u n)
  · exact ⟨empty, by simpa using univ⟩
  · exact fun t _ h => ⟨h.2, by simpa using h.1⟩
  · refine fun s hs h => ⟨iUnion s (fun n => g.ge _ (hs n)) fun n => (h n).1, ?_⟩
    rw [Set.compl_iUnion]
    exact iInter _ (fun n => (g.ge _ (hs n)).compl) fun n => (h n).2

section Line
variable {L : Type*} [CompleteValuedLattice L]

theorem cell_eq_of_eq_closed_rays {C C' : MeasureLattice ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E := by
  refine measurableSet_induction_closed_rays (P := fun E => C.cell E = C'.cell E) Ici Iic
    (by rw [C.cell_empty, C'.cell_empty]) (by rw [C.cellUniv, C'.cellUniv])
    (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cell_iUnion hE, C'.cell_iUnion hE]; exact iSup_congr h
  · rw [C.cell_iInter hE, C'.cell_iInter hE]; exact iInf_congr h

theorem cell_Iio_eq_iSup_Iic_neg (C : MeasureLattice ℝ L) (a : ℝ) :
    C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
  refine le_antisymm ?_ (iSup₂_le fun b hb => cell_mono C measurableSet_Iic measurableSet_Iio
    fun x hx => Set.mem_Iio.2 (lt_of_le_of_lt hx (by linarith)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht, C.cell_iUnion fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (by linarith [hlt n]) (by simp)
end Line

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {e φ : M.toSubmoduleModel.endomorphismAlgebra}

theorem endoRange_smul_of_ne_zero {a : K} (ha : a ≠ 0) (φ : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (a • φ) = endoRange φ := by
  refine le_antisymm (SubmoduleModel.Sub.endoMap_smul_le a φ (⊤ : M.Sub Unit)) ?_
  have h := SubmoduleModel.Sub.endoMap_smul_le a⁻¹ (a • φ) (⊤ : M.Sub Unit)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h

theorem ext_mul_of_iSup_endoRange_eq_top {J : Type} {π : J → M.toSubmoduleModel.endomorphismAlgebra} (top : ⨆ j, endoRange (π j) = ⊤)
    {u v : M.toSubmoduleModel.endomorphismAlgebra}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← endoRange_eq_bot_iff, endoRange, ← top, FiniteRankModel.endoMap_iSup]
  simp [← endoRange_mul, sub_mul, h, endoRange_eq_bot_iff]

theorem endoMap_le_of_rank_tendsto {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → M.toSubmoduleModel.endomorphismAlgebra} (lim : Tendsto (fun n => FiniteRankModel.growthRate (φ - ψ n)) l (𝓝 0))
    (h : ∀ n, S.mapEnd (ψ n) ≤ T) : S.mapEnd φ ≤ T := by
  refine FiniteRankModel.le_of_eventually_le_sup_dim_tendsto (T := fun n => endoRange (φ - ψ n)) (by simpa only [dim_endoRange] using lim)
    (.of_forall fun n => (add_sub_cancel (ψ n) φ ▸ SubmoduleModel.Sub.mapEnd_add_le (ψ n) (φ - ψ n) S).trans
      (sup_le_sup (h n) (endoMap_le_endoRange _ _)))

theorem commute_of_stab_compl_ranges (he : e * e = e) (h₁ : Stab φ (endoRange e)) (h₂ : Stab φ (endoRange (1 - e))) :
    Commute e φ := by
  have a := (endoRange_le_iff_mul_eq he).1 ((endoRange_mul φ e).trans_le h₁)
  have b := (endoRange_le_iff_mul_eq (IsIdempotentElem.one_sub he)).1 ((endoRange_mul φ (1 - e)).trans_le h₂)
  calc e * φ = e * (φ * e) + (φ * (1 - e) - (1 - e) * (φ * (1 - e))) := by noncomm_ring
    _ = φ * e := by rw [b, sub_self, add_zero, a]

theorem stab_endoRange_of_commute (h : Commute e φ) : Stab φ (endoRange e) := by
  show (endoRange e).mapEnd φ ≤ endoRange e
  rw [← endoRange_mul, ← h.eq]
  exact endoRange_mul_le_left e φ

theorem stab_cell_of_stab_closed_rays (C : MeasureLattice ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) :
    Stab φ (C.cell E) := by
  refine measurableSet_induction_closed_rays (P := fun E => Stab φ (C.cell E)) Ici Iic
    (by rw [Stab, C.cell_empty]; exact (SubmoduleModel.Sub.endoMap_bot φ).le)
    (by rw [Stab, C.cellUniv]; exact le_top)
    (fun E hE h => by rw [Stab, C.cell_iUnion hE, FiniteRankModel.endoMap_iSup]; exact iSup_mono h)
    (fun E hE h => by
      rw [Stab, C.cell_iInter hE]
      exact le_iInf fun n => (SubmoduleModel.Sub.map_end_mono φ (iInf_le _ n)).trans (h n)) hE

end AuxiliaryTheory.CoordinateModels.EndoAlgebra
