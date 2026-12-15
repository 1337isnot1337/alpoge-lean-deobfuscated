/- Reading edition
Shows growth rates are monotone and that saturated subobjects form a valued lattice with a
modular, strictly monotone growth rate and monotone limits, while saturated integer maps
do not increase distance.
-/

module
public import P.Analytic.S.SingleModuleReexportI
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension
public import P.Auxiliary.V.ValuedLatticeMapExtension

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory
namespace SubmodulePresentations
open SubmoduleModel SubmoduleModel.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem rel_tensor_pow_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale2 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_lowOne_ne_top hS, (mem_lattice_iff_rel_ne_top (T.tensorPow_mem φ _ base_pow_mem_closed)).1 (shift_mem_lattice φ
    ((mem_lattice_iff_rel_ne_top base_pow_mem_closed).2 (by rw [T.rel_self]; exact ENNReal.zero_ne_top)))⟩) (T.rel_triangle S (T.o.pow ι) _)

theorem shiftOverlap_mono (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.shiftOverlap S φ ≤ T.shiftOverlap S' φ :=
  ENNReal.toReal_mono (rel_tensor_pow_ne_top hS' φ) (T.rel_mono_left h _)

theorem growthRate_mono (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.growthRate S ≤ T.growthRate S' := shiftOverlap_mono hS' h 1

theorem saturate_eq_of_integralSaturated (hS : T.isIntegralSaturated S) : T.hom_isSaturated S = S := le_antisymm (saturation_le_of_le_saturated hS.1 hS le_rfl) (saturation_and_growth_limit hS.1 hS.2.1).2.1

theorem map_le_pow_of_le (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_mono2 t h).trans (map_pow_le t _)

theorem shiftOverlap_le_rel_add (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.shiftOverlap S φ ≤ (T.rel S (T.joinShiftedUnit φ S')).toReal + T.shiftOverlap S' φ := by
  have h₁ : T.rel S (T.joinShiftedUnit φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (rel_tensor_pow_ne_top hS φ) (T.rel_anti_right S le_sup_right)
  unfold Closed2.shiftOverlap
  rw [← ENNReal.toReal_add h₁ (rel_tensor_pow_ne_top hS' φ)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, rel_tensor_pow_ne_top hS' φ⟩) ?_
  exact (T.rel_triangle _ (T.joinShiftedUnit φ S') _).trans_eq (by rw [Closed2.joinShiftedUnit, T.rel_sup_left])

theorem integralSaturated_of_overlap_limit {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.isIntegralSaturated (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.shiftOverlap (A x) φ) l (𝓝 (T.shiftOverlap S φ))) :
    T.isIntegralSaturated S ∧ Tendsto (fun x => T.growthRate (A x)) l (𝓝 (T.growthRate S)) := by
  have hr : Tendsto (fun x => T.growthRate (A x)) l (𝓝 (T.growthRate S)) := h 1
  refine ⟨(saturated_iff_growth_eq_mul hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, hr⟩
  have e : ∀ x, T.shiftOverlap (A x) φ = φ * T.growthRate (A x) := fun x => (saturated_iff_growth_eq_mul (hA x).1 (hA x).2.1).1 (hA x) φ hφ
  simpa only [e] using hr.const_mul φ

theorem exists_upper_growth_limit_of_mono {A : ℕ → T.Sub ι} (hA : ∀ n, T.isIntegralSaturated (A n)) (mono : Monotone A) :
    ∃ S, T.isIntegralSaturated S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.growthRate (A n)) atTop (𝓝 (T.growthRate S)) := by
  obtain ⟨⟨hS, up, least⟩, lim⟩ := closedSup_monotone_tendsto (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun t => (hA _).1)
    (mono.comp Nat.floor_mono) base_pow_mem_closed fun t => (hA _).2.1
  set S := T.closedSup (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have hA' : ∀ n, A n ≤ S := fun n => by simpa using up _ ⟨(n : ℝ≥0), rfl⟩
  have ho : S ≤ T.o.pow ι := least _ base_pow_mem_closed (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (integralSaturated_of_overlap_limit hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel S (T.joinShiftedUnit φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub r)
    tendsto_const_nhds (fun n => by linarith [shiftOverlap_le_rel_add hS (hA n).1 φ]) (fun n => shiftOverlap_mono hS (hA' n) φ)

theorem exists_lower_growth_limit_of_anti {A : ℕ → T.Sub ι} (hA : ∀ n, T.isIntegralSaturated (A n)) (anti : Antitone A) :
    ∃ S, T.isIntegralSaturated S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.growthRate (A n)) atTop (𝓝 (T.growthRate S)) := by
  obtain ⟨⟨hS, low, -⟩, lim⟩ := closedInf_antitone_tendsto (A := fun t : ℝ => A ⌊t⌋₊) (fun t => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.closedInf (Set.range fun t : ℝ => A ⌊t⌋₊)
  have hA' : ∀ n, S ≤ A n := fun n => by simpa using low _ ⟨(n : ℝ), rfl⟩
  have ho : S ≤ T.o.pow ι := (hA' 0).trans (hA 0).2.1
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (integralSaturated_of_overlap_limit hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel (A n) (T.joinShiftedUnit φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using r.add (tendsto_const_nhds (x := T.shiftOverlap S φ)))
    (fun n => shiftOverlap_mono (hA n).1 (hA' n) φ)
    (fun n => shiftOverlap_le_rel_add (hA n).1 hS φ)

variable (T ι) in
def IntegralSaturatedSub : Type := {S : T.Sub ι // T.isIntegralSaturated S}

def saturateSub (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : IntegralSaturatedSub T ι := ⟨T.hom_isSaturated S, (saturation_and_growth_limit hS ho).1⟩

instance : SemilatticeInf (IntegralSaturatedSub T ι) := Subtype.semilatticeInf fun _ _ => isIntegralSaturated.inf2

theorem le_saturateSub (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (saturateSub S hS ho).1 := (saturation_and_growth_limit hS ho).2.1

instance : Lattice (IntegralSaturatedSub T ι) where
  sup X Y := saturateSub (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (le_saturateSub _ _)
  le_sup_right _ _ := le_sup_right.trans (le_saturateSub _ _)
  sup_le X Y Z h h' := saturation_le_of_le_saturated ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (IntegralSaturatedSub T ι))

theorem growthRate_sup_add_inf (X Y : IntegralSaturatedSub T ι) : T.growthRate (X ⊔ Y).1 + T.growthRate (X ⊓ Y).1 = T.growthRate X.1 + T.growthRate Y.1 := by
  have := growth_rate_saturation_modular X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [saturate_eq_of_integralSaturated X.2, saturate_eq_of_integralSaturated Y.2, saturate_eq_of_integralSaturated (X.2.inf2 Y.2)] at this

theorem growthRate_strictMono : StrictMono fun X : IntegralSaturatedSub T ι => T.growthRate X.1 := fun X Y h =>
  (growthRate_mono Y.2.1 h.le).lt_of_ne fun e => h.ne (Subtype.ext (X.2.eq_of_bound Y.2 h.le e.ge))

instance : ValuedLattice (IntegralSaturatedSub T ι) where
  val X := T.growthRate X.1
  val_sup_add_val_inf2 := growthRate_sup_add_inf
  strict := growthRate_strictMono
  up A h _ := (exists_upper_growth_limit_of_mono (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (exists_lower_growth_limit_of_anti (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def saturatedMap (t : Matrix κ ι ℤ) (X : IntegralSaturatedSub T ι) : IntegralSaturatedSub T κ :=
  saturateSub (X.1.map t) (T.mapMem t _ X.2.1) (map_le_pow_of_le t X.2.2.1)

theorem saturatedMap_mono (t : Matrix κ ι ℤ) : Monotone (saturatedMap (T := T) t) := fun X Y h =>
  saturation_le_of_le_saturated (T.mapMem t _ X.2.1) (saturatedMap t Y).2 ((map_mono2 t h).trans (le_saturateSub _ _))

theorem growthRate_eq_image_add_kernel (hS : T.isIntegralSaturated S) (t : Matrix κ ι ℤ) :
    T.growthRate S = T.growthRate (T.hom_isSaturated (S.map t)) + T.growthRate (S ⊓ comap2 t ⊥) := by
  have := growth_rate_saturation_rank_nullity t hS.1 hS.2.1
  rwa [saturate_eq_of_integralSaturated hS, saturate_eq_of_integralSaturated (hS.inf_comap t saturated_bot_growth_rate.1)] at this

theorem dist_saturatedMap_le (t : Matrix κ ι ℤ) (X Y : IntegralSaturatedSub T ι) : ValuedLattice.dist2 (saturatedMap t X) (saturatedMap t Y) ≤ ValuedLattice.dist2 X Y := by
  refine ValuedLattice.dist_le_of_val_sub_le (saturatedMap_mono t) (fun a b h => ?_) X Y
  have hk : T.growthRate (b.1 ⊓ comap2 t ⊥) ≤ T.growthRate (a.1 ⊓ comap2 t ⊥) :=
    growthRate_mono (a.2.inf_comap t saturated_bot_growth_rate.1).1 (inf_le_inf_right _ h)
  show T.growthRate (T.hom_isSaturated _) - T.growthRate (T.hom_isSaturated _) ≤ T.growthRate a.1 - T.growthRate b.1
  linarith [growthRate_eq_image_add_kernel a.2 t, growthRate_eq_image_add_kernel b.2 t]

end SubmodulePresentations
end AuxiliaryTheory
