/- Reading edition
Proves the chart over a localized base is the base change of the chart over the original
ring, by exhibiting it as a localization and a pushout.
-/

module
public import P.AbelianHeights.L.LocalizationStabilityStatements
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι)

private theorem chart_mem_of_base_chart {t : K} (ht : t ∈ chart2 A y c) : t ∈ chart2 B y c := by
  refine (Subalgebra.mem_restrictScalars A).1 (Algebra.adjoin_le ?_ ht)
  rintro _ ⟨a, rfl⟩
  exact (Subalgebra.mem_restrictScalars _).2 (coord_div_coord_mem_chart y a c)

private abbrev chartBaseAlgebra : Algebra (chart2 A y c) (chart2 B y c) :=
  ((chart2 A y c).val.toRingHom.codRestrict (chart2 B y c)
    fun t => chart_mem_of_base_chart y c t.2).toAlgebra

attribute [local instance] chartBaseAlgebra

private theorem chartBaseAlgebra_coe (t : chart2 A y c) :
    ((algebraMap (chart2 A y c) (chart2 B y c) t : chart2 B y c) : K) = t :=
  RingHom.codRestrict_apply _ _ _ t

private instance : IsScalarTower A (chart2 A y c) (chart2 B y c) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext (by simp [chartBaseAlgebra_coe])

private theorem exists_mul_mem_chart {z : K} (hz : z ∈ chart2 B y c) :
    ∃ m ∈ M, algebraMap A K m * z ∈ chart2 A y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, M.one_mem, by simpa using coord_div_coord_mem_chart y a c⟩
  | algebraMap b =>
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
    refine ⟨m, m.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x + z) =
        algebraMap A K n * (algebraMap A K m * x) + algebraMap A K m * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ n) hx)
      (mul_mem (Subalgebra.algebraMap_mem _ m) hz)
  | mul x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x * z) = algebraMap A K m * x * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact mul_mem hx hz

private theorem is_localization_chart :
    IsLocalization (Algebra.algebraMapSubmonoid (chart2 A y c) M) (chart2 B y c) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {s t} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map _
  · obtain ⟨m, hm, h⟩ := exists_mul_mem_chart M y c z.2
    exact ⟨⟨⟨_, h⟩, ⟨_, m, hm, rfl⟩⟩, Subtype.ext (by simp [chartBaseAlgebra_coe, mul_comm])⟩
  · have h' := congrArg Subtype.val h
    rw [chartBaseAlgebra_coe, chartBaseAlgebra_coe] at h'
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext h'

theorem chartLocalizationEquiv_holds : chartLocalizationEquiv := by
  intro A B K ι _ _ _ _ _ _ _ M _ y c
  have := is_localization_chart (B := B) M y c
  have : Algebra.IsPushout A B (chart2 A y c) (chart2 B y c) :=
    (Algebra.isPushout_of_isLocalization M B _ _).symm
  exact ⟨Algebra.IsPushout.equiv _ _ _ _, fun t => by
    simp [Algebra.IsPushout.equiv_tmul, chartBaseAlgebra_coe]⟩

end ArithmeticCore.AbelianHeights2.LogChartPatching
