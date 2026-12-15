/- Reading edition
Establishes contraction after scalar extension for polynomial ideals over fields and
descends ideal membership relations by applying a coefficient projection.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.P.ProjectingPolynomialCoefficientsDownField
set_option autoImplicit false

theorem ProjectiveVarieties2.ideal_scalar_extension_descent : ProjectiveVarieties2.FieldExtensionLaws := by
  intro N K L _ _ _ I
  refine ⟨le_antisymm (fun _ h => ProjectiveVarieties2.Ideals3.mem_of_map_algebraMap_mem_map h) Ideal.le_comap_map, le_antisymm (fun g h => ProjectiveVarieties2.Ideals3.mem_map_algebraMap_of_coeffProj_mem fun p l => ?_) (Ideal.map_le_iff_le_comap.2 fun f h l => ?_),
    fun ι κ _ M g p h => ⟨fun i => ProjectiveVarieties2.Ideals3.coeffProj p (g i), fun i => ProjectiveVarieties2.Ideals3.co p (g i), fun j => ?_⟩⟩
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties2.Ideals3.coeffProj_map_mul, ProjectiveVarieties2.Ideals3.scale2]
    exact ProjectiveVarieties2.Ideals3.coeffProj_mem_of_mem_map p m
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties2.Ideals3.scale2 (K := K), ← map_mul]
    exact Ideal.mem_map_of_mem _ m
  · simpa only [ProjectiveVarieties2.Ideals3.coeffProj_sum, ProjectiveVarieties2.Ideals3.coeffProj_map_mul] using ProjectiveVarieties2.Ideals3.coeffProj_mem_of_mem_map p (h j)
