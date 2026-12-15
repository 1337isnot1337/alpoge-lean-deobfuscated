/- Reading edition
Transports chart rings along a pushout of algebras, shows the image generates, builds
transition units between charts, and combines these to construct a datum from projective
chart coordinates.
-/

module
public import P.AbelianHeights.D.DatumConstructionAndRankStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

variable {B S R K C : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]

private theorem unit_ratio_mem [Algebra R K] (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ chartRing2 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem algebraMap_ratio_eq [Algebra S K] {x : C → Sˣ} {y : C → Kˣ}
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (a c : C) :
    algebraMap S K ((x a * (x c)⁻¹ : Sˣ) : S) = ((y a * (y c)⁻¹ : Kˣ) : K) := by
  obtain rfl : y = fun a => Units.map (algebraMap S K : S →* K) (x a) :=
    funext fun a => Units.ext (hy a)
  rw [← map_inv, ← map_mul]
  rfl

private theorem chartRing_eq_adjoin_image [Algebra R K] [Algebra S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) :
    chartRing2 R y c =
      Algebra.adjoin R (algebraMap S K '' Set.range fun a => ((x a * (x c)⁻¹ : Sˣ) : S)) := by
  rw [chartRing2, ← Set.range_comp]
  simp only [Function.comp_def, algebraMap_ratio_eq hy]

private theorem algebraMap_mem_chartRing [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) {v : S}
    (hWitness : v ∈ chartRing2 B x c) : algebraMap S K v ∈ chartRing2 R y c := by
  rw [chartRing_eq_adjoin_image hy]
  unfold chartRing2 at hWitness
  induction hWitness using Algebra.adjoin_induction with
  | mem v hWitness => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ hWitness)
  | algebraMap b =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R K]
    exact Subalgebra.algebraMap_mem _ _
  | add v w _ _ hWitness hw => rw [map_add]; exact add_mem hWitness hw
  | mul v w _ _ hWitness hw => rw [map_mul]; exact mul_mem hWitness hw

private theorem adjoin_range_eq_top_of_pushout [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K]
    [Algebra.IsPushout B R S K] : Algebra.adjoin R (Set.range (algebraMap S K)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine (Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)).inductionOn z
    (fun v => Algebra.subset_adjoin ⟨v, rfl⟩) (fun r _ hz => Subalgebra.smul_mem _ hz r)
    fun _ _ hz hw => add_mem hz hw

private theorem exists_chart_transition_unit [Algebra B S] [Algebra R K] [Algebra S K]
    (hChartProps2 : chartLocalizationProps) {x : C → Sˣ} {y : C → Kˣ} {o : C} (hxo : x o = 1)
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c c' : C) (v : S)
    (hWitness : v ∈ chartRing2 B x c) :
    ∃ τ ∈ chartRing2 B x c', τ * v ∈ chartRing2 B x c' ∧
      ∃ θ ∈ chartRing2 R y c ⊔ chartRing2 R y c', θ * algebraMap S K τ = 1 := by
  obtain ⟨N, hN⟩ := (hChartProps2 B S C x o hxo).2 c c' v hWitness
  refine ⟨_, pow_mem (unit_ratio_mem x c c') N, hN, ((y c' * (y c)⁻¹ : Kˣ) : K) ^ N,
    Algebra.mem_sup_left (pow_mem (unit_ratio_mem y c' c) N), ?_⟩
  rw [map_pow, algebraMap_ratio_eq hy, ← mul_pow, ← Units.val_mul,
    show y c' * (y c)⁻¹ * (y c * (y c')⁻¹) = 1 by group, Units.val_one, one_pow]

theorem exists_datum_from_projective_charts : datumConstructionAssembly := by
  intro hsplit hChartProps2 hAuxSplit hframe B S R K C _ _ _ _ _ _ _ _ _ _ _ _ _ _ g n n' 𝔞 x y o e hn hxo
    hy hadj hsmooth hDecomp2 hFrameStep2 hinj hCoordTheta hEvalZero
  have hyo : y o = 1 := Units.ext (by rw [hy, hxo, Units.val_one, map_one, Units.val_one])
  obtain ⟨D, hD, hFrameDeriv, hDFrame⟩ := hframe B S g e
  choose F hF hAdjoinStable using fun a => hAuxSplit B S R K (D a)
  refine ⟨{
    base := algebraMap B R
    red := algebraMap S K
    hCompat37 := fun b =>
      (IsScalarTower.algebraMap_apply B S K b).symm.trans (IsScalarTower.algebraMap_apply B R K b)
    injective := hinj
    adjoinEqTop := adjoin_range_eq_top_of_pushout (B := B)
    lt := hn
    baseAlg := chartRing2 B x
    chart2 := chartRing2 R y
    overlap := fun c c' => chartRing2 R y c ⊔ chartRing2 R y c'
    pole := fun c => ((y c)⁻¹ : Kˣ)
    origin := o
    hPoleMem := fun c => by
      simpa [hyo] using unit_ratio_mem (R := R) y o c
    origin_eq := by simp [hyo]
    good_of_mem := fun c _ hWitness => algebraMap_mem_chartRing hy c hWitness
    chart_le_overlap_left := fun _ _ => le_sup_left
    chart_le_overlap_right := fun _ _ => le_sup_right
    exists_unit := (hChartProps2 B S C x o hxo).1 hadj
    exists_overlap_multiplier := exists_chart_transition_unit hChartProps2 hxo hy
    smooth := hsmooth
    baseDeriv := D
    field := F
    field_red := hF
    field_mem_chart := fun a c z hz => by
      have hs : ∀ v ∈ Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S),
          D a v ∈ Algebra.adjoin B (Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S)) :=
        fun v hWitness => hDFrame _ (by rintro _ ⟨b, rfl⟩ a'; exact hDecomp2 c b a') a v
          (Algebra.subset_adjoin hWitness)
      rw [chartRing_eq_adjoin_image hy] at hz ⊢
      exact hAdjoinStable a _ hs z hz
    coframe := e
    expand := hD
    dual := fun c a => by
      obtain ⟨m, u, v, huv, he⟩ := hFrameStep2 c a
      exact ⟨m, u, v, huv, hFrameDeriv a m u v he⟩
    cech := hsplit R K C 𝔞 y o n hCoordTheta hyo hEvalZero },
    rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun a v => ?_⟩
  rw [hD v, e.repr_sum_self]

end ArithmeticCore.AbelianHeights2.SlotRelation
