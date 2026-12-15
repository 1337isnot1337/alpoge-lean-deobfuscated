/- Reading edition
Finds a chart localization contained in each valuation ring over the base field and
transfers regularity of the model’s pluriforms to that ring.
-/

module

public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem is_regular_on_mono2 {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm2 k K n m}
    (hω : IsRegularOn2 k n m S ω) : IsRegularOn2 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private theorem exists_coord_ratios_mem_valuation (Y : ImportedModel k K) (O : ValuationSubring K) :
    ∃ b, ∀ i, Y.x i / Y.x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  refine ⟨b, fun i => ?_⟩
  have hpos : 0 < O.valuation (Y.x b) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Y.x_ne b))
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb i (Finset.mem_univ i)

private theorem chart_subset_valuation_of_ratios (Y : ImportedModel k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (b : Fin (Y.M + 1)) (hb : ∀ i, Y.x i / Y.x b ∈ O) :
    ∀ y ∈ Y.chart2 b, y ∈ O := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hb i
  | algebraMap a => exact hk a
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

private theorem exists_localRing_subset_valuation (Y : ImportedModel k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) :
    ∃ b, ∃ q : PrimeSpectrum (Y.chart2 b), Y.localRing2 b q ⊆ O := by
  obtain ⟨b, hb⟩ := exists_coord_ratios_mem_valuation Y O
  have hc := chart_subset_valuation_of_ratios Y O hk b hb
  let φ : Y.chart2 b →+* O :=
    { toFun := fun s => ⟨s, hc s s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨b, ⟨(IsLocalRing.maximalIdeal O).comap φ, Ideal.IsPrime.comap φ⟩, ?_⟩
  rintro y ⟨s, hs, hsy⟩
  have hu : IsUnit (φ s) := by
    by_contra h
    exact hs (Ideal.mem_comap.2 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)))
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
  have hSwap : (s : K) * (w : K) = 1 := congrArg Subtype.val hw
  have hy : y = (s : K) * y * (w : K) := by
    rw [mul_comm (s : K) y, mul_assoc, hSwap, mul_one]
  rw [hy]
  exact O.mul_mem _ _ (hc _ hsy) w.2

theorem general_type_of_model_forms : ModelFormsGeneralType := by
  intro k K _ _ _ n Y ⟨hStepError, m, ω, hind, hreg⟩
  refine ⟨hStepError, m, ω, hind, fun i O hO => ?_⟩
  obtain ⟨b, q, hsub⟩ := exists_localRing_subset_valuation Y O hO.1
  exact is_regular_on_mono2 hsub (hreg i b q)

end ArithmeticCore.V.SchemeSetting2
