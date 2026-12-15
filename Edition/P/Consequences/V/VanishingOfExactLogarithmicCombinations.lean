/- Reading edition
Bounds logarithmic form values under compatible valuations and proves that an exact
differential expressed as a constant linear combination of these forms vanishes.
-/

module
public import P.Consequences.V.VanishingOfExactLogFormCombinations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.InvariantDifferentialDecomposition
open MvPolynomial
open scoped WithZero

theorem valuation_form_value_le_one {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) {K : Type} [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) (δ : Derivation k K K) (hDerivBounded : ∀ x, w x ≤ 1 → w (δ x) ≤ 1)
    (hDeltaSpec6 : ∀ x, w x ≤ 1 → x ≠ 0 → w (δ x / x) ≤ 1) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (ho : ω.InChart2 o ξ) (a : Fin ω.g) : w (ω.value2 a o ξ δ) ≤ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have hXiNeZero : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior2 ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using hXiNeZero)).mpr (hb l)
  rw [importedLogForms.value_eq_sum_chart_derivatives hρ ho hXiNeZero a δ]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine mul_le_one' (ExactFormCombinationVanishes.valuation_aeval_le_one2 w hk _ hx _) ?_
  split_ifs with hl
  · exact hDeltaSpec6 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b hXiNeZero l hl) hXiNeZero)
  · exact hDerivBounded _ (hx l)

theorem derivation_eq_zero_of_exact_log_forms {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) {E L : Type} [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] {n : ℕ} (o : Fin n → Fin (r + 1))
    (x : Fin n → Fin (r + 1) → L) (hx : ∀ j, ω.InChart2 (o j) (x j)) (s : L) (μ : Fin n → Fin ω.g → E)
    (hs : ∀ v : Derivation E L L, v s = ∑ j, ∑ a, μ j a • ω.value2 a (o j) (x j) v) (v : Derivation E L L) :
    v s = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact FieldDerivations.derivation_eq_zero_of_isAlgebraic (C := L) v halg
  exfalso
  let g : Option (Fin n × Fin (r + 1)) → L := fun t => t.elim s fun p => x p.1 p.2
  let K := IntermediateField.adjoin E (Set.range g)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let adjoinGen : Option (Fin n × Fin (r + 1)) → K := fun t => ⟨g t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
  have hgen : IntermediateField.adjoin E (Set.range adjoinGen) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let constTerm : K := adjoinGen none
  let curveX : Fin n → Fin (r + 1) → K := fun j l => adjoinGen (some (j, l))
  have hxK : ∀ j, x j = algebraMap K L ∘ curveX j := fun j => rfl
  have hsK : Transcendental E constTerm := fun h => halg (h.algebraMap (A := L))
  have hCharts : ∀ j, ω.InChart2 (o j) (curveX j) := fun j => by
    refine ⟨(hx j).1, (algebraMap K L).injective ?_, fun i => (algebraMap K L).injective ?_⟩
    · rw [map_one]; exact (hx j).2.1
    · rw [map_zero, ← aeval_algebraMap_apply, ← hxK]; exact (hx j).2.2 i
  obtain ⟨E', w, π, D, c, hπ, hValLeOne, hws, hres, hD, hc, hDAux⟩ :=
    ExactFormCombinationVanishes.exists_pole_valuation_and_derivation hgen hsK
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, hDerivBounded, hDeltaSpec6, hDerivSpec⟩ := ExactFormCombinationVanishes.exists_pole_preserving_derivation w hπ hValLeOne hres hD hc hDAux
  let deltaE : Derivation E K K := δ.restrictScalars E
  obtain ⟨derivL, hDerivSpec2⟩ := FieldDerivations.exists_derivation_extension (K := L) deltaE
  have hValLeOne2 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => hValLeOne (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact hValLeOne2 _
  have hValueMap : ∀ j a, ω.value2 a (o j) (x j) derivL = algebraMap K L (ω.value2 a (o j) (curveX j) deltaE) := fun j a => by
    simp only [importedLogForms.value2, map_sum, map_mul, hxK, Function.comp_apply, hDerivSpec2, aeval_algebraMap_apply]
  have hsum : deltaE constTerm = ∑ j, ∑ a, μ j a • ω.value2 a (o j) (curveX j) deltaE := by
    apply (algebraMap K L).injective
    have h1 : derivL (algebraMap K L constTerm) = ∑ j, ∑ a, μ j a • ω.value2 a (o j) (x j) derivL := hs derivL
    rw [hDerivSpec2] at h1
    rw [h1]
    simp only [hValueMap, map_sum, ← IsScalarTower.coe_toAlgHom' E K L, map_smul]
  let derivK : Derivation k K K := deltaE.restrictScalars k
  have hValueLeOne : ∀ j a, w (ω.value2 a (o j) (curveX j) deltaE) ≤ 1 := fun j a =>
    valuation_form_value_le_one hρ ω w hk derivK hDerivBounded hDeltaSpec6 (hCharts j) a
  have hle : w (deltaE constTerm) ≤ 1 := by
    rw [hsum]
    refine w.map_sum_le fun j _ => w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hValLeOne2 _) (hValueLeOne j a)
  exact (hDerivSpec constTerm hws).not_ge hle

end ArithmeticResults.LogCotangent2.InvariantDifferentialDecomposition
