/- Reading edition
Shows reduction to the residue field is a surjective ring operation and that derivations
preserving integral elements and the maximal ideal descend, yielding dual residue
derivations for a frame.
-/

module
public import P.AbelianHeights.F.FrameExchangeByUnitCoefficient

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem reduce_congr (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : x = y) :
    residueEmbed2 v x hx = residueEmbed2 v y hy := by
  subst h
  rfl

theorem residue_add3 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x + y) ≤ 1) :
    residueEmbed2 v (x + y) h = residueEmbed2 v x hx + residueEmbed2 v y hy := by
  rw [residueEmbed2, residueEmbed2, residueEmbed2, ← map_add]
  rfl

theorem reduce_sub4 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x - y) ≤ 1) :
    residueEmbed2 v (x - y) h = residueEmbed2 v x hx - residueEmbed2 v y hy := by
  rw [residueEmbed2, residueEmbed2, residueEmbed2, ← map_sub]
  rfl

theorem residue_mul3 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x * y) ≤ 1) :
    residueEmbed2 v (x * y) h = residueEmbed2 v x hx * residueEmbed2 v y hy := by
  rw [residueEmbed2, residueEmbed2, residueEmbed2, ← map_mul]
  rfl

theorem residue_one2 (v : Valuation F ℝ≥0) (h : v 1 ≤ 1) : residueEmbed2 v 1 h = 1 :=
  map_one (IsLocalRing.residue v.valuationSubring)

theorem residue_zero3 (v : Valuation F ℝ≥0) (h : v 0 ≤ 1) : residueEmbed2 v 0 h = 0 :=
  map_zero (IsLocalRing.residue v.valuationSubring)

theorem reduce_surjective3 (v : Valuation F ℝ≥0) (y : ValuationResidueField v) : ∃ x, ∃ hx : v x ≤ 1, residueEmbed2 v x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, hx, rfl⟩

theorem derivation_descends_to_residue (v : Valuation F ℝ≥0) {R : Type} [CommRing R] [Algebra R F] (δ : Derivation R F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) (hM : ∀ x, v x < 1 → v (δ x) < 1) :
    ∃ δ' : Derivation ℤ (ValuationResidueField v) (ValuationResidueField v),
      ∀ x (hx : v x ≤ 1), δ' (residueEmbed2 v x hx) = residueEmbed2 v (δ x) (hO x hx) := by
  classical
  let lift : ValuationResidueField v → F := fun y => (reduce_surjective3 v y).choose
  have hlift : ∀ y, v (lift y) ≤ 1 := fun y => (reduce_surjective3 v y).choose_spec.choose
  have hres : ∀ y, residueEmbed2 v (lift y) (hlift y) = y := fun y => (reduce_surjective3 v y).choose_spec.choose_spec
  let f : ValuationResidueField v → ValuationResidueField v := fun y => residueEmbed2 v (δ (lift y)) (hO _ (hlift y))
  have key : ∀ x (hx : v x ≤ 1), f (residueEmbed2 v x hx) = residueEmbed2 v (δ x) (hO x hx) := by
    intro x hx
    have hd : v (lift (residueEmbed2 v x hx) - x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hlift _) hx)
    have h0 : v (lift (residueEmbed2 v x hx) - x) < 1 := by
      rw [← residue_eq_zero_iff_valuation_lt_one6 v _ hd, reduce_sub4 v (hlift _) hx, hres, sub_self]
    have hδ : v (δ (lift (residueEmbed2 v x hx)) - δ x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hO _ (hlift _)) (hO _ hx))
    have h1 : v (δ (lift (residueEmbed2 v x hx)) - δ x) < 1 := by
      rw [← map_sub]
      exact hM _ h0
    rw [← sub_eq_zero, ← reduce_sub4 v _ _ hδ, residue_eq_zero_iff_valuation_lt_one6]
    exact h1
  have hAdditive : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, hx, rfl⟩ := reduce_surjective3 v a
    obtain ⟨y, hy, rfl⟩ := reduce_surjective3 v b
    have hxy : v (x + y) ≤ 1 := (Valuation.map_add v _ _).trans (max_le hx hy)
    rw [← residue_add3 v hx hy hxy, key, key, key, ← residue_add3 v (hO x hx) (hO y hy)
      ((Valuation.map_add v _ _).trans (max_le (hO x hx) (hO y hy)))]
    exact reduce_congr v _ _ (map_add δ x y)
  refine ⟨Derivation.mk' (AddMonoidHom.mk' f hAdditive).toIntLinearMap fun a b => ?_, fun x hx => key x hx⟩
  obtain ⟨x, hx, rfl⟩ := reduce_surjective3 v a
  obtain ⟨y, hy, rfl⟩ := reduce_surjective3 v b
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  have h1 : v (x * δ y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx (hO y hy)
  have h2 : v (y * δ x) ≤ 1 := by rw [map_mul]; exact mul_le_one' hy (hO x hx)
  have h3 : v (x * δ y + y * δ x) ≤ 1 := (Valuation.map_add v _ _).trans (max_le h1 h2)
  change f (residueEmbed2 v x hx * residueEmbed2 v y hy) =
    residueEmbed2 v x hx * f (residueEmbed2 v y hy) + residueEmbed2 v y hy * f (residueEmbed2 v x hx)
  rw [← residue_mul3 v hx hy hxy, key, key, key, ← residue_mul3 v hx (hO y hy) h1,
    ← residue_mul3 v hy (hO x hx) h2, ← residue_add3 v h1 h2 h3]
  refine reduce_congr v _ _ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra AlgebraicNumbers3 F] {g : ℕ}

theorem derivation_preserves_max_ideal {s : FinitePlace5} {v : Valuation F ℝ≥0} (hP : IsLocallyDiscreteExtension s v) (δ : Derivation AlgebraicNumbers3 F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) {x : F} (hx : v x < 1) : v (δ x) < 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨K, π, hS, -, hPiNeZero, hPiSpec, hLast⟩ := hP.level {x}
  obtain ⟨n, hn⟩ := hLast x (hS (by simp)) hx0
  have hValPiPos : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hPiNeZero)
  have hn1 : 1 ≤ n := by
    by_contra h
    have h' : 1 ≤ s.v π ^ n := one_le_zpow_of_nonpos₀ hValPiPos hPiSpec.le (by omega)
    rw [← hn] at h'
    exact absurd hx (not_lt.2 h')
  have hValPi : v (algebraMap AlgebraicNumbers3 F π) = s.v π := hP.const π
  have hPiMapNe : algebraMap AlgebraicNumbers3 F π ≠ 0 := (map_ne_zero _).2 hPiNeZero
  have hle : v (x / algebraMap AlgebraicNumbers3 F π) ≤ 1 := by
    rw [map_div₀, hValPi, hn, div_le_one₀ hValPiPos]
    calc s.v π ^ n ≤ s.v π ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hValPiPos hPiSpec.le hn1
      _ = s.v π := zpow_one _
  have ex : algebraMap AlgebraicNumbers3 F π * (x / algebraMap AlgebraicNumbers3 F π) = x := by field_simp
  have e : δ x = algebraMap AlgebraicNumbers3 F π * δ (x / algebraMap AlgebraicNumbers3 F π) := by
    conv_lhs => rw [← ex]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  rw [e, map_mul, hValPi]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hO _ hle)) hPiSpec

public theorem residue_derivations_exist : residueDerivationsExist := by
  intro baseField F _ _ s v g T hT hP
  classical
  have hDesc := baseField AlgebraicNumbers3 F g T
  obtain ⟨D₀, hD⟩ := ((hDesc.2.2 hT.basis).2.2)
  have hli : LinearIndependent F fun j => KaehlerDifferential.D AlgebraicNumbers3 F (T j) := by
    by_contra h
    apply hDesc.2.1.1 hT.basis.1
    simp only [tripleForm, one_smul]
    exact AlternatingMap.map_linearDependent _ _ h
  have huniq : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D AlgebraicNumbers3 F f = ∑ j, a j • KaehlerDifferential.D AlgebraicNumbers3 F (T j) → ∀ j, D₀ j f = a j := by
    intro f a h j
    have h0 := Fintype.linearIndependent_iff.1 hli (fun k => D₀ k f - a k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← h, sub_self])
    exact sub_eq_zero.1 (h0 j)
  have hO : ∀ j x, v x ≤ 1 → v (D₀ j x) ≤ 1 := by
    intro j x hx
    obtain ⟨b, hb, hdx⟩ := hT.span x hx
    rw [huniq x b hdx j]
    exact hb j
  have hdesc := fun j => derivation_descends_to_residue v (D₀ j) (hO j) fun x hx => derivation_preserves_max_ideal hP (D₀ j) (hO j) hx
  refine ⟨fun j => (hdesc j).choose, fun i j => ?_, fun f hf a ha hRel j => ?_⟩
  · rw [(hdesc i).choose_spec]
    have hT' : KaehlerDifferential.D AlgebraicNumbers3 F (T j) =
        ∑ k, (if k = j then (1 : F) else 0) • KaehlerDifferential.D AlgebraicNumbers3 F (T k) := by
      simp
    have e := huniq (T j) _ hT' i
    split_ifs with hij
    · subst hij
      rw [reduce_congr v _ (by simp) (e.trans (if_pos rfl)), residue_one2]
    · rw [reduce_congr v _ (by simp) (e.trans (if_neg hij)), residue_zero3]
  · rw [(hdesc j).choose_spec]
    exact reduce_congr v _ _ (huniq f a hRel j)

end ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
