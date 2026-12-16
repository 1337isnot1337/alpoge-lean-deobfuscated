/- Reading edition
Shows composite places behave well on the coordinate closure, maps integral points along
field embeddings into finitely generated subfields, and proves that images of bounded
forms are finite.
-/

import P.Arithmetic.D.DescentAlongIndependentGenerators
import P.Arithmetic.G.GoodPlacesUnderComposedSpecialization

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height
open ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness

namespace ArithmeticCore.PluriformRegularity

variable {L K F F' N : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] [Field F'] [Algebra F' L]
  [Field N] {X : ImportedModel L K}

theorem IsPlaceOverPoint.closure_mem_comp_place {s : RationalPoint2 K F} {y : Fin (X.M + 1) → F} (hc : IsPlaceOverPoint X s.A s.φ y) {π : RationalPoint2 F N}
    (hπ : ImportedLogarithmicSpecialAck.IsFieldPlace π) {a : K} (ha : a ∈ coordinateSubfield X F) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  have zero : ∀ c (h : c ∈ s.A), s.φ ⟨c, h⟩ = 0 → c ∈ (comp π s).A ∧ (comp π s).val c = 0 := fun c h h0 => by
    have hWitness : s.val c = 0 := (val_eq_map_of_mem s h).trans h0
    exact ⟨mem_comp_iff.2 ⟨h, hWitness ▸ zero_mem _⟩, by rw [comp_val, hWitness, val_zero4]⟩
  rcases hc.1 a ha with h | ⟨h, h0⟩
  · rcases hc.1 a⁻¹ (inv_mem ha) with h' | ⟨h', h0⟩
    · exact mem_comp_or_inv_mem_zero hπ h h'
    · exact Or.inl (by simpa using (zero _ h' h0).1)
  · exact Or.inr (zero _ h h0)

theorem IsTIntegralWeightedPoint.map [DecidableEq F'] {Δ : WeightedEquationSystem X} {T : Finset F} {y : Fin (X.M + 1) → F} (ψ : F →+* F')
    (hψ : ∀ a, algebraMap F' L (ψ a) = algebraMap F L a) (h : IsTIntegralWeightedPoint Δ T y) :
    IsTIntegralWeightedPoint Δ (T.image ψ) (ψ ∘ y) := by
  obtain ⟨hy, a, ha, h⟩ := h
  have e : algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y := funext fun i => hψ _
  refine ⟨e ▸ hy, fun j l => ψ (a j l), fun j l => by rw [e, hψ, ha], fun O hT j b hb hO => ?_⟩
  have hWitness : ∀ l, ψ (a j l) / (ψ ∘ y) b ^ Δ.deg j = ψ (a j l / y b ^ Δ.deg j) := fun l => by simp
  simp only [hWitness]
  rcases h (O.comap ψ) (fun c hc => hT _ (Finset.mem_image_of_mem _ hc)) j b (fun h0 => hb (by simp [h0]))
    (fun i => by simpa [ValuationSubring.mem_comap] using hO i) with ⟨l, hl⟩ | ⟨x, hx, hl⟩
  · exact Or.inl ⟨l, not_lt.1 fun h' => not_lt.2 hl ((comap_valuation_lt_one_iff5 ψ O _).2 h')⟩
  · refine Or.inr ⟨ψ x, (comap_valuation_lt_one_iff5 ψ O x).1 hx, fun l => ?_⟩
    have := (comap_valuation_le_iff7 ψ O ((a j l / y b ^ Δ.deg j) ^ Δ.weight j) (x ^ Δ.level)).1
      (by rw [map_pow, map_pow]; exact hl l)
    rwa [map_pow ψ, map_pow ψ, map_pow, map_pow] at this

theorem exists_finite_field_lift_matrix [CharZero L] [CharZero F] (hF : (⊤ : IntermediateField ℚ F).FG) (A : Finset L) :
    ∃ (F' : IntermediateField ℚ L) (ψ : F →+* F'), (⊤ : IntermediateField ℚ F').FG ∧
      (∀ a, algebraMap F' L (ψ a) = algebraMap F L a) ∧ ∀ a ∈ A, a ∈ Set.range (algebraMap F' L) := by
  classical
  obtain ⟨s, hs⟩ := hF
  let F' := IntermediateField.adjoin ℚ ((A ∪ s.image (algebraMap F L) : Finset L) : Set L)
  have hmem : ∀ a, algebraMap F L a ∈ F' := fun a => by
    have hle : IntermediateField.adjoin ℚ (s : Set F) ≤ F'.comap (algebraMap F L).toRatAlgHom :=
      IntermediateField.adjoin_le_iff.2 fun c hc => IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    exact hle (hs ▸ trivial)
  exact ⟨F', (algebraMap F L).codRestrict F' hmem,
    (IntermediateField.fg_top_iff).2 (IntermediateField.essFiniteType_iff.2 ⟨_, rfl⟩), fun _ => rfl, fun a ha =>
      ⟨⟨a, IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 (Finset.mem_union_left _ ha))⟩, rfl⟩⟩

theorem bounded_forms_image_finite : ImageFinitenessStep := by
  classical
  intro smooth hDeltaBound chartOpen L K _ _ _ _ X Δ p m E Y τ f hXAux hPair hFiberSum
  obtain ⟨r, t, hRT, G₀, -, hT₀, hrel⟩ := descend_of_finite_coefficients hDeltaBound L K X Δ p m E τ f (Finset.univ.image Y.x) hPair hFiberSum
  obtain ⟨G, g, hG, hGSpec, hbo⟩ := chartOpen L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X hXAux
  let candidateSet : Finset K := hRT ∪ G₀.image (fun a : E => (a : K)) ∪
    Finset.univ.image (fun idx : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn idx.1 idx.2))
  obtain ⟨A₁, hA₁⟩ := hDeltaBound L K (Set.range X.x) candidateSet
  suffices H : ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      (∀ a ∈ A₀ ∪ A₁ ∪ Finset.univ.image t, a ∈ Set.range (algebraMap F L)) →
        FinitelyManyImagePoints X Y G {y | IsTIntegralWeightedPoint Δ T y} by
    refine ⟨G, g, hG, hGSpec, fun F _ _ _ T hF => ?_⟩
    obtain ⟨F', ψ, hF', hψ, hA⟩ := exists_finite_field_lift_matrix hF (A₀ ∪ A₁ ∪ Finset.univ.image t)
    refine (H F' (T.image ψ) hF' hA).subset fun Q ⟨hQ, y, hy, e, q, c, hq⟩ =>
      ⟨hQ, ψ ∘ y, IsTIntegralWeightedPoint.map ψ hψ hy, e, q, c, fun i => ?_⟩
    rw [show algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y from funext fun i => hψ _]
    exact hq i
  intro F _ _ _ T hT2 hAF
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hSubset : ∀ a ∈ candidateSet, a ∈ coordinateSubfield X F := fun a ha => mem_closure_of_mem_adjoin2
    ((hA₁ F (fun a ha => hAF a (by simp [ha])) a ha).1 (by rw [X.coordinatesGenerateField]; trivial))
  choose chosenPoint2 htF using fun i => hAF (t i) (by simp)
  obtain ⟨r', t', ht'⟩ := exists_fin_trans_basis_of_fg hT2
  obtain ⟨h, hhSpec, hhBound, hA⟩ := ImportedLogarithmicSpecialAck.algebraic_specialization_height_bound F (Fin r') t' (T ∪ Finset.univ.image chosenPoint2)
    (fun a _ => is_algebraic_adjoin_transcendence_basis ht' a)
  choose relConst hRelSpec3 using hrel
  let B : ℕ → ℝ := fun d => max hhSpec 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (relConst d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ G₀} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := ImportedLogarithmicSpecialAck.primitive_specialization_assembly ImportedLogarithmicSpecialAck.exists_total_specialization ImportedLogarithmicSpecialAck.bounded_rational_function_finiteness
    F ι r' t' C hT2 ht'
  have hYxMem : ∀ i, Y.x i ∈ G₀ := fun i => hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (hfin.image fun σ => Submodule.span L {fun i => algebraMap F L (σ (Sum.inl ⟨Y.x i, hYxMem i⟩))}).of_injOn
    (f := Projectivization.submodule) ?_ Projectivization.submodule_injective.injOn
  rintro Q ⟨hQ2, y, hy, hmaps⟩
  obtain ⟨R, φ, hInvariant⟩ := hA₀ F (fun a ha => hAF a (by simp [ha])) y hy.1
  let s : RationalPoint2 K F := ⟨R, φ⟩
  have hInvariantS : IsPlaceOverPoint X s.A s.φ y := hInvariant
  obtain ⟨hQNonneg, hMemCriterion, hYEq⟩ := hbo F R φ y Q.rep hy.1 hInvariant hmaps hQ2
  have hGeneratorsMem3 : ∀ a ∈ G₀, (a : K) ∈ coordinateSubfield X F := fun a ha => hSubset _ (by simp [candidateSet, ha])
  have hG0Mem : ∀ a ∈ G₀, (a : K) ∈ s.A := fun a ha => hMemCriterion a ha (hGeneratorsMem3 a ha)
  have htv : ∀ i, s.val (algebraMap L K (t i)) = chosenPoint2 i := fun i => htF i ▸ (hInvariantS.algebra_map_mem_and_val (chosenPoint2 i)).2
  let σ : ι → F := fun
    | Sum.inl a => s.val (a.1 : K)
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => chosenPoint2 i
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro N _ _ π hπ hPiProp hPiBound i
    have hL := log_abs_discr_nonneg50 N
    set ℓ := Real.log |(discr N : ℝ)|
    set d := finrank ℚ N
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := hPiBound (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ hhSpec * (d + H) → X ≤ B d * (1 + ℓ + H) := by
      intro X hX
      have h1 : hhSpec * (d + H) ≤ max hhSpec 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + ℓ + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right hhSpec 0)
      calc X ≤ max hhSpec 0 * (d + H) := hX.trans h1
        _ ≤ max hhSpec 0 * ((d + 1) * (1 + ℓ + H)) := h3
        _ = B d * (1 + ℓ + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image chosenPoint2, a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + ℓ + H) := fun a ha haNe =>
      hB _ (hA N π hPiProp hinv a (Set.mem_insert_of_mem _ ha) haNe)
    have hBC : B d * (1 + ℓ + H) ≤ C d * (1 + ℓ + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have hTMem : ∀ c ∈ T, c ∈ π.A := fun c hc => hPiBound (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := hRelSpec3 d N (comp π s) (T.image π.val) rfl
        (fun a ha => hInvariantS.closure_mem_comp_place hπ (hSubset a (by simp [candidateSet, ha])))
        (fun a ha => mem_comp_iff.2 ⟨hG0Mem a ha, hPiBound (Sum.inl ⟨a, ha⟩)⟩)
        (ratCast_mem_comp (k := F) hπ fun c => (hInvariantS.algebra_map_mem_and_val c).2)
        (fun w hw => finite_place_condition_of_composition L K X Δ F N s π y T w hInvariantS hy hπ
          (fun j l => hSubset _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
          fun c hc => ⟨hTMem c hc, hw _ (Finset.mem_image_of_mem _ hc)⟩) a ha
      simp only [comp_val, htv] at key
      have hS1 : ∑ i, logHeight₁ (π.val (chosenPoint2 i)) ≤ r * (B d * (1 + ℓ + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (chosenPoint2 i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (hPiBound (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + ℓ + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (hTMem c hc)
        simpa using this
      have hW : 1 + ℓ ≤ 1 + ℓ + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + ℓ + ∑ i, logHeight₁ (π.val (chosenPoint2 i)) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + ℓ + H) := by nlinarith
      have hS : 0 ≤ 1 + ℓ + ∑ i, logHeight₁ (π.val (chosenPoint2 i)) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val (a : K))) ≤ relConst d * (1 + ℓ + ∑ i, logHeight₁ (π.val (chosenPoint2 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (relConst d) 0 * (1 + ℓ + ∑ i, logHeight₁ (π.val (chosenPoint2 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (relConst d) 0 * ((1 + (r + T.card) * B d) * (1 + ℓ + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (relConst d) 0 * (1 + (r + T.card) * B d) * (1 + ℓ + H) := by ring
        _ ≤ C d * (1 + ℓ + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (hPiBound (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (hPiBound (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA N π hPiProp hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · have hQ : Q.rep = Q.rep 0 • fun i => algebraMap F L (s.val (Y.x i : K)) := funext fun i => by
      obtain ⟨hm, hi⟩ := hYEq i (hGeneratorsMem3 _ (hYxMem i))
      rw [Pi.smul_apply, smul_eq_mul, val_eq_map_of_mem s hm]
      exact hi
    rw [Q.submodule_eq, hQ, Submodule.span_singleton_smul_eq hQNonneg.isUnit]

end ArithmeticCore.PluriformRegularity
