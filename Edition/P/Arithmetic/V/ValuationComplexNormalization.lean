/- Reading edition
Restricts complexes and their cores to smaller test sets and combines local valuation
estimates over a finite cover to establish conditions on normalized coordinates.
-/

import P.Arithmetic.N.NormalizationByLastCoordinate
import P.Arithmetic.Z.ZetaTwistMatchedSymmetries
import P.Arithmetic.V.ValuationEdgeResidueConditions
import P.Arithmetic.D.DirectionalValuationGrowthAssembly
import P.Arithmetic.G.GaussVertexFrameConstruction

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

def Statement2.CommonUnitResidueForFlatStep : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (X L : Γ) (basePoint46 : K),
  OcticBounds.NondegenerateSolution D b → isNormCompatible K S.projectedUnitValuation → Nonempty S.Dir → OcticBounds.Flat S b X → OcticBounds.HasCommonMinorBoundAndLamApprox S b L →
  S.projectedUnitValuation (algebraMap K F basePoint46) = L → ∃ c : K, ‖c‖ = 1 ∧ HasMaximalPairResidue D b basePoint46 c S.projectedUnitValuation ∧ ∀ d, HasMaximalPairResidue D b basePoint46 c (S.w d)

theorem finite_bounded_exponent_products {F : Type} [Field F] (N : ℕ) (L : List F) : (boundedLaurentProducts N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem finite_base_test_set (a : Fin 4 → F) : (OcticBounds.octicBaseSet D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, derivativeBracket D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def restrictComplexTests (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, hMulLeftLe, hHeightMul⟩ =>
    ⟨n, hn, u, a1, a2, a3, hMulLeftLe, fun g hg => hHeightMul g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def restrictCoreTests {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (restrictComplexTests C h) where
  core := c.core
  up := c.up
  permutePairing := c.permutePairing
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem base_algebraMap_eq_root (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).projectedUnitValuation (algebraMap K F k) = (C.S C.root).projectedUnitValuation (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have hDimShift : size2 ((C.S z).w d' (algebraMap K F k)) = size2 ((C.S y).w d (algebraMap K F k)) -
      len * secondaryOrder ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at hDimShift
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).projectedUnitValuation.ne_zero_iff.2 e
      have hLocalMaxEq := (C.S y).projectedUnitValuation.ne_zero_iff.2 e
      exact le_antisymm ((le_iff_dim_lt_or_eq_and_order_ge2 c1 hLocalMaxEq).2 (Or.inr ⟨hDimShift, by rw [(C.S y).real2, (C.S z).real2]⟩))
        ((le_iff_dim_lt_or_eq_and_order_ge2 hLocalMaxEq c1).2 (Or.inr ⟨hDimShift.symm, by rw [(C.S y).real2, (C.S z).real2]⟩))
def IsDominantScale (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (derivativeBracket D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (derivativeBracket D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem IsDominantScale.of_isEquiv (h : IsDominantScale D b k w) (e : w'.IsEquiv w) : IsDominantScale D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem IsDominantScale.normalizedBracketSup_eq (h : IsDominantScale D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = supCoordValuation w b) : normalizedBracketSup D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [ValuationComplexes.normalizedBracketSup, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem IsDominantScale.ne_zero5 (h : IsDominantScale D b k w) (s : OcticBounds.NondegenerateSolution D b) : k ≠ 0 := by
  rintro rfl
  exact s.bracket_ne_zero 0 1 (by decide) (by simpa using h.1 0 1)
theorem exists_scalar_attaining_minor_bound (S : DirectionalValuationSystem 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, IsDominantScale D b k S.projectedUnitValuation := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (derivativeBracket D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.projectedUnitValuation.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem val_digitCombo_div_le (h0 : b 3 ≠ 0) (h3 : w (b 3) = supCoordValuation w b) (i j : Fin 4) : w (derivativeBracket D b i j / b 3 ^ 2) ≤ normalizedBracketSup D w b := by
  rw [map_div₀, map_pow, h3, ValuationComplexes.normalizedBracketSup, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
theorem last_coord_max_and_scale_sq_eq (p1 : Statement2.NoSmallSelectedBlock) (p2 : Statement2.BalancedCaseBound) (S : DirectionalValuationSystem 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (hMapZetaPow : ζ ^ 8 = -1) (hs : OcticBounds.NondegenerateSolution D a) (hd : Nonempty S.Dir) (hO : ∀ d, OcticBounds.IsSelectionBound D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ gaussValuations K (a 1 / a 3)) (he : S.projectedUnitValuation.IsEquiv w) :
    S.projectedUnitValuation (a 3) = supCoordValuation S.projectedUnitValuation a ∧ normalizedBracketSup D S.projectedUnitValuation a ^ 2 = X := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = supCoordValuation (S.w d) a → S.projectedUnitValuation (a i) = supCoordValuation S.projectedUnitValuation a := fun d i h => by
    obtain ⟨k, hk⟩ := exists_coord_valuation_eq_max S.projectedUnitValuation a
    exact le_antisymm (coord_valuation_le_max _ _ _) (hk ▸ base_indicator_le_of_direction_le2 S d (h ▸ coord_valuation_le_max _ _ _))
  have hOthersMax : ∀ m, S.projectedUnitValuation (a m) ≠ supCoordValuation S.projectedUnitValuation a → ∀ d i, i ≠ m → S.w d (a i) = supCoordValuation (S.w d) a := fun m h d i hi => by
    have := max_pair_eq_maxValuation hMapZetaPow (p1 K F D _ _ a _ X (dir_lt_one_of_base_lt_one S d base_two_lt_one) hMapZetaPow hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.projectedUnitValuation (a 1) = S.projectedUnitValuation (a 3) := by
    have := he.eq_one_iff_eq_one.2 (gauss_valuation_parameter_eq_one hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.projectedUnitValuation.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.projectedUnitValuation (a 3) = supCoordValuation S.projectedUnitValuation a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (hOthersMax 3 h _ 1 (by decide))))
  have all : ∀ m, S.projectedUnitValuation (a m) = supCoordValuation S.projectedUnitValuation a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, hOthersMax m h d 1 (fun z => h (z ▸ t1.trans h3)), ← hOthersMax m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, hESpec⟩ := growthFunction_holds K F D S ((finite_base_test_set (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ OcticBounds.octicBaseSet D a, S.w e g = S.projectedUnitValuation g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | hNeZero97
    · simp
    · exact dirValuation_eq_base_of_order_zero S e (hESpec g (Finset.mem_erase.2 ⟨hNeZero97, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.projectedUnitValuation (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have hLocalMaxEq : supCoordValuation (S.w e) a = supCoordValuation S.projectedUnitValuation a := by simp only [supCoordValuation, c1]
  have hValEqBase : ∀ i j, S.w e (derivativeBracket D a i j) = S.projectedUnitValuation (derivativeBracket D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (dir_lt_one_of_base_lt_one S e base_two_lt_one) hMapZetaPow hs (hO e) fun i => by rw [c1, hLocalMaxEq, all]).2.1
  simp only [normalizedBracketSup, hLocalMaxEq, hValEqBase] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem finite_place_of_cover_estimates {V : Type} [Finite V] (S : V → DirectionalValuationSystem 2 K F D) {b : Fin 4 → F} {l : K} (W : OcticBounds.OcticMinorNonvanishingAndPlaceRegularity) (hf : RegularDerivationWithConstantKernel D)
    (hc : IsCurveFunctionField K F) (s : OcticBounds.NondegenerateSolution D b) (hlNeZero7 : l ≠ 0) (hN : ∀ x, isNormCompatible K (S x).projectedUnitValuation)
    (hCenteredValuationCover : ∀ w ∈ gaussValuations K (b 1 / b 3), ∃ x, (S x).projectedUnitValuation.IsEquiv w)
    (h : ∀ x, (∃ w ∈ gaussValuations K (b 1 / b 3), (S x).projectedUnitValuation.IsEquiv w) → (S x).projectedUnitValuation (b 3) = supCoordValuation (S x).projectedUnitValuation b ∧
      (∀ i j, (S x).projectedUnitValuation (derivativeBracket D b i j / b 3 ^ 2) ≤ (S x).projectedUnitValuation (algebraMap K F l)) ∧
      (S x).projectedUnitValuation (derivativeBracket D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    BaseHypotheses D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ gaussValuations K (b 1 / b 3), (S x).projectedUnitValuation.IsEquiv w) → (S x).projectedUnitValuation g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using bound_of_gauss_valuation_cover S (c := 1) hN hCenteredValuationCover fun x hx => by simpa using z x hx
  refine ⟨hf, hc, matched_div_last s, balancedPairMaxima_of_matched hf W (matched_div_last s), div_self (s.ne 3), hlNeZero7,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, strict_bound_of_finite_gauss_cover S hN hCenteredValuationCover fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).projectedUnitValuation.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact coord_valuation_le_max _ _ _
  · rw [normalizedDigitCombo, wronskPair_div_last b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).projectedUnitValuation.ne_zero_iff.2 ((map_ne_zero _).2 hlNeZero7)))]
    exact (h x hx).2.1 j i
  · rw [normalizedDigitCombo, wronskPair_div_last b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem normalization_reduction_of_local_data (p1 : Statement2.NoSmallSelectedBlock) (p2 : Statement2.BalancedCaseBound) (sf : Statement2.CommonUnitResidueForFlatStep) (hSupportPointFromFlatComplex : Statement2.SupportPointFromFlatComplex) (hMapsIntegerSteps : Statement2.VertexCompatibilityDescent)
    (hScalarResiduesAgree : Statement2.ScalarResiduesAgreeAcrossEdges) (hCoordinateResiduesAgree : Statement2.CoordinateResiduesAgreeAcrossEdges) : WeightedColumnReductionOfAuxiliaryData := by
  intro hR hCBound hCAux W hP hAuxW K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hMapZetaPow : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => OcticBounds.reorderCoordinates (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have hMatchedB : ∀ i, OcticBounds.NondegenerateSolution D (b i) := fun i => hb ▸ matched_weightedColumnBlocks hMapZetaPow (D.map_algebraMap ζ) hs i
  have hB0 : b 0 = a := by rw [hb]; rfl
  have ms := balancedPairMaxima_of_matched hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ gaussValuations K (b i 1 / b i 3), IsDominantScale D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := CoverLemmas.exists_gauss_vertex C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (hMatchedB i).bracket_ne_zero 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((hMatchedB i).ne 3))))
    obtain ⟨k, hk⟩ := exists_scalar_attaining_minor_bound (C.S x) ((hMatchedB i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, hEFinite, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, normalizedDerivativeRatio D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({normalizedDerivativeRatio D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (OcticBounds.octicBaseSet D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => OcticBounds.pairing_radical_bound D δ a (algebraMap K F ζ) ∪ E) ((finite_base_test_set a).union (Set.finite_range _))
    fun _ => (finite_bounded_exponent_products _ _).union hEFinite
  haveI := C.finite
  have hN := fun x => (h1 x).2
  have hCenteredValuationCover := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => base_algebraMap_eq_root C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have hSmallVal : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).projectedUnitValuation (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have hTriangle : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, OcticBounds.pairing_radical_bound D δ a (algebraMap K F ζ) ⊆ OcticBounds.pairing_radical_bound D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (restrictComplexTests C sub) hζ hs ms Set.subset_union_left (restrictCoreTests c sub)
  · replace hO : ∀ x d, OcticBounds.IsSelectionBound D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have hW0 := hCenteredValuationCover 0
    have hw0 := hw 0
    have hZ0 := hz 0
    have hRatioMem := fun j l => (hE 0 j l).2.1
    rw [hB0] at hW0 hw0 hZ0 hRatioMem
    obtain ⟨y, hy⟩ := hW0 _ hw0
    have hX : ∀ x, (C.S x).projectedUnitValuation (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := last_coord_max_and_scale_sq_eq p1 p2 (C.S y) hMapZetaPow hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (hZ0.of_isEquiv hy).normalizedBracketSup_eq (hs.ne 3) g1, g2]
    have mv : ∀ {shifts2 secondCoords : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        logDerivShiftApprox D a (k 0) shifts2 v → (∀ i, ‖shifts2 i - secondCoords i‖ < 1) → logDerivShiftApprox D a (k 0) secondCoords v := fun hWitness h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (hWitness _ (r j))) (hWitness _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨shifts2, hT3Zero, t0, hTBounded⟩, hClosed⟩ := hMapsIntegerSteps K F D _ _ C {shifts2 : Fin 4 → K // shifts2 3 = 0 ∧ shifts2 0 = shifts2 1 + shifts2 2 ∧ ∀ i, ‖shifts2 i‖ ≤ 1}
      (fun x θ => logDerivShiftApprox D a (k 0) θ.1 (C.S x).projectedUnitValuation ∧ ∀ d, logDerivShiftApprox D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => logDerivShiftApprox D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => hTriangle (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => hSmallVal x) h.1 r, fun d => mv (fun _ z => dir_lt_one_of_base_lt_one _ d (hSmallVal x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨shifts2, a1, a2, a3, hMulLeftLe, hHeightMul⟩ := balanced_case_of_decay_and_poly p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨shifts2, a1, a2, a3⟩, ⟨hMulLeftLe, hHeightMul⟩, hHeightMul⟩)
      fun e e' θ θ' he s s' => hCoordinateResiduesAgree K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (hRatioMem i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => max_pair_eq_maxValuation hMapZetaPow
          (p1 K F D _ _ a _ X (dir_lt_one_of_base_lt_one _ e'.2 base_two_lt_one) hMapZetaPow hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => obstruction_of_decay_poly_growth p1 p2 growthFunction_holds K F D (C.S x) a ζ X (k 0) shifts2 h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      hT3Zero t0 hTBounded (hClosed x).1 (hClosed x).2
    obtain ⟨v, hWitness⟩ := IsAlgClosed.exists_pow_nat_eq (shifts2 2 / shifts2 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v hWitness
    refine ⟨0, k 0 * shifts2 1, finite_place_of_cover_estimates C.S W hf hc hs (mul_ne_zero (hZ0.ne_zero5 hs) fun z => by simp [z] at g1) hN hW0
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact strict_bound_of_finite_gauss_cover C.S hN hW0 fun x hx => ((go x hx).2.2.2.2 v hWitness).2.2.1
    · exact strict_bound_of_finite_gauss_cover C.S hN hW0 fun x hx => ((go x hx).2.2.2.2 v hWitness).2.2.2
  · have hCase := hSupportPointFromFlatComplex K F D a ζ _ (restrictComplexTests C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (restrictCoreTests c sub) hN hR hCBound hCAux
      hF (hAuxW K F D a ζ _ (restrictComplexTests C sub) hζ hs ms Set.subset_union_left (restrictCoreTests c sub) X i L hF)
    have e : OcticBounds.reorderCoordinates (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF hCase
    replace hF : ∀ x, OcticBounds.Flat (C.S x) (b i) X ∧ OcticBounds.HasCommonMinorBoundAndLamApprox (C.S x) (b i) L := hF
    have s := hMatchedB i
    have hValNe := fun x => (C.S x).projectedUnitValuation.ne_zero_iff.2 (s.ne 3)
    have hEquivImp : ∀ x, (∃ w ∈ gaussValuations K (b i 1 / b i 3), (C.S x).projectedUnitValuation.IsEquiv w) →
        (∀ j, (C.S x).projectedUnitValuation (b i j) = supCoordValuation (C.S x).projectedUnitValuation (b i)) ∧ normalizedBracketSup D (C.S x).projectedUnitValuation (b i) = L ∧
        (C.S x).projectedUnitValuation (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).projectedUnitValuation (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (gauss_valuation_parameter_eq_one hw)
      rw [map_div₀, div_eq_one_iff_eq (hValNe x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := all_coords_max_and_octic_diff_lt _ D _ s.ne s.eq t1 σ hσ
      have reduce_last_normalized_ratio_eq_one := (hF x).2.1
      rw [OcticBounds.pairNormalizedMinorBound, pairMaxRatio, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ hValNe x), div_one] at reduce_last_normalized_ratio_eq_one
      exact ⟨g1, reduce_last_normalized_ratio_eq_one, ratios_close_of_eighth_powers _ base_two_lt_one s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := hCenteredValuationCover i _ (hw i)
    have hL : ∀ x, (C.S x).projectedUnitValuation (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := hEquivImp y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).of_isEquiv hy).normalizedBracketSup_eq (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := hMapsIntegerSteps K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => HasMaximalPairResidue D (b i) (k i) θ.1 (C.S x).projectedUnitValuation)
      (fun e θ => HasMaximalPairResidue D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], hTriangle⟩
      (fun x _ _ h r j l a1 a2 a3 hMulLeftLe => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 hMulLeftLe) (hSmallVal x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => hScalarResiduesAgree K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have basePoint46 := (hz i).ne_zero5 s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨finite_place_of_cover_estimates C.S W hf hc s (mul_ne_zero basePoint46 m0) hN (hCenteredValuationCover i) fun x hx => ?_,
      Or.inr ⟨⟨strict_bound_of_finite_gauss_cover C.S hN (hCenteredValuationCover i) fun x hx => (hEquivImp x hx).2.2.1,
        strict_bound_of_finite_gauss_cover C.S hN (hCenteredValuationCover i) fun x hx => (hEquivImp x hx).2.2.2⟩, hCase⟩⟩
    obtain ⟨g1, g2, -⟩ := hEquivImp x hx
    have hValM : (C.S x).projectedUnitValuation (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).projectedUnitValuation (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (hValNe x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, hValM, mul_one, hL, ← g2]; exact val_digitCombo_div_le (s.ne 3) (g1 3) j l
    · have reduce_last_normalized_ratio_eq_one := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 basePoint46; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show derivativeBracket D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (normalizedDerivativeRatio D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [normalizedDerivativeRatio, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, hValM, mul_one, mul_one, div_one]
      exact reduce_last_normalized_ratio_eq_one

end ArithmeticCore.GaussNorm
