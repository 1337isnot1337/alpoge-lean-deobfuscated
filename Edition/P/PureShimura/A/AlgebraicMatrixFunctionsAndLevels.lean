/- Reading edition
Builds a ring of matrix-valued polynomial functions with algebraic coefficients and shows
that it contains key entries and adjoint actions. Valuation filters then transfer
vanishing to small valuations, yielding a level bound.
-/

import P.PureShimura.U.UpperEigenspacePreservation
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.LevelBoundAlgebraic
open Matrix Complex PureShimura2.L PureShimura2.LinearGroup.SpecialPointFixing Filter
open MvPolynomial (aeval X C)

theorem dual_apply_sum_mul_eval (idealUnit : Siegel2.F.domainAutomorphismProperties) {ι : Type} [Fintype ι] {c : ι → ℂ} (a : ∀ i, IsIntegral ℚ (c i)) (φ : ℂ →ₗ[ℚ] ℚ) {l : ι → ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, l ⬝ᵥ (σ ∘ c) = 0) : l ⬝ᵥ (fun i => φ (c i)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ i, c i ∈ f.rootSet ℂ := ⟨∏ i, minpoly ℚ (c i), fun i =>
    (Polynomial.mem_rootSet_of_ne (Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (a i))).2 (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _))⟩
  have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
  replace hf := fun i => IntermediateField.subset_adjoin ℚ _ (hf i)
  generalize IntermediateField.adjoin ℚ (f.rootSet ℂ) = K at this hf
  have := Polynomial.IsSplittingField.finiteDimensional K f
  have := Normal.of_isSplittingField (E := K) f
  have : IsGalois ℚ K := {}
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (idealUnit K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  obtain ⟨b, hb⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective (φ ∘ₗ K.val.toLinearMap)
  rw [show (fun i => (φ (c i) : ℂ)) = ∑ τ : K ≃ₐ[ℚ] K, (τ b : ℂ) • (s τ ∘ c) from funext fun i => by
    have := congrArg (algebraMap K ℂ) (trace_eq_sum_automorphisms (K := ℚ) (b * ⟨c i, hf i⟩))
    rw [show Algebra.trace ℚ K (b * ⟨c i, hf i⟩) = φ (c i) from LinearMap.congr_fun hb ⟨c i, hf i⟩, map_sum] at this
    rw [Finset.sum_apply]
    exact ((map_ratCast _ _).symm.trans this).trans (Finset.sum_congr rfl fun τ _ => by
      rw [map_mul, map_mul]; exact congrArg _ (hs τ ⟨c i, hf i⟩).symm), dotProduct_sum]
  exact Finset.sum_eq_zero fun τ _ => by rw [dotProduct_smul, h, smul_zero]

abbrev AlgNumbers := algebraicClosure ℚ ℂ
abbrev augmentedCoords (R : Type) [CommRing R] {n : ℕ} (a : Vec2 n ℤ) : Vec2 n R := fun i => a i
theorem eventually_valuation_lt_one_of_vanishing {Ω τ : Type} [Finite τ] (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → τ → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) (g : MvPolynomial τ AlgNumbers)
    (h : ∀ x : τ → AlgNumbers, (∀ f : MvPolynomial τ AlgNumbers, (∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1) → aeval x f = 0) →
      aeval x g = 0) : ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) g) < 1 := by
  have it : ∀ f : MvPolynomial τ AlgNumbers, ∀ᶠ ω in 𝓛, aeval (pt ω) f ∈ O ω := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨N, hNNonZeroDivisor, k⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 a.2)).exists_integral_multiple
      refine (h1 _ (Int.natAbs_pos.2 hNNonZeroDivisor)).mono fun ω e => ?_
      obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O ω) (K := ℂ)).1 k.tower_top
      have v := (O ω).valuation_le_one b
      rw [show (b : ℂ) = _ from hb, zsmul_eq_mul, map_mul, show (O ω).valuation N = 1 by
        rcases Int.natAbs_eq N with q | q <;> rw [q] <;> simp only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg, e],
        one_mul] at v
      rw [MvPolynomial.aeval_C]
      exact ((O ω).valuation_le_one_iff _).1 v
    | add p q a b => exact (a.and b).mono fun ω e => by rw [map_add]; exact add_mem e.1 e.2
    | mul_X p t a => exact a.mono fun ω e => by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem e (h2 ω t)
  let J : Ideal (MvPolynomial τ AlgNumbers) :=
    { carrier := {f | ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1}
      add_mem' := fun a b => (Eventually.and a b).mono fun ω e => by
        rw [map_add]; exact Valuation.map_add_lt _ e.1 e.2
      zero_mem' := Eventually.of_forall fun ω => by rw [map_zero, map_zero]; exact zero_lt_one
      smul_mem' := fun c f a => (Eventually.and a (it c)).mono fun ω e => by
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left' (((O ω).valuation_le_one_iff _).2 e.2)).trans_lt e.1 }
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨m, hm⟩ := (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgNumbers) J).le h
  exact Eventually.mono hm fun ω e => not_le.1 fun k => e.not_ge (by rw [map_pow, map_pow]; exact one_le_pow₀ k)

variable {D : Datum2} {w w' : SquareMatrix D.n ℂ}
theorem one2 (idealUnit : Siegel2.F.domainAutomorphismProperties) (al : ∀ i j, IsIntegral ℚ (w i j)) (e : w * w' = 1) (a : harm D.L w)
    (f : ∀ b : Vec2 D.n ℤ, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer b) = 0) → w *ᵥ augmentedCoords ℂ b = augmentedCoords ℂ b)
    (k : ∀ σ : ℂ ≃+* ℂ, PreservesUpper D (w.map σ)) : w = 1 := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have s : permutationTags (Pi.single j 1 : Vec2 D.n ℝ) = Pi.single j 1 := funext fun k => by
    simp [permutationTags, Pi.single_apply, apply_ite ofReal]
  obtain ⟨c, hc⟩ : ∃ c, c = w *ᵥ Pi.single j 1 - Pi.single j 1 := ⟨_, rfl⟩
  have c1 : ∀ i, c i = (w - 1) i j := fun i => by simp [hc, Pi.single_apply, one_apply]
  have hAdPhiCompZero : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (φ ∘ c) = 0 := fun x m => funext fun i => ofReal_injective
    ((congrFun (complexAdjoint_complexify x _) i).symm.trans (dual_apply_sum_mul_eval idealUnit (fun i => by
      rw [c1, Matrix.sub_apply, one_apply]
      exact (al i j).sub (by split_ifs; exacts [isIntegral_one, isIntegral_zero])) φ fun σ => by
        have := triv (isHom_intMatrixToReal σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr a))
          ((map_mul σ.mapMatrix w w').symm.trans (by rw [e, map_one])) (k σ) (Pi.single j 1) m
        rw [s, show _ - _ = σ ∘ c from funext fun i => by simp [hc, Pi.single_apply, apply_ite σ]] at this
        exact congrFun this i))
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (φ ∘ c)
  choose b hd using hd
  replace hd : matrixCentralizer b = (d : ℚ) • (φ ∘ c) := funext fun i => (hd i).trans (zsmul_eq_mul _ _)
  have hAdBZero : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer b) = 0 := fun x m => by
    rw [hd, show countable_algebraicClosure_rat (_ • _) = ((d : ℚ) : ℝ) • countable_algebraicClosure_rat (φ ∘ c) from funext fun i => Rat.cast_mul _ _, mulVec_smul, hAdPhiCompZero x m, smul_zero]
  have hComplexPairingZero : c ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ augmentedCoords ℂ b = 0 := by
    rw [hc, sub_dotProduct, sub_eq_zero, ← vecMul_transpose, ← dotProduct_mulVec]
    refine (congrArg (fun z => _ ⬝ᵥ wᵀ *ᵥ _ *ᵥ z) (f b hAdBZero).symm).trans ?_
    rw [mulVec_mulVec, mulVec_mulVec, a.killingMatrix2 e]
  have hRationalPairingZero : (φ ∘ c) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ matrixCentralizer b = 0 := by
    rw [← map_zero φ, ← hComplexPairingZero, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, Function.comp_apply, ← map_smul, Rat.smul_def, mul_comm]
    simp [killingMatrix2, matrixCentralizer, mulVec, dotProduct]
  rw [hd, mulVec_smul, dotProduct_smul, smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))] at hRationalPairingZero
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  rw [← c1]
  refine Rat.cast_eq_zero.1 (congrFun (by_contra fun z => (twisted_killing_form_neg hBaseMemX (w := countable_algebraicClosure_rat (φ ∘ c)) z).ne ?_) i)
  rw [hAdPhiCompZero _ hBaseMemX, mulVec_zero, smul_zero, add_zero]
  simpa [countable_algebraicClosure_rat, killingMatrix2, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) hRationalPairingZero

section
variable {n : ℕ}
abbrev LayeredIndex (n : ℕ) := Bool × Fin n × Fin n
def coordMatrix {R : Type} (x : LayeredIndex n → R) (b : Bool) : SquareMatrix n R := of fun i j => x (b, i, j)
def evalMatrixSubring (n : ℕ) : Subring ((LayeredIndex n → ℂ) → SquareMatrix n ℂ) :=
  (Pi.ringHom fun x => (aeval x : MvPolynomial (LayeredIndex n) AlgNumbers →ₐ[AlgNumbers] ℂ).toRingHom.mapMatrix).range
theorem keyMatrix_mem_polyRing (b : Bool) : (coordMatrix · b) ∈ evalMatrixSubring n := ⟨coordMatrix X b, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_X _ _⟩
theorem const_mem_polyRing_of_algebraic {M : SquareMatrix n ℂ} (h : ∀ i j, M i j ∈ AlgNumbers) : (fun _ => M) ∈ evalMatrixSubring n :=
  ⟨of fun i j => C ⟨_, h i j⟩, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_C _ _⟩
theorem ad_mulVec_mem_polyRing (L : LieLattice2 n) {F : (LayeredIndex n → ℂ) → SquareMatrix n ℂ} (h : F ∈ evalMatrixSubring n) (a : Vec2 n ℤ) :
    (fun x => ad L ℂ (F x *ᵥ augmentedCoords ℂ a)) ∈ evalMatrixSubring n := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨ad L _ (p *ᵥ augmentedCoords _ a), funext fun x => (SpecialPointTorsion.ad_map_ringHom _ _).trans (congrArg _ (funext fun i =>
    (RingHom.map_mulVec _ p _ i).trans (congrFun (congrArg _ (funext fun j => map_intCast _ _)) i)))⟩
theorem eventually_small_of_vanishing {Ω : Type} (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → LayeredIndex n → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) {G} (g : G ∈ evalMatrixSubring n)
    (h : ∀ x, (∀ t, IsIntegral ℚ (x t)) → (∀ F ∈ evalMatrixSubring n, (∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (F (pt ω) i j) < 1) → F x = 0) →
      G x = 0) : ∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (G (pt ω) i j) < 1 := by
  obtain ⟨g, rfl⟩ := g
  refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_valuation_lt_one_of_vanishing 𝓛 O pt h1 h2 (g i j) fun x hx => ?_
  have e := MvPolynomial.aeval_algebraMap_apply (R := AlgNumbers) ℂ x
  refine (map_eq_zero (algebraMap AlgNumbers ℂ)).1 ((e _).symm.trans (congrFun (congrFun (h _ (fun t => (x t).2) ?_) i) j))
  rintro _ ⟨p, rfl⟩ k
  exact Matrix.ext fun i j => (e (p i j)).trans ((congrArg _ (hx _ (k.mono fun ω c => c i j))).trans (map_zero _))
end
theorem conj_entry_mem_algebraic {y : Vec2 D.n ℝ} (al : ∀ i j, IsAlgebraic ℚ (D.bracket2 y i j)) {δ : IntGL D.n} (g : IsAut2 D.L D.y₀ δ) (σ : ℂ ≃+* ℂ) (i j) :
    (D.bracket2 (act2 δ y)).map σ i j ∈ AlgNumbers := by
  refine IsIntegral.map σ.toRingHom.toRatAlgHom (?_ : D.bracket2 (act2 δ y) i j ∈ AlgNumbers)
  rw [upperProj_eq, show permutationTags (act2 δ y) = hgZero2 ℂ δ *ᵥ permutationTags y from (complexify_mulVec2 _ _).trans (congrArg (· *ᵥ _)
    (Matrix.ext fun i j => ofReal_intCast _)), harm.scaling_zero_iff_components (cast_matrix_intertwines_ad g) (cast_integral_matrix_inv_products _).1, negProj_conj (cast_integral_matrix_inv_products _).2, ← upperProj_eq]
  simp only [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (intCast_mem _ _) (mem_algebraicClosure_iff.2 (al l k)))
    (intCast_mem _ _)
theorem exists_integral_inverse_pair {n : ℕ} (O : ValuationSubring ℂ) (w : SquareMatrix n ℤ) (h : O.valuation (w.det : ℂ) = 1) : ∃ x : LayeredIndex n → ℂ,
    (∀ t, x t ∈ O) ∧ coordMatrix x true = (Int.castRingHom ℂ).mapMatrix w ∧ coordMatrix x true * coordMatrix x false = 1 :=
  ⟨fun t => cond t.1 (w t.2.1 t.2.2) ((w.det : ℂ)⁻¹ * w.adjugate t.2.1 t.2.2), fun ⟨b, i, j⟩ => by
    cases b
    · exact mul_mem ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])) (intCast_mem _ _)
    · exact intCast_mem _ _, rfl, by
    show (Int.castRingHom ℂ).mapMatrix w * ((w.det : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix w.adjugate) = 1
    rw [mul_smul_comm, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, inv_smul_smul₀
      fun z => zero_ne_one ((map_zero _).symm.trans ((congrArg _ z.symm).trans h))]⟩
theorem exists_integral_lift2 {Ω ι : Type} (O : Ω → ValuationSubring ℂ) (P : ι → Ω → Prop) : ∃ 𝓛 : Filter Ω, ∀ A : Ω → Prop, (∀ᶠ ω in 𝓛, A ω) ↔
    ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → A ω := by
  classical
  exact ⟨{
    sets := {A | ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → ω ∈ A}
    univ_sets := ⟨1, ∅, one_pos, fun _ _ _ => trivial⟩
    sets_of_superset := fun ⟨N, Δ, p, h⟩ s => ⟨N, Δ, p, fun ω a b => s (h ω a b)⟩
    inter_sets := fun ⟨N, Δ, p, h⟩ ⟨N', Δ', p', h'⟩ => ⟨N * N', Δ ∪ Δ', mul_pos p p', fun ω a b => by
      have l : ∀ N : ℕ, (O ω).valuation N ≤ 1 := fun N => ((O ω).valuation_le_one_iff _).2 (natCast_mem _ N)
      rw [Nat.cast_mul, map_mul] at a
      exact ⟨h ω (eq_one_of_one_le_mul_left (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_left _ c),
        h' ω (eq_one_of_one_le_mul_right (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_right _ c)⟩⟩ },
    fun _ => Iff.rfl⟩

theorem level_bound_of_automorphisms_and_theta_base (idealUnit : Siegel2.F.domainAutomorphismProperties) (lv : F.CanonicalHeights2) (bs : ThetaBaseExistence) : levelBoundFromInputs := by
  intro _ _ ch hFirstInput hSecondInput D y m al
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ : D.level2 3 => (((lv D 3).1 _).1 δ.2).1
  let Ω := {p : ValuationSubring ℂ × SquareMatrix D.n ℤ // p.1.valuation (p.2.det : ℂ) = 1 ∧
    (∀ a i j, p.1.valuation ((p.2 * ad D.L ℤ a - ad D.L ℤ (p.2 *ᵥ a) * p.2) i j : ℂ) < 1) ∧
    ∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) → ∀ i, p.1.valuation ((p.2 *ᵥ a - a) i : ℂ) < 1}
  obtain ⟨𝓛, hL⟩ := exists_integral_lift2 (Ω := Ω) (·.1.1) fun (δ : D.level2 3) ω => ∀ (σ : ℂ ≃+* ℂ) i j, ω.1.1.valuation
    (((1 - (D.bracket2 (act2 δ.1 y)).map σ) * ω.1.2.map (Int.cast : ℤ → ℂ) * (D.bracket2 (act2 δ.1 y)).map σ : SquareMatrix D.n ℂ) i j) < 1
  choose pt p0 p1 p2 using fun ω : Ω => exists_integral_inverse_pair ω.1.1 ω.1.2 ω.2.1
  have mv : ∀ (W : SquareMatrix D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ augmentedCoords ℂ a = augmentedCoords ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (augmentedCoords ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (SpecialPointTorsion.ad_map_ringHom (Int.castRingHom ℂ) a).symm
  have hConstCastMatrixMem : ∀ W : SquareMatrix D.n ℤ, (fun _ => (Int.castRingHom ℂ).mapMatrix W) ∈ evalMatrixSubring D.n := fun W =>
    const_mem_polyRing_of_algebraic fun i j => intCast_mem _ (W i j)
  refine ((hL _).1 (eventually_small_of_vanishing 𝓛 (·.1.1) pt (fun N p => (hL _).2 ⟨N, ∅, p, fun _ a _ => a⟩) p0
    (sub_mem (keyMatrix_mem_polyRing true) (one_mem _)) fun x x1 us => sub_eq_zero.2 (one2 idealUnit (w := coordMatrix x true) (w' := coordMatrix x false)
      (fun i j => x1 _) (sub_eq_zero.1 (us _ (sub_mem (mul_mem (keyMatrix_mem_polyRing true) (keyMatrix_mem_polyRing false)) (one_mem _))
        (.of_forall fun ω i j => ?_))) (fun z => ?_) (fun a c => funext fun i => ?_) fun σ =>
          preservesUpper_of_dense_subset ch hFirstInput (S := Set.range fun δ : D.level2 3 => act2 δ.1 y) (Set.range_subset_iff.2 fun δ => (g δ).2.le ⟨y, m, rfl⟩)
            (fun P k => (hSecondInput D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
            (Set.forall_mem_range.2 fun δ => ?_)))).imp fun N => Exists.imp fun Δ => And.imp_right
              fun h O w a c1 c2 hCoeff k i j => ?_
  rotate_right
  · have := h ⟨(O, w), c1, c2, hCoeff⟩ a k i j
    simp only [Pi.sub_apply, Pi.one_apply, p1] at this
    rwa [← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have hAdIntertwine : ∀ a, coordMatrix x true * ad D.L ℂ (augmentedCoords ℂ a) = ad D.L ℂ (coordMatrix x true *ᵥ augmentedCoords ℂ a) * coordMatrix x true := fun a => by
      rw [az]
      refine sub_eq_zero.1 (us _ (sub_mem (mul_mem (keyMatrix_mem_polyRing true) (hConstCastMatrixMem _)) (mul_mem (ad_mulVec_mem_polyRing D.L (keyMatrix_mem_polyRing true) a) (keyMatrix_mem_polyRing true)))
        (.of_forall fun ω i j => ?_))
      simp only [Pi.sub_apply, Pi.mul_apply, p1, mv, az]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ω.2.2.1 a i j
    have s : ∀ i, (Pi.single i 1 : Vec2 D.n ℂ) = augmentedCoords ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [augmentedCoords, Pi.single_apply]; split_ifs <;> simp
    rw [pi_eq_sum_univ' z]
    simp only [ad_sum, ad_smul, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    simp only [s, hAdIntertwine]
  · refine sub_eq_zero.1 (congrFun (congrFun (us _ (sub_mem (mul_mem (keyMatrix_mem_polyRing true) (hConstCastMatrixMem (of fun i _ => a i)))
      (hConstCastMatrixMem (of fun i _ => a i))) (.of_forall fun ω i j => ?_)) i) i)
    simp only [Pi.sub_apply, Pi.mul_apply, p1]
    rw [← map_mul, ← map_sub]
    exact ω.2.2.2 a c i
  · have q := const_mem_polyRing_of_algebraic (conj_entry_mem_algebraic al (g δ) σ.symm)
    have := congrArg σ.mapMatrix (us _ (mul_mem (mul_mem (sub_mem (one_mem _) q) (keyMatrix_mem_polyRing true)) q)
      ((hL _).2 ⟨1, {δ}, one_pos, fun ω _ k i j => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p1]
        exact k δ (Finset.mem_singleton_self δ) σ.symm i j⟩))
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.bracket2 (act2 δ.1 y)).map σ.symm) = D.bracket2 (act2 δ.1 y) from σ.mapMatrix.apply_symm_apply _] at this

end PureShimura2.H.LevelBoundAlgebraic
