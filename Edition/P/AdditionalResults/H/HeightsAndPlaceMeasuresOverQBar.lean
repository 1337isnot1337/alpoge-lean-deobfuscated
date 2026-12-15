/- Reading edition
Defines normalized affine heights on tuples of algebraic numbers and an outer measure on
nontrivial valuation subrings of ℚ̄ via finite places, proving height invariances,
subadditivity, and finiteness of bad-place masses.
-/

import P.AdditionalResults.N.NumberFieldPlacesAndHeightBaseChange
import P.AdditionalResults.P.PrimeValuationsAndSimpleRootClosure
import P.AdditionalResults.D.DiscriminantDividesPrimeSupportPower
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open NumberField Height Module ArithmeticBackground ENNReal
noncomputable section

structure HeightElimination where
  F : IntermediateField ℚ Qbar
  fin : FiniteDimensional ℚ F
instance (K : HeightElimination) : NumberField K.F := { to_finiteDimensional := K.fin }
def HeightElimination.gen {ι : Type} [Fintype ι] (x : ι → Qbar) : HeightElimination := ⟨IntermediateField.adjoin ℚ (Set.range x),
  IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral⟩
theorem HeightElimination.mem_gen2 {ι : Type} [Fintype ι] (x : ι → Qbar) (i : ι) : x i ∈ (HeightElimination.gen x).F :=
  IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
def HeightElimination.sup2 (K K' : HeightElimination) : HeightElimination := ⟨K.F ⊔ K'.F, by have := K.fin; have := K'.fin; infer_instance⟩

def algebraicTupleLogHeight {ι : Type} [Fintype ι] (x : ι → Qbar) : ℝ :=
  logHeight (fun i => (⟨x i, HeightElimination.mem_gen2 x i⟩ : (HeightElimination.gen x).F)) / finrank ℚ (HeightElimination.gen x).F

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
theorem prod_infinitePlace_sup_eq_prod_embeddings {α K : Type*} [Field K] [NumberField K] (a : α → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (a i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (a i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (a i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      ⨆ i, ‖φ (a i)‖ = ⨆ i, w (a i) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem prod_embeddings_comp_eq_pow_finrank2 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : (K →+* ℂ) → ℝ) :
    ∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L)) = (∏ φ : K →+* ℂ, f φ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => DFunLike.congr_fun ψ.2 r }
      invFun := fun g => ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun ψ => rfl
      right_inv := fun g => rfl }

theorem mulHeight_algebraMap_eq_pow3 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight a ^ finrank K L := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose b hb using hc
  have hc0 : ((c : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.2
  set d : K := ((c : 𝓞 K) : K)
  have hbEq : (fun i => ((b i : 𝓞 K) : K)) = d • a := by
    funext i
    simpa [Algebra.smul_def] using hb i
  have hbL : (fun i => algebraMap K L (b i)) =
      algebraMap K L d • fun i => algebraMap K L (a i) := by
    funext i
    have hi := congr_fun hbEq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hK0 : (fun i => ((b i : 𝓞 K) : K)) ≠ 0 := by
    rw [hbEq]
    exact smul_ne_zero hc0 ha
  have hbNe2 : b ≠ 0 := fun h => hK0 (by simp [h]; rfl)
  let b' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (b i)
  have hbCoeNe : (fun i => ((b' i : 𝓞 L) : L)) ≠ 0 := by
    intro h
    refine hK0 (funext fun i => (algebraMap K L).injective ?_)
    have hi : ((b' i : 𝓞 L) : L) = 0 := congr_fun h i
    rw [Pi.zero_apply, map_zero]
    exact hi
  have hbLiftNe : b' ≠ 0 := fun h => hbCoeNe (by simp [h]; rfl)
  have hSpanMap : Ideal.span (Set.range b') =
      (Ideal.span (Set.range b)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have eK := absNorm_mul_finprod_finitePlace_eq_one hbNe2
  have eL := absNorm_mul_finprod_finitePlace_eq_one hbLiftNe
  rw [hSpanMap, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at eL
  rw [← mulHeight_smul_eq_mulHeight a hc0, ← hbEq,
    ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0), ← hbL]
  change mulHeight (fun i => ((b' i : 𝓞 L) : L)) = _
  rw [NumberField.mulHeight_eq hbCoeNe, NumberField.mulHeight_eq hK0,
    eq_inv_of_mul_eq_one_right eK, eq_inv_of_mul_eq_one_right eL,
    prod_infinitePlace_sup_eq_prod_embeddings, prod_infinitePlace_sup_eq_prod_embeddings]
  have hNormBound := prod_embeddings_comp_eq_pow_finrank2 (L := L) (fun φ : K →+* ℂ => ⨆ i, ‖φ (b i)‖)
  change ∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖ = _ at hNormBound
  change (∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖) * _ = _
  rw [hNormBound]
  push_cast
  rw [mul_pow, inv_pow]

theorem logHeight_algebraMap_eq_mul {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    logHeight (fun i => algebraMap K L (a i)) = finrank K L * logHeight a := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_algebraMap_eq_pow3,
    Real.log_pow]

theorem affineHeight_comp_embedding (K : HeightElimination) (x : ι → K.F) :
    algebraicTupleLogHeight (fun i => (x i : Qbar)) = logHeight x / finrank ℚ K.F := by
  set K₀ := HeightElimination.gen (fun i => (x i : Qbar))
  have hle : K₀.F ≤ K.F :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2)
  let _ : Algebra K₀.F K.F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₀.F K.F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hx : (fun i => algebraMap K₀.F K.F ⟨x i, HeightElimination.mem_gen2 _ i⟩) = x :=
    funext fun i => Subtype.ext rfl
  have h1 := logHeight_algebraMap_eq_mul (K := K₀.F) (L := K.F)
    (fun i => (⟨x i, HeightElimination.mem_gen2 _ i⟩ : K₀.F))
  rw [hx] at h1
  have hpos : (0 : ℝ) < finrank K₀.F K.F := Nat.cast_pos.mpr Module.finrank_pos
  have hFinrankPos9 : (0 : ℝ) < finrank ℚ K₀.F := Nat.cast_pos.mpr Module.finrank_pos
  have : Module.Free K₀.F K.F := Module.Free.of_divisionRing _ _
  change logHeight (fun i => (⟨x i, HeightElimination.mem_gen2 _ i⟩ : K₀.F)) / (finrank ℚ K₀.F : ℝ) = _
  rw [h1, ← Module.finrank_mul_finrank ℚ K₀.F K.F]
  push_cast
  field_simp
theorem normalized_log_height_nonneg3 (x : ι → Qbar) : 0 ≤ algebraicTupleLogHeight x :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem affineHeight_smul3 (x : ι → Qbar) {c : Qbar} (hc : c ≠ 0) : algebraicTupleLogHeight (c • x) = algebraicTupleLogHeight x := by
  let y : Option ι → Qbar := fun o => o.elim c x
  let K := HeightElimination.gen y
  let x' : ι → K.F := fun i => ⟨x i, HeightElimination.mem_gen2 y (some i)⟩
  let c' : K.F := ⟨c, HeightElimination.mem_gen2 y none⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h1 := affineHeight_comp_embedding K (c' • x')
  have h2 := affineHeight_comp_embedding K x'
  rw [Height.logHeight_smul_eq_logHeight x' hc'] at h1
  exact h1.trans h2.symm
theorem affineHeight_pow (x : ι → Qbar) (n : ℕ) : algebraicTupleLogHeight (fun i => x i ^ n) = n * algebraicTupleLogHeight x := by
  let y : ι → (HeightElimination.gen x).F := fun i => ⟨x i, HeightElimination.mem_gen2 x i⟩
  have h := affineHeight_comp_embedding (HeightElimination.gen x) (y ^ n)
  simp only [Pi.pow_apply, IntermediateField.coe_pow, logHeight_pow] at h
  rw [h, mul_div_assoc]
  rfl
theorem affineHeight_const (c : Qbar) : algebraicTupleLogHeight (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [algebraicTupleLogHeight, logHeight_eq_zero_of_subsingleton, zero_div]
  · set y : (HeightElimination.gen fun _ : ι => c).F := ⟨c, HeightElimination.mem_gen2 _ i₀⟩
    have hy : (fun i => (⟨c, HeightElimination.mem_gen2 (fun _ : ι => c) i⟩ : (HeightElimination.gen fun _ : ι => c).F)) = y • 1 :=
      funext fun i => Subtype.ext (by simp [y])
    rw [algebraicTupleLogHeight, hy]
    rcases eq_or_ne y 0 with hc | hc
    · rw [hc, zero_smul, logHeight_zero, zero_div]
    · rw [logHeight_smul_eq_logHeight _ hc, logHeight_one, zero_div]
theorem affineHeight_mul_outer {x : ι → Qbar} {y : ι' → Qbar} (hx : x ≠ 0) (hy : y ≠ 0) :
    algebraicTupleLogHeight (fun p : ι × ι' => x p.1 * y p.2) = algebraicTupleLogHeight x + algebraicTupleLogHeight y := by
  set K : HeightElimination := (HeightElimination.gen x).sup2 (HeightElimination.gen y)
  have hxMemF : ∀ i, x i ∈ K.F := fun i => (le_sup_left : (HeightElimination.gen x).F ≤ _) (HeightElimination.mem_gen2 x i)
  have my : ∀ j, y j ∈ K.F := fun j => (le_sup_right : (HeightElimination.gen y).F ≤ _) (HeightElimination.mem_gen2 y j)
  set x' : ι → K.F := fun i => ⟨x i, hxMemF i⟩
  set y' : ι' → K.F := fun j => ⟨y j, my j⟩
  have hx' : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  have hy' : y' ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨j, fun h => hj (congrArg Subtype.val h)⟩
  have e1 : algebraicTupleLogHeight x = logHeight x' / finrank ℚ K.F := affineHeight_comp_embedding K x'
  have e2 : algebraicTupleLogHeight y = logHeight y' / finrank ℚ K.F := affineHeight_comp_embedding K y'
  have hMulLe63 : algebraicTupleLogHeight (fun p : ι × ι' => x p.1 * y p.2) =
      logHeight (fun p : ι × ι' => x' p.1 * y' p.2) / finrank ℚ K.F :=
    affineHeight_comp_embedding K (fun p : ι × ι' => x' p.1 * y' p.2)
  rw [e1, e2, hMulLe63, logHeight_fun_mul_eq hx' hy', add_div]
end

def NontrivialValuationSubring : Type := {O : ValuationSubring Qbar // O ≠ ⊤}
abbrev NontrivialValuationSubring.v (O : NontrivialValuationSubring) := O.1.valuation
def NontrivialValuationSubring.residuePrime2 (O : NontrivialValuationSubring) : ℕ := sInf {n : ℕ | 0 < n ∧ O.v (n : Qbar) < 1}
theorem valuation_le_one_of_isIntegral8 (O : ValuationSubring Qbar) {x : Qbar}
    (hx : IsIntegral ℤ x) : O.valuation x ≤ 1 := by
  have h : IsIntegral O x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact O.valuation_le_one y

theorem exists_heightOneSpectrum_of_place (K : HeightElimination) (O : NontrivialValuationSubring) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F),
      ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : Qbar) < 1 := by
  have hle (a : 𝓞 K.F) : O.v ((a : K.F) : Qbar) ≤ 1 :=
    valuation_le_one_of_isIntegral8 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F Qbar))
  let φ : 𝓞 K.F →+* O.1 :=
    ((algebraMap K.F Qbar).comp (algebraMap (𝓞 K.F) K.F)).codRestrict O.1.toSubring
      fun a => (O.1.valuation_le_one_iff _).mp (hle a)
  let P : Ideal (𝓞 K.F) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hP (a : 𝓞 K.F) : a ∈ P ↔ O.v ((a : K.F) : Qbar) < 1 := O.1.valuation_lt_one_iff (φ a)
  obtain ⟨x, hx⟩ : ∃ x : Qbar, x ∉ O.1 := by
    by_contra! h
    exact O.2 (top_unique fun x _ => h x)
  obtain ⟨n, hnNe, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hlt : O.v (n : Qbar) < 1 := by
    have h1 := valuation_le_one_of_isIntegral8 O.1 hn
    have h2 : 1 < O.v x := by
      rw [← not_le, O.1.valuation_le_one_iff]; exact hx
    rw [zsmul_eq_mul, map_mul] at h1
    by_contra! h3
    exact absurd (h1.trans_lt' (h2.trans_le (le_mul_of_one_le_left' h3))) (lt_irrefl _)
  refine ⟨⟨P, Ideal.comap_isPrime φ _, fun h => ?_⟩, hP⟩
  have : (n : 𝓞 K.F) ∈ P := (hP _).mpr (by simpa using hlt)
  rw [h, Ideal.mem_bot] at this
  exact hnNe (by exact_mod_cast this)

theorem valuation_le_iff_of_matching_prime (K : HeightElimination) (O : NontrivialValuationSubring) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F))
    (hWitness : ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : Qbar) < 1) (x y : K.F) :
    O.v (x : Qbar) ≤ O.v (y : Qbar) ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  let w := O.1.valuation.comap (algebraMap K.F Qbar)
  have hw (z : K.F) : w z = O.v (z : Qbar) := rfl
  have hle (a : 𝓞 K.F) : w (algebraMap (𝓞 K.F) K.F a) ≤ 1 :=
    valuation_le_one_of_isIntegral8 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F Qbar))
  have hsub : (v.valuation K.F).valuationSubring ≤ w.valuationSubring := by
    intro z hz
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K.F) z hz
    have hValOne : w (algebraMap (𝓞 K.F) K.F d) = 1 :=
      le_antisymm (hle d) (not_lt.mp fun h => hd ((hWitness d).mpr h))
    have h := congrArg w hnd
    rw [map_mul, hValOne, mul_one] at h
    show w z ≤ 1
    rw [h]
    exact hle n
  have htop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    refine (w.valuationSubring_eq_top_iff.mp h) ⟨⟨algebraMap (𝓞 K.F) K.F a, ?_, ((hWitness a).mp ha).ne⟩⟩
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K.F) K.F)).mpr ha0
  have : Ring.KrullDimLE 1 (v.valuation K.F).valuationSubring :=
    inferInstanceAs (Ring.KrullDimLE 1 (v.valuation K.F).integer)
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub htop
  exact (((v.valuation K.F).isEquiv_iff_valuationSubring w).mpr heq x y).symm

theorem finitePlace_le_iff_valuation_le (K : HeightElimination) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) (x y : K.F) :
    FinitePlace.mk v x ≤ FinitePlace.mk v y ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem exists_valuationSubring_of_prime2 (K : HeightElimination) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) :
    ∃ O : NontrivialValuationSubring, ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : Qbar) < 1 := by
  let f : (v.valuation K.F).integer →+* Qbar :=
    (algebraMap K.F Qbar).comp (v.valuation K.F).integer.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key (a : 𝓞 K.F) : a ∈ v.asIdeal ↔ B.valuation ((a : K.F) : Qbar) < 1 := by
    have ha : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ 1 := v.valuation_le_one a
    let b : (v.valuation K.F).integer := ⟨_, ha⟩
    rw [← v.valuation_lt_one_iff_mem (K := K.F) a]
    have h1 : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) < 1 ↔ ¬ IsUnit b := by
      rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
      exact and_iff_right ha
    have h2 : B.valuation ((a : K.F) : Qbar) < 1 ↔ ¬ IsUnit (f.codRestrict B.toSubring hB b) := by
      change B.valuation ((f.codRestrict B.toSubring hB b : B) : Qbar) < 1 ↔ _
      rw [← B.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2, isUnit_map_iff]
  refine ⟨⟨B, fun h => ?_⟩, key⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine (B.eq_top_iff.mp h) ⟨⟨((a : K.F) : Qbar), ?_, ((key a).mp ha).ne⟩⟩
  rw [Valuation.ne_zero_iff]
  exact_mod_cast ha0

theorem exists_surjective_finite_place_restriction (K : HeightElimination) : ∃ ρ : NontrivialValuationSubring → FinitePlace K.F, Function.Surjective ρ ∧
    ∀ O (x y : K.F), ρ O x ≤ ρ O y ↔ O.v x ≤ O.v y := by
  choose v hWitness using exists_heightOneSpectrum_of_place K
  refine ⟨fun O => FinitePlace.mk (v O), fun w => ?_, fun O x y => ?_⟩
  · obtain ⟨O, hO⟩ := exists_valuationSubring_of_prime2 K (FinitePlace.maximalIdeal w)
    refine ⟨O, (congrArg FinitePlace.mk ?_).trans (FinitePlace.mk_maximalIdeal w)⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => (hWitness O a).trans (hO a).symm)
  · exact (finitePlace_le_iff_valuation_le K (v O) x y).trans (valuation_le_iff_of_matching_prime K O (v O) (hWitness O) x y).symm
def HeightElimination.upper_companion (K : HeightElimination) : NontrivialValuationSubring → FinitePlace K.F := (exists_surjective_finite_place_restriction K).choose
theorem HeightElimination.placeMap_surjective (K : HeightElimination) : Function.Surjective K.upper_companion := (exists_surjective_finite_place_restriction K).choose_spec.1
theorem HeightElimination.upper_companion_le_iff (K : HeightElimination) (O : NontrivialValuationSubring) (x y : K.F) : K.upper_companion O x ≤ K.upper_companion O y ↔ O.v x ≤ O.v y := (exists_surjective_finite_place_restriction K).choose_spec.2 O x y
theorem HeightElimination.placeMap_natCast_lt_one_iff (K : HeightElimination) (O : NontrivialValuationSubring) (n : ℕ) :
    K.upper_companion O (n : K.F) < 1 ↔ O.v (n : Qbar) < 1 := by
  have h := K.upper_companion_le_iff O 1 (n : K.F)
  rw [map_one] at h
  have hc : (((n : K.F) : Qbar)) = (n : Qbar) := by simp
  have h1 : (((1 : K.F) : Qbar)) = 1 := by simp
  rw [hc, h1, map_one] at h
  rw [← not_le, ← not_le, h]

theorem HeightElimination.residuePrime_placeMap (K : HeightElimination) (O : NontrivialValuationSubring) : residuePrime (K.upper_companion O) = O.residuePrime2 := by
  unfold residuePrime NontrivialValuationSubring.residuePrime2
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, HeightElimination.placeMap_natCast_lt_one_iff]
theorem NontrivialValuationSubring.exists_natCast_val_lt_one (O : NontrivialValuationSubring) : ∃ n : ℕ, 0 < n ∧ O.v (n : Qbar) < 1 := by
  by_contra h
  push Not at h
  apply O.2
  rw [eq_top_iff]
  intro x _
  have hWitness : ∀ n : ℕ, 0 < n → O.v (n : Qbar) = 1 := fun n hn =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)) (h n hn)
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, hm, hint⟩ := hx.exists_integral_multiple
  have hO : IsIntegral O.1 (m • x) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  have hValSmulLe : O.v (m • x) ≤ 1 := by
    rw [← hy]
    exact O.1.valuation_le_one y
  have hvm : O.v (m : Qbar) = 1 := by
    rcases Int.natAbs_eq m with h' | h'
    · rw [h', Int.cast_natCast]
      exact hWitness _ (Int.natAbs_pos.2 hm)
    · rw [h', Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
      exact hWitness _ (Int.natAbs_pos.2 hm)
  rw [zsmul_eq_mul, map_mul, hvm, one_mul] at hValSmulLe
  exact (O.1.valuation_le_one_iff x).1 hValSmulLe

theorem NontrivialValuationSubring.residue_prime_and_dvd_iff (O : NontrivialValuationSubring) : O.residuePrime2.Prime ∧ ∀ n : ℕ, O.v (n : Qbar) < 1 ↔ O.residuePrime2 ∣ n := by
  have hle : ∀ n : ℕ, O.v (n : Qbar) ≤ 1 := fun n =>
    (O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)
  have hmem : O.residuePrime2 ∈ {n : ℕ | 0 < n ∧ O.v (n : Qbar) < 1} :=
    Nat.sInf_mem (NontrivialValuationSubring.exists_natCast_val_lt_one O)
  have hdvd : ∀ n : ℕ, O.v (n : Qbar) < 1 ↔ O.residuePrime2 ∣ n := by
    intro n
    constructor
    · intro hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      have hlt : n % O.residuePrime2 < O.residuePrime2 := Nat.mod_lt _ hmem.1
      have hWitness : O.v ((n % O.residuePrime2 : ℕ) : Qbar) < 1 := by
        have hsub : ((n % O.residuePrime2 : ℕ) : Qbar) = n - O.residuePrime2 * (n / O.residuePrime2 : ℕ) := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast Nat.mod_add_div n O.residuePrime2
        rw [hsub]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hmem.2
      exact (not_le.2 hlt) (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, hWitness⟩)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle k)) hmem.2
  refine ⟨Nat.prime_iff.2 ⟨hmem.1.ne', ?_, ?_⟩, hdvd⟩
  · rw [Nat.isUnit_iff]
    intro h1
    have h2 := hmem.2
    rw [h1, Nat.cast_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro a b hab
    rw [← hdvd, Nat.cast_mul, map_mul] at hab
    rw [← hdvd, ← hdvd]
    by_contra hc
    push Not at hc
    rw [le_antisymm (hle a) hc.1, le_antisymm (hle b) hc.2, one_mul] at hab
    exact lt_irrefl _ hab
instance : Nonempty NontrivialValuationSubring := by
  let K : HeightElimination := HeightElimination.gen fun _ : Unit => (0 : Qbar)
  obtain ⟨ρ, hρ, -⟩ := exists_surjective_finite_place_restriction K
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K.F)
  obtain ⟨O, -⟩ := hρ (FinitePlace.mk ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩)
  exact ⟨O⟩
theorem exists_int_matrix_multiple (c : Qbar) : ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring Qbar, (N : Qbar) * c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun O => ?_⟩
  have habs : IsIntegral ℤ (|y| • c) := by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hint
    · simpa [neg_smul] using hint.neg
  have hN : IsIntegral ℤ ((y.natAbs : Qbar) * c) := by
    rwa [zsmul_eq_mul, ← Int.natCast_natAbs, Int.cast_natCast] at habs
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hN.tower_top (A := O))
  rw [← hx]
  exact x.2

def HeightElimination.wt (K : HeightElimination) (W : Finset (FinitePlace K.F)) : ℝ := (∑ w ∈ W, shearedGrading w) / finrank ℚ K.F
def outerMass (T : Set NontrivialValuationSubring) : ℝ≥0∞ :=
  ⨅ (K : HeightElimination) (W : Finset (FinitePlace K.F)) (_ : ∀ O ∈ T, K.upper_companion O ∈ W), ENNReal.ofReal (K.wt W)
theorem HeightElimination.finitePlace_ext_of_le_iff {F : Type} [Field F] [NumberField F] {w₁ w₂ : FinitePlace F}
    (h : ∀ x y : F, w₁ x ≤ w₁ y ↔ w₂ x ≤ w₂ y) : w₁ = w₂ := by
  have hlt : ∀ x : F, w₁ x < 1 ↔ w₂ x < 1 := fun x => by
    have := h 1 x
    rw [map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have hmem : ∀ (w : FinitePlace F) (r : 𝓞 F), r ∈ w.maximalIdeal.asIdeal ↔ w (algebraMap (𝓞 F) F r) < 1 :=
    fun w r => by
      rw [← FinitePlace.norm_lt_one_iff_mem (K := F) w.maximalIdeal r, FinitePlace.norm_embedding_eq]
  rw [← FinitePlace.maximalIdeal_inj]
  ext r
  rw [hmem, hmem, hlt]

theorem HeightElimination.exists_lift_finset_same_wt {K K' : HeightElimination} (h : K.F ≤ K'.F) (W : Finset (FinitePlace K.F)) :
    ∃ W' : Finset (FinitePlace K'.F), (∀ O, K'.upper_companion O ∈ W' ↔ K.upper_companion O ∈ W) ∧ K'.wt W' = K.wt W := by
  classical
  let _ : Algebra K.F K'.F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hcoe : ∀ x : K.F, ((algebraMap K.F K'.F x : K'.F) : Qbar) = x := fun _ => rfl
  obtain ⟨ρ, m, hm, hs⟩ := exists_finitePlace_restriction_weights (F := K.F) (F' := K'.F)
  choose s hs1 hSqrtLe4 using hs
  have hρ : ∀ O : NontrivialValuationSubring, ρ (K'.upper_companion O) = K.upper_companion O := fun O => by
    apply HeightElimination.finitePlace_ext_of_le_iff
    intro x y
    rw [HeightElimination.upper_companion_le_iff, ← hcoe x, ← hcoe y, ← HeightElimination.upper_companion_le_iff, (hm _).2, (hm _).2]
    exact (pow_le_pow_iff_left₀ (apply_nonneg (ρ (K'.upper_companion O)) x) (apply_nonneg (ρ (K'.upper_companion O)) y)
      (hm _).1.ne').symm
  have hGradingEq : ∀ w', shearedGrading w' = m w' * shearedGrading (ρ w') := fun w' => by
    have hn : ∀ n : ℕ, w' (n : K'.F) = ρ w' (n : K.F) ^ m w' := fun n => by
      rw [← map_natCast (algebraMap K.F K'.F) n, (hm w').2]
    have hch : residuePrime w' = residuePrime (ρ w') := by
      unfold residuePrime
      congr 1
      exact Set.ext fun n => and_congr_right fun _ => by
        rw [hn, pow_lt_one_iff_of_nonneg (apply_nonneg _ _) (hm w').1.ne']
    unfold shearedGrading
    rw [hch, hn, Real.log_pow]
    ring
  refine ⟨W.biUnion s, fun O => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, hs1]
    rw [hρ]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  · have hdisj : (W : Set (FinitePlace K.F)).PairwiseDisjoint s := fun w _ w₂ _ hNonzero =>
      Finset.disjoint_left.2 fun w' h1 h2 => hNonzero (((hs1 w w').1 h1).symm.trans ((hs1 w₂ w').1 h2))
    have hsum : ∑ w' ∈ W.biUnion s, shearedGrading w' = finrank K.F K'.F * ∑ w ∈ W, shearedGrading w := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hSqrtLe4 w, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [hGradingEq, (hs1 w w').1 hw']
    have hFinrankMul : finrank ℚ K.F * finrank K.F K'.F = finrank ℚ K'.F := Module.finrank_mul_finrank ℚ K.F K'.F
    have hpos : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have hFinrankPos9 : (0 : ℝ) < finrank K.F K'.F := by exact_mod_cast Module.finrank_pos
    unfold HeightElimination.wt
    rw [hsum, ← hFinrankMul, Nat.cast_mul]
    field_simp
theorem placeMeasure_preimage_finset (K : HeightElimination) (W : Finset (FinitePlace K.F)) : outerMass {O | K.upper_companion O ∈ W} = ENNReal.ofReal (K.wt W) := by
  apply le_antisymm
  · exact iInf₂_le_of_le K W (iInf_le_of_le (fun O hO => hO) le_rfl)
  · refine le_iInf fun K' => le_iInf fun W' => le_iInf fun hW' => ?_
    obtain ⟨U, hU, hULift⟩ := HeightElimination.exists_lift_finset_same_wt (K' := K.sup2 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
    obtain ⟨U', hU', hULiftRight⟩ := HeightElimination.exists_lift_finset_same_wt (K' := K.sup2 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
    rw [← hULift, ← hULiftRight]
    apply ENNReal.ofReal_le_ofReal
    have hsub : U ⊆ U' := by
      intro w hw
      obtain ⟨O, rfl⟩ := (K.sup2 K').placeMap_surjective w
      exact (hU' O).2 (hW' O ((hU O).1 hw))
    unfold HeightElimination.wt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (finite_place_log_weight_bounds w).2.2.le
theorem placeMeasure_mono {T T' : Set NontrivialValuationSubring} (h : T ⊆ T') : outerMass T ≤ outerMass T' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hW => ⟨fun O hO => hW O (h hO), le_rfl⟩
theorem wt_union_le (K : HeightElimination) [DecidableEq (FinitePlace K.F)]
    (W₁ W₂ : Finset (FinitePlace K.F)) : K.wt (W₁ ∪ W₂) ≤ K.wt W₁ + K.wt W₂ := by
  unfold HeightElimination.wt
  rw [← add_div]
  gcongr
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => (finite_place_log_weight_bounds w).2.2.le)

theorem placeMeasure_union_le (T T' : Set NontrivialValuationSubring) : outerMass (T ∪ T') ≤ outerMass T + outerMass T' := by
  classical
  simp only [outerMass]
  refine ENNReal.le_iInf_add_iInf fun K K' => ENNReal.le_iInf_add_iInf fun W W' =>
    ENNReal.le_iInf_add_iInf fun hW hW' => ?_
  obtain ⟨W₁, hW₁, e₁⟩ := HeightElimination.exists_lift_finset_same_wt (K' := K.sup2 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
  obtain ⟨W₂, hW₂, e₂⟩ := HeightElimination.exists_lift_finset_same_wt (K' := K.sup2 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
  have hcover : ∀ O ∈ T ∪ T', (K.sup2 K').upper_companion O ∈ W₁ ∪ W₂ := by
    rintro O (hO | hO)
    · exact Finset.mem_union_left _ ((hW₁ O).2 (hW O hO))
    · exact Finset.mem_union_right _ ((hW₂ O).2 (hW' O hO))
  refine le_trans (iInf_le_of_le (K.sup2 K') (iInf_le_of_le (W₁ ∪ W₂) (iInf_le _ hcover))) ?_
  rw [← e₁, ← e₂]
  exact (ENNReal.ofReal_le_ofReal (wt_union_le _ W₁ W₂)).trans ENNReal.ofReal_add_le
theorem placeMeasure_empty : outerMass ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (HeightElimination.gen (Fin.elim0 : Fin 0 → Qbar))).trans ?_
  refine (iInf_le _ ∅).trans ?_
  refine (iInf_le _ (fun O h => h.elim)).trans ?_
  simp [HeightElimination.wt]
theorem placeMeasure_badPrimes_ne_top {N : ℕ} (h : 0 < N) : outerMass {O | O.v (N : Qbar) ≠ 1} ≠ ⊤ := by
  let K : HeightElimination := HeightElimination.gen (fun _ : Fin 0 => (0 : Qbar))
  have hN : (N : K.F) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace K.F => w (N : K.F)).Finite :=
    FinitePlace.hasFiniteMulSupport hN
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K.wt hfin.toFinset)) ?_
  refine iInf_le_of_le K (iInf_le_of_le hfin.toFinset (iInf_le_of_le ?_ le_rfl))
  intro O hO
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have hValNLt : O.v ((N : K.F) : Qbar) < 1 := by
    have hle : O.v (N : Qbar) ≤ 1 := O.1.valuation_le_one_iff _ |>.mpr (natCast_mem O.1 N)
    simpa using lt_of_le_of_ne hle hO
  have hlt : ¬ K.upper_companion O 1 ≤ K.upper_companion O (N : K.F) := by
    rw [K.upper_companion_le_iff]
    simpa using hValNLt
  rw [map_one] at hlt
  exact (ne_of_lt (lt_of_not_ge hlt))

def NontrivialValuationSubring.UniformResiduesBelowDepth (O : NontrivialValuationSubring) : Subfield Qbar := (exists_subfield_closed_under_simple_roots O.1 O.residuePrime2 O.residue_prime_and_dvd_iff.1 ((O.residue_prime_and_dvd_iff.2 _).2 dvd_rfl)).choose
theorem NontrivialValuationSubring.valuation_gap_and_simple_root_mem (O : NontrivialValuationSubring) : (∀ a ∈ O.UniformResiduesBelowDepth, O.v a < 1 → O.v a ≤ O.v (O.residuePrime2 : Qbar)) ∧
    ∀ (χ : Polynomial Qbar) a, χ.Monic → (∀ i, χ.coeff i ∈ O.UniformResiduesBelowDepth ∧ χ.coeff i ∈ O.1) → χ.eval a = 0 →
      O.v (χ.derivative.eval a) = 1 → a ∈ O.UniformResiduesBelowDepth :=
  (exists_subfield_closed_under_simple_roots O.1 O.residuePrime2 O.residue_prime_and_dvd_iff.1 ((O.residue_prime_and_dvd_iff.2 _).2 dvd_rfl)).choose_spec
theorem natCast_mul_mem_of_dvd {O : ValuationSubring Qbar} {M N : ℕ} {c : Qbar}
    (hM : (M : Qbar) * c ∈ O) (h : M ∣ N) : (N : Qbar) * c ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (M : Qbar), mul_assoc]
  exact mul_mem (natCast_mem O k) hM

theorem mem_of_natCast_mul_mem_of_unit {O : ValuationSubring Qbar} {N : ℕ} {c : Qbar}
    (hc : (N : Qbar) * c ∈ O) (hN : O.valuation (N : Qbar) = 1) : c ∈ O := by
  rw [← O.valuation_le_one_iff] at hc ⊢
  rwa [map_mul, hN, one_mul] at hc

theorem exists_common_denominator27 {ι : Type} (s : Finset ι) (c : ι → Qbar) :
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring Qbar), ∀ i ∈ s, (N : Qbar) * c i ∈ O := by
  choose f hFormNe hf using exists_int_matrix_multiple
  exact ⟨∏ i ∈ s, f (c i), Finset.prod_pos fun i _ => hFormNe _, fun O i hi =>
    natCast_mul_mem_of_dvd (hf (c i) O) (Finset.dvd_prod_of_mem (fun i => f (c i)) hi)⟩

theorem exists_mem_subfield_away_from (a : Qbar) : ∃ N : ℕ, 0 < N ∧ ∀ O : NontrivialValuationSubring, O.v (N : Qbar) = 1 → a ∈ O.UniformResiduesBelowDepth := by
  have hint : IsIntegral ℚ a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set χ : Polynomial Qbar := (minpoly ℚ a).map (algebraMap ℚ Qbar) with hχ
  set d : Qbar := χ.derivative.eval a with hd
  have hdNe : d ≠ 0 := by
    rw [hd, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  obtain ⟨N₁, hN₁, h₁⟩ := exists_common_denominator27 χ.support χ.coeff
  obtain ⟨N₂, hN₂, h₂⟩ := exists_int_matrix_multiple d
  obtain ⟨N₃, hN₃, h₃⟩ := exists_int_matrix_multiple d⁻¹
  refine ⟨N₁ * N₂ * N₃, by positivity, fun O hO => ?_⟩
  have hc : ∀ i, χ.coeff i ∈ O.1 := by
    intro i
    by_cases hi : i ∈ χ.support
    · exact mem_of_natCast_mul_mem_of_unit (natCast_mul_mem_of_dvd (h₁ O.1 i hi)
        (dvd_mul_of_dvd_left (dvd_mul_right N₁ N₂) N₃)) hO
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact O.1.zero_mem
  have hdMem : d ∈ O.1 := mem_of_natCast_mul_mem_of_unit
    (natCast_mul_mem_of_dvd (h₂ O.1) (dvd_mul_of_dvd_left (dvd_mul_left N₂ N₁) N₃)) hO
  have hInvMem16 : d⁻¹ ∈ O.1 := mem_of_natCast_mul_mem_of_unit
    (natCast_mul_mem_of_dvd (h₃ O.1) (dvd_mul_left N₃ _)) hO
  have hWitness : O.v d = 1 := by
    apply le_antisymm ((O.1.valuation_le_one_iff d).2 hdMem)
    calc _ = O.v d * O.v d⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hdNe, map_one]
      _ ≤ O.v d * 1 := by gcongr; exact (O.1.valuation_le_one_iff _).2 hInvMem16
      _ = O.v d := mul_one _
  refine O.valuation_gap_and_simple_root_mem.2 χ a ((minpoly.monic hint).map _) (fun i => ⟨?_, hc i⟩) ?_ hWitness
  · rw [hχ, Polynomial.coeff_map, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  · rw [hχ, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ a

def badPlaceMass (a : Qbar) : ℝ := (outerMass {O | a ∉ O.UniformResiduesBelowDepth}).toReal
theorem placeMeasure_notMem_ne_top (a : Qbar) : outerMass {O | a ∉ O.UniformResiduesBelowDepth} ≠ ⊤ := by
  obtain ⟨N, hN, hU⟩ := exists_mem_subfield_away_from a
  refine ne_top_of_le_ne_top (placeMeasure_badPrimes_ne_top hN) (placeMeasure_mono ?_)
  intro O hO h1
  exact hO (hU O h1)

theorem ofReal_badPlaceMass (a : Qbar) : ENNReal.ofReal (badPlaceMass a) = outerMass {O | a ∉ O.UniformResiduesBelowDepth} :=
  ENNReal.ofReal_toReal (placeMeasure_notMem_ne_top a)
theorem placeMeasure_biUnion_le {ι : Type} (s : Finset ι) (T : ι → Set NontrivialValuationSubring) :
    outerMass (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, outerMass (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [placeMeasure_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (placeMeasure_union_le _ _).trans (add_le_add le_rfl ih)

theorem placeMeasure_exists_notMem_le {ι : Type} [Fintype ι] (x : ι → Qbar) :
    outerMass {O | ∃ i, x i ∉ O.UniformResiduesBelowDepth} ≤ ENNReal.ofReal (∑ i, badPlaceMass (x i)) := by
  have hSetUnion : {O : NontrivialValuationSubring | ∃ i, x i ∉ O.UniformResiduesBelowDepth} = ⋃ i ∈ (Finset.univ : Finset ι), {O : NontrivialValuationSubring | x i ∉ O.UniformResiduesBelowDepth} := by
    ext O
    simp
  calc outerMass {O | ∃ i, x i ∉ O.UniformResiduesBelowDepth}
      ≤ ∑ i, outerMass {O | x i ∉ O.UniformResiduesBelowDepth} := hSetUnion ▸ placeMeasure_biUnion_le _ _
    _ = ∑ i, ENNReal.ofReal (badPlaceMass (x i)) := by simp only [ofReal_badPlaceMass]
    _ = ENNReal.ofReal (∑ i, badPlaceMass (x i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
theorem badPlaceMass_le_sum_generators {ι : Type} [Fintype ι] (x : ι → Qbar) {a : Qbar} (h : ∀ E : Subfield Qbar, (∀ i, x i ∈ E) → a ∈ E) :
    badPlaceMass a ≤ ∑ i, badPlaceMass (x i) := by
  have hsub : {O : NontrivialValuationSubring | a ∉ O.UniformResiduesBelowDepth} ⊆ {O : NontrivialValuationSubring | ∃ i, x i ∉ O.UniformResiduesBelowDepth} := by
    intro O hO
    by_contra hNonzero
    exact hO (h O.UniformResiduesBelowDepth fun i => by
      by_contra hi
      exact hNonzero ⟨i, hi⟩)
  have hle : ENNReal.ofReal (badPlaceMass a) ≤ ENNReal.ofReal (∑ i, badPlaceMass (x i)) := by
    rw [ofReal_badPlaceMass]
    exact (placeMeasure_mono hsub).trans (placeMeasure_exists_notMem_le x)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).1 hle
theorem badPlaceMass_bounded_on_field (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] : ∃ C, ∀ a ∈ K, badPlaceMass a ≤ C := by
  let b := Module.finBasis ℚ K
  refine ⟨∑ i, badPlaceMass (b i : Qbar), fun a ha => badPlaceMass_le_sum_generators (fun i => (b i : Qbar)) fun E hE => ?_⟩
  have key : a = ∑ i, ((b.repr ⟨a, ha⟩ i : ℚ) : Qbar) * (b i : Qbar) := by
    have h := congrArg (fun y : K => (y : Qbar)) (b.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [key]
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hE i)
theorem log_discr_gen_le {ι : Type} [Fintype ι] (x : ι → Qbar) : Real.log |(discr (HeightElimination.gen x).F : ℝ)| ≤
    (finrank ℚ (HeightElimination.gen x).F : ℝ) ^ 3 * ∑ i, badPlaceMass (x i) := by
  classical
  have hx : ∀ (E : Subfield Qbar), (∀ i, x i ∈ E) → ∀ a ∈ (HeightElimination.gen x).F, a ∈ E := fun E h a ha =>
    (IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by simp)).2 (Set.range_subset_iff.2 h) ha
  generalize HeightElimination.gen x = K at hx ⊢
  have hDiscrNe := Int.natAbs_ne_zero.2 (discr_ne_zero K.F)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (discr K.F).natAbs.primeFactors := ⟨_, rfl⟩
  have sp : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hs ▸ h)
  have m0 := Finset.prod_pos fun p h => (sp p h).pos
  have h1 := Int.natAbs_dvd_natAbs.2 (DedekindLocal.SemiconjugacySystem.discr_dvd_pow K.F _ m0 fun p hp h => Finset.dvd_prod_of_mem _
    (hs ▸ Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, hDiscrNe⟩))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hDiscrNe)) (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos m0 _) h1))
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p h => Nat.cast_ne_zero.2 (sp p h).ne_zero, ← Finset.sum_coe_sort] at h2
  choose w y e1 e2 hMulLe63 using fun p : s => exists_ramified_place_of_dvd_discr (F := K.F) (sp p p.2)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors (hs ▸ p.2)))
  have h3 := (placeMeasure_preimage_finset K (Finset.univ.image w)).ge.trans ((placeMeasure_mono fun O hO => by_contra fun e => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hO
    have a1 : O.v (y p) < 1 := not_le.1 fun l => (e2 p).not_ge (by
      simpa [hp] using (K.upper_companion_le_iff O 1 (y p)).2 (by simpa using l))
    have a2 := O.valuation_gap_and_simple_root_mem.1 _ (hx _ (fun i => not_not.1 fun h => e ⟨i, h⟩) _ (y p).2) a1
    rw [← K.residuePrime_placeMap O, ← hp, e1] at a2
    exact (hMulLe63 p).not_ge (hp ▸ (K.upper_companion_le_iff O (y p) (p : ℕ)).2 (by simpa using a2))).trans (placeMeasure_exists_notMem_le x))
  replace h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).1 h3
  rw [HeightElimination.wt, div_le_iff₀ d0,
    Finset.sum_image fun p _ q _ e => Subtype.ext (by rw [← e1 p, ← e1 q, e])] at h3
  have h4 : ∑ p : s, Real.log (p : ℕ) ≤ ∑ p, shearedGrading (w p) := Finset.sum_le_sum fun p _ =>
    (by rw [← e1 p]; exact (finite_place_log_weight_bounds (w p)).2.1.trans (finite_place_log_weight_bounds (w p)).1)
  refine h2.trans ((mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [badPlaceMass]; push_cast; ring


end
end BoundContext
