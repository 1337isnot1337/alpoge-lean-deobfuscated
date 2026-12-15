/- Reading edition
Bounds heights of integer polynomial values at algebraic points, then by induction on
variables through an elimination hypothesis shows solvable integer systems have algebraic
solutions of controlled degree and height.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.M.MonicRootHeightReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open NumberField Height Real Module Polynomial IntermediateField ArithmeticCore.V.Vojta StatementData

namespace BoundedNumberFieldZero

variable {F : Type} [Field F]

lemma abv_intCast_le_abs (v : AbsoluteValue F ℝ) (c : ℤ) : v (c : F) ≤ |(c : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : F) ≤ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact (v.add_le _ _).trans (by rw [map_one]; linarith)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · push_cast; exact (hn _).trans (le_abs_self _)
  · push_cast; rw [map_neg_eq_map, abs_neg]; exact (hn _).trans (le_abs_self _)

lemma abv_aeval_le_coeffAbsSum_mul (v : AbsoluteValue F ℝ) {σ : Type} [Fintype σ] {d : ℕ} (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) * ∏ i, max (v (x i)) 1 ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [v.map_mul, v.map_prod]
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  gcongr
  · exact abv_intCast_le_abs v _
  · rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (hle _))

lemma abv_aeval_le_of_nonarchimedean {v : AbsoluteValue F ℝ} (hWitness : IsNonarchimedean v) {σ : Type} [Fintype σ]
    {d : ℕ} (P : MvPolynomial σ ℤ) (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ d := by
  have hM : (1 : ℝ) ≤ ∏ i, max (v (x i)) 1 ^ d :=
    Finset.prod_induction _ (fun y => 1 ≤ y)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  rcases P.support.eq_empty_or_nonempty with h0 | hNonzero
  · rw [MvPolynomial.support_eq_empty.1 h0, map_zero, map_zero]; linarith
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (hWitness.apply_sum_le_sup hNonzero).trans (Finset.sup'_le _ _ fun a ha => ?_)
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  rw [v.map_mul, v.map_prod]
  have hc : v (algebraMap ℤ F (P.coeff a)) ≤ 1 := by
    rw [eq_intCast]
    exact hWitness.apply_intCast_le_one (by simp) (map_one v) (fun _ => map_neg_eq_map v _)
  calc v (algebraMap ℤ F (P.coeff a)) * ∏ i, v (x i ^ a i) ≤ 1 * ∏ i, max (v (x i)) 1 ^ d := by
        gcongr
        rw [v.map_pow]
        exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (hle _))
    _ = _ := one_mul _


section GlobalGoodModelExists
variable [AdmissibleAbsValues F]
open AdmissibleAbsValues Function

lemma hasFiniteMulSupport_max_one (x : F) : (fun v : nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v hWitness ↦ ?_
  simp only [mem_mulSupport] at hWitness ⊢
  exact fun h ↦ hWitness (by rw [h, max_self])

lemma max_pow_one_eq_max_one_pow {a : ℝ} (ha : 0 ≤ a) (d : ℕ) : max (a ^ d) 1 = max a 1 ^ d := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

lemma mulHeight_aeval_le {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : Sized2 d h P)
    (hh : 0 ≤ h) (x : σ → F) :
    mulHeight₁ (MvPolynomial.aeval x P) ≤ exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d) := by
  have hM : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ i, max (v (x i ^ d)) 1 := fun v ↦ Finset.prod_induction _ (fun y ↦ 1 ≤ y)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ ↦ le_max_right _ _
  have hrw : ∀ v : AbsoluteValue F ℝ, ∏ i, max (v (x i)) 1 ^ d = ∏ i, max (v (x i ^ d)) 1 := fun v ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [v.map_pow, max_pow_one_eq_max_one_pow (v.nonneg _)]
  have arch : ∀ v : AbsoluteValue F ℝ, max (v (MvPolynomial.aeval x P)) 1 ≤ exp h * ∏ i, max (v (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ ((hM v).trans (le_mul_of_one_le_left (by linarith [hM v]) (one_le_exp_iff.2 hh)))
    rw [← hrw]
    exact (abv_aeval_le_coeffAbsSum_mul v P hP.1 x).trans (by gcongr; exact hP.2)
  have isNonarchimedean_of_natCast_le : ∀ v : nonarchAbsVal (K := F), max (v.val (MvPolynomial.aeval x P)) 1 ≤
      ∏ i, max (v.val (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ (hM v.val)
    rw [← hrw]
    exact abv_aeval_le_of_nonarchimedean (isNonarchimedean _ v.prop) P hP.1 x
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ hasFiniteMulSupport_max_one (x i ^ d), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ arch v
  · exact finprod_le_finprod₀ (hasFiniteMulSupport_max_one _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ hasFiniteMulSupport_max_one _) _) isNonarchimedean_of_natCast_le


lemma logHeight_aeval_le {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : Sized2 d h P) (hh : 0 ≤ h) (x : σ → F) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ totalWeight F * h + d * ∑ i, logHeight₁ (x i) := by
  have hpos : ∀ i, 0 < mulHeight₁ (x i ^ d) := fun i ↦ mulHeight₁_pos _
  rw [logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ _) ≤ log (exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d)) :=
        log_le_log (mulHeight₁_pos _) (mulHeight_aeval_le hP hh x)
    _ = _ := by
        rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'), log_pow, log_exp,
          log_prod (fun i _ ↦ (hpos i).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]


end GlobalGoodModelExists

lemma ht_aeval_le [NumberField F] {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : Sized2 d h P) (hh : 0 ≤ h) (x : σ → F) :
    ht (MvPolynomial.aeval x P) ≤ h + d * ∑ i, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := logHeight_aeval_le hP hh x
  rw [totalWeight_eq_finrank] at key
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd.ne']
  linarith

instance numberField_adjoin_finite (S : Set (AlgebraicClosure ℚ)) [Finite S] : NumberField (adjoin ℚ S) where
  to_finiteDimensional := finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

def algHeight (x : AlgebraicClosure ℚ) : ℝ := ht (AdjoinSimple.gen ℚ x)

lemma ht_eq_algHeight {E : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E] (x : E) :
    ht x = algHeight x := by
  have hle : ℚ⟮(x : AlgebraicClosure ℚ)⟯ ≤ E := adjoin_simple_le_iff.2 x.2
  let : Algebra ℚ⟮(x : AlgebraicClosure ℚ)⟯ E := (inclusion hle).toRingHom.toAlgebra
  rw [algHeight, ← ArithmeticResults.height_algebraMap_eq (L := E) (AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ))]
  rfl

lemma algHeight_zero : algHeight 0 = 0 := by
  rw [algHeight, show AdjoinSimple.gen ℚ (0 : AlgebraicClosure ℚ) = 0 from Subtype.ext (AdjoinSimple.coe_gen ℚ 0)]
  simp [ht]

lemma adjoin_range_gen_eq_top {σ : Type} [Finite σ] (x : σ → AlgebraicClosure ℚ) :
    adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have hMapEq12 : (adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map
      (adjoin ℚ (Set.range x)).val = adjoin ℚ (Set.range x) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hy : (y : AlgebraicClosure ℚ) ∈ (adjoin ℚ (Set.range fun i ↦
      (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map (adjoin ℚ (Set.range x)).val := by
    rw [hMapEq12]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [show z = y from Subtype.ext hzy] at hz

lemma finrank_adjoin_root_le {m : ℕ} (u : Fin m → AlgebraicClosure ℚ) (t : AlgebraicClosure ℚ)
    (p : (adjoin ℚ (Set.range u))[X]) (hp : p ≠ 0) (hPoint4 : aeval t p = 0) :
    finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) ≤ finrank ℚ (adjoin ℚ (Set.range u)) * p.natDegree := by
  rw [← adjoin_adjoin_left]
  change finrank ℚ (adjoin (adjoin ℚ (Set.range u)) {t}) ≤ _
  have hint : IsIntegral (adjoin ℚ (Set.range u)) t := (Algebra.IsIntegral.isIntegral (R := ℚ) t).tower_top
  have : FiniteDimensional (adjoin ℚ (Set.range u)) (adjoin (adjoin ℚ (Set.range u)) {t}) :=
    adjoin.finiteDimensional hint
  rw [← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range u)), adjoin.finrank hint]
  gcongr
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ t hp hPoint4)

lemma algebraMap_comp_aeval_eq {σ : Type} (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ξ : σ → E) :
    (algebraMap E (AlgebraicClosure ℚ)).comp (MvPolynomial.aeval (R := ℤ) ξ).toRingHom =
      (MvPolynomial.aeval (R := ℤ) fun i ↦ (ξ i : AlgebraicClosure ℚ)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
  change algebraMap E (AlgebraicClosure ℚ) (MvPolynomial.aeval ξ (MvPolynomial.X i)) =
    MvPolynomial.aeval (fun i ↦ (ξ i : AlgebraicClosure ℚ)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

lemma ht_root_le_log_add_sum2 [NumberField F] {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) (b : ℕ → F) (t : F)
    (hrel : a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i = 0) :
    ht t ≤ Real.log n + ∑ i ∈ Finset.range n, ht (b i / a) := by
  have hx : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = 0 := by
    have : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = a⁻¹ * (a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    rw [this, hrel, mul_zero]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := ArithmeticResults.Curves2.AlgebraicHeightReduction.log_height_root_le_log_add_sum hn (fun i ↦ b i / a) t hx
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ hd.ne']
  linarith

variable (G : ℕ → ℕ)

lemma exists_power_series_correction (elim : BoundedShearElimination G) {m g X : ℕ} {h : ℝ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} (hm : m + 1 ≤ g)
    (hXAction : G g ≤ X) (hgGrowth : g ≤ G g) (hh : 0 ≤ h) (hS : ∀ f ∈ I, Sized2 g h f) (hNonzero : ∃ f ∈ I, f ≠ 0)
    (hz : ∃ u : Fin (m + 1) → AlgebraicClosure ℚ, IsCommonZero I u)
    (ih : ∀ (h' : ℝ) (I' : Set (MvPolynomial (Fin m) ℤ)), 0 ≤ h' → (∀ f ∈ I', Sized2 (G g) h' f) →
      (∃ u : Fin m → AlgebraicClosure ℚ, IsCommonZero I' u) → ∃ u : Fin m → AlgebraicClosure ℚ, IsCommonZero I' u ∧
        finrank ℚ (adjoin ℚ (Set.range u)) ≤ X ∧ ∀ i, algHeight (u i) ≤ X * (1 + h')) :
    ∃ v : Fin (m + 1) → AlgebraicClosure ℚ, IsCommonZero I v ∧ finrank ℚ (adjoin ℚ (Set.range v)) ≤ X * g ∧
      ∀ i, algHeight (v i) ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
  obtain ⟨c, P, a, I', hc, ha, hlead, hIndexWeightEq, hCoeffBound, hI', hZeroTerm⟩ := elim g m h I (by omega) hh hS hNonzero
  obtain ⟨u₀, hUPos⟩ := hz
  have hw : IsCommonZero I' fun i ↦ u₀ i.succ - c i * u₀ 0 := by
    refine ((hZeroTerm _ _).1 (u₀ 0) ?_).1
    convert hUPos using 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  obtain ⟨u, hu, hUnitAux8, huInd⟩ := ih _ I' (by positivity) hI' ⟨_, hw⟩
  obtain ⟨t, hvt⟩ := (hZeroTerm _ u).2 inferInstance hu
  have hRoot5 := ((hZeroTerm _ u).1 t hvt).2
  have hPrimePowLe : P.coeff P.natDegree = MvPolynomial.C a := hlead
  refine ⟨_, hvt, ?_, ?_⟩
  ·
    set K := adjoin ℚ (Set.range u)
    let optionCardBound : Fin m → K := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    let p : K[X] := P.map (MvPolynomial.aeval (R := ℤ) optionCardBound).toRingHom
    have hp : p ≠ 0 := by
      intro h0
      have := congrArg (fun q : K[X] ↦ q.coeff P.natDegree) h0
      simp only [p, coeff_map, hPrimePowLe, coeff_zero] at this
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at this
      exact ha this
    have hPoint4 : aeval t p = 0 := by
      rw [aeval_def, eval₂_map, algebraMap_comp_aeval_eq K optionCardBound]
      exact hRoot5
    calc finrank ℚ (adjoin ℚ (Set.range (Fin.cons t fun i ↦ u i + c i * t : Fin (m + 1) → AlgebraicClosure ℚ)))
        ≤ finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) := by
          refine finrank_le_of_le_right (adjoin_le_iff.2 ?_)
          rintro _ ⟨j, rfl⟩
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact subset_adjoin ℚ _ (Or.inr rfl)
          · simp only [Fin.cons_succ]
            exact add_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
              (mul_mem (_root_.natCast_mem _ _) (subset_adjoin ℚ _ (Or.inr rfl)))
      _ ≤ finrank ℚ K * p.natDegree := finrank_adjoin_root_le u t p hp hPoint4
      _ ≤ X * g := Nat.mul_le_mul hUnitAux8 ((natDegree_map_le).trans hIndexWeightEq)
  ·
    set E := adjoin ℚ (Set.range u ∪ {t})
    let hENondegenerate2 : Fin m → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
    let scaleVar : E := ⟨t, subset_adjoin ℚ _ (Or.inr rfl)⟩
    set n := P.natDegree with hnDef
    let b : ℕ → E := fun i ↦ MvPolynomial.aeval hENondegenerate2 (P.coeff i)
    have hOneLe12 : b n = (a : E) := by
      show MvPolynomial.aeval hENondegenerate2 (P.coeff n) = _
      rw [hPrimePowLe, MvPolynomial.aeval_C, eq_intCast]
    have hRealization : P.eval₂ (MvPolynomial.aeval (R := ℤ) hENondegenerate2).toRingHom scaleVar = 0 := by
      apply (algebraMap E (AlgebraicClosure ℚ)).injective
      rw [hom_eval₂, algebraMap_comp_aeval_eq E hENondegenerate2, map_zero]
      exact hRoot5
    have hrel : (a : E) * scaleVar ^ n + ∑ i ∈ Finset.range n, b i * scaleVar ^ i = 0 := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ] at hRealization
      rw [← hOneLe12, add_comm]
      exact hRealization
    have hAMem2 : (a : E) ≠ 0 := Int.cast_ne_zero.2 ha
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hrel
        simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at hrel
        exact absurd hrel hAMem2
      · exact h0
    have hX1 : 1 ≤ X := by omega
    have hXLe : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hgr : (g : ℝ) ≤ X := by exact_mod_cast hgGrowth.trans hXAction
    have hGBound3 : (G g : ℝ) ≤ X := by exact_mod_cast hXAction
    have hOneLe3 : (m : ℝ) ≤ X := by exact_mod_cast (by omega : m ≤ X)
    have hnr : (n : ℝ) ≤ X := by exact_mod_cast hIndexWeightEq.trans (hgGrowth.trans hXAction)
    have hk : (1 : ℝ) ≤ 1 + h := by linarith
    have hp2 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ hXLe (by norm_num)
    have hFourBound : (X : ℝ) ^ 4 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ hXLe (by norm_num)
    have hp1 : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have hFifth : (X : ℝ) ^ 5 ≤ (X : ℝ) ^ 5 * (1 + h) := le_mul_of_one_le_right (by positivity) hk
    have huMem : ∀ j, ht (hENondegenerate2 j) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := fun j ↦ by
      rw [ht_eq_algHeight]
      refine (huInd j).trans ?_
      have : (G g : ℝ) * (1 + h) ≤ X * (1 + h) := by gcongr
      nlinarith
    have hsum : ∑ j, ht (hENondegenerate2 j) ≤ 2 * (X : ℝ) ^ 3 * (1 + h) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ huMem j).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := by positivity
      nlinarith
    have hb : ∀ i, ht (b i) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := fun i ↦ by
      refine (ht_aeval_le (hCoeffBound i) (by positivity) hENondegenerate2).trans ?_
      have h1 : (g : ℝ) * ∑ j, ht (hENondegenerate2 j) ≤ X * (2 * (X : ℝ) ^ 3 * (1 + h)) :=
        mul_le_mul hgr hsum (Finset.sum_nonneg fun j _ ↦ ht_nonneg _) (by positivity)
      have h2 : (X : ℝ) ≤ X ^ 4 := by nlinarith
      nlinarith
    have ha' : ht (a : E) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := by
      rw [← hOneLe12]
      exact hb n
    have hTMem : ht scaleVar ≤ 7 * (X : ℝ) ^ 5 * (1 + h) := by
      refine (ht_root_le_log_add_sum2 hn hAMem2 b scaleVar hrel).trans ?_
      have hlog : Real.log n ≤ X := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
      have hs : ∑ i ∈ Finset.range n, ht (b i / a) ≤ n * (6 * (X : ℝ) ^ 4 * (1 + h)) := by
        refine (Finset.sum_le_card_nsmul _ _ (6 * (X : ℝ) ^ 4 * (1 + h)) fun i _ ↦
          (ArithmeticResults.ht_div_le _ _).trans (by linarith [hb i, ha'])).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) * (6 * (X : ℝ) ^ 4 * (1 + h)) ≤ X * (6 * (X : ℝ) ^ 4 * (1 + h)) := by gcongr
      nlinarith
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero]
      rw [show t = ((scaleVar : E) : AlgebraicClosure ℚ) from rfl, ← ht_eq_algHeight]
      nlinarith
    · simp only [Fin.cons_succ]
      rw [show u i + c i * t = ((hENondegenerate2 i + (c i : E) * scaleVar : E) : AlgebraicClosure ℚ) by push_cast; rfl,
        ← ht_eq_algHeight]
      have hc' : ht ((c i : ℕ) : E) ≤ X := by
        rw [← Int.cast_natCast, ArithmeticResults.ht_intCast2]
        have hcg : ((c i : ℤ) : ℝ) ≤ X := by
          push_cast
          exact (Nat.cast_le.2 (hc i)).trans hgr
        have hpos : (0 : ℝ) < max |((c i : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
        refine (Real.log_le_sub_one_of_pos hpos).trans ?_
        rw [abs_of_nonneg (by positivity)]
        have := max_le hcg hXLe
        linarith
      have hLogTwoLeOne : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc ht (hENondegenerate2 i + (c i : E) * scaleVar) ≤ ht (hENondegenerate2 i) + ht ((c i : E) * scaleVar) + Real.log 2 := ArithmeticResults.ht_add_le _ _
        _ ≤ ht (hENondegenerate2 i) + (ht ((c i : ℕ) : E) + ht scaleVar) + Real.log 2 := by gcongr; exact ArithmeticResults.ht_mul_le _ _
        _ ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
          have e1 : (X : ℝ) ^ 2 * (1 + h) ≤ (X : ℝ) ^ 5 * (1 + h) := by gcongr
          have e2 : (X : ℝ) ≤ (X : ℝ) ^ 5 := hp1.trans hp2
          have e3 : (1 : ℝ) ≤ (X : ℝ) ^ 5 := hXLe.trans e2
          linarith [huMem i]

lemma exists_restriction (hG : Good G) (elim : BoundedShearElimination G) : ∀ (m g : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin m) ℤ)),
    m ≤ g → 0 ≤ h → (∀ f ∈ I, Sized2 g h f) → (∃ u : Fin m → AlgebraicClosure ℚ, IsCommonZero I u) →
      ∃ u : Fin m → AlgebraicClosure ℚ, IsCommonZero I u ∧ finrank ℚ (adjoin ℚ (Set.range u)) ≤ G^[3 * m + 1] g ∧
        ∀ i, algHeight (u i) ≤ G^[3 * m + 1] g * (1 + h) := by
  intro m
  induction m with
  | zero =>
    intro g h I _ _ _ hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, hu, ?_, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty, adjoin_empty, IntermediateField.finrank_bot]
    have := hG.add_le_iterate (3 * 0 + 1) g
    omega
  | succ m ih =>
    intro g h I hm hh hS hz
    have hBase4 : 1 ≤ G^[3 * (m + 1) + 1] g := by
      have := hG.add_le_iterate (3 * (m + 1) + 1) g
      omega
    by_cases hNonzero : ∃ f ∈ I, f ≠ 0
    · have hX : G^[3 * m + 1] (G g) = G^[3 * m + 2] g := (Function.iterate_succ_apply G (3 * m + 1) g).symm
      have hXAction : G g ≤ G^[3 * m + 1] (G g) := hG.le_growth_iterate _ _
      obtain ⟨v, hWitness, hIndexWeightEq, hHeight⟩ := exists_power_series_correction G elim (X := G^[3 * m + 1] (G g)) hm hXAction (hG.lowerTail g).le hh hS hNonzero hz
        fun h' I' hh' hS' hz' ↦ ih (G g) h' I' (by have := (hG.lowerTail g).le; omega) hh' hS' hz'
      rw [hX] at hIndexWeightEq hHeight
      have hNondegenerate5 : G^[3 * m + 2] g * g ≤ G^[3 * m + 3] g := hG.val_prod_le_add le_rfl (hG.le_growth_iterate _ _)
      have h2 : G^[3 * m + 2] g + G^[3 * m + 2] g ≤ G^[3 * m + 3] g := hG.val_add_le le_rfl le_rfl
      have h6 : 6 ≤ G^[3 * m + 3] g := by
        have := hG.up (hG.thousand_le_iterate g) (by omega : 2 ≤ 3 * m + 3)
        omega
      have hPowBound8 : (G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 ≤ G^[3 * (m + 1) + 1] g := hG.twice_pow_le h2 h6
      refine ⟨v, hWitness, hIndexWeightEq.trans (hNondegenerate5.trans (hG.iterate_growth_le_tower (by omega) le_rfl)), fun i ↦ (hHeight i).trans ?_⟩
      have hr : (13 : ℝ) * (G^[3 * m + 2] g : ℝ) ^ 5 ≤ G^[3 * (m + 1) + 1] g := by
        have h1 : (1 : ℝ) ≤ G^[3 * m + 2] g := by
          have := hG.add_le_iterate (3 * m + 2) g
          exact_mod_cast (by omega : 1 ≤ G^[3 * m + 2] g)
        have hc : ((G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 : ℕ) ≤ (G^[3 * (m + 1) + 1] g : ℝ) := by
          exact_mod_cast hPowBound8
        push_cast at hc
        have h5 : (0 : ℝ) ≤ (G^[3 * m + 2] g : ℝ) ^ 5 := by positivity
        nlinarith
      gcongr
    · push Not at hNonzero
      have hbot : adjoin ℚ (Set.range (0 : Fin (m + 1) → AlgebraicClosure ℚ)) = ⊥ := by
        refine adjoin_eq_bot_iff.2 ?_
        rintro _ ⟨i, rfl⟩
        exact zero_mem _
      refine ⟨0, fun f hf ↦ by rw [hNonzero f hf, map_zero], ?_, fun i ↦ ?_⟩
      · rw [hbot, IntermediateField.finrank_bot]
        exact hBase4
      · rw [Pi.zero_apply, algHeight_zero]
        positivity

lemma sized_rename {σ τ : Type} (e : σ ≃ τ) {g : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : Sized2 g h P) :
    Sized2 g h (MvPolynomial.rename e P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab ↦ Finsupp.mapDomain_injective e.injective hab]
  simp_rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  exact hP.2

end BoundedNumberFieldZero

open BoundedNumberFieldZero in
theorem small_solution_of_lift (G G' : ℕ → ℕ) (hG : IteratedLift 1 G G') (facts : Curves2.DiscriminantAndHeightCountBound G) (elim : BoundedShearElimination G) :
    BoundedNumberFieldZero G' := by
  intro g h σ _ I hcard hh hS hz
  classical
  obtain ⟨u₀, hUPos⟩ := hz
  set m := Fintype.card σ
  let e : σ ≃ Fin m := Fintype.equivFin σ
  obtain ⟨w, hw, hIndexWeightEq, hHeight⟩ := exists_restriction G hG.1 elim m g h (MvPolynomial.rename e '' I) hcard hh
    (by rintro _ ⟨f, hf, rfl⟩; exact sized_rename e (hS f hf))
    ⟨u₀ ∘ e.symm, by
      rintro _ ⟨f, hf, rfl⟩
      rw [MvPolynomial.aeval_rename]
      convert hUPos f hf
      funext i
      simp⟩
  set u : σ → AlgebraicClosure ℚ := w ∘ e
  have hr : Set.range u = Set.range w := e.surjective.range_comp w
  set N := G^[3 * m + 1] g
  set E := adjoin ℚ (Set.range u)
  let hENondegenerate2 : σ → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hd : finrank ℚ E ≤ N := by
    show finrank ℚ (adjoin ℚ (Set.range u)) ≤ N
    rw [hr]
    exact hIndexWeightEq
  have hdr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have htu : ∀ i, ht (hENondegenerate2 i) ≤ N * (1 + h) := fun i ↦ by
    rw [ht_eq_algHeight]
    exact hHeight (e i)
  have hgGrowth := hG.1
  have hJump : ∀ k ≤ 3 * m + 3, G^[k] g ≤ G' g := fun k hk ↦ by
    have hsq : 3 * g + 3 ≤ (g + 2) ^ (g + 2) :=
      (by nlinarith : 3 * g + 3 ≤ (g + 2) ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hIterate2 : 3 * m + 3 ≤ G^[99] g :=
      (by omega : 3 * m + 3 ≤ 3 * g + 3).trans (hsq.trans ((hgGrowth.2 g).trans (hgGrowth.iterate_growth_le_tower (i := 1) (j := 99) (by omega) le_rfl)))
    have := hG.2 g
    rw [Function.iterate_one] at this
    exact (hgGrowth.iterate_growth_le_tower hk le_rfl).trans ((hgGrowth.iterate_le_jump (hIterate2.trans' le_rfl)).trans this)
  have hN1 : 1 + N ≤ G^[3 * m + 2] g := hgGrowth.val_add_le (by have := hgGrowth.add_le_iterate (3 * m + 1) g; omega) le_rfl
  have hGN : G N = G^[3 * m + 2] g := (Function.iterate_succ_apply' G (3 * m + 1) g).symm
  have hProdBound : G N * (1 + N) ≤ G' g := (hgGrowth.val_prod_le_add (hGN.le) hN1).trans (hJump _ le_rfl)
  have hNN : N * N ≤ G' g := (hgGrowth.val_prod_le_add le_rfl le_rfl).trans (hJump _ (by omega))
  have hNLe3 : N ≤ G' g := hJump _ (by omega)
  refine ⟨E, inferInstance, inferInstance, hENondegenerate2, ⟨hd.trans hNLe3, ?_⟩, ?_, fun i ↦ ?_⟩
  · have hdisc := (facts E).1 (Set.range hENondegenerate2) (N * (1 + h)) (adjoin_range_gen_eq_top u) (by positivity)
      (by rintro _ ⟨i, rfl⟩; exact htu i)
    refine hdisc.trans ?_
    have hG2 : (G (finrank ℚ E) : ℝ) ≤ G N := by exact_mod_cast hgGrowth.1 hd
    have hc : ((G N * (1 + N) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hProdBound
    push_cast at hc
    have hNLeReal : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc (G (finrank ℚ E) : ℝ) * (1 + N * (1 + h)) ≤ G N * ((1 + N) * (1 + h)) := by
          gcongr
          nlinarith
      _ = G N * (1 + N) * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
  · intro f hf
    apply (algebraMap E (AlgebraicClosure ℚ)).injective
    have := congrArg (fun φ : MvPolynomial σ ℤ →+* AlgebraicClosure ℚ ↦ φ f) (algebraMap_comp_aeval_eq E hENondegenerate2)
    simp only [RingHom.comp_apply] at this
    rw [map_zero]
    refine this.trans ?_
    have h0 := hw _ ⟨f, hf, rfl⟩
    rw [MvPolynomial.aeval_rename] at h0
    exact h0
  · have h1 : logHeight₁ (hENondegenerate2 i) = finrank ℚ E * ht (hENondegenerate2 i) := by
      rw [ht]
      field_simp
    rw [h1]
    have hc : ((N * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hNN
    push_cast at hc
    have hDLe3 : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    calc (finrank ℚ E : ℝ) * ht (hENondegenerate2 i) ≤ N * (N * (1 + h)) :=
          mul_le_mul hDLe3 (htu i) (ht_nonneg _) (Nat.cast_nonneg _)
      _ = N * N * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
end ArithmeticResults.IntegralPointCounting
