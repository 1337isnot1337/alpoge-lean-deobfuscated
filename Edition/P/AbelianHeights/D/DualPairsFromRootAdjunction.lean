/- Reading edition
Builds integral trace dual pairs over larger fields by adjoining simple roots, using Euler
style dual sums, divided polynomial coefficients, and fixed fields of automorphisms to
control denominators.
-/

module

public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
open ArithmeticCore.AbelianHeights2.Dual Polynomial NumberField
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm

namespace RootAdjunctionDuals

theorem isIntegral_eval {p : AlgebraicNumbers3[X]} (hp : ∀ k, IsIntegral ℤ (p.coeff k)) {x : AlgebraicNumbers3} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (p.eval x) := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem (integralClosure ℤ AlgebraicNumbers3) fun k _ =>
    Subalgebra.mul_mem _ (hp k) (Subalgebra.pow_mem _ hx k)

theorem evalParams_mem_and_isIntegral {G : ℕ} {L : Ground2} {P : MvPolynomial (Fin G) AlgebraicNumbers3} (h : hasIntegralCoeffsIn L P) (u₀ : Fin G → ℤ) :
    specializeAt u₀ P ∈ L ∧ IsIntegral ℤ (specializeAt u₀ P) := by
  rw [specializeAt, MvPolynomial.eval_eq]
  refine ⟨L.sum_mem fun d _ => L.mul_mem (h d).1 (L.prod_mem fun i _ => pow_mem (intCast_mem L (u₀ i)) (d i)),
    Subalgebra.sum_mem (integralClosure ℤ AlgebraicNumbers3) fun d _ => Subalgebra.mul_mem _ (h d).2
      (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ _) _)⟩

theorem mem_lifts_integralClosure {f : AlgebraicNumbers3[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) :
    f ∈ lifts (algebraMap (integralClosure ℤ AlgebraicNumbers3) AlgebraicNumbers3) :=
  (lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, hf k⟩, rfl⟩

theorem isIntegral_of_monic_root2 {f : AlgebraicNumbers3[X]} (hm : f.Monic) (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : AlgebraicNumbers3}
    (hα : f.IsRoot α) : IsIntegral ℤ α := by
  obtain ⟨F, hF, -, hFMonic⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_integralClosure hf) hm
  have : IsIntegral (integralClosure ℤ AlgebraicNumbers3) α := ⟨F, hFMonic, by rw [← eval_map, hF]; exact hα⟩
  exact isIntegral_trans α this

theorem divByMonic_coeff_isIntegral {f : AlgebraicNumbers3[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : AlgebraicNumbers3}
    (hα : IsIntegral ℤ α) (k : ℕ) : IsIntegral ℤ ((f /ₘ (X - C α)).coeff k) := by
  obtain ⟨F, hF⟩ := mem_lifts_integralClosure hf
  rw [coe_mapRingHom] at hF
  have : f /ₘ (X - C α) = (F /ₘ (X - C ⟨α, hα⟩)).map (algebraMap (integralClosure ℤ AlgebraicNumbers3) AlgebraicNumbers3) := by
    rw [map_divByMonic _ (monic_X_sub_C _), hF]
    simp
  rw [this, coeff_map]
  exact ((F /ₘ (X - C ⟨α, hα⟩)).coeff k).2

open scoped Classical in
theorem euler_dual_sum_eq_ite {E : Type} [Field E] (φ ψ : AlgebraicNumbers3 →+* E) {f : AlgebraicNumbers3[X]} {α s : AlgebraicNumbers3} (hα : f.IsRoot α)
    (hs : f.derivative.eval α * s = 1) (hφψ : ∀ k, φ (f.coeff k) = ψ (f.coeff k)) :
    ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ ((f /ₘ (X - C α)).coeff k * s) =
      if φ α = ψ α then 1 else 0 := by
  set q := f /ₘ (X - C α) with hq
  have hf : (X - C α) * q = f := mul_divByMonic_eq_iff_isRoot.2 hα
  have hfNe : f ≠ 0 := by rintro rfl; simp at hs
  have hqDeg : q.natDegree < f.natDegree := by
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hfNe hα)
    rw [hq, natDegree_divByMonic f (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  have hsum : ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ (q.coeff k * s) = (q.map ψ).eval (φ α) * ψ s := by
    rw [eval_eq_sum_range' (natDegree_map_le.trans_lt hqDeg), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun k => (q.map ψ).coeff k * φ α ^ k * ψ s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, map_pow, map_mul]
    ring
  rw [hsum]
  split_ifs with h
  · have hqEval : q.eval α = f.derivative.eval α := by
      rw [← hf, derivative_mul]
      simp
    rw [h, eval_map, eval₂_at_apply, hqEval, ← map_mul, hs, map_one]
  · have hMapEq : f.map ψ = f.map φ := by
      ext k
      rw [coeff_map, coeff_map, hφψ]
    have hz : (f.map ψ).eval (φ α) = 0 := by
      rw [hMapEq, eval_map, eval₂_at_apply, hα.eq_zero, map_zero]
    rw [← hf, Polynomial.map_mul, eval_mul] at hz
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hz
    rw [(mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 h), zero_mul]

theorem sum_mul_prod_sum {E : Type} [CommRing E] (φ ψ : AlgebraicNumbers3 →+* E) {J R : Type} [Fintype J] [Fintype R] [DecidableEq R]
    {κ : R → Type} [∀ x, Fintype (κ x)] (θ θ' : J → AlgebraicNumbers3) (A B : ∀ x, κ x → AlgebraicNumbers3) :
    ∑ p : J × (∀ x, κ x), φ (θ p.1 * ∏ x, A x (p.2 x)) * ψ (θ' p.1 * ∏ x, B x (p.2 x)) =
      (∑ j, φ (θ j) * ψ (θ' j)) * ∏ x, ∑ k, φ (A x k) * ψ (B x k) := by
  rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

variable [Algebra AlgebraicNumbers3 ℂ]

def fixedSubfield (σ : ℂ ≃+* ℂ) : IntermediateField ℚ AlgebraicNumbers3 :=
  (RingHom.eqLocusField ((σ : ℂ →+* ℂ).comp (algebraMap AlgebraicNumbers3 ℂ)) (algebraMap AlgebraicNumbers3 ℂ)).toIntermediateField
    fun q => by simp [RingHom.eqLocusField]

theorem mem_fixedSubfield_iff {σ : ℂ ≃+* ℂ} {y : AlgebraicNumbers3} : y ∈ fixedSubfield σ ↔ σ (algebraMap AlgebraicNumbers3 ℂ y) = algebraMap AlgebraicNumbers3 ℂ y :=
  Iff.rfl

theorem dualPair_of_dvd {L : Ground2} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → AlgebraicNumbers3}
    (h : TraceDualPair L m θ θ') (hm : m ∣ m') : TraceDualPair L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.theta_mem_integral j).1, (h.theta_mem_integral j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.theta_mem_integral j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := AlgebraicNumbers3) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem degreeData_extend {L L' : Ground2} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → AlgebraicNumbers3} (hd : TraceDualPair L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → AlgebraicNumbers3[X]) (α s : R → AlgebraicNumbers3) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (hLLe2 : L ≤ L')
    (hFactorMem2 : ∀ x, α x ∈ L')
    (hfix : ∀ σ, IsGaloisFixed σ L → (∀ x, σ (algebraMap AlgebraicNumbers3 ℂ (α x)) = algebraMap AlgebraicNumbers3 ℂ (α x)) → IsGaloisFixed σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ hExtend13 : J' → AlgebraicNumbers3), TraceDualPair L' (m * n ^ Fintype.card R) ϑ hExtend13 := by
  have hIntegral : ∀ x, IsIntegral ℤ (α x) := fun x => isIntegral_of_monic_root2 (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → AlgebraicNumbers3 := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → AlgebraicNumbers3 := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (hLLe2 (hd.theta_mem_integral p.1).1) (prod_mem fun x _ => pow_mem (hFactorMem2 x) _)
  · exact (hd.theta_mem_integral p.1).2.1.mul (IsIntegral.prod _ fun x _ => (hIntegral x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : AlgebraicNumbers3) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.theta_mem_integral p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (divByMonic_coeff_isIntegral (fun k => (hf x k).2) (hIntegral x) _).mul (hns x))
  · have := sum_mul_prod_sum (RingHom.id AlgebraicNumbers3) (RingHom.id AlgebraicNumbers3) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using euler_dual_sum_eq_ite (RingHom.id AlgebraicNumbers3) (RingHom.id AlgebraicNumbers3) (hα x) (hs x) fun k => rfl
  · intro σ hσ
    have := sum_mul_prod_sum ((σ : ℂ →+* ℂ).comp (algebraMap AlgebraicNumbers3 ℂ)) (algebraMap AlgebraicNumbers3 ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : IsGaloisFixed σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap AlgebraicNumbers3 ℂ (α x)) ≠ algebraMap AlgebraicNumbers3 ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using euler_dual_sum_eq_ite ((σ : ℂ →+* ℂ).comp (algebraMap AlgebraicNumbers3 ℂ)) (algebraMap AlgebraicNumbers3 ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hL, zero_mul]

end RootAdjunctionDuals

open RootAdjunctionDuals

theorem dual_pair_after_root_adjunction : TraceDualExists → SplittingDualExists := by
  intro hbase _ L _ ι _ G δ n u₀ l Φ hn hΦ
  classical
  obtain ⟨J, _, θ, θ', hd⟩ := hbase L
  choose a b r hab heq hDivEq2 using fun i => (hΦ i).simple
  choose c hc hComparison5 using hDivEq2
  set f : ι → AlgebraicNumbers3[X] := fun i => (Φ i).map (specializeAt u₀) with hF4
  have hn' : (n : AlgebraicNumbers3) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [hF4, coeff_map]
    exact evalParams_mem_and_isIntegral ((hΦ i).theta_mem_integral.2 k) u₀
  have hCoeffInt : ∀ i k, IsIntegral ℤ (((b i).map (specializeAt u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (evalParams_mem_and_isIntegral (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (specializeAt u₀)).eval α * (f i).derivative.eval α = specializeAt u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (specializeAt u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (specializeAt u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have hRootIff : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset AlgebraicNumbers3 := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers3)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : Ground2 := L ⊔ IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers3)
  have : NumberField L' := { }
  have hRootMem : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hRootIff i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : AlgebraicNumbers3) *
      (((b x.1).map (specializeAt u₀)).eval (x.2 : AlgebraicNumbers3) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((hRootIff i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (specializeAt u₀)).eval α * c i / n)
        = ((b i).map (specializeAt u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, hComparison5 i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : AlgebraicNumbers3) * (((b x.1).map (specializeAt u₀)).eval (x.2 : AlgebraicNumbers3) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : AlgebraicNumbers3) * (((b i).map (specializeAt u₀)).eval α * c i / n) = ((b i).map (specializeAt u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (isIntegral_eval (hCoeffInt i) (isIntegral_of_monic_root2 (hm i) (fun k => (hf i k).2) ((hRootIff i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, IsGaloisFixed σ L → (∀ x : R, σ (algebraMap AlgebraicNumbers3 ℂ x.2) = algebraMap AlgebraicNumbers3 ℂ x.2) → IsGaloisFixed σ L' := by
    intro σ hL hR
    have hle : L' ≤ fixedSubfield σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact mem_fixedSubfield_iff.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, hExtend13, hd'⟩ := degreeData_extend (L' := L') (n := n) hd (R := R) (fun x => f x.1) (fun x => (x.2 : AlgebraicNumbers3))
    (fun x => ((b x.1).map (specializeAt u₀)).eval (x.2 : AlgebraicNumbers3) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (hRootIff _ _).1 x.2.2) hs hns le_sup_left (fun x => hRootMem _ _ ((hRootIff _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, hExtend13, le_sup_left, hRootMem,
    dualPair_of_dvd hd' (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
