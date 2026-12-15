/- Reading edition
Establishes radical membership, Jacobian homogeneity, coefficient encoding injectivity and
growth-function arithmetic, then combines these into a bounded Jacobian factor dividing a
controlled discriminant.
-/

module
public import P.AbelianHeights.N.NonvanishingJacobianSelection
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

namespace JacobianBounds

variable {σ τ : Type} {G : ℕ → ℕ}



private theorem exists_uniform_pos_pow_smul_mem_span [Finite σ] {κ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ) (N : ℕ)
    (hPowSpan : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f)) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ I, N ^ a₀ • F ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! a ha using hPowSpan
  refine ⟨1 + ∑ x ∈ s, a x, le_add_right le_rfl, ?_⟩
  have hle : I ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial σ ℤ) ((N : MvPolynomial σ ℤ) ^ (1 + ∑ x ∈ s, a x)))
      (Ideal.span (Set.range f)) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
    have hax : a x ≤ 1 + ∑ y ∈ s, a y :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
    have h1 := ha x hxI
    rw [nsmul_eq_mul, Nat.cast_pow] at h1
    show (N : MvPolynomial σ ℤ) ^ (1 + ∑ y ∈ s, a y) * x ∈ Ideal.span (Set.range f)
    rw [← Nat.sub_add_cancel hax, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  intro F hF
  have := hle hF
  simpa [nsmul_eq_mul, Nat.cast_pow] using this

private theorem mul_mem_radical_of_mul_mem {R : Type} [CommRing R] {J K : Ideal R} {c z : R} (hJK : ∀ y ∈ J, c * y ∈ K)
    (hz : z ∈ J.radical) : c * z ∈ K.radical := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k + 1, ?_⟩
  have : (c * z) ^ (k + 1) = (c ^ k * z) * (c * z ^ k) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (hJK _ hk)

private theorem const_mul_mem_radical_of_rabinowitsch {κ : Type} (q : κ → MvPolynomial σ ℤ) (u : MvPolynomial σ ℤ) (N : ℕ)
    (hN : (N : MvPolynomial (Option σ) ℤ) ∈ Ideal.span (Set.range fun o : Option κ =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j))) :
    C (N : ℤ) * u ∈ (Ideal.span (Set.range q)).radical := by
  classical
  set J := Ideal.span (Set.range q)
  let L := Localization.Away u
  let θ : MvPolynomial (Option σ) ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun o : Option σ => o.elim (IsLocalization.Away.invSelf u) fun i =>
      algebraMap (MvPolynomial σ ℤ) L (X i)
  have hθ : ∀ p, θ (rename some p) = algebraMap _ L p := by
    intro p
    have hEval : (eval₂Hom (Int.castRingHom L) fun i => algebraMap (MvPolynomial σ ℤ) L (X i)) =
        algebraMap (MvPolynomial σ ℤ) L := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    show eval₂ _ _ (rename some p) = _
    rw [eval₂_rename]
    exact congrArg (fun ψ : MvPolynomial σ ℤ →+* L => ψ p) hEval
  have hmem : θ (N : MvPolynomial (Option σ) ℤ) ∈ J.map (algebraMap _ L) := by
    have h1 := Ideal.mem_map_of_mem θ hN
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.mpr ?_) h1
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    cases o with
    | none =>
      simp only [Option.elim, map_sub, map_one, map_mul, hθ]
      have : θ (X none) = IsLocalization.Away.invSelf u := by simp [θ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    | some j =>
      simp only [Option.elim, hθ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [map_natCast, ← map_natCast (algebraMap (MvPolynomial σ ℤ) L)] at hmem
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) L).mp hmem
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers u) L] at hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hc
  simp only at hcx
  have hMemJ : (N : MvPolynomial σ ℤ) * u ^ (j + i) ∈ J := by
    have : (N : MvPolynomial σ ℤ) * u ^ (j + i) = u ^ j * ((N : MvPolynomial σ ℤ) * u ^ i) := by ring
    rw [this, hcx]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨j + i + 1, ?_⟩
  have : (C (N : ℤ) * u) ^ (j + i + 1) = ((N : MvPolynomial σ ℤ) ^ (j + i) * u) * ((N : MvPolynomial σ ℤ) * u ^ (j + i)) := by
    rw [map_natCast]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ hMemJ

private theorem pderiv_weighted_homogeneous_and_weight_le {w : σ → ℕ} {p : MvPolynomial σ ℤ} {e : ℕ} (hp : p.IsWeightedHomogeneous w e)
    (j : σ) : (pderiv j p).IsWeightedHomogeneous w (e - w j) ∧ (pderiv j p ≠ 0 → w j ≤ e) := by
  classical
  have key : ∀ m, (pderiv j p).coeff m ≠ 0 → Finsupp.weight w m + w j = e := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 := hp (left_ne_zero_of_mul hm)
    rw [map_add] at h1
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h1
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := key m hm; omega
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h
    have := key m hm; omega




private theorem jacobian_det_weighted_homogeneous2 {ι : Type} [Fintype ι] [DecidableEq ι] {w : σ → ℕ} (v : ι → σ)
    (q : ι → MvPolynomial σ ℤ) (e : ι → ℕ) (hq : ∀ i, (q i).IsWeightedHomogeneous w (e i)) :
    ∃ d, (Matrix.of fun i j : ι => pderiv (v j) (q i)).det.IsWeightedHomogeneous w d := by
  classical
  refine ⟨∑ i, e i - ∑ i, w (v i), ?_⟩
  rw [← mem_weightedHomogeneousSubmodule, Matrix.det_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  by_cases h0 : ∏ i, (Matrix.of fun i j : ι => pderiv (v j) (q i)) (τ i) i = 0
  · rw [h0]; exact isWeightedHomogeneous_zero _ _ _
  have hNonzero : ∀ i, pderiv (v i) (q (τ i)) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp h0) i (Finset.mem_univ _)
  have hle : ∀ i, w (v i) ≤ e (τ i) := fun i => (pderiv_weighted_homogeneous_and_weight_le (hq (τ i)) (v i)).2 (hNonzero i)
  have hsum : ∑ i, (e (τ i) - w (v i)) = ∑ i, e i - ∑ i, w (v i) := by
    rw [Finset.sum_tsub_distrib _ fun i _ => hle i, Equiv.sum_comp τ e]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (pderiv_weighted_homogeneous_and_weight_le (hq (τ i)) (v i)).1

private def coeffCode [Fintype σ] (d : ℕ) (p : MvPolynomial σ ℤ) : (σ → Fin (d + 1)) → Fin (2 ^ (d + 1) + 1) := fun v =>
  ⟨min (p.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)) + 2 ^ d).toNat (2 ^ (d + 1)), by omega⟩

private theorem le_totalDegree_of_mem_support {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ p.support) (i : σ) :
    m i ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hm)
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private theorem nat_abs_coeff_le_of_bounded6 {d : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 d p) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ d := by
  classical
  by_cases hm : m ∈ p.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hp.2
  · rw [notMem_support_iff.mp hm]; simp

private theorem coeffCode_injOn [Fintype σ] (d : ℕ) : Set.InjOn (coeffCode (σ := σ) d) {p | Bounded2 d p} := by
  classical
  intro p hp q hq hpq
  ext m
  by_cases hMLe18 : ∀ i, m i ≤ d
  · have h := congrFun hpq fun i => ⟨m i, Nat.lt_succ_of_le (hMLe18 i)⟩
    have hm : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (hMLe18 i)⟩ : Fin (d + 1)) : ℕ)) = m := by
      ext i; simp
    simp only [coeffCode, hm, Fin.mk.injEq] at h
    have h1 := nat_abs_coeff_le_of_bounded6 hp m
    have h2 := nat_abs_coeff_le_of_bounded6 hq m
    have h3 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have h4 : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * 2 ^ d := by push_cast; ring
    omega
  · push Not at hMLe18
    obtain ⟨i, hi⟩ := hMLe18
    have hz : ∀ r : MvPolynomial σ ℤ, Bounded2 d r → r.coeff m = 0 := fun r hr => by
      by_contra h
      have := le_totalDegree_of_mem_support (mem_support_iff.mpr h) i
      have := hr.1
      omega
    rw [hz p hp, hz q hq]


private theorem add_two_pow_self_le_growth_of_le (hG : Good G) {x y : ℕ} (hxy : x ≤ y) : (x + 2) ^ (x + 2) ≤ G y :=
  ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 y)

private theorem le_growth_of_le_add_two_sq (hG : Good G) {x y : ℕ} (h : y ≤ (x + 2) ^ 2) : y ≤ G x :=
  h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (add_two_pow_self_le_growth_of_le hG le_rfl))

private theorem le_growth_of_le_pow3 (hG : Good G) {x y a b : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) (h : y ≤ a ^ b) : y ≤ G x :=
  h.trans (((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)).trans (add_two_pow_self_le_growth_of_le hG le_rfl))

private theorem code_count_le_growth_twice (hG : Good G) {n d : ℕ} (hnd : n ≤ d) : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ G (G d) := by
  have h1 : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ 2 ^ ((d + 2) * (d + 1) ^ n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ 2 (d + 1)]
    have := Nat.one_le_two_pow (n := d + 1)
    omega
  have h2 : (d + 2) * (d + 1) ^ n ≤ G d := by
    refine le_trans ?_ (add_two_pow_self_le_growth_of_le hG le_rfl)
    calc (d + 2) * (d + 1) ^ n ≤ (d + 2) * (d + 2) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ (n + 1) := by ring
      _ ≤ (d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine h1.trans ((Nat.pow_le_pow_right (by omega) h2).trans ?_)
  exact le_growth_of_le_pow3 hG (a := 2) (b := G d) (by omega) (by omega) le_rfl

private theorem three_mul_add_two_le_add_two_sq (Y : ℕ) : 3 * Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith

private theorem five_mul_le_growth2 (hG : Good G) {X a b c d e : ℕ} (hX : 3 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ X) (he : e ≤ X) : a * b * c * d * e ≤ G X := by
  refine le_growth_of_le_pow3 hG (a := X) (b := 5) (by omega) (by omega) ?_
  have : X ^ 5 = X * X * X * X * X := by ring
  rw [this]
  gcongr




private theorem bounded_mono196 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) : Bounded2 g' p := (polynomial_bound_properties2 σ σ g g' p p).1 h hp
private theorem bounded_neg2 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) : Bounded2 g (-p) := (polynomial_bound_properties2 σ σ g g p p).2.2.2.2.1 hp
private theorem bounded_add2 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) : Bounded2 (g + 1) (p + q) :=
  (polynomial_bound_properties2 σ σ g g p q).2.2.2.2.2.1 hp hq
private theorem bounded_mul53 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g' q) : Bounded2 (g + g') (p * q) :=
  (polynomial_bound_properties2 σ σ g g' p q).2.2.2.2.2.2.1 hp hq
private theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i
private theorem bounded_C_of_nat_abs_le6 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m hm
private theorem bounded_pderiv {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) (i : σ) : Bounded2 (2 * g) (pderiv i p) :=
  (polynomial_bound_properties2 σ σ g g p p).2.2.2.2.2.2.2.2.1 hp i
private theorem bounded_rename46 {g : ℕ} {p : MvPolynomial σ ℤ} (f : σ → τ) (hp : Bounded2 g p) : Bounded2 g (rename f p) :=
  (polynomial_bound_properties2 σ τ g g p p).2.2.2.2.2.2.2.2.2.1 hp f
private theorem bounded_det {g : ℕ} [Fintype τ] [DecidableEq τ] (derivMatrix3 : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded2 g (derivMatrix3 i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) derivMatrix3.det :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 derivMatrix3 h


end JacobianBounds

open JacobianBounds

variable {g M : ℕ}
theorem exists_bounded_jacobian_factor {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M}
    {s B A S : ℕ} (hP : BoundedPresentation2 P s) (hsB : s ≤ B) (hBA : G^[7] B ≤ A) (hIterLe19 : G^[3] A ≤ S)
    (hGood : IsAdmissibleLevel g M)
    (f : Fin B → MvPolynomial P.PresentationVariable2 ℤ)
    (hf : ∀ j, f j ∈ P.relationIdeal2 ∧ Bounded2 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.lossWeight e)
    (hPowSpan : ∀ F ∈ P.relationIdeal2, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    (hWBound22 : ∀ f, Bounded2 B (W f)) (D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ)
    (hD : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E))
    (hDBound6 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ)
    (hch : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
      aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n))
    (hChBound : ∀ k, Bounded2 B (ch k))
    (hDerivativeSpec : ∀ f, (W f).IsWeightedHomogeneous P.lossWeight (thetaFrameExponent g))
    (hDHomog : ∀ E, (D E).IsWeightedHomogeneous P.lossWeight (g + 2))
    (hCLe3 : ∀ k, (ch k).IsWeightedHomogeneous P.lossWeight (4 ^ g))
 :
    ∃ (m : ℕ) (chart2 : Fin m → Fin r × Frame g M × (Fin g → ThetaCharacteristic g M))
      (eqn : ∀ α, complementVariables P (chart2 α).2.1 → MvPolynomial P.PresentationVariable2 ℤ) (Δ : Fin m → MvPolynomial P.PresentationVariable2 ℤ),
      m ≤ S ∧ (∀ α i, eqn α i ∈ P.relationIdeal2) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.lossWeight e) ∧
      (∀ α, (Matrix.of fun i j : complementVariables P (chart2 α).2.1 => pderiv (j : P.PresentationVariable2) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ F ∈ P.relationIdeal2, Δ α * F ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (chart2 α).2.1 ∉ P.relationIdeal2 ∧ D (chart2 α).2.2 ∉ P.relationIdeal2 ∧
        C (A ! : ℤ) * (ch (chart2 α).1 * D (chart2 α).2.2 * W (chart2 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C (A ! : ℤ) * (ch k * D E * W f) ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ α, (∀ i, eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ' : MvPolynomial P.PresentationVariable2 ℤ),
        (∃ a, n ∣ S ! ^ a) ∧ Δ α = n • Δ' ∧ Bounded2 S Δ' ∧
        (Matrix.of fun i j : complementVariables P (chart2 α).2.1 => pderiv (j : P.PresentationVariable2) (eqn α i)).det ∣ Δ' ∧
        ∀ j, Δ' * f j ∈ Ideal.span (Set.range (eqn α)) := by
  classical
  have hgs : g ≤ s := by have := hP.level; omega
  have hBGeThree : 3 ≤ B := by have := hP.level; have := hGood.1; have := hGood.2.1; omega
  have hIs : Fintype.card P.PresentationVariable2 ≤ s := by
    obtain ⟨τ, _, y, hy, -, hι, -⟩ := hP.sized
    rw [Fintype.card_sum] at hι
    omega
  have hIB : Fintype.card P.PresentationVariable2 ≤ B := hIs.trans hsB
  have hCardFrame : Fintype.card (ThetaCharacteristic g M) ≤ B :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hIB
  have hMono : ∀ {i j : ℕ}, i ≤ j → G^[i] B ≤ G^[j] B := fun h => hG.iterate_growth_le_tower h le_rfl
  have hBA2 : B ≤ A := (hMono (Nat.zero_le 7)).trans hBA
  have hAS : A ≤ S := (hG.le_growth_iterate 3 A).trans hIterLe19
  have hIterateLe3 : G^[7] B ≤ S := hBA.trans hAS
  obtain ⟨a₀, ha₀, hn⟩ : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ P.relationIdeal2, (A ! ^ a₀) • F ∈ Ideal.span (Set.range f) := by
    obtain ⟨a₀, ha₀, h⟩ := exists_uniform_pos_pow_smul_mem_span P.relationIdeal2 f (B !) hPowSpan
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hBA2
    refine ⟨a₀, ha₀, fun F hF => ?_⟩
    rw [hc', mul_pow, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (h F hF)
  let rep : Fin r → Fin r := fun k => (Finset.univ.filter fun j => ch j = ch k).min' ⟨k, by simp⟩
  have hCharRep : ∀ k, ch (rep k) = ch k := fun k =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => ch j = ch k) ⟨k, by simp⟩)).2
  have hRepEq : ∀ k k', ch k = ch k' → rep k = rep k' := by
    intro k k' h
    simp only [rep]
    congr 1
    simp [h]
  have hRepIdem : ∀ k, rep (rep k) = rep k := fun k => hRepEq _ _ (hCharRep k)
  let minor : ∀ fr : Frame g M, (complementVariables P fr → Fin B) → MvPolynomial P.PresentationVariable2 ℤ := fun fr selectionMatrix =>
    (Matrix.of fun i j : complementVariables P fr => pderiv (j : P.PresentationVariable2) (f (selectionMatrix i))).det
  let good : (Σ t : Fin r × Frame g M × (Fin g → ThetaCharacteristic g M),
      (complementVariables P t.2.1 → Fin B) × MvPolynomial P.PresentationVariable2 ℤ) → Prop := fun x =>
    rep x.1.1 = x.1.1 ∧ W x.1.2.1 ∉ P.relationIdeal2 ∧ D x.1.2.2 ∉ P.relationIdeal2 ∧ Bounded2 (G^[2] B) x.2.2 ∧
      (∃ e, x.2.2.IsWeightedHomogeneous P.lossWeight e) ∧
      ∀ F ∈ Ideal.span (Set.range f), x.2.2 * F ∈ Ideal.span (Set.range (f ∘ x.2.1))
  let Idx := {x // good x}
  let T := ((P.PresentationVariable2 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) × Frame g M × (Fin g → ThetaCharacteristic g M) ×
    (P.PresentationVariable2 → Option (Fin B)) × ((P.PresentationVariable2 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1))
  let enc : Idx → T := fun x => (coeffCode B (ch x.1.1.1), x.1.1.2.1, x.1.1.2.2,
    fun i => if hi : i ∈ complementVariables P x.1.1.2.1 then some (x.1.2.1 ⟨i, hi⟩) else none, coeffCode (G^[2] B) x.1.2.2)
  have hInj : Function.Injective enc := by
    rintro ⟨⟨⟨k, fr, E⟩, selectionMatrix, h⟩, hx⟩ ⟨⟨⟨k', fr', E'⟩, selection, h'⟩, hx'⟩ he
    have hEnc : (coeffCode B (ch k), fr, E, _, coeffCode (G^[2] B) h) = (coeffCode B (ch k'), fr', E', _, coeffCode (G^[2] B) h') := he
    simp only [Prod.mk.injEq] at hEnc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hEnc
    subst h2 h3
    have hk : ch k = ch k' := coeffCode_injOn B (hChBound k) (hChBound k') h1
    have hkEq : k = k' := calc k = rep k := hx.1.symm
      _ = rep k' := hRepEq _ _    hk
      _ = k' := hx'.1
    subst hkEq
    have hh : h = h' := coeffCode_injOn _ hx.2.2.2.1 hx'.2.2.2.1 h5
    subst hh
    have hs : selectionMatrix = selection := by
      funext i
      have := congrFun h4 i.1
      simpa [i.2] using this
    subst hs
    rfl
  let instFun : Fintype ((P.PresentationVariable2 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) := inferInstance
  let instFrame : Fintype (Frame g M) := inferInstance
  let instFrames : Fintype (Fin g → ThetaCharacteristic g M) := inferInstance
  let instOpt : Fintype (P.PresentationVariable2 → Option (Fin B)) := inferInstance
  let instFunIter : Fintype ((P.PresentationVariable2 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) := inferInstance
  have : Finite T := by dsimp only [T]; infer_instance
  have : Finite Idx := Finite.of_injective enc hInj
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have hGFour : 3 ≤ G^[4] B := le_trans (by norm_num) ((hG.thousand_le_iterate B).trans (hMono (by norm_num)))
  have hLeGFour : ∀ {y}, y ≤ G B → y ≤ G^[4] B := fun h => h.trans (hMono (i := 1) (by norm_num))
  have hLiftBound2 : ∀ {y}, y ≤ G (G B) → y ≤ G^[4] B := fun h => h.trans (hMono (i := 2) (by norm_num))
  have hCard : Nat.card P.PresentationVariable2 = Fintype.card P.PresentationVariable2 := Nat.card_eq_fintype_card
  have hc1 : Nat.card ((P.PresentationVariable2 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, hCard]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hLiftBound2 (code_count_le_growth_twice hG hIB)
  have hFrameCard : Nat.card (Frame g M) ≤ G^[4] B := by
    have hsi : Fintype.card (SymmetricIndex g) ≤ g * g :=
      (Fintype.card_subtype_le _).trans (by simp)
    rw [Nat.card_fun, Finite.card_option, Nat.card_eq_fintype_card (α := ThetaCharacteristic g M),
      Nat.card_eq_fintype_card (α := SymmetricIndex g)]
    have hgB : g * g ≤ B * B := Nat.mul_le_mul (hgs.trans hsB) (hgs.trans hsB)
    have hsq : B * B + 1 ≤ G B := le_growth_of_le_add_two_sq hG (by nlinarith)
    refine hLiftBound2 ((le_growth_of_le_pow3 hG (x := B * B + 1) (by nlinarith) (by omega) le_rfl).trans (hG.1 hsq))
  have hc3 : Nat.card (Fin g → ThetaCharacteristic g M) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ThetaCharacteristic g M), Nat.card_eq_fintype_card (α := Fin g),
      Fintype.card_fin]
    exact hLeGFour (le_growth_of_le_pow3 hG (by omega) (by omega) le_rfl)
  have hOptCard : Nat.card (P.PresentationVariable2 → Option (Fin B)) ≤ G^[4] B := by
    rw [Nat.card_fun, Finite.card_option, hCard, Nat.card_eq_fintype_card (α := Fin B), Fintype.card_fin]
    exact hLeGFour (le_growth_of_le_pow3 hG (by omega) (by omega) le_rfl)
  have hFunCard : Nat.card ((P.PresentationVariable2 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, hCard]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact code_count_le_growth_twice hG (hIB.trans (hMono (Nat.zero_le 2)))
  have hIdxCard : Fintype.card Idx ≤ G^[5] B := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective enc hInj).trans ?_
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact five_mul_le_growth2 hG hGFour hc1 hFrameCard hc3 hOptCard hFunCard
  let m := Fintype.card Idx
  let eq : Idx ≃ Fin m := Fintype.equivFin Idx
  let chart2 : Fin m → Fin r × Frame g M × (Fin g → ThetaCharacteristic g M) := fun α => (eq.symm α).1.1
  let eqn : ∀ α, complementVariables P (chart2 α).2.1 → MvPolynomial P.PresentationVariable2 ℤ := fun α i => f ((eq.symm α).1.2.1 i)
  let Δ' : Fin m → MvPolynomial P.PresentationVariable2 ℤ := fun α => ch (chart2 α).1 * D (chart2 α).2.2 * W (chart2 α).2.1 *
    minor (chart2 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2
  let n := A ! ^ a₀
  let Δ : Fin m → MvPolynomial P.PresentationVariable2 ℤ := fun α => n • Δ' α
  have hcast : ∀ k : ℕ, (k : MvPolynomial P.PresentationVariable2 ℤ) = C (k : ℤ) := fun k => (map_natCast C k).symm
  have hΔ : ∀ α, Δ α = C (n : ℤ) * Δ' α := fun α => by simp only [Δ, nsmul_eq_mul, hcast]
  have hDeltaBounded : ∀ α, Bounded2 (G^[4] B) (Δ' α) := by
    intro α
    have ht : Fintype.card (complementVariables P (chart2 α).2.1) ≤ B :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans hIB
    have hBelowFind := bounded_det (Matrix.of fun i j : complementVariables P (chart2 α).2.1 =>
      pderiv (j : P.PresentationVariable2) (f ((eq.symm α).1.2.1 i))) fun i j => bounded_pderiv (hf _).2.1 _
    have h1 := bounded_mul53 (bounded_mul53 (bounded_mul53 (bounded_mul53 (hChBound (chart2 α).1) (hDBound6 (chart2 α).2.2))
      (hWBound22 (chart2 α).2.1)) hBelowFind) (eq.symm α).2.2.2.2.1
    refine bounded_mono196 ?_ h1
    have hBound : B + B + B + Fintype.card (complementVariables P (chart2 α).2.1) *
        (2 * B + Fintype.card (complementVariables P (chart2 α).2.1)) ≤ G (G B) := by
      refine le_trans ?_ (hG.1 (hG.lowerTail B).le)
      refine le_growth_of_le_pow3 hG (x := B) (a := B + 2) (b := 3) (by omega) (by omega) ?_
      have h4 := Nat.mul_le_mul ht (Nat.add_le_add_left ht (2 * B))
      have h3 : B * (2 * B + B) + (B + B + B) ≤ (B + 2) ^ 3 := by nlinarith [Nat.zero_le (B ^ 3)]
      linarith
    have h2 : G (G B) + G^[2] B ≤ G^[3] B := le_growth_of_le_add_two_sq hG (by
      show G (G B) + G (G B) ≤ (G (G B) + 2) ^ 2
      nlinarith)
    calc _ ≤ G (G B) + G^[2] B := Nat.add_le_add_right hBound _
      _ ≤ G^[3] B := h2
      _ ≤ G^[4] B := hMono (by norm_num)
  refine ⟨m, chart2, eqn, Δ, hIdxCard.trans ((hMono (by norm_num)).trans hIterateLe3), fun α i => (hf _).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨hEqFirst, hEqSecond⟩ := (eq.symm α).2.2.2.2.2.1
    choose hFunctionEq hef using fun j => (hf j).2.2
    obtain ⟨hm2, hdm⟩ := jacobian_det_weighted_homogeneous2 (w := P.lossWeight)
      (fun j : complementVariables P (chart2 α).2.1 => (j : P.PresentationVariable2)) (fun i => f ((eq.symm α).1.2.1 i))
      (fun i => hFunctionEq ((eq.symm α).1.2.1 i)) fun i => hef _
    refine ⟨0 + (4 ^ g + (g + 2) + thetaFrameExponent g + hm2 + hEqFirst), ?_⟩
    rw [hΔ]
    exact (isWeightedHomogeneous_C _ _).mul ((((hCLe3 _).mul (hDHomog _)).mul (hDerivativeSpec _)).mul hdm |>.mul hEqSecond)
  · intro α
    rw [hΔ]
    exact ((dvd_mul_left _ _).mul_right _).mul_left _
  · intro α F hF
    have hmem := (eq.symm α).2.2.2.2.2.2 _ (hn F hF)
    have e1 : Δ α * F = (ch (chart2 α).1 * D (chart2 α).2.2 * W (chart2 α).2.1 *
        minor (chart2 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * (n • F)) := by
      rw [hΔ, nsmul_eq_mul, hcast]
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  · intro α
    refine ⟨(eq.symm α).2.2.1, (eq.symm α).2.2.2.1, ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a', a₀ = a' + 1 := ⟨a₀ - 1, by omega⟩
    refine ⟨C ((A ! : ℤ) ^ a') * minor (chart2 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2, ?_⟩
    have hnc : ((n : ℕ) : ℤ) = (A ! : ℤ) ^ a' * (A ! : ℤ) := by simp [n, ha', pow_succ]
    rw [hΔ, hnc]
    simp only [map_mul, map_pow, Δ']
    ring
  · intro k fr E
    set u := ch k * D E * W fr with hu
    let q : Fin B ⊕ Fin m → MvPolynomial P.PresentationVariable2 ℤ := Sum.elim f Δ'
    let polyMap : Option (Fin B ⊕ Fin m) → MvPolynomial (Option P.PresentationVariable2) ℤ := fun o =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j)
    have hIter : G (G^[5] B) = G^[6] B := (Function.iterate_succ_apply' G 5 B).symm
    have h7 : G (G^[6] B) = G^[7] B := (Function.iterate_succ_apply' G 6 B).symm
    have hBLeSix : B ≤ G^[6] B := hMono (Nat.zero_le 6)
    have hnz : (((G (G^[6] B))! : ℕ) : MvPolynomial (Option P.PresentationVariable2) ℤ) ∈ Ideal.span (Set.range polyMap) := by
      refine hT.2.1.2.2.2.1 (G^[6] B) (Option P.PresentationVariable2) (Option (Fin B ⊕ Fin m)) polyMap ?_ ?_ ?_
      · rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum (α := Fin B), Fintype.card_fin,
          Fintype.card_fin]
        have hBLeFive : B ≤ G^[5] B := hMono (Nat.zero_le 5)
        rw [← hIter]
        refine le_growth_of_le_add_two_sq hG (le_trans ?_ (three_mul_add_two_le_add_two_sq _))
        omega
      · intro o
        cases o with
        | none =>
          have hU : Bounded2 (B + B + B) u := bounded_mul53 (bounded_mul53 (hChBound k) (hDBound6 E)) (hWBound22 fr)
          have h1 := bounded_mul53 (bounded_X (none : Option P.PresentationVariable2)) (bounded_rename46 some hU)
          have h2 : Bounded2 (1 + (B + B + B)) (1 : MvPolynomial (Option P.PresentationVariable2) ℤ) := by
            rw [← C_1]; exact bounded_C_of_nat_abs_le6 1 (by simp [Nat.one_le_two_pow])
          have h3 := bounded_add2 h2 (bounded_neg2 h1)
          show Bounded2 _ (1 - X none * rename some u)
          rw [sub_eq_add_neg]
          have hB1 : 1 + (B + B + B) + 1 ≤ G B := le_growth_of_le_add_two_sq hG (by have := three_mul_add_two_le_add_two_sq B; omega)
          exact bounded_mono196 (hB1.trans (hMono (i := 1) (by norm_num))) h3
        | some j =>
          cases j with
          | inl j => exact bounded_rename46 some (bounded_mono196 hBLeSix (hf j).2.1)
          | inr α => exact bounded_rename46 some (bounded_mono196 (hMono (by norm_num)) (hDeltaBounded α))
      · intro x
        by_contra hcon
        push Not at hcon
        let x' : P.PresentationVariable2 → ℂ := fun i => x (some i)
        have hEval2 : ∀ p : MvPolynomial P.PresentationVariable2 ℤ, aeval x (rename some p) = aeval x' p := fun p => by
          rw [aeval_rename]; rfl
        have hx' : ∀ F ∈ P.relationIdeal2, aeval x' F = 0 := by
          intro F hF
          obtain ⟨a, ha⟩ := hPowSpan F hF
          have hSpanLe : Ideal.span (Set.range f) ≤ RingHom.ker (aeval x' : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] ℂ) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, rfl⟩
            have := hcon (some (Sum.inl j))
            simp only [polyMap, Option.elim, q, Sum.elim_inl, hEval2] at this
            exact this
          have h1 := hSpanLe ha
          rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h1
          refine (mul_eq_zero.mp h1).resolve_left ?_
          exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero B)
        have hNonzero : aeval x' (ch k * D E * W fr) ≠ 0 := by
          have h1 : aeval x (polyMap none) = 1 - x none * aeval x' (ch k * D E * W fr) := by
            simp only [polyMap, Option.elim, map_sub, map_one, map_mul, aeval_X, hEval2, hu]
          rw [hcon none] at h1
          intro h0
          rw [h0, mul_zero, sub_zero] at h1
          exact zero_ne_one h1
        obtain ⟨k', fr', E', selectionMatrix, h, hW', hD', hne', hb, hhom, hKey, hBelowFind⟩ := exists_selected_nonvanishing_jacobian hG hT hP hsB
          hGood f hf hPowSpan hc W hW hWBound22 D hD hDBound6 ch hch hChBound hDerivativeSpec hDHomog hCLe3 x' hx' hNonzero
        let y : Idx := ⟨⟨(rep k', fr', E'), selectionMatrix, h⟩, hRepIdem k', hW', hD', hb, hhom, hKey⟩
        have hz := hcon (some (Sum.inr (eq y)))
        simp only [polyMap, Option.elim, q, Sum.elim_inr, hEval2] at hz
        have hy : eq.symm (eq y) = y := eq.symm_apply_apply y
        have hDelta : Δ' (eq y) = ch (rep k') * D E' * W fr' * minor fr' selectionMatrix * h := by
          simp only [Δ', chart2]
          rw [hy]
        rw [hDelta, hCharRep] at hz
        have hsplit : aeval x' (ch k' * D E' * W fr' * minor fr' selectionMatrix * h) =
            aeval x' (ch k' * D E' * W fr') * aeval x' (h * minor fr' selectionMatrix) := by
          simp only [map_mul]; ring
        rw [hsplit] at hz
        exact mul_ne_zero hne' hBelowFind hz
    have hMem := const_mul_mem_radical_of_rabinowitsch q u _ hnz
    have hJK : ∀ y ∈ Ideal.span (Set.range q), C (n : ℤ) * y ∈ P.relationIdeal2 ⊔ Ideal.span (Set.range Δ) := by
      intro y hy
      have hle : Ideal.span (Set.range q) ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial P.PresentationVariable2 ℤ)
          (C (n : ℤ) : MvPolynomial P.PresentationVariable2 ℤ)) (P.relationIdeal2 ⊔ Ideal.span (Set.range Δ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        cases j with
        | inl j => exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (hf j).1)
        | inr α =>
          show C (n : ℤ) * Δ' α ∈ _
          rw [← hΔ]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨α, rfl⟩)
      have := hle hy
      rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
    have h2 := mul_mem_radical_of_mul_mem hJK hMem
    obtain ⟨q0, hq2⟩ := Nat.factorial_dvd_factorial (h7 ▸ hBA : G (G^[6] B) ≤ A)
    refine Ideal.mem_radical_of_pow_mem (m := a₀ + 1) ?_
    have e1 : (C (A ! : ℤ) * u) ^ (a₀ + 1) =
        (C (q0 : ℤ) * u ^ a₀) * (C (n : ℤ) * (C (((G (G^[6] B))! : ℕ) : ℤ) * u)) := by
      simp only [n]
      rw [hq2]
      push_cast
      simp only [map_mul, map_pow]
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ h2
  · intro α
    refine ⟨fun i => ⟨_, rfl⟩, n, Δ' α, ⟨a₀, pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hAS) _⟩, rfl,
      bounded_mono196 ((hMono (by norm_num)).trans hIterateLe3) (hDeltaBounded α), (dvd_mul_left _ _).mul_right _, fun j => ?_⟩
    have hmem := (eq.symm α).2.2.2.2.2.2 (f j) (Ideal.subset_span ⟨j, rfl⟩)
    have e1 : Δ' α * f j = (ch (chart2 α).1 * D (chart2 α).2.2 * W (chart2 α).2.1 *
        minor (chart2 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * f j) := by
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
