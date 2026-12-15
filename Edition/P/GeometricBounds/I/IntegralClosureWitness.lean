/- Reading edition
Relates semigroup and pair relations among ring elements, shows a nonvanishing partial
derivative yields a principal cotangent generator at a point, and combines these to
characterize integral closedness by explicit bounded witnesses.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.I.IntegralClosureDerivativeCriterion

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

open LaurentFiltrations PerturbedPoleGenerators BoundedSpecialisation2 IntegralClosureDerivativeCriterion

variable {L : Type} [Field L] {g : ℕ}

private theorem aeval_pair_mem2 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem algHom_aeval_pair {T : Type} [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem2 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem2 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have hWitness : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, hWitness]
  have hWitness : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, hWitness]
  rfl

private theorem mem_subring {R : Type} [CommRing R] (C : SaturatedFiltration R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem substComputed_mem_ring {R : Type} [CommRing R] (C : SaturatedFiltration R g) {a : ℕ} (b : Fin a → R) : C.subst_computed_inputs b ∈ C.ring :=
  C.ring.add_mem (mem_subring C _) (C.ring.sum_mem fun _ _ => smul_mem_laurent_subalgebra _ _ (mem_subring C _))

private theorem subst_isMonicPole {R : Type} [CommRing R] {C : SaturatedFiltration R g} (hC : C.IsStandard) {a : ℕ} (ha : 2 * g ≤ a)
    (b : Fin a → R) : IsMonicPole a (C.subst_computed_inputs b) := by
  have key : ∀ n ≤ -(a : ℤ), (∑ h, b h • C.f h).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have := h.2
    rw [HahnSeries.coeff_smul, StandardFiltrationRing.basis_coeff_neg_nongap hC (StandardFiltrationRing.not_mem_gaps_of_two_genus_le hC (by omega))]
    split_ifs with h'
    · omega
    · rw [smul_zero]
  have hf := StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC ha
  refine ⟨?_, fun n hn => ?_⟩
  · rw [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_add, hf.1, key _ le_rfl, add_zero]
  · rw [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_add, hf.2 n hn, key _ hn.le, add_zero]

private theorem substComputed_eq_sum (C : SaturatedFiltration L g) {a : ℕ} (b : Fin a → L) :
    (⟨C.subst_computed_inputs b, substComputed_mem_ring C b⟩ : C.ring) = ringGenerator C a + ∑ j, b j • ringGenerator C j := by
  apply Subtype.ext
  simp only [SaturatedFiltration.subst_computed_inputs, ringGenerator, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus2.smul_eq_algebraMap_mul]
  exact (Algebra.smul_def _ _).symm

private theorem semigroup_relation_of_pair {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : IsMonicPairRelation a b y z F) : IsSemigroupRelation a b y z F :=
  ⟨h.2, fun i j => by rw [h.1, HahnSeries.coeff_zero]⟩

private theorem pair_relation_of_semigroup (hS : FiltrationProperties) (hPole2 : MonicPairRelationBounds) {C : SaturatedFiltration L g} (hC : C.IsStandard)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : L⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    (hYMem : y ∈ C.ring) (hzC : z ∈ C.ring) {F : MvPolynomial (Fin 2) L} (hF : IsSemigroupRelation a b y z F) :
    IsMonicPairRelation a b y z F := by
  obtain ⟨G, hG⟩ := (hS.relation L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC hYMem hzC
  rwa [(hPole2 L a b y z ha hb hab hy hz).1.unique hF (semigroup_relation_of_pair hG)]

private theorem isMonicPole_add_mul {R : Type} [CommRing R] {P q r : ℕ} {w y f : R⸨X⸩}
    (hw : ∀ n < -(P : ℤ), w.coeff n = 0) (hy : IsMonicPole q y) (hf : IsMonicPole r f) (hP : P < q + r) :
    IsMonicPole (q + r) (w + y * f) := by
  have hm := StandardFiltrationRing.is_monic_pole_mul5 hy hf
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hm.1, hw _ (by push_cast; omega), zero_add]
  · rw [HahnSeries.coeff_add, hm.2 n hn, hw _ (by omega), zero_add]

private theorem exists_ker_generator_of_pderiv_ne_zero [IsAlgClosed L] (hSR : SmoothPointCriterion) {C : SaturatedFiltration L g} (hC : C.IsStandard)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : C.ring} (hy : IsMonicPole a y.1)
    (hz : IsMonicPole b z.1) {F : MvPolynomial (Fin 2) L} (hF : IsMonicPairRelation a b y.1 z.1 F) (χ : C.ring →ₐ[L] L)
    (h : MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0) :
    ∃ y₀ ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2 :=
  ⟨_, by simp [RingHom.mem_ker], (((hSR L g a b C y z F hC ha hb hab hy hz hF).2 χ).1 h).2⟩

private theorem ker_le_span_shifted {C : SaturatedFiltration L g} (χ : C.ring →ₐ[L] L) {y₀ : C.ring} (hy₀ : y₀ ∈ RingHom.ker χ)
    (hKernelEq : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) (c : ℕ → L)
    (hc : ∀ j, ringGenerator C j - algebraMap L C.ring (χ (ringGenerator C j)) - algebraMap L C.ring (c j) * y₀ ∈
      RingHom.ker χ ^ 2)
    {a : ℕ} (τ : Fin a → L) (hk : c a + ∑ j : Fin a, c j * τ j ≠ 0) :
    RingHom.ker χ ≤ Ideal.span {(ringGenerator C a + ∑ j, τ j • ringGenerator C j) -
      algebraMap L C.ring (χ (ringGenerator C a + ∑ j, τ j • ringGenerator C j))} ⊔ RingHom.ker χ ^ 2 := by
  refine cotangent_gen_of_nonzero_mul χ hy₀ hKernelEq hk ?_
  set e : ℕ → C.ring := fun j => ringGenerator C j - algebraMap L C.ring (χ (ringGenerator C j)) with he
  have hs : ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) =
      ∑ j : Fin a, τ j • ringGenerator C j - algebraMap L C.ring (∑ j : Fin a, τ j * χ (ringGenerator C j)) -
        algebraMap L C.ring (∑ j : Fin a, c j * τ j) * y₀ := by
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Algebra.smul_def, map_mul]
    ring
  have hWitness : χ (ringGenerator C a + ∑ j, τ j • ringGenerator C j) =
      χ (ringGenerator C a) + ∑ j : Fin a, τ j * χ (ringGenerator C j) := by
    simp [map_sum]
  have key : (ringGenerator C a + ∑ j, τ j • ringGenerator C j) -
      algebraMap L C.ring (χ (ringGenerator C a + ∑ j, τ j • ringGenerator C j)) -
        algebraMap L C.ring (c a + ∑ j : Fin a, c j * τ j) * y₀ =
      (e a - algebraMap L C.ring (c a) * y₀) +
        ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) := by
    rw [hs, hWitness]
    simp only [he, map_add]
    ring
  rw [key]
  exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))

private theorem genus_index_arith (hg : 0 < g) :
    4 * g ^ 2 - 1 = (2 * g - 1) * (2 * g + 1) ∧ 0 < 4 * g ^ 2 - 1 ∧ 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g + 2 - 1) * (4 * g + 3) < 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) ∧
    4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g ^ 2 - 1) * (4 * g + 2) ≤ (4 * g + 2) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hM : 4 * (k + 1) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hM, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) + 2 - 1 = 4 * k + 5 by omega]
  refine ⟨by ring, by omega, by nlinarith, by nlinarith, by ring, ?_⟩
  calc (4 * k ^ 2 + 8 * k + 3) * (4 * (k + 1) + 2) ≤ (4 * (k + 1) + 2) ^ 3 * (4 * (k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (4 * (k + 1) + 2) ^ 4 := by ring

theorem integral_closure_witness_criterion : IntegralClosureStep := by
  intro hSetup hPole2 L _ _ g C t hg hL ht hC
  classical
  have hS := hSetup.order_zero_constant_coeff
  have hSR := hSetup.reduction_step4
  obtain ⟨h1, h2, h3⟩ := (hSetup.hModelInput5 g).1 L C hC
  obtain ⟨hM2, hN, hK, hlt, hsum, hMN⟩ := genus_index_arith hg
  set M := 4 * g ^ 2 - 1 with hMDef
  set K := 12 * M + 1 with hKEq
  set N := (4 * g + 2) ^ 4 with hNSpec
  have hNatCastNeZero : ∀ k : ℕ, 0 < k → k ≤ N → (k : L) ≠ 0 := by
    intro k hk hkLeN h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk hkLeN
    apply hL
    rw [small, hc, Nat.cast_mul, h0, zero_mul]
  have hCastInj : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      apply hNatCastNeZero (j - i) (by omega) (by omega)
      rw [Nat.cast_sub hij.le, heq, sub_self]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hFourGAddTwoLeN : 4 * g + 2 ≤ N := Nat.le_self_pow (by norm_num) _
  have hMLeN : M ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMN
  have hu2 : IsUnit ((4 * g + 2 : ℕ) : L) := (hNatCastNeZero _ (by omega) hFourGAddTwoLeN).isUnit
  have hCoprimeTwoG : (2 * g).Coprime (2 * g + 1) := by simp
  have hCoprimeFourG : (4 * g + 2).Coprime (4 * g + 3) := by
    rw [show 4 * g + 3 = 4 * g + 2 + 1 by ring]
    simp
  have hCoprimeM : M.Coprime (13 * M + 1) := by simp
  have hMonicPoleTwoG : IsMonicPole (2 * g) (C.f (2 * g)) := StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC le_rfl
  have hMonicPoleTwoGSucc : IsMonicPole (2 * g + 1) (C.f (2 * g + 1)) := StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (by omega)
  have hfK : IsMonicPole K (C.f K) := StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC hK
  have hRelTwoG : ∀ F₁, IsSemigroupRelation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      IsMonicPole M (t • MvPolynomial.aeval ![C.f (2 * g), C.f (2 * g + 1)] (MvPolynomial.pderiv 1 F₁)) := by
    intro F₁ hF₁
    rw [hM2]
    exact ((hPole2 L _ _ _ _ (by omega) (by omega) hCoprimeTwoG hMonicPoleTwoG hMonicPoleTwoGSucc).2 F₁ hF₁).2.1 t ht
  have hRelFourG : ∀ (b : Fin (4 * g + 2) → L) (b' : Fin (4 * g + 3) → L) (F₂ : MvPolynomial (Fin 2) L)
      (y : L⸨X⸩), IsMonicPairRelation (4 * g + 2) (4 * g + 3) (C.subst_computed_inputs b) (C.subst_computed_inputs b') F₂ → IsMonicPole M y →
      IsMonicPole (13 * M + 1) (MvPolynomial.aeval ![C.subst_computed_inputs b, C.subst_computed_inputs b'] (MvPolynomial.pderiv 1 F₂) + y * C.f K) := by
    intro b b' F₂ y hF₂ hy
    have hm := isMonicPole_scaled_pderiv_snd (by omega) hu2 (subst_isMonicPole hC (by omega) b)
      (subst_isMonicPole hC (by omega) b') hF₂
    rw [← hsum]
    refine isMonicPole_add_mul (fun n hn => ?_) hy hfK hlt
    have h0 := hm.2 n hn
    rw [HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  constructor
  swap
  · rintro ⟨b, b', d, -, -, ⟨F₁, F₂, F₃, y, hF₁, hF₂, hy, hFThree, hRelSpec⟩, hd⟩
    have hMonicComb := subst_isMonicPole hC (by omega : 2 * g ≤ 4 * g + 2) fun h => ((b h : ℕ) : L)
    have hZ2 := subst_isMonicPole hC (by omega : 2 * g ≤ 4 * g + 3) fun h => ((b' h : ℕ) : L)
    have hR₁ := pair_relation_of_semigroup hS hPole2 hC (by omega) (by omega) hCoprimeTwoG hMonicPoleTwoG hMonicPoleTwoGSucc (mem_subring C _) (mem_subring C _) hF₁
    have hR₂ := pair_relation_of_semigroup hS hPole2 hC (by omega) (by omega) hCoprimeFourG hMonicComb hZ2 (substComputed_mem_ring C _)
      (substComputed_mem_ring C _) hF₂
    have hP1 := aeval_pair_mem2 C.ring (mem_subring C (2 * g)) (mem_subring C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    have hW := aeval_pair_mem2 C.ring (substComputed_mem_ring C fun h => ((b h : ℕ) : L)) (substComputed_mem_ring C fun h => ((b' h : ℕ) : L))
      (MvPolynomial.pderiv 1 F₂)
    have hYMem : y ∈ C.ring := hy ▸ smul_mem_laurent_subalgebra _ t hP1
    have hMonicPole : IsMonicPole M y := hy ▸ hRelTwoG F₁ hF₁
    have hzBound12 := hRelFourG _ _ F₂ y hR₂ hMonicPole
    have hzC := C.ring.add_mem hW (C.ring.mul_mem hYMem (mem_subring C K))
    have hEstimate10 := pair_relation_of_semigroup hS hPole2 hC hN (by omega) hCoprimeM hMonicPole hzBound12 hYMem hzC hFThree
    have hSumRes := hSR L g M (13 * M + 1) C ⟨y, hYMem⟩ ⟨_, hzC⟩ F₃ hC hN (by omega) hCoprimeM hMonicPole hzBound12 hEstimate10
    refine h1.2 fun χ => ?_
    by_cases hChiZero5 : χ ⟨y, hYMem⟩ = 0
    · refine exists_ker_generator_of_pderiv_ne_zero hSR hC (by omega) (by omega) hCoprimeFourG (y := ⟨_, substComputed_mem_ring C _⟩)
        (z := ⟨_, substComputed_mem_ring C _⟩) hMonicComb hZ2 hR₂ χ ?_
      rw [← algHom_aeval_pair C.ring χ (substComputed_mem_ring C _) (substComputed_mem_ring C _)]
      intro h0
      apply hd
      rw [hRelSpec]
      refine hSumRes.1.2 ⟨χ, hChiZero5, ?_⟩
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + ⟨y, hYMem⟩ * ⟨C.f K, mem_subring C K⟩ := rfl
      rw [this, map_add, map_mul, h0, hChiZero5, zero_mul, add_zero]
    · refine exists_ker_generator_of_pderiv_ne_zero hSR hC (by omega) (by omega) hCoprimeTwoG (y := ⟨_, mem_subring C _⟩)
        (z := ⟨_, mem_subring C _⟩) hMonicPoleTwoG hMonicPoleTwoGSucc hR₁ χ ?_
      rw [← algHom_aeval_pair C.ring χ (mem_subring C _) (mem_subring C _)]
      intro h0
      apply hChiZero5
      have : (⟨y, hYMem⟩ : C.ring) = algebraMap L C.ring t * ⟨_, hP1⟩ :=
        Subtype.ext (by
          change y = ((algebraMap L C.ring t * ⟨_, hP1⟩ : C.ring) : L⸨X⸩)
          rw [hy, Genus2.smul_eq_algebraMap_mul]
          rfl)
      rw [this, map_mul, AlgHom.commutes, h0, mul_zero]
  · intro hCase
    obtain ⟨F₁, hR₁⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) hCoprimeTwoG hMonicPoleTwoG hMonicPoleTwoGSucc).2.2.2 g C inferInstance hC
      (mem_subring C _) (mem_subring C _)
    have hP1 := aeval_pair_mem2 C.ring (mem_subring C (2 * g)) (mem_subring C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    set yr : C.ring := ⟨_, smul_mem_laurent_subalgebra _ t hP1⟩ with hyr
    have hMonicPole : IsMonicPole M yr.1 := hRelTwoG F₁ (semigroup_relation_of_pair hR₁)
    obtain ⟨hy1, hy2⟩ := ne_zero_and_order_of_isMonicPole2 hMonicPole
    have hQ := h3 M yr (fun h => hy1 (congrArg Subtype.val h)) hy2
    have hZeroSetFinite : {χ : C.ring →ₐ[L] L | χ yr = 0}.Finite := Set.finite_of_encard_le_coe hQ
    set Z := hZeroSetFinite.toFinset with hZDef
    have hZc : Z.card ≤ M := by
      rw [hZeroSetFinite.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    choose y₀ hy₀ hKernelEq using h1.1 hCase
    have he : ∀ (χ : C.ring →ₐ[L] L) j,
        ringGenerator C j - algebraMap L C.ring (χ (ringGenerator C j)) ∈ RingHom.ker χ := fun χ j => by
      simp [RingHom.mem_ker]
    choose c hc using fun χ j => exists_cotangent_scalar χ (hy₀ χ) (hKernelEq χ) (he χ j)
    have hc0 : ∀ χ, ∃ j ≤ 4 * g + 1, c χ j ≠ 0 := by
      intro χ
      by_contra! imported_bound_spec
      apply h2 χ
      refine (ker_algHom_le_span_gens hC χ).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have := hc χ j
      rw [imported_bound_spec j (by omega), map_zero, zero_mul, sub_zero] at this
      exact this
    obtain ⟨τ, hτ⟩ := exists_grid_point_nonvanishing hCastInj Z (hZc.trans hMLeN) (fun χ => c χ (4 * g + 2))
      (fun χ (j : Fin (4 * g + 2)) => c χ j) (fun χ _ => Or.inr fun hWitness => by
        obtain ⟨j, hj, hcj⟩ := hc0 χ
        exact hcj (congrFun hWitness ⟨j, by omega⟩))
    set bL : Fin (4 * g + 2) → L := fun h => ((τ h : ℕ) : L) with hbL
    set diag2 : C.ring := ⟨C.subst_computed_inputs bL, substComputed_mem_ring C bL⟩ with hDiagDef
    have hDiagSum : diag2 = ringGenerator C (4 * g + 2) + ∑ j, bL j • ringGenerator C j := substComputed_eq_sum C bL
    have hgen : ∀ χ ∈ Z, RingHom.ker χ ≤ Ideal.span {diag2 - algebraMap L C.ring (χ diag2)} ⊔ RingHom.ker χ ^ 2 := by
      intro χ hχ
      rw [hDiagSum]
      exact ker_le_span_shifted χ (hy₀ χ) (hKernelEq χ) (c χ) (hc χ) bL (hτ χ hχ)
    have hDiagDeg : IsMonicPole (4 * g + 2) diag2.1 := subst_isMonicPole hC (by omega) bL
    have hExistsFinsetT : ∀ χ : C.ring →ₐ[L] L, ∃ T : Finset (C.ring →ₐ[L] L), T.card ≤ 4 * g + 2 ∧
        ∀ χ' : C.ring →ₐ[L] L, χ' diag2 = χ diag2 → χ' ∈ T := by
      intro χ
      obtain ⟨hw1, hwSpec⟩ := ne_zero_and_order_of_isMonicPole2 (isMonicPole_sub_const (by omega) hDiagDeg (χ diag2))
      have hQ' := h3 (4 * g + 2) (diag2 - algebraMap L C.ring (χ diag2)) (fun h => hw1 (congrArg Subtype.val h)) hwSpec
      have hfin := Set.finite_of_encard_le_coe hQ'
      refine ⟨hfin.toFinset, ?_, fun χ' h => ?_⟩
      · rw [hfin.encard_eq_coe_toFinset_card] at hQ'
        exact_mod_cast hQ'
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, AlgHom.commutes, h]
        simp
    choose T hCountBound hT using hExistsFinsetT
    set P := Z.biUnion fun χ => ((T χ).erase χ).image fun χ' => (χ, χ') with hPEq
    have hPc : P.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun χ _ => Finset.card_image_le.trans
        (Finset.card_erase_le.trans (hCountBound χ))).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hZc).trans hMN
    obtain ⟨τ', hτ'⟩ := exists_grid_point_nonvanishing hCastInj P hPc
      (fun p => p.2 (ringGenerator C (4 * g + 3)) - p.1 (ringGenerator C (4 * g + 3)))
      (fun p (j : Fin (4 * g + 3)) => p.2 (ringGenerator C j) - p.1 (ringGenerator C j)) (fun p hp => Or.inr fun hWitness => by
        obtain ⟨χ, -, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hp'
        apply (Finset.mem_erase.1 hχ').1
        apply algHom_eq_of_eq_on_gens hC
        intro j hj
        have := congrFun hWitness ⟨j, by omega⟩
        simpa [sub_eq_zero] using this)
    set tauCast : Fin (4 * g + 3) → L := fun h => ((τ' h : ℕ) : L) with hTauDef4
    set diagTau : C.ring := ⟨C.subst_computed_inputs tauCast, substComputed_mem_ring C tauCast⟩ with hZAux7
    have hDiagTauDeg : IsMonicPole (4 * g + 3) diagTau.1 := subst_isMonicPole hC (by omega) tauCast
    have hHomSumEq : ∀ ψ : C.ring →ₐ[L] L,
        ψ diagTau = ψ (ringGenerator C (4 * g + 3)) + ∑ j : Fin (4 * g + 3), ψ (ringGenerator C j) * tauCast j := by
      intro ψ
      have hSumCombEq : diagTau = ringGenerator C (4 * g + 3) + ∑ j, tauCast j • ringGenerator C j := substComputed_eq_sum C tauCast
      rw [hSumCombEq, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsep : ∀ χ ∈ Z, ∀ χ' : C.ring →ₐ[L] L, χ' diag2 = χ diag2 → χ' diagTau = χ diagTau → χ' = χ := by
      intro χ hχ χ' hy' hz'
      by_contra hne'
      have hp : (χ, χ') ∈ P := Finset.mem_biUnion.2
        ⟨χ, hχ, Finset.mem_image.2 ⟨χ', Finset.mem_erase.2 ⟨hne', hT χ χ' hy'⟩, rfl⟩⟩
      apply hτ' _ hp
      rw [hHomSumEq, hHomSumEq] at hz'
      have hs : ∑ j : Fin (4 * g + 3), (χ' (ringGenerator C j) - χ (ringGenerator C j)) * tauCast j =
          ∑ j : Fin (4 * g + 3), χ' (ringGenerator C j) * tauCast j - ∑ j : Fin (4 * g + 3), χ (ringGenerator C j) * tauCast j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      rw [hs]
      linear_combination hz'
    obtain ⟨F₂, hR₂⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) hCoprimeFourG hDiagDeg hDiagTauDeg).2.2.2 g C inferInstance hC
      diag2.2 diagTau.2
    have hW := aeval_pair_mem2 C.ring diag2.2 diagTau.2 (MvPolynomial.pderiv 1 F₂)
    have hzBound12 := hRelFourG bL tauCast F₂ yr.1 hR₂ hMonicPole
    have hzC := C.ring.add_mem hW (C.ring.mul_mem yr.2 (mem_subring C K))
    obtain ⟨F₃, hEstimate10⟩ := (hS.relation L _ _ _ _ hN (by omega) hCoprimeM hMonicPole hzBound12).2.2.2 g C inferInstance hC yr.2 hzC
    have hSumRes := hSR L g M (13 * M + 1) C yr ⟨_, hzC⟩ F₃ hC hN (by omega) hCoprimeM hMonicPole hzBound12 hEstimate10
    refine ⟨fun h => (τ h : ℕ), fun h => (τ' h : ℕ), F₃.coeff 0, fun h => (τ h).is_le, fun h => (τ' h).is_le,
      ⟨F₁, F₂, F₃, yr.1, semigroup_relation_of_pair hR₁, semigroup_relation_of_pair hR₂, rfl,
        semigroup_relation_of_pair hEstimate10, rfl⟩, ?_⟩
    intro h0
    obtain ⟨χ, hChiZero5, hChiProp⟩ := hSumRes.1.1 h0
    have hChiMemZ : χ ∈ Z := by
      rw [hZDef, Set.Finite.mem_toFinset]
      exact hChiZero5
    have hChiWZero : χ ⟨_, hW⟩ = 0 := by
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + yr * ⟨C.f K, mem_subring C K⟩ := rfl
      rw [this, map_add, map_mul, hChiZero5, zero_mul, add_zero] at hChiProp
      exact hChiProp
    have hChiWEqPderiv : χ ⟨_, hW⟩ = MvPolynomial.eval ![χ diag2, χ diagTau] (MvPolynomial.pderiv 1 F₂) :=
      algHom_aeval_pair C.ring χ diag2.2 diagTau.2 _
    rw [hChiWEqPderiv] at hChiWZero
    exact ((hSR L g _ _ C diag2 diagTau F₂ hC (by omega) (by omega) hCoprimeFourG hDiagDeg hDiagTauDeg hR₂).2 χ).2
      ⟨hsep χ hChiMemZ, hgen χ hChiMemZ⟩ hChiWZero

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
