import RationalAbc.Elimination.EliminationData
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The determinant pays one ideal factor per low-weight row

Project 11, P.M78287. Original mathematics by Alpöge–Anonymous–Claude.
Unique remainders give a basis of the quotient indexed by the exponent
box. Multiply by the marked polynomial and compute the norm in this basis.
The leading coefficient relation guarantees that the norm is nonzero
and its leading coefficient involves only the allowed variables.
A low-weight row has all entries in the extended ideal. Expanding the
determinant proves the ideal-power claim. A second pass through the same
expansion bounds the weight of its coefficients.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

-- Project 11 · P.M78287 · lines 11–12
private def boxExponent (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

-- Project 11 · P.M78287 · lines 14–15
private lemma boxExponent_apply (i : (v : φ) → Fin (a v)) (v : φ) : boxExponent a i v = i v := by
  simp [boxExponent]

-- Project 11 · P.M78287 · lines 17–18
private lemma boxExponent_injective : Function.Injective (boxExponent a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← boxExponent_apply a i v, ← boxExponent_apply a j v, h]

-- Project 11 · P.M78287 · lines 20–24
private lemma coeff_box_sum [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (boxExponent a i) (c i)).coeff (boxExponent a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (boxExponent_injective a).eq_iff]
  simp

-- Project 11 · P.M78287 · lines 26–32
private lemma coeff_box_sum_outside [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (boxExponent a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [boxExponent_apply]; exact (i v).isLt) hm

-- Project 11 · P.M78287 · lines 34–41
private lemma box_sum_eq_self [DecidableEq φ] {R : MvPolynomial φ B} (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (boxExponent a i) (R.coeff (boxExponent a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = boxExponent a fun v => ⟨m v, hm v⟩ := by ext v; rw [boxExponent_apply]
    rw [this, coeff_box_sum]
  · rw [coeff_box_sum_outside a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

-- Project 11 · P.M78287 · lines 45–47
private def HasUniqueRemainders : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

-- Project 11 · P.M78287 · lines 49–55
private lemma combine_box_monomials [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (boxExponent a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (boxExponent a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Ideal.Quotient.mk (Ideal.span (Set.range G)) (c i • monomial (boxExponent a i) (1 : B)) = _; rw [smul_eq_C_mul, C_mul_monomial, mul_one]

-- Project 11 · P.M78287 · lines 57–74
private def boxEquiv [DecidableEq φ] (hG : HasUniqueRemainders a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (boxExponent a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [combine_box_monomials, Ideal.Quotient.eq_zero_iff_mem] at hc
      have hinside : ∀ β ∈ (∑ i, monomial (boxExponent a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (coeff_box_sum_outside a c h)
      have hP : ∑ i, monomial (boxExponent a i) (c i) = 0 :=
        (hG _).unique ⟨hinside, by rw [sub_self]; exact zero_mem _⟩ ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← coeff_box_sum a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, hcongr⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (boxExponent a i), by
        rw [combine_box_monomials, box_sum_eq_self a hR]; exact (Ideal.Quotient.eq.mpr hcongr).symm⟩

-- Project 11 · P.M78287 · lines 76–78
private lemma boxEquiv_apply [DecidableEq φ] (hG : HasUniqueRemainders a G) (c : ((v : φ) → Fin (a v)) → B) :
    boxEquiv a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (boxExponent a i) (c i)) :=
  combine_box_monomials a G c

-- Project 11 · P.M78287 · lines 80–82
private def boxBasis [DecidableEq φ] (hG : HasUniqueRemainders a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (boxEquiv a G hG).symm

-- Project 11 · P.M78287 · lines 84–89
private lemma boxBasis_apply [DecidableEq φ] (hG : HasUniqueRemainders a G) (i : (v : φ) → Fin (a v)) :
    boxBasis a G hG i = Ideal.Quotient.mk _ (monomial (boxExponent a i) (1 : B)) := by
  simp only [boxBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [boxEquiv_apply]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp), Pi.single_eq_same]

-- Project 11 · P.M78287 · lines 91–98
private lemma boxBasis_repr [DecidableEq φ] (hG : HasUniqueRemainders a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (hcongr : F - R ∈ Ideal.span (Set.range G)) (i : (v : φ) → Fin (a v)) :
    (boxBasis a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i = R.coeff (boxExponent a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      boxEquiv a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (boxExponent a i)) := by
    rw [boxEquiv_apply, box_sum_eq_self a hR]
    exact Ideal.Quotient.eq.mpr hcongr
  rw [boxBasis, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

-- Project 11 · P.M78287 · lines 106–107
private def EntryBound (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

-- Project 11 · P.M78287 · lines 109–111
private lemma EntryBound.zero (c y : ℕ) : EntryBound w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

-- Project 11 · P.M78287 · lines 113–116
private lemma EntryBound.one : EntryBound w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

-- Project 11 · P.M78287 · lines 120–126
private lemma EntryBound.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)} (hP : EntryBound w c y P)
    (hQ : EntryBound w c y Q) : EntryBound w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

-- Project 11 · P.M78287 · lines 128–138
private lemma EntryBound.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : EntryBound w c₁ y₁ P) (hQ : EntryBound w c₂ y₂ Q) : EntryBound w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

-- Project 11 · P.M78287 · lines 140–144
private lemma EntryBound.sign_smul {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : EntryBound w c y P) : EntryBound w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

-- Project 11 · P.M78287 · lines 146–153
private lemma EntryBound.sum {ι : Type} (s : Finset ι) {c y : ℕ} {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, EntryBound w c y (P j)) : EntryBound w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact EntryBound.zero w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

-- Project 11 · P.M78287 · lines 155–163
private lemma EntryBound.prod {ι : Type} (s : Finset ι) {c y : ι → ℕ} {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, EntryBound w (c j) (y j) (P j)) :
    EntryBound w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EntryBound.one w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

-- Project 11 · P.M78287 · lines 171–173
private lemma parameterShift_coeff (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (parameterShift τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [parameterShift, coeff_C_mul, coeff_map, mul_comm]

-- Project 11 · P.M78287 · lines 175–181
private lemma support_parameterShift_coeff {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((parameterShift τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [parameterShift_coeff, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift
set_option maxHeartbeats 1600000 in
-- Project 11 · P.M78287 · lines 185–335
theorem determinant_ideal_power : DeterminantReduction := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ hcoeffIdeal
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, hMsupp, hrel⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + parameterShift τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((parameterShift τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.weightBound Q hQ) β m (support_parameterShift_coeff hm)
  have hbox : BoxGenerators (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have hne : (parameterShift τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((parameterShift τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact hne (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have hGweight : ∀ v, NestedWeightBound w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : HasUniqueRemainders a G := hU φ _ (w ∘ f) a g G hbox
  let g₀ := parameterShift τ f₀
  have hcolumn : ∀ i : (v : φ) → Fin (a v), NestedWeightBound w (w ∘ f) (g₀ * monomial (boxExponent a i) 1)
      (γ + weight (w ∘ f) (boxExponent a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - boxExponent a i) + weight (w ∘ f) (boxExponent a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R hRbox hRcongr hRwt using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (boxExponent a i) 1) hbox hGweight (hcolumn i)
  -- Multiplication by the marked polynomial has one column per box monomial.
  let N := Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (boxBasis a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (boxExponent a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, boxBasis_apply, ← map_mul, boxBasis_repr a G hG (hRbox i) (hRcongr i)]
  have hdet : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (boxExponent a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (boxBasis a G hG), Matrix.det_apply, hentry]
  -- The norm divides a power of M. This controls its leading coefficient.
  obtain ⟨q, z, hz, hfactor⟩ := Ideal.mem_span_insert.mp hrel
  have hnorm : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (boxBasis a G hG), ← map_mul]
    congr 1
    change Ideal.Quotient.mk (Ideal.span (Set.range G)) (C M) = _
    have hz' : Ideal.Quotient.mk (Ideal.span (Set.range G)) z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [hfactor, map_add, map_mul, hz', add_zero]
  have hlcMul : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, hnorm, Polynomial.leadingCoeff_mul]
  have hne : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have hNlc : N.leadingCoeff ≠ 0 := fun h0 => hne (by rw [hlcMul, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ hne (Subalgebra.pow_mem _ hMsupp _) (Dvd.intro_left _ hlcMul.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have hshift : ∀ Q ∈ U, parameterShift τ Q ∈ I := fun Q hQ β hβ => by
    rw [parameterShift_coeff]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (hcoeffIdeal Q hQ β hβ))
  have hGI : ∀ v, G v ∈ I := fun v β hβ => by
    have hne : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [hne, ite_false, zero_add]
    exact hshift _ (hh v) β hβ
  have hspan : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hGI v)
  have hrows : ∀ i' i, weight (w ∘ f) (boxExponent a i') ≤ δ → (R i).coeff (boxExponent a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (boxExponent a i) 1 ∈ I := I.mul_mem_right _ (hshift f₀ hf₀)
    have cancel {A : Type} [CommRing A] (J : Ideal A) (x y : A)
        (hx : x ∈ J) (hxy : x - y ∈ J) : y ∈ J := by
      simpa only [sub_sub_cancel] using J.sub_mem hx hxy
    have h₂ := cancel (A := MvPolynomial φ (Polynomial (MvPolynomial σ K))) I
      (g₀ * monomial (boxExponent a i) 1) (R i) h₁ (hspan (hRcongr i))
    exact h₂ _ hi'
  -- Each determinant term uses each low-weight row exactly once.
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (boxExponent a i) ≤ δ
  have hNpow : N ∈ J' ^ L.card := by
    rw [hdet]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => weight (w ∘ f) (boxExponent a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (boxExponent a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    have hprod := Ideal.prod_mem_prod (R := Polynomial (MvPolynomial σ K))
      (s := Finset.univ.filter fun i => weight (w ∘ f) (boxExponent a (π i)) ≤ δ)
      (I := fun _ => J') (x := fun i => (R i).coeff (boxExponent a (π i)))
      (fun i hi => hrows _ _ (Finset.mem_filter.mp hi).2)
    rw [Finset.prod_const, hc] at hprod
    exact hprod
  have hlcPow : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact hNpow
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (boxExponent_injective a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (boxExponent a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [boxExponent_apply]
        rwa [this]
      · ext v; rw [boxExponent_apply]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  -- Row and column weights cancel after summing over a permutation.
  have hNweight : EntryBound w (∑ i, weight (w ∘ f) (boxExponent a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (boxExponent a i)) N := by
    rw [hdet]
    refine EntryBound.sum _ fun π _ => EntryBound.sign_smul _ ?_
    have := EntryBound.prod Finset.univ (c := fun i => weight (w ∘ f) (boxExponent a (π i)))
      (y := fun i => γ + weight (w ∘ f) (boxExponent a i)) fun i _ => fun j m hm => hRwt i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (boxExponent a i)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, hNlc, hRS, by rw [hρ]; exact hlcPow, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (hNweight N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end RationalAbcReading.Elimination
