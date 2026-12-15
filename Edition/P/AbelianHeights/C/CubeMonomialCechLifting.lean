/- Reading edition
Develops monomials constant on a coordinate subset, their products and interaction with
polynomial embedding, support and degree. These are used to prove that a graded resolution
yields the twisted Čech lifting property on the quotient ring.
-/

module
public import P.AbelianHeights.T.TwistedCechLiftStatements

@[expose] public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial GradedFreeComplex

variable {ι B : Type*} [CommRing B]

private def cubeMonomial [DecidableEq ι] (J : Finset ι) (z : ℤ) : LaurentRing ι B :=
  AddMonoidAlgebra.single (fun i => if i ∈ J then z else 0) 1

private theorem cubeMonomial_mul [DecidableEq ι] (J : Finset ι) (a b : ℤ) :
    (cubeMonomial J a : LaurentRing ι B) * cubeMonomial J b = cubeMonomial J (a + b) := by
  rw [cubeMonomial, cubeMonomial, AddMonoidAlgebra.single_mul_single, mul_one, cubeMonomial]
  congr 1
  funext i
  split_ifs <;> simp_all

private theorem cubeMonomial_zero [DecidableEq ι] (J : Finset ι) :
    (cubeMonomial J 0 : LaurentRing ι B) = 1 := by
  rw [cubeMonomial, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  simp

private theorem cubeMonomial_empty [DecidableEq ι] (z : ℤ) :
    (cubeMonomial ∅ z : LaurentRing ι B) = 1 := by
  rw [cubeMonomial, AddMonoidAlgebra.one_def]
  congr 1

private theorem cubeMonomial_neg_mul_cancel [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (g : LaurentRing ι B) : cubeMonomial J (-z) * (cubeMonomial J z * g) = g := by
  rw [← mul_assoc, cubeMonomial_mul, neg_add_cancel, cubeMonomial_zero, one_mul]

private theorem cubeMonomial_split [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J)
    (z : ℤ) : (cubeMonomial J z : LaurentRing ι B) = cubeMonomial {j} z * cubeMonomial (J.erase j) z := by
  rw [cubeMonomial, cubeMonomial, cubeMonomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [h]

private theorem toLaurent_X_pow [DecidableEq ι] (i : ι) (n : ℕ) :
    toLaurent2 ι B (X i ^ n) = cubeMonomial {i} n := by
  rw [map_pow, cubeMonomial]
  simp only [toLaurent2, X, AddMonoidAlgebra.mapDomainRingHom_apply]
  erw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow]
  congr 1
  · funext k
    by_cases h : k = i <;> simp [expToInt, h]
  · simp

private theorem toLaurent_prod_X_pow [DecidableEq ι] (J : Finset ι) (n : ℕ) :
    toLaurent2 ι B (∏ i ∈ J, X i ^ n) = cubeMonomial J n := by
  induction J using Finset.induction_on with
  | empty => simp [cubeMonomial_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, toLaurent_X_pow,
      cubeMonomial_split (Finset.mem_insert_self a s), Finset.erase_insert ha]

private theorem toIntExponent_injective : Function.Injective (expToInt ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [expToInt] using congrFun h i

private theorem toLaurent_injective : Function.Injective (toLaurent2 ι B) :=
  AddMonoidAlgebra.mapDomain_injective toIntExponent_injective

private theorem coeff_toLaurent (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (toLaurent2 ι B p).coeff (expToInt ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective toIntExponent_injective _ _

private theorem exists_mem_support_of_mem_toLaurent_support {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (toLaurent2 ι B p).coeff.support) :
    ∃ d ∈ p.support, expToInt ι d = a := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support ha)

private theorem exists_polynomial_of_nonneg_exponents [Finite ι] (f : LaurentRing ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, toLaurent2 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ toIntExponent_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [expToInt, hf a ha i]

private theorem mem_support_of_single_mul {b a : ι → ℤ} {f : LaurentRing ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

private theorem supported_cubeMonomial_mul [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (p : MvPolynomial ι B) : NonnegExponentsOutside J (cubeMonomial J z * toLaurent2 ι B p) := fun a ha i hi => by
  obtain ⟨d, -, hd⟩ := exists_mem_support_of_mem_toLaurent_support (mem_support_of_single_mul ha)
  have := congrFun hd i
  simp only [expToInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, hi,
    ↓reduceIte, neg_zero, zero_add] at this
  omega

private theorem hasTotalDegree_cubeMonomial_mul [Fintype ι] [DecidableEq ι] {d : ℤ}
    {g : LaurentRing ι B} (hg : hasTotalDegree d g) (J : Finset ι) (z : ℤ) :
    hasTotalDegree (d + z * J.card) (cubeMonomial J z * g) := fun a ha => by
  have := hg _ (mem_support_of_single_mul ha)
  have hs : ∑ i, (if i ∈ J then z else 0) = z * J.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
  linarith

private theorem hasTotalDegree_toLaurent_of_homogeneous [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) : hasTotalDegree n (toLaurent2 ι B p) := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := exists_mem_support_of_mem_toLaurent_support ha
  have h := hp (Finsupp.mem_support_iff.1 hd)
  change Finsupp.weight (fun _ => 1) d = n at h
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
  simp only [expToInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast h

private theorem mem_homogeneous_of_hasTotalDegree [Fintype ι] {p : MvPolynomial ι B}
    {n : ℕ} (h : hasTotalDegree n (toLaurent2 ι B p)) : p ∈ homogeneousSubmodule ι B n := by
  rw [mem_homogeneousSubmodule]
  intro d hd
  have h' := h _ (by rwa [Finsupp.mem_support_iff, coeff_toLaurent])
  change Finsupp.weight (fun _ => 1) d = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [expToInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  exact_mod_cast h'

private theorem exists_toLaurent_cubeMonomial_mul [Finite ι] [DecidableEq ι] {K : Finset ι}
    {g : LaurentRing ι B} (hg : NonnegExponentsOutside K g) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ r, toLaurent2 ι B r = cubeMonomial K n * g := by
  have := Fintype.ofFinite ι
  refine ⟨g.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat,
    fun n hn => exists_polynomial_of_nonneg_exponents _ fun a ha i => ?_⟩
  have ha' := mem_support_of_single_mul ha
  have h1 := (Finset.le_sup
    (f := fun i => (-(-(fun i => if i ∈ K then (n : ℤ) else 0) + a) i).toNat)
    (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha')
  by_cases hi : i ∈ K
  · simp only [Pi.add_apply, Pi.neg_apply, hi, ↓reduceIte] at h1
    omega
  · have := hg _ ha' i hi
    simpa [hi] using this

private theorem le_sum_sum {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℕ) (a : α) (b : β) :
    F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private theorem opProduct_pow_quotient [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (I : Finset ι)
    (n : ℕ) (v : MvPolynomial ι B ⧸ 𝔞) :
    (opProduct (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) I ^ n) v =
      Ideal.Quotient.mk 𝔞 (∏ i ∈ I, X i ^ n) * v := by
  have hlist : ∀ l : List ι,
      (l.map fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (l.map X).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one]; rfl
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  have hProdEq : ((I.sort (· ≤ ·)).map X).prod = ∏ i ∈ I, (X i : MvPolynomial ι B) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe]
  rw [opProduct, hlist, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, hProdEq,
    Finset.prod_pow]

private theorem twistedCechDiff_quotient [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (N : ℕ)
    (r : Finset ι → MvPolynomial ι B) (J : Finset ι) :
    twistedCechDiff (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N
        (fun K => Ideal.Quotient.mk 𝔞 (r K)) J =
      Ideal.Quotient.mk 𝔞
        (∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * r (J.erase j))) := by
  simp [twistedCechDiff, LinearMap.pow_mulLeft, map_sum]

private theorem cubeMonomial_mul_cechDiff [LinearOrder ι] (g : Finset ι → LaurentRing ι B)
    (J : Finset ι) (z : ℤ) :
    cubeMonomial J z * cechDiff g J = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
      (cubeMonomial {j} z * (cubeMonomial (J.erase j) z * g (J.erase j))) := by
  rw [cechDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, cubeMonomial_split hj, mul_assoc]

theorem cech_lift_from_resolution : CechLiftFromResolution.{u} := by
  intro ι B _ _ _ C 𝔞 hrank hBasis hpres q m hex N c hc hcSpec
  set L := toLaurent2 ι B
  set k₀ : Fin (C.rank 0) := ⟨0, by omega⟩
  have hlift : ∀ I : Finset ι, ∃ p : MvPolynomial ι B, p ∈ homogeneousSubmodule ι B (m + q * N) ∧
      (I.card = q → Ideal.Quotient.mk 𝔞 p = c I) ∧ (I.card ≠ q → p = 0) := by
    intro I
    by_cases hI : I.card = q
    · obtain ⟨⟨p, hp⟩, hpc⟩ := LinearMap.mem_range.1 (hc I hI)
      exact ⟨p, hp, fun _ => hpc, fun h => (h hI).elim⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hI h).elim, fun _ => rfl⟩
  choose P hHomogeneous4 hPc hP0 using hlift
  set g : Finset ι → MvPolynomial ι B := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * P (J.erase j))
  have hg0 : ∀ J : Finset ι, J.card ≠ q + 1 → g J = 0 := fun J hIndexJ =>
    Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [hP0 _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, smul_zero]
  have hExistsBound2 : ∀ J : Finset ι, ∃ (M : ℕ) (U : Fin (C.rank 1) → MvPolynomial ι B),
      (J.card ≠ q + 1 → U = 0) ∧ (C.diff 0).mulVec U = fun _ => (∏ i ∈ J, X i ^ M) * g J := by
    intro J
    by_cases hIndexJ : J.card = q + 1
    · obtain ⟨M, hM⟩ := hcSpec J hIndexJ
      have hk : twistedCechDiff (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N c J =
          Ideal.Quotient.mk 𝔞 (g J) := by
        rw [← twistedCechDiff_quotient]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        rw [hPc _ (by rw [Finset.card_erase_of_mem hj, hIndexJ]; rfl)]
      have hmem : (∏ i ∈ J, X i ^ M) * g J ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← opProduct_pow_quotient, ← hk, hM]
      obtain ⟨U, hU⟩ := (hpres fun _ => (∏ i ∈ J, X i ^ M) * g J).2 fun _ => hmem
      exact ⟨M, U, fun h => (h hIndexJ).elim, hU⟩
    · exact ⟨0, 0, fun _ => rfl, by rw [Matrix.mulVec_zero, hg0 J hIndexJ, mul_zero]; rfl⟩
  choose M U hUSpec21 hU using hExistsBound2
  set c' : Finset ι → Fin (C.rank 0) → LaurentRing ι B := fun I _ => cubeMonomial I (-N) * L (P I)
  set e : Finset ι → Fin (C.rank 1) → LaurentRing ι B :=
    fun J => (cubeMonomial J (-(N + M J : ℤ)) : LaurentRing ι B) • (L ∘ U J)
  have hc' : IsCochainSupported q c' :=
    ⟨fun I hI => by_contra fun h => hI (funext fun _ => by simp [c', hP0 I h]),
      fun I _ => supported_cubeMonomial_mul _ _ _⟩
  have hAdmissible16 : isCochainHomogeneous (C.degreeShift 0 m) c' := fun I k => by
    by_cases hI : I.card = q
    · have := hasTotalDegree_cubeMonomial_mul
        (hasTotalDegree_toLaurent_of_homogeneous ((mem_homogeneousSubmodule _ _).1 (hHomogeneous4 I))) I (-N)
      convert this using 1
      simp [GradedFreeComplex.degreeShift, hBasis, hI]
      ring
    · simp [c', hP0 I hI, hasTotalDegree]
  have he : IsCochainSupported (q + 1) e :=
    ⟨fun J hIndexJ => by_contra fun h => hIndexJ (funext fun l => by simp [e, hUSpec21 J h]),
      fun J l => show NonnegExponentsOutside J (cubeMonomial J _ * L (U J l)) from supported_cubeMonomial_mul _ _ _⟩
  have hLComp : ∀ J, cubeMonomial J N * cechDiff (fun I => cubeMonomial I (-N) * L (P I)) J = L (g J) := by
    intro J
    rw [cubeMonomial_mul_cechDiff]
    simp only [g, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toLaurent_X_pow, ← mul_assoc (cubeMonomial (J.erase j) _), cubeMonomial_mul,
      add_neg_cancel, cubeMonomial_zero, one_mul]
  have hcd : cechDiff c' = C.resolutionDiff 0 e := by
    funext J k
    have h1 : cechDiff c' J k = cechDiff (fun I => cubeMonomial I (-N) * L (P I)) J := by
      simp [cechDiff, c', Finset.sum_apply]
    rw [h1, ← cubeMonomial_neg_mul_cancel J N (cechDiff _ J), hLComp, resolutionDiff, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hU, map_mul, toLaurent_prod_X_pow,
      ← mul_assoc, cubeMonomial_mul]
    congr 3
    ring
  obtain ⟨b', f, hb', hFBound8, hf, -, hcf⟩ := hex c' e hc' hAdmissible16 he hcd
  choose degreeBound27 hDegreeSpec3 using fun K l => exists_toLaurent_cubeMonomial_mul (hb'.hLift38 K l)
  choose Nf hfDegreeSpec using fun K l => exists_toLaurent_cubeMonomial_mul (hf.hLift38 K l)
  set N' := ∑ K, ∑ l, degreeBound27 K l + ∑ K, ∑ l, Nf K l
  choose r hr using fun K l => hDegreeSpec3 K l (N + N') (by have := le_sum_sum degreeBound27 K l; omega)
  choose s hs using fun K l => hfDegreeSpec K l (N + N') (by have := le_sum_sum Nf K l; omega)
  refine ⟨N', fun K => Ideal.Quotient.mk 𝔞 (r K k₀), fun K _ => ?_, fun I hI => ?_⟩
  · refine LinearMap.mem_range.2 ⟨⟨r K k₀, mem_homogeneous_of_hasTotalDegree ?_⟩, rfl⟩
    rw [hr]
    convert hasTotalDegree_cubeMonomial_mul (hFBound8 K k₀) K (N + N' : ℕ) using 1
    simp [GradedFreeComplex.degreeShift, hBasis]
    ring
  ·
    have key : L ((∏ i ∈ I, X i ^ N') * P I) = L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (X j ^ (N + N') * r (I.erase j) k₀) + (C.diff 0).mulVec (s I) k₀) := by
      have h := congrArg (cubeMonomial I (N + N' : ℕ) * ·) (congrFun (congrFun hcf I) k₀)
      simp only [Pi.add_apply, mul_add] at h
      have hMonomialEq : cubeMonomial I (N + N' : ℕ) * c' I k₀ = L ((∏ i ∈ I, X i ^ N') * P I) := by
        rw [map_mul, toLaurent_prod_X_pow, ← mul_assoc, cubeMonomial_mul]
        congr 2
        push_cast
        ring
      have hCoeffEq10 : cubeMonomial I (N + N' : ℕ) * cechDiff b' I k₀ =
          L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
            (X j ^ (N + N') * r (I.erase j) k₀)) := by
        have : cechDiff b' I k₀ = cechDiff (fun K => b' K k₀) I := by
          simp [cechDiff, Finset.sum_apply]
        rw [this, cubeMonomial_mul_cechDiff, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_mul, toLaurent_X_pow, hr]
      have hfI : cubeMonomial I (N + N' : ℕ) * C.resolutionDiff 0 f I k₀ =
          L ((C.diff 0).mulVec (s I) k₀) := by
        have : (cubeMonomial I (N + N' : ℕ) : LaurentRing ι B) • f I = L ∘ s I :=
          funext fun l => (hs I l).symm
        rw [resolutionDiff, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, this,
          ← RingHom.map_mulVec]
      rw [map_add, ← hMonomialEq, ← hCoeffEq10, ← hfI, h]
    have hKeyApplied := toLaurent_injective key
    rw [opProduct_pow_quotient, ← hPc I hI, ← map_mul, twistedCechDiff_quotient, hKeyApplied, map_add, add_eq_left.2]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hpres _).1 ⟨s I, rfl⟩ k₀

end ArithmeticCore.AbelianHeights2.AlgebraicTools
