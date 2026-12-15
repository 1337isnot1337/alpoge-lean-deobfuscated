/- Reading edition
Shows that exactness of a graded polynomial complex yields exactness for supported
homogeneous Laurent vectors, by multiplying by monomials to clear negative exponents and
pulling back to polynomials.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial GradedFreeComplex

variable {ι B : Type*} [CommRing B]

private theorem toIntExponent_injective : Function.Injective (expToInt ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [expToInt] using congrFun h i

private theorem toLaurent_injective : Function.Injective (toLaurent2 ι B) :=
  AddMonoidAlgebra.mapDomain_injective toIntExponent_injective

private theorem coeff_toLaurent (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (toLaurent2 ι B p).coeff (expToInt ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective toIntExponent_injective _ _

private theorem nonneg_of_mem_toLaurent_support {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (toLaurent2 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

private theorem exists_polynomial_of_nonneg_exponents [Finite ι] (f : LaurentRing ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, toLaurent2 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ toIntExponent_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [expToInt, hf a ha i]

private theorem mem_degreeSubmodule_of_laurentHomogeneous [Fintype ι] {p : MvPolynomial ι B} {k : ℤ}
    (h : hasTotalDegree k (toLaurent2 ι B p)) :
    p ∈ (if 0 ≤ k then homogeneousSubmodule ι B k.toNat else ⊥) := by
  have hsum : ∀ d : ι →₀ ℕ, p.coeff d ≠ 0 → ((Finsupp.degree d : ℕ) : ℤ) = k := fun d hd => by
    rw [← h _ (by rwa [Finsupp.mem_support_iff, coeff_toLaurent]), Finsupp.degree_eq_sum]
    simp [expToInt]
  split_ifs with hk
  · rw [mem_homogeneousSubmodule]
    intro d hd
    change Finsupp.weight (fun _ => 1) d = _
    rw [← Finsupp.degree_eq_weight_one]
    have := hsum d hd
    omega
  · rw [Submodule.mem_bot]
    ext d
    by_contra hd
    have := hsum d hd
    omega

private theorem mem_support_of_single_mul {b a : ι → ℤ} {f : LaurentRing ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem supported_exactness_of_polynomial : SupportedExactness := by
  classical
  intro ι B _ _ C j d₀ hex J hBound m w hwProp hhom hw
  set N₁ : ℕ := (Finset.univ.biUnion fun l => (w l).coeff.support).sup fun a =>
    Finset.univ.sup fun i => (-a i).toNat
  have hN₁ : ∀ l, ∀ a ∈ (w l).coeff.support, ∀ i, -a i ≤ N₁ := fun l a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i => (-a i).toNat) ≤ N₁ :=
      Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat)
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, ha⟩)
    omega
  set N : ℕ := N₁ + (d₀ - m).toNat
  set b : ι → ℤ := fun i => if i ∈ J then (N : ℤ) else 0
  set x : LaurentRing ι B := AddMonoidAlgebra.single b 1
  have hSumB : ∑ i, b i = N * J.card := by
    simp [b, Finset.sum_ite_mem, mul_comm]
  set d : ℤ := m + N * J.card
  have hCoeffNonneg : ∀ l, ∀ a ∈ (x * w l).coeff.support, ∀ i, 0 ≤ a i := fun l a ha i => by
    have ha' := mem_support_of_single_mul ha
    by_cases hi : i ∈ J
    · have := hN₁ l _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, b, hi, ite_true] at this
      omega
    · have := hwProp l _ ha' i hi
      simpa [b, hi] using this
  have hShifted : ∀ l, hasTotalDegree (d - C.twist (j + 1) l) (x * w l) := fun l a ha => by
    have := hhom l _ (mem_support_of_single_mul ha)
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      hSumB, GradedFreeComplex.degreeShift] at this
    omega
  choose p hp using fun l => exists_polynomial_of_nonneg_exponents (x * w l) (hCoeffNonneg l)
  have hpx : toLaurent2 ι B ∘ p = x • w := funext fun l => hp l
  have hpd : d₀ ≤ d := by
    have : 1 ≤ J.card := Finset.card_pos.2 hBound
    have : (N : ℤ) ≤ N * J.card := le_mul_of_one_le_right (by positivity) (by exact_mod_cast this)
    omega
  have hpMem : p ∈ C.gradedPiece (j + 1) d := Submodule.mem_pi.2 fun l _ => by
    exact mem_degreeSubmodule_of_laurentHomogeneous (by rw [hp l]; exact hShifted l)
  have hDiffZero : (C.diff j).mulVec p = 0 := funext fun k => toLaurent_injective <| by
    rw [RingHom.map_mulVec, hpx, Matrix.mulVec_smul, hw, smul_zero]
    simp
  obtain ⟨u₀, hu0⟩ := hex d hpd p hpMem hDiffZero
  refine ⟨AddMonoidAlgebra.single (-b) (1 : B) • (toLaurent2 ι B ∘ u₀), fun l a ha i hi => ?_, ?_⟩
  · have := nonneg_of_mem_toLaurent_support (mem_support_of_single_mul ha) i
    simpa [b, hi] using this
  · have hDiffMap : ((C.diff (j + 1)).map (toLaurent2 ι B)).mulVec (toLaurent2 ι B ∘ u₀) =
        toLaurent2 ι B ∘ p := funext fun k => by rw [← RingHom.map_mulVec, hu0]; rfl
    rw [Matrix.mulVec_smul, hDiffMap, hpx, smul_smul, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_smul]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
