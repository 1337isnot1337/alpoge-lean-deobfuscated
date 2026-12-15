/- Reading edition
Builds Čech terms as quotients of supported homogeneous cochains by boundaries, proves
they form an exact flat complex under lifting hypotheses, and identifies the degree-zero
term with the graded cokernel of the first resolution map.
-/

module
public import P.AbelianHeights.S.SupportedCokernelStatements
public import P.AbelianHeights.C.CechDifferentialSquareZero
public import P.AbelianHeights.C.CechDifferentialBounds
public import P.AbelianHeights.C.ComplexDifferentialCompatibility
public import Mathlib.Algebra.DirectSum.Module

public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial GradedFreeComplex

variable {ι B : Type u} [CommRing B]

private lemma exists_mem_support_of_toLaurent {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (toLaurent2 ι B p).coeff.support) : ∃ e ∈ p.support, expToInt ι e = a := by
  classical
  simpa [toLaurent2] using Finsupp.mapDomain_support ha

private lemma supported_toLaurent (J : Finset ι) (p : MvPolynomial ι B) :
    NonnegExponentsOutside J (toLaurent2 ι B p) := by
  intro a ha i _
  obtain ⟨e, -, rfl⟩ := exists_mem_support_of_toLaurent ha
  simp [expToInt]

private lemma supported_zero2 (J : Finset ι) : NonnegExponentsOutside J (0 : LaurentRing ι B) := by
  intro a ha
  simp at ha

private lemma hasTotalDegree_zero [Fintype ι] (d : ℤ) :
    hasTotalDegree d (0 : LaurentRing ι B) := by
  intro a ha
  simp at ha

private lemma expToInt_injective : Function.Injective (expToInt ι) := by
  intro e e' h
  ext i
  simpa [expToInt] using congrFun h i

private lemma toLaurent_injective : Function.Injective (toLaurent2 ι B) :=
  AddMonoidAlgebra.mapDomain_injective expToInt_injective

private lemma exists_toLaurent_of_supported_empty [Finite ι] {g : LaurentRing ι B} (hg : NonnegExponentsOutside ∅ g) :
    ∃ p, toLaurent2 ι B p = g := by
  refine ⟨AddMonoidAlgebra.comapDomain _ expToInt_injective g,
    AddMonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro a ha
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [expToInt, hg a ha i (Finset.notMem_empty i)]

private lemma hasTotalDegree_toLaurent_iff [Fintype ι] (p : MvPolynomial ι B) (d : ℤ) :
    hasTotalDegree d (toLaurent2 ι B p) ↔
      p ∈ if 0 ≤ d then homogeneousSubmodule ι B d.toNat else ⊥ := by
  classical
  have hsupp : (toLaurent2 ι B p).coeff.support = p.support.image (expToInt ι) :=
    Finsupp.mapDomain_support_of_injective expToInt_injective _
  have hsum (e : ι →₀ ℕ) : ∑ i, expToInt ι e i = (e.degree : ℤ) := by
    simp [expToInt, Finsupp.degree_eq_sum]
  have hDegWeight (e : ι →₀ ℕ) : e.degree = Finsupp.weight 1 e := by
    rw [Finsupp.degree_eq_weight_one]
    rfl
  simp only [hasTotalDegree, hsupp, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hsum]
  split_ifs with hd
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h e (mem_support_iff.2 he)
      rw [← hDegWeight]
      omega
    · have := h (mem_support_iff.1 he)
      rw [← hDegWeight] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h e he => ?_⟩
    · by_contra hp
      obtain ⟨e, he⟩ := support_nonempty.2 hp
      have := h e he
      omega
    · simp [h] at he

private def toLaurentPi (κ : Type*) : (κ → MvPolynomial ι B) →ₗ[B] κ → LaurentRing ι B :=
  LinearMap.pi fun l =>
    AddMonoidAlgebra.mapDomainLinearMap B B (expToInt ι) ∘ₗ LinearMap.proj l

private lemma toLaurentPi_apply {κ : Type*} (v : κ → MvPolynomial ι B) :
    toLaurentPi κ v = fun l => toLaurent2 ι B (v l) :=
  rfl

private lemma cochain_eq_zero_of_card_ne {κ : Type*} {n : ℕ} {c : Finset ι → κ → LaurentRing ι B}
    (hc : IsCochainSupported n c) {J : Finset ι} (hIndexJ : J.card ≠ n) : c J = 0 :=
  by_contra fun h => hIndexJ (hc.card_eq J h)

private lemma cochain_eq_zero_of_card_lt [Fintype ι] {κ : Type*} {n : ℕ}
    {c : Finset ι → κ → LaurentRing ι B} (hc : IsCochainSupported n c) (hn : Fintype.card ι < n) :
    c = 0 :=
  funext fun J => cochain_eq_zero_of_card_ne hc fun h => by
    have := Finset.card_le_univ J
    omega

private def cechDiffLinear [LinearOrder ι] (M : Type*) [AddCommGroup M] [Module B M] :
    (Finset ι → M) →ₗ[B] Finset ι → M where
  toFun := cechDiff
  map_add' c c' := by
    ext J
    simp [cechDiff, Finset.sum_add_distrib]
  map_smul' b c := by
    ext J
    simp [cechDiff, Finset.smul_sum, smul_comm b]

private lemma cechDiff_single_empty [LinearOrder ι] {M : Type*} [AddCommGroup M] (w : M)
    (J : Finset ι) : cechDiff (Pi.single ∅ w) J = if J.card = 1 then w else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp [cechDiff, Finset.filter_singleton]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro he
    have h₁ := Finset.card_erase_of_mem hj
    have h₂ := Finset.card_pos.2 ⟨j, hj⟩
    rw [he, Finset.card_empty] at h₁
    omega

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

private def resolutionDiffZero : (Finset ι → Fin (C.rank 1) → LaurentRing ι B) →ₗ[B]
    Finset ι → Fin (C.rank 0) → LaurentRing ι B :=
  LinearMap.pi fun J =>
    ((Matrix.mulVecLin ((C.diff 0).map (toLaurent2 ι B))).restrictScalars B) ∘ₗ LinearMap.proj J

private lemma resolutionDiffZero_apply (e : Finset ι → Fin (C.rank 1) → LaurentRing ι B) :
    C.resolutionDiffZero e = C.resolutionDiff 0 e :=
  rfl

variable [Fintype ι]

private lemma mem_localPiece_iff {j : ℕ} {J : Finset ι} {d : ℤ}
    {v : Fin (C.rank j) → LaurentRing ι B} :
    v ∈ C.supportedGradedPiece j J d ↔ ∀ l, NonnegExponentsOutside J (v l) ∧ hasTotalDegree (d - C.twist j l) (v l) :=
  Iff.rfl

private def cochainSubmodule (j n : ℕ) (m : ℤ) :
    Submodule B (Finset ι → Fin (C.rank j) → LaurentRing ι B) :=
  Submodule.pi Set.univ fun J => if J.card = n then C.supportedGradedPiece j J m else ⊥

variable {C} in
private lemma mem_cochainSubmodule_iff {j n : ℕ} {m : ℤ}
    {c : Finset ι → Fin (C.rank j) → LaurentRing ι B} :
    c ∈ C.cochainSubmodule j n m ↔ IsCochainSupported n c ∧ isCochainHomogeneous (C.degreeShift j m) c := by
  simp only [cochainSubmodule, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨⟨fun J hIndexJ => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;> have hc := h J <;>
      split_ifs at hc with hn
    · exact hn
    · exact absurd ((Submodule.mem_bot B).1 hc) hIndexJ
    · exact (C.mem_localPiece_iff.1 hc l).1
    · simpa [(Submodule.mem_bot B).1 hc] using supported_zero2 J
    · exact (C.mem_localPiece_iff.1 hc l).2
    · simpa [(Submodule.mem_bot B).1 hc] using hasTotalDegree_zero _
  · rintro ⟨hc, hh⟩ J
    split_ifs with hn
    · exact fun l => ⟨hc.hLift38 J l, hh J l⟩
    · exact (Submodule.mem_bot B).2 (cochain_eq_zero_of_card_ne hc hn)

private def boundarySubmodule (n : ℕ) (m : ℤ) : Submodule B (C.cochainSubmodule 0 n m) :=
  ((C.cochainSubmodule 1 n m).map C.resolutionDiffZero).comap (C.cochainSubmodule 0 n m).subtype

private abbrev CechTerm (n : ℕ) (m : ℤ) : Type u :=
  C.cochainSubmodule 0 n m ⧸ C.boundarySubmodule n m

variable {C} in
private lemma cechTerm_subsingleton {m : ℤ} {p : ℕ} (hp : Fintype.card ι < p) :
    Subsingleton (C.CechTerm p m) := by
  have : Subsingleton (C.cochainSubmodule 0 p m) := ⟨fun x y => Subtype.ext <| by
    rw [cochain_eq_zero_of_card_lt (mem_cochainSubmodule_iff.1 x.2).1 hp,
      cochain_eq_zero_of_card_lt (mem_cochainSubmodule_iff.1 y.2).1 hp]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

private def projComponent (n : ℕ) (m : ℤ) (J : {J : Finset ι // J.card = n}) :
    C.cochainSubmodule 0 n m →ₗ[B] C.supportedGradedPiece 0 J.1 m :=
  ((LinearMap.proj J.1).comp (C.cochainSubmodule 0 n m).subtype).codRestrict _ fun c => by
    have := Submodule.mem_pi.1 c.2 J.1 (Set.mem_univ _)
    split_ifs at this with h
    · exact this
    · exact absurd J.2 h

private def componentQuotients (n : ℕ) (m : ℤ) :
    C.cochainSubmodule 0 n m →ₗ[B] (J : {J : Finset ι // J.card = n}) → C.SupportedGradedCokernel J.1 m :=
  LinearMap.pi fun J => (Submodule.mkQ _) ∘ₗ C.projComponent n m J

private lemma componentQuotients_surjective (n : ℕ) (m : ℤ) : Function.Surjective (C.componentQuotients n m) := by
  classical
  intro g
  choose r hr using fun J => Submodule.mkQ_surjective _ (g J)
  have hmem : (fun K => if h : K.card = n then (r ⟨K, h⟩ : Fin (C.rank 0) → LaurentRing ι B)
      else 0) ∈ C.cochainSubmodule 0 n m := by
    refine Submodule.mem_pi.2 fun K _ => ?_
    dsimp only
    split_ifs with h
    · exact (r ⟨K, h⟩).2
    · exact zero_mem _
  refine ⟨⟨_, hmem⟩, funext fun J => ?_⟩
  rw [← hr J]
  simp only [componentQuotients, LinearMap.pi_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [projComponent, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  split_ifs with h
  · rfl
  · exact absurd J.2 h

private lemma ker_componentQuotients (n : ℕ) (m : ℤ) :
    LinearMap.ker (C.componentQuotients n m) = C.boundarySubmodule n m := by
  classical
  ext ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hIndexJ : ∀ J : {J : Finset ι // J.card = n}, ∃ u ∈ C.supportedGradedPiece 1 J.1 m,
        ((C.diff 0).map (toLaurent2 ι B)).mulVec u = c J.1 := by
      intro J
      have := congrFun h J
      simp only [componentQuotients, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_map] at this
      exact this
    choose u hu huc using hIndexJ
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨fun K => if h : K.card = n then u ⟨K, h⟩ else 0, ?_, funext fun K => ?_⟩)
    · refine Submodule.mem_pi.2 fun K _ => ?_
      split_ifs with h
      · exact hu _
      · exact zero_mem _
    · rw [resolutionDiffZero_apply, resolutionDiff]
      split_ifs with h
      · exact huc ⟨K, h⟩
      · simp [cochain_eq_zero_of_card_ne (mem_cochainSubmodule_iff.1 hc).1 h]
  · intro h
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    funext J
    simp only [componentQuotients, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨e J.1, ?_, ?_⟩
    · have := Submodule.mem_pi.1 he J.1 (Set.mem_univ _)
      split_ifs at this with h'
      · exact this
      · exact absurd J.2 h'
    · exact congrFun hce J.1

variable {C}

private lemma cechTerm_flat {m : ℤ}
    (hFlat14 : ∀ J : Finset ι, J.Nonempty → Module.Flat B (C.SupportedGradedCokernel J m)) {p : ℕ}
    (hp : 1 ≤ p) : Module.Flat B (C.CechTerm p m) := by
  classical
  have (J : {J : Finset ι // J.card = p}) : Module.Flat B (C.SupportedGradedCokernel J.1 m) :=
    hFlat14 J.1 (Finset.card_pos.1 (by rw [J.2]; omega))
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ (C.ker_componentQuotients p m).symm).trans
      ((C.componentQuotients p m).quotKerEquivOfSurjective (C.componentQuotients_surjective p m))).trans
      (DirectSum.linearEquivFunOnFintype B _ _).symm)

variable (C)

variable [LinearOrder ι]

private lemma cechDiff_mem_cochainSubmodule {j n : ℕ} {m : ℤ} {c : Finset ι → Fin (C.rank j) → LaurentRing ι B}
    (hc : c ∈ C.cochainSubmodule j n m) : cechDiff c ∈ C.cochainSubmodule j (n + 1) m := by
  rw [mem_cochainSubmodule_iff] at hc ⊢
  have h := cechDiff_preserves_bounds ι B _ n (C.degreeShift j m) c
  exact ⟨h.1 hc.1, h.2 hc.2⟩

private def cechDiffRestrict (n : ℕ) (m : ℤ) :
    C.cochainSubmodule 0 n m →ₗ[B] C.cochainSubmodule 0 (n + 1) m :=
  (cechDiffLinear _).restrict fun _ hc => C.cechDiff_mem_cochainSubmodule hc

private def cechTermDiff (n : ℕ) (m : ℤ) : C.CechTerm n m →ₗ[B] C.CechTerm (n + 1) m :=
  (C.boundarySubmodule n m).mapQ (C.boundarySubmodule (n + 1) m) (C.cechDiffRestrict n m) fun x hx => by
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨cechDiff e, C.cechDiff_mem_cochainSubmodule he, ?_⟩)
    rw [resolutionDiffZero_apply, (complexDiff_compatibility ι B C 0).1, ← resolutionDiffZero_apply, hce]
    rfl

variable {C}

private lemma mem_boundary_of_lift_zero {m : ℤ} (h₀ : C.hasCechLift 0 0 m)
    {c : Finset ι → Fin (C.rank 0) → LaurentRing ι B} (hc : c ∈ C.cochainSubmodule 0 0 m)
    {e : Finset ι → Fin (C.rank 1) → LaurentRing ι B} (he : IsCochainSupported 1 e)
    (hce : cechDiff c = C.resolutionDiff 0 e) : c ∈ (C.cochainSubmodule 1 0 m).map C.resolutionDiffZero := by
  rw [mem_cochainSubmodule_iff] at hc
  obtain ⟨b, f, -, -, hf, hfh, hfAux4⟩ := h₀ c e hc.1 hc.2 he hce
  refine Submodule.mem_map.2 ⟨f, mem_cochainSubmodule_iff.2 ⟨hf, hfh⟩, funext fun J => ?_⟩
  rcases eq_or_ne J ∅ with rfl | hIndexJ
  · rw [hfAux4]
    simp [cechDiff, resolutionDiffZero_apply]
  · have hJ' : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hIndexJ)
    rw [resolutionDiffZero_apply, cochain_eq_zero_of_card_ne hc.1 hJ']
    simp [resolutionDiff, cochain_eq_zero_of_card_ne hf hJ']

private lemma cechTermDiff_zero_injective {m : ℤ} (h₀ : C.hasCechLift 0 0 m) :
    Function.Injective (C.cechTermDiff 0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, cechTermDiff, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2
    (mem_boundary_of_lift_zero h₀ hc (mem_cochainSubmodule_iff.1 he).1 hce.symm)

private lemma cechTerm_exact {m : ℤ} (hex : ∀ n ≤ Fintype.card ι, C.hasCechLift 0 n m)
    (p : ℕ) : LinearMap.range (C.cechTermDiff p m) = LinearMap.ker (C.cechTermDiff (p + 1) m) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, cechTermDiff, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : C.cechDiffRestrict (p + 1) m (C.cechDiffRestrict p m ⟨c, hc⟩) = 0 :=
      Subtype.ext (cechDiff_comp_self ι _ c)
    rw [h]
    exact zero_mem _
  · intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, cechTermDiff, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    have hc' := mem_cochainSubmodule_iff.1 hc
    by_cases hp : p + 1 ≤ Fintype.card ι
    · obtain ⟨b, f, hb, hSpec, hf, hfh, hfAux4⟩ :=
        hex (p + 1) hp c e hc'.1 hc'.2 (mem_cochainSubmodule_iff.1 he).1 hce.symm
      refine ⟨Submodule.Quotient.mk ⟨b, mem_cochainSubmodule_iff.2 ⟨hb, hSpec⟩⟩, ?_⟩
      rw [cechTermDiff, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Submodule.mem_comap.2 (Submodule.mem_map.2
        ⟨-f, neg_mem (mem_cochainSubmodule_iff.2 ⟨hf, hfh⟩), ?_⟩)
      change C.resolutionDiffZero (-f) = cechDiff b - c
      rw [map_neg, resolutionDiffZero_apply, hfAux4]
      abel
    · obtain rfl : c = 0 := cochain_eq_zero_of_card_lt hc'.1 (by omega)
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact zero_mem _


variable (C) in
private def embedDegreePiece (m : ℤ) : C.gradedPiece 0 m →ₗ[B] C.cochainSubmodule 0 0 m :=
  (LinearMap.single B (fun _ : Finset ι => Fin (C.rank 0) → LaurentRing ι B) ∅ ∘ₗ
    toLaurentPi _ ∘ₗ (C.gradedPiece 0 m).subtype).codRestrict _ fun v => by
    refine mem_cochainSubmodule_iff.2 ⟨⟨fun J hIndexJ => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;>
      rcases eq_or_ne J ∅ with rfl | hJ'
    · rfl
    · simp [hJ'] at hIndexJ
    · simpa [toLaurentPi_apply] using supported_toLaurent ∅ (v.1 l)
    · simpa [hJ'] using supported_zero2 J
    · simpa [toLaurentPi_apply, GradedFreeComplex.degreeShift] using
        (hasTotalDegree_toLaurent_iff _ _).2 (Submodule.mem_pi.1 v.2 l (Set.mem_univ _))
    · simpa [hJ'] using hasTotalDegree_zero _

private lemma embedDegreePiece_apply {m : ℤ} (v : C.gradedPiece 0 m) :
    (C.embedDegreePiece m v : Finset ι → Fin (C.rank 0) → LaurentRing ι B) =
      Pi.single ∅ fun l => toLaurent2 ι B (v.1 l) :=
  rfl

variable (C) in
private def degreePieceToCechTerm (m : ℤ) : C.gradedPiece 0 m →ₗ[B] C.CechTerm 0 m :=
  (C.boundarySubmodule 0 m).mkQ ∘ₗ C.embedDegreePiece m

private lemma degreePieceToCechTerm_surjective {m : ℤ} :
    Function.Surjective (C.degreePieceToCechTerm m) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc' := mem_cochainSubmodule_iff.1 hc
  choose p hp using fun l => exists_toLaurent_of_supported_empty (hc'.1.hLift38 ∅ l)
  have hpMem : p ∈ C.gradedPiece 0 m := Submodule.mem_pi.2 fun l _ =>
    (hasTotalDegree_toLaurent_iff _ _).1 (by rw [hp]; exact hc'.2 ∅ l)
  refine ⟨⟨p, hpMem⟩, ?_⟩
  change (C.boundarySubmodule 0 m).mkQ (C.embedDegreePiece m ⟨p, hpMem⟩) = _
  congr 1
  apply Subtype.ext
  funext J
  rw [embedDegreePiece_apply]
  rcases eq_or_ne J ∅ with rfl | hIndexJ
  · rw [Pi.single_eq_same]
    exact funext hp
  · rw [Pi.single_eq_of_ne hIndexJ]
    exact (cochain_eq_zero_of_card_ne hc'.1
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hIndexJ))).symm

private lemma ker_degreePieceToCechTerm {m : ℤ} (h₀ : C.hasCechLift 0 0 m) :
    LinearMap.ker (C.degreePieceToCechTerm m) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.gradedPiece 0 m).subtype := by
  ext v
  rw [LinearMap.mem_ker, degreePieceToCechTerm, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, boundarySubmodule, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := Submodule.mem_map.1 h
    have hf' := mem_cochainSubmodule_iff.1 hf
    choose u hu using fun l => exists_toLaurent_of_supported_empty (hf'.1.hLift38 ∅ l)
    have hfu : f ∅ = fun l => toLaurent2 ι B (u l) := funext fun l => (hu l).symm
    refine ⟨u, funext fun k => toLaurent_injective ?_⟩
    have := congrFun (congrFun hfv ∅) k
    rw [embedDegreePiece_apply, Pi.single_eq_same, resolutionDiffZero_apply, resolutionDiff, hfu] at this
    rw [← this]
    simp [RingHom.map_mulVec, Function.comp_def]
  · rintro ⟨u, hu⟩
    refine mem_boundary_of_lift_zero h₀ (C.embedDegreePiece m v).2
      (e := fun J => if J.card = 1 then fun l => toLaurent2 ι B (u l) else 0)
      ⟨fun J hIndexJ => ?_, fun J l => ?_⟩ ?_
    · by_contra h
      simp [h] at hIndexJ
    · split_ifs
      · exact supported_toLaurent J (u l)
      · exact supported_zero2 J
    · funext J
      rw [embedDegreePiece_apply, cechDiff_single_empty, resolutionDiff]
      split_ifs
      · funext k
        rw [← hu]
        simp [RingHom.map_mulVec, Function.comp_def]
      · simp

private def cokernelEquivCechTerm {m : ℤ} (h₀ : C.hasCechLift 0 0 m) : C.blockOfSubmodules m ≃ₗ[B] C.CechTerm 0 m :=
  (Submodule.quotEquivOfEq _ _ (ker_degreePieceToCechTerm h₀).symm).trans
    ((C.degreePieceToCechTerm m).quotKerEquivOfSurjective degreePieceToCechTerm_surjective)

end GradedFreeComplex

theorem graded_cokernel_flat : ChartGluingImplication := by
  intro hMain ι B _ _ _ _ C m hex hFlat14
  have h₀ := hex 0 (Nat.zero_le _)
  have : Module.Flat B (C.CechTerm 0 m) :=
    hMain B (fun p => C.CechTerm p m) (fun p => C.cechTermDiff p m) (Fintype.card ι)
      (cechTermDiff_zero_injective h₀) (cechTerm_exact hex)
      (fun _ hp => cechTerm_subsingleton hp) (fun _ hp => cechTerm_flat hFlat14 hp)
  exact Module.Flat.of_linearEquiv (cokernelEquivCechTerm h₀)

end ArithmeticCore.AbelianHeights2.AlgebraicTools
