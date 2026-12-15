/- Reading edition
Relates germs of sections in the function field of an abelian variety to their values at
complex points, showing that linear relations among rational functions transfer to their
pointwise representing functions.
-/

module
public import P.AbelianHeights.A.AbelianFunctionsAsThetaRatios

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry Opposite

namespace AbelianVariety2

variable {F : Type} [Field F]

private def sectionValueHom3 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma section_value_eq_hom2 {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (hP : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValue2 P U s = sectionValueHom3 P U hP s := by
  simp only [sectionValue2, hP, ↓reduceDIte]
  rfl

private lemma section_value_restrict4 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U W : Y.Opens} (hWU : W ≤ U) (hW : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    sectionValue2 P W (Y.presheaf.map (homOfLE hWU).op s) = sectionValue2 P U s := by
  rw [section_value_eq_hom2 P W hW, section_value_eq_hom2 P U (hW.trans
    ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le)]
  have hc : Y.presheaf.map (homOfLE hWU).op ≫ P.appLE W ⊤ hW = P.appLE U ⊤
      (hW.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le) :=
    Scheme.Hom.map_appLE _ _ _
  simp only [sectionValueHom3, ← hc]
  rfl

private def constantSection (A : AbelianVariety2 F) (W : A.toOver.left.Opens) (a : F) :
    Γ(A.toOver.left, W) :=
  A.toOver.left.presheaf.map (homOfLE le_top).op
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a))

private lemma germ_constantSection (A : AbelianVariety2 F) (W : A.toOver.left.Opens) [Nonempty W]
    (a : F) : A.toOver.left.germToFunctionField W (constantSection A W a) =
      algebraMap F A.functionField2 a := by
  rw [constantSection, RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma sectionValue_constantSection (A : AbelianVariety2 F) {σ : F →+* ℂ}
    (P : specOver2 σ ⟶ A.toOver) (W : A.toOver.left.Opens) (hW : ⊤ ≤ P.left ⁻¹ᵁ W)
    (a : F) : sectionValue2 P.left W (constantSection A W a) = σ a := by
  rw [constantSection, section_value_restrict4 _ _ hW, section_value_eq_hom2 _ ⊤ le_top]
  have hw := Over.w P
  simp only [sectionValueHom3, CommRingCat.hom_comp, RingHom.comp_apply]
  have key : ∀ e, P.left.appLE ⊤ ⊤ e = P.left.appTop :=
    fun _ => Scheme.Hom.appLE_eq_app _
  have hc : A.toOver.hom.appTop ≫ P.left.appTop =
      (Spec.map (CommRingCat.ofHom σ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, hw]
    rfl
  erw [key]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hc,
    Scheme.ΓSpecIso_naturality]
  simp

private lemma le_preimage_finset_inf {X Y : Scheme} (g : X ⟶ Y) {ι : Type} (s : Finset ι)
    (U : ι → Y.Opens) (h : ∀ i ∈ s, ⊤ ≤ g ⁻¹ᵁ U i) : ⊤ ≤ g ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact le_inf (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma germ_restrict (A : AbelianVariety2 F) {U W : A.toOver.left.Opens} [Nonempty U]
    [Nonempty W] (hWU : W ≤ U) (s : Γ(A.toOver.left, U)) :
    A.toOver.left.germToFunctionField W (A.toOver.left.presheaf.map (homOfLE hWU).op s) =
      A.toOver.left.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma sectionValue_linear_combination (A : AbelianVariety2 F) {σ : F →+* ℂ} {m : ℕ}
    (Q : specOver2 σ ⟶ A.toOver) {f : A.functionField2} {e : Fin m → A.functionField2}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.functionField2 (a k) * e k)
    {U : A.toOver.left.Opens} [Nonempty U] {s : Γ(A.toOver.left, U)}
    (hs : A.toOver.left.germToFunctionField U s = f) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ U)
    {opens2 : Fin m → A.toOver.left.Opens} [∀ k, Nonempty (opens2 k)] {sections2 : ∀ k, Γ(A.toOver.left, opens2 k)}
    (hss : ∀ k, A.toOver.left.germToFunctionField (opens2 k) (sections2 k) = e k)
    (hCover59 : ∀ k, ⊤ ≤ Q.left ⁻¹ᵁ opens2 k) :
    sectionValue2 Q.left U s = ∑ k, σ (a k) * sectionValue2 Q.left (opens2 k) (sections2 k) := by
  let W : A.toOver.left.Opens := U ⊓ Finset.univ.inf opens2
  have hWU : W ≤ U := inf_le_left
  have hWLe : ∀ k, W ≤ opens2 k := fun k => inf_le_right.trans (Finset.inf_le (Finset.mem_univ k))
  have hQW : ⊤ ≤ Q.left ⁻¹ᵁ W :=
    le_inf hQ (le_preimage_finset_inf _ _ _ fun k _ => hCover59 k)
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have : Nonempty W := ⟨⟨Q.left.base x₀, hQW (by simp)⟩⟩
  have hd : A.toOver.left.presheaf.map (homOfLE hWU).op s -
      ∑ k, constantSection A W (a k) * A.toOver.left.presheaf.map (homOfLE (hWLe k)).op (sections2 k) = 0 := by
    apply A.toOver.left.germToFunctionField_injective W
    rw [map_sub, map_sum, map_zero, germ_restrict, hs, hf, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, germ_constantSection, germ_restrict, hss]
  have hCongr := congrArg (sectionValueHom3 Q.left W hQW) hd
  rw [map_sub, map_sum, map_zero, sub_eq_zero] at hCongr
  rw [← section_value_restrict4 Q.left hWU hQW, section_value_eq_hom2 Q.left W hQW, hCongr]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← section_value_eq_hom2 _ _ hQW, ← section_value_eq_hom2 _ _ hQW,
    section_value_restrict4 _ _ hQW, sectionValue_constantSection _ _ _ hQW]

private lemma value_of_linear_combination (A : AbelianVariety2 F) {σ : F →+* ℂ} {n m : ℕ}
    (ψ : (Fin n → ℂ) → A.points2 σ) {V : Set (Fin n → ℂ)} {f : A.functionField2}
    {h : (Fin n → ℂ) → ℂ} {e : Fin m → A.functionField2} {he : Fin m → (Fin n → ℂ) → ℂ}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.functionField2 (a k) * e k)
    (hRepresents3 : A.representsLocallyOn ψ f h V) (hRepCover : ∀ k, A.representsLocallyOn ψ (e k) (he k) V) :
    ∀ z ∈ V, h z = ∑ k, σ (a k) * he k z := by
  intro z hz
  obtain ⟨U, hU, s, hs, hsSpec⟩ := hRepresents3
  choose opens2 hUs sections2 hss hPointwise14 using hRepCover
  rw [(hsSpec z hz).2]
  simp only [fun k => (hPointwise14 k z hz).2]
  exact sectionValue_linear_combination A (Additive.toMul (ψ z)) a hf hs (hsSpec z hz).1 hss
    fun k => (hPointwise14 k z hz).1

end AbelianVariety2

open AbelianVariety2

private lemma uniformization_function_relation (hI : independentFunctionsForceZeroCoeffs) (F : Type)
    [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ) (hM : 0 < M) (hu : IsNormalizedUniformization t u)
    (hN : N.det ≠ 0) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField2) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0 := by
  let := σ.toAlgebra
  intro n
  induction n with
  | zero => intro c f h V _ _ _ _ _ k; exact k.elim0
  | succ n ih =>
    intro c f h V hV hfMem hc hf hsum
    by_cases hfi : LinearIndependent F f
    · exact absurd (hI F A σ U t u N M hM hu hN (n + 1) c f h V hV hfMem hfi hf hsum 0)
        (hc.ne_zero 0)
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hfi
    let b : Fin n → F := fun j => -g (i.succAbove j) / g i
    have hfi' : f i = ∑ j, algebraMap F A.functionField2 (b j) * f (i.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ i] at hg
      have h1 : g i • f i = -∑ j, g (i.succAbove j) • f (i.succAbove j) :=
        eq_neg_of_add_eq_zero_left hg
      rw [← inv_smul_smul₀ hgi (f i), h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← neg_smul, Algebra.smul_def]
      congr 2
      simp only [b]
      ring
    have hfv := value_of_linear_combination A _ b hfi' (hf i) fun j => hf (i.succAbove j)
    let c' : Fin n → ℂ := fun j => c (i.succAbove j) + σ (b j) * c i
    have hsum' : ∀ z ∈ V, ∑ j, c' j * h (i.succAbove j) z = 0 := by
      intro z hz
      have h2 := hsum z hz
      rw [Fin.sum_univ_succAbove _ i, hfv z hz, Finset.mul_sum] at h2
      rw [← h2, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c']
      ring
    have hc' : LinearIndependent F c' := by
      refine Fintype.linearIndependent_iff.mpr fun μ hμ j => ?_
      let ν : Fin (n + 1) → F := Fin.insertNth i (∑ j, μ j * b j) μ
      have key : ∑ k, ν k • c k = ∑ j, μ j • c' j := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ν, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c',
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hμ] at key
      have h3 := Fintype.linearIndependent_iff.mp hc ν key (i.succAbove j)
      simpa [ν] using h3
    have ih' := ih c' (fun j => f (i.succAbove j)) (fun j => h (i.succAbove j)) V hV hfMem hc'
      (fun j => hf (i.succAbove j)) hsum'
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hfi']
      simp [ih']
    · exact ih' j

theorem uniformization_linear_relation : coeffVanishImpliesFunctionVanish :=
  fun hI F _ A σ U t u N M hM hu hN => uniformization_function_relation hI F A σ U t u N M hM hu hN

end ArithmeticCore.AbelianHeights2
