/- Reading edition
Constructs the fraction field of the theta coordinate ring and proves uniqueness and
arithmetic compatibility of local evaluations of rational functions and theta quotients.
-/

module
public import P.AbelianHeights.T.ThetaFunctionsOnAbelianVarieties
public import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

theorem differentiable_mvPolynomial_eval {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (hf : ∀ c, Differentiable ℂ (f c)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ fun t => eval (fun c => f c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p c hp => simp only [map_mul, eval_X]; exact hp.mul (hf c)

theorem theta_eval_zero_of_open (hThetaDiff5 : thetaDifferentiableLine)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (P : MvPolynomial (ThetaCharacteristic g M) ℂ)
    {V : Set (Fin g → ℂ)} (hV : IsOpen V) (hNonzero : V.Nonempty)
    (h0 : ∀ z ∈ V, eval (fun c => thetaSeries M τ z c) P = 0) (z : Fin g → ℂ) :
    eval (fun c => thetaSeries M τ z c) P = 0 := by
  obtain ⟨z₀, hz₀⟩ := hNonzero
  set φ : ℂ → ℂ := fun t => eval (fun c => thetaSeries M τ (z₀ + t • (z - z₀)) c) P with hφ
  have hd : Differentiable ℂ φ :=
    differentiable_mvPolynomial_eval (fun c t => thetaSeries M τ (z₀ + t • (z - z₀)) c)
      (fun c => hThetaDiff5 g M τ hτ c z₀ (z - z₀)) P
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have hPhiZero : φ =ᶠ[nhds 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hPhiZero (Set.mem_univ 1)
  simpa [hφ] using this

theorem theta_eval_hom_apply {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaSeries M τ z c) P z =
      eval (fun c => thetaSeries M τ z c) (map i P) := by
  rw [eval_map]
  change Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z (eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  rfl

theorem mem_theta_ideal_iff {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    P ∈ thetaRelationIdeal L i τ M ↔ ∀ z, eval (fun c => thetaSeries M τ z c) (map i P) = 0 := by
  rw [thetaRelationIdeal, RingHom.mem_ker, funext_iff]
  simp only [theta_eval_hom_apply, Pi.zero_apply]

theorem mem_theta_ideal_of_zero_on_open (hThetaDiff5 : thetaDifferentiableLine) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V)
    (hNonzero : V.Nonempty) (h0 : ∀ z ∈ V, eval (fun c => thetaSeries M τ z c) (map i P) = 0) :
    P ∈ thetaRelationIdeal L i τ M :=
  (mem_theta_ideal_iff i τ P).2 (theta_eval_zero_of_open hThetaDiff5 hτ _ hV hNonzero h0)

section Cone

variable (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M)

abbrev thetaFractionField [(thetaRelationIdeal L i τ M).IsPrime] : Type :=
  FractionRing (MvPolynomial (ThetaCharacteristic g M) L ⧸ thetaRelationIdeal L i τ M)

def thetaPolynomialMap [(thetaRelationIdeal L i τ M).IsPrime] :
    MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] thetaFractionField M L i τ :=
  (IsScalarTower.toAlgHom L (MvPolynomial (ThetaCharacteristic g M) L ⧸ thetaRelationIdeal L i τ M)
    (thetaFractionField M L i τ)).comp (Ideal.Quotient.mkₐ L (thetaRelationIdeal L i τ M))

theorem theta_polynomial_map_realizes_ideal [(thetaRelationIdeal L i τ M).IsPrime] :
    isThetaRealization L i τ M (thetaFractionField M L i τ) (thetaPolynomialMap M L i τ) := by
  ext P
  simp only [RingHom.mem_ker, thetaPolynomialMap, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem theta_map_eq_of_eq_on_open [(thetaRelationIdeal L i τ M).IsPrime] (hThetaDiff5 : thetaDifferentiableLine)
    (hτ : sourceSiegel τ) (P Q : MvPolynomial (ThetaCharacteristic g M) L) {V : Set (Fin g → ℂ)}
    (hV : IsOpen V) (hNonzero : V.Nonempty)
    (h : ∀ z ∈ V, eval (fun c => thetaSeries M τ z c) (map i P) =
      eval (fun c => thetaSeries M τ z c) (map i Q)) :
    thetaPolynomialMap M L i τ P = thetaPolynomialMap M L i τ Q := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change P - Q ∈ RingHom.ker (thetaPolynomialMap M L i τ).toRingHom
  rw [show RingHom.ker (thetaPolynomialMap M L i τ).toRingHom = thetaRelationIdeal L i τ M from
    theta_polynomial_map_realizes_ideal M L i τ]
  exact mem_theta_ideal_of_zero_on_open hThetaDiff5 i hτ _ hV hNonzero fun z hz => by simp [h z hz]

end Cone


open CategoryTheory AlgebraicGeometry

namespace AbelianVariety2

private lemma eval_section_restrict {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    sectionValue2 P U' (Y.presheaf.map (homOfLE hle).op s) = sectionValue2 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  rw [sectionValue2, sectionValue2, dif_pos h, dif_pos h']
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma eval_section_add {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue2 P U (s + s') = sectionValue2 P U s + sectionValue2 P U s' := by
  simp only [sectionValue2, dif_pos h, map_add]

private lemma eval_section_mul {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue2 P U (s * s') = sectionValue2 P U s * sectionValue2 P U s' := by
  simp only [sectionValue2, dif_pos h, map_mul]

variable {F : Type} [Field F] (A : AbelianVariety2 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.points2 σ)

private lemma nonempty_inf_opens {U U' : A.toOver.left.Opens} (hU : Nonempty (U : Set A.toOver.left))
    (hU' : Nonempty (U' : Set A.toOver.left)) :
    Nonempty ((U ⊓ U' : A.toOver.left.Opens) : Set A.toOver.left) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨x', hx'⟩⟩ := hU'
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨⟨y, hy, hy'⟩⟩

theorem representsLocallyOn.mono {f : A.functionField2} {h : (Fin n → ℂ) → ℂ} {V V' : Set (Fin n → ℂ)}
    (hf : A.representsLocallyOn ψ f h V) (hV : V' ⊆ V) : A.representsLocallyOn ψ f h V' := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => hWitness z (hV hz)⟩

private lemma representsLocallyOn.binary_op {f f' : A.functionField2} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.representsLocallyOn ψ f h V) (hf' : A.representsLocallyOn ψ f' h' V)
    (op : ∀ W : A.toOver.left.Opens, Γ(A.toOver.left, W) → Γ(A.toOver.left, W) →
      Γ(A.toOver.left, W))
    (binop : ℂ → ℂ → ℂ) (opf : A.functionField2 → A.functionField2 → A.functionField2)
    (hOpGerm : ∀ (W : A.toOver.left.Opens) [Nonempty W] (s s' : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom (op W s s') =
        opf ((A.toOver.left.germToFunctionField W).hom s)
          ((A.toOver.left.germToFunctionField W).hom s'))
    (hSectionEq3 : ∀ (W : A.toOver.left.Opens) (P : Spec (.of ℂ) ⟶ A.toOver.left), ⊤ ≤ P ⁻¹ᵁ W →
      ∀ s s' : Γ(A.toOver.left, W),
        sectionValue2 P W (op W s s') = binop (sectionValue2 P W s) (sectionValue2 P W s')) :
    A.representsLocallyOn ψ (opf f f') (fun z => binop (h z) (h' z)) V := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  obtain ⟨x⟩ := A.nonempty_inf_opens hU hU'
  refine ⟨U ⊓ U', ⟨⟨x.1, x.2⟩⟩, op _ (A.toOver.left.presheaf.map (homOfLE inf_le_left).op s)
    (A.toOver.left.presheaf.map (homOfLE inf_le_right).op s'), ?_, fun z hz => ?_⟩
  · rw [hOpGerm, ← hs, ← hs']
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  · have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(hWitness z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨h3, ?_⟩
    show binop (h z) (h' z) = _
    rw [hSectionEq3 _ _ h3, eval_section_restrict _ _ _ h3, eval_section_restrict _ _ _ h3, (hWitness z hz).2,
      (hv' z hz).2]

theorem representsLocallyOn.add {f f' : A.functionField2} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.representsLocallyOn ψ f h V) (hf' : A.representsLocallyOn ψ f' h' V) :
    A.representsLocallyOn ψ (f + f') (h + h') V :=
  hf.binary_op A ψ hf' (fun _ => (· + ·)) (· + ·) (· + ·) (fun _ _ _ _ => map_add _ _ _)
    fun _ P hP s s' => eval_section_add P hP s s'

theorem representsLocallyOn.mul {f f' : A.functionField2} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.representsLocallyOn ψ f h V) (hf' : A.representsLocallyOn ψ f' h' V) :
    A.representsLocallyOn ψ (f * f') (h * h') V :=
  hf.binary_op A ψ hf' (fun _ => (· * ·)) (· * ·) (· * ·) (fun _ _ _ _ => map_mul _ _ _)
    fun _ P hP s s' => eval_section_mul P hP s s'

theorem function_field_eval_const (k : F) (V : Set (Fin n → ℂ)) :
    A.representsLocallyOn ψ (algebraMap F A.functionField2 k) (fun _ => σ k) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv k), rfl,
    fun z _ => ⟨fun _ _ => trivial, ?_⟩⟩
  have hw : (Additive.toMul (ψ z)).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul (ψ z))
  have htop : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [sectionValue2, dif_pos htop]
  have key : ∀ (Q : Spec (.of ℂ) ⟶ Spec (.of F)) (e : ⊤ ≤ Q ⁻¹ᵁ ⊤),
      Q = Spec.map (CommRingCat.ofHom σ) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (Q.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of F)).inv k)) = σ k := by
    rintro Q e rfl
    rw [show (Spec.map (CommRingCat.ofHom σ)).appLE ⊤ ⊤ e =
      (Spec.map (CommRingCat.ofHom σ)).appTop from Scheme.Hom.appLE_eq_app _]
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  show σ k = _
  rw [← key _ (fun _ _ => trivial) hw]
  congr 1

theorem representsLocallyOn.eq_on_of_same_function {f : A.functionField2} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.representsLocallyOn ψ f h V) (hf' : A.representsLocallyOn ψ f h' V) : ∀ z ∈ V, h z = h' z := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  intro z hz
  obtain ⟨x⟩ := A.nonempty_inf_opens hU hU'
  have inj := @Scheme.germToFunctionField_injective _ _ (U ⊓ U') ⟨⟨x.1, x.2⟩⟩
  have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
    fun y hy => ⟨(hWitness z hz).1 hy, (hv' z hz).1 hy⟩
  have hres : A.toOver.left.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s =
      A.toOver.left.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op s' := by
    apply inj
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    exact hs.trans hs'.symm
  rw [(hWitness z hz).2, (hv' z hz).2, ← eval_section_restrict _ inf_le_left s h3,
    ← eval_section_restrict _ inf_le_right s' h3, hres]

theorem representsLocallyOn.congr {f : A.functionField2} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.representsLocallyOn ψ f h V) (hh : ∀ z ∈ V, h z = h' z) : A.representsLocallyOn ψ f h' V := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => ⟨(hWitness z hz).1, (hh z hz).symm.trans (hWitness z hz).2⟩⟩

theorem function_field_eval_linear_combination {m : ℕ} (c : Fin m → F) (f : Fin m → A.functionField2)
    (h : Fin m → (Fin n → ℂ) → ℂ) {V : Set (Fin n → ℂ)}
    (hf : ∀ k, A.representsLocallyOn ψ (f k) (h k) V) :
    A.representsLocallyOn ψ (∑ k, algebraMap F A.functionField2 (c k) * f k)
      (fun z => ∑ k, σ (c k) * h k z) V := by
  suffices ∀ s : Finset (Fin m), A.representsLocallyOn ψ (∑ k ∈ s, algebraMap F A.functionField2 (c k) * f k)
      (fun z => ∑ k ∈ s, σ (c k) * h k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using A.function_field_eval_const ψ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((A.function_field_eval_const ψ (c k) V).mul A ψ (hf k)).add A ψ ih).congr A ψ ?_
    intro z _
    simp [Finset.sum_insert hk]

end AbelianVariety2

section GramEstimates

variable {L : Type} [Field L]

def thetaPolynomialEval (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) : ℂ :=
  eval (fun c => thetaSeries M τ z c) (map i P)

variable {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

@[simp] theorem theta_polynomial_eval_mul (P Q : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    thetaPolynomialEval i τ M (P * Q) z = thetaPolynomialEval i τ M P z * thetaPolynomialEval i τ M Q z := by
  simp [thetaPolynomialEval]

@[simp] theorem theta_polynomial_eval_add (P Q : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    thetaPolynomialEval i τ M (P + Q) z = thetaPolynomialEval i τ M P z + thetaPolynomialEval i τ M Q z := by
  simp [thetaPolynomialEval]

@[simp] theorem theta_polynomial_eval_C (a : L) (z : Fin g → ℂ) :
    thetaPolynomialEval i τ M (C a : MvPolynomial (ThetaCharacteristic g M) L) z = i a := by
  simp [thetaPolynomialEval]

@[simp] theorem theta_polynomial_eval_one (z : Fin g → ℂ) :
    thetaPolynomialEval i τ M (1 : MvPolynomial (ThetaCharacteristic g M) L) z = 1 := by
  simp [thetaPolynomialEval]

@[simp] theorem theta_polynomial_eval_X (c : ThetaCharacteristic g M) (z : Fin g → ℂ) :
    thetaPolynomialEval i τ M (X c : MvPolynomial (ThetaCharacteristic g M) L) z = thetaSeries M τ z c := by
  simp [thetaPolynomialEval]

variable [(thetaRelationIdeal L i τ M).IsPrime]

theorem ker_theta_polynomial_map :
    RingHom.ker (thetaPolynomialMap M L i τ) = thetaRelationIdeal L i τ M :=
  theta_polynomial_map_realizes_ideal M L i τ

theorem theta_map_ne_zero_of_eval_ne_zero {Q : MvPolynomial (ThetaCharacteristic g M) L} {z : Fin g → ℂ}
    (hz : thetaPolynomialEval i τ M Q z ≠ 0) : thetaPolynomialMap M L i τ Q ≠ 0 := by
  intro h0
  have hmem : Q ∈ thetaRelationIdeal L i τ M := by
    rw [← ker_theta_polynomial_map]
    exact RingHom.mem_ker.2 h0
  exact hz ((mem_theta_ideal_iff i τ Q).1 hmem z)

private lemma theta_eval_eq_of_map_eq {P Q : MvPolynomial (ThetaCharacteristic g M) L}
    (h : thetaPolynomialMap M L i τ P = thetaPolynomialMap M L i τ Q) (z : Fin g → ℂ) :
    thetaPolynomialEval i τ M P z = thetaPolynomialEval i τ M Q z := by
  have hmem : P - Q ∈ thetaRelationIdeal L i τ M := by
    rw [← ker_theta_polynomial_map, RingHom.mem_ker, map_sub, h, sub_self]
  have := (mem_theta_ideal_iff i τ _).1 hmem z
  rw [map_sub, eval_sub, sub_eq_zero] at this
  exact this

variable (i τ M) in
def isThetaFractionEval (x : thetaFractionField M L i τ) (w : (Fin g → ℂ) → ℂ) (V : Set (Fin g → ℂ)) :
    Prop :=
  ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L,
    x = thetaPolynomialMap M L i τ P / thetaPolynomialMap M L i τ Q ∧
      ∀ z ∈ V, thetaPolynomialEval i τ M Q z ≠ 0 ∧ w z = thetaPolynomialEval i τ M P z / thetaPolynomialEval i τ M Q z

variable {x x' : thetaFractionField M L i τ} {w w' : (Fin g → ℂ) → ℂ} {V V' : Set (Fin g → ℂ)}

theorem isThetaFractionEval.mono (hx : isThetaFractionEval M i τ x w V) (h : V' ⊆ V) :
    isThetaFractionEval M i τ x w V' := by
  obtain ⟨P, Q, hx, hWitness⟩ := hx
  exact ⟨P, Q, hx, fun z hz => hWitness z (h hz)⟩

theorem isThetaFractionEval.congr (hx : isThetaFractionEval M i τ x w V) (h : ∀ z ∈ V, w z = w' z) :
    isThetaFractionEval M i τ x w' V := by
  obtain ⟨P, Q, hx, hWitness⟩ := hx
  exact ⟨P, Q, hx, fun z hz => ⟨(hWitness z hz).1, (h z hz).symm.trans (hWitness z hz).2⟩⟩

theorem isThetaFractionEval.eq (hThetaDiff5 : thetaDifferentiableLine) (hτ : sourceSiegel τ) (hV : IsOpen V)
    (hNonzero : V.Nonempty) (hx : isThetaFractionEval M i τ x w V) (hx' : isThetaFractionEval M i τ x' w V) :
    x = x' := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := hNonzero
  have hQ := theta_map_ne_zero_of_eval_ne_zero (hPQ z₀ hz₀).1
  have hQ' := theta_map_ne_zero_of_eval_ne_zero (hPQ' z₀ hz₀).1
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul]
  refine theta_map_eq_of_eq_on_open M L i τ hThetaDiff5 hτ _ _ hV ⟨z₀, hz₀⟩ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨hFirst, h2'⟩ := hPQ' z hz
  have := h2.symm.trans h2'
  rw [div_eq_div_iff h1 hFirst] at this
  simpa [thetaPolynomialEval] using this

theorem isThetaFractionEval.eq_on (hx : isThetaFractionEval M i τ x w V)
    (hx' : isThetaFractionEval M i τ x w' V) : ∀ z ∈ V, w z = w' z := by
  obtain ⟨P, Q, hx, hPQ⟩ := hx
  obtain ⟨P', Q', hx', hPQ'⟩ := hx'
  intro z hz
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨hFirst, h2'⟩ := hPQ' z hz
  have hQ := theta_map_ne_zero_of_eval_ne_zero h1
  have hQ' := theta_map_ne_zero_of_eval_ne_zero hFirst
  have heq : thetaPolynomialMap M L i τ (P * Q') = thetaPolynomialMap M L i τ (P' * Q) := by
    rw [map_mul, map_mul, ← div_eq_div_iff hQ hQ', ← hx, ← hx']
  have := theta_eval_eq_of_map_eq heq z
  rw [theta_polynomial_eval_mul, theta_polynomial_eval_mul] at this
  rw [h2, h2', div_eq_div_iff h1 hFirst, this]

variable (i τ M) in
theorem theta_fraction_eval_const (a : L) (V : Set (Fin g → ℂ)) :
    isThetaFractionEval M i τ (algebraMap L _ a) (fun _ => i a) V :=
  ⟨C a, 1, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes],
    fun z _ => by simp⟩

theorem isThetaFractionEval.add (hNonzero : V.Nonempty) (hx : isThetaFractionEval M i τ x w V)
    (hx' : isThetaFractionEval M i τ x' w' V) : isThetaFractionEval M i τ (x + x') (w + w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := hNonzero
  have hQ := theta_map_ne_zero_of_eval_ne_zero (hPQ z₀ hz₀).1
  have hQ' := theta_map_ne_zero_of_eval_ne_zero (hPQ' z₀ hz₀).1
  refine ⟨P * Q' + Q * P', Q * Q', by rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul],
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨hFirst, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, hFirst], ?_⟩
  rw [Pi.add_apply, h2, h2', div_add_div _ _ h1 hFirst]
  simp

theorem isThetaFractionEval.mul (hx : isThetaFractionEval M i τ x w V)
    (hx' : isThetaFractionEval M i τ x' w' V) : isThetaFractionEval M i τ (x * x') (w * w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  refine ⟨P * P', Q * Q', by rw [div_mul_div_comm, map_mul, map_mul], fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨hFirst, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, hFirst], ?_⟩
  rw [Pi.mul_apply, h2, h2', div_mul_div_comm]
  simp

theorem theta_fraction_eval_linear_combination (hNonzero : V.Nonempty) {m : ℕ} (a : Fin m → L)
    (x : Fin m → thetaFractionField M L i τ) (w : Fin m → (Fin g → ℂ) → ℂ)
    (hx : ∀ k, isThetaFractionEval M i τ (x k) (w k) V) :
    isThetaFractionEval M i τ (∑ k, algebraMap L _ (a k) * x k) (fun z => ∑ k, i (a k) * w k z) V := by
  suffices ∀ s : Finset (Fin m), isThetaFractionEval M i τ (∑ k ∈ s, algebraMap L _ (a k) * x k)
      (fun z => ∑ k ∈ s, i (a k) * w k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using theta_fraction_eval_const M i τ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((theta_fraction_eval_const M i τ (a k) V).mul (hx k)).add hNonzero ih).congr ?_
    intro z _
    simp [Finset.sum_insert hk]

end GramEstimates

end ArithmeticCore.AbelianHeights2
