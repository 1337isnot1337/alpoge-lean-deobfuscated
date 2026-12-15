/- Reading edition
Lifts mod p relations on a reduced atlas back to weighted homogeneous polynomial systems
on the cone, using quotient lifts, tangent maps and p derivations to transfer the required
compatibility and rank conditions.
-/

module
public import P.AbelianHeights.A.AdmissibleRelationInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial SlotRelation

namespace columnExchangeOfGoodReduction

structure WeightedRelationSystem {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {k : Type} [Field k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (p b : ℕ) (ω : k) (P : 𝓗.LinearRelationSystem k) : Prop where
  weight : ∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.lossWeight (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.lossWeight (p * 𝒞.k₁ + b)
  additionLawsExistIff : ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.InOpenLocus x →
    aeval x root = algebraMap k S ω → P.ValidAt p x
  rank : ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.InOpenLocus x → aeval x root = ω → ∀ f E₀,
    aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ, LinearIndependent k fun j l => P.value2 x ξ l f (E₀ j)

private theorem floorMismatch_zero (p : ℕ) {K : Type} [CommRing K] (a : K) : wittCarrySubtrahend p a 0 = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_Ioo.1 hi).2).ne', mul_zero, zero_mul]

section Part

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : ProductCompatibility k} {𝒜 : LiftingAtlas 𝒮} (π : 𝒞.ReducedPresentation J 𝒜)

private theorem aeval_eq_zero_of_mem_ker {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hIndexJ : ∀ G ∈ J, aeval z G = 0) :
    ∀ G ∈ RingHom.ker π.projection2, aeval z G = 0 := fun G hG => by
  rw [π.mapBot2] at hG
  refine (sup_le ?_ ?_ : 𝒞.I.map (map (Int.castRingHom k)) ⊔ J ≤ RingHom.ker (aeval z)) hG
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hz G hG
  · exact fun G hG => RingHom.mem_ker.mpr (hIndexJ G hG)

private def liftToReduced {A : Type} [CommRing A] [Algebra k A] (z : 𝒞.θ ⊕ 𝒞.η → A)
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hIndexJ : ∀ G ∈ J, aeval z G = 0) : 𝒮.Red →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (RingHom.ker π.projection2) (aeval z) (aeval_eq_zero_of_mem_ker π hz hIndexJ)).comp
    (Ideal.quotientKerAlgEquivOfSurjective π.projectionSurjective).symm.toAlgHom

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hIndexJ : ∀ G ∈ J, aeval z G = 0)

private theorem liftHom_projection (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    liftToReduced π z hz hIndexJ (π.projection2 G) = aeval z G := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective π.projectionSurjective).symm (π.projection2 G) =
      Ideal.Quotient.mk _ G := (AlgEquiv.symm_apply_eq _).mpr rfl
  show Ideal.Quotient.liftₐ (RingHom.ker π.projection2) (aeval z) (aeval_eq_zero_of_mem_ker π hz hIndexJ)
    ((Ideal.quotientKerAlgEquivOfSurjective π.projectionSurjective).symm (π.projection2 G)) = _
  rw [h]
  rfl

private theorem liftHom_red_toBase (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    liftToReduced π z hz hIndexJ (𝒮.red (π.toBase G)) = aeval z G := by
  rw [π.redToBase, liftHom_projection, ← algebraMap_int_eq, aeval_map_algebraMap]

include hz hIndexJ in
private theorem aeval_W_eq_zero_of_not_index {φ : 𝒞.Φ} (hφ : φ ∉ Set.range π.index) : aeval z (𝒞.W φ) = 0 := by
  have h := congrArg (liftToReduced π z hz hIndexJ) (π.mapSpec φ hφ)
  rwa [liftHom_projection, map_zero, ← algebraMap_int_eq, aeval_map_algebraMap] at h

private def baseLift2 (w : 𝒮.Base) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ :=
  Function.surjInv π.quotientSurjective w

private theorem toBase_baseLift (w : 𝒮.Base) : π.toBase (baseLift2 π w) = w :=
  Function.surjInv_eq _ _

private theorem sub_mem_of_toBase_eq {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    (h : π.toBase G = π.toBase G') : G - G' ∈ 𝒞.I := by
  rw [← π.kerProjection, RingHom.mem_ker, map_sub, h, sub_self]

include hz in
private theorem deriv_eq_of_toBase_eq {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : IsConeDerivation p 𝒞.I z δ)
    {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (h : π.toBase G = π.toBase G') : δ G = δ G' := by
  have hH := sub_mem_of_toBase_eq π h
  have h1 := hδ.1.map_add G' (G - G')
  rw [show G' + (G - G') = G by ring, hδ.2 _ hH] at h1
  have h0 : aeval z (G - G') = 0 := hz _ hH
  rw [h1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, floorMismatch_zero, mul_zero, add_zero,
    sub_zero]

private theorem isPDerivation_comp_baseLift {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : IsConeDerivation p 𝒞.I z δ) :
    IsPDerivation p ((liftToReduced π z hz hIndexJ : 𝒮.Red →+* A).comp 𝒮.red) 1 fun w => δ (baseLift2 π w) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨G, rfl⟩ := π.quotientSurjective a
    obtain ⟨H, rfl⟩ := π.quotientSurjective b
    simp only [RingHom.comp_apply, RingHom.coe_coe, liftHom_red_toBase]
    rw [deriv_eq_of_toBase_eq π hz hδ (G := baseLift2 π _) (G' := G + H)
        (by rw [toBase_baseLift, map_add]),
      deriv_eq_of_toBase_eq π hz hδ (toBase_baseLift π _), deriv_eq_of_toBase_eq π hz hδ (toBase_baseLift π _),
      hδ.1.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · obtain ⟨G, rfl⟩ := π.quotientSurjective a
    obtain ⟨H, rfl⟩ := π.quotientSurjective b
    simp only [RingHom.comp_apply, RingHom.coe_coe, liftHom_red_toBase]
    rw [deriv_eq_of_toBase_eq π hz hδ (G := baseLift2 π _) (G' := G * H)
        (by rw [toBase_baseLift, map_mul]),
      deriv_eq_of_toBase_eq π hz hδ (toBase_baseLift π _), deriv_eq_of_toBase_eq π hz hδ (toBase_baseLift π _),
      hδ.1.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private def directionalDerivative10 (z v : 𝒞.θ ⊕ 𝒞.η → A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : A :=
  ∑ l, v l * aeval z (pderiv l G)

private theorem directionalDerivative_sub (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    directionalDerivative10 z v (G - H) = directionalDerivative10 z v G - directionalDerivative10 z v H := by
  simp only [directionalDerivative10, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem directionalDerivative_add (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    directionalDerivative10 z v (G + H) = directionalDerivative10 z v G + directionalDerivative10 z v H := by
  simp only [directionalDerivative10, map_add, mul_add, Finset.sum_add_distrib]

private theorem directionalDerivative_mul2 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    directionalDerivative10 z v (G * H) = aeval z G * directionalDerivative10 z v H + aeval z H * directionalDerivative10 z v G := by
  simp only [directionalDerivative10, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

private theorem directionalDerivative_X (v : 𝒞.θ ⊕ 𝒞.η → A) (c : 𝒞.θ ⊕ 𝒞.η) : directionalDerivative10 z v (X c) = v c := by
  simp [directionalDerivative10, pderiv_X, Pi.single_apply]

private def directionalDerivativeAddHom (v : 𝒞.θ ⊕ 𝒞.η → A) (hWitness : ConePolynomialData.IsConeTangent 𝒞 z v) : 𝒮.Base →+ A :=
  AddMonoidHom.mk' (fun w => directionalDerivative10 z v (baseLift2 π w)) fun a b => by
    have key : ∀ {G G'}, π.toBase G = π.toBase G' → directionalDerivative10 z v G = directionalDerivative10 z v G' := fun h =>
      sub_eq_zero.mp (by rw [← directionalDerivative_sub]; exact hWitness _ (sub_mem_of_toBase_eq π h))
    rw [← directionalDerivative_add]
    exact key (by rw [toBase_baseLift, map_add, toBase_baseLift, toBase_baseLift])

private theorem tangent_toBase (v : 𝒞.θ ⊕ 𝒞.η → A) (hWitness : ConePolynomialData.IsConeTangent 𝒞 z v)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : directionalDerivativeAddHom π v hWitness (π.toBase G) = directionalDerivative10 z v G :=
  sub_eq_zero.mp (by
    rw [show directionalDerivativeAddHom π v hWitness (π.toBase G) = directionalDerivative10 z v (baseLift2 π (π.toBase G)) from rfl,
      ← directionalDerivative_sub]
    exact hWitness _ (sub_mem_of_toBase_eq π (toBase_baseLift π _)))

end Part

private theorem aeval_eq_zero_of_mem_fiberIdeal {𝒞 : Cone} {k : Type} [Field k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.rootIdeal root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.rootIdeal root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

section Lift

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : ProductCompatibility k} {𝒜 : LiftingAtlas 𝒮} (π : 𝒞.ReducedPresentation J 𝒜)

open Classical in
private def gradeRepresentative (d : ℕ) (c : 𝒮.Red) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  if hc : c ∈ 𝒮.grade d then (π.exists_homogeneous_chart_numerator d c hc).choose else 0

private theorem homogeneousLift_isWeighted (d : ℕ) (c : 𝒮.Red) :
    (gradeRepresentative π d c).IsWeightedHomogeneous 𝒞.lossWeight d := by
  unfold gradeRepresentative
  split_ifs with hc
  · exact (π.exists_homogeneous_chart_numerator d c hc).choose_spec.1
  · exact isWeightedHomogeneous_zero _ _ _

private theorem projection_homogeneousLift {d : ℕ} {c : 𝒮.Red} (hc : c ∈ 𝒮.grade d) :
    π.projection2 (gradeRepresentative π d c) = c := by
  unfold gradeRepresentative
  rw [dif_pos hc]
  exact (π.exists_homogeneous_chart_numerator d c hc).choose_spec.2

variable {g : ℕ} {𝓗 : ConePolynomialData 𝒞 g} {ℒ : Type} {d₀ d₁ : ℕ} {P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red}
  {P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red}

variable (𝓗 d₀ d₁ P₀ P) in
open Classical in
private def transportedSystem : 𝓗.LinearRelationSystem k where
  Label := ℒ
  const l φ e := if hφ : ∃ f, π.index f = φ then gradeRepresentative π d₀ (P₀ l hφ.choose e) else 0
  lin l φ e c := if hφ : ∃ f, π.index f = φ then
    ∑ i ∈ Finset.univ.filter (fun i => π.final_consequence hφ.choose i = c), gradeRepresentative π d₁ (P l hφ.choose e i)
    else 0

private theorem transportedSystem_const (l : (transportedSystem π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E) :
    (transportedSystem π 𝓗 d₀ d₁ P₀ P).const l (π.index f) e = gradeRepresentative π d₀ (P₀ l f e) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [transportedSystem, dif_pos h, hc]

private theorem transportedSystem_lin (l : (transportedSystem π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (c : 𝒞.θ) :
    (transportedSystem π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c =
      ∑ i ∈ Finset.univ.filter (fun i => π.final_consequence f i = c), gradeRepresentative π d₁ (P l f e i) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [transportedSystem, dif_pos h, hc]

private theorem transportedSystem_const_off {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (transportedSystem π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) :
    (transportedSystem π 𝓗 d₀ d₁ P₀ P).const l φ e = 0 := by
  simp only [transportedSystem, dif_neg hφ]

private theorem transportedSystem_lin_off {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (transportedSystem π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) (c : 𝒞.θ) :
    (transportedSystem π 𝓗 d₀ d₁ P₀ P).lin l φ e c = 0 := by
  simp only [transportedSystem, dif_neg hφ]

private theorem transportedSystem_value_off {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ) (ξ : 𝒞.θ → A) (l : (transportedSystem π 𝓗 d₀ d₁ P₀ P).Label)
    (e : 𝓗.E) :
    (transportedSystem π 𝓗 d₀ d₁ P₀ P).value2 z ξ l φ e = 0 := by
  simp [ConePolynomialData.LinearRelationSystem.value2, transportedSystem_const_off π hφ, transportedSystem_lin_off π hφ]

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hIndexJ : ∀ G ∈ J, aeval z G = 0)
  (hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade d₀) (hP : ∀ l f e i, P l f e i ∈ 𝒮.grade d₁)

include hP in
private theorem sum_aeval_lin_eq_sum_lift (l : (transportedSystem π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (F : 𝒞.θ → A) :
    ∑ c, aeval z ((transportedSystem π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c) * F c =
      ∑ i, liftToReduced π z hz hIndexJ (P l f e i) * F (π.final_consequence f i) := by
  simp only [transportedSystem_lin, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (π.final_consequence f)
    fun i => liftToReduced π z hz hIndexJ (P l f e i) * F (π.final_consequence f i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, ← liftHom_projection π hz hIndexJ, projection_homogeneousLift π (hP l f e i)]

include hP₀ hP in
private theorem transportedSystem_value (ξ : 𝒞.θ → A) (l : (transportedSystem π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame)
    (e : 𝓗.E) :
    (transportedSystem π 𝓗 d₀ d₁ P₀ P).value2 z ξ l (π.index f) e =
      liftToReduced π z hz hIndexJ (P₀ l f e) + ∑ i, liftToReduced π z hz hIndexJ (P l f e i) * ξ (π.final_consequence f i) := by
  simp only [ConePolynomialData.LinearRelationSystem.value2]
  rw [sum_aeval_lin_eq_sum_lift π hz hIndexJ hP, transportedSystem_const, ← liftHom_projection π hz hIndexJ,
    projection_homogeneousLift π (hP₀ l f e)]

end Lift

theorem exists_weightedRelationSystem {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒞 : Cone}
    {𝒮 : ProductCompatibility k} {𝒜 : LiftingAtlas 𝒮} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    {ω : k} {b : ℕ} (π : 𝒞.ReducedPresentation (𝒞.rootIdeal root ω) 𝒜) (h : g = 𝒮.dim) {ℒ : Type}
    (P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red) (P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red)
    (hΔ : ∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) (hk : 𝒮.degree6 = 𝒞.k₁)
    (hcol : admissibleRelations 𝒜 (𝓗.indeterminateValues2 h π.toBase) p b P₀ P) :
    ∃ P' : 𝓗.LinearRelationSystem k, WeightedRelationSystem 𝓗 root p b ω P' := by
  subst h
  obtain ⟨hW, hC, hX, hF, hR⟩ := hcol
  have hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒞.k₁ + 1) + b) := fun l f e => by
    rw [← hk]; exact (hW l f e).1
  have hP : ∀ l f e i, P l f e i ∈ 𝒮.grade (p * 𝒞.k₁ + b) := fun l f e i => by
    rw [← hk]; exact (hW l f e).2.1 i
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ α, ∃ n : ℕ, (n : k) ≠ 0 ∧ 𝒞.Δ α = n • 𝓗.U α := fun α => by
    obtain ⟨n, hn, h⟩ := hΔ α
    exact ⟨n, (CharP.cast_eq_zero_iff k p n).not.mpr hn, h⟩
  refine ⟨transportedSystem π 𝓗 (p * (𝒞.k₁ + 1) + b) (p * 𝒞.k₁ + b) P₀ P, fun l φ e => ?_,
    fun S _ _ x hx hRootHomog => ?_, fun x hx hRootHomog φ E₀ hE0Spec ξ => ?_⟩
  · by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      refine ⟨?_, fun c => ?_⟩
      · rw [transportedSystem_const]; exact homogeneousLift_isWeighted π _ _
      · rw [transportedSystem_lin]
        exact IsWeightedHomogeneous.sum _ _ _ fun i _ => homogeneousLift_isWeighted π _ _
    · refine ⟨?_, fun c => ?_⟩
      · rw [transportedSystem_const_off π hφ]; exact isWeightedHomogeneous_zero _ _ _
      · rw [transportedSystem_lin_off π hφ]; exact isWeightedHomogeneous_zero _ _ _
  · have hJx := aeval_eq_zero_of_mem_fiberIdeal hRootHomog
    have hCover51 := liftHom_red_toBase π hx.1 hJx
    have hcov : 𝒜.AdmissibleCondition (liftToReduced π x hx.1 hJx : 𝒮.Red →+* S) := by
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, hNonvanishing3⟩ := hn α
      refine π.covers S _ α ?_
      show IsUnit (liftToReduced π x hx.1 hJx (𝒮.red _))
      rw [hCover51, hNonvanishing3, map_nsmul, nsmul_eq_mul, ← map_natCast (algebraMap k S)]
      exact ((Ne.isUnit hn).map _).mul hα
    have hEvalW : ∀ f, aeval x (𝒞.W (π.index f)) = liftToReduced π x hx.1 hJx (𝒮.red (𝒮.jacobian f)) :=
      fun f => by rw [π.jacobianEq, hCover51]
    refine ⟨fun l φ e => ?_, fun δ hδ l φ φ' e => ?_, fun ξ l φ e E₀ => ?_,
      fun v hWitness a φ E₀ hu hE0Prop hLin l => ?_⟩
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        rw [sum_aeval_lin_eq_sum_lift π hx.1 hJx hP l f e (fun c => x (.inl c) ^ p)]
        have := congrArg (liftToReduced π x hx.1 hJx) (hW l f e).2.2
        simpa only [map_sum, map_mul, map_pow, map_zero, π.frame_eq, hCover51, aeval_X] using this
      · simp [transportedSystem_lin_off π hφ]
    · have hDeltaBase : ∀ G, δ (baseLift2 π (π.toBase G)) = δ G := fun G =>
        deriv_eq_of_toBase_eq π hx.1 hδ (toBase_baseLift π _)
      by_cases hφ' : ∃ f', π.index f' = φ'
      · obtain ⟨f', rfl⟩ := hφ'
        by_cases hφ : ∃ f, π.index f = φ
        · obtain ⟨f, rfl⟩ := hφ
          have hCover := hX S _ _ hcov (isPDerivation_comp_baseLift π hx.1 hJx hδ) l f f' e
          simp only [RingHom.coe_coe, π.frame_eq, hDeltaBase] at hCover
          rw [transportedSystem_value π hx.1 hJx hP₀ hP, transportedSystem_value π hx.1 hJx hP₀ hP, hEvalW, hEvalW]
          exact hCover
        · rw [transportedSystem_value_off π hφ, aeval_W_eq_zero_of_not_index π hx.1 hJx hφ, zero_pow hp0, zero_mul, mul_zero]
      · rw [transportedSystem_value_off π hφ', aeval_W_eq_zero_of_not_index π hx.1 hJx hφ', zero_pow hp0, zero_mul, mul_zero]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have h1 : aeval x (𝓗.D E₀) ^ p * liftToReduced π x hx.1 hJx (P₀ l f e) =
            ∑ j, 𝓗.coordinate8 x E₀ e j ^ p * liftToReduced π x hx.1 hJx (P₀ l f (E₀ j)) := by
          have := congrArg (liftToReduced π x hx.1 hJx) (hC l f e E₀).1
          simpa only [map_mul, map_pow, map_sum, ConePolynomialData.indeterminateValues2, Fin.cast_refl, Function.comp_id,
            hCover51, ConePolynomialData.coordinate8] using this
        have h2 : ∀ i, aeval x (𝓗.D E₀) ^ p * liftToReduced π x hx.1 hJx (P l f e i) =
            ∑ j, 𝓗.coordinate8 x E₀ e j ^ p * liftToReduced π x hx.1 hJx (P l f (E₀ j) i) := fun i => by
          have := congrArg (liftToReduced π x hx.1 hJx) ((hC l f e E₀).2 i)
          simpa only [map_mul, map_pow, map_sum, ConePolynomialData.indeterminateValues2, Fin.cast_refl, Function.comp_id,
            hCover51, ConePolynomialData.coordinate8] using this
        simp only [transportedSystem_value π hx.1 hJx hP₀ hP, mul_add, Finset.sum_add_distrib]
        rw [h1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, h2 i]
      · simp [transportedSystem_value_off π hφ]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have hmul : ∀ a b, directionalDerivativeAddHom π v hWitness (a * b) =
            (liftToReduced π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red a) * directionalDerivativeAddHom π v hWitness b +
              (liftToReduced π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red b) * directionalDerivativeAddHom π v hWitness a := by
          intro a b
          obtain ⟨G, rfl⟩ := π.quotientSurjective a
          obtain ⟨H, rfl⟩ := π.quotientSurjective b
          rw [← map_mul π.toBase G H, tangent_toBase, tangent_toBase, tangent_toBase, directionalDerivative_mul2]
          show _ = liftToReduced π x hx.1 hJx _ * _ + liftToReduced π x hx.1 hJx _ * _
          rw [hCover51, hCover51]
        have hunit : IsUnit ((liftToReduced π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red
            ((𝓗.indeterminateValues2 rfl π.toBase).t a * 𝒮.jacobian f * (𝓗.indeterminateValues2 rfl π.toBase).D E₀))) := by
          simpa only [RingHom.coe_coe, map_mul, ConePolynomialData.indeterminateValues2, Fin.cast_refl, Function.comp_id,
            π.jacobianEq, hCover51, aeval_X, mul_assoc] using hu
        have HF := hF S _ (directionalDerivativeAddHom π v hWitness) hcov hmul a f E₀ hunit hE0Prop (fun e' => by
          simpa only [RingHom.coe_coe, ConePolynomialData.indeterminateValues2, hCover51, tangent_toBase, directionalDerivative_X,
            ConePolynomialData.relationPairing] using hLin e') l
        simp only [π.frame_eq, tangent_toBase, directionalDerivative_X, mul_assoc, ← Finset.mul_sum,
          RingHom.coe_coe] at HF
        simp only [mul_assoc, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) HF
        rw [sum_aeval_lin_eq_sum_lift π hx.1 hJx hP l f e (fun c => v (.inl c) ^ p)]
      · simp [transportedSystem_lin_off π hφ]
  · have hJx := aeval_eq_zero_of_mem_fiberIdeal (hRootHomog.trans (Algebra.algebraMap_self_apply ω).symm)
    have hCover51 := liftHom_red_toBase π hx.1 hJx
    by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, hNonvanishing3⟩ := hn α
      have hreg := (π.regular (liftToReduced π x hx.1 hJx) α (by
        rw [hCover51, hNonvanishing3, map_nsmul, nsmul_eq_mul]; exact mul_ne_zero hn hα.ne_zero)).1
      have hRankApplied := hR k _ f E₀ (ξ ∘ π.final_consequence f) hreg (by
        simpa only [RingHom.coe_coe, map_mul, π.jacobianEq, hCover51, ConePolynomialData.indeterminateValues2, Fin.cast_refl,
          Function.comp_id] using hE0Spec)
      simp only [transportedSystem_value π hx.1 hJx hP₀ hP]
      simp only [RingHom.coe_coe, Function.comp_apply] at hRankApplied
      exact hRankApplied
    · exact (hE0Spec (by rw [map_mul, aeval_W_eq_zero_of_not_index π hx.1 hJx hφ, zero_mul])).elim

end columnExchangeOfGoodReduction

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
