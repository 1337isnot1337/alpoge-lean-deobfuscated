/- Reading edition
Transfers identities from generic points to specialisations, establishes determinant and
row-value identities and a minor selection estimate, and combines six auxiliary statements
to prove the sections reduction.
-/

module
public import P.AbelianHeights.S.SpecializedKernelStatements
public import P.AbelianHeights.D.DerivationPointFormula
public import P.AbelianHeights.M.MinorSelectionValuationBound
public import P.AbelianHeights.S.SpecializedValuationBounds
public import P.AbelianHeights.L.LinearIndependenceNonzeroMinor

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SpecializedKernelBound

open MvPolynomial ArithmeticCore.V.Vojta Matrix Finset

section Transfer

variable {ι K S : Type} [Field K] [CommRing S] {w : ι → K} {x : ι → S}

theorem aeval_eq_of_specialises (hx : Specialises2 w x) {G H : MvPolynomial ι ℤ} (h : aeval w G = aeval w H) :
    aeval x G = aeval x H := by
  have := hx (G - H) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem exists_int_poly_of_mem_closure {a : K} (h : a ∈ Subring.closure (Set.range w)) :
    ∃ q : MvPolynomial ι ℤ, aeval w q = a := by
  have h' : a ∈ Algebra.adjoin ℤ (Set.range w) := by rw [Algebra.adjoin_int]; exact h
  rw [Algebra.adjoin_range_eq_range_aeval] at h'
  obtain ⟨q, hq⟩ := h'
  exact ⟨q, hq⟩

theorem exists_inverse_poly_of_closure_unit {F : MvPolynomial ι ℤ} (h : IsClosureUnit w (aeval w F)) :
    ∃ q : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises2 w x → aeval x F * aeval x q = 1 := by
  obtain ⟨q, hq⟩ := exists_int_poly_of_mem_closure h.2
  refine ⟨q, fun x hx => ?_⟩
  have := aeval_eq_of_specialises hx (G := F * q) (H := 1) (by rw [map_mul, hq, map_one, mul_inv_cancel₀ h.1])
  simpa using this

end Transfer

theorem aeval_det5 {ι R S n : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (x : ι → S) (M : n → n → MvPolynomial ι R) :
    aeval x (Matrix.of M).det = (Matrix.of fun i j => aeval x (M i j)).det := by
  rw [AlgHom.map_det]; rfl

theorem sum_ite_frame_eq {E S : Type} [Fintype E] [DecidableEq E] [CommRing S] {g : ℕ} (fr : Fin g → E) (a : Fin g → S)
    (F : E → S) : ∑ e, (∑ j, if fr j = e then a j else 0) * F e = ∑ j, a j * F (fr j) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem linearIndependent_scaled_combination {K L : Type} [Field K] {g r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g)
    (v : Fin g → L → K) (hWitness : LinearIndependent K v) (M : Fin r → Fin g → K)
    (hM : ∀ i i', M i (σ (.inl i')) = if i = i' then 1 else 0) (c : K) (hc : c ≠ 0) :
    LinearIndependent K fun i l => c * ∑ j, M i j * v j l := by
  rw [Fintype.linearIndependent_iff] at hWitness ⊢
  intro a ha i'
  have hsum : ∀ l, ∑ j, (c * ∑ i, a i * M i j) * v j l = ∑ i, a i * (c * ∑ j, M i j * v j l) := fun l => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ j, (c * ∑ i, a i * M i j) • v j = 0 := by
    funext l
    have := congr_fun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [hsum l, this]
  have h2 := hWitness _ h1 (σ (.inl i'))
  simp only [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

section Aux5

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : ConePolynomialData 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] {w : ι → K} (Λ : TangentSpecialization2 𝓗 σ w τ) {S : Type} [CommRing S] {x : ι → S}

include Λ in
theorem specialised_point_satisfies_relations (hx : Specialises2 w x) : ∀ G ∈ 𝒞.I, aeval (x ∘ Λ.point) G = 0 := fun G hG => by
  rw [← aeval_rename]
  exact hx _ (by rw [aeval_rename]; exact Λ.relations G hG)

theorem specialised_tangent_in_cone (hx : Specialises2 w x) (t : τ) : ConePolynomialData.IsConeTangent 𝒞 (x ∘ Λ.point) (x ∘ Λ.tangent t) := by
  intro G hG
  have := aeval_eq_of_specialises hx (G := ∑ l, X (Λ.tangent t l) * rename Λ.point (pderiv l G)) (H := 0)
    (by simpa [aeval_rename] using Λ.isTangent t G hG)
  simpa [aeval_rename] using this

theorem specialised_kernel_condition (hx : Specialises2 w x) {a : 𝒞.θ}
    (hKernelEq : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.relationPairing (w ∘ Λ.point) a (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    (i : Fin r) (t : τ) (e : 𝓗.E) :
    ∑ j, x (Λ.ν i j) * 𝓗.relationPairing (x ∘ Λ.point) a (x ∘ Λ.tangent t) (Λ.frame j) e = 0 := by
  have := aeval_eq_of_specialises hx (G := ∑ j, X (Λ.ν i j) * ∑ c, rename Λ.point (𝓗.R a (Λ.frame j) e c) * X (Λ.tangent t (.inl c)))
    (H := 0) (by simpa [aeval_rename, ConePolynomialData.relationPairing] using hKernelEq i t e)
  simpa [aeval_rename, ConePolynomialData.relationPairing] using this

theorem specialised_int_value (hx : Specialises2 w x) {i : ι} {n : ℤ} (h : w i = n) : x i = n := by
  simpa using aeval_eq_of_specialises hx (G := X i) (H := C n) (by simpa using h)

theorem specialised_split_entries (hx : Specialises2 w x) (i i' : Fin r) : x (Λ.ν i (σ (.inl i'))) = if i = i' then 1 else 0 := by
  have h := Λ.split i i'
  split_ifs at h ⊢
  · exact_mod_cast specialised_int_value hx (n := 1) (by simpa using h)
  · exact_mod_cast specialised_int_value hx (n := 0) (by simpa using h)

theorem specialised_target_eq (hx : Specialises2 w x) (q : (Fin g → 𝓗.E) × 𝒞.Φ) :
    x (Λ.target q) = aeval (x ∘ Λ.point) (𝓗.D q.1 * 𝒞.W q.2 ^ r) := by
  rw [← aeval_rename]
  simpa using aeval_eq_of_specialises hx (G := X (Λ.target q)) (H := rename Λ.point (𝓗.D q.1 * 𝒞.W q.2 ^ r))
    (by simpa [aeval_rename] using Λ.target_eq q)

theorem specialised_u_det_identity (hx : Specialises2 w x) (I : Fin k → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ k * x (Λ.u I) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => Sum.elim (fun i => x ∘ Λ.ν i)
        (fun i => 𝓗.coordinate8 (x ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S), aeval y ((rename Λ.point (𝓗.D Λ.frame)) ^ k * X (Λ.u I)) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ k * y (Λ.u I) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i j => X (Λ.ν i j))
        (fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (I i)))) i (σ j)).det) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i => y ∘ Λ.ν i)
        (fun i => 𝓗.coordinate8 (y ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, aeval_det5, aeval_rename]
    congr 2
    ext i j
    rcases i with i | i <;> simp [aeval_rename, ConePolynomialData.coordinate8]
  rw [← (key x).1, ← (key x).2]
  exact aeval_eq_of_specialises hx (by rw [(key w).1, (key w).2]; exact Λ.u_eq I)

end Aux5

section HasWeightedFrobeniusRelations

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : ConePolynomialData 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] [Fintype τ] {w : ι → K} (Λ : TangentSpecialization2 𝓗 σ w τ) {p : ℕ} [Fact p.Prime]

theorem specialised_frame_det_identity [CharZero K] (hL : 𝓗.BoxEstimates) (hopen : 𝓗.InOpenLocus (w ∘ Λ.point)) {S : Type} [CommRing S] {x : ι → S}
    (hx : Specialises2 w x) (E : Fin g → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (x ∘ Λ.point) (𝓗.D E) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => 𝓗.coordinate8 (x ∘ Λ.point) Λ.frame (E i) j).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S),
      aeval y (rename Λ.point (𝓗.D Λ.frame) ^ g * rename Λ.point (𝓗.D E)) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (y ∘ Λ.point) (𝓗.D E) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) *
        (Matrix.of fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (E i)))).det) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => 𝓗.coordinate8 (y ∘ Λ.point) Λ.frame (E i) j).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, aeval_det5, aeval_rename]
    simp [aeval_rename, ConePolynomialData.coordinate8]
  rw [← (key x).1, ← (key x).2]
  exact aeval_eq_of_specialises hx (by rw [(key w).1, (key w).2]; exact (hL K _ hopen).1 Λ.frame E)

theorem restricted_cone_derivation {S : Type} [Field S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hδ : IsConeDerivation p (Specialization12.differenceChartEquations w) x δ) :
    IsConeDerivation p 𝒞.I (x ∘ Λ.point) fun G => δ (rename Λ.point G) := by
  refine ⟨?_, fun G hG => hδ.2 _ ?_⟩
  · have h := hδ.1.comp (rename Λ.point : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ι ℤ).toRingHom
    have e : (aeval (x ∘ Λ.point) : MvPolynomial _ ℤ →ₐ[ℤ] S).toRingHom =
        (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.comp (rename Λ.point).toRingHom :=
      RingHom.ext fun G => by simp [aeval_rename]
    rw [e]
    exact h
  · show aeval w (rename Λ.point G) = 0
    rw [aeval_rename]
    exact Λ.relations G hG

def row (P : 𝓗.LinearRelationSystem (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (poly2 : MvPolynomial ι ℤ) (f₀ : 𝒞.Φ)
    (l : P.Label) (i : Fin r) : MvPolynomial ι (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) :=
  MvPolynomial.map (algebraMap ℤ _) poly2 ^ p * ∑ j, X (Λ.ν i j) ^ p * (rename Λ.point (P.const l f₀ (Λ.frame j)) +
    ∑ c, rename Λ.point (P.lin l f₀ (Λ.frame j) c) * MvPolynomial.map (algebraMap ℤ _) (ξ c))

theorem aeval_row (P : 𝓗.LinearRelationSystem (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (poly2 : MvPolynomial ι ℤ)
    (f₀ : 𝒞.Φ) (l : P.Label) (i : Fin r) {S : Type} [CommRing S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] (x : ι → S) :
    aeval x (row Λ P ξ poly2 f₀ l i) = aeval x poly2 ^ p *
      ∑ j, x (Λ.ν i j) ^ p * P.value2 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) := by
  simp [row, ConePolynomialData.LinearRelationSystem.value2, aeval_rename, aeval_map_algebraMap]

theorem row_value_independent_of_lift (P : 𝓗.LinearRelationSystem (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (f₀ : 𝒞.Φ) {a₀ : 𝒞.θ}
    (hKernelEq : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.relationPairing (w ∘ Λ.point) a₀ (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    {S : Type} [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hx : Specialises2 w x) (hDetCoord : P.ValidAt p (x ∘ Λ.point))
    (hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)))
    (hξ : ∀ c, δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p)
    (l : P.Label) (i : Fin r) :
    ∑ j, x (Λ.ν i j) ^ p * P.value2 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) =
      ∑ j, x (Λ.ν i j) ^ p * P.value2 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ (Λ.frame j) := by
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S).injective p
  have hFrameSum : ∀ t, ∑ j, x (Λ.ν i j) ^ p *
      ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    intro t
    have h := hDetCoord.flat (x ∘ Λ.tangent t) (specialised_tangent_in_cone Λ hx t) a₀ f₀ Λ.frame hu
      (fun e => ∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0)
      (fun e' => by rw [sum_ite_frame_eq]; exact specialised_kernel_condition Λ hx hKernelEq i t e') l
    have hz : ∀ e, (∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0) ^ p =
        ∑ j, if Λ.frame j = e then x (Λ.ν i j) ^ p else 0 := fun e => by
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun j _ => by
        split_ifs
        · rfl
        · exact zero_pow (Fact.out : p.Prime).ne_zero
    simp only [hz, mul_assoc, ← Finset.mul_sum] at h
    rw [sum_ite_frame_eq] at h
    exact h
  have hFrameSumEq : ∑ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    have e : ∀ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p =
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * (x (Λ.ν i j) ^ p *
          ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p) := fun j => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hFrameSum]
  rw [show (fun c => δ (X (Λ.point (.inl c)))) = fun c => aeval x (ξ c) +
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p from funext hξ]
  simp only [ConePolynomialData.LinearRelationSystem.value2, mul_add, Finset.sum_add_distrib]
  rw [hFrameSumEq, add_zero]

end HasWeightedFrobeniusRelations

theorem valuation_minor_selection (hB : MinorSelectionBound) {S : Type} [Field S] (O : ValuationSubring S) {r k g : ℕ}
    (σ : Fin r ⊕ Fin k ≃ Fin g) {RowIndex2 ExponentVector : Type} (p : ℕ) [Fact p.Prime] [CharP S p] (V twistedV : RowIndex2 → ExponentVector → S)
    (fr E : Fin g → ExponentVector) (nu : Fin r → Fin g → S) (coord : ExponentVector → Fin g → S) (U : (Fin k → ExponentVector) → S)
    (W₀ scaleW2 invW D₀ invD coordDet T β : S) (col : Fin r → RowIndex2) (minorEntries : Fin r → Fin r → S)
    (hW : W₀ * invW = 1) (hD : D₀ * invD = 1) (hFrobRel2 : ∀ l e, scaleW2 ^ p * V l e = W₀ ^ p * twistedV l e)
    (hR : ∀ i i', minorEntries i i' = invW ^ p * ∑ j, nu i j ^ p * V (col i') (fr j))
    (hCramer2 : ∀ l e, D₀ ^ p * twistedV l e = ∑ j, coord e j ^ p * twistedV l (fr j))
    (hValBound15 : ∀ l e, O.valuation (twistedV l e) ≤ O.valuation β)
    (hDetCoord : D₀ ^ g * coordDet = D₀ * (Matrix.of fun i j => coord (E i) j).det)
    (hu : ∀ I, D₀ ^ k * U I = D₀ * (Matrix.of fun i j => Sum.elim nu (fun i => coord (I i)) i (σ j)).det)
    (hT : T = coordDet * scaleW2 ^ r) :
    ∃ I : Fin k → ExponentVector, O.valuation ((Matrix.of minorEntries).det * T ^ p) ≤ O.valuation (U I ^ p * β ^ r) := by
  have hWp : (W₀ * invW) ^ p = 1 := by rw [hW, one_pow]
  have hPowP : (D₀ * invD) ^ p = 1 := by rw [hD, one_pow]
  have hPowG : (D₀ * invD) ^ g = 1 := by rw [hD, one_pow]
  have hPowK : (D₀ * invD) ^ k = 1 := by rw [hD, one_pow]
  have hScaledFullSum : ∀ l e, invW ^ p * scaleW2 ^ p * V l e = twistedV l e := fun l e => by
    linear_combination invW ^ p * hFrobRel2 l e + twistedV l e * hWp
  have frob : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : n → n → S),
      (Matrix.of fun i j => M i j ^ p).det = (Matrix.of M).det ^ p := fun M => by
    calc (Matrix.of fun i j => M i j ^ p).det = ((frobenius S p).mapMatrix (Matrix.of M)).det := by
          congr 1
      _ = frobenius S p (Matrix.of M).det := (RingHom.map_det _ _).symm
      _ = _ := frobenius_def _ _
  let A : Fin r → Fin g → S := fun i j => twistedV (col i) (fr j)
  let ν' : Fin r → Fin g → S := fun i j => nu i j ^ p
  let h : Fin g → Fin g → S := fun j' j => (invD * coord (E j') j) ^ p
  have hDotEq : ∀ i e, A i ⬝ᵥ h e = twistedV (col i) (E e) := by
    intro i e
    simp only [A, h, dotProduct, mul_pow]
    have := hCramer2 (col i) (E e)
    calc ∑ j, twistedV (col i) (fr j) * (invD ^ p * coord (E e) j ^ p) =
          invD ^ p * ∑ j, coord (E e) j ^ p * twistedV (col i) (fr j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = twistedV (col i) (E e) := by rw [← this]; linear_combination twistedV (col i) (E e) * hPowP
  obtain ⟨E₂, hE2Spec⟩ := hB S O r k g σ ν' A h β fun i e => by rw [hDotEq]; exact hValBound15 _ _
  refine ⟨E ∘ E₂, ?_⟩
  have hDetPow : (Matrix.of h).det = (invD * coordDet) ^ p := by
    rw [show Matrix.of h = Matrix.of fun j' j => (invD * coord (E j') j) ^ p from rfl, frob]
    congr 1
    have := det_mul_column (fun _ : Fin g => invD) (Matrix.of fun i j => coord (E i) j)
    simp only [of_apply] at this
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linear_combination (-invD ^ (g + 1)) * hDetCoord - invD ^ g * (Matrix.of fun i j => coord (E i) j).det * hD +
      invD * coordDet * hPowG
  have hDetPow2 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det = (invD * U (E ∘ E₂)) ^ p := by
    have e1 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)) = Matrix.of fun i j =>
        (Sum.elim (fun _ => (1 : S)) (fun _ => invD) i *
          Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)) ^ p := by
      ext i j; rcases i with i | i <;> simp [ν', h]
    rw [e1, frob]
    congr 1
    have := det_mul_column (Sum.elim (fun _ => (1 : S)) (fun _ : Fin k => invD))
      (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j))
    simp only [of_apply] at this
    rw [this, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (-invD ^ (k + 1)) * hu (E ∘ E₂) -
      invD ^ k * (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)).det * hD +
      invD * U (E ∘ E₂) * hPowK
  have hN : (scaleW2 ^ p) ^ r * (Matrix.of minorEntries).det = (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det := by
    rw [← det_transpose (Matrix.of fun i i' => A i ⬝ᵥ ν' i')]
    have := det_mul_column (fun _ : Fin r => scaleW2 ^ p) (Matrix.of minorEntries)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext i i'
    simp only [of_apply, transpose_apply, hR, A, ν', dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hScaledFullSum]; ring
  have lhs : (Matrix.of minorEntries).det * T ^ p =
      D₀ ^ p * ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det) := by
    rw [hDetPow, ← hN, hT]
    linear_combination (-((scaleW2 ^ p) ^ r * (Matrix.of minorEntries).det * coordDet ^ p)) * hPowP
  have rhs : U (E ∘ E₂) ^ p * β ^ r =
      D₀ ^ p * (β ^ r * (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det) := by
    rw [hDetPow2]
    linear_combination (-(U (E ∘ E₂) ^ p * β ^ r)) * hPowP
  rw [lhs, rhs, map_mul, map_mul]
  exact mul_le_mul' le_rfl hE2Spec

theorem reduction_of_auxiliary_criteria (hA : JetsHolomorphic) (hB : MinorSelectionBound) (hK : FiniteFieldValuationBound) (hC : WeightedValueBound)
    (hM : SimultaneousNonzeroLinearCombination) (hN : LinIndepNonzeroMinor) : SectionsReduction := by
  intro hMain 𝒞 g r k b s 𝓗 σ ι K τ _ _ _ _ w Λ hL hcol p _ hp d z hz
  obtain ⟨P, hwt, hPSpec, hrank⟩ := hcol p hp
  obtain ⟨ξ, hξ⟩ := hA hMain 𝒞 g r k 𝓗 σ ι K τ w Λ p
  obtain ⟨a₀, ha₀, hKernelEq⟩ := Λ.kernel
  obtain ⟨α, f₀, hunit⟩ := Λ.units
  rw [← aeval_rename] at hunit
  obtain ⟨q, hq⟩ := exists_inverse_poly_of_closure_unit hunit
  have hq' : ∀ {S : Type} [CommRing S] (x : ι → S), Specialises2 w x →
      aeval (x ∘ Λ.point) (𝓗.U α) * aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval x q = 1 := by
    intro S _ x hx
    have h := hq x hx
    simp only [map_mul, aeval_rename] at h
    exact h
  obtain ⟨poly2, hW⟩ : ∃ weightedWittMinor : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises2 w x →
      aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval x weightedWittMinor = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝓗.D Λ.frame) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  obtain ⟨detPoly, hD⟩ : ∃ IsUniformizingCoord : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises2 w x →
      aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x IsUniformizingCoord = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝒞.W f₀) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  have hopen : ∀ {S : Type} [CommRing S] (x : ι → S), Specialises2 w x → 𝓗.InOpenLocus (x ∘ Λ.point) := by
    intro S _ x hx
    exact ⟨specialised_point_satisfies_relations Λ hx, α, IsUnit.of_mul_eq_one
      (aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x q)
      (by linear_combination hq' x hx)⟩
  have hOpenPt : 𝓗.InOpenLocus (w ∘ Λ.point) := hopen w fun _ h => h
  have hDetEvalNe : ∀ j, aeval (z j ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame) ≠ 0 := by
    intro j h0
    have h1 := hq' (z j) (hz j)
    rw [map_mul] at h0
    have h2 : aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j ∘ Λ.point) (𝒞.W f₀) * aeval (z j ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval (z j) q = 0 := by
      linear_combination (aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j) q) * h0
    exact one_ne_zero (h1.symm.trans h2)
  have hli : ∀ j, LinearIndependent (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun i l => aeval (z j) (row Λ P ξ poly2 f₀ l i) := by
    intro j
    have h := linearIndependent_scaled_combination σ _
      (hrank (z j ∘ Λ.point) (hopen _ (hz j)) f₀ Λ.frame (hDetEvalNe j) fun c => aeval (z j) (ξ c))
      (fun i j' => z j (Λ.ν i j') ^ p)
      (fun i i' => by
        simp only [specialised_split_entries Λ (hz j)]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
      (aeval (z j) poly2 ^ p) (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (hW (z j) (hz j))))
    convert h using 1
    funext i l
    exact aeval_row Λ P ξ poly2 f₀ l i (z j)
  choose col hcol using fun j => hN _ _ r _ (hli j)
  have heval : ∀ j (F : MvPolynomial ι (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)), eval (z j) F = aeval (z j) F := fun j F => rfl
  obtain ⟨lam, hLamSpec⟩ := hM _ ι d (fun j => (Matrix.of fun i i' => row Λ P ξ poly2 f₀ (col j i') i).det) z
    fun j => by rw [heval, aeval_det5]; exact hcol j
  refine ⟨∑ j', C (lam j') * (Matrix.of fun i i' => row Λ P ξ poly2 f₀ (col j' i') i).det,
    fun j => by rw [← heval]; exact hLamSpec j, ?_⟩
  intro S _ _ O x δ a hx hδ hint hExists
  obtain ⟨E, f⟩ := hExists
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S).injective p
  have hFrameProp := restricted_cone_derivation Λ hδ
  have hDetCoord := hPSpec S (x ∘ Λ.point) (hopen x hx)
  have hXiApplied := hξ S x δ (CharP.cast_eq_zero S p) hx hδ
  have hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)) := by
    rw [specialised_int_value hx (n := 1) (by simpa using ha₀)]
    refine IsUnit.of_mul_eq_one (aeval (x ∘ Λ.point) (𝓗.U α) * aeval x q) ?_
    simp only [map_mul, Int.cast_one, one_mul]
    linear_combination hq' x hx
  have hValBound15 := hC 𝒞 g 𝓗 b p P hwt S O (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) a (specialised_point_satisfies_relations Λ hx)
    hDetCoord.euler hint
  have key : ∀ j, ∃ I : Fin k → 𝓗.E, O.valuation
      ((Matrix.of fun i i' => aeval x (row Λ P ξ poly2 f₀ (col j i') i)).det * x (Λ.target (E, f)) ^ p) ≤
      O.valuation (x (Λ.u I) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) := fun j =>
    valuation_minor_selection hB O σ p
      (fun l e => P.value2 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ e)
      (fun l e => P.value2 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f e)
      Λ.frame E (fun i j => x (Λ.ν i j)) (𝓗.coordinate8 (x ∘ Λ.point) Λ.frame) (fun I => x (Λ.u I))
      (aeval (x ∘ Λ.point) (𝒞.W f₀)) (aeval (x ∘ Λ.point) (𝒞.W f)) (aeval x poly2)
      (aeval (x ∘ Λ.point) (𝓗.D Λ.frame)) (aeval x detPoly) (aeval (x ∘ Λ.point) (𝓗.D E)) (x (Λ.target (E, f)))
      (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) (col j)
      (fun i i' => aeval x (row Λ P ξ poly2 f₀ (col j i') i)) (hW x hx) (hD x hx)
      (fun l e => by simpa only [rename_X] using hDetCoord.cross _ hFrameProp l f₀ f e)
      (fun i i' => by rw [aeval_row, row_value_independent_of_lift Λ P ξ f₀ hKernelEq hx hDetCoord hu hXiApplied])
      (fun l e => hDetCoord.cramer _ l f e Λ.frame) (fun l e => hValBound15 l f e) (specialised_frame_det_identity Λ hL hOpenPt hx E)
      (specialised_u_det_identity Λ hx) (by rw [specialised_target_eq Λ hx]; simp)
  choose I hI using key
  have hβ : (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r =
      x (Λ.point (.inl a)) ^ (p * (r * (𝒞.k₁ + 1)) + r * b) := by
    rw [← pow_mul]; congr 1; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨Λ.frame ∘ σ ∘ .inr, by simp⟩
  · obtain ⟨j₀, -, hj0Max⟩ := Finset.exists_max_image Finset.univ
      (fun j => O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine ⟨I j₀, ?_⟩
    simp only [Function.comp_apply, ← hβ]
    rw [map_sum, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul (aeval x), aeval_C, mul_assoc, Valuation.map_mul, aeval_det5]
    calc _ ≤ 1 * O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) :=
          mul_le_mul' (hK p S O (lam j)) (hI j)
      _ ≤ _ := by rw [one_mul]; exact hj0Max j (Finset.mem_univ _)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SpecializedKernelBound

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem sections_reduction : SectionsReduction :=
  SpecializedKernelBound.reduction_of_auxiliary_criteria SpecializedKernelBound.exists_chain_witnesses SpecializedKernelBound.minor_selection_bound SpecializedKernelBound.finite_field_valuation_le_one
    SpecializedKernelBound.weighted_value_valuation_bound SpecializedKernelBound.exists_simultaneously_nonzero_combination SpecializedKernelBound.exists_nonzero_minor_of_linIndep

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
