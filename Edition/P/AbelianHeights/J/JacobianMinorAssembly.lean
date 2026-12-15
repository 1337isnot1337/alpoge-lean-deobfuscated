/- Reading edition
Combines a local uniformizer, a nonvanishing minor from kernel rank, and a nonvanishing
partial derivative of primes to show relations have a Jacobian minor outside the prime
ideal.
-/

module
public import P.AbelianHeights.D.DirectionalDerivativeCalculus

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor

open MvPolynomial Module Fintype

theorem exists_monic_relation_of_integral2 {κ σ K : Type} [Field K] [CharZero K] (z : κ → K) (t : σ → κ)
    (hind : AlgebraicIndependent ℚ (z ∘ t)) (k : κ) (hk : IsIntegral (Specialization12.rationalAdjoin (z ∘ t)) (z k)) :
    ∃ G : Polynomial (MvPolynomial σ ℚ), G.Monic ∧
      aeval z ((G.map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom).eval (X k)) = 0 := by
  obtain ⟨p, hpProp, hp⟩ := hk
  have hmem : ∀ g, aeval (z ∘ t) g ∈ Specialization12.rationalAdjoin (z ∘ t) := fun g => by
    rw [Specialization12.rationalAdjoin, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  let evalRestrict : MvPolynomial σ ℚ →ₐ[ℚ] Specialization12.rationalAdjoin (z ∘ t) := (aeval (z ∘ t)).codRestrict _ hmem
  have hsurj : Function.Surjective evalRestrict := by
    rintro ⟨c, hc⟩
    rw [Specialization12.rationalAdjoin, Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨g, rfl⟩ := hc
    exact ⟨g, rfl⟩
  have hinj : Function.Injective evalRestrict := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.mp hind) (congrArg Subtype.val h)
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective evalRestrict.toRingHom hsurj p
  refine ⟨G, Polynomial.monic_of_injective hinj hpProp, ?_⟩
  have key : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom.comp
      (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom =
      (algebraMap (Specialization12.rationalAdjoin (z ∘ t)) K).comp evalRestrict.toRingHom := by
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    rfl
  have h1 := map_eval_map_comp (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom
    (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom G (X k)
  have h2 : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom (X k) = z k := by simp
  have h3 : ((G.map evalRestrict.toRingHom).map (algebraMap (Specialization12.rationalAdjoin (z ∘ t)) K)).eval (z k) = 0 := by
    rw [Polynomial.eval_map]; exact hp
  rw [key, ← Polynomial.map_map, h2, h3] at h1
  exact h1

theorem aeval_X_eq_map_intCast {κ : Type} (p : MvPolynomial κ ℤ) :
    aeval (R := ℤ) (X : κ → MvPolynomial κ ℚ) p = map (Int.castRingHom ℚ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

theorem prime_avoids_jacobian_minor_of_parts (hA : LocalUniformizerExists) (hB : NonvanishingMinorExists) (hC : PrimeNotDividesPartial) :
    primeAvoidsJacobianMinor := by
  intro K κ μ σ _ _ _ _ _ z t rel q f hind hint hclosed hRelKer hq hle hf hcomap
  classical
  haveI := hq
  set φ : MvPolynomial κ ℚ →+* q.ResidueField := algebraMap _ _ with hPhiEq4
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := fun x => Ideal.algebraMap_residueField_eq_zero
  haveI : CharZero q.ResidueField := charZero_of_injective_ringHom (φ.comp C).injective
  have htInj : Function.Injective t := hind.injective.of_comp
  obtain ⟨π, hPiMem, hπ⟩ := hA K κ σ z t q f hind hint hclosed hq hle hf hcomap
  obtain ⟨pivotIdx, hj0⟩ := hC σ f hf
  set r : μ → κ → q.ResidueField := fun i j => φ (pderiv j (map (Int.castRingHom ℚ) (rel i))) with hr
  let S : Submodule q.ResidueField (κ → q.ResidueField) :=
    { carrier := {v | ∀ i, ∑ j, r i j * v j = 0}
      add_mem' := fun {a b} ha hb i => by
        simp only [Set.mem_setOf_eq] at ha hb
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c a ha i => by
        simp only [Set.mem_setOf_eq] at ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha i, mul_zero] }
  have hSpanLe : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ≤ q := by
    rw [← hRelKer]; exact hle
  have hDerivKer : ∀ v ∈ S, ∀ a ∈ RingHom.ker (aeval (R := ℚ) z), directionalDeriv4 φ v a = 0 := by
    intro v hWitness a ha
    rw [hRelKer] at ha
    refine directional_deriv_eq_zero_of_mem_span φ v hφ _ ?_ hSpanLe ha
    rintro _ ⟨i, rfl⟩
    exact hWitness i
  have absHeight_mul_le : ∀ a ∈ q, ∃ c, ∀ v ∈ S, directionalDeriv4 φ v a = c * directionalDeriv4 φ v π := by
    intro a ha
    obtain ⟨s, hs, b, hbEq⟩ := hπ a ha
    have hs0 : φ s ≠ 0 := fun h => hs ((hφ s).1 h)
    refine ⟨φ b / φ s, fun v hWitness => ?_⟩
    have h0 := hDerivKer v hWitness _ hbEq
    rw [directional_deriv_sub4, directional_deriv_mul3, directional_deriv_mul3, (hφ a).2 ha, (hφ π).2 hPiMem] at h0
    field_simp
    linear_combination h0
  have hfq : rename t f ∈ q := by
    have : f ∈ q.comap (rename t) := hcomap ▸ Ideal.mem_span_singleton_self f
    exact this
  obtain ⟨c, hc⟩ := absHeight_mul_le _ hfq
  let Ψ : (κ → q.ResidueField) →ₗ[q.ResidueField] (Option σ → q.ResidueField) :=
    { toFun := fun v o => o.elim (directionalDeriv4 φ v π) (fun j => v (t j))
      map_add' := fun a b => by
        funext o; cases o <;> simp [directionalDeriv4, mul_add, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext o; cases o <;> simp [directionalDeriv4, Finset.mul_sum, mul_left_comm] }
  let ℓ : (Option σ → q.ResidueField) →ₗ[q.ResidueField] q.ResidueField :=
    { toFun := fun w => ∑ j, φ (rename t (pderiv j f)) * w (some j) - c * w none
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun x a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring }
  have hEllPsi : ∀ v ∈ S, ℓ (Ψ v) = 0 := by
    intro v hWitness
    show ∑ j, φ (rename t (pderiv j f)) * v (t j) - c * directionalDeriv4 φ v π = 0
    rw [← directional_deriv_rename2, hc v hWitness, sub_self]
  have hinj : ∀ v ∈ S, Ψ v = 0 → v = 0 := by
    intro v hWitness h0
    have hDerivPi : directionalDeriv4 φ v π = 0 := congr_fun h0 none
    have hvt : ∀ j, v (t j) = 0 := fun j => congr_fun h0 (some j)
    have hDerivQ : ∀ a ∈ q, directionalDeriv4 φ v a = 0 := fun a ha => by
      obtain ⟨c', hc'⟩ := absHeight_mul_le a ha
      rw [hc' v hWitness, hDerivPi, mul_zero]
    have hDerivRename : ∀ g, directionalDeriv4 φ v (rename t g) = 0 := fun g => by
      rw [directional_deriv_rename2]; simp [hvt]
    funext k
    obtain ⟨G, hGMonic, hGEval⟩ := exists_monic_relation_of_integral2 z t hind k (hint k)
    set ρ := (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom with hρ
    have hGEvalPhi : (G.map (φ.comp ρ)).eval (φ (X k)) = 0 := by
      rw [← map_eval_map_comp]; exact (hφ _).2 (hle (RingHom.mem_ker.2 hGEval))
    obtain ⟨H, hHSpec, hHEval⟩ := exists_simple_root_polynomial (φ.comp ρ) (φ (X k)) G (hGMonic.map _).ne_zero hGEvalPhi
    have hd := directional_deriv_eval_map φ v ρ (fun g => hDerivRename g) (X k) H
    have hHEvalMem : (H.map ρ).eval (X k) ∈ q := (hφ _).1 (by rw [map_eval_map_comp]; exact hHSpec)
    have hDerivNe : φ ((H.map ρ).derivative.eval (X k)) ≠ 0 := by
      rw [Polynomial.derivative_map, map_eval_map_comp]; exact hHEval
    rw [hDerivQ _ hHEvalMem, directional_deriv_X2] at hd
    exact (mul_eq_zero.1 hd.symm).resolve_left hDerivNe
  have hdim : finrank q.ResidueField S ≤ card σ := by
    let psiRestrict2 := Ψ.domRestrict S
    have hInj : Function.Injective psiRestrict2 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj w.1 w.2 hw)
    have hrange : LinearMap.range psiRestrict2 ≤ LinearMap.ker ℓ := by
      rintro _ ⟨w, rfl⟩
      exact hEllPsi w.1 w.2
    have hlt : LinearMap.ker ℓ ≠ ⊤ := by
      intro h
      have hmem : (Pi.single (some pivotIdx) 1 : Option σ → q.ResidueField) ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have hEllSingle : ℓ (Pi.single (some pivotIdx) 1) = φ (rename t (pderiv pivotIdx f)) := by
        show ∑ j, φ (rename t (pderiv j f)) * (Pi.single (some pivotIdx) 1 : Option σ → q.ResidueField) (some j) -
          c * (Pi.single (some pivotIdx) 1 : Option σ → q.ResidueField) none = _
        rw [Finset.sum_eq_single pivotIdx (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
      rw [hEllSingle, hφ] at hmem
      apply hj0
      have : pderiv pivotIdx f ∈ q.comap (rename t) := hmem
      rw [hcomap, Ideal.mem_span_singleton] at this
      exact this
    have h1 := LinearMap.finrank_range_of_inj hInj
    have h2 := Submodule.finrank_mono hrange
    have h3 := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h3
    omega
  obtain ⟨B, e, hcard, hBSpec⟩ := hB q.ResidueField κ μ r (card σ) S
    (Fintype.card_le_of_injective t htInj) (fun v hWitness => hWitness) hdim
  refine ⟨B, e, hcard, fun hmem => hBSpec ?_⟩
  have h := (hφ _).2 hmem
  rw [RingHom.map_det] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp only [r, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, pderiv_map]
  congr 1
  exact (aeval_X_eq_map_intCast _).symm

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor
