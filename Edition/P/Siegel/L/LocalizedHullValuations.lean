/- Reading edition
Defines a subring of elements made integral by unit multipliers from a fixed intermediate
field, proves it is local and contained in compatible valuation rings, and derives a
membership descent theorem.
-/

import P.Siegel.V.ValuationGaloisDescentBounds
import P.Siegel.L.LocalRingValuationDomination

set_option autoImplicit false

noncomputable section
namespace Siegel2.ValuationGaloisDescent
open Matrix Siegel2.uniformHeightOrSubspace
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def unitDenominatorSubring (E : IntermediateField (baseKernel T) L) (ev : integralClosureSubring T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ integralHull T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ integralHull T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, k1_2, k2, hLower8, hPowEq19⟩
    refine ⟨α * β, mul_mem h1 k1_2, mul_mem h2 k2, ?_, ?_⟩
    · rw [FrobeniusProjectiveFiltration.val_mul52 _ (FrobeniusProjectiveFiltration.rational_hull_of_integral h1) (FrobeniusProjectiveFiltration.rational_hull_of_integral k1_2), map_mul, h3, hLower8, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 hPowEq19
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, k1_2, k2, hLower8, hPowEq19⟩
    refine ⟨α * β, mul_mem h1 k1_2, mul_mem h2 k2, ?_, ?_⟩
    · rw [FrobeniusProjectiveFiltration.val_mul52 _ (FrobeniusProjectiveFiltration.rational_hull_of_integral h1) (FrobeniusProjectiveFiltration.rational_hull_of_integral k1_2), map_mul, h3, hLower8, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem k1_2 h4) (mul_mem h1 hPowEq19)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (integralHull T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (integralHull T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (baseKernel T) L} {ev : integralClosureSubring T →+* ℂ} {w : ValuationSubring ℂ}

lemma mem_localHull_of_unit_mul {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ integralHull T) : f ∈ unitDenominatorSubring E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [FrobeniusProjectiveFiltration.val_natCast2], h⟩
lemma mem_localHull_of_mem_hull {f : L} (h : f ∈ integralHull T) : f ∈ unitDenominatorSubring E ev w := mem_localHull_of_unit_mul (k := 1) (by simp) (by simpa using h)
lemma unitDenominatorSubring_le {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : IsValuationCompatible T E ev w O) : unitDenominatorSubring E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma valuation_le_of_mul_eq2 (h : ImportedModel S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ unitDenominatorSubring E ev w) (ha : a ∈ integralClosureSubring T)
    (hb : b ∈ integralClosureSubring T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [FrobeniusProjectiveFiltration.val_mul52 _ (FrobeniusProjectiveFiltration.rational_hull_of_integral h1) ha, FrobeniusProjectiveFiltration.val_mul52 _ (FrobeniusProjectiveFiltration.rational_hull_of_integral h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (valuation_val_le_one h w hw h4)
lemma valuation_lt_one_of_lt_one {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : IsValuationCompatible T E ev w O) {f : L} (hf : f ∈ unitDenominatorSubring E ev w)
    (hE : f ∈ E) (hq : f ∈ integralClosureSubring T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 h1 O hT))).trans_lt h0)
  rwa [FrobeniusProjectiveFiltration.val_mul52 _ (FrobeniusProjectiveFiltration.rational_hull_of_integral h1) hq, map_mul, h3, one_mul] at this
lemma isLocalRing_localHull_inf (h : ImportedModel S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(unitDenominatorSubring E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(unitDenominatorSubring E ev w ⊓ E.toSubring)) α, α ∈ integralHull T → α ∈ E → α * f ∈ integralHull T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have hAtZero3 : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ hAtZero3]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ hAtZero3))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (valuation_val_le_one h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(unitDenominatorSubring E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, FrobeniusProjectiveFiltration.val_sub19 _ (FrobeniusProjectiveFiltration.rational_hull_of_integral h1) (FrobeniusProjectiveFiltration.rational_hull_of_integral h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma galois_fixes_basis (σ : L ≃ₐ[baseKernel T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma coord_mem_of_over {O : ValuationSubring L} (hO : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma basis_mem_conj_valuationSubring {O : ValuationSubring L} (hO : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[baseKernel T] L)
    (i : Fin (n + 1)) : T i ∈ bracket2 O σ := by
  change σ (T i) ∈ O
  rw [galois_fixes_basis]; exact coord_mem_of_over hO i

variable [IsAlgClosed L] [FiniteDimensional (baseKernel T) E] {O : ValuationSubring L}
lemma mem_of_pow_mul_mem_of_galois (H : FrobeniusProjectiveFiltration.uniformApprox) (h : ImportedModel S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ unitDenominatorSubring E ev w)
    (ht : ∀ σ : L ≃ₐ[baseKernel T] L, IsValuationCompatible T E ev w (bracket2 O σ) → σ f ∈ O) : f ∈ unitDenominatorSubring E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : integralHull T →+* w := (ev.comp (Subring.inclusion fun _ => FrobeniusProjectiveFiltration.rational_hull_of_integral)).codRestrict w fun x => by
    have := valuation_val_le_one h w hw x.2
    rw [FrobeniusProjectiveFiltration.val_of_cleared_denominator _ (FrobeniusProjectiveFiltration.rational_hull_of_integral x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ integralHull T), (⟨a, ha⟩ : integralHull T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [FrobeniusProjectiveFiltration.val_of_cleared_denominator _ (FrobeniusProjectiveFiltration.rational_hull_of_integral ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (baseKernel T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (baseKernel T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, k1_2, k2, hLower8⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[baseKernel T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have exceptionRateNNReal : IsValuationCompatible T E ev w (bracket2 O σ) := fun a ha hArg c =>
        (hm a ha).1 (hι ⟨a, hArg⟩ ha (e ⟨a, hArg⟩ ▸ (valuation_comap_lt_one_iff O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 h1 _ (basis_mem_conj_valuationSubring hO σ) : α ∈ bracket2 O σ) (ht σ exceptionRateNNReal)
  refine ⟨β * α, mul_mem k1_2 h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact hLower8⟩
  rw [FrobeniusProjectiveFiltration.val_mul52 _ (FrobeniusProjectiveFiltration.rational_hull_of_integral k1_2) (FrobeniusProjectiveFiltration.rational_hull_of_integral h1), map_mul, h3, mul_one]
  exact le_antisymm (valuation_val_le_one h w hw k1_2) (not_lt.1 fun c => k2 ((hm _ k1_2).2 c))
lemma mem_localHull_of_factor_power (H : FrobeniusProjectiveFiltration.uniformApprox) (h : ImportedModel S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ unitDenominatorSubring E ev w) (hq : q ∈ unitDenominatorSubring E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ unitDenominatorSubring E ev w)
    (ht : ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ z) < 1 → IsValuationCompatible T E ev w (bracket2 O σ) → σ f ∈ O) : f ∈ unitDenominatorSubring E ev w := by
  refine mem_of_pow_mul_mem_of_galois H h hw hO hE (k := k) ?_ fun σ exceptionRateNNReal => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := unitDenominatorSubring_le (basis_mem_conj_valuationSubring hO σ) exceptionRateNNReal
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c exceptionRateNNReal
end

theorem local_hull_descent_theorem (H : FrobeniusProjectiveFiltration.uniformApprox) : valuationTransfer := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e hExtMem hEvalMem hAuxMem hO hN hw ht
  have x : ∀ i, ξ i ∈ unitDenominatorSubring E ev w := fun i => mem_localHull_of_unit_mul hN (h.hs i).1
  have q := FrobeniusProjectiveFiltration.aeval_mem _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have hPowNe := pow_ne_zero M z0
  have := mem_localHull_of_factor_power H h hw hO (x i₀) q e (div_mem hEvalMem (pow_mem hExtMem M)) (k := M)
    (by rw [mul_div_cancel₀ _ hPowNe]; exact mem_localHull_of_mem_hull hAuxMem) fun σ c exceptionRateNNReal => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c exceptionRateNNReal).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← galois_fixes_basis σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (unitDenominatorSubring_le (basis_mem_conj_valuationSubring hO σ) exceptionRateNNReal q))
  have r := valuation_le_of_mul_eq2 h hw this (FrobeniusProjectiveFiltration.rational_hull_of_integral hAuxMem) (pow_mem (coord_mem_integral_closure h i₀) M) (div_mul_cancel₀ _ hPowNe)
  rwa [FrobeniusProjectiveFiltration.valuation_pow2 _ (coord_mem_integral_closure h i₀), h.ev_eq_matrix_expression, map_pow] at r

theorem exists_finite_extension2 (hsu : BoundedGeneratorsOfTorsionField) (deg : BoundedDegreeAlgebraicRelations) (H : FrobeniusProjectiveFiltration.uniformApprox) (sys : AdaptedProfileScheme) : RelationTransferToFunctionField := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz exceptionRateNNReal ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := hsu g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, hValN⟩ := valuation_eq_one_of_mul_eq_one4 w.valuation (by simpa using valuation_natCast_le_one18 w.valuation 2) (valuation_natCast_le_one18 w.valuation N) hN
  have hValEqOne : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, hValN]; simp
  have hProdNe : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ unitDenominatorSubring (G.K T ξ) ev w := fun i => mem_localHull_of_unit_mul hValN (h.hs i).1
  have u1 : ∀ a, G.U a ∈ unitDenominatorSubring (G.K T ξ) ev w := fun a => mem_localHull_of_unit_mul hValEqOne (by push_cast; exact (hU a).1)
  have hUPrimeMemK : ∀ a, G.U' a ∈ unitDenominatorSubring (G.K T ξ) ev w := fun a => mem_localHull_of_unit_mul hValEqOne (by push_cast; exact (hU a).2)
  have hUMemT : ∀ a, G.U a ∈ integralClosureSubring T := fun a => mem_closure_of_nat_mul_mem2 hProdNe (by push_cast; exact (hU a).1)
  have hUPrimeMemT : ∀ a, G.U' a ∈ integralClosureSubring T := fun a => mem_closure_of_nat_mul_mem2 hProdNe (by push_cast; exact (hU a).2)
  have hXiMemK : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have hResult := coord_mem_integral_closure h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := valuation_lt_one_of_lt_one (coord_mem_of_over hO) exceptionRateNNReal (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (hUPrimeMemK _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (hXiMemK _) k) (e2 _))) (sub_mem (hUMemT y) (mul_mem (pow_mem (hResult _) k) (hUPrimeMemT _))) (hk y)
    rwa [FrobeniusProjectiveFiltration.val_sub19 _ (hUMemT y) (mul_mem (pow_mem (hResult _) k) (hUPrimeMemT _)), FrobeniusProjectiveFiltration.val_mul52 _ (pow_mem (hResult _) k) (hUPrimeMemT _),
      FrobeniusProjectiveFiltration.valuation_pow2 _ (hResult _), h.ev_eq_matrix_expression, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, hSpec, hq⟩ := mm
    refine ⟨N', s, hs, hSpec, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, hTy, hρ, -⟩ := D.ty
    obtain ⟨Q, -, hQDiv⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, hSysSpec⟩ := theta_scheme_and_arithmetic sys hl.ne_zero hτ n0
    have S1 : Scheme2 (2 * l) G.ζ G.U := scheme_of_injective_map G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have hNonvanish : arithmeticSubgroup (2 * l) G.U := fun a => (hSysSpec a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have hXiZNe : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.ev_eq_matrix_expression, c, FrobeniusProjectiveFiltration.val_zero2])
    have := isLocalRing_localHull_inf (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[baseKernel T] L // ∃ σ : L ≃ₐ[baseKernel T] L, upper_companion (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      IsValuationCompatible T (G.K T ξ) ev w (bracket2 O σ)}
    choose σ s1 s2 hBaseBlock using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, exceptionRateNNReal⟩⟩
    obtain ⟨η, D', k, hKPos, f, f1, f2, hAtZero3, hBound⟩ := jacobson_etale_lifts_localize S1 hNonvanish (by exact_mod_cast ho)
      (unitDenominatorSubring (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨mem_localHull_of_unit_mul (k := 2) (by simpa using v2) (by simpa using one_mem (integralHull T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      hXiZNe a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := theta_scaled_eq_root_mul sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, hTy c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, valuation_char_eq_one _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          valuation_eq_one_of_mul_eq_one7 V (hV ⟨x _, hXiMemK _⟩) (hV ⟨x _, hXiMemK _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => bracket2 O (σ i)) (fun i => le_trans inf_le_left (unitDenominatorSubring_le (basis_mem_conj_valuationSubring hO _) (hBaseBlock i)))
      (fun i => (valuation_comap_lt_one_iff O _ _).2 (s2 i)) (fun f k hf hi => by
        have hFMemK : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (hXiMemK I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k hXiZNe)] at this
        refine ⟨mem_localHull_of_factor_power H h hw hO (x _) (FrobeniusProjectiveFiltration.aeval_mem _ x Q) hQDiv hFMemK hf.1 fun ρ c t => ?_, hFMemK⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, hFMemK⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := unitDenominatorSubring_le (coord_mem_of_over hO) exceptionRateNNReal
    refine ⟨η, D', k, ⟨hKPos, ?_⟩, hq a η D' k ⟨hKPos, ?_⟩⟩
    · rw [← map_pow, ← hBound, map_mul, map_pow, valuation_eq_one_of_mul_eq_one7 O (le f1.1) (le f2.1) (mul_inv_cancel₀ hAtZero3), one_mul]
    · have hFirstMem := valuation_le_of_mul_eq2 h hw f1.1 (pow_mem (hUMemT _) D') (pow_mem (hResult _) k) hBound
      have hSecondMem := valuation_le_of_mul_eq2 h hw f2.1 (pow_mem (hResult I.z) k) (pow_mem (hUMemT ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← hBound, inv_mul_cancel_left₀ hAtZero3])
      have := le_antisymm hFirstMem hSecondMem
      rwa [FrobeniusProjectiveFiltration.valuation_pow2 _ (hUMemT _), FrobeniusProjectiveFiltration.valuation_pow2 _ (hResult _), h.ev_eq_matrix_expression, (gt.2 _).1, map_pow, map_pow] at this

end Siegel2.ValuationGaloisDescent
