/- Reading edition
Counts port preimages, proves arithmetic load and size inequalities, and combines routing
with lifted expansions to transfer an equality expansion with potential controlled by (16λ
+ 2)·|H|·Ψ.
-/

module

public import P.Auxiliary.P.ProductIndexFinishStep
import P.Auxiliary.R.RoutingThroughLocalFactorNetworks
import P.Auxiliary.P.PortEndpointLiftReduction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteGroupSums
variable {H D : Type} [Fintype H] [Fintype D]

lemma card_port_fiber_le (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | selectPort port p b = u} ≤ card H := by
  refine (card_le_card_of_injOn (fun p : (D × Bool) × H => cond b p.2 (port p.1))
    (fun _ _ => mem_univ _) fun p hp q hq h => ?_).trans card_univ.le
  have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  cases b
  exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h]

lemma sum_load_le {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := Finset.sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma arith_load_bound (cF baseCount2 m K : ℕ) :
    cF * ((baseCount2 + 11) * (m * (K + 1)) + 1) + (baseCount2 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((baseCount2 + 11) * m + 1) * (K + 1) := by
  nlinarith [Nat.zero_le (cF * K)]

lemma arith_sum_bound (a b c e f g B Y : ℕ) :
    a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by
  nlinarith [Nat.zero_le (a * Y)]

end FiniteGroupSums
open FiniteGroupSums

set_option maxHeartbeats 1600000 in
theorem product_step {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : HasBoundedTranslationRouting f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : ExpansionContext) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.withinBounds → 𝒜.k < 𝒜.km → HasTranslationFactorizations 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    HasBoundedEqualityExpansion 𝒜 c nR N (normalize_permutation_endpoints π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.budget c' ≤ 𝒜.nb →
    ∃ (pm : PointedDifferentialAlgebra G₁ G → H → Equiv.Perm X') (outerPerm : PointedDifferentialAlgebra G₁ G → Equiv.Perm H) (leftMap2 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      HasBoundedEqualityExpansion (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (normalize_permutation_endpoints fun k => fiberPerm ε (pm k) (outerPerm k)) (c' * (K + 1)) leftMap2 ∧
      card G₁ * card G * leftMap2 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hC⟩ := exists_routing hR (card_port_fiber_le port)
  choose level5 be hr hbe hsq hLiftedConstraints using hC
  obtain ⟨baseCount2, hConstantSpec, hE⟩ := shift_step fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (Sum.elim f₁ fl) baseCount2
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((baseCount2 + 11) * m + 1) + ((2 * card H + 2) * 11 +
    card H * (2 * β * card H + 1) * (2 * C) + baseCount2 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * (baseCount2 * (2 * C)))) +
    baseCount2 + cF + 3 +
    (4 * C + card G₁ * card G * cF) + 2 * card G * card H * card G * baseCount2 := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL hValid hk hEntropyBound hNLe hz hPsiAux hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, indexData, V, h1, hV, h2, h3, h4, h5⟩ := hNLe
  have hX' : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hT : (cF + 1) * ((baseCount2 + 11) * m + 1) * (K + 1) ≤ t * (K + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK1 := ((Nat.le_add_left _ _).trans (arith_load_bound cF baseCount2 m K)).trans_lt (hT.trans_lt hz)
  let al := fun o ω (p : (D × Bool) × H) => n p.1.1 (liftedPoint π' ε v o p) ω
  have hε : ∀ g : X → ℕ, ∑ o, ∑ f, g (ε (o, f)) = ∑ x, g x :=
    fun g => (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp g)
  have hStacked := fun k o => IsCheapDecodable.pi_family fun f => h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h => by simpa using sum_le_card_nsmul univ _ K fun i _ => h i
  have hHK : card H * K ≤ m * (K + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ K)
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ =>
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p => h4 _ _ _))).trans
      (by rw [hm]; nlinarith)
  have hB : ∀ κ, Good 𝒜.σ₁ indexData κ → ∑ k, ∑ x, n k x κ ≤ B := fun κ hκ => coeffAbsSum2 (h5 κ hκ) hPsiAux
  have hO : ∀ κ, Good 𝒜.σ₁ indexData κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ => by
    have : ∑ o, ∑ p, al o κ p = _ := sum_liftedPoint π' ε v fun k x => n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  obtain ⟨Λ₁, _, ce, ci, hP⟩ := lift_state port hL hStacked
    (fun k o ω => by linarith [hsum fun f => h4 k (ε (o, f)) ω, Nat.zero_le (baseCount2 * (m * (K + 1)))])
    hB h2
  have ho₂ := fun o => IsCheapDecodable.pi_family fun (p : (D × Bool) × H) => h3 p.1.1 (liftedPoint π' ε v o p)
  obtain ⟨Λ₂, _, μ, liftStep, hLiftProperty, hLiftBound⟩ := route_lift hLiftedConstraints ε (al := al) ho₂
    (fun o ω p => (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans
      (by omega))) (fun o ω => (hCK o ω).trans (by omega)) hO hP
  obtain ⟨R', extendedLabel, _, _, extendedStep, V', ι, μ', M, cm, hR', hV', hG, hZero, hSizeBound, hSqLe, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε indexData V _ (fun o κ => level5 (al o κ)) hLiftProperty _ ((2 * C + 1) * (B + card X)) hValid hk
      hEntropyBound hV
      (fun o => ((ho₂ o).map level5).mono (by omega))
      (fun o κ => (Nat.mul_le_mul_left baseCount2 ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (budget_mono (by omega))).trans hnb)
      (fun κ hκ => by
        have := sum_le_sum fun o (_ : o ∈ univ) => hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
        nlinarith [hO κ hκ, hX'])
      hLiftBound
  let extendedMap := fun o (ω : R' → F) (p : H × (G₁ ⊕ G)) =>
    p.2.elim (fun i => be (al o fun r => ω (ι r)) (p.1, i)) fun _ => M o ω
  have hb : ∀ o ω p, extendedMap o ω p ≤ baseCount2 * (C * (∑ q, al o (fun r => ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (hSizeBound o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  obtain ⟨totalBound, hxDef4⟩ : ∃ x : ℝ, x = (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (baseCount2 * (𝒜.z * 𝒜.σ₁)) := ⟨_, rfl⟩
  obtain ⟨pm, outerPerm, hPmSpec2, hPmSpec⟩ := hF (𝒜.next 1) X X' R' extendedLabel π' ε extendedStep V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun i => ω (ι i)) (fun k b j => μ' (μ (ce k b j))) extendedMap
    (fun v s => s.1.2.elim (fun i => μ' (liftStep v ((s.1.1, i), s.2))) fun i => cm v ((s.1.1, i), s.2))
    ((baseCount2 + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (baseCount2 * (2 * C))) * (B + card X)) totalBound hV'
    (fun k o => (((hStacked k o).map fun g => ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g => be g (u, i)).comp ι).mono (by omega), hZero o])
    (hSt.congr fun ω a => bool_indicator_congr (by
      simp [extendedMap, GroundRelation, permutationEdgeEndpoint, forall_and, and_assoc]))
    (fun k o ω =>
      (hsum fun f => h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p =>
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    (((Nat.le_add_right _ _).trans ((arith_load_bound cF baseCount2 m K).trans hT)).trans_lt hz)
    (fun ω hω => by
      have hκ := hG ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) => sum_le_card_nsmul univ _ _ fun p _ => hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * baseCount2) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) => hε fun x => n k x fun i => ω (ι i)])
    (fun ω hω => by
      have hκ := hG ω hω
      set κ : R → F := fun i => ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]; gcongr with k
        rw [← hε fun x => n k x κ ^ 2, mul_sum]; gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [extendedMap, sum_const, card_univ, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (sum_load_le (fun o => hsq _)
        (sum_liftedPoint π' ε v fun k x => n k x κ ^ 2) (hSqLe ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  have hCardProductNeZero : (card G₁ * card G : ℝ) ≠ 0 := by positivity
  refine ⟨pm, outerPerm, _, hPmSpec2, hPmSpec.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · nlinarith [(arith_sum_bound (2 * card H + 2) (card H * (2 * β * card H + 1)) (2 * C) baseCount2 (2 * C + 1)
      (1 + card (H × (G₁ ⊕ G)) * (baseCount2 * (2 * C))) B (card X)).trans
      (Nat.mul_le_mul (by omega : _ ≤ t) (Nat.le_add_right _ 𝒜.σ₁))]
  · exact (Nat.le_add_right _ _).trans ((arith_load_bound cF baseCount2 m K).trans hT)
  · have hFourCAddProdLeT : (4 * C + card G₁ * card G * cF : ℝ) ≤ t := by exact_mod_cast (by omega)
    have hDoubleCardProductLeT : (2 * card G * card H * card G * baseCount2 : ℝ) ≤ t := by exact_mod_cast (by omega)
    nlinarith [mul_div_cancel₀ totalBound hCardProductNeZero, mul_le_mul_of_nonneg_right hFourCAddProdLeT (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right hDoubleCardProductLeT (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)]
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
