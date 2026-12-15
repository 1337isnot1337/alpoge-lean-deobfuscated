/- Reading edition
Bounds port fibers and aggregated loads with elementary arithmetic, then combines lifting,
routing and shift steps into one group-product step whose potential scales by (16λ+2)·|H|.
-/

module

public import P.Auxiliary.G.GroupProductFinish
import P.Auxiliary.R.RoutingThroughCayleyTransfer
import P.Auxiliary.L.LiftAlongCoverPorts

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

namespace OneHotPermutationExpansion
variable {H D : Type} [Fintype H] [Fintype D]

lemma card_port_fiber_le (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | selectPort port p b = u} ≤ card H := by
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [selectPort] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [selectPort] at hp hq; grind)) h

lemma sum_load_le {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma arith_load_bound (cF countBound2 m K : ℕ) : cF * ((countBound2 + 11) * (m * (K + 1)) + 1) + (countBound2 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((countBound2 + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma arith_sum_bound (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end OneHotPermutationExpansion
open OneHotPermutationExpansion

theorem product_step {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : HasBoundedTranslationRouting f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : ExpansionContext) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.withinBounds → 𝒜.k < 𝒜.km → HasTranslationFactorizations 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → HasBoundedEqualityExpansion 𝒜 c nR N (normalize_permutation_endpoints π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.budget c' ≤ 𝒜.nb →
    ∃ (pm : productIndex G₁ G → H → Equiv.Perm X') (outerPerm : productIndex G₁ G → Equiv.Perm H) (leftMap : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      HasBoundedEqualityExpansion (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (normalize_permutation_endpoints fun k => fiberPerm ε (pm k) (outerPerm k)) (c' * (K + 1)) leftMap ∧
      card G₁ * card G * leftMap ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := exists_routing hR (card_port_fiber_le port)
  choose shiftLength be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨countBound2, hCoordBound, hep⟩ := shift_step fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) countBound2
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨combinedConst, hConstEq⟩ : ∃ combinedConst, combinedConst = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + countBound2 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * countBound2 * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((countBound2 + 11) * m + 1) + combinedConst + countBound2 + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * countBound2) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, hCount, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have htPos : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((countBound2 + 11) * K₁ + 1) + (countBound2 * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ arith_load_bound ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((countBound2 + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, Good 𝒜.σ₁ hCount ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => coeffAbsSum2 (h5 ω hω) hB
  have hSumLeK : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (liftedPoint π' ε v o p) ω
  have hWeightedLeK : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (mul_add_one_le_of_lt (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have hTotalLe : ∀ ω, Good 𝒜.σ₁ hCount ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, sum_liftedPoint π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have hCheapCounts : ∀ k o, IsCheapDecodable 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ IsCheapDecodable.pi_family fun f => h3 k _
  have hCheapAl : ∀ o, IsCheapDecodable 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ IsCheapDecodable.pi_family fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := lift_state port hL hCheapCounts (fun k o ω => by have := hSumLeK k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, hMuProp, hMuBound, s2⟩ := route_lift hP ε hCheapAl (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ htPos)).trans hz.le))
    (fun o ω => by have := hWeightedLeK o ω; omega) hTotalLe s1
  obtain ⟨R', hInvLe, _, _, extendedStep, V', ι, μ₃, M, cm, hR', hV', hG, hFamily, hM, hM2, hSumEstimate⟩ :=
    hep 𝒜 X X' R Λ₂ ε hCount V _ (fun o ω => shiftLength (al o ω)) hMuBound _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((hCheapAl o).map shiftLength).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (hWeightedLeK o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ htPos)) (budget_mono (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (hTotalLe ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨countFun, hbe⟩ : ∃ countFun : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    countFun = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have hCountLe : ∀ o ω p, countFun o ω p ≤ countBound2 * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' hInvLe π' ε extendedStep V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) countFun
    (fun u s => s.1.2.elim (fun i => μ₃ (hMuProp u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((countBound2 + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * countBound2 * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (countBound2 * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((hCheapCounts k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (hSumEstimate.congr fun ω a => ?_)
    (fun k o ω => (hSumLeK ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (hCountLe ..).trans (Nat.mul_le_mul (by omega) (hWeightedLeK ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, outerPerm, hPmBound, key⟩ := key
    refine ⟨pm, outerPerm, _, hPmBound, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : combinedConst ≤ t) (Nat.le_add_right ..))) _
      exact hConstEq ▸ arith_sum_bound ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have k1_2 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have k2 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * countBound2) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at k1_2 k2 ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((hCheapAl o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ hFamily o
  · simp only [hbe, FiniteConstructions.GroundRelation, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, permutationEdgeEndpoint]
  · have k1_2 := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at k1_2
    have k2 := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * countBound2) (hTotalLe _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (k1_2.trans (Nat.le_add_right ..)) (le_trans ?_ k2)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => hCountLe o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have hSLePsi : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have k1_2 : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have k2 := sum_load_le (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ sum_liftedPoint π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have hCastLe := (Nat.cast_le (α := ℝ)).2 (add_le_add k1_2 (k2.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine hCastLe.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left hSLePsi (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
