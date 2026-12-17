/- Reading edition
Combines subgroup closure, bounded period projections and rational torsion estimates to
find a bounded positive multiple whose cyclic orbit has a prime vanishing ideal.
Warning: the local name `exists_torsion_mul_eval_ne_zero` denotes the prime
vanishing disjunction for the orbit, not a nonvanishing evaluation.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.Heights.R.RealCoordinatesForComplexPeriodMatrices
import P.Heights.T.ThetaVanishingIdealPrimality
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module

theorem ThetaVanishingIdeal.on {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment W) (z : Fin g → ℂ) : ∃ a, remaining_condition W a = z := by
  obtain ⟨a, b, h⟩ := RealPeriodCoordinates.jet_block_map_eq_top W h.2 z
  exact ⟨(a, b), h⟩

theorem ThetaVanishingIdeal.comp3 {g h C C' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (sg : CellAssignment W) {ψ : RationalPeriodMap g h} {y : RationalPeriodMap h h} (p : IsIsogenyBounded Ω W C ψ) (q : IsIsogenyBounded W W C' y) :
    IsIsogenyBounded Ω W (C' * C) (y ∘ₗ ψ) := by
  obtain ⟨N, n1, hN⟩ := p
  obtain ⟨M, m1, hM⟩ := q
  refine ⟨M * N, fun a => by rw [← mulVec_mulVec, ← n1]; exact m1 _, fun a a' b b' i hb hb' => ?_⟩
  obtain ⟨c, hc⟩ := ThetaVanishingIdeal.on sg (N *ᵥ remaining_condition Ω a)
  obtain ⟨c', hc'⟩ := ThetaVanishingIdeal.on sg (N *ᵥ remaining_condition Ω a')
  have h1 := hM c c' b b' (by rw [hc', hc, i, mulVec_smul]) (by rw [hb, hc, mulVec_mulVec]) (by rw [hb', hc', mulVec_mulVec])
  rw [Nat.cast_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (hN a a' c c' i hc hc') (Nat.cast_nonneg _))

theorem ThetaVanishingIdeal.twice_eight_mul_le_ack_five (slot_degree_growth_bounds : TowerGrowthBounds) (g : ℕ) (h : 0 < g) : 2 * (8 * g) ≤ ack 5 g :=
  ((ThetaVanishingIdeal.twice_eight_mul_le_tower_factorial g _ rfl).trans (slot_degree_growth_bounds.2.2.1 0 g (g + 16) ((Nat.add_le_add_left (by norm_num) g).trans (slot_degree_growth_bounds.2.1 0 g)))).trans (slot_degree_growth_bounds.2.2.2.2.1 (0 + 1) (by norm_num) g h)

theorem ThetaVanishingIdeal.exists_torsion_mul_eval_ne_zero (hul : SubgroupClosurePeriodSubspace) {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {x : G → I → Q} (F : FaithfulThetaEmbedding e Λ u H ϑ x) {z : Fin g → ℂ} {a : G} (h : (z, a) ∈ u) :
    ∃ U : Submodule ℂ (Fin g → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ (∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U) ∧ ∀ n : ℕ, n ≠ 0 → ∀ l ∈ Λ, n • z - l ∈ U →
      ∀ p q, VanishesToOrder (fun m : ℤ => x (m • n • a)) (p * q) → VanishesToOrder (fun m : ℤ => x (m • n • a)) p ∨ VanishesToOrder (fun m : ℤ => x (m • n • a)) q := by
  have hu := fun Γ => hul g G e Λ u F.base I H x Γ ⟨⟨ϑ, F.hTheta30, F.ne, F.val⟩⟩
  obtain ⟨U, ⟨u1, hUProp⟩, hMax2⟩ := ThetaVanishingIdeal.hMax2 (e := e) (ϑ := ϑ) {U | (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U} (by
    obtain ⟨U, N, n0, r, t⟩ := hu ⊤
    exact ⟨U, r, N, n0, (t z a h).2 (AddSubgroup.mem_top a)⟩)
  refine ⟨U, u1, hUProp, fun n n0 l hl hw p q hpq => ?_⟩
  have hDiffMem : (n • z - l, n • a) ∈ u := by
    have := u.sub_mem (u.nsmul_mem h n) ((F.base.ker.1 l).2 hl)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero] at this
  have v1 : ∀ p ∈ ThetaVanishingIdeal.thetaVanishingIdeal e ϑ U, VanishesToOrder (fun m : ℤ => x (m • n • a)) p := fun p hp m c => by
    obtain ⟨c₀, hc⟩ := F.val (m • (n • z - l)) (m • n • a) (u.zsmul_mem hDiffMem m)
    exact ThetaVanishingIdeal.eval_smul_eq_zero_of_eval_map_smul_eq_zero hc (F.ne _) (ThetaVanishingIdeal.mem_vanishingIdeal_iff7.1 hp _ (zsmul_mem hw m)) c
  obtain ⟨U', N, hUSpec, r, t⟩ := hu (AddSubgroup.zmultiples (n • a))
  have v2 : ∀ p, VanishesToOrder (fun m : ℤ => x (m • n • a)) p → p ∈ ThetaVanishingIdeal.thetaVanishingIdeal e ϑ U' := fun p hp => ThetaVanishingIdeal.mem_theta_ideal_of_vanish_on_torsion F.hTheta30.diff r fun v hvDiff k hK6 hk c => by
    obtain ⟨b, hb⟩ := F.base.tor v k hK6 hk
    obtain ⟨c₀, hc⟩ := F.val v b hb
    rw [hc, smul_smul]
    exact ThetaVanishingIdeal.extended_group_law_consequences x _ (x b) ((t v b hb).1 hvDiff) (by rintro _ ⟨m, rfl⟩; exact hp m) _
  obtain ⟨l', hl', hw'⟩ := (t (n • z) (n • a) (u.nsmul_mem h n)).2 (AddSubgroup.mem_zmultiples _)
  have le := hMax2 U' ⟨r, N * n, mul_ne_zero hUSpec n0, l', hl', by rw [mul_smul]; exact hw'⟩ fun p hp => v2 p (v1 p hp)
  exact (ThetaVanishingIdeal.embeddingPrime F.hTheta30.diff (le (v2 _ hpq))).imp (v1 p) (v1 q)

theorem bounded_multiple_with_prime_vanishing (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (hul : CanonicalHeights2.SubgroupClosurePeriodSubspace) (ind : CanonicalHeights2.InducedHomFamilyExists) (model_bound_of_growth_and_coordinates : CanonicalHeights2.PeriodCoordinatesSatisfyDomain) (rat : CanonicalHeights2.RationalImageAndCanonicalHeightBound) (complete_theta_embedding_exists : CanonicalHeights2.CompleteThetaEmbeddingExists) (fin : CanonicalHeights2.ThetaTorsionAndClosedSubgroupBounds) (torsion_bound_of_projection_inputs : CanonicalHeights2.BoundedScaledProjectionModuloSubspace) (tor : CanonicalHeights2.ConditionalRationalTorsionBound) (ack_discriminant_bounds_of_growth : CanonicalHeights2.SmallPointNumericalBounds) : CanonicalHeights2.BoundedMultipleWithPrimeVanishing := by
  intro conjReindex K _ A m c s T _ x τ ρ periodPoints regularOfDiff ψ hψ f C hf scaleChain P
  obtain ⟨Λ, u, H, ϑ, F, hFProp, -⟩ := complete_theta_embedding_exists _ s.e s.W s.κ s.ε s.θ s.hFinMod T x τ ρ periodPoints
  obtain ⟨N₁, n1⟩ := hψ.1
  obtain ⟨z₀, h₀⟩ := s.emb.base.jet_block_map_eq_top (up A P)
  have hTransfer : ∀ (ψ' : RationalPeriodMap A.dim (8 * A.dim)) (f' : CanonicalHeights2.GeometricPoint2 A →+ T) (N : Matrix _ _ ℂ), InducedByPeriodMap s ρ ψ' f' → (∀ a, remaining_condition s.W (withTensor (ψ' a)) = N *ᵥ remaining_condition s.X.Ω (withTensor a)) →
      (N *ᵥ z₀, f' (up A P)) ∈ u := fun ψ' f' N i h => by
    obtain ⟨b, hb⟩ := ThetaVanishingIdeal.on hFProp.sg (N *ᵥ z₀)
    rw [← hb]
    exact (hFProp.inducedMap b _).2 (i N h z₀ _ b h₀ hb)
  obtain ⟨U, u1, ⟨k, hK6, l, hl, hk⟩, exists_torsion_mul_eval_ne_zero⟩ := ThetaVanishingIdeal.exists_torsion_mul_eval_ne_zero hul F (hTransfer ψ f N₁ hf n1)
  have hImageEq : remaining_condition s.W '' standardLattice2 (8 * A.dim) = Λ := Set.ext fun z => ⟨by rintro ⟨b, hb, rfl⟩; exact (hFProp.localShiftPoint b).2 hb, fun h => by
    obtain ⟨b, rfl⟩ := ThetaVanishingIdeal.on hFProp.sg z
    exact ⟨b, (hFProp.localShiftPoint b).1 h, rfl⟩⟩
  obtain ⟨n, C', y, N, n0, nb, hIsogenyBounded, hYCoord, hRemainingEq, adjointPairs, hkAddTwo⟩ := torsion_bound_of_projection_inputs _ s.e s.W s.κ s.ε s.θ s.hFinMod s.k s.fd.1
    (fun γ M M0 => (s.law γ M M0).imp fun _ h => ⟨h.1, h.2.1, trivial⟩) U (by rw [hImageEq]; exact u1)
  have hNLam : N *ᵥ l ∈ Λ := by
    obtain ⟨b, rfl⟩ := ThetaVanishingIdeal.on hFProp.sg l
    have hb := (hFProp.localShiftPoint b).1 hl
    obtain ⟨a, rfl⟩ := ThetaArithmetic.T.exists_rational_of_nsmul_mem_lattice (x := b) one_ne_zero (by rw [one_smul]; exact hb)
    rw [← hRemainingEq]
    exact (hFProp.localShiftPoint _).2 (ThetaArithmetic.T.cast_mem_lattice_iff.2 (hYCoord a (ThetaArithmetic.T.cast_mem_lattice_iff.1 hb)))
  have e2 : ∀ a, remaining_condition s.W (withTensor ((y ∘ₗ ψ) a)) = (N * N₁) *ᵥ remaining_condition s.X.Ω (withTensor a) := fun a => by rw [← mulVec_mulVec, ← n1]; exact hRemainingEq _
  have h2 : y ∘ₗ ψ ∈ s.Hom := ⟨⟨_, e2⟩, fun a h => hYCoord _ (hψ.2 a h)⟩
  obtain ⟨G, hG⟩ := ind K A m c s T x τ ρ periodPoints
  obtain ⟨f', i'⟩ : ∃ f', InducedByPeriodMap s ρ (y ∘ₗ ψ) f' := ⟨_, (hG _ h2).1⟩
  have a' := hTransfer _ f' _ i' e2
  rw [← mulVec_mulVec] at a'
  generalize N₁ *ᵥ z₀ = z at a' hk exists_torsion_mul_eval_ne_zero
  have hFinOrder : IsOfFinAddOrder (f' (up A P)) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Nat.pos_of_ne_zero hK6, F.base.ker.2 _ (by
    have q := adjointPairs _ hk
    rw [mulVec_sub, mulVec_smul] at q
    have := u.sub_mem (u.nsmul_mem a' k) ((F.base.ker.1 _).2 hNLam)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, q, sub_zero] at this)⟩
  have g1 := Nat.pos_of_ne_zero regularOfDiff
  have hB := tor conjReindex _ T _ s.k _ _ x _ _ (model_bound_of_growth_and_coordinates K A m c s T x τ ρ periodPoints regularOfDiff) ((fin _ _ T s.e Λ u H ϑ x F).1 _ (ThetaVanishingIdeal.twice_eight_mul_le_ack_five slot_degree_growth_bounds _ g1))
  have ho := ThetaVanishingIdeal.addOrderOf_le_of_nsmul_mem (S := {a | Corresponds s.k (x a) ∧ IsOfFinAddOrder a}) (a := f' (up A P)) (fun j => ⟨by
    rw [← map_nsmul, ← map_nsmul]
    exact (rat K A m c s T x τ ρ periodPoints _ h2 f' _ i' (ThetaVanishingIdeal.comp3 hFProp.sg scaleChain hIsogenyBounded) _).1, hFinOrder.nsmul⟩) hB
  have hOrderPos := Nat.mul_pos hFinOrder.addOrderOf_pos n0
  have hNsmul := u.nsmul_mem a' (addOrderOf (f' (up A P)))
  rw [Prod.smul_mk, addOrderOf_nsmul_eq_zero] at hNsmul
  refine ⟨_, hOrderPos, ThetaVanishingIdeal.mul_le_pow_of_pow_bounds finrank_pos s.fd.2 ho nb (ack_le_ack (by norm_num : 7 ≤ 8) le_rfl) ((ack_discriminant_bounds_of_growth _).1 g1).1, exists_torsion_mul_eval_ne_zero _ hOrderPos.ne' _ ((F.base.ker.1 _).1 hNsmul) ?_⟩
  rw [mul_smul, ← smul_sub, ← neg_sub]
  exact nsmul_mem (neg_mem (hkAddTwo z)) _
end CanonicalHeights2.P
